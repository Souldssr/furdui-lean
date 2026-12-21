import Lean

/-!
Reconstruct declarations from a compact representation of a lean4export DAG.
Only safe definitions, proofs, opaque definitions with bodies, and inductives
are representable. No extension, attributes or code from the proof is run.
Every declaration goes through addDeclCore with doCheck set to true.
-/
open Lean
namespace HoffmanReplay

abbrev Parse := StateT Nat (Except String)

@[inline] def word (buf : ByteArray) : Parse Nat := do
  let i ← get
  if i+4 > buf.size then throw "truncated input"
  set (i+4)
  return buf[i]!.toNat + buf[i+1]!.toNat*256 +
    buf[i+2]!.toNat*65536 + buf[i+3]!.toNat*16777216

def text (buf : ByteArray) : Parse String := do
  let len ← word buf
  let p ← get
  if p + len > buf.size then throw "truncated string"
  let some s := String.fromUTF8? (buf.extract p (p+len)) | throw "invalid UTF-8"
  set (p + (len+3)/4*4)
  return s

@[inline] def refAt {α : Type} (buf : ByteArray) (a : Array α) : Parse α := do
  let n ← word buf
  if h : n < a.size then return a[n] else throw s!"bad index {n} of {a.size}"

def refs {α : Type} (buf : ByteArray) (a : Array α) : Parse (List α) := do
  let count ← word buf
  let mut xs := []
  for _ in [:count] do
    xs := (← refAt buf a) :: xs
  return xs.reverse

def names (buf : ByteArray) : Parse (Array Name) := do
  let n ← word buf
  let mut ar : Array Name := (Array.emptyWithCapacity (n+1)).push .anonymous
  for _ in [:n] do
    let t ← word buf
    let parent ← refAt buf ar
    let x ← match t with
      | 0 => pure (Name.num parent (← word buf))
      | 1 => pure (Name.str parent (← text buf))
      | _ => throw "bad name tag"
    ar := ar.push x
  return ar

def levels (buf : ByteArray) (ns : Array Name) : Parse (Array Level) := do
  let n ← word buf
  let mut ar : Array Level := (Array.emptyWithCapacity (n+1)).push .zero
  for _ in [:n] do
    let l ← match ← word buf with
      | 0 => pure (Level.succ (← refAt buf ar))
      | 1 => pure (Level.param (← refAt buf ns))
      | 2 => pure (Level.max (← refAt buf ar) (← refAt buf ar))
      | 3 => pure (Level.imax (← refAt buf ar) (← refAt buf ar))
      | _ => throw "bad level tag"
    ar := ar.push l
  return ar

def binder (buf : ByteArray) : Parse BinderInfo := do
  match ← word buf with
  | 0 => return .default
  | 1 => return .implicit
  | 2 => return .strictImplicit
  | 3 => return .instImplicit
  | _ => throw "bad binder"

def exprs (buf : ByteArray) (ns : Array Name) (ls : Array Level) : Parse (Array Expr) := do
  let n ← word buf
  let mut ar : Array Expr := Array.emptyWithCapacity n
  for _ in [:n] do
    let t ← word buf
    let e ← match t with
      | 0 => pure (mkApp (← refAt buf ar) (← refAt buf ar))
      | 1 => pure (mkConst (← refAt buf ns) (← refs buf ls))
      | 2 => pure (mkBVar (← word buf))
      | 3 | 4 => do
        let ty ← refAt buf ar
        let body ← refAt buf ar
        let x ← refAt buf ns
        let bi ← binder buf
        pure (if t == 3 then mkLambda x bi ty body else mkForall x bi ty body)
      | 5 => do
        let ty ← refAt buf ar
        let val ← refAt buf ar
        let body ← refAt buf ar
        let u ← word buf
        let some x := ns[u/2]? | throw "bad let name"
        pure (mkLet x ty val body (u%2 == 1))
      | 6 => do
        let arg ← refAt buf ar
        pure (mkProj (← refAt buf ns) (← word buf) arg)
      | 7 => pure (mkSort (← refAt buf ls))
      | 8 => do
        let some x := (← text buf).toNat? | throw "bad nat"
        pure (mkRawNatLit x)
      | 9 => pure (mkStrLit (← text buf))
      | _ => throw "bad expression tag"
    ar := ar.push e
  return ar

def decl (b : ByteArray) (ns : Array Name) (es : Array Expr) : Parse Declaration := do
  let t ← word b
  if t == 3 then
    let ps ← refs b ns
    let np ← word b
    let count ← word b
    let mut types : List InductiveType := []
    for _ in [:count] do
      let name ← refAt b ns
      let type ← refAt b es
      let k ← word b
      let mut cs : List Constructor := []
      for _ in [:k] do
        cs := { name := ← refAt b ns, type := ← refAt b es } :: cs
      types := { name, type, ctors := cs.reverse } :: types
    return .inductDecl ps np types.reverse false
  let name ← refAt b ns
  let levelParams ← refs b ns
  let type ← refAt b es
  let value ← refAt b es
  let all ← refs b ns
  match t with
  | 0 =>
    let u ← word b
    let hints := match u with
      | 0 => ReducibilityHints.opaque
      | 1 => .abbrev
      | h+2 => .regular h.toUInt32
    return .defnDecl {name, levelParams, type, value, all, hints, safety := .safe}
  | 1 => return .thmDecl {name, levelParams, type, value, all}
  | 2 => return .opaqueDecl {name, levelParams, type, value, all, isUnsafe := false}
  | _ => throw "unknown declaration type"

-- The export flattens many modules. A private and a public declaration
-- can have the same user-facing name in separate modules. Put new private
-- names under a fresh root, consistently in declarations and references.
-- Existing mathlib constants and the public theorem names stay unchanged.
def isolate (base : Environment) (n : Name) : Name :=
  if isPrivateName n && !base.contains n then `HoffmanProofInternals ++ n else n

def parse (base : Environment) (b : ByteArray) : Parse (Array Declaration) := do
  unless (← word b) == 0x48504631 do throw "invalid header"
  let ns := (← names b).map (isolate base)
  let ls ← levels b ns
  let es ← exprs b ns ls
  let count ← word b
  let mut ds := Array.emptyWithCapacity count
  for _ in [:count] do
    ds := ds.push (← decl b ns es)
  unless (← word b) == 0x454E4421 && (← get) == b.size do throw "invalid end marker"
  return ds

def report (msg : String) : IO Unit := do
  IO.println msg
  (← IO.getStdout).flush

def checkAll (start : Environment) (ds : Array Declaration) : IO Environment := do
  let mut env := start
  let mut i := 0
  for d in ds do
    match env.addDeclCore 0 0 d none (doCheck := true) with
    | .ok next => env := next
    | .error err =>
      let msg ← (err.toMessageData {}).toString
      throw (IO.userError s!"checking {i+1} {d.getNames}: {msg}")
    i := i+1
    if i % 500 == 0 then report s!"Checked {i} of {ds.size}"
  return env

def roots : List Name := [
  `OAI.NumberTheory.Transcendence.MixedTate.Hoffman.hoffman_basis_rat,
  `OAI.NumberTheory.Transcendence.MixedTate.Hoffman.hoffman_basis_alg,
  `OAI.NumberTheory.Transcendence.MixedTate.Hoffman.algebraicIndependent_pi_oddZeta]

def run (file out : String) : IO Unit := do
  initSearchPath (← findSysroot)
  report "Loading the pinned mathlib environment"
  let base ← importModules #[{module := `Mathlib}] {} (trustLevel := 0) (leakEnv := true)
  for n in roots do
    if base.contains n then throw (IO.userError s!"Unexpected existing theorem: {n}")
  report "Decoding exported declarations"
  let ds ← match (parse base (← IO.FS.readBinFile file)).run 0 with
    | .ok (ds, _) => pure ds
    | .error msg => throw (IO.userError msg)
  report s!"Kernel checking {ds.size} declarations"
  let env ← checkAll (base.setMainModule `CheckedHoffman) ds
  for n in roots do
    let some (.thmInfo _) := env.find? n | throw (IO.userError s!"Missing theorem {n}")
    report s!"Checked {n}"
  writeModule env out
  report s!"Wrote {out}"

end HoffmanReplay

def main (args : List String) : IO Unit := do
  let [file, out] := args | throw (IO.userError "Expected input and output paths")
  HoffmanReplay.run file out
