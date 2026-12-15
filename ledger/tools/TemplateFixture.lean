import FormatCheck

/- Differential test input construction for STObject::applyTemplate. -/
open XRPL XRPL.Template XRPL.Registry

def present (spec : Spec) : Field := ⟨spec.code,false,spec.code⟩

def probe (f : Format) : List (List Field) :=
  let full := (f.fields.map present).reverse
  let extra (index : Nat) : List Field :=
    let code := 65535 * 65536 + index
    full ++ [⟨code,false,code⟩]
  [full,[],(f.fields.filter (·.style == .required)).map present, extra 256, extra 257] ++
    (f.fields.map (fun s => [
      full.filter (fun x => x.code != s.code),
      full.map (fun x => {x with isDefault := x.code == s.code}),
      full ++ [present s]])).flatten

def displaySlot (x : Slot) : String :=
  match x.field with
  | none => "-"
  | some f => toString f.value

def line : Option (Except Failure (List Slot)) → String
  | none => "UNREGISTERED"
  | some (.ok slots) => "OK " ++ String.intercalate " " (slots.map displaySlot)
  | some (.error (.missing k)) => s!"MISSING {k}"
  | some (.error (.explicitDefault k)) => s!"DEFAULT {k}"
  | some (.error (.disallowed k)) => s!"DISALLOWED {k}"

#eval show IO Unit from do
  for fmt in allFormats do
    for row in probe fmt do
      IO.println (line (FormatCheck.check fmt.tx fmt.kind row))
