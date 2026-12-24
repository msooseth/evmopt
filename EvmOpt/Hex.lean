namespace EvmOpt

/-- Hex text, with or without `0x`; white space is skipped. -/
def ofHex (s : String) : Option ByteArray :=
  let cs := s.toList.filter (!·.isWhitespace)
  go (if cs.take 2 == ['0', 'x'] then cs.drop 2 else cs) .empty
where
  digit (c : Char) : Option Nat :=
    if c.isDigit then some (c.toNat - 48) else
    if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 87) else
    if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 55) else none
  go : List Char → ByteArray → Option ByteArray
    | [], acc => some acc
    | a :: b :: r, acc => do go r (acc.push (UInt8.ofNat (16 * (← digit a) + (← digit b))))
    | _, _ => none

def toHex (b : ByteArray) : String :=
  "0x" ++ String.ofList (b.toList.flatMap fun x =>
    [Nat.digitChar (x.toNat / 16), Nat.digitChar (x.toNat % 16)])

end EvmOpt
