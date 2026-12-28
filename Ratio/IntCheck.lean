module

@[expose] public section
namespace Ratio

def A : Nat := 1000000000000
def S : Nat := 1000000000001
def B : Nat := 1073741824

def up (x y : Nat) : Nat := (x + y - 1) / y

/-- Read successive prefix increments from the lowest bit first.
The most recent comparison value is in the lowest base-S digit. -/
def run (n u : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _, _ => true
  | r + 1, bits, lag, pow, err, pack =>
    let jump := bits % 2
    let d := lag + 1 - jump
    let p := if jump = 0 then up (pow * u) B else pow
    let e := up (err * u) B + (if jump = 0 then 0 else p)
    let f := pack % S - up (2 * (n * (pack / S^(d - 1) % S) + (n - 2) * e)) (n * n)
    decide (0 < d) && decide (0 < f) && run n u r (bits / 2) d p e (pack * S + f)

def check (k u bits : Nat) : Bool :=
  decide (0 < u) && decide (u < B) && decide (B^(k+1) ≤ (k+1)^6 * u^(k+1)) &&
    run (k+1) u k bits 0 A 0 A

end Ratio
