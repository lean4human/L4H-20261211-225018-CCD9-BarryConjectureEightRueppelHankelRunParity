import Mathlib

def wishpool_target_prop : Prop :=
  let rueppel : PowerSeries ℤ := by
    classical
    exact PowerSeries.mk fun k => if ∃ j : ℕ, k = 2 ^ j - 1 then 1 else 0
  let series := PowerSeries.invOfUnit (1 + PowerSeries.X * rueppel) 1
  ∀ n : ℕ,
    let h := (Matrix.of (fun i j : Fin (n + 1) =>
      PowerSeries.coeff (i.val + j.val) series)).det
    let runParity :=
      ((Finset.range (n + 1)).filter
        (fun i => n.testBit i = true ∧ n.testBit (i + 1) = false)).card % 2
    abs ((-1 : ℤ) ^ Nat.choose n 2 - h) = 2 * Int.ofNat runParity
