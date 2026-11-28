module
public import Baxter.Poset
public import Mathlib.Data.Nat.Choose.Basic

/-! Computational and formal verification sources. -/
@[expose] public section
namespace Baxter
def CGHK (n k : ℕ) : ℕ := ((n+2).choose k * (n+2).choose (k+1) * (n+2).choose (k+2))
  / ((n+2) * (n+2).choose 2)
def B : ℕ → ℕ
  | 0 => 1
  | n+1 => ∑ k ∈ Finset.range (n+1), CGHK n k
def S (n : ℕ) := B (n+1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem small_posets :
    Fintype.card (OrderedPoset 0) = 1 ∧ Fintype.card (OrderedPoset 1) = 1 ∧
    Fintype.card (OrderedPoset 2) = 2 ∧ Fintype.card (OrderedPoset 3) = 6 ∧
    Fintype.card (OrderedPoset 4) = 23 := by decide

theorem small_baxter : B 1 = 1 ∧ B 2 = 2 ∧ B 3 = 6 ∧ B 4 = 22 := by decide
end Baxter
