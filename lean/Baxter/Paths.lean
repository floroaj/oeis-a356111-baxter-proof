module
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic

/-! Computational and formal verification sources.
At time t we store the three horizontal coordinates, translated to start
at 0,1,2. A final step either preserves a coordinate or adds one. -/
@[expose] public section
namespace Baxter

abbrev Eight (T : ℤ → ℤ → ℤ → Type) (a b c : ℤ) :=
  (T a b c ⊕ T a b (c-1)) ⊕ (T a (b-1) c ⊕ T a (b-1) (c-1)) ⊕
  (T (a-1) b c ⊕ T (a-1) b (c-1)) ⊕ (T (a-1) (b-1) c ⊕ T (a-1) (b-1) (c-1))

def Walk3 : ℕ → ℤ → ℤ → ℤ → Type
  | 0, a,b,c => Fin (if a = 0 ∧ b = 1 ∧ c = 2 then 1 else 0)
  | n+1, a,b,c => Fin (if a < b ∧ b < c then 1 else 0) × Eight (Walk3 n) a b c

instance walkFintype : (n : ℕ) → (a b c : ℤ) → Fintype (Walk3 n a b c)
  | 0, _,_,_ => by unfold Walk3; infer_instance
  | n+1, a,b,c => by
    letI : ∀ i j k, Fintype (Walk3 n i j k) := walkFintype n
    unfold Walk3 Eight
    infer_instance

abbrev BaxterTriple (n k : ℕ) := Walk3 n k (k+1) (k+2)

def entry (n : ℕ) (d : ℤ) : ℤ :=
  if 0 ≤ d then n.choose d.toNat else 0

theorem entry_zero (d : ℤ) : entry 0 d = if d = 0 then 1 else 0 := by
  cases d with
  | ofNat j => cases j <;> simp [entry]; omega
  | negSucc j => simp [entry]

theorem entry_succ (n : ℕ) (d : ℤ) :
    entry (n+1) d = entry n d + entry n (d-1) := by
  cases d with
  | ofNat j => cases j <;> simp [entry, Nat.choose_succ_succ, add_comm]; split_ifs <;> omega
  | negSucc j =>
    simp [entry]

/-- Leibniz expansion with the three fixed starts as rows. -/
def det3 (f g h : Fin 3 → ℤ) : ℤ :=
  f 0*g 1*h 2 + f 1*g 2*h 0 + f 2*g 0*h 1 -
  f 2*g 1*h 0 - f 1*g 0*h 2 - f 0*g 2*h 1

def row (n : ℕ) (a : ℤ) (i : Fin 3) := entry n (a-i.val)
def D (n : ℕ) (a b c : ℤ) := det3 (row n a) (row n b) (row n c)

theorem det_boundary (n : ℕ) (a b c : ℤ) (h : a = b ∨ b = c) : D n a b c = 0 := by
  rcases h with h | h <;> subst_vars <;> unfold D det3 <;> ring

theorem det_step (n : ℕ) (a b c : ℤ) : D (n+1) a b c =
    (D n a b c + D n a b (c-1)) +
    ((D n a (b-1) c + D n a (b-1) (c-1)) +
    ((D n (a-1) b c + D n (a-1) b (c-1)) +
    (D n (a-1) (b-1) c + D n (a-1) (b-1) (c-1)))) := by
  simp only [D, det3, row, entry_succ, sub_right_comm _ _ (1 : ℤ)]
  ring

theorem walk_card_det (n : ℕ) (a b c : ℤ) (hab : a ≤ b) (hbc : b ≤ c) :
    (Nat.card (Walk3 n a b c) : ℤ) = D n a b c := by
  induction n generalizing a b c with
  | zero =>
    simp only [Walk3, Nat.card_fin, D, det3, row, entry_zero]
    norm_num
    split_ifs <;> omega
  | succ n ih =>
    by_cases hs : a < b ∧ b < c
    · simp only [Walk3, Eight, Nat.card_prod, Nat.card_fin,
        hs, and_self, ite_true, one_mul, Nat.card_sum, Nat.cast_add]
      rw [det_step]
      repeat' rw [ih _ _ _ (by omega) (by omega)]
    · have he : a = b ∨ b = c := by omega
      simp [Walk3, hs, det_boundary _ _ _ _ he]

end Baxter
