module
public import Baxter.Paths
public import Baxter.AuditInstantiations
/-! Computational and formal verification sources. -/
@[expose] public section
namespace Baxter

theorem retain (n : ℕ) (t : ℤ) :
    entry n t * (n+1) = entry (n+1) t * (n+1-t) := by
  cases t with
  | negSucc j => simp [entry]
  | ofNat j =>
    by_cases h : j ≤ n+1
    · have hh := Nat.choose_mul_succ_eq n j
      have hz := congrArg (fun k : ℕ => (k : ℤ)) hh
      simpa [entry, Nat.cast_sub h] using hz
    · have h1 : n < j := by omega
      simp [entry, Nat.choose_eq_zero_of_lt h1, Nat.choose_eq_zero_of_lt (lt_of_not_ge h)]

theorem advance (n : ℕ) (t : ℤ) :
    entry n (t-1) * (n+1) = entry (n+1) t * t := by
  linear_combination (n+1 : ℤ) * (entry_succ n t).symm - retain n t

theorem scale₀ (n : ℕ) (t : ℤ) :
    entry n t * ((n+1)*(n+2)) = entry (n+2) t * (n+2-t)*(n+1-t) := by
  have h := retain (n+1) t
  push_cast at h
  linear_combination (n+2 : ℤ) * retain n t + (n+1-t)*h

theorem scale₁ (n : ℕ) (t : ℤ) :
    entry n (t-1) * ((n+1)*(n+2)) = entry (n+2) t * (n+2-t)*t := by
  have h := retain (n+1) t
  push_cast at h
  linear_combination (n+2 : ℤ) * advance n t + t*h

theorem scale₂ (n : ℕ) (t : ℤ) :
    entry n (t-2) * ((n+1)*(n+2)) = entry (n+2) t * t*(t-1) := by
  have h := advance (n+1) t
  have g := advance n (t-1)
  rw [show t-1-1 = t-2 by ring] at g
  push_cast at h
  linear_combination (n+2 : ℤ) * g + (t-1)*h

def quadRow (n : ℕ) (t : ℤ) : Fin 3 → ℤ :=
  ![entry (n+2) t * (n+2-t)*(n+1-t), entry (n+2) t * (n+2-t)*t,
    entry (n+2) t * t*(t-1)]

theorem scaled_row (n : ℕ) (t : ℤ) :
    (fun i => row n t i * ((n+1)*(n+2))) = quadRow n t := by
  funext i
  fin_cases i
  · simpa [row,quadRow] using scale₀ n t
  · simpa [row,quadRow] using scale₁ n t
  · simpa [row,quadRow] using scale₂ n t

theorem det_scaled (n : ℕ) (k : ℤ) : D n k (k+1) (k+2) * (((n:ℤ)+1)*(n+2))^3 =
    entry (n+2) k * entry (n+2) (k+1) * entry (n+2) (k+2) * (2*(n+1)^2*(n+2)) := by
  let d : ℤ := (n+1)*(n+2)
  calc
    _ = det3 (fun i => row n k i * d) (fun i => row n (k+1) i * d)
          (fun i => row n (k+2) i * d) := by unfold D det3 d; ring
    _ = _ := by
      dsimp only [d]
      rw [scaled_row, scaled_row, scaled_row]
      simp [det3,quadRow]
      ring

theorem triple_card (n k : ℕ) : Fintype.card (BaxterTriple n k) = CGHK n k := by
  have det := det_scaled n (k : ℤ)
  rw [← walk_card_det n _ _ _ (by omega) (by omega)] at det
  have b : ∀ j : ℕ, entry (n+2) j = ((n+2).choose j : ℤ) := by intro j; simp [entry]
  rw [b, ← Nat.cast_add_one, b, show (k:ℤ)+2 = ↑(k+2) by simp, b] at det
  change (Nat.card (BaxterTriple n k) : ℤ) * _ = _ at det
  have c2 := congrArg (fun a : ℕ => (a:ℤ)) (Nat.add_one_mul_choose_eq (n+1) 1)
  simp only [Nat.choose_one_right, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at c2
  have num : ((Nat.card (BaxterTriple n k) : ℤ) * ((n+2)*((n+2).choose 2 : ℤ))) =
      ((n+2).choose k : ℤ) * (n+2).choose (k+1) * (n+2).choose (k+2) := by
    apply mul_right_cancel₀ (show (2*((n:ℤ)+1)^2*(n+2)) ≠ 0 by positivity)
    linear_combination det - (Nat.card (BaxterTriple n k) : ℤ) * ((n:ℤ)+1)^2*(n+2)^2*c2
  have natnum : Nat.card (BaxterTriple n k) * ((n+2)*(n+2).choose 2) =
      (n+2).choose k * (n+2).choose (k+1) * (n+2).choose (k+2) := by exact_mod_cast num
  have pos : 0 < (n+2)*(n+2).choose 2 := Nat.mul_pos (by omega) (Nat.choose_pos (by omega))
  rw [CGHK, ← natnum, Nat.mul_div_cancel _ pos, Nat.card_eq_fintype_card]

end Baxter
