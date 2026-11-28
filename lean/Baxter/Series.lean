module
public import Baxter.ColoredSum
public import Baxter.Determinant
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.Localization.FractionRing
/-! Computational and formal verification sources. -/
@[expose] public section
namespace Baxter
open PowerSeries
noncomputable def series (f : ℕ → ℕ) : PowerSeries ℚ := PowerSeries.mk (fun n => (f n : ℚ))
noncomputable abbrev F_ps := series (fun n => Fintype.card (OrderedPoset n))
noncomputable abbrev I_ps := series (fun n => Fintype.card (OrdinalFactor n))
noncomputable abbrev T_ps := series (fun n => Fintype.card (TwoChainPart n))
noncomputable abbrev B_ps := series B

theorem convolution (a b : ℕ → ℕ) (n : ℕ) :
    coeff n (series a * series b) = ↑(∑ m : Fin (n+1), a m * b (n-m)) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← Fin.sum_univ_eq_sum_range]
  simp [series]

theorem factor_zero : Fintype.card (OrdinalFactor 0) = 0 := by
  let _ : IsEmpty (OrdinalFactor 0) := ⟨fun x => (Nat.lt_irrefl 0) x.property.1⟩
  exact Fintype.card_eq_zero

theorem partition_zero : Fintype.card (TwoChainPart 0) = 1 := by
  have hc (P : OrderedPoset 0) : Fintype.card (Col P) = 1 := by
    obtain ⟨c,h⟩ := has_coloring P
    let _ : Unique (Col P) := ⟨⟨⟨c,h⟩⟩,fun _ => Subsingleton.elim ..⟩
    exact Fintype.card_unique
  rw [Fintype.card_sigma]
  simpa [hc] using small_posets.1

theorem ordinal_series : (1 - I_ps) * F_ps = 1 := by
  rw [sub_mul,one_mul]
  ext n
  rw [map_sub,convolution]
  cases n with
  | zero => simp [series, factor_zero, small_posets.1]
  | succ n =>
    rw [show coeff (n+1) F_ps = (Fintype.card (OrderedPoset (n+1)) : ℚ) by simp [series],
        ← ordinal_count (Nat.succ_pos n), sub_self]
    simp

theorem partition_series : (1 - 2*I_ps) * T_ps = 1 := by
  rw [sub_mul,one_mul,mul_assoc,two_mul]
  ext n
  rw [map_sub,map_add,convolution]
  cases n with
  | zero =>
    simp only [series, coeff_mk, partition_zero]
    norm_num [factor_zero]
  | succ n =>
    have hc := colored_count (Nat.succ_pos n)
    simp only [mul_assoc, ← Finset.mul_sum] at hc

    simp only [series, coeff_mk, coeff_one, Nat.succ_ne_zero, ite_false]
    rw [hc, Nat.cast_mul]
    ring


/-- Eliminating the common series for indecomposables uses no division. -/
theorem uncolored_colored : (T_ps+1)*(2-F_ps) = 2 := by
  linear_combination F_ps * partition_series - (2*T_ps) * ordinal_series

theorem baxter_shift : B_ps = 1 + X * series S := by
  ext n
  cases n with
  | zero => simp [series,B]
  | succ n =>
    simp [series,S]

theorem path_total (n : ℕ) :
    (∑ k : Fin (n+1), Fintype.card (BaxterTriple n k)) = S n := by
  simp [S,B,triple_card,Fin.sum_univ_eq_sum_range]

theorem product_of_partition_card
    (counts : ∀ n, Fintype.card (TwoChainPart n) = S n) :
    (B_ps - 1 + X) * (2-F_ps) = 2*X := by
  have h : T_ps = series S := by ext n; simp [series,counts]
  rw [baxter_shift,← h]
  linear_combination X * uncolored_colored

theorem quotient_of_product (h : (B_ps-1+X)*(2-F_ps) = 2*X) :
    algebraMap (PowerSeries ℚ) (FractionRing (PowerSeries ℚ)) F_ps =
      2 - 2 * algebraMap (PowerSeries ℚ) (FractionRing (PowerSeries ℚ)) X /
        algebraMap (PowerSeries ℚ) (FractionRing (PowerSeries ℚ)) (B_ps-1+X) := by
  let f := algebraMap (PowerSeries ℚ) (FractionRing (PowerSeries ℚ))
  have hn : B_ps-1+X ≠ 0 := by
    rw [baxter_shift]
    have e : 1 + X * series S - 1 + X = X * (series S + 1) := by ring
    rw [e]
    apply mul_ne_zero X_ne_zero
    intro hh
    have := congrArg (coeff 0) hh
    norm_num [series,S,B,CGHK] at this
  have inj := IsFractionRing.injective (PowerSeries ℚ) (FractionRing (PowerSeries ℚ))
  have nz : f (B_ps-1+X) ≠ 0 := fun hz => hn (inj (hz.trans (map_zero f).symm))
  have hh := congrArg f h
  simp only [map_mul,map_sub,map_ofNat] at hh
  change f F_ps = 2 - 2*f X/f (B_ps-1+X)
  apply eq_sub_of_add_eq
  field_simp
  linear_combination -hh

end Baxter
