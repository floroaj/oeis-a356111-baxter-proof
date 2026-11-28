module
public import Baxter.Transfer
/-! Computational and formal verification sources. -/
@[expose] public section
namespace Baxter
open PowerSeries

theorem colored_equals_shift : T_ps = series S := by
  ext n; simp only [series,PowerSeries.coeff_mk]
  exact_mod_cast partition_baxter n

theorem nat_convolution (n : ℕ) :
    (∑ m : Fin (n+1), S m * Fintype.card (OrderedPoset (n-m))) + Fintype.card (OrderedPoset n) =
      2 * S n := by
  have h : series S * F_ps + F_ps = series S + series S := by
    rw [← colored_equals_shift]
    linear_combination -uncolored_colored
  have hc := congrArg (coeff n) h
  rw [map_add,map_add,convolution] at hc
  simp only [series,coeff_mk] at hc
  rw [two_mul]
  exact_mod_cast hc

theorem recurrence (n : ℕ) : 2 * Fintype.card (OrderedPoset (n+1)) +
    (∑ i : Fin n, S (i.val+1) * Fintype.card (OrderedPoset (n-i.val))) = S (n+1) := by
  have h := nat_convolution (n+1)
  rw [Fin.sum_univ_succ] at h
  simp only [Fin.val_zero,Nat.sub_zero,Fin.val_succ,Nat.add_sub_add_right] at h
  rw [Fin.sum_univ_castSucc] at h
  simp only [Fin.val_last,Fin.val_castSucc,Nat.sub_self,small_posets.1,mul_one] at h
  have one : S 0 = 1 := small_baxter.1
  rw [one,one_mul] at h
  let f := Fintype.card (OrderedPoset (n+1))
  let s := ∑ i : Fin n, S (i.val+1) * Fintype.card (OrderedPoset (n-i.val))
  change f + (s + S (n+1)) + f = 2*S (n+1) at h
  change 2*f+s = S (n+1)
  omega

def predicted : ℕ → ℕ
  | 0 => 1
  | n+1 => (S (n+1) - ∑ i : Fin n, S (i.val+1) * predicted (n-i.val)) / 2
termination_by n => n
decreasing_by omega

theorem prediction_correct (n : ℕ) : Fintype.card (OrderedPoset n) = predicted n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simpa only [predicted] using small_posets.1
    | succ n =>
      have h := recurrence n
      have he (i : Fin n) : Fintype.card (OrderedPoset (n-i.val)) = predicted (n-i.val) :=
        ih _ (by omega)
      simp_rw [he] at h
      rw [predicted]
      omega

theorem small_predictions : predicted 0 = 1 ∧ predicted 1 = 1 ∧ predicted 2 = 2 ∧
    predicted 3 = 6 ∧ predicted 4 = 23 := by
  simpa only [← prediction_correct] using small_posets

theorem no_odd_closed_walk {n} (P : OrderedPoset n) (v : Fin n) (w : (incompGraph P).Walk v v) :
    Even w.length := by
  apply SimpleGraph.isBipartite_iff_forall_walk_even_length.mp _ v w
  obtain ⟨c,h⟩ := has_coloring P
  exact ⟨fun x => (finTwoEquiv.symm (c x)), fun e eq => h _ _ e (finTwoEquiv.symm.injective eq)⟩

theorem component_interval {n} {P : OrderedPoset n} {x y z : Fin n} (xy : x ≤ y) (yz : y ≤ z)
    (walk : (incompGraph P).Reachable x z) : (incompGraph P).Reachable x y := by
  obtain ⟨p⟩ := walk
  induction p with
  | nil => exact (le_antisymm xy yz) ▸ SimpleGraph.Reachable.rfl
  | @cons x u v edge p ih =>
    by_cases uy : u ≤ y
    · exact edge.reachable.trans (ih uy yz)
    · exact span_reachable P edge xy (le_of_not_ge uy)

theorem indec_iff_connected {n} (P : OrderedPoset n) :
    OrdinalIndecomposable P ↔ (incompGraph P).Connected := by
  refine ⟨indec_connected, fun con => ?_⟩
  obtain ⟨z⟩ := con.nonempty
  refine ⟨Nat.zero_lt_of_lt z.isLt,fun m hm mn cut => ?_⟩
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨m,mn⟩
  have keep {u v : Fin n} (p : (incompGraph P).Walk u v) (hu : u.val < m) : v.val < m := by
    induction p with
    | nil => exact hu
    | @cons u w v edge _ ih =>
      apply ih
      by_contra! hw
      exact edge.2.1 (cut u w hu hw)
  obtain ⟨p⟩ := con a b
  exact (Nat.lt_irrefl m) (keep p hm)

end Baxter
