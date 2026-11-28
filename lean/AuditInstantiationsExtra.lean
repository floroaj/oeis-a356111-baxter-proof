module
import Baxter
/-! Independent verification examples.
Standalone anti-vacuity instantiations against Astra's definitions at
2fe3f97. ZERO native_decide: every computation below is kernel `decide`,
`norm_num`, or Astra's proved `recurrence`. Compile (from lean_proof/):
  lake env lean AuditInstantiationsExtra.lean
OEIS labels {1,2,3} are mapped to Fin 3 labels {0,1,2} by subtracting 1.
OEIS %e lists COVERING relations; the Lean Table stores the full transitive
order, so example 5 also contains the implied pair (1,3) ~ (0,2). -/

namespace Audit356111
open Baxter

/-- Pair literals in `Pair 3 = {p : Fin 3 × Fin 3 // p.1 < p.2}`. -/
def p01 : Pair 3 := ⟨(0, 1), by decide⟩
def p02 : Pair 3 := ⟨(0, 2), by decide⟩
def p12 : Pair 3 := ⟨(1, 2), by decide⟩

/-- The six OEIS %e posets at n = 3 as explicit `OrderedPoset 3` terms:
covers {(1,2)}, {(1,3)}, {(2,3)}, {(1,2),(1,3)}, {(1,2),(2,3)}, {(1,3),(2,3)}. -/
def ex1 : OrderedPoset 3 := ⟨{p01}, by decide⟩
def ex2 : OrderedPoset 3 := ⟨{p02}, by decide⟩
def ex3 : OrderedPoset 3 := ⟨{p12}, by decide⟩
def ex4 : OrderedPoset 3 := ⟨{p01, p02}, by decide⟩
def ex5 : OrderedPoset 3 := ⟨{p01, p12, p02}, by decide⟩
def ex6 : OrderedPoset 3 := ⟨{p02, p12}, by decide⟩

/-- Spot-checks that `Lt` reads the tables as intended (kernel decide). -/
theorem ex_Lt_checks :
    Lt ex1 0 1 ∧ ¬ Lt ex1 0 2 ∧ ¬ Lt ex1 1 2 ∧
    Lt ex5 0 1 ∧ Lt ex5 1 2 ∧ Lt ex5 0 2 ∧
    ¬ Lt ex2 0 1 ∧ Lt ex2 0 2 ∧ ¬ Lt ex2 1 2 := by decide

/-- The six terms are pairwise distinct. -/
theorem ex_distinct : List.Nodup [ex1, ex2, ex3, ex4, ex5, ex6] := by decide

/-- Together with `small_posets` (card = 6), the six distinct terms exhaust
`OrderedPoset 3`: the explicit finset has card 6 and equals `univ`. -/
theorem ex_exhaust :
    ({ex1, ex2, ex3, ex4, ex5, ex6} : Finset (OrderedPoset 3)) = Finset.univ := by
  apply Finset.eq_univ_of_card
  rw [small_posets.2.2.2.1]
  decide

/-- Indecomposability spot-checks: ex1, ex2, ex3 have no interior cut,
while ex4, ex5, ex6 have the displayed cuts. With `ex_exhaust` this gives
exactly i(3) = 3 indecomposables among the six. -/
theorem ex1_indec : OrdinalIndecomposable ex1 := by
  refine ⟨by decide, fun m h1 h2 hc => ?_⟩
  interval_cases m
  · exact absurd (hc 0 2 (by decide) (by decide)) (by decide)
  · exact absurd (hc 1 2 (by decide) (by decide)) (by decide)

theorem ex2_indec : OrdinalIndecomposable ex2 := by
  refine ⟨by decide, fun m h1 h2 hc => ?_⟩
  interval_cases m
  · exact absurd (hc 0 1 (by decide) (by decide)) (by decide)
  · exact absurd (hc 1 2 (by decide) (by decide)) (by decide)

theorem ex3_indec : OrdinalIndecomposable ex3 := by
  refine ⟨by decide, fun m h1 h2 hc => ?_⟩
  interval_cases m
  · exact absurd (hc 0 1 (by decide) (by decide)) (by decide)
  · exact absurd (hc 0 2 (by decide) (by decide)) (by decide)

theorem ex4_cut : Cut ex4 1 := by
  intro a b ha hb
  fin_cases a <;> fin_cases b <;> simp at ha hb <;> decide

theorem ex5_cut : Cut ex5 1 := by
  intro a b ha hb
  fin_cases a <;> fin_cases b <;> simp at ha hb <;> decide

theorem ex6_cut : Cut ex6 2 := by
  intro a b ha hb
  fin_cases a <;> fin_cases b <;> simp at ha hb <;> decide

/-- Baxter values B_0..B_5 directly in the kernel (extends Astra's
`small_baxter`, which stops at B_4 and omits B_0). -/
theorem audit_baxter_values :
    B 0 = 1 ∧ B 1 = 1 ∧ B 2 = 2 ∧ B 3 = 6 ∧ B 4 = 22 ∧ B 5 = 92 := by decide

/-- Shifted values S_n = B_{n+1} used by the recurrence. -/
theorem audit_S_values :
    S 0 = 1 ∧ S 1 = 2 ∧ S 2 = 6 ∧ S 3 = 22 ∧ S 4 = 92 ∧ S 5 = 422 := by decide

/-- Poset counts f_0..f_4 restated from Astra's kernel `decide`. -/
theorem audit_f0_4 :
    Fintype.card (OrderedPoset 0) = 1 ∧ Fintype.card (OrderedPoset 1) = 1 ∧
    Fintype.card (OrderedPoset 2) = 2 ∧ Fintype.card (OrderedPoset 3) = 6 ∧
    Fintype.card (OrderedPoset 4) = 23 := small_posets

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- f_5 = 102 via Astra's proved `recurrence` at n = 4:
2*f_5 + (S_1*f_4 + S_2*f_3 + S_3*f_2 + S_4*f_1) = S_5, i.e.
2*f_5 + (46 + 36 + 44 + 92) = 422. (Independently brute-forced from the
definition in the audit's Python checker; here this instantiates the proved
recurrence and pins the OEIS offset at n = 5 inside Lean. The raised limits
are only for the definitional unfolding of `OrderedPoset (4+1)` vs
`OrderedPoset 5` instance equality; no `native_decide` is used.) -/
theorem audit_f5 : Fintype.card (OrderedPoset 5) = 102 := by
  have hs : S (4 + 1) = 422 := by decide
  have e : (∑ i : Fin 4, S (i.val + 1) * Fintype.card (OrderedPoset (4 - i.val))) = 218 := by
    have h1 : S 1 = 2 := by decide
    have h2 : S 2 = 6 := by decide
    have h3 : S 3 = 22 := by decide
    have h4 : S 4 = 92 := by decide
    norm_num [Fin.sum_univ_four, h1, h2, h3, h4,
      small_posets.2.1, small_posets.2.2.1,
      small_posets.2.2.2.1, small_posets.2.2.2.2]
  have h : 2 * Fintype.card (OrderedPoset 5) + 218 = 422 := by
    have hh := recurrence 4
    rw [e, hs] at hh
    exact hh
  omega

#print axioms ex1
#print axioms ex_Lt_checks
#print axioms ex_distinct
#print axioms ex_exhaust
#print axioms ex1_indec
#print axioms ex2_indec
#print axioms ex3_indec
#print axioms ex4_cut
#print axioms ex5_cut
#print axioms ex6_cut
#print axioms audit_baxter_values
#print axioms audit_S_values
#print axioms audit_f0_4
#print axioms audit_f5

end Audit356111
