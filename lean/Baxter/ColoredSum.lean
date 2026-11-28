module
public import Baxter.Ordinal
/-! Computational and formal verification sources. -/
@[expose] public section
namespace Baxter

abbrev Col {n} (P : OrderedPoset n) := {c : Fin n → Bool // Proper P c}

theorem proper_iff {n} (P : OrderedPoset n) (c : Fin n → Bool) :
    Proper P c ↔ ∀ a b, a < b → c a = c b → Lt P a b := by
  refine ⟨fun h _ _ => same_chain h, ?_⟩
  intro h a b edge eq
  rcases lt_or_gt_of_ne edge.ne with hab|hab
  · exact edge.2.1 (h _ _ hab eq)
  · exact edge.2.2 (h _ _ hab eq.symm)

def paste {n m} (f : Fin m → Bool) (g : Fin (n-m) → Bool) (v : Fin n) :=
  if hv : v.val < m then f ⟨v,hv⟩ else g ⟨v-m,by omega⟩

noncomputable def colJoin {n m} (hm : m ≤ n) (Q : OrderedPoset m) (R : OrderedPoset (n-m)) :
    Col (join Q R) ≃ Col Q × Col R := by
  refine {
    toFun := fun ⟨c,h⟩ => (⟨c ∘ front hm, ?_⟩,⟨c ∘ back n m, ?_⟩)
    invFun := fun ⟨f,g⟩ => ⟨paste f.val g.val,?_⟩
    left_inv := ?_
    right_inv := ?_
  }
  · apply (proper_iff ..).mpr
    intro a b ab eq
    have e := same_chain h (a := front hm a) (b := front hm b) (by exact ab) eq
    simpa [join,joinedRel,front] using e
  · apply (proper_iff ..).mpr
    intro a b ab eq
    have e := same_chain h (a := back n m a) (b := back n m b) (Nat.add_lt_add_left ab m) eq
    simpa [join,joinedRel,back] using e
  · apply (proper_iff ..).mpr
    intro a b ab eq
    by_cases ha : a.val < m <;> by_cases hb : b.val < m <;>
      simp [join,joinedRel,ha,hb,paste] at eq ⊢
    · exact same_chain f.property ab eq
    · exact (ha (lt_trans ab hb)).elim
    · exact same_chain g.property (by change a.val-m < b.val-m; omega) eq
  · rintro ⟨c,h⟩
    apply Subtype.ext; funext v
    by_cases hv : v.val < m
    · simp [paste,hv,front]
    · simp [paste,hv,back,Nat.add_sub_of_le (le_of_not_gt hv)]
  · rintro ⟨f,g⟩
    apply Prod.ext <;> apply Subtype.ext <;> funext v
    · simp [paste,front]
    · simp [paste,back]

theorem count_col_join {n m} (hm : m ≤ n) (Q : OrderedPoset m) (R : OrderedPoset (n-m)) :
    Fintype.card (Col (join Q R)) = Fintype.card (Col Q) * Fintype.card (Col R) := by
  rw [Fintype.card_congr (colJoin hm Q R), Fintype.card_prod]

theorem colored_count {n} (hn : 0 < n) : Fintype.card (TwoChainPart n) =
    ∑ m : Fin (n+1), (2 * Fintype.card (OrdinalFactor m)) * Fintype.card (TwoChainPart (n-m)) := by
  classical
  calc
    _ = ∑ P : OrderedPoset n, Fintype.card (Col P) := Fintype.card_sigma
    _ = ∑ x : ((m : Fin (n+1)) × OrdinalFactor m × OrderedPoset (n-m)),
          Fintype.card (Col ((splitFirst hn).symm x)) :=
      (Equiv.sum_comp (splitFirst hn).symm _).symm
    _ = ∑ m : Fin (n+1), ∑ Q : OrdinalFactor m, ∑ R : OrderedPoset (n-m),
          Fintype.card (Col (join Q.val R)) := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl; intro m _
      rw [Fintype.sum_prod_type]; rfl
    _ = _ := by
      apply Finset.sum_congr rfl; intro m _
      have hm : m.val ≤ n := by omega
      simp [count_col_join hm, indec_color_count, Fintype.card_sigma, Finset.mul_sum,
        Nat.mul_left_comm, Nat.mul_assoc]

end Baxter
