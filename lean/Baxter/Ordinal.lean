module
public import Baxter.Coloring
public import Mathlib.Data.Fintype.Sigma
/-! Computational and formal verification sources. -/
@[expose] public section
namespace Baxter

noncomputable def tableOf {n} (r : Fin n → Fin n → Prop) : Table n := by
  classical
  exact Finset.univ.filter (fun e => r e.1.1 e.1.2)

theorem rel_tableOf {n} {r : Fin n → Fin n → Prop} (h : ∀ a b, r a b → a < b)
    (a b) : rel (tableOf r) a b ↔ r a b := by
  classical
  unfold rel tableOf
  split <;> simp_all
  grind

@[ext] theorem poset_ext {n} {P Q : OrderedPoset n}
    (h : ∀ a b, Lt P a b ↔ Lt Q a b) : P = Q := by
  apply Subtype.ext
  ext ⟨⟨a,b⟩,hab⟩
  simpa [rel,hab] using h a b

noncomputable def makePoset {n} (r : Fin n → Fin n → Prop)
    (nat : ∀ a b, r a b → a < b)
    (tr : ∀ a b c, r a b → r b c → r a c)
    (width : ∀ a b c, a < b → b < c → r a b ∨ r b c ∨ r a c) : OrderedPoset n :=
  ⟨tableOf r, by
    constructor
    · simpa only [rel_tableOf nat] using tr
    · simpa only [rel_tableOf nat] using width⟩

@[simp] theorem lt_make {n r nat tr width} {a b : Fin n} :
    Lt (makePoset r nat tr width) a b ↔ r a b := rel_tableOf nat a b

noncomputable def restrict {n k} (P : OrderedPoset n) (f : Fin k → Fin n) (hf : StrictMono f) :
    OrderedPoset k := makePoset (fun a b => Lt P (f a) (f b))
  (fun _ _ h => hf.lt_iff_lt.mp (rel_lt h))
  (fun _ _ _ => P.2.1 _ _ _) (fun _ _ _ h g => P.2.2 _ _ _ (hf h) (hf g))

def front {n m : ℕ} (hm : m ≤ n) (i : Fin m) : Fin n := ⟨i,by omega⟩
def back (n m : ℕ) (i : Fin (n-m)) : Fin n := ⟨m+i,by omega⟩

noncomputable def head {n} (P : OrderedPoset n) {m} (hm : m ≤ n) :=
  restrict P (front hm) (by intro a b h; exact h)
noncomputable def tail {n} (P : OrderedPoset n) (m : ℕ) :=
  restrict P (back n m) (by intro a b h; exact Nat.add_lt_add_left h m)

def joinedRel {n m} (Q : OrderedPoset m) (R : OrderedPoset (n-m)) (a b : Fin n) : Prop :=
  if ha : a.val < m then
    if hb : b.val < m then Lt Q ⟨a,ha⟩ ⟨b,hb⟩ else True
  else if hb : b.val < m then False else Lt R ⟨a-m,by omega⟩ ⟨b-m,by omega⟩

noncomputable def join {n m} (Q : OrderedPoset m) (R : OrderedPoset (n-m)) : OrderedPoset n :=
  makePoset (joinedRel Q R) (by
    intro a b h
    unfold joinedRel at h
    split at h <;> split at h
    · exact show a.val < b.val from rel_lt (T := Q.val) h
    · exact show a.val < b.val by omega
    · contradiction
    · have z := rel_lt h
      simp only [Fin.lt_def] at z ⊢; omega) (by
    intro a b c ab bc
    by_cases ha : a.val < m <;> by_cases hb : b.val < m <;> by_cases hc : c.val < m <;>
      simp only [joinedRel,ha,hb,hc, dite_true, dite_false] at ab bc ⊢ <;>
      first | exact Q.2.1 _ _ _ ab bc | exact R.2.1 _ _ _ ab bc) (by
    intro a b c ab bc
    unfold joinedRel
    by_cases ha : a.val < m <;> by_cases hb : b.val < m <;> by_cases hc : c.val < m <;>
      simp only [ha,hb,hc, dite_true, dite_false, or_true, true_or, false_or, or_false] <;>
      first | exact Q.2.2 _ _ _ ab bc |
        exact R.2.2 _ _ _ (by simp only [Fin.lt_def] at *; omega) (by simp only [Fin.lt_def] at *; omega) |
        (simp only [Fin.lt_def] at *; omega))

@[simp] theorem head_join {n m} (h : m ≤ n) (Q : OrderedPoset m) (R : OrderedPoset (n-m)) :
    head (join Q R) h = Q := by
  ext a b
  simp [head, restrict, joinedRel, join,front]

@[simp] theorem tail_join {n m} (Q : OrderedPoset m) (R : OrderedPoset (n-m)) :
    tail (join Q R) m = R := by
  ext a b
  simp [tail, restrict, joinedRel, join,back]

theorem cut_join {n m} (Q : OrderedPoset m) (R : OrderedPoset (n-m)) :
    Cut (join Q R) m := by
  intro a b ha hb
  simp [join,joinedRel,ha,not_lt.mpr hb]

theorem join_parts {n m} (P : OrderedPoset n) (h : m ≤ n) (cut : Cut P m) :
    join (head P h) (tail P m) = P := by
  ext a b
  by_cases ha : a.val < m <;> by_cases hb : b.val < m
  · simp [join,joinedRel,ha,hb,head,restrict,front]
  · simp [join,joinedRel,ha,hb,cut a b ha (le_of_not_gt hb)]
  · have e : ¬ Lt P a b := fun g => ha (lt_trans (rel_lt g) hb)
    simp [join,joinedRel,ha,hb,e]
  · simp [join,joinedRel,ha,hb,tail,restrict,back,Nat.add_sub_of_le (le_of_not_gt ha),
        Nat.add_sub_of_le (le_of_not_gt hb)]

theorem cut_head {n m k} (P : OrderedPoset n) (h : m ≤ n) (hm : Cut P m) (hk : k ≤ m) :
    Cut (head P h) k ↔ Cut P k := by
  constructor
  · intro hc a b ha hb
    by_cases hbm : b.val < m
    · have hh := hc ⟨a,lt_of_lt_of_le ha hk⟩ ⟨b,hbm⟩ ha hb
      simpa only [head,restrict,lt_make,front] using hh
    · exact hm a b (lt_of_lt_of_le ha hk) (le_of_not_gt hbm)
  · intro hc a b ha hb
    simpa only [head,restrict,lt_make] using hc (front h a) (front h b) ha hb

theorem cut_end {n} (P : OrderedPoset n) : Cut P n := by intro a b ha hb; omega

noncomputable def firstCut {n} (hn : 0 < n) (P : OrderedPoset n) : ℕ := by
  classical
  exact Nat.find (show ∃ m, 0 < m ∧ Cut P m from ⟨n,hn,cut_end P⟩)

theorem first_spec {n} (hn : 0 < n) (P : OrderedPoset n) :
    (0 < firstCut hn P ∧ Cut P (firstCut hn P)) ∧
    ∀ m, 0 < m → Cut P m → firstCut hn P ≤ m := by
  classical
  unfold firstCut
  let ex : ∃ m, 0 < m ∧ Cut P m := ⟨n,hn,cut_end P⟩
  exact ⟨Nat.find_spec ex,fun m hm h => Nat.find_min' ex ⟨hm,h⟩⟩

theorem first_le {n} (hn : 0 < n) (P : OrderedPoset n) : firstCut hn P ≤ n :=
  (first_spec hn P).2 n hn (cut_end P)

theorem first_indec {n} (hn : 0 < n) (P : OrderedPoset n) :
    OrdinalIndecomposable (head P (first_le hn P)) := by
  have hs := first_spec hn P
  refine ⟨hs.1.1, fun k hk hlt cut => ?_⟩
  exact (not_le_of_gt hlt) (hs.2 k hk ((cut_head P _ hs.1.2 hlt.le).mp cut))

theorem first_join {n m} (hn : 0 < n) (hm : m ≤ n) (Q : OrdinalFactor m)
    (R : OrderedPoset (n-m)) : firstCut hn (join Q.val R) = m := by
  let P := join Q.val R
  have hc : Cut P m := cut_join _ _
  have hs := first_spec hn P
  have le := hs.2 m Q.property.1 hc
  apply le_antisymm le
  by_contra! e
  have h := (cut_head P hm hc le).mpr hs.1.2
  rw [show head P hm = Q.val from head_join hm _ _] at h
  exact Q.property.2 _ hs.1.1 e h

noncomputable def firstIndex {n} (hn : 0 < n) (P : OrderedPoset n) : Fin (n+1) :=
  ⟨firstCut hn P, Nat.lt_succ_of_le (first_le hn P)⟩

noncomputable def cutFiber {n} (hn : 0 < n) (m : Fin (n+1)) :
    {P : OrderedPoset n // firstIndex hn P = m} ≃
      OrdinalFactor m × OrderedPoset (n-m) := by
  have hm : m.val ≤ n := by omega
  refine {
    toFun := fun ⟨P,e⟩ => (⟨head P hm, ?_⟩,tail P m)
    invFun := fun ⟨Q,R⟩ => ⟨join Q.val R, Fin.ext (first_join hn hm Q R)⟩
    left_inv := ?_
    right_inv := ?_
  }
  · have he : firstCut hn P = m.val := congrArg Fin.val e
    have spec := (first_spec hn P).1
    rw [he] at spec
    refine ⟨spec.1,fun k hk hlt hcut => ?_⟩
    have le := (first_spec hn P).2 k hk ((cut_head P hm spec.2 hlt.le).mp hcut)
    omega
  · rintro ⟨P,e⟩
    apply Subtype.ext
    apply join_parts
    have he : firstCut hn P = m.val := congrArg Fin.val e
    exact he ▸ (first_spec hn P).1.2
  · rintro ⟨Q,R⟩
    apply Prod.ext
    · exact Subtype.ext (head_join hm _ _)
    · exact tail_join _ _

noncomputable def splitFirst {n} (hn : 0 < n) : OrderedPoset n ≃
    ((m : Fin (n+1)) × OrdinalFactor m × OrderedPoset (n-m)) :=
  (Equiv.sigmaFiberEquiv (firstIndex hn)).symm.trans (Equiv.sigmaCongrRight (cutFiber hn))

theorem ordinal_count {n} (hn : 0 < n) : Fintype.card (OrderedPoset n) =
    ∑ m : Fin (n+1), Fintype.card (OrdinalFactor m) * Fintype.card (OrderedPoset (n-m)) := by
  classical
  simp [Fintype.card_congr (splitFirst hn), Fintype.card_sigma]

theorem span_reachable {n} (P : OrderedPoset n) {u v y : Fin n}
    (e : (incompGraph P).Adj u v) (l : u ≤ y) (r : y ≤ v) :
    (incompGraph P).Reachable u y := by
  rcases l.eq_or_lt with he|hl
  · exact he ▸ SimpleGraph.Reachable.rfl
  rcases r.eq_or_lt with he|hr
  · exact he.symm ▸ e.reachable
  by_cases h : (incompGraph P).Adj u y
  · exact h.reachable
  · have g := interval_edge hl hr e
    exact e.reachable.trans ((not_not.mp (g.not.mp h)).symm.reachable)

theorem adjacent_labels {n} {P : OrderedPoset n} (h : OrdinalIndecomposable P) (a b : Fin n)
    (e : b.val = a.val+1) : (incompGraph P).Reachable a b := by
  classical
  have noncut := h.2 b.val (by omega) b.isLt
  unfold Cut at noncut
  push Not at noncut
  obtain ⟨u,v,hu,hv,missing⟩ := noncut
  have uv : u < v := lt_of_lt_of_le hu hv
  have edge : (incompGraph P).Adj u v :=
    ⟨uv.ne,missing,fun g => (not_lt_of_gt uv) (rel_lt g)⟩
  exact (span_reachable P edge (show u.val ≤ a.val by omega)
    (show a.val ≤ v.val by omega)).symm.trans (span_reachable P edge hu.le hv)

theorem indec_connected {n} {P : OrderedPoset n} (h : OrdinalIndecomposable P) :
    (incompGraph P).Connected := by
  let z : Fin n := ⟨0,h.1⟩
  have walk (v : Fin n) : (incompGraph P).Reachable z v := by
    obtain ⟨j,hj⟩ := v
    induction j with
    | zero => exact SimpleGraph.Reachable.rfl
    | succ j ih => exact (ih (by omega)).trans (adjacent_labels h ⟨j,by omega⟩ _ rfl)
  exact (incompGraph P).connected_iff_exists_forall_reachable.mpr ⟨z,walk⟩

theorem indec_color_count {n} (Q : OrdinalFactor n) :
    Fintype.card {c : Fin n → Bool // Proper Q.val c} = 2 := by
  rw [coloring_card, ((incompGraph Q.val).card_connectedComponent_eq_one_iff.mpr
    (indec_connected Q.property)), pow_one]

end Baxter
