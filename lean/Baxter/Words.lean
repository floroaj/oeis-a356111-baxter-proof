module
public import Baxter.Columns
/-! Computational and formal verification sources. -/
@[expose] public section
namespace Baxter
variable {n : ℕ}
abbrev Word (n : ℕ) := Fin n → Bool

def pref (w : Word n) (t : ℕ) := (Finset.univ.filter (fun i : East w => i.val.val < t)).card

theorem pref_as_sum (w : Word n) (t : ℕ) :
    pref w t = ∑ i : Fin n, if w i = true ∧ i.val < t then 1 else 0 := by
  classical
  rw [← Finset.card_filter]
  apply Finset.card_bij (fun i _ => i.val)
  · intro i hi; simpa using And.intro i.property (Finset.mem_filter.mp hi).2
  · intro _ _ _ _ e; exact Subtype.ext e
  · intro j hj; simp at hj; exact ⟨⟨j,hj.1⟩,by simp [hj.2],rfl⟩

theorem north_as_sum (w : Word n) (a : East w) :
    middle w a = ∑ i : Fin n, if w i = false ∧ i < a.val then 1 else 0 := by
  classical
  rw [← Finset.card_filter]
  apply Finset.card_bij (fun i _ => i.val)
  · intro i hi; simpa using And.intro i.property (Finset.mem_filter.mp hi).2
  · intro _ _ _ _ e; exact Subtype.ext e
  · intro j hj; simp at hj; exact ⟨⟨j,hj.1⟩,by simp [hj.2],rfl⟩

theorem rank_middle (w : Word n) (a : East w) : below a + middle w a = a.val.val := by
  change pref w a.val.val + _ = _
  rw [pref_as_sum,north_as_sum,← Finset.sum_add_distrib]
  have e (i : Fin n) : (if w i = true ∧ i.val < a.val.val then 1 else 0) +
      (if w i = false ∧ i < a.val then 1 else 0) = (if i < a.val then 1 else 0 : ℕ) := by
    change (if w i = true ∧ i < a.val then 1 else 0) + _ = _
    cases w i <;> simp
  simp_rw [e]
  rw [← Finset.card_filter]
  exact Fin.card_Iio a.val |>.symm ▸ congrArg Finset.card (by ext; simp)

theorem pref_end (w : Word n) : pref w n = Fintype.card (East w) := by
  simp [pref]

theorem colors_size (w : Word n) : Fintype.card (East w) + Fintype.card (North w) = n := by
  simp only [Fintype.card_subtype]
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun i => w i = true)
  simpa using h

theorem below_strict {α : Type*} [Fintype α] [LinearOrder α] : StrictMono (below (α := α)) := by
  intro a b lt
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
  · intro x hx; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_trans (Finset.mem_filter.mp hx).2 lt⟩
  · intro e
    have hx : a ∈ Finset.univ.filter (· < b) := by simp [lt]
    rw [← e] at hx; simp at hx

theorem below_lt_card {α : Type*} [Fintype α] [LinearOrder α] (a : α) : below a < Fintype.card α :=
  (in_initial Finset.univ (fun _ _ _ _ => Finset.mem_univ _) a).mp (Finset.mem_univ _)

def timing {w : Word n} {h : East w → ℕ} (ok : isPath w h) : East w ↪o Fin n :=
  OrderEmbedding.ofStrictMono (fun a => ⟨below a + h a, by
    have := colors_size w; have := below_lt_card a; have := ok.2 a; omega⟩)
    (by intro a b e; exact Nat.add_lt_add_of_lt_of_le (below_strict e) (ok.1 e.le))

noncomputable def wordOf {w : Word n} (f : East w ↪o Fin n) : Word n := by
  classical
  exact fun i => decide (∃ a, f a = i)

noncomputable def rangeOrder {w : Word n} (f : East w ↪o Fin n) : East w ≃o East (wordOf f) := by
  classical
  let g (a : East w) : East (wordOf f) := ⟨f a,by simp [wordOf]⟩
  have sm : StrictMono g := fun _ _ h => f.strictMono h
  apply StrictMono.orderIsoOfSurjective g sm
  intro i
  obtain ⟨a,ha⟩ := (show ∃ a, f a = i.val by simpa [wordOf] using i.property)
  exact ⟨a,Subtype.ext ha⟩

@[simp] theorem range_val {w : Word n} (f : East w ↪o Fin n) (a) :
    (rangeOrder f a).val = f a := rfl

noncomputable def matchEast (w v : Word n) (h : Fintype.card (East w) = Fintype.card (East v)) :
    East w ≃o East v :=
  (Fintype.orderIsoFinOfCardEq (East w) h).symm.trans (Fintype.orderIsoFinOfCardEq (East v) rfl)

theorem rank_iso {α β : Type*} [Fintype α] [Fintype β] [LinearOrder α] [LinearOrder β]
    (e : α ≃o β) (a : α) : below (e a) = below a := by
  apply Finset.card_bij (fun x _ => e.symm x)
  · intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (e.symm.lt_iff_lt.mpr (Finset.mem_filter.mp hx).2).trans_le (by simp)⟩
  · intro _ _ _ _ h; exact e.symm.injective h
  · intro x hx; exact ⟨e x, Finset.mem_filter.mpr ⟨Finset.mem_univ _,e.lt_iff_lt.mpr
      (Finset.mem_filter.mp hx).2⟩,e.symm_apply_apply _⟩

theorem iso_same {α β : Type*} [Fintype α] [Fintype β] [LinearOrder α] [LinearOrder β]
    (e f : α ≃o β) : e = f := by
  ext x
  exact below_strict.injective ((rank_iso e x).trans (rank_iso f x).symm)

theorem middle_path (w : Word n) : isPath w (middle w) := by
  refine ⟨?_,fun _ => Finset.card_le_univ _⟩
  intro a b ab
  apply Finset.card_le_card
  intro x hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le (Finset.mem_filter.mp hx).2 ab⟩

theorem times_dom {w v : Word n} (e : East w ≃o East v) :
    (∀ t, pref v t ≤ pref w t) ↔ ∀ a, a.val ≤ (e a).val := by
  constructor
  · intro h a
    by_contra! bad
    have := h a.val.val
    change pref v a.val.val ≤ below a at this
    have init : ∀ x y : East v, x ≤ y → y ∈ Finset.univ.filter (fun i : East v => i.val.val < a.val.val) →
        x ∈ Finset.univ.filter (fun i : East v => i.val.val < a.val.val) := by
      intro x y le hy; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_of_le_of_lt le (Finset.mem_filter.mp hy).2⟩
    have z := (in_initial _ init (e a)).mp (Finset.mem_filter.mpr ⟨Finset.mem_univ _,bad⟩)
    rw [rank_iso] at z
    exact (not_lt_of_ge this) z
  · intro h t
    apply Finset.card_le_card_of_injOn (fun a => e.symm a)
    · intro a ha
      have z := h (e.symm a); rw [e.apply_symm_apply] at z
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_of_le_of_lt z (Finset.mem_filter.mp ha).2⟩
    · exact e.symm.injective.injOn

abbrev Same {n} (w : Word n) := {v : Word n // Fintype.card (East w) = Fintype.card (East v)}
abbrev Heights {n} (w : Word n) := {h : East w → ℕ // isPath w h}

noncomputable def getWord {w : Word n} (h : Heights w) : Same w :=
  ⟨wordOf (timing h.property), Fintype.card_congr (rangeOrder (timing h.property)).toEquiv⟩

noncomputable def getHeight {w : Word n} (v : Same w) : Heights w :=
  ⟨fun a => middle v.val (matchEast w v.val v.property a),
    (middle_path v.val).1.comp (matchEast w v.val v.property).monotone,
    fun a => ((middle_path v.val).2 _).trans_eq (by
      have := v.property; have := colors_size w; have := colors_size v.val; omega)⟩

theorem height_timing {w : Word n} (v : Same w) (a : East w) :
    (timing (getHeight v).property a) = (matchEast w v.val v.property a).val := by
  apply Fin.ext
  change below a + middle v.val (matchEast w v.val v.property a) = _
  rw [← rank_iso (matchEast w v.val v.property) a,rank_middle]

noncomputable def heightWord (w : Word n) : Heights w ≃ Same w where
  toFun := getWord
  invFun := getHeight
  left_inv := by
    intro h; apply Subtype.ext; funext a
    change middle (getWord h).val (matchEast w (getWord h).val (getWord h).property a) = h.val a
    let d := matchEast w (getWord h).val (getWord h).property
    have iso : d = rangeOrder (timing h.property) := iso_same _ _
    have pos : (d a).val = timing h.property a :=
      congrArg (fun z : East w ≃o East (getWord h).val => (z a).val) iso
    have e := rank_middle (getWord h).val (d a)
    rw [rank_iso, pos] at e
    exact Nat.add_left_cancel (show below a + middle (getWord h).val (d a) = below a + h.val a from e)
  right_inv := by
    intro v; apply Subtype.ext; funext i
    change wordOf (timing (getHeight v).property) i = v.val i
    by_cases hv : v.val i = true
    · let wit := (matchEast w v.val v.property).symm (⟨i,hv⟩ : East v.val)
      have hi : timing (getHeight v).property wit = i := by simp [wit,height_timing]
      simp [wordOf,hv,show ∃ a, timing (getHeight v).property a = i from ⟨wit,hi⟩]
    · have no : ¬ ∃ a, timing (getHeight v).property a = i := by
        rintro ⟨a,ha⟩; rw [height_timing] at ha
        exact hv (ha ▸ (matchEast _ _ _ a).property)
      simp_all [wordOf]

theorem heights_dom {w : Word n} (v : Same w) :
    (∀ t, pref v.val t ≤ pref w t) ↔ ∀ a, middle w a ≤ (getHeight v).val a := by
  rw [times_dom (matchEast w v.val v.property)]
  apply forall_congr'; intro a
  have h₁ := rank_middle w a
  have h₂ := rank_middle _ (matchEast w v.val v.property a)
  rw [rank_iso] at h₂
  change a.val.val ≤ _ ↔ middle w a ≤ middle v.val (matchEast w v.val v.property a)
  omega

theorem heights_dom_rev {w : Word n} (v : Same w) :
    (∀ t, pref w t ≤ pref v.val t) ↔ ∀ a, (getHeight v).val a ≤ middle w a := by
  let e := matchEast w v.val v.property
  rw [times_dom e.symm]
  change (∀ b : East v.val, b.val ≤ (e.symm b).val) ↔ _
  rw [(e.surjective.forall (p := fun b : East v.val => b.val ≤ (e.symm b).val))]
  apply forall_congr'; intro a
  simp only [OrderIso.symm_apply_apply]
  have h₁ := rank_middle w a
  have h₂ := rank_middle _ (e a)
  rw [rank_iso] at h₂
  change (e a).val.val ≤ _ ↔ middle v.val (e a) ≤ middle w a
  omega

abbrev Three (n : ℕ) := Word n × Word n × Word n
def Nested {n} (t : Three n) := ∀ i, pref t.1 i ≤ pref t.2.1 i ∧ pref t.2.1 i ≤ pref t.2.2 i
abbrev NestedWords (n : ℕ) := {t : Three n // Nested t ∧ pref t.1 n = pref t.2.1 n ∧
    pref t.2.1 n = pref t.2.2 n}

set_option maxHeartbeats 2000000 in
noncomputable def columnsWords (n : ℕ) : ColumnTriple n ≃ NestedWords n := by
  let enc (x : ColumnTriple n) : NestedWords n := by
    obtain ⟨m,⟨u,l⟩,hu,hl,b⟩ := x
    let U := (heightWord m) ⟨u,hu⟩
    let L := (heightWord m) ⟨l,hl⟩
    refine ⟨(U.val,m,L.val),fun t => ⟨(heights_dom U).mpr ?_ t,(heights_dom_rev L).mpr ?_ t⟩,
      by simpa only [pref_end] using U.property.symm,by simpa only [pref_end] using L.property⟩
    · change ∀ a, _ ≤ ((heightWord m).symm ((heightWord m) ⟨u,hu⟩)).val a
      simpa only [Equiv.symm_apply_apply] using fun a => (b a).2
    · change ∀ a, ((heightWord m).symm ((heightWord m) ⟨l,hl⟩)).val a ≤ _
      simpa only [Equiv.symm_apply_apply] using fun a => (b a).1
  let dec (x : NestedWords n) : ColumnTriple n := by
    obtain ⟨⟨u,m,l⟩,ok,um,ml⟩ := x
    let U : Same m := ⟨u,by simpa only [pref_end] using um.symm⟩
    let L : Same m := ⟨l,by simpa only [pref_end] using ml⟩
    refine ⟨m,⟨(getHeight U).val,(getHeight L).val⟩,(getHeight U).property,(getHeight L).property,
      fun a => ⟨(heights_dom_rev L).mp (fun t => (ok t).2) a,
        (heights_dom U).mp (fun t => (ok t).1) a⟩⟩
  refine ⟨enc,dec,?_,?_⟩
  · rintro ⟨m,⟨u,l⟩,hu,hl,b⟩
    apply Sigma.ext (show m = m from rfl); apply heq_of_eq; apply Subtype.ext; apply Prod.ext
    · exact congrArg Subtype.val ((heightWord m).symm_apply_apply ⟨u,hu⟩)
    · exact congrArg Subtype.val ((heightWord m).symm_apply_apply ⟨l,hl⟩)
  · rintro ⟨⟨u,m,l⟩,ok,um,ml⟩
    apply Subtype.ext; apply Prod.ext
    · exact congrArg Subtype.val ((heightWord m).apply_symm_apply ⟨u,by simpa only [pref_end] using um.symm⟩)
    · apply Prod.ext (show m = m from rfl)
      exact congrArg Subtype.val ((heightWord m).apply_symm_apply ⟨l,by simpa only [pref_end] using ml⟩)

end Baxter
