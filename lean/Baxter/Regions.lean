module
public import Baxter.Ordinal
/-! Computational and formal verification sources.
A pair of boundary paths is stored by its two Ferrers regions in the grid of
the two chains. A cell is identified by its two original labels. -/
@[expose] public section
namespace Baxter

def ClosedRegions {n} (c : Fin n → Bool) (T : Table n) : Prop :=
  (∀ a b, rel T a b → c a ≠ c b) ∧
  ∀ u a b v, c u = c a → u ≤ a → rel T a b → b ≤ v → c v = c b → rel T u v

abbrev RegionTriple (n : ℕ) := (c : Fin n → Bool) × {T : Table n // ClosedRegions c T}

noncomputable def crossTable {n} (P : OrderedPoset n) (c : Fin n → Bool) : Table n :=
  tableOf fun a b => Lt P a b ∧ c a ≠ c b

@[simp] theorem rel_cross {n} (P : OrderedPoset n) (c) (a b) :
    rel (crossTable P c) a b ↔ Lt P a b ∧ c a ≠ c b :=
  rel_tableOf (fun _ _ h => rel_lt h.1) a b

theorem cross_closed {n} {P : OrderedPoset n} {c} (h : Proper P c) :
    ClosedRegions c (crossTable P c) := by
  constructor
  · intro a b e; exact ((rel_cross P c a b).mp e).2
  intro u a b v eua ua ab bv evb
  obtain ⟨ltab,ne⟩ := (rel_cross P c a b).mp ab
  apply (rel_cross P c u v).mpr
  refine ⟨?_, by simpa [eua,evb] using ne⟩
  have ub : Lt P u b := by
    rcases ua.eq_or_lt with he|hl
    · exact he ▸ ltab
    · exact P.2.1 _ _ _ (same_chain h hl eua) ltab
  rcases bv.eq_or_lt with he|hl
  · exact he ▸ ub
  · exact P.2.1 _ _ _ ub (same_chain h hl evb.symm)

def regionRel {n} (c : Fin n → Bool) (T : Table n) (a b : Fin n) :=
  (a < b ∧ c a = c b) ∨ rel T a b

theorem bool_two (x y z : Bool) : x ≠ y → y ≠ z → x = z := by decide +revert

noncomputable def recover {n} {c : Fin n → Bool} {T : Table n} (h : ClosedRegions c T) :
    OrderedPoset n := makePoset (regionRel c T)
  (by rintro a b (same|cross); exact same.1; exact rel_lt cross)
  (by
    intro a b v ab bv
    have nat {u w} : regionRel c T u w → u < w := fun e => e.elim And.left rel_lt
    by_cases eq : c a = c v
    · exact Or.inl ⟨lt_trans (nat ab) (nat bv),eq⟩
    rcases ab with ⟨hab,e⟩|ab <;> rcases bv with ⟨hbv,f⟩|bv
    · exact (eq (e.trans f)).elim
    · exact Or.inr (h.2 a b v v e hab.le bv le_rfl rfl)
    · exact Or.inr (h.2 a a b v rfl le_rfl ab hbv.le f.symm)
    · have ne₁ := h.1 _ _ ab
      have ne₂ := h.1 _ _ bv
      exact (eq (bool_two _ _ _ ne₁ ne₂)).elim)
  (by
    intro a b v ab bv
    by_cases e : c a = c b
    · exact Or.inl (Or.inl ⟨ab,e⟩)
    by_cases f : c b = c v
    · exact Or.inr (Or.inl (Or.inl ⟨bv,f⟩))
    exact Or.inr (Or.inr (Or.inl ⟨lt_trans ab bv,bool_two _ _ _ e f⟩)))

theorem recover_proper {n} {c : Fin n → Bool} {T : Table n} (h : ClosedRegions c T) :
    Proper (recover h) c := by
  intro a b e eq
  rcases lt_or_gt_of_ne e.ne with hl|hl
  · exact e.2.1 ((lt_make).mpr (show regionRel c T a b from Or.inl ⟨hl,eq⟩))
  · exact e.2.2 ((lt_make).mpr (show regionRel c T b a from Or.inl ⟨hl,eq.symm⟩))

theorem recover_cross {n} {P : OrderedPoset n} {c} (h : Proper P c) :
    recover (cross_closed h) = P := by
  ext a b
  simp only [recover,lt_make,regionRel,rel_cross]
  constructor
  · rintro (⟨l,e⟩|⟨l,_⟩)
    · exact same_chain h l e
    · exact l
  · intro e
    by_cases eq : c a = c b
    · exact Or.inl ⟨rel_lt e,eq⟩
    · exact Or.inr ⟨e,eq⟩

theorem cross_recover {n} {c : Fin n → Bool} {T : Table n} (h : ClosedRegions c T) :
    crossTable (recover h) c = T := by
  ext ⟨⟨a,b⟩,hab⟩
  suffices hh : rel (crossTable (recover h) c) a b ↔ rel T a b by simpa [rel,hab] using hh
  simp only [rel_cross,recover,lt_make,regionRel]
  have := h.1 a b
  tauto

noncomputable def regionEquiv (n : ℕ) : TwoChainPart n ≃ RegionTriple n where
  toFun := fun ⟨P,c,h⟩ => ⟨c,crossTable P c,cross_closed h⟩
  invFun := fun ⟨c,_,h⟩ => ⟨recover h,c,recover_proper h⟩
  left_inv := by
    rintro ⟨P,c,h⟩
    apply Sigma.ext (recover_cross h)
    have he (d : Fin n → Bool) : Proper (recover (cross_closed h)) d ↔ Proper P d := by
      rw [recover_cross h]
    exact (Subtype.heq_iff_coe_eq he).mpr (show c = c from rfl)
  right_inv := by
    rintro ⟨c,T,h⟩
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext (cross_recover h)))

theorem region_card (n : ℕ) : Nat.card (TwoChainPart n) = Nat.card (RegionTriple n) :=
  Nat.card_congr (regionEquiv n)

end Baxter
