module
public import Baxter.Poset
public import Mathlib.SetTheory.Cardinal.Finite
/-! Computational and formal verification sources. -/
@[expose] public section
namespace Baxter
variable {n : ℕ} {P : OrderedPoset n}


theorem neighbor_chain {a x y : Fin n} (hx : (incompGraph P).Adj a x) (hy : (incompGraph P).Adj a y)
    (hxy : x < y) : Lt P x y := by
  have w := P.2.2
  have h₁ := w a x y
  have h₂ := w x a y
  have h₃ := w x y a
  change _ ∧ _ ∧ _ at hx hy
  rcases lt_trichotomy a x with h|h|h <;> rcases lt_trichotomy a y with q|q|q <;> grind

def On (P : OrderedPoset n) (s : Finset (Fin n)) (c : Fin n → Bool) :=
  ∀ u ∈ s, ∀ v ∈ s, (incompGraph P).Adj u v → c u ≠ c v

theorem extend_color {s : Finset (Fin n)} {x : Fin n} {c : Fin n → Bool}
    (hc : On P (s.erase x) c) (d : Bool) (hd : ∀ y ∈ s, (incompGraph P).Adj x y → d ≠ c y) :
    ∃ c', On P s c' := by
  refine ⟨fun u => if u = x then d else c u, ?_⟩
  intro u hu v hv e
  by_cases h : u = x
  · subst u
    simpa [Ne.symm e.ne] using hd v hv e
  by_cases h' : v = x
  · subst v
    simpa [h] using (hd u hu e.symm).symm
  simpa [h,h'] using hc u (Finset.mem_erase.mpr ⟨h,hu⟩) v (Finset.mem_erase.mpr ⟨h',hv⟩) e

theorem color_subset (P : OrderedPoset n) (s : Finset (Fin n)) : ∃ c, On P s c := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hne : s.Nonempty
    · let m := s.min' hne
      have hm : m ∈ s := s.min'_mem hne
      have hmin (v) (hv : v ∈ s) : m ≤ v := s.min'_le v hv
      by_cases two : ∃ x ∈ s, ∃ y ∈ s, (incompGraph P).Adj m x ∧
          (incompGraph P).Adj m y ∧ x < y
      · obtain ⟨x,hx,y,hy,ex,ey,xy⟩ := two
        obtain ⟨c,hc⟩ := ih (s.erase x) (Finset.erase_ssubset hx)
        apply extend_color hc (c y)
        intro v hv ev
        have lxy := neighbor_chain ex ey xy
        have eyv : (incompGraph P).Adj y v := by
          have tr := P.2.1
          have nvy : ¬ Lt P v y := by
            intro hvy
            by_cases eq : v = m
            · subst v; exact ey.2.1 hvy
            have lmv := neighbor_chain ex.symm ev (lt_of_le_of_ne (hmin v hv) (Ne.symm eq))
            exact ey.2.1 (tr _ _ _ lmv hvy)
          exact ⟨fun e => ev.2.1 (e ▸ lxy), fun l => ev.2.1 (tr _ _ _ lxy l), nvy⟩
        exact hc y (Finset.mem_erase.mpr ⟨ne_of_gt xy,hy⟩) v
          (Finset.mem_erase.mpr ⟨ev.ne.symm,hv⟩) eyv
      · obtain ⟨c,hc⟩ := ih (s.erase m) (Finset.erase_ssubset hm)
        by_cases one : ∃ y ∈ s, (incompGraph P).Adj m y
        · obtain ⟨y,hy,ey⟩ := one
          apply extend_color hc (!c y)
          intro v hv ev
          have e : v = y := by
            rcases lt_trichotomy v y with h|h|h
            · exact (two ⟨v,hv,y,hy,ev,ey,h⟩).elim
            · exact h
            · exact (two ⟨y,hy,v,hv,ey,ev,h⟩).elim
          subst v; cases c y <;> decide
        · exact extend_color hc false fun v hv ev => (one ⟨v,hv,ev⟩).elim
    · have e := Finset.not_nonempty_iff_eq_empty.mp hne
      exact ⟨fun _ => false, by simp [On,e]⟩

theorem has_coloring (P : OrderedPoset n) : ∃ c, Proper P c := by
  obtain ⟨c,h⟩ := color_subset P Finset.univ
  exact ⟨c,fun a b => h a (Finset.mem_univ a) b (Finset.mem_univ b)⟩

theorem flip_edge (a b c d : Bool) (h : a ≠ b) (h' : c ≠ d) :
    (a ^^ c) = (b ^^ d) := by revert h h'; decide +revert

noncomputable def coloringEquiv (P : OrderedPoset n) :
    {c : Fin n → Bool // Proper P c} ≃ ((incompGraph P).ConnectedComponent → Bool) := by
  let base := (has_coloring P).choose
  have ok : Proper P base := (has_coloring P).choose_spec
  refine {
    toFun := fun s C => C.lift (fun v => (s.val v) ^^ (base v)) (fun v w path hp => by
      clear hp
      induction path with
      | nil => rfl
      | cons e _ ih => exact (flip_edge _ _ _ _ (s.property _ _ e) (ok _ _ e)).trans ih)
    invFun := fun f => ⟨fun v => f ((incompGraph P).connectedComponentMk v) ^^ base v, ?_⟩
    left_inv := ?_
    right_inv := ?_
  }
  · intro v w e
    dsimp only
    rw [SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj e]
    have h := ok v w e
    cases f ((incompGraph P).connectedComponentMk w) <;> simp_all
  · intro s; apply Subtype.ext; funext v
    change ((s.val v ^^ base v) ^^ base v) = s.val v
    cases s.val v <;> cases base v <;> rfl
  · intro f; funext C; induction C using SimpleGraph.ConnectedComponent.ind with
    | _ v =>
      change ((f _ ^^ base v) ^^ base v) = f _
      cases f ((incompGraph P).connectedComponentMk v) <;> cases base v <;> rfl

theorem coloring_card (P : OrderedPoset n) :
    Fintype.card {c : Fin n → Bool // Proper P c} =
      2 ^ Nat.card (incompGraph P).ConnectedComponent := by
  classical
  let _ := Fintype.ofFinite (incompGraph P).ConnectedComponent
  rw [Fintype.card_congr (coloringEquiv P), Fintype.card_fun, Fintype.card_bool,
    Nat.card_eq_fintype_card]

end Baxter
