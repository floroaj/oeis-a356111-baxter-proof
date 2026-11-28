module
public import Baxter.Regions
/-! Computational and formal verification sources.
The ordered labels in each color class are the grid coordinates. Individual
paths are recorded by nondecreasing numbers of north steps before each east step. -/
@[expose] public section
namespace Baxter
variable {n : ℕ}
abbrev East (c : Fin n → Bool) := {v : Fin n // c v = true}
abbrev North (c : Fin n → Bool) := {v : Fin n // c v = false}
def below {α : Type*} [Fintype α] [LinearOrder α] (x : α) : ℕ :=
  (Finset.univ.filter (· < x)).card

theorem in_initial {α : Type*} [Fintype α] [LinearOrder α]
    (s : Finset α) (init : ∀ x y, x ≤ y → y ∈ s → x ∈ s) (x : α) :
    x ∈ s ↔ below x < s.card := by
  constructor
  · intro hx
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
    · intro y hy; exact init _ _ (Finset.mem_filter.mp hy).2.le hx
    · intro eq; have h := eq.symm ▸ hx
      simpa using (show x ∈ Finset.univ.filter (· < x) from h)
  · intro h
    by_contra missing
    have sub : s ⊆ Finset.univ.filter (· < x) := by
      intro y hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_of_not_ge (fun le => missing (init _ _ le hy))⟩
    exact (not_le_of_gt h) (Finset.card_le_card sub)

theorem below_orderIso {α : Type*} [Fintype α] [LinearOrder α] (i : Fin (Fintype.card α)) :
    below (Fintype.orderIsoFinOfCardEq α rfl i) = i.val := by
  let e := (Fintype.orderIsoFinOfCardEq α rfl).symm
  have hh : (Finset.univ.filter (· < e.symm i)).map e.toOrderEmbedding.toEmbedding = Finset.Iio i := by
    ext j
    simp only [Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_Iio]
    constructor
    · rintro ⟨x,h,rfl⟩
      exact (e.lt_iff_lt.mpr h).trans_le (by simp)
    · intro h; exact ⟨e.symm j,e.symm.lt_iff_lt.mpr h,e.apply_symm_apply _⟩
  change (Finset.univ.filter (· < e.symm i)).card = i.val
  rw [← Finset.card_map (f := e.toOrderEmbedding.toEmbedding), hh, Fin.card_Iio]

theorem card_below {α : Type*} [Fintype α] [LinearOrder α] (h : ℕ) (le : h ≤ Fintype.card α) :
    (Finset.univ.filter (fun x : α => below x < h)).card = h := by
  let e := (Fintype.orderIsoFinOfCardEq α rfl).symm
  have hh : (Finset.univ.filter (fun x : α => below x < h)).map e.toOrderEmbedding.toEmbedding =
      (Finset.univ.filter fun i : Fin (Fintype.card α) => i.val < h) := by
    ext i
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x,hx,rfl⟩
      have he : below x = (e x).val := by
        simpa [e] using below_orderIso (α := α) (e x)
      exact he ▸ hx
    · intro hx
      exact ⟨e.symm i, by rw [show below (e.symm i) = i.val from below_orderIso i]; exact hx, e.apply_symm_apply i⟩
  have card := congrArg Finset.card hh
  rw [Finset.card_map] at card
  rw [card]
  rw [Fin.card_filter_val_lt, min_eq_right le]

def middle (c : Fin n → Bool) (a : East c) : ℕ :=
  (Finset.univ.filter (fun b : North c => b.val < a.val)).card

def isPath (c : Fin n → Bool) (h : East c → ℕ) : Prop :=
  Monotone h ∧ ∀ a, h a ≤ Fintype.card (North c)

abbrev ColumnTriple (n : ℕ) := (c : Fin n → Bool) × {p : (East c → ℕ) × (East c → ℕ) //
  isPath c p.1 ∧ isPath c p.2 ∧ ∀ a, p.2 a ≤ middle c a ∧ middle c a ≤ p.1 a}

def rowSet {c : Fin n → Bool} (P : OrderedPoset n) (a : East c) (upper : Bool) : Finset (North c) :=
  Finset.univ.filter (fun b => if upper then ¬ Lt P a.val b.val else Lt P b.val a.val)

theorem row_init {c : Fin n → Bool} {P : OrderedPoset n} (hc : Proper P c)
    (a : East c) (s : Bool) (b d : North c) (bd : b ≤ d) :
    d ∈ rowSet P a s → b ∈ rowSet P a s := by
  rcases bd.eq_or_lt with e|l
  · subst d; exact id
  have t := same_chain hc (a := b.val) (b := d.val) l (b.property.trans d.property.symm)
  cases s <;> simp [rowSet] <;> grind only [P.2.1]

theorem rows_path {c : Fin n → Bool} {P : OrderedPoset n} (hc : Proper P c) (s : Bool) :
    isPath c (fun a => (rowSet P a s).card) := by
  refine ⟨?_,fun _ => Finset.card_le_univ _⟩
  intro a d ad
  apply Finset.card_le_card
  rcases ad.eq_or_lt with e|l
  · subst d; exact Finset.Subset.refl _
  have t := same_chain hc (a := a.val) (b := d.val) l (a.property.trans d.property.symm)
  intro b
  cases s <;> simp [rowSet] <;> grind only [P.2.1]

theorem rows_bound {c : Fin n → Bool} (P : OrderedPoset n) (a : East c) :
    (rowSet P a false).card ≤ middle c a ∧ middle c a ≤ (rowSet P a true).card := by
  constructor <;> apply Finset.card_le_card <;> intro b <;> simp [rowSet]
  · exact rel_lt
  · exact fun l e => (not_lt_of_gt l) (rel_lt e)

def toColumns {n} : TwoChainPart n → ColumnTriple n
  | ⟨P,c,hc⟩ => ⟨c,⟨fun a => (rowSet P a true).card,fun a => (rowSet P a false).card⟩,
      rows_path hc true,rows_path hc false,rows_bound P⟩

theorem below_mono {α : Type*} [Fintype α] [LinearOrder α] : Monotone (below (α := α)) := by
  intro a b le
  apply Finset.card_le_card
  intro x hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_of_lt_of_le (Finset.mem_filter.mp hx).2 le⟩

theorem below_middle {c : Fin n → Bool} (a : East c) (b : North c) :
    below b < middle c a ↔ b.val < a.val := by
  let s := Finset.univ.filter (fun d : North c => d.val < a.val)
  have hi : ∀ x y : North c, x ≤ y → y ∈ s → x ∈ s := by
    intro x y xy hy; simp [s] at hy ⊢; exact lt_of_le_of_lt xy hy
  simpa [middle,s] using (in_initial s hi b).symm

def cells {c : Fin n → Bool} (U L : East c → ℕ) (a b : Fin n) : Prop :=
  (∃ (ea : c a = true) (nb : c b = false), U ⟨a,ea⟩ ≤ below (⟨b,nb⟩ : North c)) ∨
  (∃ (na : c a = false) (eb : c b = true), below (⟨a,na⟩ : North c) < L ⟨b,eb⟩)

theorem cell_lt {c : Fin n → Bool} {U L : East c → ℕ}
    (bound : ∀ a, L a ≤ middle c a ∧ middle c a ≤ U a) {a b} :
    cells U L a b → a < b := by
  rintro (⟨ha,hb,h⟩|⟨ha,hb,h⟩)
  · have no : ¬ b < a := fun e => (not_lt_of_ge ((bound _).2.trans h))
        ((below_middle (⟨a,ha⟩ : East c) ⟨b,hb⟩).mpr e)
    exact lt_of_le_of_ne (le_of_not_gt no) (by intro eq; subst b; exact Bool.noConfusion (ha.symm.trans hb))
  · exact (below_middle (⟨b,hb⟩ : East c) ⟨a,ha⟩).mp (lt_of_lt_of_le h (bound _).1)

theorem cells_closed {c : Fin n → Bool} {U L : East c → ℕ}
    (u : isPath c U) (l : isPath c L) (h : ∀ a, L a ≤ middle c a ∧ middle c a ≤ U a) :
    ClosedRegions c (tableOf (cells U L)) := by
  have r := rel_tableOf (fun _ _ => cell_lt h)
  constructor
  · intro a b e eq
    rcases (r _ _).mp e with ⟨ha,hb,_⟩|⟨ha,hb,_⟩ <;> simp_all
  intro i a b j ei ia e bj ej
  apply (r _ _).mpr
  rcases (r _ _).mp e with ⟨ha,hb,ab⟩|⟨ha,hb,ab⟩
  · exact Or.inl ⟨ei.trans ha,ej.trans hb,
      (u.1 (show (⟨i,ei.trans ha⟩ : East c) ≤ ⟨a,ha⟩ from ia)).trans
      (ab.trans (below_mono (show (⟨b,hb⟩ : North c) ≤ ⟨j,ej.trans hb⟩ from bj)))⟩
  · exact Or.inr ⟨ei.trans ha,ej.trans hb,
      lt_of_le_of_lt (below_mono (show (⟨i,ei.trans ha⟩ : North c) ≤ ⟨a,ha⟩ from ia))
        (lt_of_lt_of_le ab (l.1 (show (⟨b,hb⟩ : East c) ≤ ⟨j,ej.trans hb⟩ from bj)))⟩

noncomputable def fromColumns {n} : ColumnTriple n → TwoChainPart n
  | ⟨c,⟨_U,_L⟩,u,l,b⟩ => ⟨recover (cells_closed u l b),c,recover_proper (cells_closed u l b)⟩

theorem rows_recover {c : Fin n → Bool} {U L : East c → ℕ}
    (u : isPath c U) (l : isPath c L) (h : ∀ a, L a ≤ middle c a ∧ middle c a ≤ U a)
    (a : East c) (s : Bool) :
    (rowSet (recover (cells_closed u l h)) a s).card = if s then U a else L a := by
  let v := if s then U a else L a
  have e : rowSet (recover (cells_closed u l h)) a s =
      Finset.univ.filter (fun b : North c => below b < v) := by
    ext b
    cases s <;> simp [rowSet,recover,regionRel,rel_tableOf (fun _ _ => cell_lt h),cells,
      a.property,b.property,v]
  rw [e]
  exact card_below _ (by cases s <;> simp [v,l.2,u.2])

theorem cells_rows {c : Fin n → Bool} {P : OrderedPoset n} (h : Proper P c) :
    tableOf (cells (c := c) (fun a => (rowSet P a true).card) (fun a => (rowSet P a false).card))
      = crossTable P c := by
  ext ⟨⟨i,j⟩,ij⟩
  suffices hh : cells (c := c) (fun a => (rowSet P a true).card) (fun a => (rowSet P a false).card) i j
      ↔ Lt P i j ∧ c i ≠ c j by simpa [tableOf,crossTable] using hh
  by_cases ei : c i = true <;> by_cases ej : c j = true
  · simp [cells,ei,ej]
  · have nj : c j = false := by simpa using ej
    have z := in_initial _ (row_init h (⟨i,ei⟩ : East c) true) (⟨j,nj⟩ : North c)
    simp [rowSet] at z
    simp [cells,ei,nj,rowSet]; by_cases l : Lt P i j <;> simp_all
  · have ni : c i = false := by simpa using ei
    have z := in_initial _ (row_init h (⟨j,ej⟩ : East c) false) (⟨i,ni⟩ : North c)
    simpa [rowSet,cells,ni,ej] using z.symm
  · simp_all [cells]

noncomputable def columnEquiv (n : ℕ) : TwoChainPart n ≃ ColumnTriple n where
  toFun := toColumns
  invFun := fromColumns
  left_inv := by
    rintro ⟨P,c,h⟩
    let e := cells_closed (rows_path h true) (rows_path h false) (rows_bound P)
    have hp : recover e = P := by
      have ht := cells_rows h
      have aux {T : Table n} (ht : T = crossTable P c) (ok : ClosedRegions c T) :
          recover ok = P := by subst T; exact recover_cross h
      exact aux ht e
    apply Sigma.ext hp
    have he (d : Fin n → Bool) : Proper (recover e) d ↔ Proper P d := by rw [hp]
    exact (Subtype.heq_iff_coe_eq he).mpr (show c = c from rfl)
  right_inv := by
    rintro ⟨c,⟨U,L⟩,u,l,h⟩
    dsimp only [fromColumns,toColumns]
    apply Sigma.ext (show c = c from rfl)
    apply heq_of_eq; apply Subtype.ext; apply Prod.ext <;> funext a
    · exact rows_recover u l h a true
    · exact rows_recover u l h a false

theorem column_card (n : ℕ) : Nat.card (TwoChainPart n) = Nat.card (ColumnTriple n) :=
  Nat.card_congr (columnEquiv n)

end Baxter
