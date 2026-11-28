module
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Tactic

/-! Computational and formal verification sources. -/
@[expose] public section
namespace Baxter

abbrev Pair (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}
abbrev Table (n : ℕ) := Finset (Pair n)

def rel {n} (T : Table n) (a b : Fin n) : Prop :=
  if h : a < b then ⟨(a,b), h⟩ ∈ T else False

instance {n} (T : Table n) (a b : Fin n) : Decidable (rel T a b) := by
  unfold rel; split <;> infer_instance

theorem rel_lt {n} {T : Table n} {a b} (h : rel T a b) : a < b := by
  unfold rel at h; split at h <;> simp_all

def Valid {n} (T : Table n) : Prop :=
  (∀ a b c, rel T a b → rel T b c → rel T a c) ∧
  (∀ a b c, a < b → b < c → rel T a b ∨ rel T b c ∨ rel T a c)

instance {n} (T : Table n) : Decidable (Valid T) := by unfold Valid; infer_instance

abbrev OrderedPoset (n : ℕ) := {T : Table n // Valid T}
abbrev Lt {n} (P : OrderedPoset n) := rel P.1

def Cut {n} (P : OrderedPoset n) (m : ℕ) : Prop :=
  ∀ a b : Fin n, a.val < m → m ≤ b.val → Lt P a b

def OrdinalIndecomposable {n} (P : OrderedPoset n) : Prop :=
  0 < n ∧ ∀ m, 0 < m → m < n → ¬ Cut P m

abbrev OrdinalFactor (n : ℕ) := {P : OrderedPoset n // OrdinalIndecomposable P}

def incompGraph {n} (P : OrderedPoset n) : SimpleGraph (Fin n) where
  Adj a b := a ≠ b ∧ ¬ Lt P a b ∧ ¬ Lt P b a
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨by simp⟩

def Proper {n} (P : OrderedPoset n) (c : Fin n → Bool) : Prop :=
  ∀ a b, (incompGraph P).Adj a b → c a ≠ c b

abbrev TwoChainPart (n : ℕ) := (P : OrderedPoset n) × {c : Fin n → Bool // Proper P c}

noncomputable instance {n} (P : OrderedPoset n) : Fintype {c : Fin n → Bool // Proper P c} :=
  Fintype.ofFinite _
noncomputable instance {n} : Fintype (OrdinalFactor n) := Fintype.ofFinite _

theorem same_chain {n} {P : OrderedPoset n} {c} (hc : Proper P c) {a b : Fin n}
    (hab : a < b) (he : c a = c b) : Lt P a b := by
  by_contra h
  exact hc a b ⟨ne_of_lt hab, h, fun h' => (not_lt_of_gt hab) (rel_lt h')⟩ he

theorem interval_edge {n} {P : OrderedPoset n} {a b c : Fin n}
    (hab : a < b) (hbc : b < c) (e : (incompGraph P).Adj a c) :
    (incompGraph P).Adj a b ↔ ¬ (incompGraph P).Adj b c := by
  have h₁ := P.2.2 a b c hab hbc
  have h₂ := P.2.1 a b c
  have h₃ : ¬ Lt P b a := fun h => (not_lt_of_gt hab) (rel_lt h)
  have h₄ : ¬ Lt P c b := fun h => (not_lt_of_gt hbc) (rel_lt h)
  change a ≠ c ∧ ¬ Lt P a c ∧ ¬ Lt P c a at e
  change (_ ∧ _ ∧ _) ↔ ¬ (_ ∧ _ ∧ _)
  grind only [ne_of_lt]

/-- Four successive vertices with all their nonconsecutive pairs comparable. -/
theorem chord_orientation {n} {P : OrderedPoset n} {a b c d : Fin n}
    (ab : (incompGraph P).Adj a b) (cd : (incompGraph P).Adj c d)
    (ad : Lt P a d ∨ Lt P d a) (bd : Lt P b d ∨ Lt P d b)
    (ac : Lt P a c) : Lt P b d := by
  have tr := P.2.1
  change _ ∧ _ ∧ _ at ab cd
  grind

end Baxter
