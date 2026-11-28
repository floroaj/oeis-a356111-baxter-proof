module
public import Baxter.Words
public import Baxter.Series
/-! Computational and formal verification sources. -/
@[expose] public section
namespace Baxter

def compatible {n} (w : Three n) (a b c : ℤ) : Prop :=
  Nested w ∧ (pref w.1 n : ℤ) = a ∧ (pref w.2.1 n : ℤ)+1 = b ∧ (pref w.2.2 n : ℤ)+2 = c

abbrev Trace (n : ℕ) (a b c : ℤ) := {w : Three n // compatible w a b c}
abbrev Move := Bool × Bool × Bool

def snoc3 {n} (w : Three n) (d : Move) : Three (n+1) :=
  (Fin.snoc w.1 d.1, Fin.snoc w.2.1 d.2.1, Fin.snoc w.2.2 d.2.2)

def stepsEquiv (n : ℕ) : (Move × Three n) ≃ Three (n+1) where
  toFun := fun x => snoc3 x.2 x.1
  invFun := fun w => ((w.1 (Fin.last n),w.2.1 (Fin.last n),w.2.2 (Fin.last n)),
    Fin.init w.1,Fin.init w.2.1,Fin.init w.2.2)
  left_inv := by rintro ⟨⟨u,m,l⟩,⟨x,y,z⟩⟩; simp [snoc3]
  right_inv := by rintro ⟨u,m,l⟩; simp [snoc3]

theorem pref_snoc {n} (w : Word n) (d : Bool) (t : ℕ) :
    pref (Fin.snoc w d) t = pref w t + (if n < t then d.toNat else 0) := by
  rw [pref_as_sum,pref_as_sum,Fin.sum_univ_castSucc]
  cases d <;> simp [Bool.toNat]

theorem pref_after {n} (w : Word n) {t : ℕ} (h : n ≤ t) : pref w t = pref w n := by
  rw [pref_end]; unfold pref
  have le (i : East w) : i.val.val < t := lt_of_lt_of_le i.val.isLt h
  simp [le]

theorem endpoint_order {n a b c} {w : Three n} (h : compatible w a b c) : a < b ∧ b < c := by
  obtain ⟨ok,e,f,g⟩ := h
  have := ok n
  omega

theorem snoc_iff {n} (w : Three n) (d : Move) (a b c : ℤ) (hs : a < b ∧ b < c) :
    compatible (snoc3 w d) a b c ↔ compatible w
      (a-d.1.toNat) (b-d.2.1.toNat) (c-d.2.2.toNat) := by
  have h1 (x : Word n) (v : Bool) : pref (Fin.snoc x v) (n+1) = pref x n + v.toNat := by
    rw [pref_snoc,pref_after x (by omega),ite_eq_left (by omega : n < n+1)]
  simp only [compatible,snoc3,h1,Nat.cast_add]
  constructor
  · rintro ⟨nested,hu,hm,hl⟩
    refine ⟨?_,by omega,by omega,by omega⟩
    intro t
    let j := min t n
    have hj : j ≤ n := min_le_right _ _
    have z := nested j
    change _ ≤ _ ∧ _ ≤ _ at z
    simp only [pref_snoc,ite_eq_right (not_lt_of_ge hj),add_zero] at z
    by_cases ht : t ≤ n
    · simpa [j,min_eq_left ht] using z
    · simp only [j,min_eq_right (by omega : n ≤ t)] at z
      simpa only [pref_after _ (by omega : n ≤ t)] using z
  · rintro ⟨nested,hu,hm,hl⟩
    refine ⟨?_,by omega,by omega,by omega⟩
    intro t
    change pref (Fin.snoc _ _) _ ≤ _ ∧ _ ≤ _
    by_cases ht : t ≤ n
    · simpa only [pref_snoc,ite_eq_right (not_lt_of_ge ht),add_zero] using nested t
    · simp only [pref_snoc,ite_eq_left (by omega : n < t),pref_after _ (by omega : n ≤ t)]
      omega

noncomputable def traceSplit {n} (a b c : ℤ) (hs : a < b ∧ b < c) : Trace (n+1) a b c ≃
    ((d : Move) × Trace n (a-d.1.toNat) (b-d.2.1.toNat) (c-d.2.2.toNat)) := by
  let P (x : Move × Three n) := compatible x.2 (a-x.1.1.toNat) (b-x.1.2.1.toNat) (c-x.1.2.2.toNat)
  let e : {x // P x} ≃ Trace (n+1) a b c := (stepsEquiv n).subtypeEquiv
    (fun x => (snoc_iff x.2 x.1 a b c hs).symm)
  refine e.symm.trans ⟨fun ⟨x,h⟩ => ⟨x.1,x.2,h⟩,fun ⟨d,w,h⟩ => ⟨(d,w),h⟩,?_,?_⟩ <;>
    intro x <;> rfl

theorem trace_card (n : ℕ) (a b c : ℤ) :
    Nat.card (Trace n a b c) = Nat.card (Walk3 n a b c) := by
  classical
  induction n generalizing a b c with
  | zero =>
    simp only [Walk3,Nat.card_fin]
    by_cases h : a = 0 ∧ b = 1 ∧ c = 2
    · obtain ⟨rfl,rfl,rfl⟩ := h
      have ok : compatible ((fun _ => false, fun _ => false, fun _ => false) : Three 0) 0 1 2 := by
        simp [compatible,Nested,pref]
      let _ : Nonempty (Trace 0 0 1 2) := ⟨⟨_,ok⟩⟩
      rw [ite_eq_left (by decide)]
      exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,inferInstance⟩
    · let _ : IsEmpty (Trace 0 a b c) := ⟨fun ⟨w,_,hu,hm,hl⟩ => h (by
          simp [pref] at hu hm hl; omega)⟩
      simp [h]
  | succ n ih =>
    by_cases hs : a < b ∧ b < c
    · rw [Nat.card_congr (traceSplit a b c hs),Nat.card_sigma]
      simp only [Fintype.sum_prod_type,Fintype.sum_bool,ih,Bool.toNat_true,Bool.toNat_false,
        Nat.cast_one,Nat.cast_zero,sub_zero,Walk3,Eight,Nat.card_prod,Nat.card_sum,Nat.card_fin,
        ite_eq_left hs,one_mul]
      omega
    · let _ : IsEmpty (Trace (n+1) a b c) := ⟨fun w => hs (endpoint_order w.property)⟩
      simp [Walk3,hs]

noncomputable def middleIndex {n} (w : NestedWords n) : Fin (n+1) :=
  ⟨pref w.val.2.1 n, by rw [pref_end]; have := colors_size w.val.2.1; omega⟩

noncomputable def indexFiber {n} (k : Fin (n+1)) :
    {w : NestedWords n // middleIndex w = k} ≃ Trace n k.val (k.val+1) (k.val+2) where
  toFun := fun ⟨⟨w,ok,um,ml⟩,eq⟩ => ⟨w,ok,by
    have e := congrArg Fin.val eq; change pref w.2.1 n = k.val at e; omega,by
    have e := congrArg Fin.val eq; change pref w.2.1 n = k.val at e; omega,by
    have e := congrArg Fin.val eq; change pref w.2.1 n = k.val at e; omega⟩
  invFun := fun ⟨w,ok,hu,hm,hl⟩ => ⟨⟨w,ok,by omega,by omega⟩,Fin.ext (by
    change pref w.2.1 n = k.val; omega)⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- The geometric bijection, returning each of the three actual step words. -/
noncomputable def phi (n : ℕ) : TwoChainPart n ≃
    ((k : Fin (n+1)) × Trace n k.val (k.val+1) (k.val+2)) :=
  ((columnEquiv n).trans (columnsWords n)).trans
    ((Equiv.sigmaFiberEquiv (@middleIndex n)).symm.trans (Equiv.sigmaCongrRight indexFiber))

theorem partition_baxter (n : ℕ) : Fintype.card (TwoChainPart n) = B (n+1) := by
  classical
  rw [← Nat.card_eq_fintype_card, Nat.card_congr (phi n), Nat.card_sigma]
  simp_rw [trace_card]
  refine Eq.trans ?_ (path_total n)
  apply Finset.sum_congr rfl; intro k _
  exact Nat.card_eq_fintype_card (α := BaxterTriple n k)

theorem weiner : (B_ps-1+PowerSeries.X)*(2-F_ps) = 2*PowerSeries.X :=
  product_of_partition_card partition_baxter

theorem weiner_quotient :
    algebraMap (PowerSeries ℚ) (FractionRing (PowerSeries ℚ)) F_ps =
      2 - 2 * algebraMap (PowerSeries ℚ) (FractionRing (PowerSeries ℚ)) PowerSeries.X /
        algebraMap (PowerSeries ℚ) (FractionRing (PowerSeries ℚ)) (B_ps-1+PowerSeries.X) :=
  quotient_of_product weiner

end Baxter
