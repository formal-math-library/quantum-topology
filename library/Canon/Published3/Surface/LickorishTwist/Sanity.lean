import Canon.Published3.Surface.LickorishTwist
import Canon.Published3.Surface.LickorishTwists
import Mathlib

/-!
# Tests for the Lickorish twists

* Every twist is an automorphism of the free group that fixes the boundary, and it fixes the curve
  about which it twists.
* On homology the twist about a curve `c` sends `x` to `x + ⟨c, x⟩ c`.
* In genus two, the twists about two curves that meet once satisfy the braid relation, and those
  about disjoint curves commute.
* The twists of `BoundaryAut.lickorishTwists` are the inverses of these.
-/

namespace Published3.LickorishTwistTest

variable {n : ℕ}

/-- The curve of a twist. -/
def curve : Fin (n + 1) ⊕ Fin (n + 1) ⊕ Fin n → FreeGroup (Fin (n + 1) ⊕ Fin (n + 1))
  | .inl i => .of (.inl i)
  | .inr (.inl i) => .of (.inr i)
  | .inr (.inr i) => linkCurve i

/-- The twist about `a_i` on the letters. -/
theorem lickorishTwist_inl (i : Fin (n + 1)) (x : Fin (n + 1) ⊕ Fin (n + 1)) :
    lickorishTwist (.inl i) (.of x) = if x = .inr i then .of x * .of (.inl i) else .of x := by
  refine FreeGroup.lift_apply_of.trans ?_
  by_cases h : x = .inr i
  · simp [h]
  · simp [h]

/-- The twist about `b_i` on the letters. -/
theorem lickorishTwist_inr_inl (i : Fin (n + 1)) (x : Fin (n + 1) ⊕ Fin (n + 1)) :
    lickorishTwist (.inr (.inl i)) (.of x) =
      if x = .inl i then .of x * (.of (.inr i))⁻¹ else .of x := by
  refine FreeGroup.lift_apply_of.trans ?_
  by_cases h : x = .inl i
  · simp [h]
  · simp [h]

/-- The twist about the curve between two handles on the letters. -/
theorem lickorishTwist_inr_inr (i : Fin n) (x : Fin (n + 1) ⊕ Fin (n + 1)) :
    lickorishTwist (.inr (.inr i)) (.of x) =
      if x = .inr i.castSucc then (linkCurve i)⁻¹ * .of x
      else if x = .inl i.succ then (linkCurve i)⁻¹ * .of x * linkCurve i
      else if x = .inr i.succ then .of x * linkCurve i
      else .of x :=
  FreeGroup.lift_apply_of

/-- A twist fixes its curve. -/
theorem lickorishTwist_curve (x : Fin (n + 1) ⊕ Fin (n + 1) ⊕ Fin n) :
    lickorishTwist x (curve x) = curve x := by
  rcases x with i | i | i
  · simp [curve, lickorishTwist_inl]
  · simp [curve, lickorishTwist_inr_inl]
  · have h : i.castSucc ≠ i.succ := i.castSucc_lt_succ.ne
    have h1 : linkCurve i = .of (.inr i.castSucc) * (.of (.inl i.castSucc))⁻¹ *
      (.of (.inr i.castSucc))⁻¹ * .of (.inl i.succ) := rfl
    have h2 : lickorishTwist (.inr (.inr i)) (linkCurve i) =
        (linkCurve i)⁻¹ * (.of (.inr i.castSucc) * (.of (.inl i.castSucc))⁻¹ *
          (.of (.inr i.castSucc))⁻¹ * .of (.inl i.succ)) * linkCurve i := by
      conv_lhs => rw [h1]
      simp only [map_mul, map_inv, lickorishTwist_inr_inr, reduceCtorEq, Sum.inl.injEq, h, if_true,
        if_false]
      group
    exact h2.trans (by rw [← h1, inv_mul_cancel, one_mul]; rfl)

/-- The candidate for the inverse of a twist: the twist that turns the other way. -/
def inverseTwist : Fin (n + 1) ⊕ Fin (n + 1) ⊕ Fin n →
    FreeGroup (Fin (n + 1) ⊕ Fin (n + 1)) →* FreeGroup (Fin (n + 1) ⊕ Fin (n + 1))
  | .inl i => FreeGroup.lift fun x => if x = .inr i then .of x * (.of (.inl i))⁻¹ else .of x
  | .inr (.inl i) => FreeGroup.lift fun x => if x = .inl i then .of x * .of (.inr i) else .of x
  | .inr (.inr i) => FreeGroup.lift fun x =>
    if x = .inr i.castSucc then linkCurve i * .of x
    else if x = .inl i.succ then linkCurve i * .of x * (linkCurve i)⁻¹
    else if x = .inr i.succ then .of x * (linkCurve i)⁻¹
    else .of x

/-- The inverse twist fixes the curve as well. -/
theorem inverseTwist_linkCurve (i : Fin n) :
    inverseTwist (.inr (.inr i)) (linkCurve i) = linkCurve i := by
  have h : i.castSucc ≠ i.succ := i.castSucc_lt_succ.ne
  have h1 : linkCurve i = .of (.inr i.castSucc) * (.of (.inl i.castSucc))⁻¹ *
    (.of (.inr i.castSucc))⁻¹ * .of (.inl i.succ) := rfl
  have h2 : inverseTwist (.inr (.inr i)) (linkCurve i) =
      linkCurve i * (.of (.inr i.castSucc) * (.of (.inl i.castSucc))⁻¹ *
        (.of (.inr i.castSucc))⁻¹ * .of (.inl i.succ)) * (linkCurve i)⁻¹ := by
    conv_lhs => rw [h1]
    simp only [inverseTwist, map_mul, map_inv, FreeGroup.lift_apply_of, reduceCtorEq,
      Sum.inl.injEq, h, if_true, if_false]
    group
  exact h2.trans (by rw [← h1, mul_inv_cancel_right])

/-- The twists are automorphisms. -/
theorem lickorishTwist_bijective (x : Fin (n + 1) ⊕ Fin (n + 1) ⊕ Fin n) :
    Function.Bijective (lickorishTwist x) := by
  have key : (lickorishTwist x).comp (inverseTwist x) = MonoidHom.id _ ∧
      (inverseTwist x).comp (lickorishTwist x) = MonoidHom.id _ := by
    rcases x with i | i | i
    · constructor <;> refine FreeGroup.ext_hom _ _ fun y => ?_ <;> by_cases h : y = .inr i <;>
        simp [inverseTwist, lickorishTwist_inl, h]
    · constructor <;> refine FreeGroup.ext_hom _ _ fun y => ?_ <;> by_cases h : y = .inl i <;>
        simp [inverseTwist, lickorishTwist_inr_inl, h]
    · have h1 := lickorishTwist_curve (.inr (.inr i))
      have h2 := inverseTwist_linkCurve i
      have h3 : (i.castSucc : Fin (n + 1)) ≠ i.succ := i.castSucc_lt_succ.ne
      simp only [curve] at h1
      constructor <;> refine FreeGroup.ext_hom _ _ fun y => ?_
      · by_cases ha : y = .inr i.castSucc
        · simp [inverseTwist, lickorishTwist_inr_inr, ha, h1]
        · by_cases hb : y = .inl i.succ
          · simp [inverseTwist, lickorishTwist_inr_inr, hb, h1]
            group
          · by_cases hc : y = .inr i.succ
            · simp [inverseTwist, lickorishTwist_inr_inr, hc, h1, h3.symm]
            · simp [inverseTwist, lickorishTwist_inr_inr, ha, hb, hc]
      · by_cases ha : y = .inr i.castSucc
        · simp [lickorishTwist_inr_inr, ha, h2]
          simp [inverseTwist]
        · by_cases hb : y = .inl i.succ
          · simp [lickorishTwist_inr_inr, hb, h2]
            simp [inverseTwist]
            group
          · by_cases hc : y = .inr i.succ
            · simp [lickorishTwist_inr_inr, hc, h2, h3.symm]
              simp [inverseTwist, h3.symm]
            · simp [inverseTwist, lickorishTwist_inr_inr, ha, hb, hc]
  exact Function.bijective_iff_has_inverse.2 ⟨inverseTwist x,
    fun w => DFunLike.congr_fun key.2 w, fun w => DFunLike.congr_fun key.1 w⟩

/-- Two lists that differ in two neighbouring entries, with the same product of these, have the same
product. -/
theorem prod_ofFn_congr {G : Type*} [Monoid G] {n : ℕ} (u v : Fin (n + 1) → G) (i : Fin n)
    (h : ∀ j, j ≠ i.castSucc → j ≠ i.succ → u j = v j)
    (h' : u i.castSucc * u i.succ = v i.castSucc * v i.succ) :
    (List.ofFn u).prod = (List.ofFn v).prod := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      have h1 : (fun j : Fin n => u j.succ.succ) = fun j => v j.succ.succ :=
        funext fun j => h _ (Fin.succ_ne_zero _) fun hj =>
          Fin.succ_ne_zero _ (Fin.succ_injective _ hj)
      rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ (f := v), List.ofFn_succ, List.prod_cons,
        List.prod_cons, List.prod_cons, List.prod_cons, ← mul_assoc, ← mul_assoc, h1]
      exact congrArg (· * _) h'
    | succ i =>
      rw [List.ofFn_succ, List.ofFn_succ (f := v), List.prod_cons, List.prod_cons,
        h 0 (fun e => Fin.succ_ne_zero i.castSucc e.symm) (Fin.succ_ne_zero _).symm,
        ih (fun j => u j.succ) (fun j => v j.succ) i
          (fun j hj hj' => h _ (fun e => hj (Fin.succ_injective _ e))
            fun e => hj' (Fin.succ_injective _ e)) h']

/-- The boundary of the surface, the product of the commutators `[a_i, b_i]`. -/
def boundary (n : ℕ) : FreeGroup (Fin (n + 1) ⊕ Fin (n + 1)) :=
  (List.ofFn fun i => .of (.inl i) * .of (.inr i) * (.of (.inl i))⁻¹ * (.of (.inr i))⁻¹).prod

/-- The twists fix the boundary. -/
theorem lickorishTwist_boundary (x : Fin (n + 1) ⊕ Fin (n + 1) ⊕ Fin n) :
    lickorishTwist x (boundary n) = boundary n := by
  rw [boundary, map_list_prod, List.map_ofFn]
  rcases x with i | i | i
  · refine congrArg (fun u => (List.ofFn u).prod) (funext fun j => ?_)
    by_cases h : j = i
    · simp [lickorishTwist_inl, h, mul_assoc]
    · simp [lickorishTwist_inl, h]
  · refine congrArg (fun u => (List.ofFn u).prod) (funext fun j => ?_)
    by_cases h : j = i
    · simp [lickorishTwist_inr_inl, h, mul_assoc]
    · simp [lickorishTwist_inr_inl, h]
  · have h : i.castSucc ≠ i.succ := i.castSucc_lt_succ.ne
    refine prod_ofFn_congr _ _ i (fun j h1 h2 => ?_) ?_
    · simp [lickorishTwist_inr_inr, h1, h2]
    · simp only [Function.comp_apply, map_mul, map_inv, lickorishTwist_inr_inr, reduceCtorEq,
        Sum.inl.injEq, Sum.inr.injEq, h, h.symm, if_true, if_false, linkCurve]
      group

/-- The class in the first homology group. -/
def homology :
    FreeGroup (Fin (n + 1) ⊕ Fin (n + 1)) →* Multiplicative (Fin (n + 1) ⊕ Fin (n + 1) → ℤ) :=
  FreeGroup.lift fun x => .ofAdd (Pi.single x 1)

/-- The intersection form on homology, with `⟨a_i, b_i⟩ = 1`. -/
def pairing (x y : Fin (n + 1) ⊕ Fin (n + 1) → ℤ) : ℤ :=
  ∑ i, (x (.inl i) * y (.inr i) - x (.inr i) * y (.inl i))

/-- The twists act on homology by transvections. -/
theorem homology_lickorishTwist (x : Fin (n + 1) ⊕ Fin (n + 1) ⊕ Fin n)
    (w : FreeGroup (Fin (n + 1) ⊕ Fin (n + 1))) :
    (homology (lickorishTwist x w)).toAdd = (homology w).toAdd +
      pairing (homology (curve x)).toAdd (homology w).toAdd • (homology (curve x)).toAdd := by
  have h0 : ∀ (c : Fin (n + 1) ⊕ Fin (n + 1) → ℤ) (y : Fin (n + 1) ⊕ Fin (n + 1)),
      pairing c (Pi.single y 1) = Sum.elim (fun i => -c (.inr i)) (fun i => c (.inl i)) y := by
    intro c y
    rcases y with y | y <;> simp [pairing, Pi.single_apply]
  have h1 : ∀ y, (homology (.of y : FreeGroup (Fin (n + 1) ⊕ Fin (n + 1)))).toAdd =
      Pi.single y 1 := fun y => congrArg Multiplicative.toAdd FreeGroup.lift_apply_of
  have h2 : ∀ c u v : Fin (n + 1) ⊕ Fin (n + 1) → ℤ,
      pairing c (u + v) = pairing c u + pairing c v := by
    intro c u v
    rw [pairing, pairing, pairing, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply]; ring
  have h3 : ∀ c u : Fin (n + 1) ⊕ Fin (n + 1) → ℤ, pairing c (-u) = -pairing c u := by
    intro c u
    rw [pairing, pairing, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp only [Pi.neg_apply]; ring
  induction w using FreeGroup.induction_on with
  | C1 => simp [pairing]
  | of y =>
    rw [h1, h0]
    rcases x with i | i | i
    · rw [lickorishTwist_inl]
      rcases y with y | y
      · simp [curve, h1]
      · by_cases h : y = i
        · simp [curve, h1, h]
        · simp [curve, h1, h]
    · rw [lickorishTwist_inr_inl]
      rcases y with y | y
      · by_cases h : y = i
        · simp [curve, h1, h]
        · simp [curve, h1, h]
      · simp [curve, h1]
    · have h4 : (homology (linkCurve i)).toAdd =
          Pi.single (.inl i.succ) 1 - Pi.single (.inl i.castSucc) 1 := by
        simp only [linkCurve, map_mul, map_inv, toAdd_mul, toAdd_inv, h1]
        abel
      have h5 : i.castSucc ≠ i.succ := i.castSucc_lt_succ.ne
      rw [lickorishTwist_inr_inr]
      rcases y with y | y
      · by_cases h : y = i.succ
        · simp [curve, h1, h4, h]
        · simp [curve, h1, h4, h]
      · by_cases h : y = i.castSucc
        · simp [curve, h1, h4, h, h5]
          abel
        · by_cases h' : y = i.succ
          · simp [curve, h1, h4, h', h5.symm]
          · simp [curve, h1, h4, h, h']
  | inv_of y h =>
    simp only [map_inv, toAdd_inv, h, h3, neg_smul, neg_add]
  | mul u v hu hv =>
    simp only [map_mul, toAdd_mul, hu, hv, h2, add_smul]
    abel

/-- The twists of genus two about `a₀`, `b₀`, the curve between the two handles, `b₁` and `a₁`. -/
def humphriesTwist : Fin 5 → FreeGroup (Fin 2 ⊕ Fin 2) →* FreeGroup (Fin 2 ⊕ Fin 2) :=
  ![lickorishTwist (.inl 0), lickorishTwist (.inr (.inl 0)), lickorishTwist (.inr (.inr 0)),
    lickorishTwist (.inr (.inl 1)), lickorishTwist (.inl 1)]

/-- Neighbours among these satisfy the braid relation. -/
theorem humphriesTwist_braid (i : Fin 4) :
    ((humphriesTwist i.castSucc).comp (humphriesTwist i.succ)).comp (humphriesTwist i.castSucc) =
      ((humphriesTwist i.succ).comp (humphriesTwist i.castSucc)).comp (humphriesTwist i.succ) := by
  refine FreeGroup.ext_hom _ _ fun y => ?_
  fin_cases i <;> rcases y with y | y <;> fin_cases y <;>
    simp [humphriesTwist, lickorishTwist_inl, lickorishTwist_inr_inl, lickorishTwist_inr_inr,
      linkCurve, mul_assoc]

/-- The other pairs commute. -/
theorem humphriesTwist_comm (i j : Fin 5) (h : (i : ℕ) + 1 < j) :
    (humphriesTwist i).comp (humphriesTwist j) = (humphriesTwist j).comp (humphriesTwist i) := by
  refine FreeGroup.ext_hom _ _ fun y => ?_
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd h (by decide)
    | (rcases y with y | y <;> fin_cases y <;>
        simp [humphriesTwist, lickorishTwist_inl, lickorishTwist_inr_inl, lickorishTwist_inr_inr,
          linkCurve, mul_assoc])

/-- The letters of the free group as pairs of a handle and a number. -/
def letter : Fin (n + 1) ⊕ Fin (n + 1) → Fin (n + 1) × Fin 2
  | .inl i => (i, 0)
  | .inr i => (i, 1)

/-- The twists of `BoundaryAut.lickorishTwists`, in the order of the curves. -/
def boundaryTwist : Fin (n + 1) ⊕ Fin (n + 1) ⊕ Fin n → BoundaryAut (n + 1)
  | .inl i => BoundaryAut.twistA i
  | .inr (.inl i) => BoundaryAut.twistB i
  | .inr (.inr i) => BoundaryAut.twistC i

/-- These are all of them. -/
theorem range_boundaryTwist :
    Set.range (boundaryTwist (n := n)) = BoundaryAut.lickorishTwists (n + 1) := by
  ext φ
  simp only [BoundaryAut.lickorishTwists, Set.mem_range, Set.mem_union, Sum.exists, boundaryTwist,
    or_assoc]
  rfl

/-- They turn the other way. -/
theorem boundaryTwist_inv (x : Fin (n + 1) ⊕ Fin (n + 1) ⊕ Fin n)
    (w : FreeGroup (Fin (n + 1) ⊕ Fin (n + 1))) :
    ((boundaryTwist x)⁻¹).1 (FreeGroup.map letter w) =
      FreeGroup.map letter (lickorishTwist x w) := by
  refine DFunLike.congr_fun (FreeGroup.ext_hom
    ((((boundaryTwist x)⁻¹).1.toMonoidHom).comp (FreeGroup.map letter))
    ((FreeGroup.map letter).comp (lickorishTwist x)) fun y => ?_) w
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, FreeGroup.map.of]
  rcases x with i | i | i
  · refine FreeGroup.lift_apply_of.trans ?_
    rw [lickorishTwist_inl]
    rcases y with y | y
    · simp [letter]
    · by_cases h : y = i <;> simp [letter, h]
  · refine FreeGroup.lift_apply_of.trans ?_
    rw [lickorishTwist_inr_inl]
    rcases y with y | y
    · by_cases h : y = i <;> simp [letter, h]
    · simp [letter]
  · have hc : FreeGroup.map letter (linkCurve i) = BoundaryAut.chainLoop (g := n + 1) i := by
      simp only [linkCurve, map_mul, map_inv, FreeGroup.map.of]
      rfl
    refine FreeGroup.lift_apply_of.trans ?_
    rw [lickorishTwist_inr_inr, BoundaryAut.chainImage, inv_inv]
    have h1 (a : Fin (n + 1)) : letter y = (a, 0) ↔ y = .inl a := by cases y <;> simp [letter]
    have h2 (a : Fin (n + 1)) : letter y = (a, 1) ↔ y = .inr a := by cases y <;> simp [letter]
    simp only [h1, h2, apply_ite (FreeGroup.map letter), map_mul, map_inv, FreeGroup.map.of, hc]
    rfl

end Published3.LickorishTwistTest
