/-
Tests for the meridian and the longitude of a boundary torus.
-/
import Canon.Hyperbolic.CurveClass.Sanity
import Canon.Lemmas.Links2.CuspSurgery.Peripheral
import Canon.Published2.HyperbolicDeformation.PeripheralPair

/-!
# Tests for peripheral pairs

* A meridian and a longitude commute, all elements `m ^ a * l ^ b` are represented by closed curves
  of the torus, and another basis of the torus gives the products of powers that belong to it.
* For a torus in `X` itself there is a pair, unique up to conjugation by one element: the deck
  transformations of a lift of the torus.
* For the model of a cusp, truncated at a torus, the translations by the two generators of the
  lattice are the only meridian and longitude; a constant map has only the trivial pair.
-/

open Hyperbolic

namespace Published2.HyperbolicDeformation.PeripheralPairSanity

open scoped Real

section General

variable {X N : Type*} [TopologicalSpace X] [TopologicalSpace N] {C : UniversalCovering X}
  {ι : X → N} {f : Circle × Circle → N} {m l m' l' : C.Γ}

/-- The projection of a universal covering is a quotient covering map. -/
theorem isQuotientCoveringMap_proj (C : UniversalCovering X) : IsQuotientCoveringMap C.proj C.Γ :=
  C.isQuotientCoveringMap.homeomorph_comp C.homeomorph.symm

private theorem map_add_intCast {E Γ : Type*} [Group Γ] [MulAction Γ E] {g : ℝ → E} {m : Γ}
    (h : ∀ x, g (x + 1) = m • g x) (n : ℤ) (x : ℝ) : g (x + n) = m ^ n • g x := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [Int.cast_add, Int.cast_one, ← add_assoc, h, ih, smul_smul, ← zpow_one_add, add_comm]
  | pred n ih =>
    have h1 := h (x + ((-n - 1 : ℤ) : ℝ))
    rw [show x + ((-n - 1 : ℤ) : ℝ) + 1 = x + ((-n : ℤ) : ℝ) by push_cast; ring, ih] at h1
    rw [show -(n : ℤ) - 1 = -1 + -n by ring, zpow_add, zpow_neg_one, mul_smul, h1, inv_smul_smul,
      show -1 + -(n : ℤ) = -n - 1 by ring]

private theorem map_add_int {F : ℝ × ℝ → C.E}
    (hF : ∀ x y, F (x + 1, y) = m • F (x, y) ∧ F (x, y + 1) = l • F (x, y)) (a b : ℤ) (x y : ℝ) :
    F (x + a, y + b) = (m ^ a * l ^ b) • F (x, y) := by
  rw [map_add_intCast (g := fun x => F (x, y + b)) (fun x => (hF x _).1),
    map_add_intCast (g := fun y => F (x, y)) (fun y => (hF x y).2), smul_smul]

/-- The meridian and the longitude commute. -/
theorem commute (h : IsPeripheralPair C ι f m l) : Commute m l := by
  obtain ⟨F, -, hF, -⟩ := h
  have := (isQuotientCoveringMap_proj C).isCancelSMul
  refine IsCancelSMul.right_cancel (m * l) (l * m) (F (0, 0)) ?_
  rw [mul_smul, mul_smul, ← (hF 0 0).1, ← (hF 0 0).2, ← (hF 0 (0 + 1)).1, ← (hF (0 + 1) 0).2]

/-- With a pair, its conjugate by an element is a pair for the same torus. -/
theorem conj (h : IsPeripheralPair C ι f m l) (γ : C.Γ) :
    IsPeripheralPair C ι f (γ * m * γ⁻¹) (γ * l * γ⁻¹) := by
  obtain ⟨F, H, hF, h0, h1⟩ := h
  have := (isQuotientCoveringMap_proj C).toContinuousConstSMul
  refine ⟨⟨fun x => γ • F x, by fun_prop⟩, H, fun x y => ?_, h0, fun x y => ?_⟩
  · simp [(hF x y).1, (hF x y).2, smul_smul]
  · exact (h1 x y).trans (congrArg ι ((isQuotientCoveringMap_proj C).map_smul γ).symm)

/-- Another basis of the fundamental group of the torus, given by integers `a`, `b`, `c`, `d`, has
the corresponding products of powers. For instance, `f (w, z)` has the pair `l`, `m`. -/
theorem comp_zpow (h : IsPeripheralPair C ι f m l) (a b c d : ℤ) :
    IsPeripheralPair C ι (fun z => f (z.1 ^ a * z.2 ^ b, z.1 ^ c * z.2 ^ d)) (m ^ a * l ^ c)
      (m ^ b * l ^ d) := by
  obtain ⟨F, H, hF, h0, h1⟩ := h
  refine ⟨⟨fun x => F (a * x.1 + b * x.2, c * x.1 + d * x.2), by fun_prop⟩,
    ⟨fun z => H ((z.1.1 ^ a * z.1.2 ^ b, z.1.1 ^ c * z.1.2 ^ d), z.2), by fun_prop⟩,
    fun x y => ⟨?_, ?_⟩, fun z => h0 _, fun x y => ?_⟩
  · rw [ContinuousMap.coe_mk, ← map_add_int hF]
    congr 2 <;> ring
  · rw [ContinuousMap.coe_mk, ← map_add_int hF]
    congr 2 <;> ring
  · refine Eq.trans ?_ (h1 (a * x + b * y) (c * x + d * y))
    rw [ContinuousMap.coe_mk]
    congr 3 <;> simp only [← Circle.exp_intCast_mul, ← Circle.exp_add] <;> congr 1 <;> ring

end General

section Torus

variable {X : Type*} [TopologicalSpace X] {C : UniversalCovering X} {f : C(Circle × Circle, X)}
  {m l m' l' : C.Γ}

/-- For a torus in `X` itself no homotopy is needed: the meridian and the longitude are the covering
transformations that belong to the periods of a lift of the torus to the universal cover. -/
theorem isPeripheralPair_id_iff :
    IsPeripheralPair C id f m l ↔ ∃ F : C(ℝ × ℝ, C.E),
      (∀ x y, C.proj (F (x, y)) = f (Circle.exp (2 * π * x), Circle.exp (2 * π * y))) ∧
      ∀ x y, F (x + 1, y) = m • F (x, y) ∧ F (x, y + 1) = l • F (x, y) := by
  have hC := isQuotientCoveringMap_proj C
  have := hC.toContinuousConstSMul
  constructor
  · rintro ⟨F, H, hF, h0, h1⟩
    let K : C(unitInterval × (ℝ × ℝ), X) := ⟨fun q => H ((Circle.exp (2 * π * q.2.1),
      Circle.exp (2 * π * q.2.2)), unitInterval.symm q.1), by fun_prop⟩
    have hK : ∀ q, K (0, q) = C.proj (F q) := fun q => by
      refine Eq.trans ?_ (h1 q.1 q.2)
      rw [ContinuousMap.coe_mk, unitInterval.symm_zero]
    let L := hC.isCoveringMap.liftHomotopy K F hK
    have hL : ∀ q, C.proj (L q) = K q := congrFun (hC.isCoveringMap.liftHomotopy_lifts K F hK)
    have hL0 : ∀ q, L (0, q) = F q := hC.isCoveringMap.liftHomotopy_zero K F hK
    refine ⟨L.comp ⟨fun q => (1, q), by fun_prop⟩, fun x y => ?_, fun x y => ⟨?_, ?_⟩⟩
    · refine (hL (1, (x, y))).trans ?_
      rw [ContinuousMap.coe_mk, unitInterval.symm_one, h0]
    · refine congrFun (hC.isCoveringMap.eq_of_comp_eq
        (g₁ := fun t : unitInterval => L (t, (x + 1, y)))
        (g₂ := fun t => m • L (t, (x, y))) (by fun_prop) (by fun_prop) (funext fun t => ?_) 0 ?_) 1
      · refine (hL _).trans (Eq.trans ?_ ((hC.map_smul m).trans (hL _)).symm)
        simp [K, mul_add, Circle.exp_add]
      · rw [hL0, hL0, (hF x y).1]
    · refine congrFun (hC.isCoveringMap.eq_of_comp_eq
        (g₁ := fun t : unitInterval => L (t, (x, y + 1)))
        (g₂ := fun t => l • L (t, (x, y))) (by fun_prop) (by fun_prop) (funext fun t => ?_) 0 ?_) 1
      · refine (hL _).trans (Eq.trans ?_ ((hC.map_smul l).trans (hL _)).symm)
        simp [K, mul_add, Circle.exp_add]
      · rw [hL0, hL0, (hF x y).2]
  · rintro ⟨F, hf, hF⟩
    exact ⟨F, f.comp ContinuousMap.fst, hF, fun z => rfl, fun x y => (hf x y).symm⟩

/-- Every torus in `X` has a meridian and a longitude. -/
theorem exists_isPeripheralPair (C : UniversalCovering X) (f : C(Circle × Circle, X)) :
    ∃ m l, IsPeripheralPair C id f m l := by
  have hC := isQuotientCoveringMap_proj C
  have := hC.toContinuousConstSMul
  obtain ⟨p, hp⟩ := hC.surjective (f (1, 1))
  let K : C(unitInterval × (ℝ × ℝ), X) := ⟨fun q => f (Circle.exp (2 * π * (q.1 * q.2.1)),
    Circle.exp (2 * π * (q.1 * q.2.2))), by fun_prop⟩
  have hK : ∀ q, K (0, q) = C.proj (ContinuousMap.const (ℝ × ℝ) p q) := fun q => by simp [K, hp]
  let L := hC.isCoveringMap.liftHomotopy K _ hK
  let F : C(ℝ × ℝ, C.E) := L.comp ⟨fun q => (1, q), by fun_prop⟩
  have hF : ∀ x y, C.proj (F (x, y)) = f (Circle.exp (2 * π * x), Circle.exp (2 * π * y)) :=
    fun x y => (congrFun (hC.isCoveringMap.liftHomotopy_lifts K _ hK) (1, (x, y))).trans
      (by simp [K])
  obtain ⟨m, hm⟩ := hC.apply_eq_iff_mem_orbit.1
    (show C.proj (F (0 + 1, 0)) = C.proj (F (0, 0)) by simp [hF])
  obtain ⟨l, hl⟩ := hC.apply_eq_iff_mem_orbit.1
    (show C.proj (F (0, 0 + 1)) = C.proj (F (0, 0)) by simp [hF])
  refine ⟨m, l, isPeripheralPair_id_iff.2 ⟨F, hF, fun x y => ⟨?_, ?_⟩⟩⟩
  · refine congrFun (hC.isCoveringMap.eq_of_comp_eq (g₁ := fun q : ℝ × ℝ => F (q.1 + 1, q.2))
      (g₂ := fun q => m • F q) (by fun_prop) (by fun_prop) (funext fun q => ?_) (0, 0) hm.symm)
      (x, y)
    exact (hF _ _).trans (Eq.trans (by simp [mul_add, Circle.exp_add])
      ((hC.map_smul m).trans (hF q.1 q.2)).symm)
  · refine congrFun (hC.isCoveringMap.eq_of_comp_eq (g₁ := fun q : ℝ × ℝ => F (q.1, q.2 + 1))
      (g₂ := fun q => l • F q) (by fun_prop) (by fun_prop) (funext fun q => ?_) (0, 0) hl.symm)
      (x, y)
    exact (hF _ _).trans (Eq.trans (by simp [mul_add, Circle.exp_add])
      ((hC.map_smul l).trans (hF q.1 q.2)).symm)

/-- The meridian and the longitude of a torus in `X` are unique up to conjugation by one covering
transformation. -/
theorem isPeripheralPair_id_iff_exists_conj (h : IsPeripheralPair C id f m l) :
    IsPeripheralPair C id f m' l' ↔ ∃ γ : C.Γ, m' = γ * m * γ⁻¹ ∧ l' = γ * l * γ⁻¹ := by
  have hC := isQuotientCoveringMap_proj C
  have := hC.toContinuousConstSMul
  have := hC.isCancelSMul
  constructor
  · intro h'
    obtain ⟨F, hf, hF⟩ := isPeripheralPair_id_iff.1 h
    obtain ⟨F', hf', hF'⟩ := isPeripheralPair_id_iff.1 h'
    obtain ⟨γ, hγ⟩ := hC.apply_eq_iff_mem_orbit.1 ((hf' 0 0).trans (hf 0 0).symm)
    have key : ∀ q, F' q = γ • F q := congrFun (hC.isCoveringMap.eq_of_comp_eq (by fun_prop)
      (by fun_prop) (funext fun q => (hf' q.1 q.2).trans ((hC.map_smul γ).trans (hf q.1 q.2)).symm)
      (0, 0) hγ.symm)
    refine ⟨γ, eq_mul_inv_of_mul_eq (IsCancelSMul.right_cancel _ _ (F (0, 0)) ?_),
      eq_mul_inv_of_mul_eq (IsCancelSMul.right_cancel _ _ (F (0, 0)) ?_)⟩
    · rw [mul_smul, mul_smul, ← key, ← (hF 0 0).1, ← (hF' 0 0).1, key]
    · rw [mul_smul, mul_smul, ← key, ← (hF 0 0).2, ← (hF' 0 0).2, key]
  · rintro ⟨γ, rfl, rfl⟩
    exact conj h γ

end Torus

section Complete

variable {X N : Type*} [TopologicalSpace X] [TopologicalSpace N] {S : CompleteStructure X}
  {ι : X → N} {f : Circle × Circle → N} {m l : S.Γ}

/-- The closed curve `z ↦ f (z ^ a, z ^ b)` of the torus represents the element `m ^ a * l ^ b`. -/
theorem represents (h : IsPeripheralPair S.universalCovering ι f m l) (a b : ℤ) :
    S.Represents ι (fun z => f (z ^ a, z ^ b)) (m ^ a * l ^ b) := by
  obtain ⟨F, H, hF, h0, h1⟩ := h
  refine S.represents_iff_exists_equivariant.2 ⟨fun s => F (a * s, b * s),
    ⟨fun z => H ((z.1 ^ a, z.1 ^ b), z.2), by fun_prop⟩, by fun_prop, fun s => ?_, fun z => h0 _,
    fun s => Eq.trans ?_ (h1 (a * s) (b * s))⟩
  · refine Eq.trans ?_ (map_add_int hF a b (a * s) (b * s))
    simp only [mul_add, mul_one]
  · rw [ContinuousMap.coe_mk]
    congr 3 <;> rw [← Circle.exp_intCast_mul] <;> congr 1 <;> ring

end Complete

section TruncatedCusp

variable {w₁ w₂ : ℂ} (h : LinearIndependent ℝ ![w₁, w₂]) (m l : (cuspModel w₁ w₂ h).Γ)

/-- Value. Let `N` be the model of a cusp, the orbit space of `H³` by the translations by `w₁` and
`w₂`, truncated at height one, with the boundary torus `(e ^ (2πis), e ^ (2πit)) ↦ (s w₁ + t w₂,
1)`. The only meridian and longitude of the torus are the translations by `w₁` and `w₂`. -/
theorem isPeripheralPair_truncatedCusp_iff :
    IsPeripheralPair (cuspModel w₁ w₂ h).universalCovering
        (TruncatedCusp.incl : _ → TruncatedCusp w₁ w₂ h) TruncatedCusp.torus m l ↔
      (m : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) = translation w₁ ∧
        (l : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) = translation w₂ := by
  constructor
  · intro hp
    have key (a b : ℤ) : ((m ^ a * l ^ b : (cuspModel w₁ w₂ h).Γ) :
        Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) =
          translation (a * w₁ + b * w₂) := by
      refine (represents_iff_of_translations (S := cuspModel w₁ w₂ h)
        (fun γ => mem_closure_pair_translation) 1 one_pos a b 0 _ (fun s => ?_) _).1
        ((represents_truncatedCusp_iff h _ _).1 (represents hp a b))
      rw [← Circle.exp_intCast_mul, ← Circle.exp_intCast_mul,
        show (a : ℝ) * (2 * π * s) = 2 * π * (s * a) by ring,
        show (b : ℝ) * (2 * π * s) = 2 * π * (s * b) by ring, TruncatedCusp.torus_exp]
      refine congrArg (cuspModel w₁ w₂ h).proj (Hyperbolic.UpperHalfSpace.ext ?_ rfl)
      simp
      ring
    exact ⟨by simpa using key 1 0, by simpa using key 0 1⟩
  · exact fun hml => TruncatedCusp.isPeripheralPair h hml.1 hml.2

/-- A constant map into this manifold has the meridian and the longitude `1`, and no others. -/
theorem isPeripheralPair_truncatedCusp_const_iff (x₀ : TruncatedCusp w₁ w₂ h) :
    IsPeripheralPair (cuspModel w₁ w₂ h).universalCovering
        (TruncatedCusp.incl : _ → TruncatedCusp w₁ w₂ h) (fun _ => x₀) m l ↔ m = 1 ∧ l = 1 := by
  constructor
  · intro hp
    have key (a b : ℤ) : m ^ a * l ^ b = 1 :=
      ((represents_truncatedCusp_iff h _ _).1 (represents hp a b)).eq_one_of_const
    exact ⟨by simpa using key 1 0, by simpa using key 0 1⟩
  · rintro ⟨rfl, rfl⟩
    obtain ⟨p, hp⟩ := (cuspModel w₁ w₂ h).proj_surj x₀.val
    refine ⟨.const _ p, ⟨fun q => TruncatedCusp.collapse (x₀, unitInterval.symm q.2), by fun_prop⟩,
      fun x y => ⟨(one_smul _ p).symm, (one_smul _ p).symm⟩, fun z => ?_, fun x y => ?_⟩
    · rw [ContinuousMap.coe_mk, unitInterval.symm_zero, TruncatedCusp.collapse_one]
    · rw [ContinuousMap.coe_mk, unitInterval.symm_one, TruncatedCusp.collapse_zero, ← hp]
      rfl

end TruncatedCusp

end Published2.HyperbolicDeformation.PeripheralPairSanity
