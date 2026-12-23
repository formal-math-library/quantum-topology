import Canon.Lemmas.Manifold.LineImmersions
import Canon.Topology.Surface.Curve.GoldmanBracket
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.Homotopy.Lifting

open Set CategoryTheory
open scoped Manifold ContDiff Real

universe w

noncomputable section

namespace FreeLoopModule

section Group

variable {G : Type*} [Group G]

/-- `|ab| = |ba|` in `ℤℒ`: conjugate elements have the same free class. -/
theorem classMap_single_mul_comm (a b : G) :
    classMap (Finsupp.single (a * b) 1) = classMap (Finsupp.single (b * a) 1) := by
  have h : IsConj (a * b) (b * a) := isConj_iff.2 ⟨b, by group⟩
  simp only [classMap, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  rw [ConjClasses.mk_eq_mk_iff_isConj.2 h]

/-- In `π = ℤ` the classes of `1` and of the trivial loop are different basis elements of `ℤℒ`. -/
theorem classMap_ofAdd_one_ne :
    classMap (Finsupp.single (Multiplicative.ofAdd (1 : ℤ)) 1) ≠
      classMap (Finsupp.single (1 : Multiplicative ℤ) 1) := by
  simp only [classMap, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  intro h
  have h' := (Finsupp.single_left_inj one_ne_zero).1 h
  rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff_eq] at h'
  have := congrArg Multiplicative.toAdd h'
  simp at this

/-- `ι|α| = |α⁻¹|` on basis elements of `ℤℒ`. -/
@[simp] theorem reverse_single (a : ConjClasses G) (n : ℤ) :
    reverse (Finsupp.single a n) = Finsupp.single (invClass a) n := Finsupp.mapDomain_single

/-- `ι|α| = |α⁻¹|` on conjugacy classes: `invClass` sends the class of `a` to that of `a⁻¹`. -/
@[simp] theorem invClass_mk (a : G) : invClass (ConjClasses.mk a) = ConjClasses.mk a⁻¹ := rfl

/-- Reversing a class twice gives the class back. -/
theorem invClass_invClass (a : ConjClasses G) : invClass (invClass a) = a := by
  revert a
  rw [ConjClasses.forall_isConj]
  intro a
  simp

/-- `ι ∘ ι = id`. -/
theorem reverse_reverse (x : FreeLoopModule G) : reverse (reverse x) = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | single a n => simp only [reverse_single, invClass_invClass]

/-- `ι` fixes the class of the trivial loop. -/
theorem reverse_single_one :
    reverse (Finsupp.single (ConjClasses.mk (1 : G)) 1) = Finsupp.single (ConjClasses.mk 1) 1 := by
  simp

/-- `ι` is not the identity: in `π = ℤ`, `ι|1| = |-1| ≠ |1|`. -/
theorem reverse_ne_self :
    reverse (Finsupp.single (ConjClasses.mk (Multiplicative.ofAdd (1 : ℤ))) 1) ≠
      Finsupp.single (ConjClasses.mk (Multiplicative.ofAdd (1 : ℤ))) 1 := by
  rw [reverse_single, invClass_mk]
  intro h
  have h' := (Finsupp.single_left_inj one_ne_zero).1 h
  rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff_eq] at h'
  have := congrArg Multiplicative.toAdd h'
  simp only [toAdd_inv, toAdd_ofAdd] at this
  omega

/-- Every `α̂ = α + ι α` lies in `Zπ̂`. -/
theorem unorientedClass_mem (a : ConjClasses G) : unorientedClass a ∈ unoriented := by
  rw [unoriented, LinearMap.mem_eqLocus, LinearMap.id_apply, unorientedClass, map_add,
    reverse_reverse]
  exact add_comm _ _

/-- In `π = ℤ` the oriented class `|1|` is not in `Zπ̂`. -/
theorem single_notMem_unoriented :
    Finsupp.single (ConjClasses.mk (Multiplicative.ofAdd (1 : ℤ))) 1 ∉
      (unoriented : Submodule ℤ (FreeLoopModule (Multiplicative ℤ))) := by
  rw [unoriented, LinearMap.mem_eqLocus, LinearMap.id_apply]
  exact reverse_ne_self

/-- The unoriented class of the trivial loop is `2 |1|`. -/
theorem unorientedClass_one :
    unorientedClass (ConjClasses.mk (1 : G)) = 2 • Finsupp.single (ConjClasses.mk 1) 1 := by
  rw [unorientedClass, reverse_single_one, two_smul]

end Group

/-- `|xy| = |yx|` for loops at the same point. -/
theorem ofLoop_mul_comm {S : Type*} [TopologicalSpace S] [PathConnectedSpace S] {p : S}
    (x y : FundamentalGroup.Concat S p) : ofLoop (x * y) = ofLoop (y * x) := by
  simp only [ofLoop, map_mul]
  exact ConjClasses.mk_eq_mk_iff_isConj.2
    (isConj_iff.2 ⟨(PathConnectedSpace.fundamentalGroupMulEquiv S p).symm y, by group⟩)

end FreeLoopModule

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M] [IsManifold (𝓡 1) ∞ M]

/-- A linear map `ℝ → ℝ²` is never onto. -/
theorem range_ne_top_of_euclidean_one
    (L : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) : LinearMap.range L ≠ ⊤ := by
  intro h
  have h1 := LinearMap.finrank_range_le L
  rw [h, finrank_top, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at h1
  omega

namespace IsGenericImmersion

variable {f : M → S}

omit [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 1) ∞ M] in
/-- A generic immersion has no triple point. -/
theorem no_triple_point (hf : IsGenericImmersion f) {x y z : M} (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) (h₁ : f x = f y) (h₂ : f x = f z) : False := by
  have h3 : ({x, y, z} : Set M).encard = 3 := Set.encard_eq_three.2 ⟨x, y, z, hxy, hxz, hyz, rfl⟩
  have hsub : ({x, y, z} : Set M) ⊆ f ⁻¹' {f x} := by
    rintro w (rfl | rfl | rfl)
    · exact rfl
    · exact h₁.symm
    · exact h₂.symm
  have := (Set.encard_le_encard hsub).trans (hf.encard_fiber_le (f x))
  rw [h3] at this
  norm_num at this

omit [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 1) ∞ M] in
/-- At a double point of a generic immersion the two tangent lines are different. -/
theorem range_ne (hf : IsGenericImmersion f) {x y : M} (hxy : x ≠ y) (h : f x = f y) :
    LinearMap.range (show _ →L[ℝ] EuclideanSpace ℝ (Fin 2) from
        mfderiv (𝓡 1) (𝓡 2) f x).toLinearMap ≠
      LinearMap.range (show _ →L[ℝ] EuclideanSpace ℝ (Fin 2) from
        mfderiv (𝓡 1) (𝓡 2) f y).toLinearMap := by
  intro heq
  have htop := hf.transverse x y hxy h
  rw [← heq, sup_idem] at htop
  exact range_ne_top_of_euclidean_one _ htop

omit [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 1) ∞ M] in
/-- The differential of a generic immersion vanishes nowhere. -/
theorem mfderiv_ne_zero (hf : IsGenericImmersion f) (x : M) : mfderiv (𝓡 1) (𝓡 2) f x ≠ 0 := by
  intro h0
  have := hf.injective_mfderiv x (a₁ := (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)))
    (a₂ := (0 : EuclideanSpace ℝ (Fin 1))) (by rw [h0]; rfl)
  simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) this

end IsGenericImmersion

namespace ClosedCurve

omit [IsManifold (𝓡 2) ∞ S] in
/-- A point off the curve is not a simple point. -/
theorem not_isSimplePoint_of_notMem {α : ClosedCurve S} {p : S} (hp : p ∉ range α) :
    ¬ α.IsSimplePoint p :=
  fun ⟨s, hs, _⟩ => hp ⟨s, hs⟩

omit [IsManifold (𝓡 2) ∞ S] in
/-- A point with two preimages is not a simple point. -/
theorem not_isSimplePoint_of_two {α : ClosedCurve S} {s s' : Circle} (hss' : s ≠ s')
    (h : α s = α s') : ¬ α.IsSimplePoint (α s) := by
  rintro ⟨u, -, hu⟩
  exact hss' ((hu s rfl).trans (hu s' h.symm).symm)

omit [IsManifold (𝓡 2) ∞ S] in
/-- The loop at `α(s)` runs counterclockwise: at time `1/4` it is at `α(s e^{iπ/2})`. -/
theorem loopAt_quarter (α : ClosedCurve S) {s : Circle} {p : S} (hs : α s = p) :
    α.loopAt hs ⟨1 / 4, by norm_num, by norm_num⟩ = α (s * Circle.exp (π / 2)) := by
  show α (s * Circle.exp (2 * π * (1 / 4))) = _
  rw [show (2 : ℝ) * π * (1 / 4) = π / 2 by ring]

omit [IsManifold (𝓡 2) ∞ S] in
/-- `α_p` at a simple point is the loop of `α` from the (unique) parameter of `p`. -/
theorem simpleLoop_eq {α : ClosedCurve S} {p : S} (h : α.IsSimplePoint p) {s : Circle}
    (hs : α s = p) : α.simpleLoop p h = FundamentalGroup.Concat.mk (α.loopAt hs) := by
  obtain rfl : s = Classical.choose h := h.unique hs (Classical.choose_spec h).1
  rfl

omit [IsManifold (𝓡 2) ∞ S] in
/-- `det(β', α') = -det(α', β')`. -/
theorem velocityDet_swap (α β : ClosedCurve S) (s t : Circle) :
    β.velocityDet α t s = -α.velocityDet β s t := by
  simp only [velocityDet]; ring

omit [IsManifold (𝓡 2) ∞ S] in
/-- The velocity points along `α`'s orientation: `2π α'(s)` is the derivative at time `0` of the
loop `t ↦ α(s e^{2πit})` of `α` at `α(s)` (the parametrisation of `loopAt`). -/
theorem two_pi_smul_velocity (α : ClosedCurve S) (s : Circle) :
    (2 * π) • α.velocity s =
      (show ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) from
        mfderiv 𝓘(ℝ) (𝓡 2) (fun t : ℝ => α (s * Circle.exp (2 * π * t))) 0) 1 := by
  have hg : MDifferentiableAt 𝓘(ℝ) (𝓡 2) (fun u : ℝ => α (s * Circle.exp u)) 0 :=
    (α.contMDiff.comp (contMDiff_const.mul contMDiff_circleExp)).mdifferentiableAt (by simp)
  have hh : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) (fun t : ℝ => 2 * π * t) 0 :=
    (differentiableAt_id.const_mul _).mdifferentiableAt
  have key : (show ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) from
        mfderiv 𝓘(ℝ) (𝓡 2) (fun t : ℝ => α (s * Circle.exp (2 * π * t))) 0) 1 =
      (show ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) from
        mfderiv 𝓘(ℝ) (𝓡 2) (fun u : ℝ => α (s * Circle.exp u)) 0) ((2 * π) • (1 : ℝ)) := by
    have h := mfderiv_comp_apply_of_eq (x := (0 : ℝ)) (hg := hg) (hf := hh) (hy := mul_zero _)
      (v := (1 : ℝ))
    rw [mfderiv_eq_fderiv, fderiv_const_mul differentiableAt_id, fderiv_fun_id] at h
    exact h
  rw [key, ContinuousLinearMap.map_smul]
  rfl

variable (o : HQFT.ManifoldOrientation (𝓡 2) S)

/-- `ε(p; β, α) = -ε(p; α, β)`. -/
theorem intersectionSign_swap (α β : ClosedCurve S) {s t : Circle} (h : α s = β t) :
    intersectionSign o β α t s = -intersectionSign o α β s t := by
  unfold intersectionSign
  rw [velocityDet_swap, Left.sign_neg, SignType.coe_neg, h, mul_neg]

/-- Reversing the orientation of `S` reverses every crossing sign. -/
theorem intersectionSign_reverse (α β : ClosedCurve S) (s t : Circle) :
    intersectionSign o.reverse α β s t = -intersectionSign o α β s t := by
  simp only [intersectionSign, HQFT.ManifoldOrientation.reverse, Units.val_neg, neg_mul]

section Product

variable {ξ η : FundamentalGroupoid S ⥤ ModuleCat.{w} ℝ}
  (κ : ∀ x, ξ.obj x →ₗ[ℝ] η.obj x →ₗ[ℝ] ℝ) (α β : ClosedCurve S)
  (σ : (FundamentalGroupoid.map ⟨α, α.contMDiff.continuous⟩ ⋙ ξ ⋙ forget _).sections)
  (τ : (FundamentalGroupoid.map ⟨β, β.contMDiff.continuous⟩ ⋙ η ⋙ forget _).sections)

/-- Reversing the orientation of `S` negates the intersection product. -/
theorem intersectionProduct_reverse :
    intersectionProduct o.reverse κ α β σ τ = -intersectionProduct o κ α β σ τ := by
  unfold intersectionProduct
  rw [← finsum_neg_distrib]
  refine finsum_congr fun st => ?_
  rw [intersectionSign_reverse, Int.cast_neg, neg_mul]

/-- Disjoint curves have intersection product `0`. -/
theorem intersectionProduct_of_disjoint (h : ∀ s t, α s ≠ β t) :
    intersectionProduct o κ α β σ τ = 0 := by
  have : IsEmpty {st : Circle × Circle // α st.1 = β st.2} := ⟨fun st => h _ _ st.2⟩
  exact finsum_of_isEmpty _

end Product

section Bracket

variable [PathConnectedSpace S]

omit [IsManifold (𝓡 2) ∞ S] in
/-- `|β_p α_p| = |α_p β_p|`, whichever of the equal points `α(s) = β(t)` is the base point. -/
theorem ofLoop_loopAt_comm (α β : ClosedCurve S) {s t : Circle} {p q : S} (hα : α s = p)
    (hβ : β t = p) (hα' : α s = q) (hβ' : β t = q) :
    FreeLoopModule.ofLoop (FundamentalGroup.Concat.mk (β.loopAt hβ) *
        FundamentalGroup.Concat.mk (α.loopAt hα)) =
      FreeLoopModule.ofLoop (FundamentalGroup.Concat.mk (α.loopAt hα') *
        FundamentalGroup.Concat.mk (β.loopAt hβ')) := by
  subst hα hα'
  rw [FreeLoopModule.ofLoop_mul_comm]

/-- Antisymmetry of the curve bracket: `[β, α] = -[α, β]`. -/
theorem goldmanBracket_swap (α β : ClosedCurve S) :
    β.goldmanBracket o α = -α.goldmanBracket o β := by
  unfold goldmanBracket
  rw [← finsum_neg_distrib]
  let e : {st : Circle × Circle // α st.1 = β st.2} ≃ {ts : Circle × Circle // β ts.1 = α ts.2} :=
    { toFun := fun st => ⟨st.1.swap, st.2.symm⟩, invFun := fun ts => ⟨ts.1.swap, ts.2.symm⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  rw [← finsum_comp_equiv e]
  refine finsum_congr fun st => ?_
  obtain ⟨⟨s, t⟩, h⟩ := st
  show intersectionSign o β α t s • Finsupp.single (FreeLoopModule.ofLoop
      (FundamentalGroup.Concat.mk (β.loopAt h.symm) *
        FundamentalGroup.Concat.mk (α.loopAt (s := s) rfl))) 1 =
    -(intersectionSign o α β s t • Finsupp.single (FreeLoopModule.ofLoop
      (FundamentalGroup.Concat.mk (α.loopAt h) *
        FundamentalGroup.Concat.mk (β.loopAt (s := t) rfl))) 1)
  rw [intersectionSign_swap o α β h, neg_smul, ofLoop_loopAt_comm α β rfl h.symm h rfl]

/-- Reversing the orientation of `S` negates the curve bracket. -/
theorem goldmanBracket_reverse (α β : ClosedCurve S) :
    α.goldmanBracket o.reverse β = -α.goldmanBracket o β := by
  unfold goldmanBracket
  rw [← finsum_neg_distrib]
  refine finsum_congr fun st => ?_
  rw [intersectionSign_reverse, neg_smul]

/-- Disjoint curves have bracket `0`. -/
theorem goldmanBracket_of_disjoint (α β : ClosedCurve S) (h : ∀ s t, α s ≠ β t) :
    α.goldmanBracket o β = 0 := by
  have : IsEmpty {st : Circle × Circle // α st.1 = β st.2} := ⟨fun st => h _ _ st.2⟩
  exact finsum_of_isEmpty _

end Bracket

end ClosedCurve

namespace CurveSanity

attribute [local instance] finrank_real_complex_fact'

/-- `ℂ ≅ ℝ²` as a continuous `ℝ`-linear map, `z ↦ (Re z, Im z)`. -/
def planeCoord : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv

/-- `planeCoord` is injective. -/
theorem planeCoord_injective : Function.Injective planeCoord :=
  Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.injective

/-- The inclusion `Circle → ℂ`, with its domain spelled `Circle` (not the sphere). -/
def circleCoe (z : Circle) : ℂ := z

/-- The round circle in the plane, `z ↦ (Re z, Im z)` on `Circle ⊆ ℂ`. -/
def roundCircle (z : Circle) : EuclideanSpace ℝ (Fin 2) := planeCoord (circleCoe z)

/-- The round circle is an embedding of sets (injective). -/
theorem roundCircle_injective : Function.Injective roundCircle :=
  fun _ _ h => Circle.coe_injective (planeCoord_injective h)

/-- The inclusion `Circle → ℂ` is smooth (Mathlib's `contMDiff_coe_sphere`). -/
theorem contMDiff_circleCoe : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ circleCoe :=
  contMDiff_coe_sphere

/-- The round circle is a smooth map `Circle → ℝ²`. -/
theorem roundCircle_contMDiff : ContMDiff (𝓡 1) (𝓡 2) ∞ roundCircle :=
  planeCoord.contDiff.contMDiff.comp contMDiff_circleCoe

/-- The differential of the inclusion of the unit sphere of `ℂ` is injective at every
point (Mathlib's `injective_mvfderiv_subtypeVal_sphere`, read back through `mvfderiv`). -/
theorem injective_mfderiv_sphereCoe (v : Metric.sphere (0 : ℂ) 1) :
    Function.Injective (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) ((↑) : Metric.sphere (0 : ℂ) 1 → ℂ) v) := by
  have h := injective_mvfderiv_subtypeVal_sphere (E := ℂ) (n := 1) v
  intro a b hab
  apply h
  unfold mvfderiv
  simp only [ContinuousLinearMap.comp_apply, hab]

/-- The differential of the inclusion `Circle → ℂ` is injective at every point
(`Circle` is the unit sphere of `ℂ` by definition). -/
theorem injective_mfderiv_circleCoe (x : Circle) :
    Function.Injective (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) circleCoe x) :=
  injective_mfderiv_sphereCoe x

/-- The chain rule for the round circle, `d(planeCoord ∘ ι) = planeCoord ∘ dι`. -/
theorem mfderiv_roundCircle (x : Circle) :
    mfderiv (𝓡 1) (𝓡 2) roundCircle x =
      planeCoord.comp (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) circleCoe x) := by
  have h : mfderiv (𝓡 1) (𝓡 2) (planeCoord ∘ circleCoe) x =
      (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) planeCoord (circleCoe x)).comp
        (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) circleCoe x) :=
    mfderiv_comp x planeCoord.differentiableAt.mdifferentiableAt
      (contMDiff_circleCoe.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv, planeCoord.fderiv] at h
  exact h

/-- The differential of the round circle is injective at every point. -/
theorem injective_mfderiv_roundCircle (x : Circle) :
    Function.Injective (mfderiv (𝓡 1) (𝓡 2) roundCircle x) := by
  rw [mfderiv_roundCircle]
  intro a b hab
  exact injective_mfderiv_circleCoe x (planeCoord_injective hab)

/-- The round circle `Circle → ℝ²`, `z ↦ (Re z, Im z)`, is a generic immersion of the closed
1-manifold `Circle` into the surface `ℝ²`: smooth, with injective differential, and injective, so
every fibre has at most one point and there is no double point whose transversality is to check
(Goldman §5.5: an embedded closed curve is the simplest generic immersion). -/
theorem roundCircle_generic : IsGenericImmersion roundCircle :=
  { contMDiff := roundCircle_contMDiff
    injective_mfderiv := injective_mfderiv_roundCircle
    encard_fiber_le := fun _p =>
      (Set.encard_le_one_iff.2 fun _a _b ha hb => roundCircle_injective
        ((Set.mem_singleton_iff.1 (Set.mem_preimage.1 ha)).trans
          (Set.mem_singleton_iff.1 (Set.mem_preimage.1 hb)).symm)).trans one_le_two
    transverse := fun _ _ hxy hf => absurd (roundCircle_injective hf) hxy }

/-- **Example with a double point.** The two axes of the plane, as a map of two lines, form a
generic immersion: their one double point, the origin, is transverse. -/
theorem planeCross_generic : IsGenericImmersion Manifold.planeCross := by
  obtain ⟨h1, h2⟩ := Manifold.immersion_sumElim_planeLine (Manifold.single_one_ne_zero 0)
    (Manifold.single_one_ne_zero 1)
  have hl := fun x => (Manifold.mfderiv_sumElimLine_inl
    (Manifold.contMDiff_planeLine (EuclideanSpace.single 0 1))
    (Manifold.contMDiff_planeLine (EuclideanSpace.single 1 1)) x).trans
    (Manifold.mfderiv_planeLine _ x)
  have hr := fun x => (Manifold.mfderiv_sumElimLine_inr
    (Manifold.contMDiff_planeLine (EuclideanSpace.single 0 1))
    (Manifold.contMDiff_planeLine (EuclideanSpace.single 1 1)) x).trans
    (Manifold.mfderiv_planeLine _ x)
  refine ⟨h1, h2, Manifold.encard_preimage_sumElim_planeLine_le (Manifold.single_one_ne_zero 0)
    (Manifold.single_one_ne_zero 1), ?_⟩
  rintro (x | x) (y | y) hxy h
  · exact absurd (congrArg Sum.inl (Manifold.injective_planeLine
      (Manifold.single_one_ne_zero 0) h)) hxy
  · unfold Manifold.planeCross
    rw [hl x, hr y]
    exact Manifold.range_planeLine_sup_eq_top (by simp)
  · unfold Manifold.planeCross
    rw [hr x, hl y]
    exact Manifold.range_planeLine_sup_eq_top (by simp)
  · exact absurd (congrArg Sum.inr (Manifold.injective_planeLine
      (Manifold.single_one_ne_zero 1) h)) hxy

/-- **Non-example: a vanishing differential.** A line parametrised by the cube is smooth and
injective, and no generic immersion, its differential being zero at the origin. -/
theorem not_isGenericImmersion_planeCube :
    ¬ IsGenericImmersion (Manifold.planeCube (EuclideanSpace.single 0 1)) := fun h =>
  h.mfderiv_ne_zero 0 (Manifold.mfderiv_planeCube_zero _)

/-- The derivative of `t |t|` is `2 |t|`. -/
theorem hasDerivAt_mul_abs (t : ℝ) : HasDerivAt (fun t : ℝ => t * |t|) (2 * |t|) t := by
  obtain h | rfl | h := lt_trichotomy t 0
  · exact ((hasDerivAt_id' t).mul (hasDerivAt_abs_neg h)).congr_deriv (by rw [abs_of_neg h]; ring)
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    have h0 : Filter.Tendsto (fun t : ℝ => |t|) (nhdsWithin 0 {0}ᶜ) (nhds (2 * |0|)) := by
      simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    refine h0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp [show t ≠ 0 from ht]
  · exact ((hasDerivAt_id' t).mul (hasDerivAt_abs_pos h)).congr_deriv (by rw [abs_of_pos h]; ring)

/-- **Non-example: a kink.** The graph of `x |x|` is an injective curve whose derivative is
continuous and vanishes nowhere, and no generic immersion: it is no smooth map, its second
derivative jumps at the origin. -/
theorem not_isGenericImmersion_kink :
    ¬ IsGenericImmersion fun x : EuclideanSpace ℝ (Fin 1) =>
      (!₂[x 0, x 0 * |x 0|] : EuclideanSpace ℝ (Fin 2)) := by
  intro h
  have h1 : ContDiff ℝ ∞ fun t : ℝ => t * |t| := by
    simpa [Function.comp_def] using (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp
      (h.contMDiff.contDiff.comp (contDiff_id.smul contDiff_const :
        ContDiff ℝ ∞ fun t : ℝ => t • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))))
  have h2 := ((contDiff_infty_iff_deriv.1 h1).2.differentiable (by simp)).const_mul (1 / 2)
  rw [funext fun t => (hasDerivAt_mul_abs t).deriv] at h2
  exact not_differentiableAt_abs_zero (by simpa using h2 0)

/-- **Graphs.** The graph of a smooth function is a generic immersion of the line. -/
theorem isGenericImmersion_graph {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    IsGenericImmersion fun x : EuclideanSpace ℝ (Fin 1) =>
      (!₂[x 0, f (x 0)] : EuclideanSpace ℝ (Fin 2)) := by
  have hg : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 1) =>
      (!₂[x 0, f (x 0)] : EuclideanSpace ℝ (Fin 2)) := by
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
    · exact hf.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
  have hi : Function.Injective fun x : EuclideanSpace ℝ (Fin 1) => x 0 := fun x y hxy => by
    ext i
    rwa [Subsingleton.elim i 0]
  refine ⟨hg.contMDiff, fun x a b hab => hi ?_, fun p => ?_, fun x y hxy he => ?_⟩
  · have hd := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp x
      (hg.differentiable (by simp) x).hasFDerivAt).unique
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt
    rw [mfderiv_eq_fderiv] at hab
    exact (DFunLike.congr_fun hd a).symm.trans ((congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0)
      hab).trans (DFunLike.congr_fun hd b))
  · exact (Set.encard_le_one_iff.2 fun a b ha hb => hi (congrArg (fun v => v 0)
      (ha.trans hb.symm))).trans one_le_two
  · exact absurd (hi (congrArg (fun v => v 0) he)) hxy

/-- **A flat piece.** A curve that runs along a straight line and then leaves it smoothly is a
generic immersion, though it is not analytic. -/
theorem isGenericImmersion_flatGraph :
    IsGenericImmersion fun x : EuclideanSpace ℝ (Fin 1) =>
      (!₂[x 0, expNegInvGlue (x 0)] : EuclideanSpace ℝ (Fin 2)) :=
  isGenericImmersion_graph expNegInvGlue.contDiff

/-- **Non-example: tangent branches.** One line taken twice is no generic immersion: its two
branches have the same tangent line. -/
theorem not_isGenericImmersion_doubleLine : ¬ IsGenericImmersion Manifold.doubleLine := by
  intro h
  refine h.range_ne (x := Sum.inl (0 : EuclideanSpace ℝ (Fin 1))) (y := Sum.inr 0)
    (by simp) rfl ?_
  unfold Manifold.doubleLine
  rw [(Manifold.mfderiv_sumElimLine_inl (Manifold.contMDiff_planeLine _)
      (Manifold.contMDiff_planeLine _) _).trans (Manifold.mfderiv_planeLine _ _),
    (Manifold.mfderiv_sumElimLine_inr (Manifold.contMDiff_planeLine _)
      (Manifold.contMDiff_planeLine _) _).trans (Manifold.mfderiv_planeLine _ _)]
  rfl

/-- **Non-example: a triple point.** Three lines through the origin in different directions are
no generic immersion, though any two of them cross transversally. -/
theorem not_isGenericImmersion_threeLines : ¬ IsGenericImmersion Manifold.threeLines := fun h =>
  h.no_triple_point (x := Sum.inl 0) (y := Sum.inr (Sum.inl 0)) (z := Sum.inr (Sum.inr 0))
    (by simp) (by simp) (by simp) (by simp [Manifold.threeLines, Manifold.planeLine])
    (by simp [Manifold.threeLines, Manifold.planeLine])

/-- The round circle as a closed curve of the module, `ClosedCurve ℝ²`. -/
def roundCurve : ClosedCurve (EuclideanSpace ℝ (Fin 2)) := ⟨roundCircle, roundCircle_contMDiff⟩

/-- Every point of the round circle is a simple point of it (§2.3: an embedded curve has only
simple points), the first thing the source asks of a curve with no double point. -/
theorem roundCurve_isSimplePoint (s : Circle) : roundCurve.IsSimplePoint (roundCurve s) :=
  ⟨s, rfl, fun _t ht => roundCircle_injective ht⟩

end CurveSanity

end

noncomputable section

namespace FreeLoopModule

/-- The basis vector `|1|` of `ℤℒ` for `G = ℤ` is non-zero: `ℤℒ` is neither the empty nor the
one-point type.
Catalogue: qt-def-free-abelian-group-on-free-homotopy-classes-of-closed-curves. -/
theorem freeLoopModule_single_one_ne_zero :
    (Finsupp.single (ConjClasses.mk (1 : Multiplicative ℤ)) 1 :
      FreeLoopModule (Multiplicative ℤ)) ≠ 0 :=
  Finsupp.single_ne_zero.2 one_ne_zero

/-- `ofLoop γ` is the trivial class exactly when `γ` is the trivial loop.
Catalogue: qt-def-free-abelian-group-on-free-homotopy-classes-of-closed-curves. -/
theorem ofLoop_eq_one_iff {S : Type*} [TopologicalSpace S] [PathConnectedSpace S] {p : S}
    (γ : FundamentalGroup.Concat S p) : ofLoop γ = ConjClasses.mk 1 ↔ γ = 1 := by
  rw [ofLoop, ConjClasses.mk_eq_mk_iff_isConj, isConj_one_left, MulEquiv.map_eq_one_iff]

/-- On every non-trivial based loop `γ ≠ 1`, `ofLoop γ` is not the junk constant `|1|` (the trivial
loop goes to `|1|`, `ofLoop_eq_one_iff`).
Catalogue: qt-def-free-abelian-group-on-free-homotopy-classes-of-closed-curves. -/
theorem ofLoop_ne_one {S : Type*} [TopologicalSpace S] [PathConnectedSpace S] {p : S}
    (γ : FundamentalGroup.Concat S p) (hγ : γ ≠ 1) : ofLoop γ ≠ ConjClasses.mk 1 :=
  fun h => hγ ((ofLoop_eq_one_iff γ).1 h)

end FreeLoopModule

namespace CurveSanity

/-- `|α| ≠ |1|` for every closed curve `α` and every based loop `γ` that traverses `α` once from
`α(1)` (`γ t = α(e^{2πit})`, stated pointwise, not through `loopAt`) and is not null-homotopic, so
`ClosedCurve.freeClass` is not the junk constant `|1|` on such inputs.
Catalogue: qt-def-free-abelian-group-on-free-homotopy-classes-of-closed-curves. -/
theorem freeClass_ne {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [PathConnectedSpace S]
    (α : ClosedCurve S) (γ : Path (α 1) (α 1))
    (hγ : ∀ t : unitInterval, γ t = α (Circle.exp (2 * π * t)))
    (hne : FundamentalGroup.Concat.mk γ ≠ 1) :
    ClosedCurve.freeClass α ≠ ConjClasses.mk 1 := by
  have h : α.loopAt (s := 1) rfl = γ := by
    ext t
    simp only [ClosedCurve.loopAt, Path.coe_mk_mk, one_mul, hγ]
  intro hc
  exact hne (h ▸ (FreeLoopModule.ofLoop_eq_one_iff _).1 hc)

/-- The constant closed curve at the point `3 ∈ ℂ ≅ ℝ²`, off the round circle. -/
def farCurve : ClosedCurve (EuclideanSpace ℝ (Fin 2)) := ⟨fun _ => planeCoord 3, contMDiff_const⟩

/-- The round circle never meets the point `3`.
Catalogue: qt-def-transverse-double-point-intersection-of-curves. -/
theorem roundCurve_ne_farCurve_apply (s t : Circle) : roundCurve s ≠ farCurve t := by
  intro h
  have h1 : planeCoord (circleCoe s) = planeCoord 3 := h
  have h2 : (s : ℂ) = 3 := planeCoord_injective h1
  have h3 := s.norm_coe
  rw [h2] at h3
  norm_num at h3

/-- `ClosedCurve ℝ²` has two distinct explicit elements, the round circle and a constant curve:
it is neither the empty nor the one-point type.
Catalogue: qt-def-simple-point-of-an-immersed-curve. -/
theorem closedCurve_roundCurve_ne_farCurve :
    (roundCurve : ClosedCurve (EuclideanSpace ℝ (Fin 2))) ≠ farCurve :=
  fun h => roundCurve_ne_farCurve_apply 1 1 (congrArg (fun c : ClosedCurve _ => c 1) h)

/-- The velocity of the round circle at `s` is `s i` (read in `ℂ ≅ ℝ²`), never the junk `0`.
Catalogue: qt-def-transverse-double-point-intersection-of-curves. -/
theorem velocity_roundCurve (s : Circle) :
    ClosedCurve.velocity roundCurve s = planeCoord ((s : ℂ) * Complex.I) := by
  have hg : HasDerivAt (fun u : ℝ => (s : ℂ) * Complex.exp (u * Complex.I))
      ((s : ℂ) * Complex.I) 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const Complex.I).cexp.const_mul (s : ℂ)
    simpa using this
  have hf : HasDerivAt (fun u : ℝ => roundCurve (s * Circle.exp u))
      (planeCoord ((s : ℂ) * Complex.I)) 0 :=
    planeCoord.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hg
  unfold ClosedCurve.velocity
  rw [mfderiv_eq_fderiv, hf.hasFDerivAt.fderiv]
  simp

/-- `det(α'(1), α'(i)) = 1` for the round circle `α`, whose velocities there are `(0, 1)` and
`(-1, 0)`: the value is not the junk `0`.
Catalogue: qt-def-transverse-double-point-intersection-of-curves. -/
theorem velocityDet_roundCurve :
    ClosedCurve.velocityDet roundCurve roundCurve 1 (Circle.exp (π / 2)) = 1 := by
  have hI : ((Circle.exp (π / 2) : Circle) : ℂ) = Complex.I := by
    rw [Circle.coe_exp]; push_cast; exact Complex.exp_pi_div_two_mul_I
  simp only [ClosedCurve.velocityDet, velocity_roundCurve, hI, Circle.coe_one, one_mul,
    Complex.I_mul_I]
  simp [planeCoord]

/-- The bracket of the round circle and the constant curve at `3` in `ℝ²` is `0`, for every
orientation: the value coincides with the junk `0` (every bracket on the simply connected plane
is `0`, `|α_p β_p| = |1|` and the crossing signs of two closed plane curves cancel).
Catalogue: qt-con-goldman-bracket. -/
theorem goldmanBracket_roundCurve_farCurve
    (o : HQFT.ManifoldOrientation (𝓡 2) (EuclideanSpace ℝ (Fin 2))) :
    roundCurve.goldmanBracket o farCurve = 0 :=
  ClosedCurve.goldmanBracket_of_disjoint o _ _ roundCurve_ne_farCurve_apply

end CurveSanity

end

noncomputable section

namespace FreeLoopModule

/-- In `π = ℤ`, `ι|1| = |-1|`, and `ι` fixes the class of the trivial loop. These are two explicit
values. Neither is the junk `0`, and the identity map fails the first one, since `|-1| ≠ |1|`.
Catalogue: qt-def-orientation-reversal-involution-on-free-homotopy-classes. -/
theorem reverse_single_ofAdd_one :
    reverse (Finsupp.single (ConjClasses.mk (Multiplicative.ofAdd (1 : ℤ))) 1) =
        Finsupp.single (ConjClasses.mk (Multiplicative.ofAdd (-1 : ℤ))) 1 ∧
      reverse (Finsupp.single (ConjClasses.mk (1 : Multiplicative ℤ)) 1) =
        Finsupp.single (ConjClasses.mk 1) 1 :=
  ⟨by rw [reverse_single, invClass_mk, ofAdd_neg], reverse_single_one⟩

end FreeLoopModule

namespace CurveSanity

section Crossings

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] (o : HQFT.ManifoldOrientation (𝓡 2) S)

/-- At a crossing with independent velocities the sign `ε(p; α, β)` is not `0`.
Catalogue: qt-con-intersection-product-of-two-curve-cycles-with-respect-to-a-c. -/
theorem intersectionSign_ne_zero_of_velocityDet_ne_zero (α β : ClosedCurve S) {s t : Circle}
    (hdet : ClosedCurve.velocityDet α β s t ≠ 0) : ClosedCurve.intersectionSign o α β s t ≠ 0 := by
  unfold ClosedCurve.intersectionSign
  refine mul_ne_zero (Units.ne_zero _) ?_
  rcases hdet.lt_or_gt with h' | h'
  · rw [sign_neg h']; simp
  · rw [sign_pos h']; simp

/-- At a crossing with independent velocities the sign `ε(p; α, β) = ±1` is odd.
Catalogue: qt-con-intersection-product-of-two-curve-cycles-with-respect-to-a-c. -/
theorem intersectionSign_cast_zmod_two (α β : ClosedCurve S) {s t : Circle}
    (hdet : ClosedCurve.velocityDet α β s t ≠ 0) :
    ((ClosedCurve.intersectionSign o α β s t : ℤ) : ZMod 2) = 1 := by
  unfold ClosedCurve.intersectionSign
  rcases hdet.lt_or_gt with h' | h'
  · rw [sign_neg h']
    rcases Int.units_eq_one_or (o.sign (α s)) with h | h <;> simp [h]
  · rw [sign_pos h']
    rcases Int.units_eq_one_or (o.sign (α s)) with h | h <;> simp [h]

/-- If `α` and `β` meet in exactly one point `α(s₀) = β(t₀)`, with independent velocities, and the
pairing of the transported flat sections is non-zero there, then the intersection product is
`±κ(v_ξ(p), v_η(p))`, not the junk `0` (hypotheses on the input curves and sections).
Catalogue: qt-con-intersection-product-of-two-curve-cycles-with-respect-to-a-c. -/
theorem intersectionProduct_ne_zero
    {ξ η : FundamentalGroupoid S ⥤ ModuleCat.{w} ℝ} (κ : ∀ x, ξ.obj x →ₗ[ℝ] η.obj x →ₗ[ℝ] ℝ)
    (α β : ClosedCurve S)
    (σ : (FundamentalGroupoid.map ⟨α, α.contMDiff.continuous⟩ ⋙ ξ ⋙ forget _).sections)
    (τ : (FundamentalGroupoid.map ⟨β, β.contMDiff.continuous⟩ ⋙ η ⋙ forget _).sections)
    {s₀ t₀ : Circle} (h₀ : α s₀ = β t₀) (hone : ∀ s t, α s = β t → s = s₀ ∧ t = t₀)
    (hdet : ClosedCurve.velocityDet α β s₀ t₀ ≠ 0)
    (hκ : κ _ ((ξ.map (eqToHom (congrArg FundamentalGroupoid.mk h₀))).hom (σ.1 ⟨s₀⟩))
      (τ.1 ⟨t₀⟩) ≠ 0) :
    ClosedCurve.intersectionProduct o κ α β σ τ ≠ 0 := by
  unfold ClosedCurve.intersectionProduct
  rw [finsum_eq_single _ (⟨(s₀, t₀), h₀⟩ : {st : Circle × Circle // α st.1 = β st.2})
    (fun x hx => absurd (Subtype.ext (Prod.ext (hone _ _ x.2).1 (hone _ _ x.2).2)) hx)]
  exact mul_ne_zero (Int.cast_ne_zero.2
    (intersectionSign_ne_zero_of_velocityDet_ne_zero o α β hdet)) hκ

end Crossings

end CurveSanity

end

noncomputable section

namespace FreeLoopModule

/-- In `π = ℤ` (the fundamental group of an annulus) reversing the class of the generator `1`
gives the class of `-1`, and that is not the class of `1`: conjugacy classes of `ℤ` are single
elements and `-1 ≠ 1`. The identity map fails the second half, the constant map at the class of
`1` the first.
Catalogue: qt-def-orientation-reversal-involution-on-free-homotopy-classes. -/
theorem invClass_ofAdd_one :
    invClass (ConjClasses.mk (Multiplicative.ofAdd (1 : ℤ))) =
        ConjClasses.mk (Multiplicative.ofAdd (-1 : ℤ)) ∧
      invClass (ConjClasses.mk (Multiplicative.ofAdd (1 : ℤ))) ≠
        ConjClasses.mk (Multiplicative.ofAdd (1 : ℤ)) := by
  have h : invClass (ConjClasses.mk (Multiplicative.ofAdd (1 : ℤ))) =
      ConjClasses.mk (Multiplicative.ofAdd (-1 : ℤ)) := by
    rw [invClass_mk, ofAdd_neg]
  refine ⟨h, ?_⟩
  rw [h, ne_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff_eq]
  intro h'
  have := congrArg Multiplicative.toAdd h'
  simp only [toAdd_ofAdd] at this
  omega

end FreeLoopModule

namespace CurveSanity

/-- The standard orientation of the plane `ℝ²`, every chart sign `+1` (the plane is its
own chart, whose transition derivatives are the identity). -/
def planeOrientation : HQFT.ManifoldOrientation (𝓡 2) (EuclideanSpace ℝ (Fin 2)) where
  sign _ := 1
  eventually_coherent _ := Filter.Eventually.of_forall fun _ => by
    simp only [mul_one, Units.val_one, Int.cast_one, TangentBundle.coordChange_model_space,
      ContinuousLinearMap.toLinearMap_one, map_one, zero_lt_one]

/-- The doubly traversed circle `z ↦ z²` in `ℂ ≅ ℝ²`; every point of its image has the
two preimages `±z`. -/
def doubledCurve : ClosedCurve (EuclideanSpace ℝ (Fin 2)) :=
  ⟨fun z => planeCoord (circleCoe z ^ 2),
    (planeCoord.contDiff.comp (contDiff_id.pow 2)).contMDiff.comp contMDiff_circleCoe⟩

/-- The round circle shifted by `1 + i`, `z ↦ z + 1 + i` in `ℂ ≅ ℝ²`. -/
def shiftCurve : ClosedCurve (EuclideanSpace ℝ (Fin 2)) :=
  ⟨fun z => planeCoord (circleCoe z + (1 + Complex.I)),
    (planeCoord.contDiff.comp (contDiff_id.add contDiff_const)).contMDiff.comp
      contMDiff_circleCoe⟩

/-- The point `(1, 0)` is a simple point of the round circle (its one preimage is `1`), but not a
simple point of the doubly traversed circle `z ↦ z²`, which passes through it at `1` and at `-1`.
A definition that only asks for `p` to lie on the curve holds at both points.
Catalogue: qt-def-simple-point-of-an-immersed-curve. -/
theorem isSimplePoint_roundCurve_doubledCurve :
    roundCurve.IsSimplePoint (planeCoord 1) ∧ ¬ doubledCurve.IsSimplePoint (planeCoord 1) := by
  have hπ : ((Circle.exp π : Circle) : ℂ) = -1 := by
    rw [Circle.coe_exp]; exact Complex.exp_pi_mul_I
  refine ⟨⟨1, ?_, fun t ht => ?_⟩, ?_⟩
  · show planeCoord (circleCoe 1) = planeCoord 1
    simp [circleCoe]
  · have ht' : planeCoord (circleCoe t) = planeCoord 1 := ht
    exact Circle.coe_injective (by simpa [circleCoe] using planeCoord_injective ht')
  · rintro ⟨u, -, hu⟩
    have h1 : doubledCurve 1 = planeCoord 1 := by
      show planeCoord (circleCoe 1 ^ 2) = planeCoord 1
      simp [circleCoe]
    have h2 : doubledCurve (Circle.exp π) = planeCoord 1 := by
      show planeCoord (circleCoe (Circle.exp π) ^ 2) = planeCoord 1
      simp [circleCoe, hπ]
    have h3 := congrArg ((↑) : Circle → ℂ) ((hu 1 h1).trans (hu _ h2).symm)
    rw [hπ, Circle.coe_one] at h3
    norm_num at h3

/-- The loop of the round circle at `(1, 0) = α(1)` is at `(0, 1) = α(i)` at time `1/4`: it runs
once around counterclockwise, `t ↦ e^{2πit}`, and `e^{2πi/4} = i`. The constant loop would be at
`(1, 0)` at that time, and the loop run clockwise at `(0, -1)`.
Catalogue: qt-def-simple-point-of-an-immersed-curve. -/
theorem loopAt_roundCurve_quarter :
    roundCurve.loopAt (s := 1) rfl ⟨1 / 4, by norm_num, by norm_num⟩ = planeCoord Complex.I := by
  show planeCoord (circleCoe (1 * Circle.exp (2 * π * (1 / 4 : ℝ)))) = planeCoord Complex.I
  rw [show (2 : ℝ) * π * (1 / 4) = π / 2 by ring]
  congr 1
  simp only [circleCoe, one_mul, Circle.coe_exp]
  push_cast
  exact Complex.exp_pi_div_two_mul_I

/-- The curves `roundCurve` and `shiftCurve` meet at the parameters `Circle.exp (π / 2)` and
`Circle.exp π`. At that crossing the intersection sign with respect to `planeOrientation` is
`1`. The statement also records the intersection sign there with respect to the reversed
orientation `planeOrientation.reverse`.
Catalogue: qt-con-intersection-product-of-two-curve-cycles-with-respect-to-a-c. -/
theorem intersectionSign_roundCurve_shiftCurve :
    roundCurve (Circle.exp (π / 2)) = shiftCurve (Circle.exp π) ∧
      ClosedCurve.intersectionSign planeOrientation roundCurve shiftCurve
        (Circle.exp (π / 2)) (Circle.exp π) = 1 ∧
      ClosedCurve.intersectionSign planeOrientation.reverse roundCurve shiftCurve
        (Circle.exp (π / 2)) (Circle.exp π) = -1 := by
  have hI : ((Circle.exp (π / 2) : Circle) : ℂ) = Complex.I := by
    rw [Circle.coe_exp]; push_cast; exact Complex.exp_pi_div_two_mul_I
  have hπ : ((Circle.exp π : Circle) : ℂ) = -1 := by
    rw [Circle.coe_exp]; exact Complex.exp_pi_mul_I
  have hv : ∀ s : Circle,
      ClosedCurve.velocity shiftCurve s = planeCoord ((s : ℂ) * Complex.I) := by
    intro s
    have hg : HasDerivAt (fun u : ℝ => (s : ℂ) * Complex.exp (u * Complex.I) + (1 + Complex.I))
        ((s : ℂ) * Complex.I) 0 := by
      have := ((((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const Complex.I).cexp.const_mul
        (s : ℂ)).add_const (1 + Complex.I)
      simpa using this
    have hf : HasDerivAt (fun u : ℝ => shiftCurve (s * Circle.exp u))
        (planeCoord ((s : ℂ) * Complex.I)) 0 :=
      planeCoord.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hg
    unfold ClosedCurve.velocity
    rw [mfderiv_eq_fderiv, hf.hasFDerivAt.fderiv]
    simp
  have hdet : ClosedCurve.velocityDet roundCurve shiftCurve
      (Circle.exp (π / 2)) (Circle.exp π) = 1 := by
    simp only [ClosedCurve.velocityDet, velocity_roundCurve, hv, hI, hπ, Complex.I_mul_I]
    simp [planeCoord]
  refine ⟨?_, ?_, ?_⟩
  · show planeCoord (circleCoe _) = planeCoord (circleCoe _ + (1 + Complex.I))
    simp only [circleCoe, hI, hπ]
    congr 1
    ring
  · simp [ClosedCurve.intersectionSign, planeOrientation, hdet]
  · simp [ClosedCurve.intersectionSign, HQFT.ManifoldOrientation.reverse, planeOrientation, hdet]

end CurveSanity

end

noncomputable section

namespace CurveSanity

attribute [local instance] finrank_real_complex_fact'

/-- The punctured plane `ℝ² ∖ {0}`, an open subset of `ℝ²`, a surface with `π₁ ≅ ℤ`. -/
def puncturedPlane : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨{0}ᶜ, isOpen_compl_singleton⟩

/-- The round circle as a closed curve of the punctured plane. -/
def puncturedCircle : ClosedCurve puncturedPlane :=
  ⟨fun z => ⟨planeCoord (circleCoe z), fun h => Circle.coe_ne_zero z
      (planeCoord_injective (h.trans (map_zero planeCoord).symm))⟩,
    (ContMDiff.subtypeVal_comp_iff _ _).1
      (planeCoord.contDiff.contMDiff.comp contMDiff_circleCoe)⟩

/-- `(1, 0)` is a simple point of the round circle in the punctured plane. -/
theorem puncturedCircle_isSimplePoint : puncturedCircle.IsSimplePoint (puncturedCircle 1) :=
  ⟨1, rfl, fun _t ht =>
    Circle.coe_injective (planeCoord_injective (congrArg Subtype.val ht))⟩

/-- The direction `x ↦ x / |x|` of the punctured plane, read in `ℂ ≅ ℝ²`, a map to `S¹`. -/
def planeDirection : C(puncturedPlane, Circle) where
  toFun x := ⟨Complex.orthonormalBasisOneI.repr.symm x /
      ‖Complex.orthonormalBasisOneI.repr.symm x‖, by
    have hx : Complex.orthonormalBasisOneI.repr.symm x ≠ 0 := by
      intro h
      apply x.2
      show (x : EuclideanSpace ℝ (Fin 2)) = 0
      have h2 := Complex.orthonormalBasisOneI.repr.apply_symm_apply (x : EuclideanSpace ℝ (Fin 2))
      rw [h, map_zero] at h2
      exact h2.symm
    rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_zero_iff_norm,
      norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hx)]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have hc : Continuous fun x : puncturedPlane => Complex.orthonormalBasisOneI.repr.symm x :=
      Complex.orthonormalBasisOneI.repr.symm.continuous.comp continuous_subtype_val
    refine hc.div (Complex.continuous_ofReal.comp (continuous_norm.comp hc)) fun x => ?_
    refine Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 fun h => x.2 ?_)
    show (x : EuclideanSpace ℝ (Fin 2)) = 0
    have h2 := Complex.orthonormalBasisOneI.repr.apply_symm_apply (x : EuclideanSpace ℝ (Fin 2))
    rw [h, map_zero] at h2
    exact h2.symm

/-- The direction of the point `z` of the round circle is `z` itself. -/
theorem planeDirection_puncturedCircle (z : Circle) : planeDirection (puncturedCircle z) = z := by
  apply Circle.ext
  show Complex.orthonormalBasisOneI.repr.symm (planeCoord (circleCoe z)) /
      ‖Complex.orthonormalBasisOneI.repr.symm (planeCoord (circleCoe z))‖ = z
  rw [show Complex.orthonormalBasisOneI.repr.symm (planeCoord (circleCoe z)) = circleCoe z from
    Complex.orthonormalBasisOneI.repr.symm_apply_apply _]
  simp only [circleCoe, Circle.norm_coe, Complex.ofReal_one, div_one]

/-- `0 ∈ ℝ`, a lift of `1 ∈ S¹` along `Circle.exp`. -/
def expFibreZero : Circle.exp ⁻¹' {1} := ⟨0, by simp⟩

/-- The direction loop in `S¹` of the loop of the round circle at `(1, 0)`. -/
def roundCircleLoop : Path (1 : Circle) 1 :=
  ((puncturedCircle.loopAt (s := 1) rfl).map planeDirection.continuous).cast
    (planeDirection_puncturedCircle 1).symm (planeDirection_puncturedCircle 1).symm

/-- `2π` times the winding number around `0` of a loop of the punctured plane at `(1, 0)`:
the end point of the lift from `0` along `Circle.exp` of its direction loop in `S¹`. -/
def loopWinding (g : FundamentalGroup.Concat puncturedPlane (puncturedCircle 1)) : ℝ :=
  (Circle.isCoveringMap_exp.monodromy
    (((MulOpposite.unop g : Path.Homotopic.Quotient _ _).map planeDirection).cast
      (planeDirection_puncturedCircle 1).symm (planeDirection_puncturedCircle 1).symm)
    expFibreZero : ℝ)

/-- On the punctured plane `ℝ² ∖ {0}`, the class `α_p` of the round circle `α` at its simple point
`p = (1, 0)` winds once counterclockwise around `0`: its direction loop `t ↦ e^{2πit}` in `S¹`
lifts along `Circle.exp` from `0` to `Γ(t) = 2πt`, so its winding, times `2π`, is `2π`. The trivial
class (a junk `1`) has winding `0`, and the inverse class `α_p⁻¹` has `-2π`.
Catalogue: qt-def-simple-point-of-an-immersed-curve. -/
theorem loopWinding_simpleLoop :
    loopWinding (puncturedCircle.simpleLoop (puncturedCircle 1) puncturedCircle_isSimplePoint) =
      2 * π := by
  have gen : ∀ {s : Circle} (hs : puncturedCircle s = puncturedCircle 1),
      puncturedCircle.simpleLoop (puncturedCircle 1) puncturedCircle_isSimplePoint =
        FundamentalGroup.Concat.mk (puncturedCircle.loopAt hs) := by
    intro s hs
    obtain rfl : s = Classical.choose puncturedCircle_isSimplePoint :=
      puncturedCircle_isSimplePoint.unique hs
        (Classical.choose_spec puncturedCircle_isSimplePoint).1
    rfl
  rw [gen rfl]
  show ((Circle.isCoveringMap_exp.monodromy (Path.Homotopic.Quotient.mk roundCircleLoop)
    expFibreZero : ℝ)) = 2 * π
  have h := (Circle.isCoveringMap_exp.eq_liftPath_iff'
    (Γ := ⟨fun t : unitInterval => 2 * π * t, by fun_prop⟩)
    (γ := roundCircleLoop.toContinuousMap) (e := 0) (by simp)).2 ⟨?_, ?_⟩
  · change Circle.isCoveringMap_exp.liftPath roundCircleLoop.toContinuousMap 0 _ 1 = _
    rw [← h]; simp
  · funext t
    show Circle.exp (2 * π * t) = planeDirection (puncturedCircle (1 * Circle.exp (2 * π * t)))
    rw [planeDirection_puncturedCircle, one_mul]
  · simp

end CurveSanity

end

namespace ClosedCurve

/-- **No simple loop at a double point.**  If a closed curve `α` passes through `p` at two
different parameters, no class of loops at `p` is the simple loop `α_p`: the point `p` is not a
simple point of `α`, so `α_p` is not defined there. -/
theorem simpleLoop_ne_of_two {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] {α : ClosedCurve S} {s s' : Circle}
    (hss' : s ≠ s') (h : α s = α s') (g : FundamentalGroup.Concat S (α s)) :
    ¬ ∃ hp : α.IsSimplePoint (α s), g = α.simpleLoop (α s) hp :=
  fun ⟨hp, _⟩ => not_isSimplePoint_of_two hss' h hp

end ClosedCurve
