/-
Tests for generic immersions of surfaces in 4-manifolds.
-/
import Canon.TopologicalFour.Immersion.GenericImmersion
import Canon.Lemmas.Manifold.Intersection
import Canon.Lemmas.TopologicalFour.Immersion.HalfPlanes
import Canon.Manifold.Models.ClosedBallOrientation
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-!
# Tests for generic immersions

* A disc embedded neatly and the flat half-plane of the half-space are generic immersions; so are two half-planes that meet
  transversely in one interior point, and the Whitney sphere, which has one double point and is
  not injective.
* Not generic: a half-plane tangent to the boundary, one inside the interior, a smooth injection
  with a singular point, two half-planes meeting along a line, two meeting on the boundary and
  three through one point.
* Not generic either: a plane whose image is not closed.
* A neat embedding of a compact surface is a generic immersion.
-/

namespace TopologicalFour.GenericImmersionTests

noncomputable section

open scoped Manifold ContDiff
open Function

open HalfSpaceModels

section General

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {A : Type*} [TopologicalSpace A] [ChartedSpace H A]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]

/-- A neat embedding of a compact surface is a generic immersion: nothing is asked of double
points that are not there. -/
theorem isGenericImmersion_of_injective [CompactSpace A] [T2Space M] {f : A → M}
    (hf : ContMDiff I (𝓡∂ 4) ∞ f) (hd : ∀ a, Injective (mfderiv I (𝓡∂ 4) f a))
    (hb : ∀ a, (𝓡∂ 4).IsBoundaryPoint (f a) ↔ I.IsBoundaryPoint a)
    (ht : ∀ a, I.IsBoundaryPoint a →
      ∃ u, (show EuclideanSpace ℝ (Fin 4) from mfderiv I (𝓡∂ 4) f a u) 0 ≠ 0)
    (hi : Injective f) : IsGenericImmersion I f :=
  ⟨hf.continuous.isProperMap, hf, hd, hb, ht, fun _ _ _ h => hi h,
    fun _ _ hne h => absurd (hi h) hne, fun _ _ _ h _ => Or.inl (hi h)⟩

/-- The double points of a generic immersion lie in the interior, for both sheets. -/
theorem not_isBoundaryPoint_of_eq {f : A → M} (h : IsGenericImmersion I f) {a b : A}
    (hne : a ≠ b) (he : f a = f b) : ¬ I.IsBoundaryPoint a ∧ ¬ I.IsBoundaryPoint b :=
  ⟨fun ha => hne (h.boundary_injective a b ha he),
    fun hb => hne (h.boundary_injective b a hb he.symm).symm⟩

end General

/-- Value: the flat half-plane `(u, v, 0, 0)` is a generic immersion. -/
theorem isGenericImmersion_plane :
    IsGenericImmersion (𝓡∂ 2) (plane 0 1 0 0 0 0 0 0) := by
  have hL : Injective (planeCLM 0 1 0 0 0 0) := injective_planeCLM (Or.inl one_ne_zero)
  have hemb := isClosedEmbedding_halfPlaneMap (planeCLM 0 1 0 0 0 0) !₂[0, 0, 0, 0] (by simp)
    (planeCLM_apply_zero 0 1 0 0 0 0) hL
  refine ⟨hemb.isProperMap, contMDiff_halfPlaneMap _ _ _ _, fun p => ?_,
    isBoundaryPoint_plane_iff 0 1 0 0 0 0 0 0, fun p _ => ?_, fun p q _ h => hemb.injective h,
    fun p q hne h => absurd (hemb.injective h) hne, fun p q r h _ => Or.inl (hemb.injective h)⟩
  · rw [(hasMFDerivAt_plane 0 1 0 0 0 0 0 0 p).mfderiv]
    exact hL
  · refine ⟨(EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : EuclideanSpace ℝ (Fin 2)), ?_⟩
    rw [(hasMFDerivAt_plane 0 1 0 0 0 0 0 0 p).mfderiv]
    change planeCLM 0 1 0 0 0 0 (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 ≠ 0
    rw [planeCLM_apply_zero]
    simp

/-- A half-plane whose edge lies in the interior of the half-space is not a generic immersion. -/
theorem not_isGenericImmersion_liftedPlane : ¬ IsGenericImmersion (𝓡∂ 2) liftedPlane := by
  intro h
  let o : EuclideanHalfSpace 2 := ⟨0, le_rfl⟩
  have h1 := (h.isBoundaryPoint_iff o).2 ((isBoundaryPoint_iff o).2 rfl)
  rw [isBoundaryPoint_iff] at h1
  simp [o, liftedPlane, halfPlaneMap] at h1

/-- A surface tangent to the boundary along its edge is not a generic immersion, although it is
an injective immersion taking exactly the edge to the boundary. -/
theorem not_isGenericImmersion_tangentPlane : ¬ IsGenericImmersion (𝓡∂ 2) tangentPlane := by
  intro h
  let o : EuclideanHalfSpace 2 := ⟨0, le_rfl⟩
  obtain ⟨u, hu⟩ := h.transverse_boundary o ((isBoundaryPoint_iff o).2 rfl)
  rw [(hasMFDerivAt_tangentPlane o).mfderiv] at hu
  exact hu (by change 2 * (0 : ℝ) * _ = 0; simp)

/-- A smooth injection with a singular point is not a generic immersion. -/
theorem not_isGenericImmersion_singularPlane : ¬ IsGenericImmersion (𝓡∂ 2) singularPlane := by
  intro h
  let o : EuclideanHalfSpace 2 := ⟨0, le_rfl⟩
  have hv : HasMFDerivAt (𝓡∂ 2) (𝓡∂ 4) singularPlane o
      ((planeCLM 0 0 0 0 0 0)) := by
    refine hasMFDerivAt_of_hasFDerivAt (G := fun u : EuclideanSpace ℝ (Fin 2) =>
      !₂[u 0, u 1 ^ 3, 0, 0]) (fun _ => rfl) ?_
    rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp]
    intro i
    rw [hasFDerivWithinAt_univ]
    have h : ∀ j : Fin 2, HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) => u j)
        (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) o.1 := fun j =>
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
    fin_cases i
    · exact (h 0).congr_fderiv (by ext u; simp [planeCLM_apply])
    · exact ((h 1).pow 3).congr_fderiv (by ext u; simp [planeCLM_apply, o])
    · exact (hasFDerivAt_const _ _).congr_fderiv (by ext u; simp [planeCLM_apply])
    · exact (hasFDerivAt_const _ _).congr_fderiv (by ext u; simp [planeCLM_apply])
  have h1 := h.injective_mfderiv o
  rw [hv.mfderiv] at h1
  have h2 := @h1 (EuclideanSpace.single (1 : Fin 2) (1 : ℝ) : EuclideanSpace ℝ (Fin 2))
    (0 : EuclideanSpace ℝ (Fin 2)) (by
      change planeCLM 0 0 0 0 0 0 _ = planeCLM 0 0 0 0 0 0 _
      ext i; fin_cases i <;> simp [planeCLM_apply])
  simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h2

/-- The dome `(x, y) ↦ (1 - x² - y², x, y, 0)` over the closed disc, with edge in the boundary. -/
def dome (p : Manifold.ClosedBall 2) : EuclideanHalfSpace 4 :=
  ⟨!₂[1 - p.val 0 ^ 2 - p.val 1 ^ 2, p.val 0, p.val 1, 0], by
    have h := p.norm_val_le
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_one, Fin.sum_univ_two] at h
    simp only [Real.norm_eq_abs, sq_abs] at h
    simp
    linarith⟩

/-- The differential of the map `(x, y) ↦ (1 - x² - y², x, y, 0)`. -/
def domeDeriv (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => !₂[-(2 * p 0 * u 0) - 2 * p 1 * u 1, u 0, u 1, 0]
      map_add' := fun u v => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c u => by ext i; fin_cases i <;> simp <;> ring }

theorem norm_eq_one_iff (v : EuclideanSpace ℝ (Fin 2)) : ‖v‖ = 1 ↔ v 0 ^ 2 + v 1 ^ 2 = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_two]
  simp [sq_abs]

/-- Value: an embedded disc meeting the boundary in its edge is a generic immersion. -/
theorem isGenericImmersion_dome : IsGenericImmersion (𝓡∂ 2) dome := by
  let G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 4) :=
    fun u => !₂[1 - u 0 ^ 2 - u 1 ^ 2, u 0, u 1, 0]
  have hG : ContDiff ℝ ∞ G := by
    refine contDiff_piLp' 2 fun i => ?_
    fin_cases i
    · exact (contDiff_const.sub ((contDiff_piLp_apply 2).pow 2)).sub
        ((contDiff_piLp_apply 2).pow 2)
    · exact contDiff_piLp_apply 2
    · exact contDiff_piLp_apply 2
    · exact contDiff_const
  have hd : ∀ v, HasFDerivAt G (domeDeriv v) v := fun v => by
    rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp]
    intro i
    rw [hasFDerivWithinAt_univ]
    have h : ∀ j : Fin 2, HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) => u j)
        (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) v := fun j =>
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
    fin_cases i
    · exact (((h 0).pow 2).const_sub 1 |>.sub ((h 1).pow 2)).congr_fderiv
        (by ext u; simp [domeDeriv])
    · exact (h 0).congr_fderiv (by ext u; simp [domeDeriv])
    · exact (h 1).congr_fderiv (by ext u; simp [domeDeriv])
    · exact (hasFDerivAt_const _ _).congr_fderiv (by ext u; simp [domeDeriv])
  have hm : ∀ p : Manifold.ClosedBall 2, HasMFDerivAt (𝓡∂ 2) (𝓡∂ 4) dome p
      ((domeDeriv p.val).comp (mfderiv (𝓡∂ 2) (𝓡 2) Manifold.ClosedBall.val p)) := fun p =>
    hasMFDerivAt_of_val ((hd p.val).hasMFDerivAt.comp p
      ((Manifold.ClosedBall.contMDiff_val p).mdifferentiableAt (by simp)).hasMFDerivAt)
  have hinj : ∀ v, Injective (domeDeriv v) := fun v a b h => by
    have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 4) => w 1) h
    have h2 := congrArg (fun w : EuclideanSpace ℝ (Fin 4) => w 2) h
    simp [domeDeriv] at h1 h2
    ext i; fin_cases i <;> assumption
  have : T2Space (EuclideanHalfSpace 4) := (𝓡∂ 4).isClosedEmbedding.isEmbedding.t2Space
  refine isGenericImmersion_of_injective
    (contMDiff_of_val (hG.comp_contMDiff Manifold.ClosedBall.contMDiff_val)) (fun p => ?_)
    (fun p => ?_) (fun p hp => ?_) fun p q h => ?_
  · rw [(hm p).mfderiv]
    exact (hinj p.val).comp (Manifold.ClosedBall.injective_mfderiv_val p)
  · rw [isBoundaryPoint_iff, Manifold.ClosedBall.isBoundaryPoint_iff, norm_eq_one_iff]
    simp [dome]
    constructor <;> intro h <;> linarith
  · rw [Manifold.ClosedBall.isBoundaryPoint_iff, norm_eq_one_iff] at hp
    obtain ⟨u, hu⟩ := (Manifold.ClosedBall.bijective_mfderiv_val p).2 p.val
    refine ⟨u, ?_⟩
    rw [(hm p).mfderiv]
    change domeDeriv p.val (mfderiv (𝓡∂ 2) (𝓡 2) Manifold.ClosedBall.val p u) 0 ≠ 0
    rw [hu]
    simp [domeDeriv]
    intro h
    nlinarith
  · have h1 := congrArg (fun w : EuclideanHalfSpace 4 => w.1 1) h
    have h2 := congrArg (fun w : EuclideanHalfSpace 4 => w.1 2) h
    simp [dome] at h1 h2
    refine Manifold.ClosedBall.ext ?_
    ext i; fin_cases i <;> assumption

/-- Value: two half-planes meeting transversely in an interior point form a generic immersion. -/
theorem isGenericImmersion_crossingPlanes :
    IsGenericImmersion (𝓡∂ 2) crossingPlanes := by
  have hemb₁ := isClosedEmbedding_halfPlaneMap (planeCLM 0 1 0 0 0 0) !₂[0, 0, 0, 0] (by simp)
    (planeCLM_apply_zero 0 1 0 0 0 0) (injective_planeCLM (Or.inl one_ne_zero))
  have hemb₂ := isClosedEmbedding_halfPlaneMap (planeCLM 0 0 1 0 0 1) !₂[0, 0, -1, 0] (by simp)
    (planeCLM_apply_zero 0 0 1 0 0 1) (injective_planeCLM (Or.inr (Or.inr one_ne_zero)))
  refine ⟨isProperMap_sumElim hemb₁.isProperMap hemb₂.isProperMap,
    (contMDiff_halfPlaneMap _ _ _ _).sumElim (contMDiff_halfPlaneMap _ _ _ _), ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · rintro (p | p)
    · rw [(hasMFDerivAt_crossingPlanes_inl p).mfderiv]
      exact injective_planeCLM (Or.inl one_ne_zero)
    · rw [(hasMFDerivAt_crossingPlanes_inr p).mfderiv]
      exact injective_planeCLM (Or.inr (Or.inr one_ne_zero))
  · rintro (p | p)
    · rw [isBoundaryPoint_inl_iff]; exact isBoundaryPoint_plane_iff _ _ _ _ _ _ _ _ p
    · rw [isBoundaryPoint_inr_iff]; exact isBoundaryPoint_plane_iff _ _ _ _ _ _ _ _ p
  · rintro (p | p) -
    · refine ⟨(EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : EuclideanSpace ℝ (Fin 2)), ?_⟩
      rw [(hasMFDerivAt_crossingPlanes_inl p).mfderiv]
      change planeCLM 0 1 0 0 0 0 (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 ≠ 0
      simp [planeCLM_apply_zero]
    · refine ⟨(EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : EuclideanSpace ℝ (Fin 2)), ?_⟩
      rw [(hasMFDerivAt_crossingPlanes_inr p).mfderiv]
      change planeCLM 0 0 1 0 0 1 (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 ≠ 0
      simp [planeCLM_apply_zero]
  · rintro (p | p) (q | q) hp h <;>
      simp only [isBoundaryPoint_inl_iff, isBoundaryPoint_inr_iff, isBoundaryPoint_iff] at hp
    · exact congrArg Sum.inl (hemb₁.injective h)
    · rw [((crossingPlanes_eq_iff p q).1 h).1.1] at hp; norm_num at hp
    · rw [((crossingPlanes_eq_iff q p).1 h.symm).2.1] at hp; norm_num at hp
    · exact congrArg Sum.inr (hemb₂.injective h)
  · rintro (p | p) (q | q) hne h
    · exact absurd (congrArg Sum.inl (hemb₁.injective h)) hne
    · intro w
      refine ⟨((!₂[w 0 - w 2, w 1] : EuclideanSpace ℝ (Fin 2)),
        (!₂[w 2, w 3] : EuclideanSpace ℝ (Fin 2))), ?_⟩
      rw [Manifold.sumDeriv_apply, (hasMFDerivAt_crossingPlanes_inl p).mfderiv,
        (hasMFDerivAt_crossingPlanes_inr q).mfderiv]
      change planeCLM 0 1 0 0 0 0 _ + planeCLM 0 0 1 0 0 1 _ = w
      ext i; fin_cases i <;> simp [planeCLM_apply]
    · intro w
      refine ⟨((!₂[w 2, w 3] : EuclideanSpace ℝ (Fin 2)),
        (!₂[w 0 - w 2, w 1] : EuclideanSpace ℝ (Fin 2))), ?_⟩
      rw [Manifold.sumDeriv_apply, (hasMFDerivAt_crossingPlanes_inr p).mfderiv,
        (hasMFDerivAt_crossingPlanes_inl q).mfderiv]
      change planeCLM 0 0 1 0 0 1 _ + planeCLM 0 1 0 0 0 0 _ = w
      ext i; fin_cases i <;> simp [planeCLM_apply]
    · exact absurd (congrArg Sum.inr (hemb₂.injective h)) hne
  · intro a b c hab hac
    have huniq : ∀ p q r, crossingPlanes (Sum.inl p) = crossingPlanes (Sum.inl q) →
        crossingPlanes (Sum.inr r) = crossingPlanes (Sum.inl q) → p = q := fun p q r h _ =>
      hemb₁.injective h
    rcases a with p | p <;> rcases b with q | q <;> rcases c with r | r
    · exact Or.inl (congrArg Sum.inl (hemb₁.injective hab))
    · exact Or.inl (congrArg Sum.inl (hemb₁.injective hab))
    · exact Or.inr (Or.inl (congrArg Sum.inl (hemb₁.injective hac)))
    · exact Or.inr (Or.inr (congrArg Sum.inr (hemb₂.injective (hab.symm.trans hac))))
    · exact Or.inr (Or.inr (congrArg Sum.inl (hemb₁.injective (hab.symm.trans hac))))
    · exact Or.inr (Or.inl (congrArg Sum.inr (hemb₂.injective hac)))
    · exact Or.inl (congrArg Sum.inr (hemb₂.injective hab))
    · exact Or.inl (congrArg Sum.inr (hemb₂.injective hab))

/-- Value: the crossing point is a double point, so a generic immersion need not be injective. -/
theorem not_injective_crossingPlanes : ¬ Injective crossingPlanes := by
  intro h
  let p : EuclideanHalfSpace 2 := ⟨!₂[1, 0], by simp⟩
  exact Sum.inl_ne_inr (h ((crossingPlanes_eq_iff p p).2 (by simp [p])) :
    (Sum.inl p : EuclideanHalfSpace 2 ⊕ EuclideanHalfSpace 2) = Sum.inr p)

/-- Two sheets meeting along a line are not transverse, so they do not form a generic
immersion. -/
theorem not_isGenericImmersion_tangentPair : ¬ IsGenericImmersion (𝓡∂ 2) tangentPair := by
  intro h
  let p : EuclideanHalfSpace 2 := ⟨!₂[1, 0], by simp⟩
  have he : tangentPair (Sum.inl p) = tangentPair (Sum.inr p) := by
    refine Subtype.ext ?_
    simp [tangentPair, plane_val, p]
  obtain ⟨x, hx⟩ := h.transverse_of_eq _ _ Sum.inl_ne_inr he
    (EuclideanSpace.single (3 : Fin 4) (1 : ℝ))
  have h1 : HasMFDerivAt (𝓡∂ 2) (𝓡∂ 4) tangentPair (Sum.inl p) (planeCLM 0 1 0 0 0 0) :=
    hasMFDerivAt_sumElim_inl (hasMFDerivAt_plane _ _ _ _ _ _ _ _ p)
  have h2 : HasMFDerivAt (𝓡∂ 2) (𝓡∂ 4) tangentPair (Sum.inr p) (planeCLM 0 1 1 0 0 0) :=
    hasMFDerivAt_sumElim_inr (hasMFDerivAt_plane _ _ _ _ _ _ _ _ p)
  rw [← Prod.mk.eta (p := x), Manifold.sumDeriv_apply, h1.mfderiv, h2.mfderiv] at hx
  change planeCLM 0 1 0 0 0 0 x.1 + planeCLM 0 1 1 0 0 0 x.2 = _ at hx
  simpa [planeCLM_apply] using congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 3) hx

/-- Sheets meeting on the boundary do not form a generic immersion: double points are interior. -/
theorem not_isGenericImmersion_boundaryPair : ¬ IsGenericImmersion (𝓡∂ 2) boundaryPair := by
  intro h
  let o : EuclideanHalfSpace 2 := ⟨0, le_rfl⟩
  refine Sum.inl_ne_inr (h.boundary_injective (Sum.inl o) (Sum.inr o) ?_ ?_)
  · rw [isBoundaryPoint_inl_iff, isBoundaryPoint_iff]; rfl
  · refine Subtype.ext ?_
    simp [boundaryPair, plane_val, o]

/-- Three sheets through one point do not form a generic immersion. -/
theorem not_isGenericImmersion_triplePlanes : ¬ IsGenericImmersion (𝓡∂ 2) triplePlanes := by
  intro h
  let p : EuclideanHalfSpace 2 := ⟨!₂[1, 0], by simp⟩
  have h1 : triplePlanes (Sum.inl (Sum.inl p)) = triplePlanes (Sum.inl (Sum.inr p)) :=
    (crossingPlanes_eq_iff p p).2 (by simp [p])
  have h2 : triplePlanes (Sum.inl (Sum.inl p)) = triplePlanes (Sum.inr p) := by
    refine Subtype.ext ?_
    simp [triplePlanes, crossingPlanes, plane_val, p]
  rcases h.no_triple _ _ _ h1 h2 with h3 | h3 | h3 <;> simp at h3

attribute [local instance] HalfSpaceModels.fact_finrank

theorem injective_mfderiv_whitneySphere (s : Sphere) :
    Injective (mfderiv (𝓡 2) (𝓡∂ 4) whitneySphere s) := by
  rw [(hasMFDerivAt_whitneySphere s).mfderiv]
  intro (u : EuclideanSpace ℝ (Fin 2)) (v : EuclideanSpace ℝ (Fin 2)) huv
  refine injective_inclusionDeriv s (sub_eq_zero.1 ?_)
  suffices h : inclusionDeriv s (u - v) = 0 from (map_sub (inclusionDeriv s) u v).symm.trans h
  have ht : inner ℝ (s : EuclideanSpace ℝ (Fin 3)) (inclusionDeriv s (u - v)) = 0 :=
    (mem_range_inclusionDeriv_iff s _).1 ⟨u - v, rfl⟩
  have h0 : whitneyDeriv s (inclusionDeriv s (u - v)) = 0 := by
    rw [map_sub, map_sub]; exact sub_eq_zero.2 huv
  generalize inclusionDeriv s (u - v) = w at ht h0
  have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) h0
  have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 1) h0
  have e2 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 2) h0
  have e3 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 3) h0
  simp [whitneyDeriv_apply] at e0 e1 e2 e3
  simp [PiLp.inner_apply, Fin.sum_univ_three, e0, e2] at ht
  have hw : w 2 = 0 := by
    by_contra hne
    have hx : (s : EuclideanSpace ℝ (Fin 3)) 0 = 0 := by
      simpa [e0, hne] using e1
    have hy : (s : EuclideanSpace ℝ (Fin 3)) 1 = 0 := by
      simpa [e2, hne] using e3
    have hz : (s : EuclideanSpace ℝ (Fin 3)) 2 = 0 := by
      simpa [hne] using ht
    simpa [hx, hy, hz] using sum_sq_eq_one s
  ext i
  fin_cases i <;> simp [e0, e2, hw]

theorem exists_inclusionDeriv_northPole (a b : ℝ) :
    ∃ u, inclusionDeriv northPole u = !₂[a, b, 0] := by
  rw [mem_range_inclusionDeriv_iff]
  simp [northPole, PiLp.inner_apply, Fin.sum_univ_three]

theorem exists_inclusionDeriv_southPole (a b : ℝ) :
    ∃ u, inclusionDeriv southPole u = !₂[a, b, 0] := by
  rw [mem_range_inclusionDeriv_iff]
  simp [southPole, PiLp.inner_apply, Fin.sum_univ_three]

/-- Value: the Whitney sphere is a generic immersion with a double point, so it is not
injective. -/
theorem isGenericImmersion_whitneySphere :
    IsGenericImmersion (𝓡 2) whitneySphere ∧ ¬ Injective whitneySphere := by
  have : T2Space (EuclideanHalfSpace 4) := (𝓡∂ 4).isClosedEmbedding.isEmbedding.t2Space
  refine ⟨⟨contMDiff_whitneySphere.continuous.isProperMap, contMDiff_whitneySphere,
    injective_mfderiv_whitneySphere, fun s => ?_, fun s hs => ?_, fun s t hs _ => ?_, ?_, ?_⟩,
    fun h => northPole_ne_southPole (h ((whitneySphere_eq_iff _ _).2 (Or.inr (Or.inl ⟨rfl, rfl⟩))))⟩
  · have h1 : ¬ (𝓡∂ 4).IsBoundaryPoint (whitneySphere s) := by
      rw [isBoundaryPoint_iff]
      exact ne_of_gt (lt_of_lt_of_le one_pos (one_le_whitneyMap_zero s))
    simp [h1, ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint,
      BoundarylessManifold.isInteriorPoint]
  · exact absurd BoundarylessManifold.isInteriorPoint
      ((ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).1 hs)
  · exact absurd BoundarylessManifold.isInteriorPoint
      ((ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).1 hs)
  · intro s t hne he w
    rcases (whitneySphere_eq_iff s t).1 he with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd h hne
    · obtain ⟨u, hu⟩ := exists_inclusionDeriv_northPole ((w 0 + w 1) / 2) ((w 2 + w 3) / 2)
      obtain ⟨v, hv⟩ := exists_inclusionDeriv_southPole ((w 0 - w 1) / 2) ((w 2 - w 3) / 2)
      refine ⟨(u, v), ?_⟩
      rw [Manifold.sumDeriv_apply, (hasMFDerivAt_whitneySphere _).mfderiv,
        (hasMFDerivAt_whitneySphere _).mfderiv]
      change whitneyDeriv northPole (inclusionDeriv northPole u) +
        whitneyDeriv southPole (inclusionDeriv southPole v) = w
      rw [hu, hv]
      ext i
      fin_cases i <;> simp [whitneyDeriv_apply, northPole, southPole] <;> ring
    · obtain ⟨u, hu⟩ := exists_inclusionDeriv_southPole ((w 0 - w 1) / 2) ((w 2 - w 3) / 2)
      obtain ⟨v, hv⟩ := exists_inclusionDeriv_northPole ((w 0 + w 1) / 2) ((w 2 + w 3) / 2)
      refine ⟨(u, v), ?_⟩
      rw [Manifold.sumDeriv_apply, (hasMFDerivAt_whitneySphere _).mfderiv,
        (hasMFDerivAt_whitneySphere _).mfderiv]
      change whitneyDeriv southPole (inclusionDeriv southPole u) +
        whitneyDeriv northPole (inclusionDeriv northPole v) = w
      rw [hu, hv]
      ext i
      fin_cases i <;> simp [whitneyDeriv_apply, northPole, southPole] <;> ring
  · intro a b c hab hac
    rcases (whitneySphere_eq_iff a b).1 hab with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl h
    all_goals
      rcases (whitneySphere_eq_iff _ c).1 hac with h | ⟨h, rfl⟩ | ⟨h, rfl⟩
      · exact Or.inr (Or.inl h)
      all_goals first
        | exact Or.inr (Or.inr rfl)
        | exact absurd h northPole_ne_southPole
        | exact absurd h northPole_ne_southPole.symm

/-- An injective immersion into the interior whose image is not closed is not proper, so not a
generic immersion. -/
theorem not_isGenericImmersion_expPlane : ¬ IsGenericImmersion (𝓡 2) expPlane :=
  fun h => not_isProperMap_expPlane h.isProperMap

end

end TopologicalFour.GenericImmersionTests
