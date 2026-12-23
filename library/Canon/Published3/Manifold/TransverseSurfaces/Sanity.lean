/-
Tests for transverse submanifolds.
-/
import Canon.Geometry.Manifold.ProperlyEmbedded
import Canon.Lemmas.FurtherTheory.IntersectionNumber.Examples
import Canon.Lemmas.Links3.Manifold.TransverseSpheres
import Canon.Published3.Manifold.TransverseSurfaces
import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# Tests for `Published3.AreTransverseSurfaces`

* **Submanifolds given by embeddings.** The images of a compact manifold, properly embedded, and of
  a closed manifold, embedded in the interior, are transverse exactly when the tangent spaces span
  at every common point.
* **Properties.** A nonempty submanifold has one dimension, and of a model without boundary only the
  dimension matters. The order of two closed submanifolds does not matter. Transverse submanifolds
  of complementary dimensions meet in finitely many points, those of smaller dimensions not at all.
* **Examples.** Two slices of a product, a spanning arc and the core of an annulus, two spheres in
  space, a circle and a sphere in space, a compact manifold and a point of its interior.
* **Non-examples.** Spheres that touch, a line, an end of an interval, a segment in the line, and a
  point in the place of a surface.
-/

namespace Published3
namespace AreTransverseSurfacesSanity

open Function Metric Module Set Topology
open scoped Manifold ContDiff RealInnerProductSpace

variable {E ES ET H HS HT : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup ES] [NormedSpace ℝ ES] [FiniteDimensional ℝ ES] [NormedAddCommGroup ET]
  [NormedSpace ℝ ET] [FiniteDimensional ℝ ET] [TopologicalSpace H] [TopologicalSpace HS]
  [TopologicalSpace HT] {IS : ModelWithCorners ℝ ES HS} {IT : ModelWithCorners ℝ ET HT}
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {S T : Set M}

/-- The source's notion: let `A` be a compact manifold, properly embedded in `M` by `a`, and `B` a
closed manifold, embedded in the interior of `M` by `b`. Their images are transverse exactly when at
every common point the tangent spaces of `A` and `B` span the tangent space of `M`. -/
theorem range_iff {A B : Type*} [TopologicalSpace A] [ChartedSpace HS A] [IsManifold IS ∞ A]
    [CompactSpace A] [TopologicalSpace B] [ChartedSpace HT B] [IsManifold IT ∞ B] [CompactSpace B]
    {a : A → M} {b : B → M} (ha : Manifold.IsEmbeddedSubmanifold IS I a)
    (ha' : a ⁻¹' I.boundary M = IS.boundary A) (hb : Manifold.IsEmbeddedSubmanifold IT I b)
    (hb' : IT.boundary B = ∅) (hbi : range b ⊆ I.interior M) :
    AreTransverseSurfaces IS IT I (range a) (range b) ↔ ∀ x y, a x = b y →
      LinearMap.range (show ES →L[ℝ] E from mfderiv IS I a x).toLinearMap ⊔
        LinearMap.range (show ET →L[ℝ] E from mfderiv IT I b y).toLinearMap = ⊤ :=
  (areTransverseSurfaces_range_iff ha ha' hb hb' hbi).trans
    (FurtherTheory.transverse_iff_range_sup_eq_top a b)

/-- Property: in particular the submanifolds may be properly embedded in the sense of
`Manifold.IsProperlyEmbedded`. -/
theorem range_iff_of_isProperlyEmbedded {A B : Type*} [TopologicalSpace A] [ChartedSpace HS A]
    [IsManifold IS ∞ A] [CompactSpace A] [TopologicalSpace B] [ChartedSpace HT B]
    [IsManifold IT ∞ B] [CompactSpace B] [BoundarylessManifold IT B] {a : A → M} {b : B → M}
    (ha : Manifold.IsProperlyEmbedded IS I a) (hb : Manifold.IsProperlyEmbedded IT I b) :
    AreTransverseSurfaces IS IT I (range a) (range b) ↔ Manifold.Transverse IS IT I a b := by
  have h0 : IT.boundary B = ∅ := ModelWithCorners.Boundaryless.boundary_eq_empty
  refine areTransverseSurfaces_range_iff (isEmbeddedSubmanifold_of_isSmoothEmbedding
    ha.isSmoothEmbedding) ha.preimage_boundary (isEmbeddedSubmanifold_of_isSmoothEmbedding
      hb.isSmoothEmbedding) h0 ?_
  rintro _ ⟨y, rfl⟩
  rw [← I.compl_boundary]
  exact fun hy => (hb.preimage_boundary.trans h0).subset hy

/-- Property: of two models without boundary only the dimensions matter. -/
theorem euclidean_iff [IS.Boundaryless] [IT.Boundaryless] : AreTransverseSurfaces IS IT I S T ↔
    AreTransverseSurfaces (𝓡 (finrank ℝ ES)) (𝓡 (finrank ℝ ET)) I S T :=
  ⟨fun h => h.change_model toEuclidean toEuclidean,
    fun h => h.change_model toEuclidean.symm toEuclidean.symm⟩

omit [FiniteDimensional ℝ ET] in
/-- Property: a nonempty submanifold has one dimension only. -/
theorem finrank_eq {ES' ET' HS' HT' : Type*} [NormedAddCommGroup ES'] [NormedSpace ℝ ES']
    [FiniteDimensional ℝ ES'] [NormedAddCommGroup ET'] [NormedSpace ℝ ET'] [TopologicalSpace HS']
    [TopologicalSpace HT'] {IS' : ModelWithCorners ℝ ES' HS'} {IT' : ModelWithCorners ℝ ET' HT'}
    {T' : Set M} (h : AreTransverseSurfaces IS IT I S T) (h' : AreTransverseSurfaces IS' IT' I S T')
    (hS : S.Nonempty) : finrank ℝ ES = finrank ℝ ES' :=
  h.finrank_eq h' hS

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ ES] [FiniteDimensional ℝ ET] in
/-- Property: for closed submanifolds in the interior the order does not matter. -/
theorem symm (h : AreTransverseSurfaces IS IT I S T) (hS : S ⊆ I.interior M) :
    AreTransverseSurfaces IT IS I T S := by
  obtain ⟨hSc, hTc, hT, _, _, _, _, hSe, hTe, hSb, hTb, h⟩ := h
  have h0 {U : Set M} (hU : U ⊆ I.interior M) : (Subtype.val : U → M) ⁻¹' I.boundary M = ∅ := by
    rw [Subtype.preimage_coe_eq_empty]
    exact (I.disjoint_interior_boundary.mono_left hU).inter_eq
  refine ⟨hTc, hSc, hS, ‹_›, ‹_›, ‹_›, ‹_›, hTe, hSe, ?_, ?_, ?_⟩
  · rw [h0 hT, hTb]
  · rw [← hSb, h0 hS]
  · exact transverse_symm h

/-- Property, the source's case: transverse submanifolds of complementary dimensions meet in
finitely many points. -/
theorem finite_inter [T2Space M] (h : AreTransverseSurfaces IS IT I S T)
    (hdim : finrank ℝ ES + finrank ℝ ET = finrank ℝ E) : (S ∩ T).Finite := by
  obtain ⟨hSc, hTc, hT, _, _, _, _, hSe, hTe, hSb, hTb, h⟩ := h
  have := isCompact_iff_compactSpace.1 hSc
  have := isCompact_iff_compactSpace.1 hTc
  have := ModelWithCorners.Boundaryless.of_boundary_eq_empty hTb
  refine ((FurtherTheory.finite_setOf_eq_of_interior (hSe.contMDiff.of_le (by simp))
    (hTe.contMDiff.of_le (by simp)) h hdim (FurtherTheory.interior_of_proper
      (fun x hx => hSb.ge hx) fun y => hT y.2)).image fun p => (p.1 : M)).subset ?_
  exact fun x hx => ⟨(⟨x, hx.1⟩, ⟨x, hx.2⟩), rfl, rfl⟩

omit [FiniteDimensional ℝ E] in
/-- Property: transverse submanifolds whose dimensions are too small do not meet. -/
theorem disjoint_of_lt (h : AreTransverseSurfaces IS IT I S T)
    (hdim : finrank ℝ ES + finrank ℝ ET < finrank ℝ E) : Disjoint S T := by
  obtain ⟨-, -, -, _, _, _, _, -, -, -, -, h⟩ := h
  refine disjoint_left.2 fun x hS hT => hdim.not_ge ?_
  rw [← finrank_prod]
  exact LinearMap.finrank_le_finrank_of_surjective (h ⟨x, hS⟩ ⟨x, hT⟩ rfl)

/-- Example: the two slices through a point of a product, where the first factor may have a
boundary. -/
theorem slices {A B : Type*} [TopologicalSpace A] [ChartedSpace HS A] [IsManifold IS ∞ A]
    [CompactSpace A] [TopologicalSpace B] [ChartedSpace HT B] [IsManifold IT ∞ B] [CompactSpace B]
    [BoundarylessManifold IT B] {p : A} (hp : IS.IsInteriorPoint p) (q : B) :
    AreTransverseSurfaces IS IT (IS.prod IT) {x : A × B | x.2 = q} {x | x.1 = p} := by
  have hS : {x : A × B | x.2 = q} = range fun x => (x, q) := by
    ext ⟨x, y⟩
    simp [eq_comm]
  have hT : {x : A × B | x.1 = p} = range fun y => (p, y) := by
    ext ⟨x, y⟩
    simp [eq_comm]
  rw [hS, hT]
  refine (areTransverseSurfaces_range_iff (isEmbeddedSubmanifold_prodMkLeft q) ?_
    (isEmbeddedSubmanifold_prodMkRight p) ModelWithCorners.Boundaryless.boundary_eq_empty ?_).2
      fun x y _ => ?_
  · rw [ModelWithCorners.boundary_of_boundaryless_right]
    ext x
    exact and_iff_left trivial
  · rw [ModelWithCorners.interior_prod]
    rintro _ ⟨y, rfl⟩
    exact ⟨hp, BoundarylessManifold.isInteriorPoint⟩
  · rw [FurtherTheory.sumDeriv_slices]
    exact surjective_id

/-- Example: a spanning arc of an annulus and the circle in the middle. -/
theorem annulus : haveI : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
    AreTransverseSurfaces (𝓡∂ 1) (𝓡 1) ((𝓡∂ 1).prod (𝓡 1)) {x : Icc (0 : ℝ) 1 × Circle | x.2 = 1}
      {x | (x.1 : ℝ) = 1 / 2} := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  have h := slices (IS := 𝓡∂ 1) (IT := 𝓡 1) (A := Icc (0 : ℝ) 1) (p := ⟨1 / 2, by norm_num⟩)
    (Icc_isInteriorPoint_interior (by norm_num)) (1 : Circle)
  simpa only [Subtype.ext_iff] using h

/-- Example: two unit spheres in space are transverse unless they are equal or touch. -/
theorem spheres_iff {a b : EuclideanSpace ℝ (Fin 3)} :
    AreTransverseSurfaces (𝓡 2) (𝓡 2) (𝓡 3) (sphere a 1) (sphere b 1) ↔ a ≠ b ∧ dist a b ≠ 2 := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact areTransverseSurfaces_sphere_iff

/-- Example: a closed curve and a closed surface in space, the unit circle with centre `(1, 0, 0)`
in the horizontal plane and the unit sphere with centre `0`. -/
theorem circle_sphere : AreTransverseSurfaces (𝓡 1) (𝓡 2) (𝓡 3)
    {x : EuclideanSpace ℝ (Fin 3) | (x 0 - 1) ^ 2 + x 1 ^ 2 = 1 ∧ x 2 = 0} (sphere 0 1) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (EuclideanSpace.proj 0).smulRight (EuclideanSpace.single 0 1) +
      (EuclideanSpace.proj 1).smulRight (EuclideanSpace.single 1 1)
  have hL (v : EuclideanSpace ℝ (Fin 2)) : L v = !₂[v 0, v 1, 0] := by
    ext i
    fin_cases i <;> simp [L]
  have hLi : Injective L := fun v w h => by
    rw [hL, hL] at h
    ext i
    fin_cases i
    · exact congr($h 0)
    · exact congr($h 1)
  have hx (x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) : x.1 0 ^ 2 + x.1 1 ^ 2 = 1 := by
    have h := norm_eq_of_mem_sphere x
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_eq_one] at h
    simpa using h
  let a : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanSpace ℝ (Fin 3) :=
    fun x => L x + EuclideanSpace.single 0 1
  have hd (x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
      HasMFDerivAt (𝓡 1) (𝓡 3) a x (L.comp (mvfderiv (𝓡 1) Subtype.val x)) := by
    have h : HasMFDerivAt (𝓡 1) (𝓡 3) (fun x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 => L x) x
        (L.comp (mvfderiv (𝓡 1) Subtype.val x)) := L.hasMFDerivAt.comp x
      (((contMDiff_coe_sphere (n := 1) (m := ∞) x).mdifferentiableAt (by simp)).hasMFDerivAt)
    exact ⟨h.1.add continuousAt_const, h.2.add_const _⟩
  have ha : Manifold.IsEmbeddedSubmanifold (𝓡 1) (𝓡 3) a := by
    refine ⟨?_, ?_, fun x => ?_⟩
    · refine (Continuous.isClosedEmbedding (by fun_prop) fun x y h => ?_).isEmbedding
      exact Subtype.ext (hLi (add_right_cancel h))
    · exact (L.contMDiff.comp (contMDiff_coe_sphere (n := 1))).add contMDiff_const
    · rw [(hd x).mfderiv]
      exact hLi.comp (injective_mvfderiv_subtypeVal_sphere (n := 1) x)
  have ha' : {x : EuclideanSpace ℝ (Fin 3) | (x 0 - 1) ^ 2 + x 1 ^ 2 = 1 ∧ x 2 = 0} = range a := by
    ext p
    refine ⟨fun ⟨h1, h2⟩ => ⟨⟨!₂[p 0 - 1, p 1], ?_⟩, ?_⟩, ?_⟩
    · rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_eq_one]
      simpa using h1
    · ext i
      fin_cases i <;> simp [a, hL, h2]
    · rintro ⟨x, rfl⟩
      simpa [a, hL] using hx x
  obtain ⟨hb, hb', hdb⟩ := isEmbeddedSubmanifold_sphere (n := 2) (0 : EuclideanSpace ℝ (Fin 3))
  rw [ha', ← hb', areTransverseSurfaces_range_iff_of_boundaryless ha hb,
    FurtherTheory.transverse_iff_range_sup_eq_top]
  intro x y hxy
  rw [hdb, (hd x).mfderiv, eq_top_iff]
  intro w _
  obtain ⟨u, hu⟩ : !₂[-x.1 1, x.1 0] ∈ (mvfderiv (𝓡 1) Subtype.val x).range := by
    rw [range_mvfderiv_subtypeVal (n := 1), Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp only [PiLp.inner_apply, Fin.sum_univ_two]
    simp [mul_comm]
  have hy : y.1 = !₂[x.1 0 + 1, x.1 1, 0] := by
    refine ((add_zero _).symm.trans hxy.symm).trans ?_
    ext i
    fin_cases i <;> simp [a, hL]
  have hy1 : (x.1 0 + 1) ^ 2 + x.1 1 ^ 2 = 1 := by
    have h := norm_eq_of_mem_sphere y
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_eq_one, hy] at h
    simpa using h
  have h0 : ⟪y.1, L !₂[-x.1 1, x.1 0]⟫ ≠ 0 := by
    have h1 : x.1 1 ≠ 0 := fun h => by
      have := hx x
      rw [h] at this hy1
      nlinarith
    rw [hy, hL]
    simp only [PiLp.inner_apply, Fin.sum_univ_three]
    intro h2
    refine h1 ?_
    simp at h2
    linarith
  refine Submodule.mem_sup.2 ⟨(⟪y.1, w⟫ / ⟪y.1, L !₂[-x.1 1, x.1 0]⟫) • L !₂[-x.1 1, x.1 0],
    Submodule.smul_mem _ _ ⟨u, congrArg L hu⟩, _,
    Submodule.mem_orthogonal_singleton_iff_inner_right.2 ?_, add_sub_cancel _ w⟩
  rw [inner_sub_right, inner_smul_right, div_mul_cancel₀ _ h0, sub_self]

/-- Example: a compact manifold, in itself, and a point of its interior. -/
theorem univ_point [CompactSpace M] {p : M} (hp : I.IsInteriorPoint p) :
    AreTransverseSurfaces I (𝓡 0) I univ {p} := by
  rw [← range_id, ← range_const (ι := EuclideanSpace ℝ (Fin 0)) (c := p)]
  refine (areTransverseSurfaces_range_iff isEmbeddedSubmanifold_id rfl
    (isEmbeddedSubmanifold_point p) ModelWithCorners.Boundaryless.boundary_eq_empty ?_).2
      (transverse_of_finrank_eq isEmbeddedSubmanifold_id rfl _)
  rwa [range_const, singleton_subset_iff]

/-- Non-example: the first submanifold is compact, which the real line is not. -/
theorem not_line : ¬ AreTransverseSurfaces 𝓘(ℝ, ℝ) (𝓡 0) 𝓘(ℝ, ℝ) univ {(0 : ℝ)} :=
  fun h => noncompact_univ ℝ h.isCompact_left

/-- Non-example: the second submanifold is compact. -/
theorem not_line' : ¬ AreTransverseSurfaces (𝓡 0) 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) {(0 : ℝ)} univ :=
  fun h => noncompact_univ ℝ h.isCompact_right

/-- Non-example: the second submanifold does not meet the boundary; here it is an end of an
interval. -/
theorem not_endpoint : haveI : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
    ¬ AreTransverseSurfaces (𝓡∂ 1) (𝓡 0) (𝓡∂ 1) univ {(⊥ : Icc (0 : ℝ) 1)} := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  intro h
  exact disjoint_left.1 (𝓡∂ 1).disjoint_interior_boundary (h.subset_interior rfl)
    Icc_isBoundaryPoint_bot

/-- A manifold embedded in the line with image a segment has boundary points. -/
theorem boundary_nonempty {A : Type*} [TopologicalSpace A] [ChartedSpace (EuclideanHalfSpace 1) A]
    [IsManifold (𝓡∂ 1) ∞ A] {a : A → ℝ} (ha : Manifold.IsEmbeddedSubmanifold (𝓡∂ 1) 𝓘(ℝ, ℝ) a)
    (h : range a = Icc 0 1) : ((𝓡∂ 1).boundary A).Nonempty := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  obtain ⟨x, hx⟩ := h.ge (left_mem_Icc.2 zero_le_one)
  have hb := isEmbeddedSubmanifold_of_isSmoothEmbedding
    (isSmoothEmbedding_subtypeVal_Icc (n := ∞) (x := 0) (y := 1))
  by_contra h0
  have h1 := Manifold.isInteriorPoint_of_range_subset (I := 𝓡∂ 1) (I' := 𝓡∂ 1) (J := 𝓘(ℝ, ℝ)) rfl
    ha.isEmbedding.continuous hb.isEmbedding.continuous hb.isEmbedding.injective
    (h.le.trans Subtype.range_val.ge) (m := x) (m' := ⊥) hx
    ((ha.contMDiff _).mdifferentiableAt (by simp)) ((hb.contMDiff _).mdifferentiableAt (by simp))
    (ha.injective_mfderiv _) (hb.injective_mfderiv _) ?_
  · exact disjoint_left.1 (𝓡∂ 1).disjoint_interior_boundary h1 Icc_isBoundaryPoint_bot
  · exact ((𝓡∂ 1).isInteriorPoint_iff_not_isBoundaryPoint x).2 fun hx => h0 ⟨x, hx⟩

/-- Non-example: the first submanifold has its boundary on that of the manifold; a segment of the
line does not. -/
theorem not_segment : ¬ AreTransverseSurfaces (𝓡∂ 1) (𝓡 0) 𝓘(ℝ, ℝ) (Icc (0 : ℝ) 1) {1 / 2} := by
  rintro ⟨-, -, -, _, _, _, _, hS, -, hb, -, -⟩
  have h := boundary_nonempty hS Subtype.range_val
  rw [← hb, ModelWithCorners.Boundaryless.boundary_eq_empty] at h
  exact h.ne_empty preimage_empty

/-- Non-example: the second submanifold has no boundary. -/
theorem not_segment' : ¬ AreTransverseSurfaces (𝓡 0) (𝓡∂ 1) 𝓘(ℝ, ℝ) {1 / 2} (Icc (0 : ℝ) 1) := by
  rintro ⟨-, -, -, _, _, _, _, -, hT, -, hb, -⟩
  exact (boundary_nonempty hT Subtype.range_val).ne_empty hb

/-- Non-example: a point of space is not a surface. -/
theorem not_point :
    ¬ AreTransverseSurfaces (𝓡 2) (𝓡 2) (𝓡 3) {(0 : EuclideanSpace ℝ (Fin 3))} ∅ := by
  rintro ⟨-, -, -, _, _, _, _, hS, -, -, -, -⟩
  have h := hS.injective_mfderiv ⟨0, rfl⟩
  rw [show Subtype.val = fun _ : ({0} : Set (EuclideanSpace ℝ (Fin 3))) =>
    (0 : EuclideanSpace ℝ (Fin 3)) from funext fun x => x.2, mfderiv_const] at h
  have h1 : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) = 0 := h rfl
  simpa using congr($h1 0)

end AreTransverseSurfacesSanity
end Published3
