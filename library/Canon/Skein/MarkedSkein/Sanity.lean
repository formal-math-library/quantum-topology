/-
Tests for the submodule of the skein module of a marked surface spanned by the links with an arc
parallel to the boundary.
-/
import Canon.Skein.MarkedSkein
import Canon.Skein.MarkedSkeinModule.Sanity
import Canon.Lemmas.Skein.SlitHalfPlane
import Canon.Lemmas.Skein.MarkedClasp
import Canon.Lemmas.Skein.MarkedRetraction

/-!
# Tests for the submodule of arcs parallel to the boundary

* Arcs parallel to the boundary, that is arcs with a disc between them and the boundary wall: a
  link with such an arc meets the boundary, so there is none without marked points, and none in
  the empty link or in a closed link; the semicircular bands of the half-plane have one, also
  when the disc passes over other marked points, and such an arc survives stacking, where the
  disc passes the ends of the other link; the submodule spanned by the links with such an arc
  contains their classes, is a two-sided ideal, is zero without marked points, is not zero for
  the half-plane with two marked points over the field with seven elements, and does not contain
  the unit when `A ^ 4 = -1`.
* Arcs which are not parallel to the boundary.  In the half-plane, an arc with a closed band
  clasped around it has no such disc, though the arc alone has one: the disc may not meet the
  rest of the link.  In the half-plane slit along a segment of its boundary line, the arc
  joining the two rays of the boundary has no such disc, and when `A + A⁻¹ = 1` its class is not
  in the submodule.
* The image of the skein algebra of the surface meets the submodule only in zero.
-/

namespace Skein.MarkedSkeinSanity

open scoped Manifold ContDiff
open Set HalfPlaneBand

section BoundaryParallel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F] {B : Set F} (o : Manifold.Orientation I F)
  (R : Type*) [CommRing R] (A : Rˣ)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- A link with an arc parallel to the boundary meets the boundary of the thickened surface:
the ends of the arc lie there. -/
theorem inter_boundary_nonempty_of_hasBoundaryParallelArc {L : MarkedLink I B}
    (h : L.HasBoundaryParallelArc) :
    (L.1 ∩ (I.prod 𝓘(ℝ, ℝ)).boundary (F × ℝ)).Nonempty := by
  obtain ⟨n, m, c, a, hP, hL, j, e, -, he, -⟩ := h
  have hp : ((0 : ℝ), e) ∈ bandRect := ⟨⟨le_refl 0, zero_le_one⟩, abs_le.1 he.le⟩
  refine ⟨a j (0, e), ?_, (hP.1.2.2.2.2.1 j _ hp).2 (Or.inl rfl)⟩
  rw [hL]
  exact arc_mem_bandSystemSet c a j hp

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- Without marked points no link has an arc parallel to the boundary: the links are closed. -/
theorem not_hasBoundaryParallelArc_of_empty (L : MarkedLink I (∅ : Set F)) :
    ¬ L.HasBoundaryParallelArc := by
  rintro ⟨n, m, c, a, hP, -, j, -⟩
  obtain ⟨p, hp, -⟩ := hP.2.2.1 j 0 (by simp)
  exact hp.2.2

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- The empty link has no arc parallel to the boundary. -/
theorem not_hasBoundaryParallelArc_empty :
    ¬ (MarkedLink.empty I B).HasBoundaryParallelArc := fun h => by
  obtain ⟨x, hx, -⟩ := inter_boundary_nonempty_of_hasBoundaryParallelArc h
  exact hx

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- A link with an arc parallel to the boundary keeps such an arc when any link is stacked on
top of it or below it. -/
theorem hasBoundaryParallelArc_stack {L : MarkedLink I B} (h : L.HasBoundaryParallelArc)
    (K : MarkedLink I B) :
    (L.stack K).HasBoundaryParallelArc ∧ (K.stack L).HasBoundaryParallelArc :=
  ⟨h.stack_left K, h.stack_right K⟩

/-- The class of a link with an arc parallel to the boundary belongs to the submodule
`S'(F, B)`. -/
theorem mk_mem_boundaryParallelSubmodule {L : MarkedLink I B} (h : L.HasBoundaryParallelArc) :
    MarkedSkeinModule.mk o R A L ∈ boundaryParallelSubmodule o B R A :=
  Submodule.subset_span ⟨L, h, rfl⟩

/-- The submodule `S'(F, B)` is a two-sided ideal of the skein algebra: the product of one of
its elements with any element of the algebra, on either side, belongs to it. -/
theorem mul_mem_boundaryParallelSubmodule {x : MarkedSkeinModule o B R A}
    (hx : x ∈ boundaryParallelSubmodule o B R A) (y : MarkedSkeinModule o B R A) :
    y * x ∈ boundaryParallelSubmodule o B R A ∧ x * y ∈ boundaryParallelSubmodule o B R A :=
  ⟨mul_mem_boundaryParallelSubmodule_left o R A y hx,
    mul_mem_boundaryParallelSubmodule_right o R A hx y⟩

/-- Without marked points the submodule `S'(F, ∅)` is zero. -/
theorem boundaryParallelSubmodule_empty :
    boundaryParallelSubmodule o (∅ : Set F) R A = ⊥ := by
  rw [boundaryParallelSubmodule, Submodule.span_eq_bot]
  rintro x ⟨L, hL, -⟩
  exact (not_hasBoundaryParallelArc_of_empty L hL).elim

/-- When `A ^ 4 = -1` and the ground ring is not trivial, the unit of the skein algebra does not
belong to the submodule `S'(F, B)`: the coefficient of the empty link vanishes on it. -/
theorem one_notMem_boundaryParallelSubmodule [Nontrivial R] (hA : (A : R) ^ 4 = -1) :
    (1 : MarkedSkeinModule o B R A) ∉ boundaryParallelSubmodule o B R A := by
  obtain ⟨ε, hε, hε'⟩ := exists_emptyCoefficient o R A (B := B) hA
  intro h
  have hle : boundaryParallelSubmodule o B R A ≤ LinearMap.ker ε := by
    refine Submodule.span_le.2 ?_
    rintro x ⟨L, hL, rfl⟩
    exact hε' L ((inter_boundary_nonempty_of_hasBoundaryParallelArc hL).mono inter_subset_left)
  have h0 : ε 1 = 0 := hle h
  rw [hε] at h0
  exact one_ne_zero h0

/-- The skein algebra of the surface embeds in the opposite of the skein algebra of the marked
surface, and its image meets the submodule `S'(F, B)` only in zero: a homomorphism of algebras
to the opposite algebra which sends the class of every framed link of the thickened surface to
its class as a link of the marked surface is injective, and the only element that it sends into
`S'(F, B)` is zero. -/
theorem injective_algHom_skeinAlgebra [T2Space F]
    {f : SkeinAlgebra o R A →ₐ[R] (MarkedSkeinModule o B R A)ᵐᵒᵖ}
    (hf : ∀ (K : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) (L : MarkedLink I B),
      (K : Set (F × ℝ)) = L.1 →
        f (SkeinModule.mk (thickenedOrientation o) R A K) =
          MulOpposite.op (MarkedSkeinModule.mk o R A L)) :
    Function.Injective f ∧
      ∀ x, MulOpposite.unop (f x) ∈ boundaryParallelSubmodule o B R A → x = 0 := by
  obtain ⟨hinj, h0⟩ := MarkedSkeinModule.injective_of_forall_mk o R A
    (f := (MulOpposite.opLinearEquiv R).symm.toLinearMap ∘ₗ f.toLinearMap)
    fun K L h => congrArg MulOpposite.unop (hf K L h)
  exact ⟨fun x y hxy => hinj (congrArg MulOpposite.unop hxy), h0⟩

end BoundaryParallel

section HalfPlane

/-- The semicircular band at height `z` of the half-plane with two marked points has an arc
parallel to the boundary: the half-disc under the band lies between its inner edge and the
boundary line. -/
theorem hasBoundaryParallelArc_arcLink (z : ℝ) : (arcLink z).HasBoundaryParallelArc := by
  rw [arcLink_eq]
  exact ⟨0, 1, Fin.elim0, fun _ => arcBand 1 fun _ => z,
    ⟨isBandSystem_arcBand one_pos contDiffOn_const, fun _ _ _ _ _ _ _ => rfl,
      fun _ _ ht => existsUnique_arcBand_end_markedPair _ ht,
      fun _ => exists_flat_deformation_arcBand one_pos contDiffOn_const⟩,
    (bandSystemSet_single _).symm, 0, -1, halfDisc 1 z, by simp,
    continuousOn_halfDisc one_pos z, injOn_halfDisc one_pos z, fun t _ => halfDisc_zero 1 z t,
    fun p _ hp => halfDisc_mem_boundary 1 z hp, image_halfDisc_inter one_pos z⟩

/-- In the half-plane with the four marked points `(0, ±1)` and `(0, ±2)`, the semicircular
band of scale `2`, which ends over `(0, ±2)`, has a disc between its inner edge and the boundary
wall, and its class belongs to the submodule `S'`: the arc of the wall under the disc may pass
over marked points, here `(0, ±1)`. -/
theorem mk_arcBand_two_mem (A : ℤˣ)
    (h : IsMarkedLink (𝓡∂ 2) markedFour ((arcBand 2 fun _ => 0) '' bandRect)) :
    MarkedLink.HasBoundaryParallelArc (⟨_, h⟩ : MarkedLink (𝓡∂ 2) markedFour) ∧
      MarkedSkeinModule.mk halfPlaneOrientation ℤ A ⟨_, h⟩ ∈
        boundaryParallelSubmodule halfPlaneOrientation markedFour ℤ A := by
  have hb : MarkedLink.HasBoundaryParallelArc (⟨_, h⟩ : MarkedLink (𝓡∂ 2) markedFour) :=
    ⟨0, 1, Fin.elim0, fun _ => arcBand 2 fun _ => 0,
      ⟨isBandSystem_arcBand two_pos contDiffOn_const, fun _ _ _ _ _ _ _ => rfl,
        fun _ _ ht => existsUnique_arcBand_two_end_markedFour _ ht,
        fun _ => exists_flat_deformation_arcBand two_pos contDiffOn_const⟩,
      (bandSystemSet_single _).symm, 0, -1, halfDisc 2 0, by simp,
      continuousOn_halfDisc two_pos 0, injOn_halfDisc two_pos 0, fun t _ => halfDisc_zero 2 0 t,
      fun p _ hp => halfDisc_mem_boundary 2 0 hp, image_halfDisc_inter two_pos 0⟩
  exact ⟨hb, mk_mem_boundaryParallelSubmodule halfPlaneOrientation ℤ A hb⟩

/-- The closed band `loop` has no arc parallel to the boundary: it does not meet the
boundary. -/
theorem not_hasBoundaryParallelArc_loopLink : ¬ loopLink.HasBoundaryParallelArc := fun hb => by
  obtain ⟨x, hx, hx'⟩ := inter_boundary_nonempty_of_hasBoundaryParallelArc hb
  have hx2 : x ∈ halfPlaneBall '' standardAnnulus := loop_eq ▸ hx
  obtain ⟨p, -, rfl⟩ := hx2
  exact halfPlaneBall_notMem_boundary p hx'

/-- The class of the semicircular band of the half-plane with two marked points belongs to the
submodule `S'`. -/
theorem mk_arcLink_mem (R : Type*) [CommRing R] (A : Rˣ) (z : ℝ) :
    MarkedSkeinModule.mk halfPlaneOrientation R A (arcLink z) ∈
      boundaryParallelSubmodule halfPlaneOrientation markedPair R A :=
  mk_mem_boundaryParallelSubmodule halfPlaneOrientation R A (hasBoundaryParallelArc_arcLink z)

/-- The class of the stack of two semicircular bands of the half-plane with two marked points
belongs to the submodule `S'`.  Each of the two bands ends over both marked points, so the disc
between one band and the boundary wall passes the ends of the other band. -/
theorem mk_stack_arcLink_mem (R : Type*) [CommRing R] (A : Rˣ) (z₁ z₂ : ℝ) :
    MarkedSkeinModule.mk halfPlaneOrientation R A ((arcLink z₁).stack (arcLink z₂)) ∈
      boundaryParallelSubmodule halfPlaneOrientation markedPair R A :=
  mk_mem_boundaryParallelSubmodule halfPlaneOrientation R A
    (hasBoundaryParallelArc_stack (hasBoundaryParallelArc_arcLink z₁) (arcLink z₂)).1

/-- Over the field with seven elements, when `A + A⁻¹ = 1` (as for `A = 3`), the class of the
semicircular band is not zero, so the submodule `S'` of the half-plane with two marked points is
not zero. -/
theorem boundaryParallelSubmodule_ne_bot (A : (ZMod 7)ˣ)
    (hA : (A : ZMod 7) + ((A⁻¹ : (ZMod 7)ˣ) : ZMod 7) = 1) :
    MarkedSkeinModule.mk halfPlaneOrientation (ZMod 7) A (arcLink 0) ≠ 0 ∧
      boundaryParallelSubmodule halfPlaneOrientation markedPair (ZMod 7) A ≠ ⊥ := by
  have : Fact (1 < 7) := ⟨by norm_num⟩
  have hne := mk_ne_zero halfPlaneOrientation (ZMod 7) A hA (arcLink 0)
  refine ⟨hne, fun h => ?_⟩
  have hm := mk_arcLink_mem (ZMod 7) A 0
  rw [h, Submodule.mem_bot] at hm
  exact hne hm

/-- Over the field with seventeen elements, when `A ^ 4 = -1` (as for `A = 2`), the unit of the
skein algebra of the half-plane with two marked points does not belong to the submodule `S'`. -/
theorem one_notMem_zmod_seventeen (A : (ZMod 17)ˣ) (hA : (A : ZMod 17) ^ 4 = -1) :
    (1 : MarkedSkeinModule halfPlaneOrientation markedPair (ZMod 17) A) ∉
      boundaryParallelSubmodule halfPlaneOrientation markedPair (ZMod 17) A :=
  haveI : Fact (1 < 17) := ⟨by norm_num⟩
  one_notMem_boundaryParallelSubmodule halfPlaneOrientation (ZMod 17) A hA

/-- The descending band in the thickened closed half-plane, in coordinates: the points at
height `1 / 2 - t` over the points `(r sin (π t), -r cos (π t))` of the half-plane with
`r = 7 / 8 + s / 4`, for `0 ≤ t ≤ 1` and `-1 ≤ s ≤ 1`.  It lies over the same points as the
semicircular band `arc`, and descends from height `1 / 2` over the boundary point `(0, -1)` to
height `-1 / 2` over `(0, 1)`.  It is at height `0` over the points `(r, 0)` with
`5 / 8 ≤ r ≤ 9 / 8`, which lie in the hole of the closed band `loop`: the descending band
passes through `loop`. -/
def hook : Set (EuclideanHalfSpace 2 × ℝ) :=
  {q | ∃ t ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc (-1 : ℝ) 1, q.2 = 1 / 2 - t ∧
    q.1.val 0 = (7 / 8 + s / 4) * Real.sin (Real.pi * t) ∧
    q.1.val 1 = -((7 / 8 + s / 4) * Real.cos (Real.pi * t))}

theorem hook_eq : hook = (arcBand 1 fun p => 1 / 2 - p.1) '' bandRect :=
  image_arcBand_descent.symm

theorem isMarkedLink_hook : IsMarkedLink (𝓡∂ 2) markedPair hook := by
  rw [hook_eq]
  exact isMarkedLink_arcBand_descent

theorem isMarkedLink_hook_union_loop : IsMarkedLink (𝓡∂ 2) markedPair (hook ∪ loop) := by
  rw [hook_eq, loop_eq]
  exact isMarkedLink_arcBand_descent_union

/-- The descending band, as a link of the half-plane with two marked points. -/
def hookLink : MarkedLink (𝓡∂ 2) markedPair :=
  ⟨hook, isMarkedLink_hook⟩

/-- The descending band together with the closed band `loop`, through which it passes, as a
link of the half-plane with two marked points: an arc and a closed band clasped around it. -/
def claspLink : MarkedLink (𝓡∂ 2) markedPair :=
  ⟨hook ∪ loop, isMarkedLink_hook_union_loop⟩

/-- The disc between an arc and the boundary wall may not meet the rest of the link.  The
descending band of the half-plane, alone, has the half-disc under it between its inner edge and
the boundary wall, so it has an arc parallel to the boundary and its class belongs to the
submodule `S'`.  With the closed band clasped around it, the link has no arc parallel to the
boundary, although the two ends of its arc lie on the boundary line: every disc between an edge
of the band and the wall meets the closed band. -/
theorem not_hasBoundaryParallelArc_claspLink (R : Type*) [CommRing R] (A : Rˣ) :
    hookLink.HasBoundaryParallelArc ∧
      MarkedSkeinModule.mk halfPlaneOrientation R A hookLink ∈
        boundaryParallelSubmodule halfPlaneOrientation markedPair R A ∧
      ¬ claspLink.HasBoundaryParallelArc := by
  have h1 : hookLink.HasBoundaryParallelArc := by
    rw [show hookLink = ⟨_, isMarkedLink_arcBand_descent⟩ from Subtype.ext hook_eq]
    exact ⟨0, 1, Fin.elim0, fun _ => arcBand 1 fun p => 1 / 2 - p.1,
      isMarkedLinkParam_arcBand_descent, (bandSystemSet_single _).symm, 0, -1,
      slopedHalfDisc fun t => 1 / 2 - t, by simp,
      continuousOn_slopedHalfDisc (continuous_const.sub continuous_id), injOn_slopedHalfDisc _,
      fun t _ => slopedHalfDisc_zero _ t, fun p _ hp => slopedHalfDisc_mem_boundary _ hp,
      image_slopedHalfDisc_inter _⟩
  refine ⟨h1, mk_mem_boundaryParallelSubmodule halfPlaneOrientation R A h1, ?_⟩
  rw [show claspLink = ⟨_, isMarkedLink_arcBand_descent_union⟩ from
    Subtype.ext (show hook ∪ loop = _ by rw [hook_eq, loop_eq])]
  exact not_hasBoundaryParallelArc_arcBand_descent_union _

/-- The same two links given by their bands: the semicircular band of scale `1` with height
`1 / 2 - t`, whose class belongs to the submodule `S'`, and its union with the closed band
`halfPlaneBall '' standardAnnulus`, which has no arc parallel to the boundary. -/
theorem mk_arcBand_descent_mem (A : ℤˣ)
    (h₁ : IsMarkedLink (𝓡∂ 2) markedPair ((arcBand 1 fun p => 1 / 2 - p.1) '' bandRect))
    (h₂ : IsMarkedLink (𝓡∂ 2) markedPair
      ((arcBand 1 fun p => 1 / 2 - p.1) '' bandRect ∪ halfPlaneBall '' standardAnnulus)) :
    MarkedSkeinModule.mk halfPlaneOrientation ℤ A ⟨_, h₁⟩ ∈
        boundaryParallelSubmodule halfPlaneOrientation markedPair ℤ A ∧
      ¬ MarkedLink.HasBoundaryParallelArc (⟨_, h₂⟩ : MarkedLink (𝓡∂ 2) markedPair) := by
  have h := (not_hasBoundaryParallelArc_claspLink ℤ A).2.1
  rw [show hookLink = ⟨_, h₁⟩ from Subtype.ext hook_eq] at h
  exact ⟨h, not_hasBoundaryParallelArc_arcBand_descent_union h₂⟩

end HalfPlane

section Slit

open SlitHalfPlane

/-- A link with an arc which is not parallel to the boundary.  The half-plane slit along the
segment of its boundary line between `(0, -1/2)` and `(0, 1/2)` has two rays as boundary, with
the marked point `(0, -1)` on one and `(0, 1)` on the other.  The half-annulus around the slit
is an arc with an end over each marked point.  It has no disc between it and the boundary
wall, whose two components lie over the two rays.  When `A + A⁻¹ = 1` and the ground ring is
not trivial (as for `A = 3` in the field with seven elements, see `exists_units`), the class of
this link is not in the submodule `S'`: the links with at most one end over each marked point
carry a linear functional which vanishes on `S'`.  So `S'` is smaller than the span of the
classes of the links with an arc. -/
theorem mk_spanLink_notMem {R : Type*} [CommRing R] [Nontrivial R] {A : Rˣ}
    (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) (z : ℝ) :
    (∀ b ∈ marks, (b, z) ∈ (spanLink z).1) ∧ ¬ (spanLink z).HasBoundaryParallelArc ∧
      MarkedSkeinModule.mk SlitHalfPlane.orientation R A (spanLink z) ∉
        boundaryParallelSubmodule SlitHalfPlane.orientation marks R A :=
  ⟨fun _ hb => mk_mem_spanLink z hb, not_hasBoundaryParallelArc_spanLink z,
    SlitHalfPlane.mk_spanLink_notMem hA z⟩

end Slit

end Skein.MarkedSkeinSanity
