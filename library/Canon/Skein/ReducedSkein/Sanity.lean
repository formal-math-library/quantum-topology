/-
Tests for the reduced skein algebra of a marked surface.
-/
import Canon.Skein.ReducedSkein
import Canon.Lemmas.Skein.SlitHalfPlane
import Canon.Lemmas.Skein.HalfPlaneDisc
import Canon.Lemmas.Skein.MarkedClosed
import Canon.Lemmas.Skein.MarkedEmpty
import Canon.Lemmas.Skein.MarkedRetraction
import Mathlib.Data.ZMod.Basic

/-!
# Tests for the reduced skein algebra of a marked surface

* The quotient: the ideal `S'(F, B)` has the elements of the submodule spanned by the classes of
  the links with an arc parallel to the boundary, and it is stable under multiplication on both
  sides; the quotient map from the skein algebra is a surjective homomorphism of algebras, an
  element goes to zero exactly when it belongs to `S'(F, B)`, the images of the classes of the
  links span the reduced skein algebra, and the image of a central element is central.
* Values: the class of a link with an arc parallel to the boundary is zero, and so are its
  products with every element; the unit is the class of the empty link and the product of two
  classes is the class of the stack.
* Without marked points the ideal is zero and the quotient map is a bijection: the reduced skein
  algebra is the skein algebra of the marked surface, and it is isomorphic to the opposite of
  the skein algebra of the surface, in whose products the first factor lies on top.  For any
  marked points the skein algebra of the surface maps to the opposite of the reduced skein
  algebra, and this map is injective.
* When `A ^ 4 = -1` and the ground ring is not trivial, the reduced skein algebra is not the
  zero ring.
* In the thickened half-plane with two marked points, for a semicircular band given in
  coordinates: its class is zero in the reduced skein algebra, although over the field with
  seven elements it is not zero in the skein algebra, so the quotient map is not injective
  there; over the field with seventeen elements the reduced skein algebra is not the zero ring.
  With four marked points, the class of a semicircular band whose arc of the boundary contains
  two marked points is zero in the reduced skein algebra.
* In the half-plane slit along a segment of its boundary line, with one marked point on each of
  the two rays of its boundary: when `A + A⁻¹ = 1` the class of the arc joining the two marked
  points is not zero in the reduced skein algebra.
-/

namespace Skein.ReducedSkeinSanity

open scoped Manifold ContDiff
open Set HalfPlaneBand

section Quotient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F] (o : Manifold.Orientation I F) (B : Set F)
  (R : Type*) [CommRing R] (A : Rˣ)

/-- The ideal `S'(F, B)` has the same elements as the submodule spanned by the classes of the
links with an arc parallel to the boundary. -/
theorem mem_boundaryParallelIdeal_iff (x : MarkedSkeinModule o B R A) :
    x ∈ boundaryParallelIdeal o B R A ↔ x ∈ boundaryParallelSubmodule o B R A :=
  Iff.rfl

/-- The ideal `S'(F, B)` is stable under multiplication by every element of the skein algebra,
on the left and on the right. -/
theorem mul_mem_boundaryParallelIdeal {x : MarkedSkeinModule o B R A}
    (hx : x ∈ boundaryParallelIdeal o B R A) (y : MarkedSkeinModule o B R A) :
    y * x ∈ boundaryParallelIdeal o B R A ∧ x * y ∈ boundaryParallelIdeal o B R A :=
  ⟨(boundaryParallelIdeal o B R A).mul_mem_left y hx,
    (boundaryParallelIdeal o B R A).mul_mem_right y hx⟩

/-- The quotient map from the skein algebra onto the reduced skein algebra is surjective. -/
theorem proj_surjective : Function.Surjective (ReducedSkeinAlgebra.proj o B R A) :=
  Ideal.Quotient.mkₐ_surjective R _

/-- An element of the skein algebra goes to zero in the reduced skein algebra exactly when it is
a combination of classes of links with an arc parallel to the boundary. -/
theorem proj_eq_zero_iff (x : MarkedSkeinModule o B R A) :
    ReducedSkeinAlgebra.proj o B R A x = 0 ↔ x ∈ boundaryParallelSubmodule o B R A :=
  Ideal.Quotient.eq_zero_iff_mem

/-- Two elements of the skein algebra have the same image in the reduced skein algebra exactly
when their difference is a combination of classes of links with an arc parallel to the
boundary. -/
theorem proj_eq_proj_iff (x y : MarkedSkeinModule o B R A) :
    ReducedSkeinAlgebra.proj o B R A x = ReducedSkeinAlgebra.proj o B R A y ↔
      x - y ∈ boundaryParallelSubmodule o B R A :=
  Ideal.Quotient.mk_eq_mk_iff_sub_mem x y

/-- The class of a link with an arc parallel to the boundary is zero in the reduced skein
algebra. -/
theorem proj_mk_eq_zero {L : MarkedLink I B} (h : L.HasBoundaryParallelArc) :
    ReducedSkeinAlgebra.proj o B R A (MarkedSkeinModule.mk o R A L) = 0 :=
  (proj_eq_zero_iff o B R A _).2 (Submodule.subset_span ⟨L, h, rfl⟩)

/-- In the reduced skein algebra the class of a link with an arc parallel to the boundary
stacked below or on top of any link is zero. -/
theorem proj_mk_stack_eq_zero {L : MarkedLink I B} (h : L.HasBoundaryParallelArc)
    (K : MarkedLink I B) :
    ReducedSkeinAlgebra.proj o B R A (MarkedSkeinModule.mk o R A (L.stack K)) = 0 ∧
      ReducedSkeinAlgebra.proj o B R A (MarkedSkeinModule.mk o R A (K.stack L)) = 0 :=
  ⟨proj_mk_eq_zero o B R A (h.stack_left K), proj_mk_eq_zero o B R A (h.stack_right K)⟩

/-- The unit of the reduced skein algebra is the image of the class of the empty link. -/
theorem one_eq_proj_mk :
    (1 : ReducedSkeinAlgebra o B R A) =
      ReducedSkeinAlgebra.proj o B R A (MarkedSkeinModule.mk o R A (MarkedLink.empty I B)) :=
  rfl

/-- In the reduced skein algebra the product of the classes of two links is the class of the
second stacked on top of the first. -/
theorem proj_mk_mul_proj_mk (L₁ L₂ : MarkedLink I B) :
    ReducedSkeinAlgebra.proj o B R A (MarkedSkeinModule.mk o R A L₁) *
        ReducedSkeinAlgebra.proj o B R A (MarkedSkeinModule.mk o R A L₂) =
      ReducedSkeinAlgebra.proj o B R A (MarkedSkeinModule.mk o R A (L₁.stack L₂)) := by
  rw [← map_mul, MarkedSkeinModule.mk_mul_mk]

/-- The quotient map sends the centre of the skein algebra into the centre of the reduced skein
algebra: the image of an element which commutes with every element of the skein algebra commutes
with every element of the reduced skein algebra. -/
theorem proj_mem_center {x : MarkedSkeinModule o B R A}
    (hx : x ∈ Subalgebra.center R (MarkedSkeinModule o B R A)) :
    ReducedSkeinAlgebra.proj o B R A x ∈ Subalgebra.center R (ReducedSkeinAlgebra o B R A) := by
  refine Subalgebra.mem_center_iff.2 fun y => ?_
  obtain ⟨y, rfl⟩ := proj_surjective o B R A y
  rw [← map_mul, ← map_mul, Subalgebra.mem_center_iff.1 hx y]

/-- The images of the classes of the links span the reduced skein algebra. -/
theorem span_range_proj_mk :
    Submodule.span R (Set.range fun L : MarkedLink I B =>
      ReducedSkeinAlgebra.proj o B R A (MarkedSkeinModule.mk o R A L)) = ⊤ := by
  have h := congrArg (Submodule.map (ReducedSkeinAlgebra.proj o B R A).toLinearMap)
    (MarkedSkeinModule.span_range_mk o R A (B := B))
  rw [Submodule.map_span, Submodule.map_top, LinearMap.range_eq_top.2
    (proj_surjective o B R A), ← Set.range_comp] at h
  exact h

/-- Without marked points the ideal `S'(F, ∅)` is zero. -/
theorem boundaryParallelIdeal_empty : boundaryParallelIdeal o (∅ : Set F) R A = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
  have hx' : x ∈ boundaryParallelSubmodule o (∅ : Set F) R A := hx
  rw [boundaryParallelSubmodule_empty] at hx'
  exact (Submodule.mem_bot R).1 hx'

/-- Without marked points the quotient map from the skein algebra to the reduced skein algebra
is a bijection: the reduced skein algebra is the skein algebra. -/
theorem proj_bijective_of_empty :
    Function.Bijective (ReducedSkeinAlgebra.proj o (∅ : Set F) R A) :=
  (Ideal.Quotient.mk_bijective_iff_eq_bot _).2 (boundaryParallelIdeal_empty o R A)

/-- Without marked points the reduced skein algebra is the opposite of the skein algebra of the
surface: there is an isomorphism of algebras which sends the image of the class of every link
to the class of the framed link of the thickened surface with the same points.  In the skein
algebra of the surface the first factor of a product lies on top, in the reduced skein algebra
the second. -/
theorem exists_algEquiv_skeinAlgebra [T2Space F] :
    ∃ e : ReducedSkeinAlgebra o (∅ : Set F) R A ≃ₐ[R] (SkeinAlgebra o R A)ᵐᵒᵖ,
      ∀ (L : MarkedLink I (∅ : Set F)) (K : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)),
        (K : Set (F × ℝ)) = L.1 →
          e (ReducedSkeinAlgebra.proj o (∅ : Set F) R A (MarkedSkeinModule.mk o R A L)) =
            MulOpposite.op (SkeinModule.mk (thickenedOrientation o) R A K) := by
  obtain ⟨e, he, hmul⟩ := exists_linearEquiv_skeinModule o R A
  let e' : MarkedSkeinModule o (∅ : Set F) R A ≃ₐ[R] (SkeinAlgebra o R A)ᵐᵒᵖ :=
    AlgEquiv.ofLinearEquiv (e.trans (MulOpposite.opLinearEquiv R))
      (congrArg MulOpposite.op (he (MarkedLink.empty I ∅) ∅ rfl))
      fun x y => congrArg MulOpposite.op (hmul x y)
  refine ⟨((Ideal.quotientEquivAlgOfEq R (boundaryParallelIdeal_empty o R A)).trans
    (AlgEquiv.quotientBot R _)).trans e', fun L K h => ?_⟩
  rw [← he L K h]
  rfl

/-- The skein algebra of the surface maps to the opposite of the reduced skein algebra of the
marked surface: there is a homomorphism of algebras which sends the class of every framed link
of the thickened surface to the image of its class as a link of the marked surface.  The
opposite appears because in the skein algebra of the surface the first factor of a product lies
on top, in the reduced skein algebra the second. -/
theorem exists_algHom_skeinAlgebra [T2Space F] :
    ∃ f : SkeinAlgebra o R A →ₐ[R] (ReducedSkeinAlgebra o B R A)ᵐᵒᵖ,
      ∀ (K : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) (L : MarkedLink I B),
        (K : Set (F × ℝ)) = L.1 →
          f (SkeinModule.mk (thickenedOrientation o) R A K) =
            MulOpposite.op (ReducedSkeinAlgebra.proj o B R A (MarkedSkeinModule.mk o R A L)) := by
  obtain ⟨f, hf⟩ := MarkedSkeinModule.exists_algHom_skeinAlgebra o R A B
  exact ⟨(AlgHom.op (ReducedSkeinAlgebra.proj o B R A)).comp f, fun K L h =>
    congrArg (AlgHom.op (ReducedSkeinAlgebra.proj o B R A)) (hf K L h)⟩

/-- The skein algebra of the surface embeds in the opposite of the reduced skein algebra of the
marked surface: a homomorphism of algebras to the opposite algebra which sends the class of
every framed link of the thickened surface to the image of its class as a link of the marked
surface is injective. -/
theorem injective_algHom_skeinAlgebra [T2Space F]
    {f : SkeinAlgebra o R A →ₐ[R] (ReducedSkeinAlgebra o B R A)ᵐᵒᵖ}
    (hf : ∀ (K : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) (L : MarkedLink I B),
      (K : Set (F × ℝ)) = L.1 →
        f (SkeinModule.mk (thickenedOrientation o) R A K) =
          MulOpposite.op
            (ReducedSkeinAlgebra.proj o B R A (MarkedSkeinModule.mk o R A L))) :
    Function.Injective f := by
  obtain ⟨g, hg⟩ := MarkedSkeinModule.exists_linearMap_skeinAlgebra o R A B
  obtain ⟨-, hg0⟩ := MarkedSkeinModule.injective_of_forall_mk o R A (f := g) hg
  have hfg : ∀ x, f x = MulOpposite.op (ReducedSkeinAlgebra.proj o B R A (g x)) := by
    intro x
    refine SkeinModule.induction_on (thickenedOrientation o) R A
      (p := fun x => f x = MulOpposite.op (ReducedSkeinAlgebra.proj o B R A (g x))) x
      (fun K => ?_) (fun x y hx hy => by rw [map_add, map_add, map_add, MulOpposite.op_add, hx, hy])
      (fun r x hx => by rw [map_smul, map_smul, map_smul, MulOpposite.op_smul, hx])
    rw [hf K ⟨K, K.isMarkedLink⟩ rfl, hg K ⟨K, K.isMarkedLink⟩ rfl]
  refine (injective_iff_map_eq_zero f).2 fun x hx => hg0 x ?_
  rw [hfg, MulOpposite.op_eq_zero_iff] at hx
  exact Ideal.Quotient.eq_zero_iff_mem.1 hx

/-- When `A ^ 4 = -1` and the ground ring is not trivial, the reduced skein algebra is not the
zero ring. -/
theorem nontrivial_of_pow_four [Nontrivial R] (hA : (A : R) ^ 4 = -1) :
    Nontrivial (ReducedSkeinAlgebra o B R A) :=
  ⟨⟨1, 0, fun h =>
    one_notMem_boundaryParallelSubmodule o R hA (Ideal.Quotient.eq_zero_iff_mem.1 h)⟩⟩

end Quotient

section HalfPlane

/-- The semicircular band at height `z` in the thickened closed half-plane, in coordinates: the
points at height `z` over the points `(r sin (π t), -r cos (π t))` of the half-plane with
`r = 7 / 8 + s / 4`, for `0 ≤ t ≤ 1` and `-1 ≤ s ≤ 1`.  It is a band around a half-circle of
radius `1` from the boundary point `(0, -1)` to the boundary point `(0, 1)`. -/
def arc (z : ℝ) : Set (EuclideanHalfSpace 2 × ℝ) :=
  {q | q.2 = z ∧ ∃ t ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc (-1 : ℝ) 1,
    q.1.val 0 = (7 / 8 + s / 4) * Real.sin (Real.pi * t) ∧
    q.1.val 1 = -((7 / 8 + s / 4) * Real.cos (Real.pi * t))}

theorem arc_eq (z : ℝ) : arc z = (arcBand 1 fun _ => z) '' bandRect := by
  rw [image_arcBand_bandRect one_pos]
  simp only [arc, one_mul]

theorem isMarkedLink_arc (z : ℝ) : IsMarkedLink (𝓡∂ 2) markedPair (arc z) := by
  rw [arc_eq]
  exact isMarkedLink_arcBand_markedPair z

/-- The semicircular band at height `z`, as a link of the half-plane with the two marked points
`(0, -1)` and `(0, 1)`. -/
def arcLink (z : ℝ) : MarkedLink (𝓡∂ 2) markedPair :=
  ⟨arc z, isMarkedLink_arc z⟩

theorem arcLink_eq (z : ℝ) :
    arcLink z = ⟨(arcBand 1 fun _ => z) '' bandRect, isMarkedLink_arcBand_markedPair z⟩ :=
  Subtype.ext (arc_eq z)

/-- The semicircular band at height `z` of the half-plane with two marked points has an arc
parallel to the boundary. -/
theorem hasBoundaryParallelArc_arcLink (z : ℝ) : (arcLink z).HasBoundaryParallelArc := by
  rw [arcLink_eq]
  exact ⟨0, 1, Fin.elim0, fun _ => arcBand 1 fun _ => z,
    ⟨isBandSystem_arcBand one_pos contDiffOn_const, fun _ _ _ _ _ _ _ => rfl,
      fun _ _ ht => existsUnique_arcBand_end_markedPair _ ht,
      fun _ => exists_flat_deformation_arcBand one_pos contDiffOn_const⟩,
    (bandSystemSet_single _).symm, 0, -1, halfDisc 1 z, by simp,
    continuousOn_halfDisc one_pos z, injOn_halfDisc one_pos z, fun t _ => halfDisc_zero 1 z t,
    fun p _ hp => halfDisc_mem_boundary 1 z hp, image_halfDisc_inter one_pos z⟩

/-- The class of the semicircular band of the half-plane with two marked points is zero in the
reduced skein algebra, and so is its product with the class of any link. -/
theorem proj_mk_arcLink (R : Type*) [CommRing R] (A : Rˣ) (z : ℝ)
    (K : MarkedLink (𝓡∂ 2) markedPair) :
    ReducedSkeinAlgebra.proj halfPlaneOrientation markedPair R A
        (MarkedSkeinModule.mk halfPlaneOrientation R A (arcLink z)) = 0 ∧
      ReducedSkeinAlgebra.proj halfPlaneOrientation markedPair R A
          (MarkedSkeinModule.mk halfPlaneOrientation R A (arcLink z)) *
        ReducedSkeinAlgebra.proj halfPlaneOrientation markedPair R A
          (MarkedSkeinModule.mk halfPlaneOrientation R A K) = 0 := by
  have h := proj_mk_eq_zero halfPlaneOrientation markedPair R A (hasBoundaryParallelArc_arcLink z)
  exact ⟨h, by rw [h, zero_mul]⟩

/-- Over the field with seven elements, the class of the semicircular band at height `0` is
zero in the reduced skein algebra of the half-plane with two marked points. -/
theorem proj_mk_arcBand_zmod_seven (A : (ZMod 7)ˣ)
    (h : IsMarkedLink (𝓡∂ 2) markedPair ((arcBand 1 fun _ => 0) '' bandRect)) :
    ReducedSkeinAlgebra.proj halfPlaneOrientation markedPair (ZMod 7) A
      (MarkedSkeinModule.mk halfPlaneOrientation (ZMod 7) A
        (⟨_, h⟩ : MarkedLink (𝓡∂ 2) markedPair)) = 0 :=
  (congrArg (fun L => ReducedSkeinAlgebra.proj halfPlaneOrientation markedPair (ZMod 7) A
    (MarkedSkeinModule.mk halfPlaneOrientation (ZMod 7) A L)) (arcLink_eq 0)).symm.trans
    (proj_mk_arcLink (ZMod 7) A 0 (arcLink 0)).1

/-- Over the field with seven elements, when `A + A⁻¹ = 1` (as for `A = 3`), the quotient map
from the skein algebra of the half-plane with two marked points to its reduced skein algebra is
not injective: the class of the semicircular band is not zero in the skein algebra. -/
theorem not_injective_proj_zmod_seven (A : (ZMod 7)ˣ)
    (hA : (A : ZMod 7) + ((A⁻¹ : (ZMod 7)ˣ) : ZMod 7) = 1) :
    ¬ Function.Injective
      (ReducedSkeinAlgebra.proj halfPlaneOrientation markedPair (ZMod 7) A) := by
  have : Fact (1 < 7) := ⟨by norm_num⟩
  intro hinj
  have h0 := (proj_mk_arcLink (ZMod 7) A 0 (arcLink 0)).1
  rw [← map_zero (ReducedSkeinAlgebra.proj halfPlaneOrientation markedPair (ZMod 7) A)] at h0
  exact MarkedSkeinModule.mk_ne_zero halfPlaneOrientation (ZMod 7) hA _ (hinj h0)

/-- Over the field with seventeen elements, when `A ^ 4 = -1` (as for `A = 2`), the reduced
skein algebra of the half-plane with two marked points is not the zero ring. -/
theorem nontrivial_zmod_seventeen (A : (ZMod 17)ˣ) (hA : (A : ZMod 17) ^ 4 = -1) :
    Nontrivial (ReducedSkeinAlgebra halfPlaneOrientation markedPair (ZMod 17) A) :=
  have : Fact (1 < 17) := ⟨by norm_num⟩
  nontrivial_of_pow_four halfPlaneOrientation markedPair (ZMod 17) A hA

/-- An arc parallel to the boundary whose arc of the boundary contains marked points.  In the
half-plane with the four marked points `(0, ±1)` and `(0, ±2)`, the semicircular band of scale
`2` ends over `(0, ±2)`, and the segment of the boundary line between its two ends contains the
marked points `(0, ±1)`.  Its class is zero in the reduced skein algebra. -/
theorem proj_mk_arcBand_two (R : Type*) [CommRing R] (A : Rˣ)
    (h : IsMarkedLink (𝓡∂ 2) markedFour ((arcBand 2 fun _ => 0) '' bandRect)) :
    ReducedSkeinAlgebra.proj halfPlaneOrientation markedFour R A
      (MarkedSkeinModule.mk halfPlaneOrientation R A
        (⟨_, h⟩ : MarkedLink (𝓡∂ 2) markedFour)) = 0 :=
  proj_mk_eq_zero halfPlaneOrientation markedFour R A
    ⟨0, 1, Fin.elim0, fun _ => arcBand 2 fun _ => 0,
      ⟨isBandSystem_arcBand two_pos contDiffOn_const, fun _ _ _ _ _ _ _ => rfl,
        fun _ _ ht => existsUnique_arcBand_two_end_markedFour _ ht,
        fun _ => exists_flat_deformation_arcBand two_pos contDiffOn_const⟩,
      (bandSystemSet_single _).symm, 0, -1, halfDisc 2 0, by simp,
      continuousOn_halfDisc two_pos 0, injOn_halfDisc two_pos 0, fun t _ => halfDisc_zero 2 0 t,
      fun p _ hp => halfDisc_mem_boundary 2 0 hp, image_halfDisc_inter two_pos 0⟩

/-- The hypotheses on `A` are met: `A = 3` satisfies `A + A⁻¹ = 1` in the field with seven
elements, and `A = 2` satisfies `A ^ 4 = -1` in the field with seventeen elements. -/
theorem exists_units :
    (∃ A : (ZMod 7)ˣ, (A : ZMod 7) + ((A⁻¹ : (ZMod 7)ˣ) : ZMod 7) = 1) ∧
      ∃ A : (ZMod 17)ˣ, (A : ZMod 17) ^ 4 = -1 :=
  ⟨⟨Units.mkOfMulEqOne 3 5 (by decide), by decide⟩,
    ⟨Units.mkOfMulEqOne 2 9 (by decide), by decide⟩⟩

end HalfPlane

section Slit

open SlitHalfPlane

/-- An arc which survives in the reduced skein algebra.  The half-plane slit along the segment
of its boundary line between `(0, -1/2)` and `(0, 1/2)` has two rays as boundary, with the
marked point `(0, -1)` on one and `(0, 1)` on the other, and the half-annulus around the slit
is an arc joining the two marked points which is not parallel to the boundary.  When
`A + A⁻¹ = 1` and the ground ring is not trivial (as for `A = 3` in the field with seven
elements, see `exists_units`), the class of this arc is not zero in the reduced skein algebra,
which is then not the zero ring. -/
theorem proj_mk_spanLink_ne_zero {R : Type*} [CommRing R] [Nontrivial R] {A : Rˣ}
    (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) (z : ℝ) :
    ReducedSkeinAlgebra.proj SlitHalfPlane.orientation marks R A
        (MarkedSkeinModule.mk SlitHalfPlane.orientation R A (spanLink z)) ≠ 0 ∧
      Nontrivial (ReducedSkeinAlgebra SlitHalfPlane.orientation marks R A) := by
  have h : ReducedSkeinAlgebra.proj SlitHalfPlane.orientation marks R A
      (MarkedSkeinModule.mk SlitHalfPlane.orientation R A (spanLink z)) ≠ 0 := fun h0 =>
    SlitHalfPlane.mk_spanLink_notMem hA z ((proj_eq_zero_iff _ _ _ _ _).1 h0)
  exact ⟨h, ⟨⟨_, _, h⟩⟩⟩

end Slit

end Skein.ReducedSkeinSanity
