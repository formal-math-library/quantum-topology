/-
The action of mapping classes on classes of curves.
-/
import Canon.Bridge.Proofs.Surface.CutSystem.Transport
import Canon.Surface.CutSystem.Action

/-!
# Mapping classes act on classes of curves

On a compact surface an isotopy of homeomorphisms moves every curve within its class, so mapping
classes act on classes of curves, and their action on cut systems is that on the members.

## Main results

* the instance `MulAction (Surface.HomeoMod o P) (Surface.CurveClass S)`;
* `Surface.CurveClass.mk_smul`, `Surface.CurveClass.mk_smul_mk`;
* `Surface.CutSystem.smul_mem_curves_smul`, `Surface.CutSystem.adj_smul`.
-/

open Set
open scoped Manifold

namespace Surface

namespace CurveClass

/-- On a compact space a homeomorphism isotopic to the identity fixes every class of curves. -/
theorem map_eq_self_of_isotopicThrough {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {G : Subgroup (X ≃ₜ X)} {f : X ≃ₜ X} (h : Homeomorph.IsotopicThrough G f 1)
    (a : CurveClass X) : map f a = a := by
  obtain ⟨C, hC, rfl⟩ := a.exists_mk
  exact mk_eq_mk_iff.2 (isotopicWithCompactSupport_image_of_isotopicThrough h C).symm

/-- Homeomorphisms act on classes of curves. -/
instance {X : Type*} [TopologicalSpace X] : MulAction (X ≃ₜ X) (CurveClass X) where
  smul := map
  one_smul := map_refl
  mul_smul h k a := map_trans k h a

/-- The action of a homeomorphism is the image. -/
theorem smul_def {X : Type*} [TopologicalSpace X] (h : X ≃ₜ X) (a : CurveClass X) :
    h • a = map h a :=
  rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I 1 S] [CompactSpace S]
  {o : Manifold.Orientation I S} {P : Set S}

/-- Mapping classes act on classes of curves, through any representative. -/
instance : MulAction (HomeoMod o P) (CurveClass S) :=
  MulAction.compHom (CurveClass S)
    (QuotientGroup.lift (Homeomorph.isotopicToOne (homeoGroup o P))
      (MulAction.toPermHom (homeoGroup o P) (CurveClass S)) fun _ hf =>
      Equiv.ext fun a =>
        map_eq_self_of_isotopicThrough (Homeomorph.mem_isotopicToOne.1 hf) a)

/-- A mapping class acts as each of its representatives. -/
theorem mk_smul (f : homeoGroup o P) (a : CurveClass S) :
    (QuotientGroup.mk f : HomeoMod o P) • a = map (f : S ≃ₜ S) a :=
  rfl

/-- A mapping class carries the class of a curve to that of its image. -/
theorem mk_smul_mk (f : homeoGroup o P) {C : Set S} (hC : IsSimpleClosedCurve C) :
    (QuotientGroup.mk f : HomeoMod o P) • mk C hC =
      mk ((f : S ≃ₜ S) '' C) (hC.image (f : S ≃ₜ S).isEmbedding) :=
  rfl

end CurveClass

namespace CutSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I 1 S] [CompactSpace S]
  {o : Manifold.Orientation I S} {P : Set S} {g : ℕ}

/-- The members of the image of a cut system are the images of its members. -/
theorem curves_smul (m : HomeoMod o P) (s : CutSystem S g) :
    (m • s).curves = (m • ·) '' s.curves :=
  QuotientGroup.induction_on m fun _ => rfl

/-- A mapping class carries members of a cut system to members of its image. -/
theorem smul_mem_curves_smul (m : HomeoMod o P) (s : CutSystem S g) {a : CurveClass S}
    (ha : a ∈ s.curves) : m • a ∈ (m • s).curves :=
  curves_smul m s ▸ mem_image_of_mem (m • ·) ha

/-- Mapping classes carry simple moves to simple moves. -/
theorem adj_smul (m : HomeoMod o P) {s t : CutSystem S g} (h : (moveGraph S g).Adj s t) :
    (moveGraph S g).Adj (m • s) (m • t) :=
  QuotientGroup.induction_on m fun f => IsSimpleMove.map (f : S ≃ₜ S) h

end CutSystem

end Surface
