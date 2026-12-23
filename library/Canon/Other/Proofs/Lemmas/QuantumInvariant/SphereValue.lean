import Canon.Other.Proofs.Lemmas.Knot.FramedIsotopy
import Canon.Other.Proofs.Lemmas.Knot.ProjectionBasic
import Canon.Other.Proofs.Lemmas.Knot.ProjectionExamples
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.EmptyLink
import Canon.Other.Proofs.Manifold.SphereOrientation
import Canon.Other.Proofs.QuantumInvariant.RTInvariant

/-!
# The Reshetikhin–Turaev value of the three-sphere

The empty link presents the three-sphere, so its value at a root `D` of the dimension is `D⁻¹`.

## Main results

* `Canon.isReshetikhinTuraevValue_sphere`
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped Manifold

namespace Canon

universe w v u

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [Finite (SimpleClass C)]
  [∀ s : SimpleClass C, HasScalarEnd_o k s.rep]

/-- The empty link presents the three-sphere, so its invariant at the root `D` is `D⁻¹`. -/
theorem isReshetikhinTuraevValue_sphere [IsModularCategory k C] (D : k)
    (hD : D ^ 2 = sphericalDim k C) :
    IsReshetikhinTuraevValue k C D (ManifoldOrientation.sphere 3) D⁻¹ := by
  let d : SlicedTangle (Fin 0) (SlicedTangle.NoCoupon (Fin 0)) [] [] := ⟨[], rfl⟩
  have hd : d.IsComponentLabelled := by
    unfold SlicedTangle.IsComponentLabelled; decide +kernel
  let L : SpatialFramedLink := (Link.unlink 0).blackboard
    (KnotExample.circles_isProjectionOf_unlink 0).1.immersed
  have hiso : (LinkDiagram.circles 0).IsIso d.linkDiagram :=
    ⟨rfl, Equiv.refl _, fun x => x.elim0, fun x => x.1.elim0⟩
  refine ⟨hD, L, 0, d, hd,
    SpatialFramedLink.isSurgeryPresentation_of_numComponents_eq_zero rfl,
    ⟨_, (KnotExample.circles_isProjectionOf_unlink 0).of_isIso hiso,
      SpatialFramedLink.isIsotopic_refl _⟩, ?_⟩
  have h0 : Module.finrank ℝ (Fin L.numComponents → ℝ) = 0 := by
    rw [Module.finrank_fin_fun]; rfl
  have hsum : colouringSum k C d hd = 1 := by
    rw [colouringSum, Fintype.sum_unique]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
    exact endScalar_id
  rw [reshetikhinTuraevFormula, hsum,
    show L.sigmaPos = 0 from Nat.le_zero.1 (h0 ▸ sigPos_le_finrank _),
    show L.sigmaNeg = 0 from Nat.le_zero.1 (h0 ▸ sigPos_le_finrank _)]
  simp

end Canon

end
