import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedExistence
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.SphereSurgery
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.Sphere
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.KirbyTheorem
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Assembly
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Modular.BandSlide
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Modular.KirbyInvariance

/-!
# Values by surgery exist and are single-valued

Every closed connected oriented manifold is obtained by surgery, and Kirby's theorem makes the
value independent of the presenting link.

## Main results

* `Canon.Modular.exists_isReshetikhinTuraevValue`
* `Canon.Modular.isReshetikhinTuraevValue_unique`
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

namespace Canon

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsModularCategory k C]
  [∀ s : SimpleClass C, HasScalarEnd_o k s.rep] [Fintype (SimpleClass C)]
  {D : k} (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  (o : ManifoldOrientation (𝓡 3) M)

namespace Modular

/-- Every connected manifold has a Reshetikhin–Turaev value. -/
theorem exists_isReshetikhinTuraevValue (hD : D ^ 2 = sphericalDim k C) :
    ∃ x, IsReshetikhinTuraevValue k C D o x := by
  let X : ClosedOrientedManifold 3 := { carrier := M, orientation := o }
  have : ConnectedSpace X.carrier := ‹ConnectedSpace M›
  obtain ⟨N, hN, g, _, _, hg, -⟩ := exists_isSurgeryEquivalent_orientedSphereThree X
  obtain ⟨L, hL⟩ := hN.exists_isSurgeryPresentation
  have hMN : AreOrientedHomeomorphic X.orientation N.orientation := ⟨g, hg⟩
  obtain ⟨f, hf⟩ := hMN.symm.exists_diffeomorph
  obtain ⟨d, hd⟩ := L.exists_isNumberedDiagram
  exact ⟨_, hD, L, _, d, hd.isComponentLabelled, hL.map_diffeomorph (M := X) f hf,
    hd.representsFramed, rfl⟩

omit [ConnectedSpace M] in
/-- Values at orientedly homeomorphic manifolds are equal. -/
theorem isReshetikhinTuraevValue_eq_of_areOrientedHomeomorphic {P Q : ClosedOrientedManifold 3}
    (h : AreOrientedHomeomorphic P.orientation Q.orientation) {x y : k}
    (hx : IsReshetikhinTuraevValue k C D P.orientation x)
    (hy : IsReshetikhinTuraevValue k C D Q.orientation y) : x = y := by
  obtain ⟨hD, L, m, d, hd, hL, hr, rfl⟩ := hx
  obtain ⟨-, L', m', d', hd', hL', hr', rfl⟩ := hy
  rw [← linkValue_eq D hd hr, ← linkValue_eq D hd' hr']
  exact linkValue_eq_of_isKirbyEquivalent_of_slide hD (fun _ _ => linkValue_eq_of_isBandSlide D)
    ((hL.areOrientedHomeomorphic_iff_isKirbyEquivalent hL').1 h)

omit [ConnectedSpace M] in
/-- A manifold has at most one Reshetikhin–Turaev value. -/
theorem isReshetikhinTuraevValue_unique {x y : k} (hx : IsReshetikhinTuraevValue k C D o x)
    (hy : IsReshetikhinTuraevValue k C D o y) : x = y :=
  let X : ClosedOrientedManifold 3 := { carrier := M, orientation := o }
  isReshetikhinTuraevValue_eq_of_areOrientedHomeomorphic (P := X) (Q := X)
    (AreOrientedHomeomorphic.refl o) hx hy

end Modular

end Canon

end
