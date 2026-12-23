import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.Oriented
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ChainMail.StateSum
import Canon.Other.Proofs.Category.PositiveDimensions
import Canon.Other.Proofs.Category.Unitary
import Canon.Other.Proofs.Manifold.Triangulation.Oriented
import Canon.Other.Proofs.QuantumInvariant.RTInvariant
import Canon.Other.Proofs.QuantumInvariant.StateSum.BarrettWestbury
import Canon.Other.Proofs.QuantumInvariant.StateSum.FusionCategory
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Turaev–Viro invariants of modular categories: proof
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

namespace Canon

universe w v u

/-- Over any field a modular category with a square root of its dimension has invariants of a
closed connected oriented three-manifold with either orientation, whose product is the state sum
on every triangulation; in a unitary category with positive dimensions they are conjugate.

Route: Roberts' chain mail. On an arbitrary triangulation one circle is taken for each edge and
one meridian for each triangle, drawn by a word of blocks, one for each tetrahedron
(`ChainMail.word`). Encircling sums the meridians to dual bases of the state spaces, so the formula
gives the link a power of `D` times the state sum (`ChainMail.reshetikhinTuraevFormula_word`).
The dual handlebody is placed in space along the link, whose surgery is then glued along spheres
from the manifold, its reverse and the sphere (`ChainMail.exists_chainMail_presentation`),
so it is Kirby equivalent to a split union with unknots framed zero, on which the formula
multiplies. Single values come from Kirby's theorem and invariance under band slides. Departures:
no invariance under Pachner moves is used; homeomorphic manifolds are made diffeomorphic, so
triangulations need not be smooth. -/
theorem stateSum_eq_mul_reshetikhinTuraev_proved (M : Type) [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (o : ManifoldOrientation (𝓡 3) M) :
    (∃ (n : ℕ) (T : OrientedSingularManifold (Fin n))
        (h : geometricRealization T.toAbstractSimplicialComplex ≃ₜ M),
        T.IsOrientedTriangulation h o) ∧
    (∀ (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C]
      [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
      [RigidCategory C] [BraidedCategory C] [RibbonCategory C] [IsModularCategory k C]
      [Fintype (SimpleClass C)] [∀ s : SimpleClass C, HasScalarEnd_o k s.rep] (D : k),
      D ^ 2 = sphericalDim k C →
        haveI := isFiniteSemisimpleSpherical_of_isFusionCategory k (C := C)
        (∃ x, IsReshetikhinTuraevValue k C D o x) ∧
        (∃ x', IsReshetikhinTuraevValue k C D (-o) x') ∧
        ∀ x x' : k, IsReshetikhinTuraevValue k C D o x →
          IsReshetikhinTuraevValue k C D (-o) x' →
            ∀ (n : ℕ) (T : OrientedSingularManifold (Fin n))
              (h : geometricRealization T.toAbstractSimplicialComplex ≃ₜ M),
              T.IsOrientedTriangulation h o →
                StateSum.stateSum k T (fun s : SimpleClass C => s.rep)
                    (isCompleteSimpleFamily_rep k) =
                  x * x') ∧
    ∀ (C : Type u) [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
      [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [BraidedCategory C]
      [RibbonCategory C] [IsModularCategory ℂ C] [Fintype (SimpleClass C)] (D : ℂ),
      IsUnitary C → HasPositiveDimensions C → D ^ 2 = sphericalDim ℂ C →
        haveI := isFiniteSemisimpleSpherical_of_isFusionCategory ℂ (C := C)
        ∀ x x' : ℂ, IsReshetikhinTuraevValue ℂ C D o x →
          IsReshetikhinTuraevValue ℂ C D (-o) x' →
            x' = starRingEnd ℂ x ∧
            ∀ (n : ℕ) (T : OrientedSingularManifold (Fin n))
              (h : geometricRealization T.toAbstractSimplicialComplex ≃ₜ M),
              T.IsOrientedTriangulation h o →
                StateSum.stateSum ℂ T (fun s : SimpleClass C => s.rep)
                    (isCompleteSimpleFamily_rep ℂ) =
                  ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  refine ⟨exists_isOrientedTriangulation M o, fun k _ C _ _ _ _ _ _ _ _ _ _ _ _ D hD =>
    ⟨Modular.exists_isReshetikhinTuraevValue M o hD,
      Modular.exists_isReshetikhinTuraevValue M (-o) hD,
      fun x x' hx hx' n T h hT => stateSum_eq_mul_of_isOrientedTriangulation hD M hx
          hx' T h hT⟩, ?_⟩
  intro C _ _ _ _ _ _ _ _ _ _ _ D hU hpos hD x x' hx hx'
  have hconj := Modular.eq_conj_of_isUnitary M o hU hpos hx hx'
  refine ⟨hconj, fun n T h hT => ?_⟩
  rw [stateSum_eq_mul_of_isOrientedTriangulation hD M hx hx' T h hT, hconj, Complex.mul_conj']
  norm_cast

end Canon
