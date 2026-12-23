import Canon.Other.Proofs.Lemmas.QuantumInvariant.ChainMail.StateSum
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The invariant of a connected three-manifold in a unitary modular category

A connected closed oriented three-manifold has one Reshetikhin–Turaev value, which depends on its
oriented homeomorphism type only. In a unitary category with positive dimensions its state sum is
the square of the absolute value.

## Main results

* `Canon.Modular.exists_forall_isReshetikhinTuraevValue_iff`
* `Canon.Modular.exists_levelValue`
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

namespace Canon.Modular

universe w v u

section Field

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsModularCategory k C]
  [∀ s : SimpleClass C, HasScalarEnd_o k s.rep] [Finite (SimpleClass C)]
  {D : k} {M N : ClosedOrientedManifold 3}

/-- A connected manifold has one value, and so has every manifold homeomorphic to it. -/
theorem exists_forall_isReshetikhinTuraevValue_iff [ConnectedSpace M.carrier]
    (hD : D ^ 2 = sphericalDim k C) :
    ∃ x, IsReshetikhinTuraevValue k C D M.orientation x ∧
      ∀ N : ClosedOrientedManifold 3, AreOrientedHomeomorphic M.orientation N.orientation →
        ∀ y, IsReshetikhinTuraevValue k C D N.orientation y ↔ y = x := by
  obtain ⟨x, hx⟩ := exists_isReshetikhinTuraevValue M.carrier M.orientation hD
  refine ⟨x, hx, fun N h y =>
    ⟨fun hy => (isReshetikhinTuraevValue_eq_of_areOrientedHomeomorphic h hx hy).symm,
      ?_⟩⟩
  rintro rfl
  obtain ⟨g, hg⟩ := h
  have : ConnectedSpace N.carrier := g.surjective.connectedSpace g.continuous
  obtain ⟨y', hy'⟩ := exists_isReshetikhinTuraevValue N.carrier N.orientation hD
  rwa [isReshetikhinTuraevValue_eq_of_areOrientedHomeomorphic ⟨g, hg⟩ hx hy']

end Field

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsModularCategory ℂ C] [Fintype (SimpleClass C)]
  {D : ℂ} {M : ClosedOrientedManifold 3}

/-- A connected manifold has one value `x`, depending on the oriented homeomorphism type only,
and the state sum is `‖x‖ ^ 2` on every oriented triangulation. -/
theorem exists_levelValue [ConnectedSpace M.carrier]
    (hpos : HasPositiveDimensions C) (hU : IsUnitary C) (hD : D ^ 2 = sphericalDim ℂ C) :
    haveI := isFiniteSemisimpleSpherical_of_isFusionCategory ℂ (C := C)
    ∃ x, IsReshetikhinTuraevValue ℂ C D M.orientation x ∧
      (∀ N : ClosedOrientedManifold 3, AreOrientedHomeomorphic M.orientation N.orientation →
        ∀ y, IsReshetikhinTuraevValue ℂ C D N.orientation y ↔ y = x) ∧
      ∀ (n : ℕ) (T : OrientedSingularManifold (Fin n))
        (h : geometricRealization T.toAbstractSimplicialComplex ≃ₜ M.carrier),
        T.IsOrientedTriangulation h M.orientation →
          ∃ hJ : IsCompleteSimpleFamily ℂ (fun s : SimpleClass C => s.rep),
            StateSum.stateSum ℂ T (fun s : SimpleClass C => s.rep) hJ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  obtain ⟨x, hx, huniq⟩ :=
    exists_forall_isReshetikhinTuraevValue_iff (k := ℂ) (M := M) hD
  refine ⟨x, hx, huniq, fun n T h hT => ⟨isCompleteSimpleFamily_rep ℂ, ?_⟩⟩
  rw [stateSum_eq_mul_of_isOrientedTriangulation hD M.carrier hx (hx.conj_neg hpos hU) T h hT,
    Complex.mul_conj']
  norm_cast

end Canon.Modular

end
