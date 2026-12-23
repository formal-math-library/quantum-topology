import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.TriangulationDiagram
import Canon.Other.Proofs.Lemmas.QuantumInvariant.FusionCode.StateSum
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Redundant.Innermost

/-!
# The number read from the diagram of a triangulation

The edges of a triangulation exceed the genus of its diagram by the vertices less one, so a value
of codes with the factors of the fusion value reads `K` times the state sum from the diagram.

## Main results

* `Canon.FusionCode.IsTriangulationCode.computes`: the number is `K` times the state sum;
* `Canon.FusionCode.computes_stateSum`: it is read from every oriented triangulation of a connected
  manifold.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon.FusionCode

universe w v u t i

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategory C] [Preadditive C] {k : Type w} [Field k] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsFiniteSemisimpleSpherical k C] {ι : Type i} [Fintype ι] [DecidableEq ι]
  {J : ι → C} {V : Type t} [DecidableEq V] [Fintype V] {T : OrientedSingularManifold V}
  {m m' n : ℕ} {c : CrossingCode m m' n} {point : Fin n ≃ T.Simplex 2 × Fin 3}
  {edgeNo : Fin m ≃ T.Simplex 1} {triNo : Fin m' ≃ T.Simplex 2}

/-- A value of codes that is the categorical one, with its factors, reads `K` times the state sum
from a diagram with the code of a triangulation. -/
theorem IsTriangulationCode.computes (h : IsTriangulationCode c point edgeNo triNo)
    (hJ : IsCompleteSimpleFamily k J)
    (hK : StateSum.familyDimension k J ≠ 0) {E : CodeValue k}
    (hvalue : E.value c = c.categoryValue k J) (hlower : E.lowerFactor = 1)
    (hupper : E.upperFactor = StateSum.familyDimension k J) (hhandle : E.handleFactor = 1)
    {M : ClosedOrientedManifold 3} {g : ℕ} (D : CodeDiagram M c g)
    (hcount : g + Fintype.card (T.Simplex 0) = m + 1) :
    E.Computes M (StateSum.familyDimension k J * StateSum.stateSum k T J hJ) := by
  have hg : g ≤ m := by
    simpa using Fintype.card_le_of_injective D.upperIndex fun i j hij =>
      D.upperSystem.curve_injective
        (by rw [← D.upperCurve_upperIndex, ← D.upperCurve_upperIndex, hij])
  refine ⟨m, m', n, c, g, ⟨D⟩, ?_⟩
  rw [CodeValue.normalised, hvalue, h.categoryValue_eq hJ hK, hlower, hupper, hhandle, one_pow,
    one_pow, one_mul, mul_one,
    show Fintype.card (T.Simplex 0) = m - g + 1 by omega, pow_succ, mul_assoc,
    mul_div_cancel_left₀ _ (pow_ne_zero _ hK)]

variable (k) in
/-- A value of codes that is the categorical one, with its factors, reads `K` times the state sum
from every oriented triangulation of a connected manifold. -/
theorem computes_stateSum (hJ : IsCompleteSimpleFamily k J)
    (hK : StateSum.familyDimension k J ≠ 0) {E : CodeValue k}
    (hvalue : ∀ {g g' n : ℕ} (c : CrossingCode g g' n), c.IsSimple →
      E.value c = c.categoryValue k J)
    (hlower : E.lowerFactor = 1) (hupper : E.upperFactor = StateSum.familyDimension k J)
    (hhandle : E.handleFactor = 1) {N : ℕ} {T : OrientedSingularManifold (Fin N)}
    {M : ClosedOrientedManifold 3} [ConnectedSpace M.carrier]
    (f : geometricRealization T.toAbstractSimplicialComplex ≃ₜ M.carrier)
    (hf : T.IsOrientedTriangulation f M.orientation) :
    E.Computes M (StateSum.familyDimension k J * StateSum.stateSum k T J hJ) := by
  obtain ⟨g, m, m', r, c, point, edgeNo, triNo, ⟨D⟩, hmem, hstep, hlow, hsign, hcount⟩ :=
    Kuperberg.exists_codeDiagram f hf
  have hc : c.IsSimple := D.isCrossingCode.isSimple
  have h : IsTriangulationCode c point edgeNo triNo :=
    ⟨hc.nodup_upper, hmem, hstep, hlow, hsign⟩
  exact h.computes hJ hK (hvalue c hc) hlower hupper hhandle D hcount

end Canon.FusionCode

end
