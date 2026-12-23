import Canon.Other.Proofs.Lemmas.HopfAlgebra.ModuleScalarEnd
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGraph
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Redundant.Family
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.Moves.CodeValue
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.StateSum

/-!
# The state sum and the cut systems in the diagram of a triangulation

Two families of curves that carry the circles of a triangulation contain maximal cut systems of
the surface; the other circles are redundant, so the state sum, times the dimension, is the
contraction of the two cut systems divided by a power of the dimension.

## Main results

* `Kuperberg.exists_isCurveValue_stateSum`
-/

open CategoryTheory MonoidalCategory Module
open scoped Manifold ContDiff

namespace Canon.Kuperberg

noncomputable section

universe u v t i

open InvolutoryHopf

variable {k : Type u} [Field k] {H : Type v} [Ring H] [HopfAlgebra k H] [Module.Finite k H]
  [IsInvolutoryHopf k H] [NeZero (finrank k H : k)]

variable [IsAlgClosed k] {F : ClosedOrientedManifold 2} [ConnectedSpace F.carrier]
  {V : Type t} [DecidableEq V] [Fintype V] (T : OrientedSingularManifold V)
  {ι : Type i} [Fintype ι] [DecidableEq ι] {J : ι → FinDimModule k H}

/-- If two transverse families of curves carry the circles of a triangulation, with `g'` lower
ones for the triangles and `g₁` upper ones for the edges, and contain cut systems of `g` curves
with `g + v = g₁ + 1` for `v` vertices, then the state sum times the dimension is the contraction
of the cut systems divided by the `g`-th power of the dimension. -/
theorem exists_isCurveValue_stateSum (hJ : IsCompleteSimpleFamily k J) {n g g₁ g' : ℕ}
    {A : Fin g' → SimpleClosedCurve (𝓡 2) F.carrier}
    {B : Fin g₁ → SimpleClosedCurve (𝓡 2) F.carrier}
    (hA : Pairwise (Function.onFun Disjoint fun j => (A j).range))
    (hB : Pairwise (Function.onFun Disjoint fun i => (B i).range))
    (hAB : ∀ i j, (A j).IsTransverse (B i)) (point : Fin n ≃ T.Simplex 2 × Fin 3)
    (edgeNo : Fin g₁ ≃ T.Simplex 1) (triNo : Fin g' ≃ T.Simplex 2)
    {upper : Fin g₁ → List (Fin n)} {lower : Fin g' → List (Fin n)} {isPositive : Fin n → Bool}
    {tA tB : Fin n → ℝ} (hcode : IsCrossingCode F.orientation A B upper lower isPositive tA tB)
    (hmem : ∀ e p, p ∈ upper e ↔ triangleSide (point p) = edgeNo e)
    (hstep : ∀ e, ∀ p ∈ upper e, IsWireStep T (point p) (point ((upper e).formPerm p)))
    (hlower : ∀ j, lower j =
      [point.symm (triNo j, 0), point.symm (triNo j, 2), point.symm (triNo j, 1)])
    (hsign : ∀ p, isPositive p = decide ((point p).2 ≠ 1))
    (a b : CutVertex g F.carrier) {e : Fin g → Fin g'} {e' : Fin g → Fin g₁}
    (ha : ∀ i, A (e i) = a.curve i) (hb : ∀ i, B (e' i) = b.curve i)
    (hcount : g + Fintype.card (T.Simplex 0) = g₁ + 1) :
    letI := FinDimModule.pivotalCategory (isPivotalElement_one (k := k) (A := H))
    haveI := isFiniteSemisimpleSpherical (k := k) (A := H) hasScalarEnd_of_simple
    ∃ z, (codeValue k H).IsCurveValue F.orientation a.curve b.curve z ∧
      (finrank k H : k) * StateSum.stateSum k T J hJ = ((finrank k H : k) ^ g)⁻¹ * z := by
  let := FinDimModule.pivotalCategory (isPivotalElement_one (k := k) (A := H))
  have := isFiniteSemisimpleSpherical (k := k) (A := H) hasScalarEnd_of_simple
  have hK : (finrank k H : k) ≠ 0 := NeZero.ne _
  have hbd : Pairwise (Function.onFun Disjoint fun i => (b.curve i).range) := fun i j hij =>
    b.isCutSystem.1 hij
  have had : Pairwise (Function.onFun Disjoint fun i => (a.curve i).range) := fun i j hij =>
    a.isCutSystem.1 hij
  obtain ⟨z, hz⟩ := CodeValue.exists_isCurveValue (E := codeValue k H) F.orientation had hbd
    fun i j => ha j ▸ hb i ▸ hAB (e' i) (e j)
  refine ⟨z, hz, ?_⟩
  have hfull := (hz.of_cutVertex_lower a ha hA hbd (fun i j => hb i ▸ hAB (e' i) j)
    b.containsCutSystem).of_cutVertex_upper b hb hA hB hAB (a.containsCutSystem_of_eq ha)
  have hv : circleContraction k H (Module.finBasis k H) upper lower isPositive =
      (finrank k H : k) ^ (g₁ - g) * ((finrank k H : k) ^ (g' - g) * z) :=
    CodeValue.IsCurveValue.unique ⟨n, upper, lower, isPositive, tA, tB, hcode, rfl⟩ hfull
  rw [stateSum_eq_circleContraction T hasScalarEnd_of_simple hJ (Module.finBasis k H) point edgeNo
    triNo upper lower isPositive
    (fun i => ((hcode.pairwise_upper i).imp fun {p q} hlt (hpq : p = q) => by
      rw [hpq] at hlt
      exact lt_irrefl _ hlt)) hmem hstep hlower hsign, hv]
  have hg' : g ≤ g' := by
    simpa using Fintype.card_le_of_injective e
      fun i j h => a.curve_injective (by rw [← ha, ← ha, h])
  have hg₁ : g ≤ g₁ := by
    simpa using Fintype.card_le_of_injective e'
      fun i j h => b.curve_injective (by rw [← hb, ← hb, h])
  have hcard : Fintype.card (T.Simplex 2) = g' := by
    simpa using (Fintype.card_congr triNo).symm
  rw [hcard, inv_pow]
  field_simp
  simp only [← pow_succ', ← pow_add]
  rw [mul_right_comm, ← pow_add, show g₁ - g + 1 + (g' - g) + g = Fintype.card
      (T.Simplex 0) + g' by omega]

end

end Canon.Kuperberg
