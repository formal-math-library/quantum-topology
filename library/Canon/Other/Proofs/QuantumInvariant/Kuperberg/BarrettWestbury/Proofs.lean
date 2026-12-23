import Canon.Other.Proofs.Lemmas.HopfAlgebra.Involutory.Modules
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.NodeTransport
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.Overfull
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.TriangulationDiagram
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.Uniqueness
import Canon.Other.Proofs.HopfAlgebra.ModuleCategory
import Canon.Other.Proofs.Manifold.Triangulation.Oriented
import Canon.Other.Proofs.QuantumInvariant.Kuperberg.Invariant
import Canon.Other.Proofs.QuantumInvariant.StateSum.BarrettWestbury
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Proof: the Kuperberg invariant is the state sum
-/

noncomputable section

open Set Module Function CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

namespace Canon

open Kuperberg InvolutoryHopf

universe u v i

/-- For an involutory Hopf algebra `H` of invertible dimension over an algebraically closed field
the Kuperberg invariant of a closed connected oriented 3-manifold is the dimension of `H` times
the state sum of Barrett and Westbury of the modules of `H` on any oriented triangulation.

Route: follows Barrett and Westbury, whose argument Müger's remark cites: a triangulation gives a
Heegaard diagram whose contraction is the state sum. The modules form a spherical category:
`InvolutoryHopf.isPivotalElement_one`, `InvolutoryHopf.isFiniteSemisimpleSpherical`. The state sum
as a contraction over the circles of triangles and edges:
`Kuperberg.stateSum_eq_circleContraction`; the diagram: `Kuperberg.exists_triangulationDiagram`;
the redundant circles: `CodeValue.IsCurveValue.of_cutVertex_lower` and `_upper`, used in
`Kuperberg.exists_isCurveValue_stateSum`. Kuperberg's theorem that his number does not depend
on the diagram: `IsKuperbergInvariant.unique`, an instance of `CodeValue.Computes.unique` for the
value `Kuperberg.codeValue` of codes, from the Reidemeister–Singer theorem
`SplittingNode.eqvGen_isEdge`. Departures: a diagram is first carried to a flow with one source and
one sink (`CutVertex.exists_node_homeomorph`); as the triangulation is given by a homeomorphism,
Moise's theorem enters as `exists_diffeomorph_of_homeomorph` and
`Smoothing.handleStraightens_zero`, used by the diagram. -/
theorem isKuperbergInvariant_iff_eq_stateSum_proved {k : Type u} [Field k] [IsAlgClosed k]
    {H : Type v} [Ring H] [HopfAlgebra k H] [Module.Finite k H] [IsInvolutoryHopf k H]
    [NeZero (Module.finrank k H : k)] :
    ∃ h : IsPivotalElement k (1 : H),
      letI : PivotalCategory (FinDimModule k H) := FinDimModule.pivotalCategory h
      ∃ _ : IsFiniteSemisimpleSpherical k (FinDimModule k H),
        ∀ {ι : Type i} [Fintype ι] [DecidableEq ι] (J : ι → FinDimModule k H),
          ∀ hJ : IsCompleteSimpleFamily k J,
            ∀ (M : ClosedOrientedManifold 3), ConnectedSpace M.carrier →
              ∀ (n : ℕ) (T : OrientedSingularManifold (Fin n))
                (f : geometricRealization T.toAbstractSimplicialComplex ≃ₜ M.carrier),
                T.IsOrientedTriangulation f M.orientation →
                  ∀ x : k, IsKuperbergInvariant k H M x ↔
                    x = (Module.finrank k H : k) * StateSum.stateSum k T J hJ := by
  refine ⟨isPivotalElement_one, isFiniteSemisimpleSpherical hasScalarEnd_of_simple,
    fun {ι} _ _ J hJ M hM n T f hT x => ?_⟩
  obtain ⟨F, _, g, m, m', c, A, B, point, edgeNo, triNo, upper, lower, s, tA, tB, a, b, σ, τ, j,
    U, V, hA, hB, hAB, hcode, hmem, hstep, hlower, hsign, ha, hb, hcount, hj, hUc, hVc, huv, hr,
    ⟨PU⟩, ⟨PV⟩, hU, hV, ho⟩ := exists_triangulationDiagram f hT
  obtain ⟨z, hz, hzT⟩ := exists_isCurveValue_stateSum T hJ hA hB hAB point edgeNo triNo
    hcode hmem hstep hlower hsign a b ha hb hcount
  obtain ⟨M₁, N₁, φ, Ψ, hφ, hg, -, -, hΨ, hlow, hhigh⟩ :=
    a.exists_node_homeomorph b hj hUc hVc huv hr PU PV
  have : ConnectedSpace M₁.carrier := Ψ.symm.surjective.connectedSpace Ψ.symm.continuous
  obtain ⟨e, he⟩ := ho M₁ N₁ φ Ψ hφ hΨ hlow hhigh
  obtain ⟨Φ₁, h₁⟩ := exists_diffeomorph_of_homeomorph M₁.orientation M.orientation e he
  have hinv := isKuperbergInvariant_of_homeomorph (k := k) (H := H) hz
    (fun i l => by rw [← ha i, ← hb l]; exact hAB _ _) hU hV N₁ φ hφ hg Ψ hΨ hlow hhigh Φ₁ h₁
  rw [hzT]
  exact ⟨fun hx' => hx'.unique hinv, fun hx' => hx' ▸ hinv⟩

end Canon

end
