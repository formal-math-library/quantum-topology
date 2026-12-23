/-
Naturality of the quantum trace under change of ideal triangulation: the proof.
-/
import Canon.Lemmas.QuantumTrace.FareyHiatt.Uniqueness
import Canon.Lemmas.QuantumTrace.Flip.Base
import Canon.Lemmas.QuantumTrace.Flip.Induction
import Canon.Lemmas.QuantumTrace.HiattChange.Connected
import Canon.Lemmas.QuantumTrace.HiattChange.FaceAssembly
import Canon.Lemmas.QuantumTrace.HiattChange.RelabelIntertwiner
import Canon.Lemmas.QuantumTrace.Reindex.Main
import Canon.QuantumTrace.HiattChange.Statements

/-!
# Naturality of the quantum trace under change of ideal triangulation: proof

The statement of `Canon.QuantumTrace.HiattChange.Statements` is proved: a quantum trace family
exists, any two smooth ideal triangulations of an oriented punctured surface have a coordinate
change of Hiatt, and every such coordinate change intertwines the quantum traces of every
quantum trace family.

The proof is assembled in `Skein.exists_isQuantumTrace_isHiattChange_apply_of_face_steps` from
four facts.

* On a connected surface two coordinate changes of Hiatt between the same ideal triangulations
  are equal (`Skein.IsHiattChange.eq_of_connectedSpace`).
* Two smooth ideal triangulations of a connected oriented surface are joined by a sequence of
  straight diagonal exchanges and of isotopies with re-indexings that carry the faces onto the
  faces, through smooth ideal triangulations
  (`Surface.IdealTriangulation.IsSmooth.isFaceMoveChain_of_connectedSpace`).
* The coordinate change of a straight diagonal exchange between smooth ideal triangulations
  intertwines the quantum traces (`Skein.IsQuantumTrace.exists_coe_eq_and_isHiattFlip_apply_eq`
  with `Skein.IsQuantumTrace.flipFormula_apply_of_forall_side_eq`).
* The quantum traces of two smooth ideal triangulations which are isotopic face by face
  correspond under the relabelling of the Chekhov–Fock algebras
  (`Skein.IsQuantumTrace.coe_apply_mk_eq_relabel_of_isFaceHomotopic`), so the coordinate change
  of the isotopy and re-indexing intertwines them (`Skein.IsTraceIntertwiner.of_relabel_mk`).
-/

open scoped Manifold ContDiff
open MulOpposite

universe u v t

namespace Skein

attribute [local instance low] IsDomain.of_isSimpleRing in
/-- **Naturality of the quantum trace under change of ideal triangulation** (Bonahon–Wong,
*Quantum traces*, Theorem 2 and Theorem 28).  For a nonzero complex number `w` and `A = w⁻²`,
there is a quantum trace family for the parameter `w`; any two smooth ideal triangulations
`lam` and `lam'` of an oriented punctured surface, with or without boundary, have a coordinate
change of Hiatt from the square root fraction algebra of `lam'` onto that of `lam`; and for
every quantum trace family, every such coordinate change `θ` and every element `x` of the skein
algebra of the surface at `A`, the image of `x` under the quantum trace of `lam'`, read as a
fraction, is an element of the square root fraction algebra of `lam'` which `θ` sends to the
image of `x` under the quantum trace of `lam`.

Route: the published proof (Bonahon–Wong, *Quantum traces*, §7, proof of Theorem 28) cites four
results.
* Any two ideal triangulations are joined by diagonal exchanges (Harer, Penner):
  `Surface.IdealTriangulation.IsSmooth.isFaceMoveChain_of_connectedSpace`, for smooth ideal
  triangulations of a connected oriented surface.  It is proved on the Farey set of a universal
  cover, to which both triangulations lift
  (`FareySet.IdealTriangulation.exists_marking_of_connected`,
  `FareySet.IdealTriangulation.exists_isLabelling_isCornerMap_hasFaceLifts`) and where two
  lifts are joined by flips (`FareySet.IdealTriangulation.isFaceMoveChain_of_hasFaceLifts`).
* The coordinate changes compose (Hiatt, Theorem 25): composition is a clause of
  `Skein.IsHiattChange`; what is proved is that the composite does not depend on the sequence,
  `Skein.IsHiattChange.eq_of_connectedSpace` on a connected surface and
  `Skein.IsHiattChange.eq_of_forall_isConnected` through the components.
* The coordinate change of a diagonal exchange sends each block of the state sum above the
  square to the corresponding block (Hiatt, Lemma 21): the identities
  `Skein.ChekhovFock.flipFormula_arc_*` of `Canon.Lemmas.QuantumTrace.Flip.FlipFormula`, applied
  in `Skein.IsQuantumTrace.flipFormula_apply_mk_of_isVerticalArc` to the values of the two
  quantum traces on an arc crossing the square
  (`Skein.IsQuantumTrace.exists_isVerticalArc_coe_apply_eq_crossValue`,
  `Skein.IsQuantumTrace.exists_isVerticalArc_coe_apply_eq_cornerValue`).
* Good position with horizontal arcs above the square (Lemma 23): not used, see the first
  departure.
The assembly along a chain is `Skein.exists_isQuantumTrace_isHiattChange_apply_of_face_steps`;
a quantum trace exists by `Skein.IsQuantumTrace.exists_isQuantumTrace`.

Departure: (1) the two quantum traces of a diagonal exchange are compared on generators, not
on a link in good position.  By induction on the glued edges other than the diagonal
(`Skein.IsQuantumTrace.exists_coe_eq_and_isHiattFlip_apply_eq`: both triangulations are cut
along such an edge, and the State Sum Property compares the traces) the surface is a square
and triangles with no other glued edge.  There the quantum traces factor through the stated
skein algebra of Lê (`Skein.IsQuantumTrace.exists_algHom_statedSkein`), which is generated by
the arcs from one side of the square to the three other sides and the tangles off the square
(`Skein.StatedSkein.adjoin_squareArc_union_offSquare`, from
`Skein.NotchedStrip.adjoin_isVerticalArc_of_square`); the arcs of one kind have one class
(`Skein.StatedTangle.class_eq_of_squareArc`), and the identity is checked on one arc of each
kind and on the tangles off the square
(`Skein.IsQuantumTrace.flipFormula_apply_of_forall_side_eq`).
(2) The source identifies isotopic triangulations and does not index edges and faces.  Here
`Skein.IsHiattChange` has a clause for an isotopy with a re-indexing, and the chains of smooth
triangulations need it, since the straight diagonal exchange of a smooth triangulation need not
be smooth (`Surface.IdealTriangulation.IsSmooth.exists_isFaceReparam_diagonalExchange`).  The
step of the quantum trace for this clause is not in the source: the quantum traces of two
face-homotopic smooth triangulations correspond under the relabelling of the Chekhov–Fock
algebras (`Skein.IsQuantumTrace.coe_apply_mk_eq_relabel_of_isFaceHomotopic`,
`Skein.IsTraceIntertwiner.of_relabel_mk`).  It is proved on glued spaces of triangles
(`Skein.IsQuantumTrace.coe_apply_mk_eq_relabel_of_forall_ofSideEquiv`) by induction on the
number of arcs of a stated tangle (`Skein.IsQuantumTrace.relabelsArcs_of_steps`): framed links
keep their class under a diffeomorphism homotopic to the identity
(`Skein.IsQuantumTrace.coe_apply_mk_ofParam_eq_relabel_of_fin_zero`); a tangle whose ends lie
over one boundary edge is continued by a fan through a triangle glued to that edge
(`Skein.IsQuantumTrace.relabelsArcs_succ_of_ends_over_one_edge`); a tangle with ends over two
boundary edges is continued through two triangles glued to them, two of whose sides are then
glued to each other, which closes one arc (`Skein.IsQuantumTrace.relabelsArcs_succ_of_cap`);
in both steps the State Sum Property is applied to both triangulations of the enlarged surface
and the state matrices of the fans are injective.
(3) The surface need not be connected: the chain and the uniqueness of the coordinate change
are applied to the connected components. -/
theorem exists_isQuantumTrace_isHiattChange_apply_proved (w : ℂˣ) :
    (∃ Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
        [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
        (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E),
        lam.IsSmooth (𝓡∂ 2) o →
          ((CoarseStatedSkein o ℂ (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[ℂ]
            ↥(ChekhovFock.balanced w lam.side)),
      IsQuantumTrace w Tr) ∧
    (∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
        [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
        (F : Type v) (E : Type t) [Fintype F] [DecidableEq F] [DecidableEq E]
        (lam lam' : Surface.IdealTriangulation S F E),
        Surface.IsPuncturedBordered o → lam.IsSmooth (𝓡∂ 2) o → lam'.IsSmooth (𝓡∂ 2) o →
        ∃ θ : ↥(ChekhovFock.balancedFraction w lam'.side) ≃ₐ[ℂ]
            ↥(ChekhovFock.balancedFraction w lam.side), IsHiattChange w lam lam' θ) ∧
    ∀ Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
        [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
        (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E),
        lam.IsSmooth (𝓡∂ 2) o →
          ((CoarseStatedSkein o ℂ (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[ℂ]
            ↥(ChekhovFock.balanced w lam.side)),
      IsQuantumTrace w Tr →
      ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
        [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
        (F : Type v) (E : Type t) [Fintype F] [DecidableEq F] [DecidableEq E]
        (lam lam' : Surface.IdealTriangulation S F E) (h : lam.IsSmooth (𝓡∂ 2) o)
        (h' : lam'.IsSmooth (𝓡∂ 2) o)
        (θ : ↥(ChekhovFock.balancedFraction w lam'.side) ≃ₐ[ℂ]
          ↥(ChekhovFock.balancedFraction w lam.side)),
        Surface.IsPuncturedBordered o → IsHiattChange w lam lam' θ →
        ∀ x : (CoarseStatedSkein o ℂ (w⁻¹ ^ 2))ᵐᵒᵖ,
          ∃ y : ↥(ChekhovFock.balancedFraction w lam'.side),
            (y : QuantumTorus.FractionField ℂ w (Surface.edgeForm lam'.side)) =
                OreLocalization.numeratorRingHom
                  (R := QuantumTorus ℂ w (Surface.edgeForm lam'.side))
                  (Tr S o F E lam' h' x : ChekhovFock ℂ w lam'.side) ∧
              (θ y : QuantumTorus.FractionField ℂ w (Surface.edgeForm lam.side)) =
                OreLocalization.numeratorRingHom
                  (R := QuantumTorus ℂ w (Surface.edgeForm lam.side))
                  (Tr S o F E lam h x : ChekhovFock ℂ w lam.side) :=
  exists_isQuantumTrace_isHiattChange_apply_of_face_steps.{u, v, t} w
    (fun _ _ _ _ _ _ _ _ _ _ _ _ h h' => IsHiattChange.eq_of_connectedSpace h h')
    (fun _ _ _ _ _ _ _ _ _ _ _ h h' => h.isFaceMoveChain_of_connectedSpace h')
    (fun _ hTr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hf hd h h' _ _ hθ x =>
      hTr.exists_coe_eq_and_isHiattFlip_apply_eq hf
        (fun _ _ _ _ _ _ _ _ hd h h' hbase x =>
          hTr.flipFormula_apply_of_forall_side_eq hf hd h h' hbase x)
        hd h h' hθ x)
    (fun _ hTr _ _ _ _ _ _ _ _ _ _ _ _ h h' σ τ r _ _ hiso hθ =>
      IsTraceIntertwiner.of_relabel_mk σ τ r hiso.1 hθ fun K =>
        hTr.coe_apply_mk_eq_relabel_of_isFaceHomotopic h h' σ τ r hiso.1 hiso.isFaceHomotopic K)

end Skein
