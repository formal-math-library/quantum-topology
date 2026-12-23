/-
Invariance of the 3D index under a 2–3 move: the proof.
-/
import Canon.ThreeDIndex.Moves.Statements
import Canon.Lemmas.ThreeDIndex.Moves.TwoThree.Invariance
import Canon.Bridge.Proofs.TuraevViro.TorusBoundary
import Canon.Lemmas.ThreeDIndex.BasicEdges

/-!
# Invariance of the 3D index under a 2–3 move: proof

The multicurve induced on the new triangulation exists and is the only one, and its turning
numbers and the edge rows satisfy the six relations under which the pentagon identity turns the sum
over the weight of the new edge into the old summand.
-/

namespace TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M]

/-- **Invariance of the 3D index under 2–3 moves between 1-efficient triangulations**
(Garoufalidis, Hodgson, Rubinstein and Segerman, Theorem on 2–3 invariance).

Route: the proof of GHRS. Their pentagon equality for `J` at the bipyramid is
`ThreeDIndex.Moves.IsTwoThreeData.exists_fibre`, from the pentagon identity
`ThreeDIndex.exists_family_symmetricIndex_pentagon` with the duality and the symmetry of `J`,
`ThreeDIndex.symmetricIndex_rev` and `ThreeDIndex.symmetricIndex_comm_left`; its six linear
relations are `TwoThreeMove.bipyramidRelation_turningNumber` for the curve and
`TwoThreeMove.bipyramidRelation_edgeCount` for the edge weights, which the source reads together as
linking circles. The standard position of the curve at the 1–3 and 2–2 moves of the boundary is
`TwoThreeMove.isInduced_induced`, unique by `TwoThreeMove.IsInduced.eq`. Summability comes from
1-efficiency by `IsTorusCusped.isOneEfficient_iff` and `IsTorusCusped.exists_isIndexSum`.
Departures: in place of keeping one set of excluded edges for both triangulations (their theorem on
picking edges), the index is summed over classes of weights modulo the cusp lattices, which
correspond by `TwoThreeMove.existsUnique_extend_mem_cuspLattice`, and the two state sums are
regrouped by `ThreeDIndex.Moves.IsTwoThreeData.hsum_eq`; the invariance under isotopy of the curve
is not used, the induced curve being given by its arcs; the manifold enters only through its
boundary tori, which make every cusp a torus by `IsOrientedIdeal.isTorusCusped`. -/
theorem isIndexSum_twoThreeMove_proved (T T' : GluedTetrahedra M) {r : ℕ} (_hr : 0 < r)
    (hM : Nonempty (Manifold3.BoundaryTori M r)) (hT : T.IsOrientedIdeal) (hT' : T'.IsOrientedIdeal)
    (h : T.IsOneEfficient) (h' : T'.IsOneEfficient) (m : TwoThreeMove T T')
    (γ : T.NormalMulticurve) :
    (∀ Q k, ∀ s ∈ T.cuspLattice,
      T.quadSummand Q γ.turningNumber (k + s) = T.quadSummand Q γ.turningNumber k) ∧
    (∃! γ' : T'.NormalMulticurve, m.IsInduced γ γ') ∧
    (∀ γ' : T'.NormalMulticurve, m.IsInduced γ γ' →
      (∀ Q k, ∀ s ∈ T'.cuspLattice,
        T'.quadSummand Q γ'.turningNumber (k + s) = T'.quadSummand Q γ'.turningNumber k) ∧
      ∃ I, T.IsIndexSum γ.turningNumber I ∧ T'.IsIndexSum γ'.turningNumber I) ∧
    (m.Avoids γ → ∀ γ' : T'.NormalMulticurve,
      (∀ t a c, γ'.arcs (m.keep t).1 a c = γ.arcs t.1 a c) →
      (∀ k a c, γ'.arcs (m.newTet k) a c = []) →
      ∃ I, T.IsIndexSum γ.turningNumber I ∧ T'.IsIndexSum γ'.turningNumber I) :=
  have hT := hT.isTorusCusped hM
  have hT' := hT'.isTorusCusped hM
  ⟨fun Q k s hs => by
      simp only [quadSummand_eq_indexSummand]
      exact hT.indexSummand_add_of_mem_cuspLattice _ k s hs,
    ⟨m.induced γ hT'.1.2, m.isInduced_induced γ hT'.1.2,
      fun _ hγ => hγ.eq (m.isInduced_induced γ hT'.1.2)⟩,
    fun _ hγ => ⟨fun Q k s hs => by
        simp only [quadSummand_eq_indexSummand]
        exact hT'.indexSummand_add_of_mem_cuspLattice _ k s hs,
      m.exists_isIndexSum hT hT' h h' hγ⟩,
    fun ha _ hkeep hnew =>
      m.exists_isIndexSum hT hT' h h' (TwoThreeMove.isInduced_of_avoids ha hkeep hnew)⟩

end TuraevViro.GluedTetrahedra
