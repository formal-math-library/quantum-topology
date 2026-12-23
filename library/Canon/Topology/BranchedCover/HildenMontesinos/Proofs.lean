/-
The theorems of Hilden, Montesinos and Alexander on branched coverings: proofs.
-/
import Canon.Bridge.Proofs.BranchedCover.ThreeFold.Finish.HomeomorphHasSmoothBranchingIndex
import Canon.Bridge.Proofs.BranchedCover.ThreeFold.ModelOfManifold
import Canon.Topology.BranchedCover.HildenMontesinos.Statements
import Canon.Bridge.Proofs.BranchedCover.ThreeFold.Finish

/-!
# The theorem of Hilden and Montesinos: proof

The coverings, also the simple irregular one, the one with branching indices two and one, and that
of Alexander's theorem, come from a three-fold model over a knot,
`BranchedCover.exists_threeFoldModel`.
-/

open Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace HildenMontesinos

variable (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- The theorem of Hilden and Montesinos on three-sheeted branched coverings.

Route: the manifold is surgery on a link in the sphere (Lickorish and Wallace,
`Canon.lickorish_wallace_proved`), which may be taken descending with small circles at crossings
(`BranchedCover.exists_descendingDiagram`) and moved to symmetric position for the simple three-fold
covering of the sphere over two circles
(`BranchedCover.DescendingDiagram.eventually_exists_liftedLink`); tangle replacement in the balls
under the tubes and Montesinos moves give a three-fold model over a knot
(`BranchedCover.LiftedLink.exists_threeFoldModel_knot`).  A smooth structure lifted from
the sphere is diffeomorphic to the given one, since homeomorphic closed orientable smooth
3-manifolds are diffeomorphic (Moise and Munkres, `Canon.nonempty_diffeomorph_of_homeomorph`), so
the model may be taken smooth (`BranchedCover.IsThreeFoldModel.exists_smooth_model`). -/
theorem exists_threeSheeted_branchedCover_proved (hM : Manifold.IsOrientableB (𝓡 3) M) :
    ∃ (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (p : M → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      Continuous p ∧ Function.Surjective p ∧
      IsCoveringMapOn p K.carrierᶜ ∧ (∀ y ∉ K.carrier, Nat.card (p ⁻¹' {y}) = 3) ∧
      (∀ x, p x ∈ K.carrier → ∃ k, HasSmoothBranchingIndex ℝ (𝓡 3) (𝓡 3) p K.carrier x k) ∧
      IsBranchedCoveringOverLink K.carrier p ∧ IsConnected (p ⁻¹' K.carrierᶜ) :=
  let ⟨_, _, h⟩ := BranchedCover.exists_threeFoldModel M hM
  h.exists_threeSheeted_branchedCover hM

/-- The covering may be taken simple and irregular.

Route: the manifold is surgery on a link in the sphere (Lickorish and Wallace,
`Canon.lickorish_wallace_proved`), which may be taken descending with small circles at crossings
(`BranchedCover.exists_descendingDiagram`) and moved to symmetric position for the simple three-fold
covering of the sphere over two circles
(`BranchedCover.DescendingDiagram.eventually_exists_liftedLink`); tangle replacement in the balls
under the tubes and Montesinos moves give a three-fold model over a knot
(`BranchedCover.LiftedLink.exists_threeFoldModel_knot`).  Made smooth
(`BranchedCover.IsThreeFoldModel.exists_smooth_model`, by Moise and Munkres,
`Canon.nonempty_diffeomorph_of_homeomorph`), it has a link over the knot; every meridian exchanges
two sheets (`BranchedCover.IsThreeFoldModel.isSwap_monodromy`) and the preimage of the complement is
connected (`BranchedCover.IsThreeFoldModel.isPathConnected_preimage_compl`), so the monodromy is all
permutations of the three sheets
(`BranchedCover.IsThreeFoldModel.monodromy_surjective_and_not_normal`). -/
theorem exists_simple_irregular_threeSheeted_proved (hM : Manifold.IsOrientableB (𝓡 3) M) :
    ∃ (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (p : M → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (h : IsSimpleBranchedCovering K p),
      IsConnected (p ⁻¹' K.carrierᶜ) ∧
      (∃ n : ℕ, Nonempty (Fin n × Circle ≃ₜ p ⁻¹' K.carrier)) ∧
      (∀ b : ↥K.carrierᶜ, Nat.card (K.carrierᶜ.restrictPreimage p ⁻¹' {b}) = 3 ∧
        Function.Surjective (h.isCoveringMapOn.isCoveringMap_restrictPreimage.monodromyPerm b) ∧
        ∀ e : K.carrierᶜ.restrictPreimage p ⁻¹' {b},
          ¬ ((MulAction.stabilizer (Equiv.Perm (K.carrierᶜ.restrictPreimage p ⁻¹' {b})) e).comap
              (h.isCoveringMapOn.isCoveringMap_restrictPreimage.monodromyPerm b)).Normal) ∧
      ¬ IsNormalCovering (K.carrierᶜ.restrictPreimage p) ∧
      deckTransformations (K.carrierᶜ.restrictPreimage p) = ⊥ :=
  let ⟨_, _, h⟩ := BranchedCover.exists_threeFoldModel M hM
  h.exists_simple_irregular_threeSheeted hM

/-- The covering may be taken with branching indices `2` and `1` over each point of the knot.

Route: the page quotes the theorem from Hilden, who lifts homeomorphisms of a Heegaard surface,
which is not used, and from Montesinos, who uses surgery, as here.  The manifold is surgery on a
link in the sphere (Lickorish and Wallace, `Canon.lickorish_wallace_proved`), which may be taken
descending with small circles at crossings (`BranchedCover.exists_descendingDiagram`) and moved to
symmetric position for the simple three-fold covering of the sphere over two circles
(`BranchedCover.DescendingDiagram.eventually_exists_liftedLink`); tangle replacement in the balls
under the tubes (`BranchedCover.LiftedLink.Tubes.IsGoodRadius.isThreeFoldModel_replacedCover`) and
Montesinos moves (`BranchedCover.exists_isConnected_branchSet`) give a three-fold model over a knot
(`BranchedCover.LiftedLink.exists_threeFoldModel_knot`).  By definition of the model the two points
over a point of the knot have indices two and one (`BranchedCover.IsThreeFoldModel.exists_pair`),
and an index is unique as the number of sheets near the point (`HasBranchingIndex.unique`). -/
theorem exists_branchingIndex_two_one_proved (hM : Manifold.IsOrientableB (𝓡 3) M) :
    ∃ (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (p : M → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      Continuous p ∧ Function.Surjective p ∧
      IsCoveringMapOn p K.carrierᶜ ∧ (∀ y ∉ K.carrier, Nat.card (p ⁻¹' {y}) = 3) ∧
      IsBranchedCoveringOverLink K.carrier p ∧
      (∀ y ∈ K.carrier, ∃ x₁ x₂ : M, x₁ ≠ x₂ ∧ p ⁻¹' {y} = {x₁, x₂} ∧
        HasBranchingIndex ℝ p K.carrier x₁ 2 ∧ HasBranchingIndex ℝ p K.carrier x₂ 1) ∧
      ∀ x m m', HasBranchingIndex ℝ p K.carrier x m →
        HasBranchingIndex ℝ p K.carrier x m' → m = m' :=
  let ⟨_, _, h⟩ := BranchedCover.exists_threeFoldModel M hM
  h.exists_branchingIndex_two_one

/-- Alexander's theorem on branched coverings.

Route: the manifold is surgery on a link in the sphere (Lickorish and Wallace,
`Canon.lickorish_wallace_proved`), which may be taken descending with small circles at crossings
(`BranchedCover.exists_descendingDiagram`) and moved to symmetric position for the simple three-fold
covering of the sphere over two circles
(`BranchedCover.DescendingDiagram.eventually_exists_liftedLink`); tangle replacement in the balls
under the tubes (`BranchedCover.LiftedLink.Tubes.IsGoodRadius.isThreeFoldModel_replacedCover`) and
Montesinos moves (`BranchedCover.exists_isConnected_branchSet`) give a three-fold model over a knot
(`BranchedCover.LiftedLink.exists_threeFoldModel_knot`).  The knot is the link; with the model made
smooth (`BranchedCover.IsThreeFoldModel.exists_smooth_model`, by Moise and Munkres,
`Canon.nonempty_diffeomorph_of_homeomorph`), the curves over it are a link in the manifold
(`BranchedCover.isSmoothCurves_preimage`).
Departure: the page takes the theorem from Hilden, Hirsch and Montesinos, whose argument this is;
Alexander's own argument by triangulations is not used. -/
theorem exists_branchedCover_over_link_proved (hM : Manifold.IsOrientableB (𝓡 3) M) :
    ∃ (n : ℕ) (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
      (p : M → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      Continuous p ∧ Function.Surjective p ∧
      (∃ (m : ℕ) (L' : Knot.Link (𝓡 3) M m), L'.carrier = p ⁻¹' L.carrier) ∧
      IsCoveringMapOn p L.carrierᶜ ∧ (∀ y ∉ L.carrier, Finite (p ⁻¹' {y})) ∧
      ∀ x, p x ∈ L.carrier → ∃ k, HasBranchingIndex ℝ p L.carrier x k :=
  let ⟨_, _, h⟩ := BranchedCover.exists_threeFoldModel M hM
  h.exists_branchedCover_over_link hM

end HildenMontesinos
