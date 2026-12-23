import Canon.Other.Proofs.Lemmas.QuantumInvariant.QuantumRep.SideAction
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SkeinAction
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Thickening

/-!
# Operators of the closed surface that follow diffeomorphisms of the punctured surface

If a diffeomorphism of the marked surface is carried by the embedding to a diffeomorphism of the
closed surface, then an operator of the state space that conjugates the operator of each skein to
that of its image follows it on every subspace that it keeps.

## Main results

* `Canon.QuantumRep.Intertwines.of_comp_eq`: an operator of the closed surface follows.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

namespace QuantumRep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Fact (Module.finrank ℝ E = 2)]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {P : Finset M}
  {G : ClosedOrientedManifold 2} {genera : List ℕ}
  {d : G.carrier × openUnitInterval → standardHandlebodyUnion genera}
  {e : puncturedOpens P → G.carrier}
  {R : Type*} [CommRing R] {A : Rˣ}
  {hd : IsBoundaryCollar (Skein.thickeningOrientation G.orientation)
    (standardHandlebodyOrientation genera) d}
  {he : ContMDiff I (𝓡 2) ∞ e} {hei : Function.Injective e}
  {heo : IsOrientationPreserving (o.restrict (puncturedOpens P)) G.orientation e}
  {W : Submodule R (bhmvStateSpace R A genera)}
  {f : markedDiffeomorphismGroup o (P : Set M)} {U : Module.End R (bhmvStateSpace R A genera)}

omit [Fact (Module.finrank ℝ E = 2)] in
/-- An operator that carries the skeins of the closed surface along a map follows the
diffeomorphism of the punctured surface which the map extends. -/
theorem Intertwines.of_comp_eq {F : G.carrier → G.carrier} {hF : ContMDiff (𝓡 2) (𝓡 2) ∞ F}
    {hFi : Function.Injective F}
    {hFo : IsOrientationPreserving G.orientation G.orientation F}
    (hf : e ∘ puncturedMap f = F ∘ e)
    (hU : ∀ z, U * bhmvRepresentation R A hd z =
      bhmvRepresentation R A hd (SkeinAlgebra.inducedMap R A hF hFi hFo z) * U)
    (hmaps : ∀ v ∈ W, U v ∈ W) : Intertwines hd he hei heo W f U where
  mapsTo := hmaps
  map_apply y v _ := by
    refine (LinearMap.congr_fun (hU (SkeinAlgebra.inducedMap R A he hei heo y)) v).trans ?_
    show bhmvRepresentation R A _ (SkeinAlgebra.inducedMap R A hF hFi hFo
        (SkeinAlgebra.inducedMap R A he hei heo y)) _ =
      bhmvRepresentation R A _ (SkeinAlgebra.inducedMap R A he hei heo
        (SkeinAlgebra.inducedMap R A _ _ _ y)) _
    rw [← SkeinAlgebra.map_map, ← SkeinAlgebra.map_map]
    simp only [hf]

end QuantumRep

end Canon

end
