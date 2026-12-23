/-
Tests for the wedges of Moore spectra.
-/
import Canon.Khovanov.Spectrum.Sanity
import Canon.Lemmas.AlgebraicTopology.SteenrodSquareProjective
import Canon.Lemmas.Links3.MooreWedge.Basic
import Canon.Lemmas.Links3.MooreWedge.ProjectiveSpace
import Canon.Published3.StableHomotopy.MooreWedge

/-!
# Tests for `Published3.mooreWedge` and `Published3.IsWedgeOfMooreSpectra`

* A wedge of one summand is the formal suspension of the Moore space, of the dimension named in the
  definition; the reduced cohomology of a wedge is the product of that of the summands.
* Every integral suspension of a Moore space of a cyclic group is a wedge of Moore spectra, and so
  is the Khovanov spectrum of the round circle, a wedge of two spheres.
* The formal suspensions of the projective space of dimension four are not wedges of Moore
  spectra: the square `Sq²` of their cohomology is not zero.
-/

namespace Published3

open AlgebraicTopology Topology

universe v w

/-- **One summand**: the wedge of one Moore spectrum is the `(N - d)`-fold suspension of the Moore
space. -/
theorem stablyEquivalent_mooreWedge_single (m N : ℕ) (d : ℤ) :
    (mooreWedge (fun _ : Fin 1 => m) (fun _ => N) d).StablyEquivalent
      ⟨cyclicMooreSpace m, N - d⟩ :=
  MooreWedge.stablyEquivalent_single m N d

/-- **The reduced cohomology** of a wedge of Moore spectra is the product of that of the
summands. -/
theorem nonempty_reducedCohomology_mooreWedge {r : ℕ} (m N : Fin r → ℕ) (d : ℤ) (R : Type w)
    [CommRing R] (A : Type v) [AddCommGroup A] [Module R A] (i : ℤ) :
    Nonempty ((mooreWedge m N d).reducedCohomology R A i ≃ₗ[R]
      ∀ a, (⟨cyclicMooreSpace (m a), N a - d⟩ : FormalSuspension.{0}).reducedCohomology R A i) :=
  MooreWedge.nonempty_reducedCohomology m N d R A i

/-- Every integral suspension of the Moore space of a cyclic group is a wedge of Moore spectra. -/
theorem isWedgeOfMooreSpectra_cyclicMooreSpace (m : ℕ) (n : ℤ) :
    IsWedgeOfMooreSpectra ⟨cyclicMooreSpace m, n⟩ := by
  have h := (stablyEquivalent_mooreWedge_single m 0 (-n)).symm
  rw [Nat.cast_zero, zero_sub, neg_neg] at h
  exact ⟨1, _, _, _, h⟩

/-- **The Khovanov spectrum of the round circle** is a wedge of Moore spectra. -/
theorem isWedgeOfMooreSpectra_unknot {o : Diagram.Example.unknot.Orientation}
    {X : FormalSuspension.{0}} (h : KhovanovB.IsSpectrum Diagram.Example.unknot o Set.univ X) :
    IsWedgeOfMooreSpectra X := by
  obtain ⟨k, -, e, he⟩ := KhovanovB.SpectrumSanity.isSpectrum_unknot_univ h
  exact MooreWedge.isWedgeOfMooreSpectra_of_homeomorph X e.symm (e.symm_apply_eq.2 he.symm)

/-- **The square `Sq²`** of the reduced cohomology of a wedge of Moore spectra is zero. -/
theorem sq_two_eq_zero_of_isWedgeOfMooreSpectra {E : FormalSuspension.{0}}
    (hE : E.space.IsWellPointed) (h : IsWedgeOfMooreSpectra E) (i : ℤ) :
    FormalSuspension.sq 2 E i = 0 :=
  MooreWedge.sq_two_eq_zero hE h i

/-- **Not every spectrum is a wedge of Moore spectra**: no formal suspension of the projective space
of dimension four is one. -/
theorem not_isWedgeOfMooreSpectra_projectiveSpace (d : ℤ) : ¬ IsWedgeOfMooreSpectra
    ⟨PointedTopCat.of (RealProjectiveSpace 4) (MooreWedge.vertex 4), d⟩ := by
  intro h
  obtain ⟨c, hc⟩ := FormalSuspension.exists_sq_ne_zero 2
    ⟨PointedTopCat.of (RealProjectiveSpace 4) (MooreWedge.vertex 4), d⟩ rfl
    (RealProjectiveSpace.exists_steenrodSq_two_ne_zero le_rfl Set.subsingleton_singleton)
  refine hc ?_
  rw [sq_two_eq_zero_of_isWedgeOfMooreSpectra (MooreWedge.isWellPointed_projectiveSpace 4) h,
    LinearMap.zero_apply]

end Published3
