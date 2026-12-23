/-
The SO(3) quantum representations at prime level are irreducible: proof.
-/
import Canon.Bridge.Proofs.BHMV.SplittingExistence
import Canon.Bridge.Proofs.BHMV.SplittingFinite
import Canon.Bridge.Proofs.Surface.DehnLickorish.Generation
import Canon.Lemmas.WRT.SO3Representation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.QuantumRep.Transport
import Canon.WRT.LarsenWang.Proofs.ColouredCurves
import Canon.WRT.LarsenWang.Statements

/-!
# Irreducibility of the SO(3) quantum representations: proof

## Main results

* `WRT.irreducible_so3QuantumRepresentation_proved`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff
open Skein

namespace WRT

-- The further imports offer second instances for the smooth line; keep those of the statements.
attribute [local instance 10000] ContMDiffAdd.toIsManifold chartedSpaceSelf

/-- **The theory at order `2r`:** the space is finite-dimensional, the quantum representation
exists, and it is irreducible. -/
private theorem finite_and_exists_and_eq_bot_or_eq_top {r : ℕ} (hr : r.Prime) (h5 : 5 ≤ r) {g : ℕ}
    (hg : 2 ≤ g) {A : ℂˣ} (hA : IsPrimitiveRoot (A : ℂ) (2 * r))
    {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] (Sg : Surface.ClosedOriented S g)
    (s : HeegaardSplitting Sg.orientation g) :
    Module.Finite ℂ (BHMVSpace s ℂ A) ∧ (∃ ρ, IsSO3Representation s r A ρ) ∧
      ∀ W : Submodule ℂ (BHMVSpace s ℂ A),
        (∀ (f : Surface.diffeoGroup Sg.orientation (∅ : Set S)) T,
          CarriesColouredCurves s A f T → W.map T.toLinearMap = W) → W = ⊥ ∨ W = ⊤ := by
  have : CompactSpace S := Sg.isOfType.compactSpace
  have hA' : IsPrimitiveRoot A (2 * r) := IsPrimitiveRoot.coe_units_iff.1 hA
  obtain ⟨m, rfl⟩ : ∃ m, r = 2 * m + 1 := hr.odd_of_ne_two (by omega)
  have hm : 1 ≤ m := by omega
  obtain ⟨ρ, hρ, hsurj⟩ := s.exists_surjective_algHom_skeinOperator (by omega) hA
  obtain ⟨c, hc, htw⟩ := Sg.exists_humphriesSystem (by omega)
  have hsm : ∀ i ∈ Surface.humphriesIndices g, Surface.IsSmoothLoop (𝓡 2) (c i) := fun i hi => by
    obtain ⟨φ, hφ⟩ := htw i hi
    obtain ⟨e, he, -, -, -, hcore, -⟩ :=
      Surface.exists_band_of_isDehnTwist hφ isOpen_univ (subset_univ _)
    rw [← hcore]
    exact isSmoothLoop_range_curve (he.parallel 0)
  classical
  let τ : ℕ → Surface.Mod Sg.orientation (∅ : Set S) := fun i =>
    if hi : i ∈ Surface.humphriesIndices g then (htw i hi).choose else 1
  have hτ : ∀ i ∈ Surface.humphriesIndices g,
      Surface.IsDehnTwist Sg.orientation ∅ (c i) (τ i) := fun i hi => by
    simp only [τ, dif_pos hi]
    exact (htw i hi).choose_spec
  have htop := adjoin_humphriesSystem_eq_top (R := ℂ) (by omega) Sg
    (HeegaardSplitting.isUnit_sq_sub_inv_sq hm hA) hc hsm
  have hcar := carriesColouredCurves_iff_intertwines s hρ hm hA
  obtain ⟨R, hR⟩ := exists_monoidHom_mk_eq_iff_intertwines s hρ hsurj
    (s.exists_implementer hρ hm hA hc hsm htop hτ
      (Surface.DehnLickorish.closure_twists_eq_top Sg (by omega) hc hτ))
  refine ⟨s.finite_bhmvSpace (by omega) hA, ⟨R, odd_two_mul_add_one m, by omega, ?_, fun f T => ?_⟩,
    fun W hW => s.eq_bot_or_eq_top_of_implementers hρ hm hA hc hsm htop hτ hsurj hr W
      fun f T hT => hW f T ((hcar f T).2 hT)⟩
  · exact hA'.pow (by omega) rfl
  · exact (hR f T).trans (hcar f T).symm

/-- **Irreducibility of the SO(3) quantum representations at prime level**; proved.

Route: the source takes half of the cases from Roberts' theorem for `SU(2)` by a tensor
decomposition of Blanchet, Habegger, Masbaum and Vogel, and the others by Roberts' argument.  Here
his argument serves for all, with skeins of the thickened surface, and no decomposition is needed.
One of `A` and `-A` has order `2r`, and the spaces at `A` and `-A` are isomorphic so that the
operators of the curves with even colours correspond
(`WRT.exists_linearEquiv_carriesColouredCurves_neg`).  At order `2r` with `r` odd the operator of a
curve is killed by `S_(r-1)` and `T_r + 2`
(`WRT.HeegaardSplitting.aeval_skeinOperator_curveClass_eq_zero`), so an automorphism that carries
coloured curves carries the operators of all links (`WRT.carriesColouredCurves_iff_intertwines`).
The twist about a curve acts by the twist values as a polynomial in it
(`WRT.HeegaardSplitting.exists_twist_implementer_eq`), and twists generate the mapping class group
(`Surface.DehnLickorish.closure_twists_eq_top`).  The curves of a Humphries system generate the
skein algebra (`Skein.adjoin_humphriesSystem_eq_top`), whose operators are all endomorphisms
(`WRT.HeegaardSplitting.exists_surjective_algHom_skeinOperator`), so the automorphisms of a mapping
class are one up to scalars (`WRT.exists_monoidHom_mk_eq_iff_intertwines`).  For prime `r` the twist
values are distinct, so the operators of the curves are polynomials in the twists
(`WRT.HeegaardSplitting.exists_twist_implementer`), and an invariant subspace is invariant under
all endomorphisms. -/
theorem irreducible_so3QuantumRepresentation_proved {r : ℕ} (hr : r.Prime) (h5 : 5 ≤ r) {g : ℕ}
    (hg : 2 ≤ g) {A : ℂˣ} (hA : IsPrimitiveRoot (A ^ 2) r)
    {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] (Sg : Surface.ClosedOriented S g) :
    Nonempty (HeegaardSplitting Sg.orientation g) ∧
    ∀ s : HeegaardSplitting Sg.orientation g,
      Module.Finite ℂ (BHMVSpace s ℂ A) ∧
      (∃! ρ, IsSO3Representation s r A ρ) ∧
      ∀ ρ, IsSO3Representation s r A ρ → ∀ W : Submodule ℂ (BHMVSpace s ℂ A),
        (∀ φ (T : BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A), QuotientGroup.mk T = ρ φ →
          W.map T.toLinearMap = W) →
          W = ⊥ ∨ W = ⊤ := by
  have : CompactSpace S := Sg.isOfType.compactSpace
  refine ⟨?_, fun s => ?_⟩
  · obtain ⟨T, Φ, hΦ, hT⟩ := Sg.exists_model_other
    obtain ⟨e, he⟩ :=
      Canon.QuantumRep.exists_diffeomorph_standardSurface_of_isSurfaceOfType T.orientation hT
    refine HeegaardSplitting.nonempty_of_diffeomorph_standardSurface Sg.orientation (Φ.trans e) ?_
    refine he.comp ?_ (e.mdifferentiable (by simp)) (Φ.mdifferentiable (by simp))
    rw [← Manifold.Orientation.toOther_ofOther T.orientation]
    exact (Manifold.Orientation.preserves_toOther_iff _ _ _).2 hΦ
  suffices h : Module.Finite ℂ (BHMVSpace s ℂ A) ∧ (∃ ρ, IsSO3Representation s r A ρ) ∧
      ∀ W : Submodule ℂ (BHMVSpace s ℂ A),
        (∀ (f : Surface.diffeoGroup Sg.orientation (∅ : Set S)) T,
          CarriesColouredCurves s A f T → W.map T.toLinearMap = W) → W = ⊥ ∨ W = ⊤ from
    ⟨h.1, h.2.1.imp fun ρ hρ => ⟨hρ, fun _ h' => h'.eq hρ⟩,
      fun ρ hρ W hW => h.2.2 W fun f T hT => hW _ T ((hρ.2.2.2 f T).2 hT)⟩
  rcases isPrimitiveRoot_or_neg (hr.odd_of_ne_two (by omega)) (IsPrimitiveRoot.coe_units_iff.2 hA)
    with h | h
  · exact finite_and_exists_and_eq_bot_or_eq_top hr h5 hg h Sg s
  -- the theory at `A` is that at `-A`
  · obtain ⟨B, rfl⟩ : ∃ B, A = -B := ⟨-A, (neg_neg A).symm⟩
    obtain ⟨hfin, ⟨ρ, hρ⟩, hirr⟩ :=
      finite_and_exists_and_eq_bot_or_eq_top hr h5 hg (A := B) (by simpa using h) Sg s
    obtain ⟨σ, -, hσ⟩ := exists_linearEquiv_carriesColouredCurves_neg s B
    refine ⟨Module.Finite.equiv σ, hρ.exists_neg, fun W hW => ?_⟩
    have h := hirr (Submodule.orderIsoMapComap σ.symm W) fun f T hT => by
      refine Eq.trans ?_ (congrArg (Submodule.map σ.symm.toLinearMap) (hW f _ ((hσ f T).2 hT)))
      refine (Submodule.map_comp _ _ W).symm.trans (Eq.trans ?_ (Submodule.map_comp _ _ W))
      exact congrArg (W.map ·) (LinearMap.ext fun v => (σ.symm_apply_apply _).symm)
    rwa [map_eq_bot_iff, map_eq_top_iff] at h

end WRT

end
