/-
The Azumaya locus of the skein algebra of a closed surface over the smooth points of the character
variety.
-/
import Canon.Skein.AzumayaLocus.Statements
import Canon.Bridge.Proofs.Surface.ClosedModel
import Canon.Lemmas.CharacterVariety.ComponentTransport
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.Links.Proofs.RingTheory.AlmostAzumaya
import Canon.Lemmas.Skein.FiniteGeneration.ModelTransfer
import Canon.Skein.AzumayaLocus.Proofs.CentreLifts
import Canon.Skein.AzumayaLocus.Proofs.Lifts
import Canon.Skein.AzumayaLocus.Proofs.Threading

/-!
# The Azumaya locus over the smooth points of the character variety

Every smooth point of the character variety of a closed surface lies in the Azumaya locus of the
skein algebra at a root of unity of odd order greater than `2`.

## Main result

* `Skein.SkeinAlgebra.smoothLocus_subset_azumayaLocus_proved`
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein

-- The manifold structure of `ℝ` in the statement is the additive one, which is therefore preferred.
attribute [local instance 1100] ContMDiffAdd.toIsManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]

/-- **The skein algebra is Azumaya over the smooth locus of the character variety.**  Let `S` be
a closed oriented surface and `ℓ > 2` the odd order of `ζ`.  The skein algebra at `1` is the ring
of characters, a Chebyshev–Frobenius homomorphism exists, its image is central, and every smooth
point of the character variety is carried into the Azumaya locus of the skein algebra at `ζ`.

Route: the identification at `1` (its Theorem 4.9), the map `Ch` (its Theorem 4.10) and the centre
(its Theorem 4.11) are proved for the skein algebra of curves with vector fields in `S × (0, 1)`
(`Canon.ClosedOrientedManifold.exists_chebyshev_with_lifts`), where freeness over the parameter (its
Theorem 4.8), used for the dual numbers, is `Canon.SkeinAlgebra.free`, and carried to that of bands
in `S × ℝ` by the isomorphism `Skein.OtherBridge.skeinAlgebraEquiv`, which respects threading
(`Skein.OtherBridge.isChebyshevFrobenius_of_isThreading`). That the algebra is generically Azumaya
(Theorem 2 of Frohman, Kania-Bartoszyńska and Lê) rests on
`Canon.ClosedOrientedManifold.isAffineAlmostAzumaya_skeinAlgebra`. The Poisson order (its
Proposition 3.22 and Lemma 3.23) is `Canon.SkeinAlgebra.exists_traceDerivation`, for the commutators
with threaded curves over the dual numbers, and the step from it to the Azumaya locus (its Theorem
3.15) is `Unicity.exists_mem_azumayaLocus_of_smoothLocus`. Departures: these derivations, twists
along curves, lift and span at every regular point (`Canon.exists_lifts_of_regular`), in place of
symplectic leaves and the comparison of Poisson brackets (its Propositions 4.7 and 4.13, with Lemma
4.12); of 4.7 remains that a regular point is an irreducible character in genus at least two
(`Canon.CharacterVariety.exists_isIrreducible_of_isRegularLocalRing`), and genus zero and one are
treated apart, as there (`Canon.exists_lifts_of_two_le_genus`). -/
theorem SkeinAlgebra.smoothLocus_subset_azumayaLocus_proved (o : Manifold.Orientation I S) {g : ℕ}
    (hS : Surface.IsOfType S g 0 0) (x₀ : S) {ℓ : ℕ} (hℓ : Odd ℓ) (h2 : 2 < ℓ) (ζ : ℂˣ)
    (hζ : orderOf ζ = ℓ) :
    Nonempty (SkeinModule (thickenedOrientation o) ℂ 1 ≃ₐ[ℂ]
      CharacterVariety.characterCoordinateRing (FundamentalGroup S x₀)) ∧
    (∃ Ch : SkeinModule (thickenedOrientation o) ℂ 1 →ₐ[ℂ]
        SkeinModule (thickenedOrientation o) ℂ ζ,
      IsChebyshevFrobenius ℓ Ch.toLinearMap) ∧
    ∀ (ψ : SkeinModule (thickenedOrientation o) ℂ 1 ≃ₐ[ℂ]
        CharacterVariety.characterCoordinateRing (FundamentalGroup S x₀))
      (Ch : SkeinModule (thickenedOrientation o) ℂ 1 →ₐ[ℂ]
        SkeinModule (thickenedOrientation o) ℂ ζ),
      IsChebyshevFrobenius ℓ Ch.toLinearMap →
      ∃ h : ∀ x, Ch x ∈ Subalgebra.center ℂ (SkeinModule (thickenedOrientation o) ℂ ζ),
        ∀ n : MaximalSpectrum (CharacterVariety.characterCoordinateRing (FundamentalGroup S x₀)),
          n.toPrimeSpectrum ∈
              Algebra.smoothLocus ℂ
                (CharacterVariety.characterCoordinateRing (FundamentalGroup S x₀)) →
            ∃ m ∈ Algebra.azumayaLocus ℂ (SkeinModule (thickenedOrientation o) ℂ ζ),
              m.asIdeal = Ideal.map ((Ch.codRestrict _ h).comp ψ.symm.toAlgHom) n.asIdeal := by
  have := hS.boundarylessManifold I
  have := hS.connectedSpace
  have := hS.compactSpace
  -- a copy of the surface, and the isomorphism of the skein algebras
  obtain ⟨T, Ψ, hΨ⟩ := o.exists_closedOrientedManifold_other (hS.finrank_eq_two I)
  let oT := Manifold.Orientation.ofOther T.orientation
  have : ConnectedSpace T.carrier := Ψ.surjective.connectedSpace Ψ.continuous
  have : SecondCountableTopology T.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) T.carrier
  let Θ (A : ℂˣ) : Canon.SkeinAlgebra T.orientation ℂ A ≃ₐ[ℂ] SkeinAlgebra o ℂ A :=
    (OtherBridge.skeinAlgebraEquiv ℂ A oT finrank_euclideanSpace_fin).trans
      (SkeinAlgebra.mapAlgEquiv Ψ hΨ).symm
  obtain ⟨e, Ch', hT, hinj', hrange', hl⟩ := T.exists_chebyshev_with_lifts (Ψ x₀) hℓ h2 hζ
  let Ch₀ : SkeinAlgebra o ℂ 1 →ₐ[ℂ] SkeinAlgebra o ℂ ζ := (Θ 1).arrowCongr (Θ ζ) Ch'
  have hCh₀ : IsChebyshevFrobenius ℓ Ch₀.toLinearMap :=
    (OtherBridge.isChebyshevFrobenius_of_isThreading oT finrank_euclideanSpace_fin
      hT).arrowCongr_mapAlgEquiv Ψ hΨ
  have hinj : Function.Injective Ch₀ := (Θ ζ).injective.comp (hinj'.comp (Θ 1).symm.injective)
  have hrange : Ch₀.range = Subalgebra.center ℂ (SkeinAlgebra o ℂ ζ) :=
    Unicity.range_arrowCongr_eq_center (Θ 1) (Θ ζ) hrange'
  have hA : IsAffineAlmostAzumaya ℂ (SkeinAlgebra o ℂ ζ) :=
    Unicity.isAffineAlmostAzumaya_of_algEquiv
      ((Published.Links.AlmostAzumaya.isAffineAlmostAzumaya_iff _ _).1
        (T.isAffineAlmostAzumaya_skeinAlgebra (orderOf_pos_iff.1 (by omega)))) (Θ ζ)
  obtain ⟨θ⟩ := CharacterVariety.nonempty_algEquiv_characterCoordinateRing
    (MulEquiv.ofBijective _ (FundamentalGroup.map_homeomorph_bijective Ψ.toHomeomorph x₀)).symm
  refine ⟨⟨(Θ 1).symm.trans (e.trans θ)⟩, ⟨Ch₀, hCh₀⟩, fun ψ Ch hCh => ?_⟩
  obtain rfl : Ch = Ch₀ := AlgHom.toLinearMap_injective (SkeinModule.hom_ext _ ℂ 1 fun L => by
    obtain ⟨n, b, hb, hL⟩ := L.exists_bands
    rw [hCh n b L hb hL, hCh₀ n b L hb hL])
  obtain ⟨h, hh⟩ := Unicity.exists_mem_azumayaLocus_of_smoothLocus hA
    (Ch₀.comp ψ.symm.toAlgHom) (hinj.comp ψ.symm.injective)
    (hrange ▸ SetLike.coe_injective (ψ.symm.surjective.range_comp Ch₀))
    (Ch'.comp e.symm.toAlgHom) (hinj'.comp e.symm.injective)
    (hrange' ▸ SetLike.coe_injective (e.symm.surjective.range_comp Ch')) (Θ ζ).symm hl
  have hmem : ∀ a, Ch₀ a ∈ Subalgebra.center ℂ (SkeinModule (thickenedOrientation o) ℂ ζ) :=
    fun a => by simpa using h (ψ a)
  exact ⟨hmem, hh⟩

end Skein
