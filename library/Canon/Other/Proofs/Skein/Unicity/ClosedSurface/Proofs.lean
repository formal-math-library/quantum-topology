import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.Existence
import Canon.Other.Proofs.Lemmas.Skein.ClosedSurfaceBase.AzumayaClause
import Canon.Other.Proofs.Lemmas.Skein.ClosedSurfaceBase.CentralMap
import Canon.Other.Proofs.Lemmas.Skein.ClosedSurfaceBase.Commutative
import Canon.Other.Proofs.Lemmas.Skein.ClosedSurfaceBase.Identifications
import Canon.Other.Proofs.Lemmas.Skein.ClosedSurfaceBase.Parameters
import Canon.Other.Proofs.Lemmas.Skein.ClosedSurfaceBase.RegularPoints
import Canon.Other.Proofs.Lemmas.Skein.ClosedSurfaceBase.TwistLifts
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.FreeAlgebra
import Canon.Other.Proofs.Algebra.AzumayaLocus
import Canon.Other.Proofs.CharacterVariety.Basic
import Canon.Other.Proofs.Skein.ChebyshevFrobenius
import Canon.Other.Proofs.Manifold.Oriented
import Canon.Other.Proofs.Skein.TraceHom
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.Spectrum.Maximal.Topology

/-!
# The skein algebra of a closed surface over its character variety: proofs

For a closed surface there are no peripheral skeins, so the centre theorem identifies the centre
with the image of the Chebyshev–Frobenius map; the Azumaya locus over the character variety is
then open, dense and, at an odd root of unity, contains every regular point.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

open CharacterVariety

variable (S : ClosedOrientedManifold 2) [ConnectedSpace S.carrier]

/-- For a connected closed oriented surface and `ζ` of order not divisible by `4` the
Chebyshev–Frobenius map, read on the character variety, is an isomorphism onto the centre, and the
Azumaya locus over this base is open, dense and nonempty.

Route: the source cites Bonahon–Wong for the central subalgebra and Frohman, Kania-Bartoszynska
and Lê for the rest. The identifications are `SkeinAlgebra.exists_algEquiv_isTraceHom_neg_one`
at `-1` and, from it, `ClosedOrientedManifold.exists_algEquiv_isSpinTraceHom` at `1` for each spin
structure. The map exists by
`SkeinAlgebra.exists_isChebyshevThreading`, is injective by
`IsFiniteTypeSurface.injective_of_isChebyshevThreading` and is onto the centre by
`SkeinAlgebra.center_eq_adjoin_of_isFiniteTypeSurface`, the centre theorem (departures as at
`center_skeinAlgebra_eq_proved`), and `range_eq_center_of_compactSpace`, there being no peripheral
loops. Openness and density are the
unicity theorem for prime affine algebras finite over their centre
(`exists_central_isOpen_dense_azumayaLocus`), with `IsFiniteTypeSurface.isDomain_skeinAlgebra`,
`Skein.BandModel.finiteType_of_rules` and `IsFiniteTypeSurface.moduleFinite_center`. -/
theorem skeinAlgebra_center_equiv_and_isOpen_dense_azumayaLocus_proved
    (x : S.carrier) (ζ : ℂˣ) (hζ : IsOfFinOrder ζ) (h4 : ¬4 ∣ orderOf ζ) :
    let B := coordinateRing (FundamentalGroup S.carrier x)
    let N := orderOf (ζ ^ 4)
    let K := SkeinAlgebra S.orientation ℂ (ζ ^ (N ^ 2))
    (ζ ^ (N ^ 2) = 1 ∨ ζ ^ (N ^ 2) = -1) ∧ (∀ a b : K, a * b = b * a) ∧
      (∃ e : K ≃ₐ[ℂ] B, SkeinAlgebra.IsTraceHom x e.toAlgHom) ∧
      (ζ ^ (N ^ 2) = 1 → ∀ (v₀ : NonzeroTangent (𝓡 2) S.carrier) (σ : SpinStructure v₀),
        ∃ e : K ≃ₐ[ℂ] B, SkeinAlgebra.IsSpinTraceHom x σ e.toAlgHom) ∧
      (∃ Ch : K →ₐ[ℂ] SkeinAlgebra S.orientation ℂ ζ, IsChebyshevFrobenius Ch) ∧
      ∀ e : K ≃ₐ[ℂ] B, (SkeinAlgebra.IsTraceHom x e.toAlgHom ∨
          ∃ (v₀ : NonzeroTangent (𝓡 2) S.carrier) (σ : SpinStructure v₀),
            SkeinAlgebra.IsSpinTraceHom x σ e.toAlgHom) →
        ∀ Ch : K →ₐ[ℂ] SkeinAlgebra S.orientation ℂ ζ, IsChebyshevFrobenius Ch →
        let f : B →ₐ[ℂ] SkeinAlgebra S.orientation ℂ ζ := Ch.comp e.symm.toAlgHom
        Function.Injective f ∧ f.range = Subalgebra.center ℂ (SkeinAlgebra S.orientation ℂ ζ) ∧
          ∃ hc : ∀ (b : B) (a : SkeinAlgebra S.orientation ℂ ζ), f b * a = a * f b,
            letI : Algebra B (SkeinAlgebra S.orientation ℂ ζ) := f.toRingHom.toAlgebra' hc
            IsOpen (azumayaLocus B (SkeinAlgebra S.orientation ℂ ζ)) ∧
              Dense (azumayaLocus B (SkeinAlgebra S.orientation ℂ ζ)) ∧
              (azumayaLocus B (SkeinAlgebra S.orientation ℂ ζ)).Nonempty := by
  intro B N K
  have hε : ζ ^ (N ^ 2) = 1 ∨ ζ ^ (N ^ 2) = -1 := pow_sq_orderOf_pow_four_eq_or hζ h4
  obtain ⟨_, _, _⟩ := S.isAffineAlmostAzumaya_skeinAlgebra hζ
  refine ⟨hε, SkeinAlgebra.mul_comm_of_eq_one_or_neg_one finrank_euclideanSpace_fin hε,
    S.exists_algEquiv_isTraceHom x hε,
    fun h _ σ => S.exists_algEquiv_isSpinTraceHom x h σ,
    (SkeinAlgebra.exists_isChebyshevThreading S.orientation hζ).imp fun _ hCh => ⟨hζ, rfl, hCh⟩,
    fun e _ Ch hCh => ?_⟩
  intro f
  obtain ⟨hinj, hrange⟩ := S.injective_and_range_eq_center hζ h4 rfl rfl hCh.2.2
  have hfinj : Function.Injective f := hinj.comp e.symm.injective
  have hfrange : f.range = Subalgebra.center ℂ (SkeinAlgebra S.orientation ℂ ζ) :=
    hrange ▸ SetLike.coe_injective (Function.Surjective.range_comp e.symm.surjective Ch)
  exact ⟨hfinj, hfrange, exists_central_isOpen_dense_azumayaLocus f hfinj hfrange⟩

/-- For a connected closed oriented surface and `ζ` of odd order `ℓ > 2` the skein algebra is
Azumaya at every regular point of the character variety.

Route: as in the source for the centre (its Theorem 4.11, here
`ClosedOrientedManifold.injective_and_range_eq_center`),
freeness over the parameter (its Theorem 4.8, `SkeinAlgebra.free`) and the use of derivations that
lift and span at each regular point (its Theorem 3.15, `mem_azumayaLocus_of_lifts`). Departures:
in genus at least two the derivations are those of twists along curves
(`SkeinAlgebra.exists_twist_derivation`), which span at irreducible characters, among them every
regular point (`CharacterVariety.exists_isIrreducible_of_isRegularLocalRing`), in place of
symplectic leaves and of the comparison of Poisson brackets through quantum traces (its
Propositions 4.7 and 4.13); the sphere and the torus are `exists_lifts_of_genus_zero` and
`exists_lifts_of_genus_one`. -/
theorem regular_mem_azumayaLocus_skeinAlgebra_proved (x : S.carrier) (ℓ : ℕ)
    (hℓ : Odd ℓ) (hℓ2 : 2 < ℓ) (ζ : ℂˣ) (hζ : orderOf ζ = ℓ) :
    let B := coordinateRing (FundamentalGroup S.carrier x)
    let K := SkeinAlgebra S.orientation ℂ (1 : ℂˣ)
    (∃ e : K ≃ₐ[ℂ] B, SkeinAlgebra.IsTraceHom x e.toAlgHom) ∧
      (∃ Ch : K →ₐ[ℂ] SkeinAlgebra S.orientation ℂ ζ, IsChebyshevFrobenius Ch) ∧
      ∀ e : K ≃ₐ[ℂ] B, SkeinAlgebra.IsTraceHom x e.toAlgHom →
        ∀ Ch : K →ₐ[ℂ] SkeinAlgebra S.orientation ℂ ζ, IsChebyshevFrobenius Ch →
          let f : B →ₐ[ℂ] SkeinAlgebra S.orientation ℂ ζ := Ch.comp e.symm.toAlgHom
          ∃ hc : ∀ (b : B) (a : SkeinAlgebra S.orientation ℂ ζ), f b * a = a * f b,
            letI : Algebra B (SkeinAlgebra S.orientation ℂ ζ) := f.toRingHom.toAlgebra' hc
            ∀ m : MaximalSpectrum B, IsRegularLocalRing (Localization.AtPrime m.asIdeal) →
              m ∈ azumayaLocus B (SkeinAlgebra S.orientation ℂ ζ) := by
  intro B K
  have hfin : IsOfFinOrder ζ := orderOf_pos_iff.1 (by omega)
  have h4 : ¬4 ∣ orderOf ζ := fun ⟨c, hc⟩ => by obtain ⟨k, hk⟩ := hℓ; omega
  obtain ⟨hN, hε⟩ := orderOf_pow_four_eq_and_pow_sq hℓ hζ
  refine ⟨S.exists_algEquiv_isTraceHom x (.inl rfl), ?_, fun e he Ch hCh' => ?_⟩
  · have h := SkeinAlgebra.exists_isChebyshevThreading S.orientation hfin
    rw [hN, hε] at h
    exact h.imp fun _ hCh => ⟨hfin, by rw [hN, hε], by rwa [hN]⟩
  intro f
  obtain ⟨_, _, _⟩ := S.isAffineAlmostAzumaya_skeinAlgebra hfin
  have : SecondCountableTopology S.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) S.carrier
  have := SkeinAlgebra.free S.orientation (DualNumber ℂ) (SkeinAlgebra.dualUnit ζ)
    finrank_euclideanSpace_fin
  have hCh : IsChebyshevThreading ℓ Ch := hN ▸ hCh'.2.2
  obtain ⟨hinj, hrange⟩ := S.injective_and_range_eq_center hfin h4 hN hε hCh
  have hfinj : Function.Injective f := hinj.comp e.symm.injective
  have hfrange : f.range = Subalgebra.center ℂ (SkeinAlgebra S.orientation ℂ ζ) :=
    hrange ▸ SetLike.coe_injective (Function.Surjective.range_comp e.symm.surjective Ch)
  obtain ⟨hc, -⟩ := exists_central_isOpen_dense_azumayaLocus f hfinj hfrange
  refine ⟨hc, fun m hm => ?_⟩
  obtain ⟨n, δ, D, y, hs, hmul, hym, hy⟩ :=
    exists_lifts_of_regular S x hℓ hζ e he Ch hCh hinj hrange m hm
  exact (mem_azumayaLocus_of_lifts f hfinj hfrange m δ D hs hmul y hym hy).2

end Canon
