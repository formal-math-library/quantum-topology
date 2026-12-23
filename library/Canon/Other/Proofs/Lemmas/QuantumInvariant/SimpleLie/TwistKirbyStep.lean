import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.DimensionLaurent
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.TwistComparison.CharacterSlide
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.TwistSlotStep

/-!
# One slot of the induction with a strong Kirby colour

At a root `ζ` of `v ^ (1/N)` the twist value of a central element, times the value of the curled
unknot with a strong Kirby colour `Ω`, is the sum over the colour of the twisted quantum traces.

## Main statements

* `Canon.CartanDatum.IsStrongKirbyColour.eval_twistValue`
-/

noncomputable section

open AddMonoidAlgebra Filter
open scoped LaurentPolynomial

namespace Canon.CartanDatum

open FormalQuantumGroup HabiroRing LusztigSpecialisation

variable {I : Type} [Fintype I] {D : CartanDatum I} {ζ : ℂˣ} {Ω : Colour I ℂ}

/-- **The step of the induction**: `F` is the Cartan part of a central element, `g` approximants
of it over the Habiro ring, `z` the series of `J` the twist value and that of `γ m` the quantum
trace on the module of highest weight `m`; `u` is the value of the curled unknot. -/
theorem IsStrongKirbyColour.eval_twistValue (hΩ : D.IsStrongKirbyColour ζ Ω)
    [Fintype D.weightLattice.weylGroup] (ε : ℤˣ) {u : ℂ}
    (hu : D.IsColourValue ζ (BraidGroup.σ (n := 2) 0 ^ (ε : ℤ)) (fun _ => ())
      (fun _ : Unit => Ω) u)
    {v : (HabiroRing ℤ)ˣ} (hv : (v : HabiroRing ℤ) = HabiroRing.q ℤ)
    {F : PowerSeries (MvPolynomial I ℂ)}
    (hW : ∀ w ∈ D.weightLattice.weylGroup, ∀ y : I → ℤ,
      cartanEval (fun j ↦ ((D.d j * (w y - D.weylVector) j : ℤ) : ℂ)) F =
        cartanEval (fun j ↦ ((D.d j * (y - D.weylVector) j : ℤ) : ℂ)) F)
    {g : ℕ → AddMonoidAlgebra (HabiroRing ℤ) (I →₀ ℤ)}
    (hg : ∀ M, ∀ᶠ n in atTop, g (n + 1) - g n ∈ D.rootPochhammerIdeal (v ^ 2) M)
    (hF : ∀ M, ∀ᶠ n in atTop, (PowerSeries.X : PowerSeries (MvPolynomial I ℂ)) ^ M ∣
      F - D.cartanSeries ℂ
        (mapRingHom (I →₀ ℤ) (seriesValue (constantCoeff_parameterHom_T 1)) (g n)))
    {z : PowerSeries ℂ}
    (hz : ∀ M, ∀ᶠ n in atTop, (PowerSeries.X : PowerSeries ℂ) ^ M ∣
      (Fintype.card D.weightLattice.weylGroup : PowerSeries ℂ) *
          D.twistDenominator (rootParameter ℂ) ε * z -
        D.gaussValue (rootParameter ℂ) ε (D.denominatorSquare *
          mapRingHom (I →₀ ℤ) (seriesValue (constantCoeff_parameterHom_T 1)) (g n)))
    {J : HabiroRing ℤ} (hJ : seriesValue (constantCoeff_parameterHom_T 1) J = z)
    (γ : (I → ℕ) → HabiroRing ℤ)
    (hγ : ∀ m ∈ Ω.support, seriesValue (constantCoeff_parameterHom_T 1) (γ m) =
      cartanEval (fun j ↦ ((D.d j * (m j : ℤ) : ℤ) : ℂ)) F *
        parameterHom (D.dimensionLaurent m))
    (hfin : IsOfFinOrder (D.quantumParameter ζ : ℂ)) :
    u * eval (D.quantumParameter ζ : ℂ) hfin J =
      ∑ m ∈ Ω.support, Ω m *
        ((D.rMatrixRoot ζ ^ ((ε : ℤ) * weylTwistExponent D m) : ℂˣ) : ℂ) *
          eval (D.quantumParameter ζ : ℂ) hfin (γ m) := by
  have h : D.IsFiniteType := hΩ.1.1.1.1
  have hev : Units.map ((eval (D.quantumParameter ζ : ℂ) hfin : HabiroRing ℤ →+* ℂ) :
      HabiroRing ℤ →* ℂ) v = D.quantumParameter ζ := Units.ext <| by
    rw [Units.coe_map, MonoidHom.coe_coe, hv, HabiroRing.q,
      eval_eq_aeval hfin _ le_rfl (proj_ofPolynomial _ Polynomial.X), Polynomial.aeval_X]
  refine h.eval_twistValue_eq_traceSum hv ε hW hg hF hz hJ hfin Ω.support
    (fun m ↦ Ω m * ((D.rMatrixRoot ζ ^ ((ε : ℤ) * weylTwistExponent D m) : ℂˣ) : ℂ)) u
    (fun m ↦ mapLaurent (D.dimensionLaurent m)) γ (fun l hl ↦ ?_) fun m hm ↦ ?_
  · rw [hev, hΩ.weightValue_slide ε hu hl]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [h.eval_mapLaurent_dimensionLaurent hfin]
  · rw [hγ m hm, seriesValue_mapLaurent]

end Canon.CartanDatum

end
