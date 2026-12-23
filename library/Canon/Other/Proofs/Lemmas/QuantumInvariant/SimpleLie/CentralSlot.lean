import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.CentralWeight.GaussSeries
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.CentralWeight.Invariance
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.CentralWeight.MixedExpansion
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.TwistKirbyStep

/-!
# One slot for a central element of the completed core

A central element in one leg of the completed core with the mixed form has approximants over the
Habiro ring and a Cartan part invariant under the Weyl group. So if its twist value is given by
the Gauss functional of the Cartan part and its quantum traces by the values of that part, the
step of the induction holds for it at a root of unity with a strong Kirby colour.

## Main results

* `Canon.CartanDatum.IsStrongKirbyColour.eval_twistValue_of_mem_mixedCompletion`
-/

noncomputable section

open AddMonoidAlgebra Filter
open scoped LaurentPolynomial
open LaurentPolynomial (T)

namespace Canon.CartanDatum

open FormalQuantumGroup HabiroRing LusztigSpecialisation

variable {I : Type} [Fintype I] {D : CartanDatum I} {ζ : ℂˣ} {Ω : Colour I ℂ}

/-- The Gauss functional of the product with `Δ` is the limit on the approximants. -/
theorem forall_eventually_dvd_sub_gaussValue_of_gaussSeries {ε : ℤˣ}
    {F : PowerSeries (MvPolynomial I ℂ)} {g : ℕ → AddMonoidAlgebra (PowerSeries ℂ) (I →₀ ℤ)}
    (hF : ∀ M, ∀ᶠ n in atTop,
      (PowerSeries.X : PowerSeries (MvPolynomial I ℂ)) ^ M ∣ F - D.cartanSeries ℂ (g n))
    {z : PowerSeries ℂ}
    (hz : z = D.gaussSeries ε (D.cartanSeries ℂ D.denominatorSquare * F)) (M : ℕ) :
    ∀ᶠ n in atTop, (PowerSeries.X : PowerSeries ℂ) ^ M ∣
      z - D.gaussValue (rootParameter ℂ) ε (D.denominatorSquare * g n) := by
  refine (hF M).mono fun n hn ↦ ?_
  have h : D.gaussSeries ε (D.cartanSeries ℂ D.denominatorSquare * F) =
      D.gaussSeries ε (D.cartanSeries ℂ D.denominatorSquare * (F - D.cartanSeries ℂ (g n))) +
        D.gaussValue (rootParameter ℂ) ε (D.denominatorSquare * g n) := by
    rw [← gaussSeries_cartanSeries, ← gaussSeries_add, map_mul, ← mul_add, sub_add_cancel]
  rw [hz, h, add_sub_cancel_right]
  exact X_pow_dvd_gaussSeries ε (hn.mul_left _)

/-- **The step for a central element**: `c` are its coefficients in the rescaled monomials, `z`
its twist value and the series of the `γ m` its quantum traces. -/
theorem IsStrongKirbyColour.eval_twistValue_of_mem_mixedCompletion [DecidableEq I]
    (hΩ : D.IsStrongKirbyColour ζ Ω) [Fintype D.weightLattice.weylGroup] (ε : ℤˣ) {u : ℂ}
    (hu : D.IsColourValue ζ (BraidGroup.σ (n := 2) 0 ^ (ε : ℤ)) (fun _ => ())
      (fun _ : Unit => Ω) u)
    {d : I → ℂˣ} {w : List I} (h : IsStandardData D d w)
    {c : (Fin 1 → PBWIndex w) → PowerSeries ℂ}
    (hc : IsAdicNull (PowerSeries.X : PowerSeries ℂ) c) {y : RootPower D.a d 1}
    (hyc : HasAdicSum (PowerSeries.X : PowerSeries ℂ)
      (fun J ↦ c J • coreTensorBasis D d w h J) y)
    (hcen : ∀ x, Commute y x) {U : AddSubgroup (RootPower D.a d 1)}
    (hU : ∀ a : PBWIndex w →₀ ℤ[T;T⁻¹],
      (a.sum fun J r ↦ parameterHom r • rootLeg D.a d (0 : Fin 1) (evenMonomial D d w J)) ∈ U →
        ∀ κ, pbwScale D ((0, κ, 0) : PBWIndex w) ∣ a (0, κ, 0))
    {wt : PBWIndex w → I →₀ ℤ}
    (hy : y ∈ mixedCompletion (braidedCore (evenMonomial D d w) wt (pbwScaleRoot D) 1) U)
    {z : PowerSeries ℂ}
    (hz : (Fintype.card D.weightLattice.weylGroup : PowerSeries ℂ) *
        D.twistDenominator (rootParameter ℂ) ε * z =
      D.gaussSeries ε (D.cartanSeries ℂ D.denominatorSquare * cartanPart fun J ↦ c fun _ ↦ J))
    {J : HabiroRing ℤ} (hJ : seriesValue (constantCoeff_parameterHom_T 1) J = z)
    (γ : (I → ℕ) → HabiroRing ℤ)
    (hγ : ∀ m ∈ Ω.support, seriesValue (constantCoeff_parameterHom_T 1) (γ m) =
      cartanEval (fun j ↦ ((D.d j * (m j : ℤ) : ℤ) : ℂ)) (cartanPart fun J ↦ c fun _ ↦ J) *
        parameterHom (D.dimensionLaurent m))
    (hfin : IsOfFinOrder (D.quantumParameter ζ : ℂ)) :
    u * eval (D.quantumParameter ζ : ℂ) hfin J =
      ∑ m ∈ Ω.support, Ω m *
        ((D.rMatrixRoot ζ ^ ((ε : ℤ) * weylTwistExponent D m) : ℂˣ) : ℂ) *
          eval (D.quantumParameter ζ : ℂ) hfin (γ m) := by
  obtain ⟨v, hv⟩ : ∃ v : (HabiroRing ℤ)ˣ, (v : HabiroRing ℤ) = HabiroRing.q ℤ :=
    ⟨(IsUnit.of_mul_eq_one _ (exists_q_mul_eq_one (R := ℤ)).choose_spec).unit, rfl⟩
  obtain ⟨g, hg, hgF, -⟩ := exists_approximant_of_mem_mixedCompletion h hv hU hc hyc hy
  exact hΩ.eval_twistValue ε hu hv
    (fun g' hg' m ↦ cartanEval_weylGroup h hc hyc hcen hg' m) hg hgF
    (forall_eventually_dvd_sub_gaussValue_of_gaussSeries hgF hz) hJ γ hγ hfin

end Canon.CartanDatum

end
