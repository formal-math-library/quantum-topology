import Canon.Other.Proofs.Lemmas.QuantumGroup.IntegralBraiding.Ribbon
import Canon.Other.Proofs.Lemmas.QuantumGroup.Reductive.StandardBraiding
import Canon.Other.Proofs.QuantumGroup.RootDatum.Reductive

/-!
# Existence of standard ribbon categories of integral representations

For every reductive root datum and every braiding form, `Rep_q^fd(G)` is a ribbon category whose
braiding is the standard one, so statements about all standard braidings are not vacuous.

## Main statements

* `Canon.RepQFd.exists_braided_isStandardBraiding`
* `Canon.RepQFd.existsUnique_isStandardBraiding`: there is exactly one standard braiding.
-/

open scoped LaurentPolynomial
open CategoryTheory

noncomputable section

namespace Canon.RepQFd

universe v w

variable {I : Type w} {D : CartanDatum I} {X : Type v} [AddCommGroup X] {R : RootDatum D X}
  {d : ℕ} {b : X →ₗ[ℤ] X →ₗ[ℤ] ℤ}

/-- For a reductive root datum and a braiding form, the integral representations have a standard
braiding and a ribbon structure for it. -/
theorem exists_braided_isStandardBraiding (hR : R.IsReductive) (hb : R.IsBraidingForm d b) :
    ∃ _ : BraidedCategory (RepQFd R d),
      IsStandardBraiding (R := R) (d := d) b ∧ Nonempty (RibbonCategory (RepQFd R d)) :=
  letI := standardBraided b hR.finiteType hb
  ⟨this, isStandardBraiding_standardBraided hR.finiteType hb,
    nonempty_ribbonCategory (isStandardBraiding_standardBraided hR.finiteType hb) hR.finiteType hb⟩

/-- For a reductive root datum and a braiding form exactly one braiding of the integral
representations is standard. -/
theorem existsUnique_isStandardBraiding (hR : R.IsReductive) (hb : R.IsBraidingForm d b) :
    ∃! β : BraidedCategory (RepQFd R d),
      @IsStandardBraiding _ _ _ _ R d β b := by
  refine ⟨standardBraided b hR.finiteType hb,
    isStandardBraiding_standardBraided hR.finiteType hb, fun β hβ => ?_⟩
  have hhom : ∀ V W : RepQFd R d, (β.braiding V W).hom =
      ((standardBraided b hR.finiteType hb).braiding V W).hom := fun V W =>
    hom_ext_highest hR.finiteType hb.pos fun μ ν v hv hE w hw =>
      (@IsStandardBraiding.braiding_tmul _ _ _ _ _ _ β _ hβ V W μ ν v hv hE w hw).trans
        (@IsStandardBraiding.braiding_tmul _ _ _ _ _ _ (standardBraided b hR.finiteType hb) _
          (isStandardBraiding_standardBraided hR.finiteType hb) V W μ ν v hv hE w hw).symm
  generalize standardBraided b hR.finiteType hb = γ at hhom
  cases β
  cases γ
  congr 1
  funext V W
  exact Iso.ext (hhom V W)

end Canon.RepQFd

end
