import Canon.Lemmas.ComplementaryLemmas.Localization.LineBundle
import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.Borel

/-!
# Tests for modules over twisted differential operators on a homogeneous space
-/

noncomputable section

namespace ComplementaryLemmas.RegularFunctions

open CategoryTheory HopfAlgebra

universe u

variable {k G : Type u} [Field k] [Group G] {S : RegularFunctions k G} {B : Subgroup G}

/-- The sections of the line bundle on `G/B` of a character `ν` of `B` are a module over the twisted
differential operators that belong to the derivative of `ν`, and over no others.
Catalogue: infrastructure (the modules of rt-con-derived-intertwining-functor). -/
theorem isTwisted_lineBundle_iff_eq (ν : B →* kˣ)
    (hν : (fun b ↦ (ν b : k)) ∈ (S.restrict B).toSubalgebra)
    (χ : Module.Dual k (PointDerivation k (S.restrict B).Ring)) :
    S.isTwisted B χ (lineBundle S ν) ↔
      ∀ η, χ η = PointDerivation.toForm k (S.restrict B).Ring η ⟨_, hν⟩ :=
  (isTwisted_lineBundle_iff S ν hν).trans LinearMap.ext_iff

open Matrix.GeneralLinearGroup in
/-- For the group of upper triangular matrices in `GL(n)` the value of `ρ` at the matrix `X` is half
the sum of `X i i - X j j` over all `i < j`.
Catalogue: infrastructure (the modules of rt-con-derived-intertwining-functor). -/
theorem rho_borel {k n : Type} [Field k] [Infinite k] [Fintype n] [LinearOrder n]
    (η : PointDerivation k ((generalLinear k n).restrict (borel n k)).Ring) :
    (generalLinear k n).rho (borel n k) η = 2⁻¹ * ∑ p : n × n with p.1 < p.2,
      (borelMatrix k n η p.1 p.1 - borelMatrix k n η p.2 p.2) :=
  congrArg (2⁻¹ * ·) (trace_ad_borel η)

end ComplementaryLemmas.RegularFunctions

end
