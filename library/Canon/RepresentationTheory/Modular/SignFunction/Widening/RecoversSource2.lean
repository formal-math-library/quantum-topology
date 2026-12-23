import Canon.RepresentationTheory.Modular.SignFunction.Sanity

namespace SignFunctionSanity
open RootPairing

open scoped Classical in
/-- B.5(2) with A.1(1): for every root datum with a base, every `d` that the binder
admits and every `v`, `v(ν, β, y)` is the printed product of `v^{d_γ (⟨ν, γ^∨⟩ γ(ν) -
⟨s_β ν, γ^∨⟩ γ(s_β ν))}` over `γ > 0, y⁻¹γ < 0`, with `γ(ν)` the indicator of `⟨ν, γ^∨⟩ < 0`.
See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, B.5, p. 285.
Catalogue: rt-def-sign-v-power-functions-e-v. -/
theorem reflectionVPowerSymmetrised_eq_indicator {ι M N : Type*} [Fintype ι] [AddCommGroup M]
    [AddCommGroup N] {P : RootPairing ι ℤ M N} (b : P.Base) {G : Type*} [CommGroup G] (v : G)
    (d : ι → ℤ) (hd : P.IsSymmetriser d) (ν : M) (β : ι) (y : P.weylGroup) :
    b.reflectionVPowerSymmetrised v d hd ν β y =
      ∏ γ ∈ Finset.univ.filter (fun γ => b.IsPos γ ∧ ¬ b.IsPos (P.weylGroupToPerm y⁻¹ γ)),
        v ^ (d γ * (P.coroot' γ ν * (if P.coroot' γ ν < 0 then 1 else 0) -
          P.coroot' γ (P.reflection β ν) *
            (if P.coroot' γ (P.reflection β ν) < 0 then 1 else 0))) := by
  rw [Base.reflectionVPowerSymmetrised, Base.reflectionVPower]
  refine Finset.prod_congr rfl fun γ _ => ?_
  rw [← min_coroot'_eq_mul_indicator, ← min_coroot'_eq_mul_indicator]

end SignFunctionSanity
