import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Canon.RepresentationTheory.Modular.SignFunction.Sanity

namespace SignFunctionSanity
open RootPairing

/-- Case 1: where `k` has characteristic `p`, `p(k) = p`, the characteristic of `k`.
Agrees with the source where `char k = p > 0` (Case 1; the source also takes `k` algebraically
closed, which `p(k)` does not read); where `char k = 0` (no Case of the source) the Lean gives `0`.
See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §16.1, unnumbered, p. 213.
Catalogue: rt-def-parameter-p. -/
theorem parameter_charP_eq {k : Type*} [Field k] (p : ℕ) [CharP k p] :
    (ModularCase.charP : ModularCase k).parameter = p :=
  ringChar.eq k p

/-- Give-back (Case 2), both ways: `p(k) = ℓ` exactly when the chosen `ζ` is a primitive `ℓ`-th
root of unity, so `p(k)` is the multiplicative order of `ζ`.
See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §16.1, unnumbered, p. 213.
Catalogue: rt-def-parameter-p. -/
theorem parameter_rootOfUnity_eq_iff {k : Type*} [Field k] (ζ : kˣ) (ℓ : ℕ) :
    (ModularCase.rootOfUnity ζ).parameter = ℓ ↔ IsPrimitiveRoot ζ ℓ :=
  IsPrimitiveRoot.iff_orderOf.symm

/-- In Case 2 the unit `ζ` of the case is a primitive `p(k)`-th root of unity, for every `ζ`
(A.12's first sentence with `p = p(k)` of §16.1); at `p(k) = 0` this is Mathlib's reading of a
primitive `0`-th root, a unit of infinite order, which §16.1's `p(k) > h` excludes.
See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, A.12, p. 281.
Catalogue: rt-def-root-unity-sign-functions-c-z-their-three-weight-versions. -/
theorem zeta_rootOfUnity_isPrimitiveRoot {k : Type*} [Field k] (ζ : kˣ) :
    IsPrimitiveRoot (ModularCase.rootOfUnity ζ).zeta (ModularCase.rootOfUnity ζ).parameter :=
  IsPrimitiveRoot.orderOf ζ

/-- Both ways: in Case 2 the unit `ζ` of the case is a root of unity exactly when `p(k) > 0`; the
source's regime `p(k) > h` lies inside.
See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, A.12, p. 281.
Catalogue: rt-def-root-unity-sign-functions-c-z-their-three-weight-versions. -/
theorem zeta_rootOfUnity_pow_eq_one_iff {k : Type*} [Field k] (ζ : kˣ) :
    (∃ n, 0 < n ∧ (ModularCase.rootOfUnity ζ).zeta ^ n = 1) ↔
      0 < (ModularCase.rootOfUnity ζ).parameter := by
  show (∃ n, 0 < n ∧ ζ ^ n = 1) ↔ 0 < orderOf ζ
  exact (orderOf_pos_iff.trans isOfFinOrder_iff_pow_eq_one).symm

/-- Probe off the regime: over `ℚ` with `ζ = 2` the unit of the case is no root of unity (and
`p(k) = 0`), where the source, which takes `ζ` a primitive `p`-th root of unity, has no Case.
See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, A.12, p. 281.
Catalogue: rt-def-root-unity-sign-functions-c-z-their-three-weight-versions. -/
theorem rat_zeta_rootOfUnity_two_not_root :
    ¬ ∃ n, 0 < n ∧
      (ModularCase.rootOfUnity (Units.mk0 (2 : ℚ) two_ne_zero)).zeta ^ n = 1 := by
  intro h
  have hp := (zeta_rootOfUnity_pow_eq_one_iff _).1 h
  rw [rat_parameter_rootOfUnity_two] at hp
  exact lt_irrefl 0 hp

/-- `C_α(λ) = ζ^{d_α ⟨λ, α^∨⟩ α(λ)}` with the indicator `α(λ)` of A.1(1) written out (`1` if
`⟨λ, α^∨⟩ < 0`, else `0`), for the form with a free `dα`.
See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, A.1(1), p. 276; A.12, p. 281.
Catalogue: rt-def-root-unity-sign-functions-c-z-their-three-weight-versions. -/
theorem zetaSign_eq_indicator {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (P : RootPairing ι ℤ M N) {G : Type*} [CommGroup G] (ζ : G) (dα : ι → ℤ) (α : ι) (l : M) :
    P.zetaSign ζ dα α l =
      ζ ^ (dα α * (P.coroot' α l * if P.coroot' α l < 0 then 1 else 0)) := by
  rw [zetaSign, min_coroot'_eq_mul_indicator]

/-- `C_α(λ) = ζ^{d_α ⟨λ, α^∨⟩ α(λ)}` with the indicator `α(λ)` of A.1(1) written out (`1` if
`⟨λ, α^∨⟩ < 0`, else `0`), for every `d_α` that the binder admits.
See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, A.1(1), p. 276; A.12, p. 281.
Catalogue: rt-def-root-unity-sign-functions-c-z-their-three-weight-versions. -/
theorem zetaSignSymmetrised_eq_indicator {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (P : RootPairing ι ℤ M N) {G : Type*} [CommGroup G] (ζ : G) (dα : ι → ℤ)
    (hd : P.IsSymmetriser dα) (α : ι) (l : M) :
    P.zetaSignSymmetrised ζ dα hd α l =
      ζ ^ (dα α * (P.coroot' α l * if P.coroot' α l < 0 then 1 else 0)) := by
  rw [zetaSignSymmetrised, zetaSign_eq_indicator]

/-- `Z_α(λ) = (-1)^{⟨λ, α^∨⟩ α(λ)}` with the indicator `α(λ)` of A.1(1) written out (`1` if
`⟨λ, α^∨⟩ < 0`, else `0`).
See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, A.1(1), p. 276; A.12, p. 281.
Catalogue: rt-def-root-unity-sign-functions-c-z-their-three-weight-versions. -/
theorem paritySign_eq_indicator {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (P : RootPairing ι ℤ M N) (α : ι) (l : M) :
    P.paritySign α l = (-1 : ℤˣ) ^ (P.coroot' α l * if P.coroot' α l < 0 then 1 else 0) := by
  rw [paritySign, min_coroot'_eq_mul_indicator]

open scoped Classical in
/-- `e(ν, β, y)` with the indicators `γ(ν)`, `γ(s_β ν)` of A.1(1) written out in the exponent
`⟨ν, γ^∨⟩ γ(ν) - ⟨s_β ν, γ^∨⟩ γ(s_β ν)`.
See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, A.1(1), p. 276; B.5, p. 286.
Catalogue: rt-def-sign-v-power-functions-e-v. -/
theorem reflectionSign_eq_indicator {ι M N : Type*} [Fintype ι] [AddCommGroup M]
    [AddCommGroup N] {P : RootPairing ι ℤ M N} (b : P.Base) (ν : M) (β : ι) (y : P.weylGroup) :
    b.reflectionSign ν β y =
      ∏ γ ∈ Finset.univ.filter (fun γ => b.IsPos γ ∧ ¬ b.IsPos (P.weylGroupToPerm y⁻¹ γ)),
        (-1 : ℤˣ) ^ (P.coroot' γ ν * (if P.coroot' γ ν < 0 then 1 else 0) -
          P.coroot' γ (P.reflection β ν) *
            (if P.coroot' γ (P.reflection β ν) < 0 then 1 else 0)) := by
  simp only [Base.reflectionSign, min_coroot'_eq_mul_indicator]

open scoped Classical in
/-- `v(ν, β, y)` (the form with a free `dα`) with the indicators `γ(ν)`, `γ(s_β ν)` of A.1(1)
written out in the exponent `d_γ (⟨ν, γ^∨⟩ γ(ν) - ⟨s_β ν, γ^∨⟩ γ(s_β ν))`.
See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, A.1(1), p. 276; B.5, p. 285.
Catalogue: rt-def-sign-v-power-functions-e-v. -/
theorem reflectionVPower_eq_indicator {ι M N : Type*} [Fintype ι] [AddCommGroup M]
    [AddCommGroup N] {P : RootPairing ι ℤ M N} (b : P.Base) {G : Type*} [CommGroup G] (v : G)
    (dα : ι → ℤ) (ν : M) (β : ι) (y : P.weylGroup) :
    b.reflectionVPower v dα ν β y =
      ∏ γ ∈ Finset.univ.filter (fun γ => b.IsPos γ ∧ ¬ b.IsPos (P.weylGroupToPerm y⁻¹ γ)),
        v ^ (dα γ * (P.coroot' γ ν * (if P.coroot' γ ν < 0 then 1 else 0) -
          P.coroot' γ (P.reflection β ν) *
            (if P.coroot' γ (P.reflection β ν) < 0 then 1 else 0))) := by
  simp only [Base.reflectionVPower, min_coroot'_eq_mul_indicator]

end SignFunctionSanity
