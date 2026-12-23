import Canon.RepresentationTheory.QuantumGroup.RootOfUnity.Representation
import Canon.RepresentationTheory.Modular.TwistedModule

noncomputable section

open CategoryTheory

universe w

namespace RootPairing.Base

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  (b : P.Base) (d : P.RootSymmetriser) {k : Type*} [Field k] (ζ : kˣ)

/-- The exponent `(r, μ) = ∑_{α ∈ S} r_α d_α ⟨μ, α^∨⟩` of
`ζ` in the shift `μ̃(K^r) = ζ^{(r, μ)} K^r`, for `K^r = ∏_{α ∈ S} K_α^{r_α}`; additive in `r`.
See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §1.4, proof, Case 2, p. 16.
Catalogue: rt-def-category-x-graded-u-p-modules. -/
def cartanExponent (μ : M) : (b.support →₀ ℤ) →+ ℤ :=
  (Finsupp.linearCombination ℤ fun α : b.support => (d.d α : ℤ) * P.coroot' α μ).toAddMonoidHom

/--
The character `χ_μ : U⁰ → k`, `K_α ↦ ζ^{d_α ⟨μ, α^∨⟩}` (`α ∈ S`), of the Laurent polynomials
`U⁰ = k[K_α^{±1} : α ∈ S]`: the scalar by which `K^r` acts on a weight space `M_μ` of a module in
`C_k`, Case 2. It is `π ∘ μ̃` (`weightCharacter_eq_comp`).
See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §2.4, Case 2, p. 21; §1.4, p. 16.
Catalogue: rt-def-category-x-graded-u-p-modules. -/
def weightCharacter (μ : M) : AddMonoidAlgebra k (b.support →₀ ℤ) →ₐ[k] k :=
  AddMonoidAlgebra.lift k k (b.support →₀ ℤ)
    (((Units.coeHom k).comp (zpowersHom kˣ ζ)).comp
      (AddMonoidHom.toMultiplicative (b.cartanExponent d μ)))

/--
The shift `μ̃ : U⁰ → U⁰` of Case 2, `K_α ↦ ζ^{d_α ⟨μ, α^∨⟩} K_α`, so that `s u = u μ̃(s)` for
`u ∈ U_μ`, `s ∈ U⁰`; on monomials `K^r ↦ χ_μ(K^r) K^r`.
See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §1.4, proof, Case 2, p. 16.
Catalogue: rt-def-category-x-graded-u-p-modules. -/
def cartanShift (μ : M) :
    AddMonoidAlgebra k (b.support →₀ ℤ) →ₐ[k] AddMonoidAlgebra k (b.support →₀ ℤ) :=
  AddMonoidAlgebra.lift k (AddMonoidAlgebra k (b.support →₀ ℤ)) (b.support →₀ ℤ)
    (((algebraMap k (AddMonoidAlgebra k (b.support →₀ ℤ))).toMonoidHom.comp
      (((Units.coeHom k).comp (zpowersHom kˣ ζ)).comp
        (AddMonoidHom.toMultiplicative (b.cartanExponent d μ)))) *
      AddMonoidAlgebra.of k (b.support →₀ ℤ))

variable {b} in
/--
The structural map `π : U⁰ → k` of `C_k` in Case 2: `π(K_α) = 1` for all `α ∈ S` (the
augmentation of the Laurent polynomials).
See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §2.4, Case 2, p. 21.
Catalogue: rt-def-category-x-graded-u-p-modules. -/
def cartanAugmentation : AddMonoidAlgebra k (b.support →₀ ℤ) →ₐ[k] k :=
  AddMonoidAlgebra.lift k k (b.support →₀ ℤ) 1

/-- `χ_μ(K^r) = ζ^{(r, μ)}`.
See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §2.4, Case 2, p. 21.
Catalogue: rt-def-category-x-graded-u-p-modules. -/
theorem weightCharacter_single (μ : M) (r : b.support →₀ ℤ) :
    b.weightCharacter d ζ μ (AddMonoidAlgebra.single r 1) =
      ((ζ ^ b.cartanExponent d μ r : kˣ) : k) := by
  simp [weightCharacter]

/-- `μ̃(K^r) = ζ^{(r, μ)} K^r`.
See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §1.4, proof, Case 2, p. 16.
Catalogue: rt-def-category-x-graded-u-p-modules. -/
theorem cartanShift_single (μ : M) (r : b.support →₀ ℤ) :
    b.cartanShift d ζ μ (AddMonoidAlgebra.single r 1) =
      ((ζ ^ b.cartanExponent d μ r : kˣ) : k) • AddMonoidAlgebra.single r 1 := by
  simp [cartanShift, Algebra.smul_def]

/-- `π(K^r) = 1`.
See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §2.4, Case 2, p. 21.
Catalogue: rt-def-category-x-graded-u-p-modules. -/
theorem cartanAugmentation_single (r : b.support →₀ ℤ) :
    (cartanAugmentation (b := b) (k := k)) (AddMonoidAlgebra.single r 1) = 1 := by
  simp [cartanAugmentation]

/--
`χ_μ = π ∘ μ̃`: the character of the printed `(D)`, `s m = m π(μ̃(s))` on `M_μ`.
See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §2.3, (D), p. 20; §2.4, Case 2, p. 21.
Catalogue: rt-def-category-x-graded-u-p-modules. -/
theorem weightCharacter_eq_comp (μ : M) :
    b.weightCharacter d ζ μ = cartanAugmentation.comp (b.cartanShift d ζ μ) := by
  refine AlgHom.ext fun x => ?_
  induction x using AddMonoidAlgebra.induction_on with
  | of r =>
    rw [AlgHom.comp_apply, AddMonoidAlgebra.of_apply, cartanShift_single, map_smul,
      cartanAugmentation_single, weightCharacter_single, smul_eq_mul, mul_one]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | smul c x hx => rw [map_smul, map_smul, hx]

/-- The category `C_k` of Case 2 (`A = k`, `π(K_α) = 1`): `X`-graded `U`-modules `M = ⊕_μ M_μ`,
finite-dimensional over `k` (2.3(A)), with `U_ν M_μ ⊆ M_{μ+ν}` (2.3(C)) and `s m = π(μ̃ s) m` for
`m ∈ M_μ`, `s ∈ U⁰` (2.3(D)), i.e. `K_α` acting on `M_μ` by `ζ^{d_α ⟨μ, α^∨⟩}`: the standing
`WeightModuleCat` at the printed `μ̃` and `π`. The algebra `U`, its grading `𝒜` and `j : U⁰ → U`
are parameters: AJS's `U = U2/I` with its `X`-grading is not in this module's imports.
See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §2.3, (A)-(D), p. 20; §2.4, Case 2, p. 21.
Catalogue: rt-def-category-x-graded-u-p-modules. -/
abbrev CaseTwoCategory {U : Type*} [Ring U] [Algebra k U] (𝒜 : M → Submodule k U)
    (j : AddMonoidAlgebra k (b.support →₀ ℤ) →ₐ[k] U) : Type _ :=
  WeightModuleCat 𝒜 j (b.cartanShift d ζ) (cartanAugmentation (b := b))

/-- The printed sentence of §2.4, Case 2: in a module of `C_k`, the monomial `K^r` acts on `M_μ`
as multiplication by `ζ^{(r, μ)}` (for `K_α`: `ζ^{d_α ⟨μ, α^∨⟩}`).
See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §2.4, Case 2, p. 21.
Catalogue: rt-def-category-x-graded-u-p-modules. -/
theorem CaseTwoCategory.smul_single {U : Type*} [Ring U] [Algebra k U] {𝒜 : M → Submodule k U}
    {j : AddMonoidAlgebra k (b.support →₀ ℤ) →ₐ[k] U} (L : b.CaseTwoCategory d ζ 𝒜 j) (μ : M)
    (m : L.carrier) (hm : m ∈ L.grading μ) (r : b.support →₀ ℤ) :
    j (AddMonoidAlgebra.single r 1) • m = ((ζ ^ b.cartanExponent d μ r : kˣ) : k) • m := by
  rw [L.weight_smul μ m hm, ← AlgHom.comp_apply, ← weightCharacter_eq_comp,
    weightCharacter_single]

end RootPairing.Base

/-- `L = ⊕_μ L_μ` satisfies the printed `(D)` of `C_k` in Case 2: `j(s) ∈ U` acts on `L_μ` through
`χ_μ = π ∘ μ̃`, i.e. each `K_α` acts on `L_μ` as multiplication by `ζ^{d_α ⟨μ, α^∨⟩}`. Unlike
`Module.IsWeightGrading`, the character is not a free datum. `j : U⁰ → U` is the map of the
Laurent polynomials `U⁰` into the acting algebra (AJS: `U⁰ ⊂ U`).
See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §2.3, (D), p. 20; §2.4, Case 2, p. 21.
Catalogue: rt-def-category-x-graded-u-p-modules. -/
def Module.IsCaseTwoWeightGrading {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} (b : P.Base) (d : P.RootSymmetriser) {k : Type*} [Field k]
    (ζ : kˣ) {U L : Type*} [Ring U] [Algebra k U] [AddCommGroup L] [Module k L] [Module U L]
    (j : AddMonoidAlgebra k (b.support →₀ ℤ) →ₐ[k] U) (grading : M → Submodule k L) : Prop :=
  ∀ μ, ∀ x ∈ grading μ, ∀ s, j s • x = b.weightCharacter d ζ μ s • x

/-- The `X`-graded `U`-modules of `GradedModuleCat 𝒜` (finitely generated over `U`, not (A)'s `A`,
`𝒜_ν M_μ ⊆ M_{μ+ν}`) on which `U⁰` acts on `M_μ` through the printed character `χ_μ = π ∘ μ̃`
of Case 2: the object property of `C_k`'s condition `(D)` with `π(K_α) = 1`.
`GradedModuleCat.weightGraded` at the printed character (`weightGraded_iff_caseTwoWeightGraded`,
for injective `j`).
See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §2.3, (C)-(D), p. 20; §2.4, Case 2, p. 21.
Catalogue: rt-def-category-x-graded-u-p-modules. -/
def GradedModuleCat.caseTwoWeightGraded {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [DecidableEq M] {P : RootPairing ι ℤ M N} (b : P.Base) (d : P.RootSymmetriser) {k : Type*}
    [Field k] (ζ : kˣ) {U : Type*} [Ring U] [Algebra k U] (𝒜 : M → Submodule k U)
    [GradedAlgebra 𝒜] (j : AddMonoidAlgebra k (b.support →₀ ℤ) →ₐ[k] U) :
    ObjectProperty (GradedModuleCat.{w} 𝒜) :=
  fun L => Module.IsCaseTwoWeightGrading b d ζ j L.grading

/-- Bridge: for injective `j`, `caseTwoWeightGraded` is `weightGraded` at `u⁰ = j(U⁰)` and the
printed character `χ_μ ∘ j⁻¹`.
See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §2.3, (D), p. 20; §2.4, Case 2, p. 21.
Catalogue: rt-def-category-x-graded-u-p-modules. -/
theorem GradedModuleCat.weightGraded_iff_caseTwoWeightGraded {ι M N : Type*} [AddCommGroup M]
    [AddCommGroup N] [DecidableEq M] {P : RootPairing ι ℤ M N} (b : P.Base)
    (d : P.RootSymmetriser) {k : Type*} [Field k] (ζ : kˣ) {U : Type*} [Ring U] [Algebra k U]
    (𝒜 : M → Submodule k U) [GradedAlgebra 𝒜] (j : AddMonoidAlgebra k (b.support →₀ ℤ) →ₐ[k] U)
    (hj : Function.Injective j) (L : GradedModuleCat.{w} 𝒜) :
    GradedModuleCat.weightGraded 𝒜 j.range
        (fun μ => (b.weightCharacter d ζ μ).comp (AlgEquiv.ofInjective j hj).symm.toAlgHom) L ↔
      GradedModuleCat.caseTwoWeightGraded b d ζ 𝒜 j L := by
  constructor
  · intro h μ x hx s
    have := h μ x hx (AlgEquiv.ofInjective j hj s)
    simpa using this
  · intro h μ x hx t
    obtain ⟨s, hs⟩ := t.2
    have ht : t = AlgEquiv.ofInjective j hj s := Subtype.ext hs.symm
    subst ht
    simpa using h μ x hx s
