/-
Lusztig's quantum Weyl group in the completion of a quantum group.
-/
import Canon.QuantumGroup.Hopf
import Canon.QuantumGroup.Verma
import Canon.QuantumGroup.RootLattice
import Canon.QuantumGroup.WeightModule
import Canon.RootSystem.Alcove
import Canon.Hopf.Representation
import Canon.Lemmas.QuantumGroup.BraidSum

/-!
# The quantum Weyl group

Let `C` be a Cartan datum, `U = Uq K q R` the quantum group of its root lattice and `V_λ` the
module `SimpleModule` of a dominant weight `λ`, the finite-dimensional simple module of type 1
with that highest weight when `C` is of finite type and `q` is not a root of unity.  An element
of the completion `Û = ∏_λ End V_λ` acts on every finite-dimensional module of type 1, and this
gives a coproduct `Û → ∏_{λ,μ} End (V_λ ⊗ V_μ)`.

Lusztig's operators `T''_{i,-1}` give elements of `Û`, the quantum Weyl group.  With `q = s⁴`, a
second element `w_i`, which is Lusztig's `T''_{i,1}` times the sign `(-1) ^ m` and
`q_i ^ (m²/4 - m)` on the vectors of weight `m` for the index `i`, is characterised by its values
on the strings of that index; for it `Δ(w_i) = (w_i ⊗ w_i) R_i` with the R-matrix `R_i` of quantum
`sl₂` carried to the index `i`.

## Main definitions

* `QuantumGroup.Uq.Completion K q C`: the completion `∏_λ End V_λ`.
* `QuantumGroup.Uq.quantumWeylT q R M i`: Lusztig's operator `T''_{i,-1}` of a module.
* `QuantumGroup.Uq.IsKirillovReshetikhinOperator s i W`: the element `W` of the completion is
  `w_i`: it has its values on the strings of the index `i` in every `V_λ`.
* `QuantumGroup.Uq.IsSlTwoRMatrix s M N i Rm`: `Rm` is the operator of `R_i` on `M ⊗ N`.
* `QuantumGroup.Uq.IsCoproduct W Y`: `Y` is the coproduct of the element `W` of the completion.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace Uq

/-- The completion `Û = ∏_λ End_K (V_λ)` of the quantum group of a Cartan datum `C`: the
families, over the dominant weights `λ`, of endomorphisms of the module `V_λ = SimpleModule` of
highest weight `λ`, with the componentwise operations.  It is, as a topological ring, the completion
of the quantum group in the weak topology of the matrix elements of all finite-dimensional modules
of type 1: `FurtherNotions.UqCompletion.exists_ringEquiv_completion`.

See more: snyder-tingley-half-twist p.4
See more: kamnitzer-tingley-crystal-commutor-r-matrix p.6
Convention: this is the product description of the completion; a weight is given by its coordinates `x i = ⟨λ, α_i^∨⟩`; the sources have finite type and generic `q`, where these modules are the finite-dimensional simple modules of type 1. -/
abbrev Completion {I : Type*} [Fintype I] (K : Type*) [Field K] (q : Kˣ) (C : CartanDatum I) :
    Type _ :=
  (x : {x : I → ℤ // C.IsDominant x}) →
    Module.End K (SimpleModule q (RootDatum.rootLattice C) (C.weight x))

section Operator

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}
variable {k : Type*} [Field k] (q : kˣ) (R : LatticeDatum C Λ)
variable (M : Type*) [AddCommGroup M] [Module k M] [Module (Uq k q R) M]
  [IsScalarTower k (Uq k q R) M]

/-- Lusztig's operator `T''_{i,-1}` on a module `M` of the quantum group, the generator `T_i` of
the quantum Weyl group: the linear map given on each weight space `M_μ` by

`v ↦ ∑ (-1)^b q_i^(a c - b) E_i^(a) F_i^(b) E_i^(c) v`,

the sum over the natural numbers `a`, `b`, `c` with `a - b + c = -⟨μ, α_i^∨⟩`, where
`⟨μ, α_i^∨⟩ = μ (root i) / d i`, `q_i = q ^ d i` and `E_i^(a)`, `F_i^(b)` are the divided powers at
`q_i`.  The integer division is exact where `M_μ ≠ 0` if `q` is not a root of unity and `E_i`, `F_i`
are locally nilpotent; otherwise the operator is zero.

It maps `M_μ` to `M_(s_i μ)`.  On a vector `v` of a weight with `⟨μ, α_i^∨⟩ = n` and `E_i v = 0` it
is `(-1)^n q_i^(-n) F_i^(n) v`.  Moreover `T_i E_i = -F_i K_i⁻¹ T_i`.  The operator for `q⁻¹` is
`T''_{i,1}`, which is `lusztigT`.

See more: kamnitzer-tingley-crystal-commutor-r-matrix p.6
See more: ckm-webs-quantum-skew p.29
See more: ckm-webs-quantum-skew p.31
Convention: p.6's `a - b + c = (μ, α_i)` is read as `-⟨μ, α_i^∨⟩`, as on p.29; the sources are over `ℂ(q)`; outside their domain it is zero unless `M` is the direct sum of its `M_μ` with `E_i`, `F_i` locally nilpotent, so at a root of unity, where `μ (root i) / d i` need not be exact; p.6's Lemma 5.6 and Theorem 5.2 print values of `T''_{i,1}`, the operator for `q⁻¹`, p.31 those of `T''_{i,-1}`. The sign is that of p.29 since `T_i` maps weight `μ` to `s_i μ`, which gives the `T''_{i,-1} = (T'_{i,1})⁻¹` that p.6 names. -/
noncomputable def quantumWeylT (i : I) : Module.End k M := by
  classical
  exact
    if h : (∀ x : M, ∃ N : ℕ, E k q R i ^ N • x = 0) ∧
        ∀ x : M, ∃ N : ℕ, F k q R i ^ N • x = 0 then
      weightwise q R M fun wt =>
        (isLinearMap_braidSum (q ^ C.d i)⁻¹ (q ^ C.d i) (exists_toEnd_pow_apply_eq_zero h.1)
          (exists_toEnd_pow_apply_eq_zero h.2) (wt (R.root i) / (C.d i : ℤ))).mk' _
    else 0

end Operator

section Normalised

variable {I : Type*} {C : CartanDatum I} {K : Type*} [Field K] (s : Kˣ)
variable (M : Type*) [AddCommGroup M] [Module K M]
  [Module (Uq K (s ^ 4) (RootDatum.rootLattice C)) M]
  [IsScalarTower K (Uq K (s ^ 4) (RootDatum.rootLattice C)) M]
variable (N : Type*) [AddCommGroup N] [Module K N]
  [Module (Uq K (s ^ 4) (RootDatum.rootLattice C)) N]
  [IsScalarTower K (Uq K (s ^ 4) (RootDatum.rootLattice C)) N]

/-- An endomorphism `Rm` of `M ⊗ N`, for two modules of the quantum group at `q = s⁴` that are
spanned by their weight vectors of integral weight, is the operator of the R-matrix `R_i` of
quantum `sl₂` carried to the index `i`.  In finite dimension it is the only one with
`Rm Δ(a) = Δᵒᵖ(a) Rm` for `a = E_i, F_i, K_i` and the standard values on the vectors killed by
`E_i`: `isSlTwoRMatrix_iff_coproduct`.  In general it is the composite `Q ∘ Θ` of

* the operator `Θ = ∑_n q_i^(n(n-1)/2) (q_i - q_i⁻¹)^n ([n]_(q_i)!)⁻¹ • E_i^n ⊗ F_i^n`, whose
  partial sums at each vector are eventually equal to its value, so that at each vector it is a
  finite sum, and
* the map `Q` that multiplies `u ⊗ u'`, for `u` of weight `μ` and `u'` of weight `ν`, by
  `q_i^(⟨μ, α_i^∨⟩ ⟨ν, α_i^∨⟩ / 2)`, that is by `s^(2 d_i ⟨μ, α_i^∨⟩ ⟨ν, α_i^∨⟩)`.

There is at most one such endomorphism, and there is one as soon as the modules are so spanned,
`E_i` is locally nilpotent on `M` and `q` is not a root of unity.

See more: snyder-tingley-half-twist p.4
Convention: the sources have finite-dimensional modules of type 1 and `s` no root of unity, where the sum is finite and `Q` is determined; modules not spanned by such weight vectors, or a series infinite at some vector, have no operator, and a vanishing `[n]!` has inverse `0`. -/
def IsSlTwoRMatrix (i : I) (Rm : Module.End K (M ⊗[K] N)) : Prop :=
  (⨆ x : I → ℤ, weightSpace (s ^ 4) (RootDatum.rootLattice C) M (C.weight x)) = ⊤ ∧
  (⨆ y : I → ℤ, weightSpace (s ^ 4) (RootDatum.rootLattice C) N (C.weight y)) = ⊤ ∧
  ∃ Q Θ : Module.End K (M ⊗[K] N),
    (∀ x y : I → ℤ, ∀ u ∈ weightSpace (s ^ 4) (RootDatum.rootLattice C) M (C.weight x),
      ∀ u' ∈ weightSpace (s ^ 4) (RootDatum.rootLattice C) N (C.weight y),
        Q (u ⊗ₜ[K] u') = ((s ^ (2 * (C.d i : ℤ) * x i * y i) : Kˣ) : K) • (u ⊗ₜ[K] u')) ∧
    (∀ t : M ⊗[K] N, ∃ L : ℕ, ∀ l : ℕ, L ≤ l → Θ t = ∑ n ∈ Finset.range l,
      ((((s ^ 4) ^ C.d i) ^ (n.choose 2) : Kˣ) *
          ((((s ^ 4) ^ C.d i : Kˣ) : K) - (((s ^ 4) ^ C.d i)⁻¹ : Kˣ)) ^ n *
          (qFactorial ((s ^ 4) ^ C.d i) n)⁻¹ : K) •
        TensorProduct.map (Algebra.lsmul K K M (E K (s ^ 4) (RootDatum.rootLattice C) i ^ n))
          (Algebra.lsmul K K N (F K (s ^ 4) (RootDatum.rootLattice C) i ^ n)) t) ∧
    Rm = Q ∘ₗ Θ

end Normalised

section Coproduct

variable {I : Type*} [Fintype I] {C : CartanDatum I} {K : Type*} [Field K] {q : Kˣ}

/-- An element `W` of the completion at `q = s⁴` is Kirillov–Reshetikhin's quantum Weyl group
element `w_i` of the index `i`: on each component `V_λ`, for every vector `v` of a weight `μ` with
`E_i v = 0`, with `n = ⟨μ, α_i^∨⟩` a natural number, and every `a ≤ n`,

`W (F_i^(a) v) = (-1)^a q_i^a (q_i^(1/4))^(n²) F_i^(n-a) v`,

where `q_i^(1/4)` is `s^(d_i)` and the divided powers are at `q_i = q ^ d i`.  For finite type and
`s` not a root of unity exactly one element has these values
(`isKirillovReshetikhinOperator_existsUnique`); on the vectors of weight `m` for the index `i` it is
`(-1)^m q_i^(m²/4 - m) T''_{i,1}`.  Thus `w_i = q_i^(H_i²/4) (T''_{i,-1})⁻¹`: it is the only element
with `w_i (T''_{i,-1} v) = q_i^(m²/4) v` on these vectors
(`isKirillovReshetikhinOperator_iff_apply_quantumWeylT`).  It satisfies `w_i E_i = -q_i⁻¹ F_i w_i`
and `w_i F_i = -q_i E_i w_i`, and its square is the scalar `(-1)^n q_i^(n (n + 2) / 2)` on a string
of highest weight `n`.

See more: Kirillov–Reshetikhin, q-Weyl group and a multiplicative formula for universal R-matrices, Comm. Math. Phys. 134 (1990), the elements `w_i`
Convention: normalised as `w_i = q_i^(H_i²/4) (T''_{i,-1})⁻¹`: `(-1)^a q_i^(a + n²/4)` on `F_i^(a) v`, a power that varies along a string (the symmetrical `n/2 + n²/4` is `w_i q_i^(H_i/2)`); not Lusztig's `T_i`. Finite type, `s` not a root of unity; elsewhere it may be non-unique. -/
def IsKirillovReshetikhinOperator (s : Kˣ) (i : I) (W : Completion K (s ^ 4) C) : Prop :=
  ∀ z : {x : I → ℤ // C.IsDominant x}, ∀ x : I → ℤ,
    ∀ v ∈ weightSpace (s ^ 4) (RootDatum.rootLattice C)
        (SimpleModule (s ^ 4) (RootDatum.rootLattice C) (C.weight z)) (C.weight x),
      E K (s ^ 4) (RootDatum.rootLattice C) i • v = 0 →
        ∀ n : ℕ, x i = n → ∀ a : ℕ, a ≤ n →
          W z (dividedPowerB ((s ^ 4) ^ C.d i) (F K (s ^ 4) (RootDatum.rootLattice C) i) a • v) =
            ((-1) ^ a * (((((s ^ 4) ^ C.d i) ^ a * (s ^ C.d i) ^ n ^ 2) : Kˣ) : K)) •
              dividedPowerB ((s ^ 4) ^ C.d i) (F K (s ^ 4) (RootDatum.rootLattice C) i) (n - a) • v

/-- A family `Y` of endomorphisms of the tensor products `V_λ ⊗ V_μ` is the coproduct `Δ(W)` of an
element `W` of the completion: on every `V_λ ⊗ V_μ` it acts as `W` acts on this module of the
quantum group.  That is, every homomorphism of modules `φ : V_ν → V_λ ⊗ V_μ` intertwines `W` and
`Y`, and the images of these homomorphisms span `V_λ ⊗ V_μ`.  This is the extension of the coproduct
to the completion by continuity for the weak topology:
`QuantumWeylGroupSanity.isCoproduct_iff_continuous`.

See more: snyder-tingley-half-twist p.4
Convention: the coproduct of the completion extends the action of its elements to direct sums of the `V_ν`; finite-dimensional modules of type 1 are such sums for finite type and generic `q`, and then `Y` is determined by `W`. -/
def IsCoproduct (W : Completion K q C)
    (Y : ∀ x y : {x : I → ℤ // C.IsDominant x},
      Module.End K (SimpleModule q (RootDatum.rootLattice C) (C.weight x) ⊗[K]
        SimpleModule q (RootDatum.rootLattice C) (C.weight y))) : Prop :=
  ∀ x y : {x : I → ℤ // C.IsDominant x},
    (∀ (z : {x : I → ℤ // C.IsDominant x})
        (φ : SimpleModule q (RootDatum.rootLattice C) (C.weight z) →ₗ[K]
          SimpleModule q (RootDatum.rootLattice C) (C.weight x) ⊗[K]
            SimpleModule q (RootDatum.rootLattice C) (C.weight y)),
      Hopf.IsRepHom (Algebra.lsmul K K _)
          (Hopf.tensorRep (A := Uq K q (RootDatum.rootLattice C))
            (Algebra.lsmul K K _) (Algebra.lsmul K K _)) φ →
        Y x y ∘ₗ φ = φ ∘ₗ W z) ∧
    Submodule.span K {u | ∃ (z : {x : I → ℤ // C.IsDominant x})
        (φ : SimpleModule q (RootDatum.rootLattice C) (C.weight z) →ₗ[K]
          SimpleModule q (RootDatum.rootLattice C) (C.weight x) ⊗[K]
            SimpleModule q (RootDatum.rootLattice C) (C.weight y)),
      Hopf.IsRepHom (Algebra.lsmul K K _)
          (Hopf.tensorRep (A := Uq K q (RootDatum.rootLattice C))
            (Algebra.lsmul K K _) (Algebra.lsmul K K _)) φ ∧
        ∃ v, φ v = u} = ⊤

end Coproduct

end Uq

end QuantumGroup
