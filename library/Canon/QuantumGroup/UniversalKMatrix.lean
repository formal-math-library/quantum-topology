/-
Universal K-matrices of coideal subalgebras of a quantum group.
-/
import Canon.QuantumGroup.OIntBraiding
import Canon.QuantumGroup.DiagramTwist
import Canon.RingTheory.Bialgebra.RightCoideal

/-!
# Universal K-matrices

## Main definitions

* `QuantumGroup.OIntRep.flipTwo`: `X ↦ X₂₁`.
* `QuantumGroup.OIntRep.twistTwo`: `X ↦ X^φ = (φ ⊗ id) X`.
* `Supplements.braidingHom`: the braiding of `O_int`, as a homomorphism of representations.
* `QuantumGroup.OIntRep.IsUniversalKMatrix`: a `φ`-universal K-matrix.
* `QuantumGroup.OIntRep.tensorPower`: the tensor powers of an object of `O_int`.
* `QuantumGroup.OIntRep.cylinderGenerator`: the operators of the generators of the braid
  group of type B on a tensor power.
-/

universe u

open scoped TensorProduct

namespace QuantumGroup.OIntRep

section Flip

/-- `X₂₁`: the conjugate of a family of operators on tensor products by the flip of the two
factors, with value `flip ∘ X_(N,M) ∘ flip` at `(M, N)`.

See more: balagovic-kolb-universal-k-matrix p.18
See more: balagovic-kolb-universal-k-matrix p.17
Convention: the modules may be indexed by any type and need no further structure; the source's family is that of the objects of `O_int`. -/
noncomputable def flipTwo {R : Type*} [CommSemiring R] {ι : Type*} {V : ι → Type*}
    [∀ i, AddCommMonoid (V i)] [∀ i, Module R (V i)]
    (X : ∀ M N, Module.End R (V M ⊗[R] V N)) :
    ∀ M N, Module.End R (V M ⊗[R] V N) :=
  fun M N => (TensorProduct.comm R (V N) (V M)).toLinearMap ∘ₗ X N M ∘ₗ
    (TensorProduct.comm R (V M) (V N)).toLinearMap

end Flip

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type u} [Field k]
  [Fact C.IsFiniteType]

section Families

variable {q : kˣ} [Fact (∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)]

/-- `X^φ = (φ ⊗ id) X` for an automorphism `φ` of the Hopf algebra `U_q(𝔤)`: the value at
`(M, N)` is that of `X` at `(M^φ, N)`.

See more: balagovic-kolb-universal-k-matrix p.22
Convention: `X` consists of endomorphisms of `M ⊗ N`; the source applies this rule to the braiding `M ⊗ N → N ⊗ M`, which is the exchange after `R = R^U₂₁`, and the braiding so twisted is the exchange after `R^φ`. -/
noncomputable def twistTwo
    (φ : Uq k q (RootDatum.rootLattice C) ≃ₐc[k] Uq k q (RootDatum.rootLattice C))
    (X : ∀ M N : OIntRep C q, Module.End k (M.V ⊗[k] N.V)) :
    ∀ M N : OIntRep C q, Module.End k (M.V ⊗[k] N.V) :=
  fun M N => X (M.twist φ) N

/-- The tensor powers of an object of `O_int`: `M^{⊗ 0}` is the trivial representation and
`M^{⊗ (n + 1)} = M ⊗ M^{⊗ n}`, so that the trailing factor of a power is the ground field.

See more: standard textbooks
See more: balagovic-kolb-universal-k-matrix p.14
See more: balagovic-kolb-universal-k-matrix p.45
Convention: `q` is any non-root of unity; as throughout `O_int` here, `𝔤` is of finite type, the case the source assumes for the universal K-matrix (p.45), where `O_int` is the finite-dimensional type 1 representations; powers are bracketed to the right and end in the ground field. -/
noncomputable def tensorPower (M : OIntRep C q) : ℕ → OIntRep C q
  | 0 => unit
  | n + 1 => M.tensor (M.tensorPower n)

end Families

variable {s : kˣ} [Fact (∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)]

variable [CharZero k]

/-- The braiding `c_{M,N} : M ⊗ N → N ⊗ M` is a homomorphism of representations. -/
theorem _root_.Supplements.isRepHom_braiding (M N : OIntRep C (s ^ C.index)) :
    Hopf.IsRepHom (tensorRho M.ρ N.ρ) (tensorRho N.ρ M.ρ) (braiding M N) := by
  intro u
  refine LinearMap.ext fun t => ?_
  have h := LinearMap.congr_fun ((isUniversalRMatrix_universalRMatrix C s).2.1 N M u)
    (TensorProduct.comm k M.V N.V t)
  simp only [braiding, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.comm_comm] at h ⊢
  exact h.symm

/-- The braiding `c_{M,N} : M ⊗ N → N ⊗ M` of `O_int`, as a homomorphism of representations. -/
noncomputable def _root_.Supplements.braidingHom (M N : OIntRep C (s ^ C.index)) :
    {c : M.V ⊗[k] N.V →ₗ[k] N.V ⊗[k] M.V //
      Hopf.IsRepHom (tensorRho M.ρ N.ρ) (tensorRho N.ρ M.ρ) c} :=
  ⟨braiding M N, Supplements.isRepHom_braiding M N⟩

/-- Its underlying linear map is the braiding. -/
@[simp]
theorem _root_.Supplements.braidingHom_val (M N : OIntRep C (s ^ C.index)) :
    (Supplements.braidingHom M N).1 = braiding M N :=
  rfl

open Supplements in
/-- An element `K` of the completion `𝒰` is a **`φ`-universal K-matrix** for a right coideal
subalgebra `B` of `U`, where `φ` is an automorphism of the Hopf algebra `U`, when `K` is
invertible,

* `K b = φ(b) K` in `𝒰` for every `b` in `B`;
* `Δ K = (K ⊗ 1) c^φ (K ⊗ 1) c` in `𝒰⁽²⁾`, for the braiding `c` of `O_int` and
  `c^φ_{M,N} = c_{M^φ,N}`: the operator of `K` on `M ⊗ N` is
  `(K_M ⊗ 1) c_{N^φ,M} (K_N ⊗ 1) c_{M,N}`.

The braiding is `R^U ∘ flip` for `universalRMatrix`, so without the flips the second condition is
`Δ K = (K ⊗ 1) (1 ⊗ φ)(R^U) (1 ⊗ K) R^U₂₁`.  For `φ` the identity `K` is a universal K-matrix,
which commutes with `B`.

See more: balagovic-kolb-universal-k-matrix p.22
See more: balagovic-kolb-universal-k-matrix p.21
See more: balagovic-kolb-universal-k-matrix p.17
See more: balagovic-kolb-universal-k-matrix p.45
Convention: `Δ` is that of `tensor` and `universalRMatrix`, `Δ E_i = E_i ⊗ 1 + K_i ⊗ E_i`, also for the right coideal `B`; the opposite `Δ` on `U` serves `φ` alone and has the same automorphisms. -/
def IsUniversalKMatrix
    (φ : Uq k (s ^ C.index) (RootDatum.rootLattice C) ≃ₐc[k]
      Uq k (s ^ C.index) (RootDatum.rootLattice C))
    (B : Subalgebra k (Uq k (s ^ C.index) (RootDatum.rootLattice C)))
    (K : completion C (s ^ C.index)) : Prop :=
  IsUnit K ∧
    (∀ b ∈ B, K * ofUq C (s ^ C.index) b = ofUq C (s ^ C.index) (φ b) * K) ∧
    (∀ M N : OIntRep C (s ^ C.index),
      (comul C (s ^ C.index) K).1 M N =
        (K.1 M).rTensor N.V ∘ₗ (braidingHom (N.twist φ) M).1 ∘ₗ (K.1 N).rTensor M.V ∘ₗ
          (braidingHom M N).1) ∧
    @Bialgebra.IsRightCoideal k _ _ _ (Uq.bialgebraCop k (s ^ C.index) (RootDatum.rootLattice C)) B

/-- The operators of the standard generators `σ_0, …, σ_(n-1)` of the braid group of type `B_n` on
the `n`-th tensor power of `M`, given by an element `K` of `𝒰`: `σ_0 ↦ K_M ⊗ id` and
`σ_i ↦ id^{⊗ (i-1)} ⊗ c_{M,M} ⊗ id` for the braiding `c` of `O_int`.

See more: balagovic-kolb-universal-k-matrix p.19
See more: balagovic-kolb-universal-k-matrix p.8 -/
noncomputable def cylinderGenerator
    (K : completion C (s ^ C.index)) (M : OIntRep C (s ^ C.index)) :
    ∀ n : ℕ, Fin n → Module.End k (M.tensorPower n).V
  | _ + 1, ⟨0, _⟩ => (K.1 M).rTensor _
  | n + 2, ⟨1, _⟩ =>
    ((TensorProduct.assoc k M.V M.V (M.tensorPower n).V).toLinearMap ∘ₗ
      (braiding M M).rTensor (M.tensorPower n).V ∘ₗ
        (TensorProduct.assoc k M.V M.V (M.tensorPower n).V).symm.toLinearMap :
      Module.End k (M.V ⊗[k] (M.V ⊗[k] (M.tensorPower n).V)))
  | n + 1, ⟨i + 2, h⟩ =>
    (cylinderGenerator K M n ⟨i + 1, by omega⟩).lTensor M.V

end QuantumGroup.OIntRep
