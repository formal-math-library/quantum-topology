import Canon.Skein.RingTheory
import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.Algebra.Algebra.Tower
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Submodule
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Algebra.NoZeroSMulDivisors.Defs
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.RingTheory.Artinian.Defs
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.Nilpotent.Defs
import Mathlib.Data.Complex.Basic

open scoped TensorProduct

namespace Canon.Skein

universe u

/-- [FKL unicity, Lemma 2.1 (Artin–Tate lemma)] Suppose `C ⊆ Z(R)` is a Noetherian subring,
`R` is a finitely generated module over `Z(R)`, and `R` is an affine `C`-algebra. Then `Z(R)`
is also an affine `C`-algebra. -/
theorem isAffineAlgebra_center_of_isNoetherianRing_of_finite
    {C R : Type u} [CommRing C] [Ring R] [Algebra C R]
    [Algebra C (Subring.center R)] [IsScalarTower C (Subring.center R) R]
    [IsNoetherianRing C] [Module.Finite (Subring.center R) R]
    (hR : IsAffineAlgebra C R) :
    IsAffineAlgebra C (Subring.center R) := sorry

/-- [FKL unicity, weak Nullstellensatz, p. 6, eq. (2.5)] Suppose `k` is algebraically closed and
`Z(R)` is an affine `k`-algebra with no nilpotents. Then `η : Hom_{k-Alg}(Z(R), k) →
MaxSpec(Z(R))`, `η(φ) = ker φ`, is a bijection onto the maximal ideals of `Z(R)`.

(The further claim that `MaxSpec(Z(R))` thereby carries the structure of an affine algebraic set
with coordinate ring `Z(R)`, and the resulting topology on `Hom_{k-Alg}(Z(R), k)`, use the
algebraic-geometry vocabulary catalogued separately and are not restated here.) -/
theorem ker_bijOn_isMaximal_of_isAffineAlgebra_center
    {k R : Type u} [Field k] [IsAlgClosed k] [Ring R] [Algebra k (Subring.center R)]
    (hR : IsAffineAlgebra k (Subring.center R))
    (hred : ∀ x : Subring.center R, IsNilpotent x → x = 0) :
    Set.BijOn (fun φ : Subring.center R →ₐ[k] k => RingHom.ker φ.toRingHom)
      Set.univ {I : Ideal (Subring.center R) | I.IsMaximal} := sorry

/-- [FKL unicity, Lemma 4.5] Let `B` be a `C`-algebra graded by an abelian monoid `I`,
`B = ⊕ᵢ Bᵢ`, with `Bᵢ Bⱼ ⊆ B_{i+j}`. Then the centre `Z(B)` respects the grading:
`Z(B) = ⊕ᵢ (Z(B) ∩ Bᵢ)`. -/
theorem respectsGrading_center
    {C B I : Type u} [CommRing C] [Ring B] [Algebra C B]
    [AddCommMonoid I] [DecidableEq I] (𝒜 : I → Submodule C B) [GradedAlgebra 𝒜] :
    (Subalgebra.center C B).toSubmodule.IsHomogeneous 𝒜 := sorry

/-- [Bullock–Przytycki Lemma 1.2] Let `R` be a Noetherian commutative ring, `u : R`, and
`π : R → R ⧸ (u)` the quotient map. If `S` is a torsion-free `R`-module and the family
`{1 ⊗ vᵢ}` is linearly independent in `(R ⧸ (u)) ⊗[R] S` over `R ⧸ (u)`, then `{vᵢ}` is linearly
independent in `S`.

(Stated with the tensor factors in the order `(R ⧸ (u)) ⊗[R] S` rather than the source's
`S ⊗_R R/(u)`, so that the `R ⧸ (u)`-module structure needed to state linear independence of the
image family is the one Mathlib already supplies; the two are related by the swap isomorphism of
the tensor product.) -/
theorem linearIndependent_of_linearIndependent_tensor_quotient
    {R S ι : Type u} [CommRing R] [IsNoetherianRing R] (u : R)
    [AddCommGroup S] [Module R S] [NoZeroSMulDivisors R S] (v : ι → S)
    (h : LinearIndependent (R ⧸ Ideal.span {u})
      (fun i => (1 : R ⧸ Ideal.span {u}) ⊗ₜ[R] (v i))) :
    LinearIndependent R v := sorry

/-- [Bullock–Characters, p. 17, prose, with a citation to another source] In a
Noetherian ring, every ideal contains some power of its radical. -/
theorem radical_pow_le_of_isNoetherianRing
    {R : Type u} [CommRing R] [IsNoetherianRing R] (I : Ideal R) :
    ∃ n : ℕ, I.radical ^ n ≤ I := sorry

/-- [Przytycki–Sikora, p. 31, prose, Maschke's theorem as cited] If `G` is a finite group then
the group algebra `ℂG` is a semisimple algebra. -/
theorem isSemisimpleRing_monoidAlgebra_complex_of_finite
    {G : Type u} [Group G] [Finite G] :
    IsSemisimpleRing (MonoidAlgebra ℂ G) := sorry

/-- [Przytycki–Sikora, p. 31, prose, Wedderburn–Artin theory as cited, part (a)] A homomorphic
image of a semisimple Artinian algebra is again semisimple and Artinian. -/
theorem isSemisimpleRing_and_isArtinianRing_of_surjective
    {A B : Type u} [Ring A] [Ring B] [IsSemisimpleRing A] [IsArtinianRing A]
    (f : A →+* B) (hf : Function.Surjective f) :
    IsSemisimpleRing B ∧ IsArtinianRing B := sorry

/-- [Przytycki–Sikora, p. 31, prose, Wedderburn–Artin theory as cited, part (b)] A semisimple
Artinian `ℂ`-algebra `A` is isomorphic to a finite product of matrix algebras
`M_{n₁}(ℂ) × ⋯ × M_{n_k}(ℂ)`; in particular its centre is isomorphic to `ℂ^k` and has no nonzero
nilpotent elements.

(The hypothesis `FiniteDimensional ℂ A` is not stated by the source but is needed for the
matrix-block factors to be finite matrices over `ℂ` itself rather than over larger division
rings; in every application in the source, `A` is a quotient of a finite-dimensional group
algebra `ℂG`, so the hypothesis holds automatically there.) -/
theorem exists_piMatrix_algEquiv_and_center_of_isSemisimpleRing
    {A : Type u} [Ring A] [Algebra ℂ A] [IsSemisimpleRing A] [IsArtinianRing A]
    [FiniteDimensional ℂ A] :
    ∃ (n : ℕ) (d : Fin n → ℕ), (∀ i, NeZero (d i)) ∧
      Nonempty (A ≃ₐ[ℂ] Π i, Matrix (Fin (d i)) (Fin (d i)) ℂ) ∧
      Nonempty (Subalgebra.center ℂ A ≃+* (Fin n → ℂ)) ∧
      ∀ x : Subalgebra.center ℂ A, IsNilpotent x → x = 0 := sorry

end Canon.Skein
