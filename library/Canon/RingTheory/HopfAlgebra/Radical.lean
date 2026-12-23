/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Mathlib.GroupTheory.Solvable
import Mathlib.RingTheory.Bialgebra.Convolution
import Mathlib.RingTheory.HopfAlgebra.Quotient
import Mathlib.RingTheory.HopfAlgebra.TensorProduct
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# The unipotent radical, the radical and reductive groups

An affine algebraic group `G` over a field `k` is the spectrum of a commutative Hopf algebra
`A` of finite type over `k`.  Its points in a commutative `k`-algebra `R` are the `k`-algebra
maps `A → R`; they form a group under convolution, the group of units of
`WithConv (A →ₐ[k] R)`.  A closed subgroup scheme of `G` is the spectrum of the quotient of `A`
by a Hopf ideal `I`, and its points are the points of `G` that vanish on `I`; a larger subgroup
has a smaller ideal, and the trivial subgroup has the augmentation ideal, the kernel of the
counit.  The base change of `G` to the algebraic closure `k̄` of `k` has the Hopf algebra
`k̄ ⊗[k] A` over `k̄`, and a point of `G` in `k̄` is the same as a `k̄`-algebra map `k̄ ⊗[k] A → k̄`.

A point `h` of a group over a field `K` with values in `K` translates the functions on the
group on the right, and `h` is unipotent if this translation is locally unipotent.

## Main definitions

* `HopfAlgebra.IsUnipotentRadical k I`: the ideal `I` of `A` cuts out the unipotent radical of
  the smooth group `G` over the perfect field `k`.
* `HopfAlgebra.IsRadical k J`: the ideal `J` of `k̄ ⊗[k] A` cuts out the radical of `G`.
* `HopfAlgebra.IsUnipotentRadicalOverClosure k J`: the ideal `J` of `k̄ ⊗[k] A` cuts out the
  unipotent radical of the base change of `G` to `k̄`.
* `HopfAlgebra.IsReductive k A`: the group `G` is reductive.
-/

open scoped TensorProduct

universe u

namespace HopfAlgebra

section Subgroup

variable (K : Type*) [Field K] {B : Type u} [CommRing B] [HopfAlgebra K B]

/-- Right translation by a point `h` of the affine group scheme `Spec B` over `K` with values
in `K`, on the coordinate ring `B`: a function `b` goes to the function `g ↦ b (g * h)`, that
is, to the sum of the `h b₂ • b₁` over the terms `b₁ ⊗ b₂` of the coproduct of `b`. -/
noncomputable def rightTranslation (h : B →ₐ[K] K) : B →ₐ[K] B :=
  (Algebra.TensorProduct.rid K K B).toAlgHom.comp
    ((Algebra.TensorProduct.map (AlgHom.id K B) h).comp (Bialgebra.comulAlgHom K B))

/-- The point `h` of the affine group scheme `Spec B` over the field `K`, with values in `K`,
is unipotent: right translation by `h` on the coordinate ring `B` is locally unipotent, that
is, every function is killed by a power of the difference of this translation and the
identity. -/
def IsUnipotentPoint (h : B →ₐ[K] K) : Prop :=
  ∀ b : B, ∃ n : ℕ, (((rightTranslation K h).toLinearMap - 1) ^ n) b = 0

/-- The ideal `J` of the coordinate ring `B` of the affine group scheme `Spec B` over the field
`K` cuts out a smooth connected normal subgroup: `J` is a Hopf ideal, the quotient `B ⧸ J` is
smooth over `K`, its prime spectrum is connected, and in every commutative `K`-algebra `R` the
conjugate `g * h * g⁻¹` of a point `h` of the subgroup, one that vanishes on `J`, by a point `g`
of the group is again a point of the subgroup. -/
structure IsSmoothConnectedNormal (J : Ideal B) : Prop where
  /-- The ideal is a Hopf ideal: it cuts out a closed subgroup scheme. -/
  isHopfIdeal : J.IsHopfIdeal K
  /-- The subgroup is smooth over `K`. -/
  smooth : Algebra.Smooth K (B ⧸ J)
  /-- The subgroup is connected. -/
  connected : ConnectedSpace (PrimeSpectrum (B ⧸ J))
  /-- The subgroup is normal, on the points in every commutative `K`-algebra. -/
  normal : ∀ (R : Type u) [CommRing R] [Algebra K R] (g h : (WithConv (B →ₐ[K] R))ˣ),
    (∀ b ∈ J, h.val.ofConv b = 0) → ∀ b ∈ J, (g * h * g⁻¹).val.ofConv b = 0

end Subgroup

variable (k : Type*) [Field k] {A : Type u} [CommRing A] [HopfAlgebra k A]

/-- The ideal `I` of the coordinate ring `A` of the smooth algebraic group `G = Spec A` over
the perfect field `k` cuts out the unipotent radical of `G`: the largest among the smooth
connected normal subgroups `H` of `G` all of whose points in the algebraic closure `k̄` of `k`
are unipotent.  The points of `H` in `k̄` are taken as the `k̄`-algebra maps `k̄ ⊗[k] A → k̄`
that vanish on the elements `1 ⊗ a` with `a` in the ideal of `H`, and the largest subgroup is
the one with the least ideal.

See more: getz-hahn p.9
See more: clay-harmonic-analysis-trace-formula p.395
Convention: Subgroups are closed subgroup schemes, given by Hopf ideals; the largest subgroup has the least ideal. A point is unipotent if right translation by it on the coordinate ring of the base change to the algebraic closure is locally unipotent. -/
def IsUnipotentRadical [PerfectField k] [Algebra.Smooth k A] (I : Ideal A) : Prop :=
  IsLeast {I : Ideal A | IsSmoothConnectedNormal k I ∧
    ∀ h : AlgebraicClosure k ⊗[k] A →ₐ[AlgebraicClosure k] AlgebraicClosure k,
      (∀ a ∈ I, h (1 ⊗ₜ[k] a) = 0) → IsUnipotentPoint (AlgebraicClosure k) h} I

/-- The ideal `J` of the coordinate ring `k̄ ⊗[k] A` of the base change to the algebraic closure
`k̄` of the smooth algebraic group `G = Spec A` over the perfect field `k` cuts out the radical
of `G`, also called its solvable radical: the largest among the smooth connected normal
subgroups `H` of the base change of `G` to `k̄` whose group of points in `k̄` is solvable.  The
points of `H` in `k̄` are the points of the base change that vanish on the ideal of `H`; they
form a subgroup of the group of all points, written here as the subgroup they generate.

See more: getz-hahn p.9
See more: clay-harmonic-analysis-trace-formula p.395
Convention: Subgroups are closed subgroup schemes, given by Hopf ideals of the base change of the coordinate ring; the largest subgroup has the least ideal. -/
def IsRadical [PerfectField k] [Algebra.Smooth k A] (J : Ideal (AlgebraicClosure k ⊗[k] A)) :
    Prop :=
  IsLeast {J : Ideal (AlgebraicClosure k ⊗[k] A) |
    IsSmoothConnectedNormal (AlgebraicClosure k) J ∧
      Group.IsSolvable (Subgroup.closure
        {h : (WithConv (AlgebraicClosure k ⊗[k] A →ₐ[AlgebraicClosure k] AlgebraicClosure k))ˣ |
          ∀ b ∈ J, h.val.ofConv b = 0})} J

/-- The ideal `J` of the coordinate ring `k̄ ⊗[k] A` of the base change `G_k̄` to the algebraic
closure `k̄` of the affine group scheme `G = Spec A` over the field `k` cuts out the unipotent
radical of `G_k̄`: the largest normal subgroup of `G_k̄` that is smooth, connected and
unipotent.  A smooth subgroup over the algebraically closed field `k̄` is unipotent if all its
points in `k̄` are unipotent, and the largest subgroup is the one with the least ideal.
Subgroups are closed subgroup schemes, given by Hopf ideals of the base change of the coordinate
ring. -/
def IsUnipotentRadicalOverClosure (J : Ideal (AlgebraicClosure k ⊗[k] A)) : Prop :=
  IsLeast {J : Ideal (AlgebraicClosure k ⊗[k] A) |
    IsSmoothConnectedNormal (AlgebraicClosure k) J ∧
      ∀ h : AlgebraicClosure k ⊗[k] A →ₐ[AlgebraicClosure k] AlgebraicClosure k,
        (∀ b ∈ J, h b = 0) → IsUnipotentPoint (AlgebraicClosure k) h} J

variable (A) in
/-- The affine algebraic group `G = Spec A` over the field `k` is reductive: it is smooth over
`k`, and the unipotent radical of its base change to the algebraic closure `k̄` of `k` is
trivial, that is, it is the trivial subgroup, cut out by the augmentation ideal of `k̄ ⊗[k] A`,
the kernel of the counit.  The group need not be connected.

Original citation: Poonen (2017), Rational points on varieties, p.147.
See more: Conrad, Reductive group schemes, Definition 1.1.11; Definition 3.1.1; Hoskins, Moduli problems
and geometric invariant theory, Definition 4.8
Convention: the group is affine with commutative Hopf algebra `A`; smooth includes of finite presentation. Subgroups of the base change are Hopf ideals, the largest having the least ideal, the trivial one the kernel of the counit; a subgroup is unipotent if all its points in `k̄` are unipotent. -/
def IsReductive : Prop :=
  Algebra.Smooth k A ∧ IsUnipotentRadicalOverClosure k
    (RingHom.ker (Bialgebra.counitAlgHom (AlgebraicClosure k) (AlgebraicClosure k ⊗[k] A)))

end HopfAlgebra
