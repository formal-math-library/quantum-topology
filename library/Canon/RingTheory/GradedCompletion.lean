import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.FreeAlgebra

/-!
# Graded completion of a graded space and of a graded algebra

For a module `V` with a family of submodules `ℳ : ℕ → Submodule K V`, its graded pieces, the
graded completion consists of all formal infinite sums `v₀ + v₁ + v₂ + ⋯` with `v_d ∈ ℳ d`: it is
the product of the pieces.

For an algebra `A` over a commutative semiring `R` and a multiplicative family of submodules
`𝒜 : ℕ → Submodule R A` (for instance the homogeneous components of a grading of `A`), the
formal sums `a₀ + a₁ + a₂ + ⋯` with `a_d ∈ 𝒜 d` are multiplied by collecting terms of equal
degree, and the graded completion is an algebra. Such a sum is recorded as the power series
`∑ a_d T ^ d` in one central variable `T` over `A`, so that the ring structure is the one that
Mathlib gives to power series.

## Main definitions

* `GradedCompletion 𝒜`: the completion of a graded algebra, a subalgebra of `PowerSeries A`.
* `GradedCompletion.component 𝒜 d`: the term of degree `d` of an element.
* `GradedCompletion.degreeGE 𝒜 n`: the elements all of whose terms have degree at least `n`.
* `GradedCompletion.space ℳ`: the completion of a graded space, the sequences with `d`-th term in
  the `d`-th piece; the completion of a graded algebra is this space with the extended product.
* `GradedCompletion.mapL`, `GradedCompletion.map`: the map of completions induced by a linear
  map, respectively an algebra map, that respects the graded pieces.
* `FreeAlgebra.gradedPart R X d`: noncommutative polynomials homogeneous of degree `d`.

Lemmas are in `Canon.Lemmas.RingTheory.GradedCompletion`.
-/

open PowerSeries

variable {R A B : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]
variable (𝒜 : ℕ → Submodule R A) [SetLike.GradedMonoid 𝒜]

/-- The graded completion of a graded algebra `A`, as an algebra: for the family `𝒜` of the
graded pieces of `A`, the formal sums `∑ a_d` with `a_d ∈ 𝒜 d` for every `d`, written as the
power series `∑ a_d T ^ d` over `A`. Sums and products are those of power series, so the degree
`d` term of a product is `∑_{i + j = d} a_i * b_j`: the product of `A`, extended to the formal
sums.

See more: cdm-vassiliev-book p.478
Convention: this is the completion of a graded algebra together with its extended product; the completion of an arbitrary graded space is `GradedCompletion.space`, with which `GradedCompletion 𝒜` is identified as a module, term by term. Of the family of pieces only `1 ∈ 𝒜 0` and `𝒜 i * 𝒜 j ≤ 𝒜 (i + j)` are required, not that the sum is direct. -/
noncomputable def GradedCompletion : Subalgebra R (PowerSeries A) where
  carrier := {f | ∀ d, coeff d f ∈ 𝒜 d}
  mul_mem' := by
    intro f g hf hg d
    rw [coeff_mul]
    refine Submodule.sum_mem _ fun p hp => ?_
    have h := SetLike.mul_mem_graded (hf p.1) (hg p.2)
    rwa [Finset.mem_antidiagonal.mp hp] at h
  add_mem' := by
    intro f g hf hg d
    rw [map_add]
    exact Submodule.add_mem _ (hf d) (hg d)
  algebraMap_mem' := by
    intro r d
    rw [algebraMap_apply, coeff_C]
    split_ifs with h
    · subst h
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ r SetLike.GradedOne.one_mem
    · exact Submodule.zero_mem _

namespace GradedCompletion

/-- The term of degree `d` of an element of the graded completion, as an element of `A`.

See more: cdm-vassiliev-book p.478 -/
noncomputable def component (d : ℕ) : GradedCompletion 𝒜 →ₗ[R] A :=
  ((coeff d).restrictScalars R).comp (GradedCompletion 𝒜).val.toLinearMap

/-- The elements of the graded completion all of whose terms have degree at least `n`: the
`n`-th piece of the decreasing filtration of the completion by the degree. For a graded space
`A = ⊕ A_i`, with completion `∏ A_i`, it is `∏_{i ≥ n} A_i`, and the finite sums in it form the
piece `⊕_{i ≥ n} A_i` of the canonical decreasing filtration of `A`.

See more: cdm-vassiliev-book p.478
Convention: the source filters the graded space `A = ⊕ A_i` by the sums `⊕_{i ≥ n} A_i`; this is that filtration carried to the completion `∏ A_i`: its piece is `∏_{i ≥ n} A_i`, the sequences with no term of degree below `n`. On the finite sums, the elements of `A`, it is the source's subspace. -/
noncomputable def degreeGE (n : ℕ) : Submodule R (GradedCompletion 𝒜) :=
  ⨅ d ∈ Finset.range n, LinearMap.ker (component 𝒜 d)

variable {𝒜} {ℬ : ℕ → Submodule R B} [SetLike.GradedMonoid ℬ]

/-- Applying to every term a linear map that respects the graded pieces gives an element of the
completion. -/
theorem mk_apply_coeff_mem (f : A →ₗ[R] B) (hf : ∀ d, ∀ a ∈ 𝒜 d, f a ∈ ℬ d)
    (x : GradedCompletion 𝒜) :
    (PowerSeries.mk fun d => f (coeff d (x : PowerSeries A))) ∈ GradedCompletion ℬ := by
  intro d
  rw [coeff_mk]
  exact hf d _ (x.2 d)

/-- The linear map between graded completions induced by a linear map that carries each graded
piece into the piece of the same degree: it is applied to every term.

See more: cdm-vassiliev-book p.478 -/
noncomputable def mapL (f : A →ₗ[R] B) (hf : ∀ d, ∀ a ∈ 𝒜 d, f a ∈ ℬ d) :
    GradedCompletion 𝒜 →ₗ[R] GradedCompletion ℬ where
  toFun x := ⟨PowerSeries.mk fun d => f (coeff d (x : PowerSeries A)), mk_apply_coeff_mem f hf x⟩
  map_add' x y := Subtype.ext <| PowerSeries.ext fun d => by
    simp only [Subalgebra.coe_add, map_add, coeff_mk]
  map_smul' r x := Subtype.ext <| PowerSeries.ext fun d => by
    simp only [Subalgebra.coe_smul, coeff_mk, RingHom.id_apply, PowerSeries.coeff_smul, map_smul]

/-- Changing the coefficients of a series of the completion by an algebra map that respects
the graded pieces gives an element of the completion. -/
theorem mapAlgHom_mem (φ : A →ₐ[R] B) (hφ : ∀ d, ∀ a ∈ 𝒜 d, φ a ∈ ℬ d)
    (x : GradedCompletion 𝒜) : mapAlgHom φ (x : PowerSeries A) ∈ GradedCompletion ℬ := by
  intro d
  have h : coeff d (mapAlgHom φ (x : PowerSeries A)) = φ (coeff d (x : PowerSeries A)) := by
    rw [mapAlgHom_apply]
    exact coeff_map _ d _
  exact h ▸ hφ d _ (x.2 d)

/-- The algebra map between graded completions induced by an algebra homomorphism that carries
each graded piece into the piece of the same degree: it is applied to every term. -/
noncomputable def map (φ : A →ₐ[R] B) (hφ : ∀ d, ∀ a ∈ 𝒜 d, φ a ∈ ℬ d) :
    GradedCompletion 𝒜 →ₐ[R] GradedCompletion ℬ :=
  ((mapAlgHom φ).comp (GradedCompletion 𝒜).val).codRestrict (GradedCompletion ℬ)
    (mapAlgHom_mem φ hφ)

end GradedCompletion

section Space

variable {K V : Type*} [Semiring K] [AddCommMonoid V] [Module K V]

/-- The graded completion of a graded space: for a module `V` with graded pieces `ℳ d`, the
sequences `(v_d)` with `v_d ∈ ℳ d` for every `d`, that is the formal infinite sums `∑ v_d`, with
the termwise operations. It is the product of the pieces. When the pieces are those of a graded
algebra the product of the algebra extends to it, and `GradedCompletion` is this space with that
product.

See more: cdm-vassiliev-book p.478
Convention: stated for any family of submodules of a module, the pieces of the grading; the sum of the pieces is not asked to be direct. -/
def GradedCompletion.space (ℳ : ℕ → Submodule K V) : Submodule K (ℕ → V) where
  carrier := {v | ∀ d, v d ∈ ℳ d}
  add_mem' := fun hv hw d => (ℳ d).add_mem (hv d) (hw d)
  zero_mem' := fun d => (ℳ d).zero_mem
  smul_mem' := fun r _ hv d => (ℳ d).smul_mem r (hv d)

end Space

/-- The noncommutative polynomials in the variables `X` that are homogeneous of degree `d`: the
span of the products of `d` variables.

See more: cdm-vassiliev-book p.486 -/
noncomputable def FreeAlgebra.gradedPart (R : Type*) [CommSemiring R] (X : Type*) (d : ℕ) :
    Submodule R (FreeAlgebra R X) :=
  Submodule.span R (Set.range (FreeAlgebra.ι R)) ^ d

instance FreeAlgebra.gradedPart.gradedMonoid (R : Type*) [CommSemiring R] (X : Type*) :
    SetLike.GradedMonoid (FreeAlgebra.gradedPart R X) :=
  Submodule.nat_power_gradedMonoid _
