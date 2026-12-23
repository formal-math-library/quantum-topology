import Canon.SU2Rep.RepSpace
import Canon.SU2Rep.Cohomology

/-!
# The symplectic volume on the space of irreducible `SU(2)`-representations of a surface group

Let `Γ` be the fundamental group of a closed oriented surface of genus `g`, with its standard
generators `a 0, b 0, …, a (g - 1), b (g - 1)` subject to the relation
`⁅a 0, b 0⁆ * ⋯ * ⁅a (g - 1), b (g - 1)⁆ = 1`.  The tangent space of the space of classes of
irreducible representations at the class of `ρ` is the first cohomology of `Γ` with coefficients
in `su(2)` twisted by `Ad ρ`, and the cup product, followed by the invariant form
`B (X, Y) = -Re tr (X Y)` and evaluation on the fundamental class of the surface, is a symplectic
form on it.  With the fundamental class written by Fox calculus on the relator this is a finite
sum over the generators.

## Main definitions

* `SU2Rep.IsStandardGenerators a b`: the group is presented by the generators `a j`, `b j` and
  the relation above.
* `SU2Rep.goldmanPairing hab ρ u v`: the pairing of two crossed homomorphisms `u`, `v`.
* `SU2Rep.IsSymplecticVolume g ν`: the Borel measure `ν` on the irreducible locus is the volume
  of the symplectic form in every smooth parametrisation by `6 g - 6` real parameters.
-/

open Matrix
open scoped ContDiff

namespace SU2Rep

variable {Γ : Type*} [Group Γ]

/-- The product `⁅a 0, b 0⁆ * ⋯ * ⁅a (k - 1), b (k - 1)⁆` of the first `k` commutators
`⁅a j, b j⁆ = a j * b j * (a j)⁻¹ * (b j)⁻¹` of two families `a`, `b` of `g` elements of a group,
in increasing order of the index (the product of all `g` commutators when `g ≤ k`). -/
def commutatorProd {g : ℕ} (a b : Fin g → Γ) (k : ℕ) : Γ :=
  ((List.ofFn fun j : Fin g => a j * b j * (a j)⁻¹ * (b j)⁻¹).take k).prod

/-- Two families `a`, `b` of `g` elements of `Γ` are *standard generators* of `Γ`: the group is
presented by the generators `a 0, b 0, …, a (g - 1), b (g - 1)` and the single relation
`⁅a 0, b 0⁆ * ⋯ * ⁅a (g - 1), b (g - 1)⁆ = 1`, as the fundamental group of a closed oriented
surface of genus `g` is by its standard generators.  That is, the homomorphism to `Γ` of the
free group on letters `x j`, `y j` that sends `x j` to `a j` and `y j` to `b j` is surjective,
and its kernel is the normal closure of the product of the `g` commutators of the letters. -/
def IsStandardGenerators {g : ℕ} (a b : Fin g → Γ) : Prop :=
  Function.Surjective (FreeGroup.lift (Sum.elim a b)) ∧
    (FreeGroup.lift (Sum.elim a b)).ker = Subgroup.normalClosure
      {commutatorProd (fun j : Fin g => FreeGroup.of (Sum.inl j : Fin g ⊕ Fin g))
        (fun j : Fin g => FreeGroup.of (Sum.inr j)) g}

/-- The cup product of two functions `u`, `v` on `Γ` with values in `2 × 2` matrices, formed with
the action of `Γ` through `Ad ρ` and the form `B (X, Y) = -Re tr (X Y)`: the function of two
elements of `Γ` given by `(x, y) ↦ B (u x, ρ(x) (v y) ρ(x)⁻¹)`. -/
def cupForm (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (u v : Γ → Matrix (Fin 2) (Fin 2) ℂ)
    (x y : Γ) : ℝ :=
  -((u x * ((ρ x).1 * v y * (ρ x)⁻¹.1)).trace).re

/-- The cup product `(x, y) ↦ B (u x, ρ(x) (v y) ρ(x)⁻¹)` of two functions `u`, `v` on `Γ` with
values in `2 × 2` matrices, summed over the chain `∑ᵢ (∂R/∂aᵢ, aᵢ) + (∂R/∂bᵢ, bᵢ)` of the Fox
derivatives `∂R/∂aᵢ = Cᵢ (1 - aᵢ bᵢ aᵢ⁻¹)` and `∂R/∂bᵢ = Cᵢ (aᵢ - aᵢ bᵢ aᵢ⁻¹ bᵢ⁻¹)` of the
product `R` of the commutators of two families `a`, `b` of `g` elements of `Γ`, where
`Cᵢ = ⁅a 0, b 0⁆ * ⋯ * ⁅a (i - 1), b (i - 1)⁆`; a 2-chain `(c, y)` is additive in its first
entry `c`, an element of the group ring.  This is the algebraic expression of the Goldman
pairing, written for all functions and all families. -/
def goldmanForm {g : ℕ} (a b : Fin g → Γ) (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ)
    (u v : Γ → Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  ∑ i : Fin g,
    (cupForm ρ u v (commutatorProd a b i) (a i)
      - cupForm ρ u v (commutatorProd a b i * a i * b i * (a i)⁻¹) (a i)
      + cupForm ρ u v (commutatorProd a b i * a i) (b i)
      - cupForm ρ u v (commutatorProd a b i * (a i * b i * (a i)⁻¹ * (b i)⁻¹)) (b i))

/-- The symplectic product of Goldman of two crossed homomorphisms `u`, `v` of `Γ` into `su(2)`
twisted by `Ad ρ`, the tangent vectors at `ρ` to the space of representations, where `Γ` is the
fundamental group of a closed oriented surface of genus `g`: a group with standard generators
`a`, `b`, presented by them with the canonical relation
`R = ⁅a 0, b 0⁆ * ⋯ * ⁅a (g - 1), b (g - 1)⁆ = 1`.

It is the 2-cocycle `B_* (u ∪ v) : (x, y) ↦ B (u x, ρ(x) (v y) ρ(x)⁻¹)` evaluated on the
fundamental cycle `∑ᵢ (∂R/∂aᵢ, aᵢ) + (∂R/∂bᵢ, bᵢ)` of the surface group, written with the Fox
derivatives of the relation: the sum `goldmanForm a b ρ u v`.

See more: goldman-symplectic-nature p.25; goldman-symplectic-nature p.24; goldman-symplectic-nature p.23
Convention: the group G is SU(2) with the invariant form B (X, Y) = -Re tr (X Y); the surface group is any group presented by standard generators with the canonical relation, and the generators are part of the data; the value is on crossed homomorphisms and passes to their cohomology classes. -/
def goldmanPairing {g : ℕ} {a b : Fin g → Γ} (_hab : IsStandardGenerators a b)
    (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (u v : cocycles ρ) : ℝ :=
  goldmanForm a b ρ u v

/-- The density of the volume of the Goldman pairing on a family `τ` of `n` crossed
homomorphisms at `ρ`: the number `√|det (ω (τᵢ, τⱼ))|`, where `ω` is the Goldman pairing at `ρ`
formed with the standard generators `a`, `b`.  For a symplectic form `ω` on a manifold of
dimension `2m` the volume form `ωᵐ / m!` is, in coordinates, the Pfaffian of the matrix
`(ω (∂ᵢ, ∂ⱼ))` times the coordinate volume, and the absolute value of the Pfaffian is the square
root of the determinant. -/
noncomputable def symplecticDensity {g n : ℕ} {a b : Fin g → Γ} (hab : IsStandardGenerators a b)
    (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (τ : Fin n → cocycles ρ) : ℝ :=
  Real.sqrt |Matrix.det (Matrix.of fun i j : Fin n => goldmanPairing hab ρ (τ i) (τ j))|

/-- The derivative of a family `ρ` of representations of `Γ` in `SU(2)`, parametrised by `ℝⁿ`,
at the parameter `x` in the `i`-th coordinate direction, read as a function on `Γ`:
`γ ↦ (∂ρ(γ)/∂xᵢ) ρ(γ)⁻¹`, the partial derivative of the matrix being taken entry by entry. -/
noncomputable def tangentCocycle {n : ℕ}
    (ρ : EuclideanSpace ℝ (Fin n) → Γ →* specialUnitaryGroup (Fin 2) ℂ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) (γ : Γ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (Matrix.of fun p q => fderiv ℝ (fun y => (ρ y γ).1 p q) x (EuclideanSpace.single i 1)) *
    (ρ x γ)⁻¹.1

/-- The Borel measure `ν` on the irreducible locus of the representation space of `Γ` is the
*symplectic volume* of genus `g`: the volume `ω^(3g-3) / (3g-3)!` of the symplectic form `ω` of
Goldman on this manifold of dimension `6g - 6`, where `Γ` is the fundamental group of a closed
oriented surface of genus `g`.

The group `Γ` has standard generators `a`, `b`, and for all of them: whenever an open subset `V`
of `ℝ^(6g-6)` parametrises classes of irreducible representations injectively through a family
`ρ` of representations whose matrix entries depend smoothly on the parameter, and `τ x i` is the
crossed homomorphism `(∂ρ/∂xᵢ) ρ⁻¹` at `x`, the tangent of the family, for `x` in `V`, the
measure of the set of classes with parameter in a measurable subset `W` of `V` is the integral
over `W` of the density `√|det (ω (τᵢ, τⱼ))|` of the volume of `ω` in the coordinates of `ρ`,
where `ω` is the Goldman pairing formed with `a`, `b`.

See more: marche-santharoubane-asymptotics p.7
Convention: a relation, not a construction: it fixes the measure of every parametrised set; existence is part of any claim that uses it; the group has standard generators, so it is the surface group of genus g; for g at most 1 the locus is empty and 6 g - 6 is read as 0; B (X, Y) = -Re tr (X Y). -/
def IsSymplecticVolume (g : ℕ) [MeasurableSpace ↥(irreducibleLocus Γ)]
    [BorelSpace ↥(irreducibleLocus Γ)] (ν : MeasureTheory.Measure ↥(irreducibleLocus Γ)) : Prop :=
  (∃ a b : Fin g → Γ, IsStandardGenerators a b) ∧
    ∀ (a b : Fin g → Γ) (hab : IsStandardGenerators a b)
      (V : Set (EuclideanSpace ℝ (Fin (6 * g - 6))))
      (ρ : EuclideanSpace ℝ (Fin (6 * g - 6)) → Γ →* specialUnitaryGroup (Fin 2) ℂ)
      (τ : (x : EuclideanSpace ℝ (Fin (6 * g - 6))) → Fin (6 * g - 6) → cocycles (ρ x)),
      IsOpen V →
      (∀ (γ : Γ) (p q : Fin 2), ContDiffOn ℝ ∞ (fun x => (ρ x γ).1 p q) V) →
      (∀ x ∈ V, IsIrreducible (ρ x)) →
      Set.InjOn (fun x => RepSpace.mk (ρ x)) V →
      (∀ x ∈ V, ∀ i, (τ x i : Γ → Matrix (Fin 2) (Fin 2) ℂ) = tangentCocycle ρ x i) →
      ∀ W : Set (EuclideanSpace ℝ (Fin (6 * g - 6))), W ⊆ V → MeasurableSet W →
        ν {c | ∃ x ∈ W, (c : RepSpace Γ) = RepSpace.mk (ρ x)} =
          ∫⁻ x in W, ENNReal.ofReal (symplecticDensity hab (ρ x) (τ x))

end SU2Rep
