/-
The quantum invariant of a framed link in the 3-sphere, coloured by highest weight modules.
-/
import Canon.QuantumInvariant.Braiding
import Canon.QuantumInvariant.ClosureSurgery
import Canon.QuantumInvariant.RMatrixBraiding
import Canon.ReshetikhinTuraev.LinkingMatrix
import Canon.RootSystem.ReducedWord
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The quantum invariant of a coloured framed link

Let `C` be a Cartan datum on a finite index type `I`, `K` a field and `s` a unit of `K` that is
not a root of unity, and let `L` be a framed link in the 3-sphere whose `m` components carry the
weights `wt c`.  The quantum invariant `J_L (V_{wt 1}, …, V_{wt m})` of Reshetikhin and Turaev is
computed from a presentation of `L` as the closure of a braid word: the state sum
`QuantumInvariant.IsLinkValue.braidValue` on the word, for a sum of highest weight modules that
contains the modules `V_{wt c}` and for its braiding `QuantumGroup.braiding`, each component
being coloured by the module of its weight.

A word `w` in the letters `0, …, n - 2` and their inverses (`(i, true)` is the letter `i` and
`(i, false)` its inverse) closes up to a link diagram, the closed braid of `w`: the strands
occupy the slots `0, …, n - 1`, the letter `i` is a positive crossing of the strands in the slots
`i` and `i + 1`, and the components of the closure are the cycles of the permutation of the braid
of `w` (`ReshetikhinTuraev.Component w`).  The closure carries the blackboard framing.

That the value does not depend on the presentation is the theorem of Reshetikhin and Turaev; it
is not used here, and the invariant is given as the relation between a coloured framed link and
the values of its presentations.

## Main definitions

* `QuantumInvariant.IsLinkValue.braidValue C s ρ col c w ω`: the state sum on the closure of the
  braid word `w`, for a sum `ρ` of highest weight modules of the quantum group with braiding
  `c`, when the component `k` is coloured by the combination `∑ μ, ω k μ • V_μ`.
* `QuantumInvariant.IsLinkValue.IsHighestWeightSum C s ρ col`: the module `ρ` is the direct sum
  of its coordinate blocks `{a | col a = μ}`, and the block of colour `μ` is the irreducible
  module of highest weight `μ`.
* `QuantumInvariant.IsLinkValue C s L wt x`: `x` is a value of the quantum invariant of the framed
  link `L` with colours `wt`.
-/

open scoped Manifold

namespace QuantumInvariant

open QuantumGroup

section StateSum

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [Field K]

/-- The endomorphism of the `n`-fold tensor power of a space with basis `ι` that applies `X` to
the factors in the slots `i` and `i + 1` and is the identity on the other factors.  The basis of
the tensor power is indexed by the functions from the slots to `ι`. -/
def IsLinkValue.siteOp (i : Fin (n - 1)) (X : Matrix (ι × ι) (ι × ι) K) :
    Matrix (Fin n → ι) (Fin n → ι) K :=
  Matrix.of fun f g =>
    if ∀ j : Fin n, j.val ≠ i.val → j.val ≠ i.val.succ → f j = g j then
      X (f ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩,
          f ⟨i.val.succ, Nat.add_lt_of_lt_sub i.isLt⟩)
        (g ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩,
          g ⟨i.val.succ, Nat.add_lt_of_lt_sub i.isLt⟩)
    else 0

/-- The endomorphism of the `n`-fold tensor power given by a braid word: the letter `i` acts by
`c` on the slots `i` and `i + 1`, its inverse by the inverse matrix `c⁻¹`, and the first letter
of the word acts first. -/
noncomputable def IsLinkValue.wordOp (c : Matrix (ι × ι) (ι × ι) K) :
    List (Fin (n - 1) × Bool) → Matrix (Fin n → ι) (Fin n → ι) K
  | [] => 1
  | l :: w => wordOp c w * siteOp l.1 (if l.2 then c else c⁻¹)

/-- The `n`-fold tensor power of a matrix. -/
def IsLinkValue.powOp (G : Matrix ι ι K) : Matrix (Fin n → ι) (Fin n → ι) K :=
  Matrix.of fun f g => ∏ j, G (f j) (g j)

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) (s : Kˣ)
  (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K) (col : ι → I → ℤ)

/-- The quantum invariant `J_L` of the closure `L` of the braid word `w`, with the blackboard
framing, for a sum `ρ` of highest weight modules `V_μ` of the quantum group (with colours
`col`) and its braiding `c`, when the component `k` of the closure carries the colour
`∑ μ, ω k μ • V_μ`.  For a single module on each component (`ω k` the indicator of a weight) this
is the invariant `J_L (V_μ₁, …, V_μₘ)` of the coloured framed link `L`; in general it is its
linear extension to combinations of the `V_μ`.

The value is the state sum of Reshetikhin and Turaev on the closed braid: the trace, over the
`n`-fold tensor power, of the product of the braidings along the word (`c` at a letter, `c⁻¹` at
the inverse of a letter) followed by `K_{-2ρ}` on every factor, where each state `f` is weighted
by the product over the components `k` of `ω k (col (f j))`, `j` being the first slot of the
component `k`: the slot with no slot of the same component before it.  The trace over the tensor
factors of one component, twisted by `K_{-2ρ}`, is the quantum trace; for the word without
letters on one strand the value is the quantum dimension.

A letter is a positive crossing and acts by the braiding, so a positive kink multiplies the
invariant of `V_μ` by `v ^ (μ, μ + 2ρ)`.  A matrix `c` that is not invertible has `c⁻¹ = 0`;
the braiding of the quantum group is invertible. -/
noncomputable def IsLinkValue.braidValue (c : Matrix (ι × ι) (ι × ι) K)
    (w : List (Fin (n - 1) × Bool)) (ω : ReshetikhinTuraev.Component w → (I → ℤ) → K) : K :=
  ∑ f : Fin n → ι,
    (∏ j : Fin n,
        if ∀ i : Fin j.val, ReshetikhinTuraev.Component.mk w (Fin.castLE j.isLt.le i) ≠
            ReshetikhinTuraev.Component.mk w j then
          ω (ReshetikhinTuraev.Component.mk w j) (col (f j))
        else 1) *
      (powOp (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho))) * wordOp c w :
        Matrix (Fin n → ι) (Fin n → ι) K) f f

end StateSum

variable {I : Type*} [Fintype I] [DecidableEq I] {K : Type*} [Field K]

/-- The module `ρ` of the quantum group of `C` with parameter `v = s ^ D`, on the space with
basis indexed by `ι`, is a direct sum of irreducible highest weight modules, one for each colour:
the function `col` attaches a weight to each basis vector; the span of the basis vectors of a
given colour `μ` (the block of colour `μ`) is stable under the quantum group; each block contains
a singular vector of weight `μ` that is not zero; and each block is an irreducible module, that
is, every vector of the block that is not zero generates the block as a module over the quantum
group.

An irreducible module with a singular vector of weight `μ` is the irreducible module `V_μ` of
highest weight `μ`, which is unique up to isomorphism; when `s` is not a root of unity it is of
finite dimension exactly for the dominant weights `μ`.  So the condition says that `ρ` is the
sum of the modules `V_μ`, each once, over the colours `μ` that occur.  The module is given by
matrices in a basis adapted to the decomposition, over a field `K` with a unit `s` in place of
the power series in `h` of the source. -/
def IsLinkValue.IsHighestWeightSum (C : CartanDatum I) (s : Kˣ) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K)
    (col : ι → I → ℤ) : Prop :=
  (∀ u a b, col a ≠ col b → ρ u a b = 0) ∧
    ∀ a, (∃ z : ι → K, z ≠ 0 ∧ (∀ b, col b ≠ col a → z b = 0) ∧
        IsWeightVector C s ρ (col a) z ∧ IsSingular C s ρ z) ∧
      ∀ y : ι → K, y ≠ 0 → (∀ b, col b ≠ col a → y b = 0) →
        ∀ t : ι → K, (∀ b, col b ≠ col a → t b = 0) → ∃ u, (ρ u).mulVec y = t

open Classical in
/-- The element `x` of the field `K` is a value of the quantum invariant
`J_L (V_{wt 1}, …, V_{wt m})` of the framed link `L` in the 3-sphere, whose component `c` is
coloured by the highest weight module `V_{wt c}` of the quantum group of the Cartan datum `C`
with parameter `v = s ^ D`.  At `v = e^{h/2}` this is the definition of the source,
`J_L (V_1, …, V_m) = (tr_q^{V_1} ⊗ … ⊗ tr_q^{V_m}) (J_T)` for every bottom tangle `T` with closure
`L`: `QuantumInvariant.isLinkValue_iff_eq_quantumTraces`; every `L` is such a closure
(`Checks.BottomTangle.exists_isClosureLink`).  The unit `s` is not a root of unity, as the
indeterminate of the source is not; for a root of unity nothing is a value.  Further:

* `L` is the closure, with the blackboard framing, of a braid word `w` on some number `n` of
  strands, and `e` matches the components of `L` with the cycles of the permutation of `w`;
* `ρ` is a module of finite dimension with a basis, the sum of highest weight modules with
  colours `col`, among which every `wt c` occurs;
* `w₀` is a reduced word of the longest element of the Weyl group;
* `x` is the state sum of Reshetikhin and Turaev on `w`: the trace, over the `n`-fold tensor
  power of `ρ`, of the braidings `braiding C s ρ ρ w₀` along the word (the inverse at an inverse
  letter) followed by `K_{-2ρ}` on every factor, taken over the states whose colour, at the
  first slot of each component of `L`, is the weight of that component.

See more: habiro-le-unified-simple-lie p.89
See more: habiro-le-unified-simple-lie p.88
See more: habiro-le-unified-simple-lie p.43
Convention: each colour is an irreducible module V_μ, μ = wt c; a relation, nothing chosen: s, not a root of unity, stands for v ^ (1 / D); the link is a closed braid (the source closes a bottom tangle), a letter a positive crossing acting by the braiding, so a positive kink multiplies by v ^ (μ, μ + 2ρ). -/
def IsLinkValue (C : CartanDatum I) (s : Kˣ) {m : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (wt : Fin m → I → ℤ) (x : K) : Prop :=
  ¬ IsOfFinOrder s ∧
    ∃ (n : ℕ) (w : List (Fin (n - 1) × Bool)) (e : Fin m → ReshetikhinTuraev.Component w),
      Braid.IsFramedClosure w L e ∧
        ∃ (N : ℕ)
          (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix (Fin N) (Fin N) K)
          (col : Fin N → I → ℤ),
          IsLinkValue.IsHighestWeightSum C s ρ col ∧ (∀ c, ∃ a, col a = wt c) ∧
            ∃ w₀ : List I, C.IsLongestWord w₀ ∧
              x = IsLinkValue.braidValue C s ρ col (braiding C s ρ ρ w₀) w fun k μ =>
                if ∃ c, e c = k ∧ wt c = μ then 1 else 0

end QuantumInvariant
