/-
The braiding and the twist of modules of the restricted quantum group, given by the R-matrix.
-/
import Canon.QuantumGroup.RestrictedWeight
import Canon.QuantumGroup.WeightBraiding
import Canon.QuantumInvariant.WeightForm
import Canon.RootSystem.ReducedWord
import Mathlib.LinearAlgebra.Projection
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The braiding and the twist of modules of the restricted quantum group

Let `C` be a Cartan datum on a finite index type, `D` the determinant of its Cartan matrix, `B` a
commutative ring and `s` a unit of `B`, thought of as `q^(1/D)`.  The restricted quantum group is
taken at the value `q = s ^ D` of the parameter, and its modules are given as representations
`ρ` on `B`-modules, as in `Canon.QuantumGroup.RestrictedWeight`.

The universal R-matrix is not an element of the tensor square of the restricted quantum group,
but it acts on the tensor product of two modules with weight decompositions: its diagonal factor
multiplies the tensor of vectors of weights `x` and `y` by `q^(x, y) = s ^ (D (x, y))`, and the
other factor is a finite sum of products of root vectors, taken in the order of a reduced word of
the longest element of the Weyl group.  This file writes the product formula with the operators
of a pair of modules; the root vectors are made from the generators by Lusztig's braid elements
(`QuantumGroup.braidConj`).

## Main definitions

* `QuantumGroup.RestrictedUq.weightProj ρ x`: the projection onto the weight space of weight `x`.
* `QuantumGroup.RestrictedUq.qRoot C s i`: the parameter `q_i = q ^ d i` of an index.
* `QuantumGroup.RestrictedUq.braidConjugate C s ρ w x`: conjugation of an operator by the braid
  elements along a word, which makes the root vectors.
* `QuantumGroup.RestrictedUq.rMatrixAlong C s ρ σ w`: the product formula along any word `w`.
* `QuantumGroup.RestrictedUq.rMatrix C s ρ σ w`: the universal R-matrix acting on two modules,
  an element of `End V ⊗ End W`, written along a reduced word `w` of the longest element, which
  enumerates the positive roots and gives their root vectors.
* `QuantumGroup.RestrictedUq.braiding C s ρ σ w`: the braiding `V ⊗ W → W ⊗ V` of two modules,
  the action of the R-matrix followed by the exchange of the factors.
* `QuantumGroup.RestrictedUq.twist C s ρ w`: the twist of a module, the action of the inverse of
  the ribbon element.
-/

namespace QuantumGroup

namespace RestrictedUq

open TensorProduct

variable {I : Type*} {C : CartanDatum I} {B : Type*} [CommRing B]
variable {V W : Type*} [AddCommGroup V] [Module B V] [AddCommGroup W] [Module B W]

open Classical in
/-- The projection of a module of the restricted quantum group onto its weight space of weight
`x`, along the sum of the weight spaces of all other weights.  It is `0` when the weight space
of `x` and the sum of the others are not complementary; they are complementary for every `x`
when the module is the direct sum of its weight spaces. -/
noncomputable def weightProj {ζ : Bˣ}
    (ρ : RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B V) (x : I → ℤ) :
    Module.End B V :=
  if h : IsCompl (weightSpace ρ x) (⨆ y : {y : I → ℤ // y ≠ x}, weightSpace ρ y) then
    (weightSpace ρ x).projection (⨆ y : {y : I → ℤ // y ≠ x}, weightSpace ρ y) h
  else 0

variable [Fintype I] [DecidableEq I] (C) (s : Bˣ)

/-- The parameter `q_i = q ^ d i` of the index `i`, where `q = s ^ D`. -/
def qRoot (i : I) : Bˣ := (s ^ C.index) ^ C.d i

/-- Conjugation by Lusztig's braid elements along a word, on a module `ρ` of the restricted
quantum group at `q = s ^ D`: for the word `w = i₁ ⋯ i_m` the value at an operator `x` is
`T_{i₁} ⋯ T_{i_m} x T_{i_m}⁻¹ ⋯ T_{i₁}⁻¹`, where `T_i` is the braid element of the index `i`
written with the parameter `q_i`, the divided powers `E_i^(n)`, `F_i^(n)` acting on the module
and its weight projections (`QuantumGroup.braidConj`).  Applied to the divided power
`E_j^(t)` or `F_j^(t)` of a generator it gives the divided power of a root vector. -/
noncomputable def braidConjugate
    (ρ : RestrictedUq (RootDatum.rootLattice C) B (s ^ C.index) →ₐ[B] Module.End B V)
    (w : List I) (x : Module.End B V) : Module.End B V :=
  braidConj (qRoot C s)
    (fun i n => ρ (E (RootDatum.rootLattice C) B (s ^ C.index) i n))
    (fun i n => ρ (F (RootDatum.rootLattice C) B (s ^ C.index) i n))
    (weightProj ρ) w x

/-- The product formula for the universal R-matrix of the restricted quantum group at
`q = s ^ D`, for two modules `ρ` on `V` and `σ` on `W` and any word `w = i₁ ⋯ i_N`: the element

`(∑_{x, y} q^(x, y) P_x ⊗ P_y) ∏_r ∑_t q_r^(t(t+1)/2) (1 - q_r⁻²)^t [t]_{q_r}! E_r^(t) ⊗ F_r^(t)`

of `End V ⊗ End W`.  Here `P_x` and `P_y` are the projections `weightProj` onto the weight spaces
of `V` and of `W`, so that the first factor multiplies the tensor of vectors of weights `x` and
`y` by `q^(x, y) = s ^ (D (x, y))`; the product runs over `r = 1, …, N` in this order and the
sums over `t = 0, 1, …`; `q_r = q ^ d i_r`; and `E_r^(t)`, `F_r^(t)` are the divided powers
`E_{i_r}^(t)`, `F_{i_r}^(t)` of the generators, acting on `V` and on `W`, conjugated by Lusztig's
braid elements `T_{i₁} ⋯ T_{i_(r-1)}` (`braidConjugate`).  A sum with infinitely many non-zero
terms is `0`; on modules of finite rank all the sums are finite. -/
noncomputable def rMatrixAlong
    (ρ : RestrictedUq (RootDatum.rootLattice C) B (s ^ C.index) →ₐ[B] Module.End B V)
    (σ : RestrictedUq (RootDatum.rootLattice C) B (s ^ C.index) →ₐ[B] Module.End B W)
    (w : List I) : Module.End B V ⊗[B] Module.End B W :=
  (∑ᶠ x : (I → ℤ) × (I → ℤ), ((s ^ C.scaledWeightForm x.1 x.2 : Bˣ) : B) •
      (weightProj ρ x.1 ⊗ₜ[B] weightProj σ x.2)) *
    (List.ofFn fun r : Fin w.length =>
      ∑ᶠ t : ℕ, (((qRoot C s (w.get r) ^ (t * (t + 1) / 2) : Bˣ) : B) *
          (1 - ((qRoot C s (w.get r) ^ (-2 : ℤ) : Bˣ) : B)) ^ t *
          qFactorial (qRoot C s (w.get r)) t) •
        (braidConjugate C s ρ (w.take r)
            (ρ (E (RootDatum.rootLattice C) B (s ^ C.index) (w.get r) t)) ⊗ₜ[B]
          braidConjugate C s σ (w.take r)
            (σ (F (RootDatum.rootLattice C) B (s ^ C.index) (w.get r) t)))).prod

open Classical in
/-- The universal R-matrix of the restricted quantum group at `q = s ^ D`, acting on two modules
`ρ` on `V` and `σ` on `W` and written along a reduced word `w = i₁ ⋯ i_N` of the longest element
of the Weyl group: the element `R = ∑ α ⊗ β` of `End V ⊗ End W` given by the product formula

`R = (∑_{x, y} q^(x, y) P_x ⊗ P_y) ∏_r ∑_t q_r^(t(t+1)/2) (1 - q_r⁻²)^t [t]_{q_r}! E_r^(t) ⊗ F_r^(t)`

of `rMatrixAlong`: the diagonal factor multiplies the tensor of vectors of weights `x` and `y`
by `q^(x, y) = s ^ (D (x, y))`, and the product runs over the positive roots
`β_r = s_{i₁} ⋯ s_{i_(r-1)} (α_{i_r})` in the order of the word, with `q_r = q ^ d i_r` and with
the divided powers `E_r^(t)`, `F_r^(t)` of the root vectors of `β_r`, which Lusztig's braid
elements `T_{i₁} ⋯ T_{i_(r-1)}` make from those of the generators `E_{i_r}`, `F_{i_r}`.  The
word is an argument: it gives the enumeration of the positive roots and their root vectors, and
the value is the product formula along it.  For a list `w` that is not a reduced word of the
longest element the value is `0`; a sum with infinitely many non-zero terms, which does not
occur on modules of finite rank that are the sums of their weight spaces, is read as `0`.

See more: sawin-roots-of-unity p.9
Convention: `R` is its image in `End V ⊗ End W`; the enumeration of the positive roots and the root vectors are those of the argument `w`, a reduced word of the longest Weyl group element; `R = 0` for other lists; `q^(x, y) = s ^ (D (x, y))`; `t ≥ 0`; infinite sums, weight projections without complement: `0`. -/
noncomputable def rMatrix
    (ρ : RestrictedUq (RootDatum.rootLattice C) B (s ^ C.index) →ₐ[B] Module.End B V)
    (σ : RestrictedUq (RootDatum.rootLattice C) B (s ^ C.index) →ₐ[B] Module.End B W)
    (w : List I) : Module.End B V ⊗[B] Module.End B W :=
  if C.IsLongestWord w then rMatrixAlong C s ρ σ w else 0

/-- The braiding `V ⊗ W → W ⊗ V` of two modules `ρ` on `V` and `σ` on `W` of the restricted
quantum group at `q = s ^ D`: the map `x ⊗ y ↦ ∑ β y ⊗ α x`, the action on `V ⊗ W` of the
universal R-matrix `R = ∑ α ⊗ β` of the two modules (`rMatrix`, written along the reduced word
`w` of the longest element of the Weyl group) followed by the exchange of the two factors.  The
R-matrix is the one that belongs to the coproduct `Δ E_i = E_i ⊗ K_i + 1 ⊗ E_i`,
`Δ F_i = F_i ⊗ 1 + K_i⁻¹ ⊗ F_i`, `Δ K_μ = K_μ ⊗ K_μ` on tensor products of modules.  For a
list `w` that is not a reduced word of the longest element the R-matrix is `0`, and so is the
value.

See more: kamnitzer-tingley-crystal-commutor-r-matrix p.1
See more: egno-tensor-categories p.215
See more: sawin-roots-of-unity p.9
Convention: the R-matrix acts first and the exchange of the factors follows, `x ⊗ y ↦ ∑ β y ⊗ α x`; `w` is a reduced word of the longest element of the Weyl group, along which `rMatrix` is written; for any other list the value is `0`. -/
noncomputable def braiding
    (ρ : RestrictedUq (RootDatum.rootLattice C) B (s ^ C.index) →ₐ[B] Module.End B V)
    (σ : RestrictedUq (RootDatum.rootLattice C) B (s ^ C.index) →ₐ[B] Module.End B W)
    (w : List I) : V ⊗[B] W →ₗ[B] W ⊗[B] V :=
  (TensorProduct.comm B V W).toLinearMap ∘ₗ
    Module.endTensorEndAlgHom (R := B) (S := B) (A := B) (M := V) (N := W) (rMatrix C s ρ σ w)

/-- The twist of a module `ρ` on `V` of the restricted quantum group at `q = s ^ D`: the
endomorphism `∑ β K_{2ρ} α` of `V`, where `R = ∑ α ⊗ β` is the universal R-matrix of the module
with itself (`rMatrix`, written along the reduced word `w` of the longest element of the Weyl
group), an element of `End V ⊗ End V`, and `K_{2ρ}` is the group-like element of the sum `2ρ`
of the positive roots, whose conjugation is the square of the antipode.  This is the ribbon
twist `ν = R″ κ R′` of a ribbon Hopf algebra with R-matrix `R = R′ ⊗ R″`, for `κ = K_{2ρ}`: the
action on `V` of the inverse of the ribbon element.  For a list `w` that is not a reduced word
of the longest element the R-matrix is `0`, and so is the value.

See more: lyubashenko-invariants-mcg p.13
See more: sawin-roots-of-unity p.9
See more: snyder-tingley-half-twist p.7
Convention: the ribbon twist `ν = R″ κ R′` for `R = R′ ⊗ R″` the R-matrix `rMatrix` and `κ = K_{2ρ}`, the group-like element whose conjugation is the square of the antipode; `ν⁻¹` is the ribbon element `v` of Reshetikhin and Turaev; `w` is a reduced word of the longest element; for other lists the value is `0`. -/
noncomputable def twist
    (ρ : RestrictedUq (RootDatum.rootLattice C) B (s ^ C.index) →ₐ[B] Module.End B V)
    (w : List I) : Module.End B V :=
  LinearMap.mul' B (Module.End B V) (TensorProduct.comm B (Module.End B V) (Module.End B V)
    ((ρ (K (RootDatum.rootLattice C) B (s ^ C.index) C.twoRho) ⊗ₜ[B] 1) * rMatrix C s ρ ρ w))

end RestrictedUq

end QuantumGroup
