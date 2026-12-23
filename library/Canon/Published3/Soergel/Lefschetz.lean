import Canon.Soergel.YifiedHomology

/-!
# The second tautological operator and the hard Lefschetz property

The second tautological operator `F 2` of Gorsky, Hogancamp and Mellit differentiates in the
variables `y` of a y-ified complex and multiplies by the variables `x`. On y-ified homology it has
the hard Lefschetz property: its powers are isomorphisms between the parts of opposite weights.

## Main definitions

* `Published3.Soergel.secondTautological`: the operator
  `∑ c, (∑ i, G c i x i) ∂/∂y c + u 2 + ∑ i j, A i j ξ i ξ j` on `k[y] ⊗ V`.
* `Published3.Soergel.IsLefschetz`: the hard Lefschetz property of an operator on a triply graded
  module.
* `Published3.Soergel.IsLefschetzAction`: that of `F 2` on the y-ified homology of a twisted action.
-/

open TensorProduct

noncomputable section

namespace Published3.Soergel

variable {k : Type} [CommRing k]

/-- The second tautological operator `F 2 = ∑ c, L c ∂/∂y c + u 2 + ∑ i j, A i j ξ i ξ j` on
`k[y] ⊗ V`, where `x i`, `ξ i` and `u 2` are operators on `V`, the coefficient
`L c = ∑ i, G c i x i` of the derivative in the variable `y c` is a linear form in the `x i`, and
the last sum corrects `u 2`. On the y-ified complex of a braid with permutation `w` there is one
variable for every strand, `L i = x i + x' (w⁻¹ i)` and nothing corrects `u 2`. On the y-ified
homology of its closure there is one variable for every component, `L c = 2 x (r c)` for a strand
`r c` of the component `c`, and the correction is the sum of the products `ξ i ξ j` of two strands
of one component, `i` before `j` on the way along it from `r c`.

See more: ghm-tautological-classes-symmetry p.6
See more: ghm-tautological-classes-symmetry p.33
See more: ghm-tautological-classes-symmetry p.34
Convention: the formula is written for any operators and any coefficients `G` and `A`; the source's are the two choices of the docstring, and p.33 allows other corrections. -/
def secondTautological {ι α β V : Type} [Fintype ι] [Fintype α] [Fintype β] [AddCommGroup V]
    [Module k V] (x : α → Module.End k V) (ξ : β → Module.End k V) (u : Module.End k V)
    (G : ι → α → k) (A : β → β → k) : Module.End k (MvPolynomial ι k ⊗[k] V) :=
  (∑ c, LinearMap.rTensor V (MvPolynomial.pderiv c).toLinearMap ∘ₗ
      LinearMap.lTensor (MvPolynomial ι k) (∑ i, G c i • x i)) +
    LinearMap.lTensor (MvPolynomial ι k) (u + ∑ i, ∑ j, A i j • (ξ i * ξ j))

/-- The **hard Lefschetz property** of an operator `F` on a triply graded module with parts
`P a j b`, for the centre `γ`: the weight `a + 2 j` of a part that is not zero differs from `γ` by
an even number, the operator has tridegree `(4, 0, -2)`, and for every `m` its power `F ^ m` is an
isomorphism from each part of weight `γ - 2 m` to the part of weight `γ + 2 m` in which it lands.

See more: ghm-tautological-classes-symmetry p.6
See more: ghm-tautological-classes-symmetry p.42
Convention: `a`, `j`, `b` are the internal, the Hochschild and the homological degree, the last one the negative of the source's; the source's quantum degree is `a + 2 j - γ`, as its exterior generators have quantum degree 0, here internal degree -2, and its centre is 0; any module and any operator. -/
structure IsLefschetz {V : Type} [AddCommGroup V] [Module k V] (P : ℤ → ℤ → ℤ → Submodule k V)
    (γ : ℤ) (F : Module.End k V) : Prop where
  even : ∀ a j b : ℤ, P a j b ≠ ⊥ → Even (a + 2 * j - γ)
  mem : ∀ a j b : ℤ, ∀ v ∈ P a j b, F v ∈ P (a + 4) j (b - 2)
  bijOn : ∀ (m : ℕ) (a j b : ℤ), a + 2 * j = γ - 2 * m →
    Set.BijOn ⇑(F ^ m) (P a j b) (P (a + 4 * m) j (b - 2 * m))

/-- The y-ified homology of a twisted action is **Lefschetz**: on it the second tautological
operator `F 2` has the hard Lefschetz property, with the number of cycles of the permutation minus
the number of strands as its centre.

See more: ghm-tautological-classes-symmetry p.6
See more: ghm-tautological-classes-symmetry p.44
See more: ghm-tautological-classes-symmetry p.36
Convention: `R` chooses a strand on every cycle to write `F 2`, which does not depend on it; the centre is the shift `c - n` of p.36, for a braid on `n` strands whose closure has `c` components. -/
def IsLefschetzAction {n : ℕ} {M : Soergel.BimoduleComplex k n} {σ : Equiv.Perm (Fin n)}
    (T : Soergel.TwistedAction M σ) : Prop :=
  ∀ (R : Quotient (Equiv.Perm.SameCycle.setoid σ) → Fin n) (hR : ∀ c, Quotient.mk _ (R c) = c),
    IsLefschetz T.homologyPiece (Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ)) - n)
      (T.tautologicalHomology R hR 2)

end Published3.Soergel
