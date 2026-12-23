import Canon.Lemmas.Links2.GroupFunctor.OrbitMap
import Canon.Published2.GroupFunctor.Restrict

/-!
# Frobenius reciprocity for an affine group scheme

Let `G = Spec O` be an affine group scheme over `k` and `P` a `k`-module. The elements of `O ⊗ P`
are the functions on `G` with values in `P`. A linear map `φ` from a representation `W` of `G` to
`P` turns a vector `w` of `W` into the function `x ↦ φ (x w)`, whose value at the identity of `G` is
`φ w`. By Frobenius reciprocity this is a bijection from the linear maps `W → P` to the maps of
representations from `W` to the functions, on which `G` acts by translation; and `φ` respects the
action of a subgroup if and only if the functions do.

## Main definitions

* `Published2.GroupFunctor.Rep.orbitMap α β φ`: it takes `w` to the function `x ↦ φ (x w)`.
* `Published2.GroupFunctor.Rep.evalOne O P`: the value of a function at the identity.
-/

universe u

noncomputable section

namespace Published2.GroupFunctor.Rep

open CategoryTheory TensorProduct AffineGroup

variable {k : Type u} [CommRing k] {O : Type u} [CommRing O] [HopfAlgebra k O]
  {H : CommAlgCat.{u} k ⥤ GrpCat.{u}}

/-- The **orbit map** of Frobenius reciprocity. Let `W` be a representation of `G = Spec O`, let the
group functor `H` act on it through `α`, and let the linear map `φ` from `W` to a representation `P`
of `H` respect this action. The orbit map takes a vector `w` to the function `x ↦ φ (x w)` on `G`
with values in `P`. It respects the action of `H` on `W` through `β` if `h` sends a function `F` to
the function `x ↦ h F (α(h)⁻¹ x β(h))`.

See more: Riche, Lectures on modular representation theory of reductive algebraic groups
Convention: a standard treatment has the functions `x ↦ φ (x⁻¹ w)`, for a map `φ` that respects a subgroup, and they lie in the representation induced from it; up to the inversion of `G` this is the case that `H` is the product of the subgroup and `G`, with its projections `α` and `β`. -/
def orbitMap (α β : H ⟶ points k O) {W : Rep (points k O)} {P : Rep H}
    (φ : (restrict α).obj W ⟶ P) : (restrict β).obj W ⟶ tensorObj (regular α β) P :=
  ⟨orbitFunction W (Hom.toLinearMap φ), fun R h => hom_ext_one_tmul fun w =>
    endMul_orbitFunction α (Hom.toLinearMap φ) φ.2 R h (β.app R h) w⟩

variable (O) in
/-- The **value at the identity** of a function on `G = Spec O` with values in the module `P`, as a
linear map: it takes `f ⊗ p` to the product of `p` and the value of `f` at the identity, which the
counit of `O` gives. It inverts Frobenius reciprocity: a map of representations from `W` to the
functions is the orbit map of the linear map that takes `w` to the value of its image at the
identity.

See more: Riche, Lectures on modular representation theory of reductive algebraic groups
Convention: for all functions; a standard treatment restricts the map to the functions of an induced representation. -/
def evalOne (P : Type u) [AddCommGroup P] [Module k P] : O ⊗[k] P →ₗ[k] P :=
  (TensorProduct.lid k P).toLinearMap ∘ₗ (Coalgebra.counit (R := k) (A := O)).rTensor P

end Published2.GroupFunctor.Rep
