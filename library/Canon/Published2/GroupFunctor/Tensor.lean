/-
The tensor product of two representations of a group functor, and the trivial representations.
-/
import Canon.Lemmas.Links2.GroupFunctor.TensorEnd
import Canon.Published2.GroupFunctor.Rep

/-!
# Tensor products of representations

Let `G` be a group functor over a commutative ring `k`.  A point `g` of `G(R)` acts on the tensor
product of two representations `V` and `W` through both factors: `R ⊗ (V ⊗ W)` is the tensor
product over `R` of `R ⊗ V` and `R ⊗ W`, and `g` sends `x ⊗ y` to `g x ⊗ g y`.

## Main definitions

* `Published2.GroupFunctor.Rep.trivial G V`: the trivial action on a module.
* `Published2.GroupFunctor.Rep.tensorObj V W`: the tensor product of two representations.
-/

universe u

open CategoryTheory TensorProduct

noncomputable section

namespace Published2.GroupFunctor.Rep

variable {k : Type u} [CommRing k] {G : CommAlgCat.{u} k ⥤ GrpCat.{u}}

variable (G) in
/-- The **trivial representation** of `G` on the module `V`: every point acts as the identity.

See more: Ciappara, Williamson, Lectures on the geometry and modular representation theory of algebraic
groups, arXiv:2004.14791, Examples 2.9(1); Remark 2.5; Löh, Group Cohomology & Bounded Cohomology -/
def trivial (V : Type u) [AddCommGroup V] [Module k V] : Rep G where
  carrier := V
  ρ := representationOfEnd (fun _ => 1) fun φ _ v => congrArg (· ⊗ₜ v) (map_one φ.hom).symm

theorem trivial_act (V : Type u) [AddCommGroup V] [Module k V] (R : CommAlgCat.{u} k)
    (g : G.obj R) : (trivial G V).act R g = 1 := rfl

/-- The **tensor product of two representations** `V` and `W` of `G`: the module `V ⊗ W` with the
action through both factors, in which `g` in `G(R)` sends the tensor product over `R` of `x` in
`R ⊗ V` and `y` in `R ⊗ W` to that of `g x` and `g y`.

Original citation: Jantzen, Representations of Algebraic Groups.
See more: Takeuchi, A Short Course on Quantum Matrices, Definition 7.4 -/
def tensorObj (V W : Rep G) : Rep G where
  carrier := V ⊗[k] W
  ρ := representationOfEnd (fun R => tensorEnd (V.act R) (W.act R)) fun {R S} φ g t => by
    induction t using TensorProduct.induction_on with
    | zero => simp only [tmul_zero, map_zero]
    | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
    | tmul v w =>
      have h : ∀ A : Type u, [CommRing A] → [Algebra k A] →
          (1 : A) ⊗ₜ[k] (v ⊗ₜ[k] w) = baseMul (1 ⊗ₜ v) (1 ⊗ₜ w) := fun A _ _ => by
        rw [baseMul_tmul, one_mul]
      rw [h, h, tensorEnd_baseMul, tensorEnd_baseMul, act_map, act_map, rTensor_baseMul]

theorem tensorObj_act (V W : Rep G) (R : CommAlgCat.{u} k) (g : G.obj R) (x : R ⊗[k] V)
    (y : R ⊗[k] W) : (tensorObj V W).act R g (baseMul x y) = baseMul (V.act R g x) (W.act R g y) :=
  tensorEnd_baseMul ..

end Published2.GroupFunctor.Rep
