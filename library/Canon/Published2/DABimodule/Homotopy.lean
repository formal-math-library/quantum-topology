/-
Mapping cones and homotopy equivalence of type DA bimodules.
-/
import Canon.Published2.DABimodule.Morphism

/-!
# Homotopy equivalence of type DA bimodules

The bimodule of a piece of a knot diagram is adapted to the one-manifold that underlies the piece:
besides the Maslov grading it has a multi-grading with one value on each arc.  A homotopy
equivalence between two such bimodules respects both gradings.

A type D structure is a type DA bimodule whose incoming algebra is `B(0, 0, ∅)`, the field with two
elements.  So the definitions cover type D structures too.

## Main definitions

* `Published2.DABimodule.cone f`: the mapping cone of a morphism.
* `Published2.DABimodule.IsHomogeneous`: the homogeneous morphisms.
* `Published2.DABimodule.IsGradedMorphism`: the graded, strictly unital morphisms.
* `Published2.DABimodule.IsHomotopyEquivalent`: homotopy equivalence of adapted bimodules.
-/

namespace Published2.DABimodule

open BorderedKnot SliceAlgebra DAOperations

variable {m₂ k₂ m₁ k₁ : ℕ} {S₂ S₁ : Finset ℕ} {X Y : DAOperations m₂ k₂ S₂ m₁ k₁ S₁}

/-- The **mapping cone** of the morphism `f : X → Y`: the generators of `X`, one Maslov degree
higher, and those of `Y`, with the operations of `X` and of `Y` and with `f` from the first to the
second.

See more: standard textbooks -/
noncomputable def cone (f : MapFamily X Y) : DAOperations m₂ k₂ S₂ m₁ k₁ S₁ where
  Gen := X.Gen ⊕ Y.Gen
  fintype := inferInstance
  left := Sum.elim X.left Y.left
  right := Sum.elim X.right Y.right
  maslov := Sum.elim (fun x => X.maslov x + 1) Y.maslov
  alexander := Sum.elim X.alexander Y.alexander
  op
    | .inl x, as, .inl x' => X.op x as x'
    | .inl x, as, .inr y => f x as y
    | .inr _, _, .inl _ => 0
    | .inr y, as, .inr y' => Y.op y as y'

/-- The morphism `h : X → Y` is **homogeneous** of degree `d`: with `l` inputs it raises the Maslov
grading by `l + d`, and it respects the multi-gradings `gX` and `gY` of the generators.  Their
values on the arc of the one-manifold `W` that ends at the boundary point `p` change by the
difference of the weights of the output and of the inputs at the two ends of the arc.

See more: ozsvath-szabo-kauffman-states-bordered p.17
See more: ozsvath-szabo-kauffman-states-bordered p.45
Convention: `W` matches the boundary points, and upward points count negatively on either line, as in `DAOperations.IsAdapted`; the operations of a bimodule have degree `-1`. -/
def IsHomogeneous (W : ℕ ⊕ ℕ → ℕ ⊕ ℕ) (gX : X.Gen → ℕ ⊕ ℕ → ℚ) (gY : Y.Gen → ℕ ⊕ ℕ → ℚ) (d : ℤ)
    (h : MapFamily X Y) : Prop :=
  ∀ x as y, ∀ b : PureElement m₂ k₂ S₂, coeff (h x as y) b ≠ 0 →
    b.maslov + Y.maslov y = X.maslov x + (as.map PureElement.maslov).sum + as.length + d ∧
    ∀ p ∈ boundaryPoints m₂ m₁,
      let σ : ℕ ⊕ ℕ → ℚ := Sum.elim (fun t => if t ∈ S₂ then -1 else 1)
        fun t => if t ∈ S₁ then -1 else 1
      let w : ℕ ⊕ ℕ → ℚ := Sum.elim (fun t => b.totalWeight t) fun t => -inputWeight as t
      gX x p = gY y p + (σ p * w p + σ (W p) * w (W p)) / 2

/-- The family `h` is a **graded morphism** of degree `d` from `X` to `Y`: it is a homogeneous
morphism, and it is strictly unital, that is, it vanishes when one of its inputs is an idempotent.

See more: ozsvath-szabo-kauffman-states-bordered p.18
See more: lot-bordered-heegaard-floer p.14 -/
def IsGradedMorphism (W : ℕ ⊕ ℕ → ℕ ⊕ ℕ) (gX : X.Gen → ℕ ⊕ ℕ → ℚ) (gY : Y.Gen → ℕ ⊕ ℕ → ℚ) (d : ℤ)
    (h : MapFamily X Y) : Prop :=
  h ∈ morphisms X Y ∧ (∀ x as y, (∃ s, PureElement.idem s ∈ as) → h x as y = 0) ∧
    IsHomogeneous W gX gY d h

/-- Two type DA bimodules `X` and `Y` with multi-gradings `gX` and `gY` by the one-manifold `W` are
**homotopy equivalent**: there are homomorphisms `f : X → Y` and `g : Y → X` whose composites differ
from the identities by the differentials of morphisms `h` and `h'`.

See more: ozsvath-szabo-kauffman-states-bordered p.20
See more: lot-bordered-heegaard-floer p.15
Convention: for bimodules adapted to `W` by the given multi-gradings; all morphisms are strictly unital, as the bimodules are, and homogeneous. -/
def IsHomotopyEquivalent (W : ℕ ⊕ ℕ → ℕ ⊕ ℕ) (gX : X.Gen → ℕ ⊕ ℕ → ℚ) (gY : Y.Gen → ℕ ⊕ ℕ → ℚ) :
    Prop :=
  ∃ (f : MapFamily X Y) (g : MapFamily Y X) (h : MapFamily X X) (h' : MapFamily Y Y),
    IsGradedMorphism W gX gY 0 f ∧ IsGradedMorphism W gY gX 0 g ∧
    IsGradedMorphism W gX gX 1 h ∧ IsGradedMorphism W gY gY 1 h' ∧
    differential f = 0 ∧ differential g = 0 ∧
    comp g f = identity X + differential h ∧ comp f g = identity Y + differential h'

end Published2.DABimodule
