/-
Morphisms of type DA bimodules over the algebras of slices.
-/
import Canon.BorderedKnot.Bimodule

/-!
# Morphisms of type DA bimodules

A morphism `X → Y` of type DA bimodules is a sequence of maps which take an element of `X` and any
number of elements of the incoming algebra to the tensor product of the outgoing algebra and `Y`.
The morphisms form a complex over the field with two elements, and they can be composed.

## Main definitions

* `Published2.DABimodule.morphisms X Y`: the space of morphisms.
* `Published2.DABimodule.differential h`: the differential of a morphism.
* `Published2.DABimodule.comp g f`: the composition of two morphisms.
* `Published2.DABimodule.identity X`: the identity morphism.
-/

namespace Published2.DABimodule

open BorderedKnot

variable {m₂ k₂ m₁ k₁ : ℕ} {S₂ S₁ : Finset ℕ}

/-- Families of maps from `X` to `Y`, written on generators and pure elements: `h x as y` is the
coefficient of `y` in the value at the generator `x` and the inputs `as`. -/
abbrev MapFamily (X Y : DAOperations m₂ k₂ S₂ m₁ k₁ S₁) : Type :=
  X.Gen → List (PureElement m₁ k₁ S₁) → Y.Gen → SliceAlgebra m₂ k₂ S₂

/-- The space of morphisms from the type DA bimodule `X` to the type DA bimodule `Y`: the sequences
of maps `h¹ : X ⊗ B ⊗ ⋯ ⊗ B → A ⊗ Y` of bimodules over the rings of idempotents, `B` being the
incoming and `A` the outgoing algebra.

See more: ozsvath-szabo-kauffman-states-bordered p.18
Convention: the maps are written on generators and pure elements; the tensor products over the rings of idempotents make the inputs composable and put the outputs between the idempotents of the two generators. -/
def morphisms (X Y : DAOperations m₂ k₂ S₂ m₁ k₁ S₁) : Submodule (ZMod 2) (MapFamily X Y) where
  carrier := {h | ∀ x as y, (h x as y ≠ 0 → DAOperations.Composable (X.right x) as (Y.right y)) ∧
    SliceAlgebra.idempotent (X.left x) * h x as y * SliceAlgebra.idempotent (Y.left y) = h x as y}
  zero_mem' := by simp
  add_mem' {h h'} hh hh' x as y := by
    refine ⟨fun hne => ?_, ?_⟩
    · by_cases h0 : h x as y = 0
      · exact (hh' x as y).1 fun h0' => hne (by simp [h0, h0'])
      · exact (hh x as y).1 h0
    · rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, mul_add, add_mul, (hh x as y).2, (hh' x as y).2]
  smul_mem' c h hh := by
    obtain rfl | rfl : c = 0 ∨ c = 1 := by decide +revert
    · simp
    · rwa [one_smul]

variable {X Y Z : DAOperations m₂ k₂ S₂ m₁ k₁ S₁}

/-- The composition of the morphisms `f : X → Y` and `g : Y → Z`: the inputs are divided into a
first part, on which `f` acts, and a second part, on which `g` acts, and the two outputs are
multiplied.

See more: ozsvath-szabo-kauffman-states-bordered p.19 -/
noncomputable def comp (g : MapFamily Y Z) (f : MapFamily X Y) : MapFamily X Z := fun x as z =>
  ∑ j ∈ Finset.range (as.length + 1), ∑ y : Y.Gen, f x (as.take j) y * g y (as.drop j) z

/-- The part of the differential of a morphism which comes from the algebras: the differential of
the output, the differentials of the inputs and the products of neighbouring inputs. -/
noncomputable def boundary (h : MapFamily X Y) : MapFamily X Y := fun x as y =>
  SliceAlgebra.differential (h x as y) +
    (∑ j : Fin as.length, SliceAlgebra.extend (fun b => h x (as.set (j : ℕ) b) y)
      (SliceAlgebra.differential (SliceAlgebra.basisElem as[(j : ℕ)]))) +
    ∑ j : Fin (as.length - 1),
      SliceAlgebra.extend (fun b => h x (as.take (j : ℕ) ++ b :: as.drop ((j : ℕ) + 2)) y)
        (SliceAlgebra.basisElem (as[(j : ℕ)]'(by omega)) *
          SliceAlgebra.basisElem (as[(j : ℕ) + 1]'(by omega)))

/-- The differential of a morphism `h : X → Y`: the part that comes from the algebras, and the
composites of `h` with the operations of `X` and of `Y`.

See more: ozsvath-szabo-kauffman-states-bordered p.18 -/
noncomputable def differential (h : MapFamily X Y) : MapFamily X Y :=
  boundary h + comp h X.op + comp Y.op h

open Classical in
/-- The identity morphism of `X`: without inputs it takes each generator to itself, and with inputs
it is zero.

See more: standard textbooks -/
noncomputable def identity (X : DAOperations m₂ k₂ S₂ m₁ k₁ S₁) : MapFamily X X := fun x as y =>
  if as = [] ∧ x = y then SliceAlgebra.idempotent (X.left x) else 0

end Published2.DABimodule
