import Canon.TemperleyLieb.Category

/-!
# Morphisms fixed by an element of a Temperley–Lieb algebra

An element `P` of the Temperley–Lieb algebra on `m` strands can be placed below the morphisms that
start at `m` points. For an idempotent `P`, such as a Jones–Wenzl idempotent, the morphisms that do
not change are those that start at the image of `P`.

## Main definitions

* `Published2.TemperleyLieb.fixedMorphisms P n`: the morphisms from `m` to `n` points fixed by `P`.
-/

namespace Published2.TemperleyLieb

open CategoryTheory TemperleyLiebB

universe u

/-- The morphisms of the Temperley–Lieb category from `m` to `n` points that do not change when the
element `P` of the Temperley–Lieb algebra on `m` strands is placed below them. They form a module
over the endomorphisms of `n`, that is, over the algebra on `n` strands, which acts by stacking on
top.

See more: standard textbooks -/
noncomputable def fixedMorphisms {k : Type u} [CommRing k] {δ : k} {m : ℕ} (P : TL k δ m) (n : ℕ) :
    Submodule (End (TLCat.obj k δ n)) (TLCat.obj k δ m ⟶ TLCat.obj k δ n) where
  carrier := {x | (P : TLCat.obj k δ m ⟶ TLCat.obj k δ m) ≫ x = x}
  add_mem' hx hy := (Preadditive.comp_add _ _ _ _ _ _).trans (congrArg₂ (· + ·) hx hy)
  zero_mem' := Limits.comp_zero
  smul_mem' a x hx := (Category.assoc _ x a).symm.trans (congrArg (· ≫ a) hx)

end Published2.TemperleyLieb
