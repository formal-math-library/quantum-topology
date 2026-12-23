import Mathlib.CategoryTheory.Monoidal.Bimod

/-!
# Twisted bimodules

Let `A` and `B` be algebras in a monoidal category and `N` an `A`-`B`-bimodule.  An endomorphism `σ`
of the algebra `A` gives another left action of `A` on `N`: first `σ` is applied, and then the
result acts.  With this left action and the old right action `N` is the twisted bimodule.

## Main definitions

* `Published2.twistedBimodule σ N`: the bimodule `N` with its left action twisted by `σ`.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj

namespace Published2

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A B : Mon C}

/-- The **twisted bimodule** of an `A`-`B`-bimodule `N` and an endomorphism `σ` of the algebra `A`:
the object `N` with the same right action of `B`, and with the left action `a · n = σ(a) n`, which
is `σ` followed by the left action of `A`.

See more: bpw-quantum-link-homology p.45
Convention: for bimodules over algebras in a monoidal category; the source twists left modules over a ring by an automorphism. -/
def twistedBimodule (σ : A ⟶ A) (N : Bimod A B) : Bimod A B where
  X := N.X
  actLeft := σ.hom ▷ N.X ≫ N.actLeft
  one_actLeft := by
    rw [← comp_whiskerRight_assoc, IsMonHom.one_hom, N.one_actLeft]
  left_assoc := by
    rw [← comp_whiskerRight_assoc, IsMonHom.mul_hom, comp_whiskerRight_assoc, N.left_assoc,
      tensorHom_def']
    simp [whisker_exchange_assoc]
  actRight := N.actRight
  middle_assoc := by
    simp [whisker_exchange_assoc]

end Published2
