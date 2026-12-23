/-
The Temperley–Lieb category with a loop value, and the Temperley–Lieb algebras as its
endomorphism rings.
-/
import Canon.TemperleyLieb.Compose
import Canon.Lemmas.TemperleyLieb.ComposeLaws
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.Algebra.Category.AlgCat.Basic

namespace TemperleyLiebB

open CategoryTheory

universe u

/-- The Temperley–Lieb category over a commutative ring `k` with loop value `δ`. Its objects are
the natural numbers; a morphism from `m` to `n` is a formal `k`-linear combination of diagrams
with `m` points on the bottom and `n` points on the top; the identity of `n` is the diagram of
`n` vertical strands; composition stacks diagrams and replaces each closed loop by `δ`.

See more: kuperberg-spiders p.6
Convention: the object `n` is a row of `n` points; in `f ≫ g` the diagrams of `g` are placed above those of `f`; the loop value `δ` is the parameter `a` of the source's spider, and the coefficients lie in any commutative ring `k`. -/
noncomputable def TLCat (k : Type u) [CommRing k] (δ : k) : Cat.{u, 0} :=
  @Cat.of ℕ
    { Hom := fun m n => Diagram m n →₀ k
      id := fun n => Finsupp.single (Diagram.id n) 1
      comp := fun f g => compose δ f g
      id_comp := compose_id_left δ
      comp_id := compose_id_right δ
      assoc := compose_assoc δ }

/-- The natural number `n` as an object of the Temperley–Lieb category. -/
def TLCat.obj (k : Type u) [CommRing k] (δ : k) (n : ℕ) : TLCat k δ :=
  n

variable {k : Type u} [CommRing k] {δ : k}

noncomputable instance : Preadditive (TLCat k δ) where
  homGroup m n := (Finsupp.instAddCommGroup : AddCommGroup (Diagram m n →₀ k))
  add_comp := fun m n p (f f' : Diagram m n →₀ k) (g : Diagram n p →₀ k) =>
    LinearMap.map_add₂ (compose _) f f' g
  comp_add := fun m n p (f : Diagram m n →₀ k) (g g' : Diagram n p →₀ k) =>
    map_add (compose _ f) g g'

noncomputable instance : Linear k (TLCat k δ) where
  homModule m n := (Finsupp.module (Diagram m n) k : Module k (Diagram m n →₀ k))
  smul_comp := fun m n p (r : k) (f : Diagram m n →₀ k) (g : Diagram n p →₀ k) =>
    LinearMap.map_smul₂ (compose _) r f g
  comp_smul := fun m n p (f : Diagram m n →₀ k) (r : k) (g : Diagram n p →₀ k) =>
    map_smul (compose _ f) r g

/-- The Temperley–Lieb algebra on `n` strands over `k` with loop value `δ`: the endomorphism
algebra of `n` in the Temperley–Lieb category. Its elements are the formal `k`-linear
combinations of diagrams with `n` points on the bottom and `n` points on the top; the product
stacks diagrams and replaces each closed loop by `δ`, and the unit is the diagram of `n`
vertical strands.

See more: ridout-saint-aubin-temperley-lieb p.4
Convention: in a product `x * y` the diagrams of `x` are placed above those of `y`, where the source draws them from left to right; the ground field `ℂ` of the source is any commutative ring `k`, and `n = 0` is allowed. -/
noncomputable def TL (k : Type u) [CommRing k] (δ : k) (n : ℕ) : AlgCat.{u} k :=
  AlgCat.of k (End (TLCat.obj k δ n))

end TemperleyLiebB
