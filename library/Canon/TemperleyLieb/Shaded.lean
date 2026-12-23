/-
The Temperley–Lieb algebras with two loop values: closed loops around shaded and around unshaded
regions are replaced by different scalars.
-/
import Canon.TemperleyLieb.ShadedCompose
import Canon.Lemmas.TemperleyLieb.ShadedStack
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.Algebra.Category.AlgCat.Basic
import Mathlib.LinearAlgebra.Finsupp.VectorSpace

namespace TemperleyLiebB

open CategoryTheory

universe u

/-- The Temperley–Lieb category over a commutative ring `k` with two loop values. Its objects are
the natural numbers; a morphism from `m` to `n` is a formal `k`-linear combination of diagrams
with `m` points on the bottom and `n` points on the top; the identity of `n` is the diagram of
`n` vertical strands; composition stacks diagrams and replaces each closed loop of the first
kind by `δ₁` and each closed loop of the second kind by `δ₂`. -/
noncomputable def ShadedTLCat (k : Type u) [CommRing k] (δ₁ δ₂ : k) : Cat.{u, 0} :=
  @Cat.of ℕ
    { Hom := fun m n => Diagram m n →₀ k
      id := fun n => Finsupp.single (Diagram.id n) 1
      comp := fun f g => shadedCompose δ₁ δ₂ f g
      id_comp := shadedCompose_id_left δ₁ δ₂
      comp_id := shadedCompose_id_right δ₁ δ₂
      assoc := shadedCompose_assoc δ₁ δ₂ }

/-- The natural number `n` as an object of the Temperley–Lieb category with two loop values. -/
def ShadedTLCat.obj (k : Type u) [CommRing k] (δ₁ δ₂ : k) (n : ℕ) : ShadedTLCat k δ₁ δ₂ :=
  n

variable {k : Type u} [CommRing k] {δ₁ δ₂ : k}

noncomputable instance : Preadditive (ShadedTLCat k δ₁ δ₂) where
  homGroup m n := (Finsupp.instAddCommGroup : AddCommGroup (Diagram m n →₀ k))
  add_comp := fun m n p (f f' : Diagram m n →₀ k) (g : Diagram n p →₀ k) =>
    LinearMap.map_add₂ (shadedCompose _ _) f f' g
  comp_add := fun m n p (f : Diagram m n →₀ k) (g g' : Diagram n p →₀ k) =>
    map_add (shadedCompose _ _ f) g g'

noncomputable instance : Linear k (ShadedTLCat k δ₁ δ₂) where
  homModule m n := (Finsupp.module (Diagram m n) k : Module k (Diagram m n →₀ k))
  smul_comp := fun m n p (r : k) (f : Diagram m n →₀ k) (g : Diagram n p →₀ k) =>
    LinearMap.map_smul₂ (shadedCompose _ _) r f g
  comp_smul := fun m n p (f : Diagram m n →₀ k) (r : k) (g : Diagram n p →₀ k) =>
    map_smul (shadedCompose _ _ f) r g

/-- The Temperley–Lieb algebra on `n` strands over `k` with two loop values `δ₁`, `δ₂`. Its
elements are the formal `k`-linear combinations of diagrams with `n` points on the bottom and
`n` points on the top, without closed loops. The product stacks diagrams; with the regions of
the strip shaded alternately, the region to the left of all strands being unshaded, each closed
loop that appears is removed for a factor `δ₁` if the region just inside it is shaded, and for
a factor `δ₂` if that region is unshaded. The unit is the diagram of `n` vertical strands.

See more: jones-planar-algebras-i p.27
See more: jones-planar-algebras-i p.28
Convention: the leftmost region is the unshaded starting one; at its rightmost middle point `j` (from `0`) a loop has its inside between points `j - 1`, `j`, shaded iff `j` is odd: such loops get `δ₁`, so `E₁ * E₁ = δ₁ • E₁`. `x * y` has `x` on top. Any commutative ring `k`, any `δ₁`, `δ₂`; no planar map `Φ`. -/
noncomputable def ShadedTL (k : Type u) [CommRing k] (δ₁ δ₂ : k) (n : ℕ) : AlgCat.{u} k :=
  AlgCat.of k (End (ShadedTLCat.obj k δ₁ δ₂ n))

namespace ShadedTL

variable (k) (δ₁ δ₂)

/-- The basis of the Temperley–Lieb algebra with two loop values given by the diagrams. -/
noncomputable def basis (n : ℕ) : Module.Basis (Diagram n n) k (ShadedTL k δ₁ δ₂ n) :=
  Finsupp.basisSingleOne

/-- The generator of the Temperley–Lieb algebra with two loop values that joins the strands `i`
and `i + 1`, counted from `0`, for `i + 1 < n`: the basis vector of the diagram with an arc
between the bottom points `i`, `i + 1`, an arc between the top points `i`, `i + 1`, and vertical
strands elsewhere. -/
noncomputable def gen {n : ℕ} (i : ℕ) (h : i + 1 < n) : ShadedTL k δ₁ δ₂ n :=
  basis k δ₁ δ₂ n (Diagram.cupCap i h)

end ShadedTL

end TemperleyLiebB
