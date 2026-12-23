/-
The quotient prestack of group homomorphisms under conjugation.
-/
import Canon.CharacterStack.Points
import Mathlib.CategoryTheory.FiberedCategory.BasedCategory

/-!
# The quotient prestack of the space of homomorphisms

Let `G` be an affine group scheme and `Γ` a group. The character stack is the quotient of the space
of homomorphisms `Γ → G` by conjugation. Before one sheafifies, this is a quotient of the points
with values in each algebra separately.

## Main definition

* `Published2.CharacterStack.quotientPrestack k H Γ`: the quotient prestack of `Hom(Γ, G)` by `G`.
-/

open CategoryTheory AffineGroup

universe u w

noncomputable section

namespace Published2.CharacterStack

variable (k : Type u) [CommRing k] (H : Type u) [CommRing H] [HopfAlgebra k H]
  (Γ : Type w) [Group Γ]

/-- A commutative `k`-algebra `R` and a homomorphism from `Γ` to the points of `Spec H` in `R`. -/
def HomPoint : Type (max (u + 1) w) :=
  (R : CommAlgCat.{u} k) × (Γ →* Points k H R)

variable {k H Γ} in
/-- A morphism from `ρ : Γ → G(R)` to `σ : Γ → G(S)`, where `G = Spec H`: an algebra map `R → S`
with an element of `G(S)` that conjugates the image of `ρ` to `σ`. -/
def HomPoint.Hom (x y : HomPoint k H Γ) : Type u :=
  {p : (x.1 ⟶ y.1) × Points k H y.1 // ∀ γ, p.2 * Points.map p.1.hom (x.2 γ) * p.2⁻¹ = y.2 γ}

instance : Category.{u} (HomPoint k H Γ) where
  Hom := HomPoint.Hom
  id x := ⟨(𝟙 x.1, 1), fun γ => by simp⟩
  comp {x y z} φ ψ := ⟨(φ.1.1 ≫ ψ.1.1, ψ.1.2 * Points.map ψ.1.1.hom φ.1.2), fun γ => by
    rw [← ψ.2, ← φ.2]
    simp [Points.map_comp, mul_assoc]⟩
  id_comp φ := Subtype.ext (Prod.ext (Category.id_comp _) (by simp))
  comp_id φ := Subtype.ext (Prod.ext (Category.comp_id _) (by simp))
  assoc φ ψ χ := Subtype.ext (Prod.ext (Category.assoc _ _ _) (by
    simp [Points.map_comp, mul_assoc]))

/-- The quotient prestack of the space of homomorphisms from a group `Γ` to an affine group scheme
`G = Spec H` over `k` by the conjugation action of `G`. Its points over a commutative `k`-algebra
`R` are the homomorphisms `ρ : Γ → G(R)`, and the morphisms from `ρ` to `σ` are the elements `g` of
`G(R)` with `g ρ g⁻¹ = σ`. The stack associated to it is the quotient stack `Hom(Γ, G)/G`, which for
the fundamental group `Γ` of a path-connected space is the character stack of that space.

See more: ben-zvi-sakellaridis-venkatesh-relative p.152
See more: bzbj-quantum-character-varieties p.6
Convention: a prestack is given by its category of points over the category of commutative k-algebras; a morphism over an algebra map f : R → S goes from ρ to the conjugate g f(ρ) g⁻¹ by an element g of G(S). -/
def quotientPrestack : BasedCategory.{u, max (u + 1) w} (CommAlgCat.{u} k) where
  obj := HomPoint k H Γ
  p := { obj := fun x => x.1, map := fun (φ : HomPoint.Hom _ _) => φ.1.1 }

end Published2.CharacterStack
