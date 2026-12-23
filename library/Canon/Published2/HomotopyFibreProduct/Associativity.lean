/-
Associativity of homotopy fibre products.
-/
import Canon.Lemmas.HigherCat.HomotopyFiberProduct

/-!
# Associativity of homotopy fibre products

For maps `A ⟶ B ⟵ C ⟶ D ⟵ E` of spaces the two ways to form an iterated homotopy fibre product
agree: a point of either is a triple of points of `A`, `C` and `E` with two paths, one in `B` and
one in `D`.

## Main definitions

* `Published2.HomotopyFibreProduct.assoc f g h k`: the isomorphism
  `(A ×ʰ_B C) ×ʰ_D E ≅ A ×ʰ_B (C ×ʰ_D E)`.
-/

universe u

open CategoryTheory HigherCat

namespace Published2.HomotopyFibreProduct

variable {A B C D E : SSet.{u}}

/-- The *associativity isomorphism* `(A ×ʰ_B C) ×ʰ_D E ≅ A ×ʰ_B (C ×ʰ_D E)` of homotopy fibre
products of spaces, for maps `f : A ⟶ B`, `g : C ⟶ B`, `h : C ⟶ D` and `k : E ⟶ D`.  Points `a`, `c`
and `e` with a path `γ` from `f a` to `g c` and a path `δ` from `h c` to `k e` are only bracketed
differently: the isomorphism sends `((a, c, γ), e, δ)` to `(a, (c, e, δ), γ)`.

See more: standard textbooks
Convention: spaces are simplicial sets and the homotopy fibre product is the path space model, for which the two sides are isomorphic and not only homotopy equivalent. -/
noncomputable def assoc (f : A ⟶ B) (g : C ⟶ B) (h : C ⟶ D) (k : E ⟶ D) :
    hoPullback (hoPullback.snd f g ≫ h) k ≅ hoPullback f (hoPullback.fst h k ≫ g) where
  hom := hoPullback.mk (hoPullback.fst _ k ≫ hoPullback.fst f g)
    (hoPullback.mk (hoPullback.fst _ k ≫ hoPullback.snd f g) (hoPullback.snd _ k)
      (hoPullback.path _ k) (by simp [← hoPullback.condition₀]) (by simp [hoPullback.condition₁]))
    (hoPullback.fst _ k ≫ hoPullback.path f g) (by simp [hoPullback.condition₀])
    (by simp [hoPullback.condition₁])
  inv := hoPullback.mk
    (hoPullback.mk (hoPullback.fst f _) (hoPullback.snd f _ ≫ hoPullback.fst h k)
      (hoPullback.path f _) (by simp [hoPullback.condition₀]) (by simp [← hoPullback.condition₁]))
    (hoPullback.snd f _ ≫ hoPullback.snd h k) (hoPullback.snd f _ ≫ hoPullback.path h k)
    (by simp [hoPullback.condition₀]) (by simp [hoPullback.condition₁])
  hom_inv_id := by
    refine hoPullback.hom_ext (hoPullback.hom_ext ?_ ?_ ?_) ?_ ?_ <;> simp
  inv_hom_id := by
    refine hoPullback.hom_ext ?_ (hoPullback.hom_ext ?_ ?_ ?_) ?_ <;> simp

end Published2.HomotopyFibreProduct
