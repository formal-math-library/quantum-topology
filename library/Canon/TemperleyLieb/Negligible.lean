/-
The negligible morphisms of the Temperley–Lieb category as ideals: the annihilator ideal of
the Markov trace in each Temperley–Lieb algebra and the quotient category of the
Temperley–Lieb category by the negligible morphisms.
-/
import Canon.TemperleyLieb.MarkovTrace
import Canon.Lemmas.TemperleyLieb.MarkovTrace
import Mathlib.CategoryTheory.Quotient.Linear
import Mathlib.CategoryTheory.Quotient.Preadditive
import Mathlib.RingTheory.TwoSidedIdeal.Operations

namespace TemperleyLiebB

open CategoryTheory

universe u

variable (k : Type u) [CommRing k] (δ : k)

/-- The annihilator ideal `Neg_n` of the Markov trace form on the single algebra `TL_n`, also
called the radical of the trace form: the elements `x` with `tr (x * y) = 0` for every `y` of
`TL_n`, a two-sided ideal. It is the intersection with `TL_n` of the tensor ideal of negligible
morphisms of the Temperley–Lieb category, its component at the pair of objects `(n, n)`.

See more: standard textbooks
Convention: `x` is in the ideal when the Markov trace of `x * y` vanishes for all `y` in `TL_n`: the annihilator ideal of the trace, in the terms of Tuba and Wenzl for another tower of algebras; only the component at one object `n` of the category's ideal of negligible morphisms, not that whole ideal. -/
noncomputable def negligibleIdeal (n : ℕ) : TwoSidedIdeal (TL k δ n) :=
  TwoSidedIdeal.mk' {x | IsNegligible k δ (x : TLCat.obj k δ n ⟶ TLCat.obj k δ n)}
    isNegligible_zero (fun hx hy => hx.add hy) (fun hx => hx.neg)
    (fun {x _} hy => hy.comp_right x) (fun {_ y} hx => hx.comp_left y)

/-- The relation on the morphisms of the Temperley–Lieb category under which two morphisms `f`
and `g` with the same source and target are related when their difference is negligible, that
is, when `f` and `g` have the same trace pairing with every morphism in the opposite direction.
The quotient category of the Temperley–Lieb category by this relation, Mathlib's
`CategoryTheory.Quotient`, is the quotient `TL / Neg` by the negligible morphisms.

See more: sawin-roots-of-unity p.25
Convention: the category of the source is here the Temperley–Lieb category and its quantum trace the Markov trace; that the traces of `h f` and `h g` agree for all `h` is written as: the difference `f - g` is negligible. -/
def negligibleRel : HomRel (TLCat k δ) :=
  fun _ _ f g => IsNegligible k δ (f - g)

instance negligibleRel.congruence : Congruence (negligibleRel k δ) where
  equivalence :=
    { refl := fun f => by
        unfold negligibleRel
        rw [sub_self]
        exact isNegligible_zero
      symm := fun {f g} h => by
        unfold negligibleRel at h ⊢
        rw [← neg_sub]
        exact h.neg
      trans := fun {f g h} h₁ h₂ => by
        unfold negligibleRel at h₁ h₂ ⊢
        rw [← sub_add_sub_cancel f g h]
        exact h₁.add h₂ }
  comp_left := by
    intro _ _ _ f g g' h
    have h' : IsNegligible k δ (g - g') := h
    show IsNegligible k δ (f ≫ g - f ≫ g')
    rw [← Preadditive.comp_sub]
    exact h'.comp_left f
  comp_right := by
    intro _ _ _ f f' g h
    have h' : IsNegligible k δ (f - f') := h
    show IsNegligible k δ (f ≫ g - f' ≫ g)
    rw [← Preadditive.sub_comp]
    exact h'.comp_right g

/-- The relation `negligibleRel` is compatible with sums. -/
theorem negligibleRel.add ⦃a b : TLCat k δ⦄ (f₁ f₂ g₁ g₂ : a ⟶ b) (h : negligibleRel k δ f₁ f₂)
    (h' : negligibleRel k δ g₁ g₂) : negligibleRel k δ (f₁ + g₁) (f₂ + g₂) := by
  unfold negligibleRel at h h' ⊢
  rw [add_sub_add_comm]
  exact h.add h'

/-- The relation `negligibleRel` is compatible with scalar multiples. -/
theorem negligibleRel.smul (r : k) ⦃a b : TLCat k δ⦄ (f₁ f₂ : a ⟶ b)
    (h : negligibleRel k δ f₁ f₂) : negligibleRel k δ (r • f₁) (r • f₂) := by
  unfold negligibleRel at h ⊢
  rw [← smul_sub]
  exact h.smul r

noncomputable instance negligibleRel.preadditive :
    Preadditive (Quotient (negligibleRel k δ)) :=
  Quotient.preadditive _ (negligibleRel.add k δ)

instance negligibleRel.functor_additive : (Quotient.functor (negligibleRel k δ)).Additive :=
  Quotient.functor_additive _ _

noncomputable instance negligibleRel.linear : Linear k (Quotient (negligibleRel k δ)) :=
  Quotient.linear k _ (negligibleRel.smul k δ)

end TemperleyLiebB
