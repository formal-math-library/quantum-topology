/-
The Serre functor on morphisms.
-/
import Canon.Published.SerreDuality.SerreTrace

/-!
# The Serre functor on morphisms

The value of the Serre functor at an object `P` of a linear category is an object `Z` with a Serre
trace, a functional on `Hom(P, Z)`.  A morphism between two such objects induces a morphism between
the values, and the Serre traces determine it.

## Main definitions

* `Published.SerreDuality.serreMap t ht' f`: the value of the Serre functor at a morphism `f`.
-/

namespace Published.SerreDuality

open CategoryTheory

/-- The **Serre functor on morphisms**: let `Z` and `Z'` be the values of the Serre functor at `P`
and `P'`, with the Serre traces `t` and `t'`.  A morphism `f : P ⟶ P'` is sent to the morphism
`S f : Z ⟶ Z'` with `t' (h ≫ S f) = t (f ≫ h)` for every `h : P' ⟶ Z`; there is exactly one.

See more: rouquier-2-kac-moody p.14
See more: standard notion (Reiten, Van den Bergh, Noetherian hereditary abelian categories satisfying Serre
duality, arXiv:math/9911242, Proposition I.1.4 (after Bondal, Kapranov, 1989))
See more: standard notion (Reiten, Van den Bergh, Noetherian hereditary abelian categories satisfying Serre duality, Proposition I.1.4)
Convention: only `t'` has to be a Serre trace, `t` may be any functional on `Hom(P, Z)`. -/
noncomputable def serreMap {k C : Type*} [CommRing k] [Category* C] [Preadditive C] [Linear k C]
    {P P' Z Z' : C} (t : Module.Dual k (P ⟶ Z)) {t' : Module.Dual k (P' ⟶ Z')}
    (ht' : IsSerreTrace t') (f : P ⟶ P') : Z ⟶ Z' :=
  (Equiv.ofBijective _ (ht' Z)).symm (t ∘ₗ Linear.leftComp k Z f)

end Published.SerreDuality
