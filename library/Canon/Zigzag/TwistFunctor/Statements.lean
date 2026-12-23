import Canon.Braid.Basic
import Canon.Zigzag.TwistFunctor

/-!
# The faithful braid group action of the zigzag algebra

The functors `R_i ⊗ -` on the bounded derived category of finitely generated graded modules over
the zigzag algebra `A_m` are exact equivalences and satisfy the braid relations; the resulting
action of the braid group on `m + 1` strands is faithful.
-/

universe u

open CategoryTheory

namespace ZigzagAlgebra

/-- The theorem of Khovanov and Seidel: for a field `k` and `m ≥ 1` each `twist i` is an exact
autoequivalence of the bounded derived category of finitely generated graded `A_m`-modules, and
they satisfy the braid relations up to natural isomorphism. For equivalences with these functors
a word acts through concatenation, two words representing the same braid act by isomorphic
functors, and a word acting by a functor isomorphic to the identity represents the trivial
braid; so the action of `B_{m+1}` is a faithful group homomorphism.

Catalogue: qt-thm-w-khovanovseidel-faithful-braid-group-action-via-t
First proved or stated (we believe): Rouquier, Zimmermann (2003), Picard groups for derived module categories [braid relations, faithfulness for m=2]; Khovanov, Seidel (2002), Quivers, Floer cohomology, and braid group actions [faithfulness over Z, related algebra]; Seidel, Thomas (2001), Braid group actions on derived categories of coherent sheaves [faithfulness over a field, dg modules]. -/
theorem twist_faithful_braidGroup_action (k : Type u) [Field k] (m : ℕ) (hm : 1 ≤ m) :
    (∀ i : Fin m, (twist (k := k) i).IsEquivalence ∧
      ∃ _ : (twist (k := k) i).CommShift ℤ, (twist (k := k) i).IsTriangulated) ∧
    (∀ i j : Fin m, (i : ℕ) + 2 ≤ j →
      Nonempty (twist (k := k) i ⋙ twist j ≅ twist j ⋙ twist i)) ∧
    (∀ i j : Fin m, (i : ℕ) + 1 = j →
      Nonempty (twist (k := k) i ⋙ twist j ⋙ twist i ≅ twist j ⋙ twist i ⋙ twist j)) ∧
    ∀ e : Fin m → (BoundedDerived k m ≌ BoundedDerived k m),
      (∀ i, Nonempty ((e i).functor ≅ twist i)) →
      (∀ w w', Nonempty (wordFunctor e (w ++ w') ≅ wordFunctor e w' ⋙ wordFunctor e w)) ∧
      (∀ w w', Braid.BraidGroup.mk (m + 1) (FreeGroup.mk w) =
          Braid.BraidGroup.mk (m + 1) (FreeGroup.mk w') →
        Nonempty (wordFunctor e w ≅ wordFunctor e w')) ∧
      (∀ w, Nonempty (wordFunctor e w ≅ 𝟭 (BoundedDerived k m)) →
        Braid.BraidGroup.mk (m + 1) (FreeGroup.mk w) = 1) := sorry

end ZigzagAlgebra
