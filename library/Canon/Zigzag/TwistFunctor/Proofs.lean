import Canon.Zigzag.TwistFunctor.Statements
import Canon.Lemmas.Zigzag.Descent
import Canon.Lemmas.Zigzag.Exactness
import Canon.Lemmas.Zigzag.Faithful.Action
import Canon.Lemmas.Zigzag.TwistShift

/-!
# The faithful braid group action of the zigzag algebra: proofs

The splittings of the tensor functors give the braid relations and inverses of the twists, and
the anchors read off their homology show that the action is faithful.
-/

universe u

open CategoryTheory

namespace ZigzagAlgebra

/-- **Khovanov–Seidel, Proposition 2.4, Theorem 2.5 and Corollary 1.2.** The twists on the bounded
derived category of finitely generated graded `A_m`-modules are exact equivalences that satisfy
the braid relations, and the action of the braid group is faithful.

Route: the twists are exact and commute with shifts by
`ZigzagAlgebra.exists_twist_isTriangulated`. Proposition 2.4 is
`ZigzagAlgebra.isEquivalence_twist` on `ZigzagAlgebra.inverseSplitting`, and Theorem 2.5 is
`ZigzagAlgebra.nonempty_twist_comm` with `ZigzagAlgebra.isZero_projectiveTensor_comp` and
`ZigzagAlgebra.nonempty_twist_braid` with `ZigzagAlgebra.braidSplitting`. Departures: the
decompositions of tensor products of complexes of bimodules are carried out as cancellations in
mapping cones of functors, and faithfulness is deduced without curves, so that Theorem 1.1 on
geometric intersection numbers and the lemma by which these detect the identity braid are not used:
the homology of the images of the sum of the simple modules has anchors
(`Anchor.System.eq_one_of_fraction`), and a braid is a fraction of positive braids by Garside
(`Braid.exists_garside_pow_mul_mem`), which gives `ZigzagAlgebra.mk_eq_one_of_wordFunctor_iso`. -/
theorem twist_faithful_braidGroup_action_proved (k : Type u) [Field k] (m : ℕ) (hm : 1 ≤ m) :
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
        Braid.BraidGroup.mk (m + 1) (FreeGroup.mk w) = 1) :=
  have hcomm : ∀ i j : Fin m, (i : ℕ) + 2 ≤ j →
      Nonempty (twist (k := k) i ⋙ twist j ≅ twist j ⋙ twist i) := fun i j hij =>
    nonempty_twist_comm i j
      (isZero_projectiveTensor_comp (Fin.ne_of_val_ne (by omega)) (by omega))
      (isZero_projectiveTensor_comp (Fin.ne_of_val_ne (by omega)) (by omega))
  have hbraid : ∀ i j : Fin m, (i : ℕ) + 1 = j →
      Nonempty (twist (k := k) i ⋙ twist j ⋙ twist i ≅ twist j ⋙ twist i ⋙ twist j) :=
    fun i j hij =>
      nonempty_twist_braid i j (braidSplitting (Or.inl hij)) (braidSplitting (Or.inr hij))
  ⟨fun i => ⟨isEquivalence_twist (coevalTensor i) (coevaluation i) i (inverseSplitting i),
      exists_twist_isTriangulated i⟩,
    hcomm, hbraid, fun e he => wordFunctor_faithful_of_relations hm hcomm hbraid e he⟩

end ZigzagAlgebra
