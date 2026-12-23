/-
Tests of the Wang sequence of chains with twisted coefficients.
-/
import Canon.Lemmas.Links3.TwistedHomology.WangExact
import Canon.Lemmas.TwistedAlexander.Circle
import Canon.Published3.TwistedHomology.Wang

/-!
# The Wang sequence, tested

* The values of the two maps on a multiple of a simplex.
* If an infinite cyclic group acts freely on a simplicial set, then the sequence for its generator
  is short exact, for every character of the group.
* The sequence of the circle and of its universal cover, the real line, is short exact.
-/

noncomputable section

namespace Published3.WangSequenceSanity

universe u

open CategoryTheory Opposite Simplicial AlgebraicTopology Published3.TwistedHomology

variable {k G : Type u} [CommRing k] [Group G] (L : SimplicialObject (Action (Type u) G))
  {A : Rep.{u} k G} (χ : G →* k) (hA : ∀ g a, A.ρ g a = χ g • a)

/-- The first map sends `r x`, for a simplex `x` and a scalar `r`, to `χ(z) r z x - r x`. -/
theorem wangSequence_f (a : A.V) (z : G) (n : ℕ) (x : (L.obj (op ⦋n⦌)).V) (r : k) :
    (wangSequence L χ hA a z).f.f n ((SSet.ιChainComplex (L ⋙ Action.forget (Type u) G)
        (R := ModuleCat.of k k) (n := n) x).hom r) =
      χ z • (SSet.ιChainComplex (L ⋙ Action.forget (Type u) G) (R := ModuleCat.of k k) (n := n)
          ((L.obj (op ⦋n⦌)).ρ z x)).hom r -
        (SSet.ιChainComplex (L ⋙ Action.forget (Type u) G) (R := ModuleCat.of k k)
          (n := n) x).hom r :=
  smul_translation_sub_f _ z n x r

/-- The second map sends `r x`, for a simplex `x` and a scalar `r`, to `r` times the class of
`x ⊗ a`. -/
theorem wangSequence_g (a : A.V) (z : G) (n : ℕ) (x : (L.obj (op ⦋n⦌)).V) (r : k) :
    (wangSequence L χ hA a z).g.f n ((SSet.ιChainComplex (L ⋙ Action.forget (Type u) G)
      (R := ModuleCat.of k k) (n := n) x).hom r) = r • twistedChain A L n x a :=
  chainsToTwistedChains_f a n x r

/-- **Exactness.**  Let `z` generate the group `G`, let no power of `z` with a nonzero exponent fix
a simplex of `L`, and let `a` generate the free module `A` of rank one.  Then the Wang sequence is
short exact. -/
theorem shortExact_wangSequence_of_free (e : A.V ≃ₗ[k] k) {z : G}
    (hz : ∀ g, g ∈ Subgroup.zpowers z)
    (h : ∀ (n : ℕ) (x : (L.obj (op ⦋n⦌)).V) (m : ℤ), (L.obj (op ⦋n⦌)).ρ (z ^ m) x = x → m = 0) :
    (wangSequence L χ hA (e.symm 1) z).ShortExact :=
  shortExact_wangSequence L χ hA e hz h

/-- **The circle.**  Let the fundamental group of the circle act on a free module of rank one
through a character.  The sequence of the chains of the universal cover and of the chains of the
circle with these coefficients, for the loop that runs once around the circle, is short exact. -/
theorem shortExact_wangSequence_circle {k : Type} [CommRing k] (p : Circle)
    {A : Rep.{0} k (FundamentalGroup Circle p)} (χ : FundamentalGroup Circle p →* k)
    (hA : ∀ g a, A.ρ g a = χ g • a) (e : A.V ≃ₗ[k] k) :
    (wangSequence (liftedSimplicesAction Circle p) χ hA (e.symm 1)
      (Circle.positiveGenerator p)).ShortExact := by
  refine shortExact_wangSequence _ χ hA e (Circle.mem_zpowers_positiveGenerator p)
    fun n x m h => ?_
  have h1 := (congrArg (Circle.fundamentalGroupEquiv p) (LiftedSimplex.eq_one_of_smul_eq h)).trans
    (map_one (Circle.fundamentalGroupEquiv p))
  rw [map_zpow, Circle.fundamentalGroupEquiv_positiveGenerator, ← ofAdd_zsmul, smul_eq_mul,
    mul_one] at h1
  exact h1

end Published3.WangSequenceSanity

end
