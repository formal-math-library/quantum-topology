import Canon.Published.Braid.PositiveBraidEquiv
import Canon.Braid.ExponentSum
import Canon.Lemmas.Braid.PositiveSubmonoid

/-!
# Tests for the isomorphism between the two forms of the positive braid monoid

The isomorphism keeps generators, and so the letters of every positive word; it is the only
homomorphism that does. The inverse reads a positive braid as a class of positive words, whose
length is the exponent sum of the braid. No inverse of a generator is reached.
-/

namespace Published.Braid.PositiveBraidEquivSanity

open _root_.Braid

/-- The isomorphism sends each generator of the monoid to the Artin generator of the same
index. -/
theorem positiveBraidEquiv_σ (n : ℕ) (i : Fin (n - 1)) :
    (positiveBraidEquiv n (PositiveBraidMonoid.σ i) : BraidGroup n) = BraidGroup.σ i :=
  PositiveBraidMonoid.toBraidGroup_σ i

/-- The isomorphism sends the class of a positive word to the product of the Artin generators
that its letters name, in the same order. -/
theorem positiveBraidEquiv_mk (n : ℕ) (l : List (Fin (n - 1))) :
    (positiveBraidEquiv n (PositiveBraidMonoid.mk n (FreeMonoid.ofList l)) : BraidGroup n) =
      (l.map BraidGroup.σ).prod := by
  induction l with
  | nil => exact congrArg Subtype.val (map_one (positiveBraidEquiv n))
  | cons i l ih =>
    rw [FreeMonoid.ofList_cons, map_mul, map_mul, Submonoid.coe_mul, ih, List.map_cons,
      List.prod_cons]
    exact congrArg (· * _) (positiveBraidEquiv_σ n i)

/-- The isomorphism is the only homomorphism from the positive braid monoid to the submonoid of
positive braids that keeps the generators. -/
theorem eq_positiveBraidEquiv (n : ℕ) (φ : PositiveBraidMonoid n →* positiveSubmonoid n)
    (h : ∀ i, (φ (PositiveBraidMonoid.σ i) : BraidGroup n) = BraidGroup.σ i) :
    φ = (positiveBraidEquiv n : PositiveBraidMonoid n →* positiveSubmonoid n) :=
  PositiveBraidMonoid.hom_ext fun i => Subtype.ext ((h i).trans (positiveBraidEquiv_σ n i).symm)

/-- Garside's embedding theorem: two positive words give the same braid exactly when they give
the same element of the positive braid monoid. -/
theorem prod_eq_prod_iff (n : ℕ) (u v : List (Fin (n - 1))) :
    (u.map (BraidGroup.σ (n := n))).prod = (v.map BraidGroup.σ).prod ↔
      PositiveBraidMonoid.mk n (FreeMonoid.ofList u) =
        PositiveBraidMonoid.mk n (FreeMonoid.ofList v) := by
  rw [← positiveBraidEquiv_mk, ← positiveBraidEquiv_mk, SetLike.coe_eq_coe,
    EmbeddingLike.apply_eq_iff_eq]

/-- The inverse isomorphism returns the generators of the monoid. -/
theorem positiveBraidEquiv_symm_σ (n : ℕ) (i : Fin (n - 1)) :
    (positiveBraidEquiv n).symm ⟨BraidGroup.σ i, σ_mem_positiveSubmonoid i⟩ =
      PositiveBraidMonoid.σ i :=
  (MulEquiv.symm_apply_eq _).2 (Subtype.ext (positiveBraidEquiv_σ n i).symm)

/-- The exponent sum of the braid of an element of the positive braid monoid is the number of
letters of any of its words. -/
theorem exponentSum_positiveBraidEquiv (n : ℕ) (x : PositiveBraidMonoid n) :
    Multiplicative.toAdd (BraidGroup.exponentSum n (positiveBraidEquiv n x)) =
      ((Multiplicative.toAdd (PositiveBraidMonoid.length n x) : ℕ) : ℤ) := by
  obtain ⟨w, rfl⟩ := PositiveBraidMonoid.mk_surjective n x
  rw [← FreeMonoid.ofList_toList w, positiveBraidEquiv_mk, toAdd_exponentSum_prod_map_σ,
    PositiveBraidMonoid.length_mk]
  rfl

/-- On two strands the isomorphism identifies the powers of the generator of the monoid with the
powers of the generator of the braid group that have a natural exponent. -/
theorem positiveBraidEquiv_two_pow (k : ℕ) :
    (positiveBraidEquiv 2 ((PositiveBraidMonoid.σ 0 : PositiveBraidMonoid 2) ^ k) :
      BraidGroup 2) = (BraidGroup.σ 0 : BraidGroup 2) ^ k := by
  rw [map_pow, SubmonoidClass.coe_pow]
  exact congrArg (· ^ k) (positiveBraidEquiv_σ 2 0)

/-- The inverse of an Artin generator is no value of the isomorphism: the monoid does not fill
the braid group. -/
theorem positiveBraidEquiv_ne_σ_inv (n : ℕ) (i : Fin (n - 1)) (x : PositiveBraidMonoid n) :
    (positiveBraidEquiv n x : BraidGroup n) ≠ (BraidGroup.σ i)⁻¹ := fun h =>
  σ_inv_notMem_positiveSubmonoid i (h ▸ (positiveBraidEquiv n x).2)

end Published.Braid.PositiveBraidEquivSanity
