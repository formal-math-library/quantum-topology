import Canon.Published2.HomflyCoefficients.Hecke

/-!
# Tests for the change of coefficients in the Hecke algebra of type A

The map goes from generators to generators and applies the given homomorphism to the scalars, it is
the only such ring homomorphism, and the second algebra is the extension of scalars of the first.
-/

namespace Published2.HomflyCoefficientsTests

open HeckeAlgebraB HomflyCoefficients

variable {R R' : Type*} [CommRing R] [CommRing R'] (r : R →+* R') {a b : R} {a' b' : R'}
  (ha : r a = a') (hb : r b = b') (n : ℕ)

/-- Every generator goes to the generator with the same number. -/
theorem heckeMap_T (i : Fin (n - 1)) : heckeMap r ha hb n (T a b i) = T a' b' i :=
  letI := Algebra.compHom (HeckeAlgebraB R' a' b' n) r
  lift_T a b _ _ _ _ i

/-- The map applies the given homomorphism to the scalars. -/
theorem heckeMap_algebraMap (s : R) :
    heckeMap r ha hb n (algebraMap R _ s) = algebraMap R' (HeckeAlgebraB R' a' b' n) (r s) :=
  letI := Algebra.compHom (HeckeAlgebraB R' a' b' n) r
  AlgHom.commutes (R := R) (A := HeckeAlgebraB R a b n) (B := HeckeAlgebraB R' a' b' n) _ s

/-- A ring homomorphism from the Hecke algebra is given by its values at the generators and at the
scalars. -/
theorem ringHom_ext {A : Type*} [Ring A] {f g : HeckeAlgebraB R a b n →+* A}
    (hT : ∀ i, f (T a b i) = g (T a b i))
    (hs : ∀ s, f (algebraMap R _ s) = g (algebraMap R _ s)) : f = g := by
  have h : ∀ x ∈ Algebra.adjoin R (Set.range (T a b (n := n))), f x = g x := fun x hx => by
    induction hx using Algebra.adjoin_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hT i
    | algebraMap s => exact hs s
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
    | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]
  exact RingHom.ext fun x => h x (by simp [adjoin_range_T])

/-- The change of coefficients is the only ring homomorphism with these values. -/
theorem eq_heckeMap (f : HeckeAlgebraB R a b n →+* HeckeAlgebraB R' a' b' n)
    (hT : ∀ i, f (T a b i) = T a' b' i)
    (hs : ∀ s, f (algebraMap R _ s) = algebraMap R' _ (r s)) : f = heckeMap r ha hb n :=
  ringHom_ext n (fun i => by rw [hT, heckeMap_T]) fun s => by rw [hs, heckeMap_algebraMap]

/-- The second algebra is the extension of scalars of the first one: every ring homomorphism from
the first algebra to an algebra over the second ring that is `r` on the scalars factors in one way
over the change of coefficients. -/
theorem existsUnique_comp_heckeMap {A : Type*} [Ring A] [Algebra R' A]
    (f : HeckeAlgebraB R a b n →+* A) (hf : ∀ s, f (algebraMap R _ s) = algebraMap R' A (r s)) :
    ∃! g : HeckeAlgebraB R' a' b' n →ₐ[R'] A, (g : _ →+* A).comp (heckeMap r ha hb n) = f := by
  refine ⟨lift a' b' (fun i => f (T a b i)) (fun i => ?_) (fun i j h => ?_) (fun i j h => ?_),
    ringHom_ext n (fun i => ?_) fun s => ?_, fun g hg => algHom_ext _ _ fun i => ?_⟩
  · rw [← map_mul, T_mul_self, map_add, hf, hb, Algebra.smul_def, map_mul, hf, ha,
      Algebra.smul_def]
  · rw [← map_mul, ← map_mul, T_braid a b i j h, map_mul, map_mul]
  · rw [← map_mul, T_comm a b i j h, map_mul]
  · simp [heckeMap_T, lift_T]
  · simp [heckeMap_algebraMap, hf]
  · rw [lift_T, ← hg, RingHom.comp_apply, heckeMap_T]
    rfl

/-- Where `a` goes to `0` and `b` to `1`, the generators go to involutions, as for `q = 1` in the
normalisation `(q - 1, q)`: there the algebra becomes the group algebra of the symmetric group. -/
theorem heckeMap_T_mul_self (h0 : r a = 0) (h1 : r b = 1) (i : Fin (n - 1)) :
    heckeMap r h0 h1 n (T a b i * T a b i) = 1 := by
  rw [map_mul, heckeMap_T, T_mul_self, zero_smul, zero_add, map_one]

end Published2.HomflyCoefficientsTests
