import Canon.Published.PointedBraided.ExternalProduct
import Canon.Lemmas.TensorCat.VecG.BraidedSkyscraper
import Canon.Lemmas.TensorCat.VecG.External
import Canon.Lemmas.TensorCat.VecG.SuperModels
import Mathlib.Data.Complex.Basic

/-!
# Tests for the external product of abelian 3-cocycles

* Over a field, the graded vector spaces of the external product are the Deligne product of the
  graded vector spaces of the two factors, as a braided category.
* The quadratic form and the double braiding are the direct sums of those of the factors; the two
  factors centralize each other and restrict to the given abelian 3-cocycles.
* The external square of super vector spaces has the braiding `(-1)^(a a' + b b')` and trivial
  associator; the sum of the two fermions is a boson. The external square of the toric code has the
  braiding `(-1)^(a b' + c d')`. In the external square of the semion the sum of the two semions is
  a fermion.
* The toric code is not an external product of two abelian 3-cocycles on `ℤ/2`.
-/

namespace Published.PointedBraided.ExternalProductSanity

open CategoryTheory MonoidalCategory groupCohomology TensorCat TensorCat.VecG

universe u v₁ v₂

section Deligne

variable {k : Type u} [Field k] {G : Type v₁} [CommGroup G] {H : Type v₂} [CommGroup H]

/-- The external product describes the Deligne product: a braided monoidal functor of two
variables exhibits the graded vector spaces of `externalProduct ζ ξ` as the Deligne product of
those of `ζ` and of `ξ`, and it sends the pair `(δ_g, δ_h)` to `δ_(g, h)`. -/
theorem exists_isDeligneProduct (ζ : mulAbelianCocycles₃ G kˣ) (ξ : mulAbelianCocycles₃ H kˣ) :
    ∃ (T : VecG k (mulAbelianCocycles₃.toCocycle ζ) × VecG k (mulAbelianCocycles₃.toCocycle ξ) ⥤
        VecG k (mulAbelianCocycles₃.toCocycle (externalProduct ζ ξ))) (_ : T.Monoidal),
      IsDeligneProduct k T ∧ IsProdBraided T ∧
        ∀ (g : G) (h : H), Nonempty (T.obj (single k _ g, single k _ h) ≅ single k _ (g, h)) :=
  ⟨external ζ ξ, external_monoidal ζ ξ, isDeligneProduct_external ζ ξ, isProdBraided_external ζ ξ,
    fun g h => ⟨extSingleIso ζ ξ g h⟩⟩

end Deligne

section Properties

variable {G H A : Type*} [CommGroup G] [CommGroup H] [CommGroup A]

/-- The quadratic form of the external product is the direct sum of the two quadratic forms. -/
theorem externalProduct_quadratic (ζ : mulAbelianCocycles₃ G A) (ξ : mulAbelianCocycles₃ H A)
    (g : G) (h : H) :
    (externalProduct ζ ξ).1.2 (g, h) (g, h) = ζ.1.2 g g * ξ.1.2 h h :=
  rfl

/-- The two factors centralize each other: exchanging an element of `G` with one of `H` twice is
trivial. -/
theorem externalProduct_centralize (ζ : mulAbelianCocycles₃ G A) (ξ : mulAbelianCocycles₃ H A)
    (g : G) (h : H) :
    (externalProduct ζ ξ).1.2 (g, 1) (1, h) * (externalProduct ζ ξ).1.2 (1, h) (g, 1) = 1 := by
  change ζ.1.2 g 1 * ξ.1.2 1 h * (ζ.1.2 1 g * ξ.1.2 h 1) = 1
  rw [mul_mul_mul_comm, ζ.2.pairing_one_right, ξ.2.pairing_one_left, one_mul]

/-- The braiding of the external product restricts to that of the first factor. -/
theorem externalProduct_braid_inl (ζ : mulAbelianCocycles₃ G A) (ξ : mulAbelianCocycles₃ H A)
    (a b : G) : (externalProduct ζ ξ).1.2 (a, 1) (b, 1) = ζ.1.2 a b := by
  change ζ.1.2 a b * ξ.1.2 1 1 = _
  rw [ξ.2.quad_one, mul_one]

/-- The braiding of the external product restricts to that of the second factor. -/
theorem externalProduct_braid_inr (ζ : mulAbelianCocycles₃ G A) (ξ : mulAbelianCocycles₃ H A)
    (a b : H) : (externalProduct ζ ξ).1.2 (1, a) (1, b) = ξ.1.2 a b := by
  change ζ.1.2 1 1 * ξ.1.2 a b = _
  rw [ζ.2.quad_one, one_mul]

/-- The associator of the external product restricts to that of the first factor. -/
theorem externalProduct_assoc_inl (ζ : mulAbelianCocycles₃ G A) (ξ : mulAbelianCocycles₃ H A)
    (a b d : G) : (externalProduct ζ ξ).1.1 (a, 1) (b, 1) (d, 1) = ζ.1.1 a b d := by
  change ζ.1.1 a b d * ξ.1.1 1 1 1 = _
  rw [ξ.2.assoc_one_mid_one, mul_one]

/-- The associator of the external product restricts to that of the second factor. -/
theorem externalProduct_assoc_inr (ζ : mulAbelianCocycles₃ G A) (ξ : mulAbelianCocycles₃ H A)
    (a b d : H) : (externalProduct ζ ξ).1.1 (1, a) (1, b) (1, d) = ξ.1.1 a b d := by
  change ζ.1.1 1 1 1 * ξ.1.1 a b d = _
  rw [ζ.2.assoc_one_mid_one, one_mul]

end Properties

section Examples

variable (k : Type u) [CommRing k]

/-- The external square of super vector spaces: the associator is trivial and the braiding of the
lines of degrees `(a, b)` and `(a', b')` is `(-1)^(a a' + b b')`. -/
theorem externalProduct_sVec (a b a' b' d d' : ZMod 2) :
    (externalProduct (sVecCocycle k) (sVecCocycle k)).1.1 (.ofAdd a, .ofAdd b)
        (.ofAdd a', .ofAdd b') (.ofAdd d, .ofAdd d') = 1 ∧
      (externalProduct (sVecCocycle k) (sVecCocycle k)).1.2 (.ofAdd a, .ofAdd b)
        (.ofAdd a', .ofAdd b') = zsign k (a * a' + b * b') :=
  ⟨mul_one _, (zsign_add k (a * a') (b * b')).symm⟩

/-- In the external square of super vector spaces the sum of the two fermions is a boson. -/
theorem externalProduct_sVec_diagonal :
    (externalProduct (sVecCocycle k) (sVecCocycle k)).1.2 (.ofAdd 1, .ofAdd 1)
      (.ofAdd 1, .ofAdd 1) = 1 := by
  rw [(externalProduct_sVec k 1 1 1 1 0 0).2, show (1 * 1 + 1 * 1 : ZMod 2) = 0 from by decide,
    zsign_zero]

/-- The external square of the toric code has trivial associator and the braiding
`(-1)^(a b' + c d')`. -/
theorem externalProduct_toric (p q p' q' r r' : ZMod 2 × ZMod 2) :
    (externalProduct (toricCocycle k) (toricCocycle k)).1.1 (.ofAdd p, .ofAdd q)
        (.ofAdd p', .ofAdd q') (.ofAdd r, .ofAdd r') = 1 ∧
      (externalProduct (toricCocycle k) (toricCocycle k)).1.2 (.ofAdd p, .ofAdd q)
        (.ofAdd p', .ofAdd q') = zsign k (p.1 * p'.2 + q.1 * q'.2) :=
  ⟨mul_one _, (zsign_add k (p.1 * p'.2) (q.1 * q'.2)).symm⟩

/-- In the external square of the semion, the product of the two semions is a fermion: its braiding
with itself is `i * i = -1`. -/
theorem externalProduct_semion :
    ((externalProduct TwistedSkyscraper.semionCocycle TwistedSkyscraper.semionCocycle).1.2
      (.ofAdd 1, .ofAdd 1) (.ofAdd 1, .ofAdd 1) : ℂ) = -1 := by
  change ((_ * _ : ℂˣ) : ℂ) = -1
  rw [Units.val_mul, TwistedSkyscraper.semionCocycle_braid_one, Complex.I_mul_I]

/-- The abelian 3-cocycle of the complex toric code on `ℤ/2 × ℤ/2` is not the external product of
two abelian 3-cocycles on `ℤ/2`. -/
theorem toricCocycle_ne_externalProduct (ζ ξ : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) ℂˣ) :
    ¬ ∀ a b a' b' : ZMod 2, (toricCocycle ℂ).1.2 (.ofAdd (a, b)) (.ofAdd (a', b')) =
      (externalProduct ζ ξ).1.2 (.ofAdd a, .ofAdd b) (.ofAdd a', .ofAdd b') := by
  intro h
  have h₁ := externalProduct_centralize ζ ξ (.ofAdd 1) (.ofAdd 1)
  rw [← ofAdd_zero, ← h, ← h, toricCocycle_braid, toricCocycle_braid] at h₁
  simp only [toAdd_ofAdd, mul_one, mul_zero, zsign_one, zsign_zero] at h₁
  exact absurd ((zsign_eq_one_iff ℂ (x := 1) (by norm_num)).1 (by rw [zsign_one]; exact h₁))
    (by decide)

end Examples

end Published.PointedBraided.ExternalProductSanity
