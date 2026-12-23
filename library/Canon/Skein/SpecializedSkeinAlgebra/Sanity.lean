/-
Tests and examples for the skein algebra specialized at a nonzero complex number.
-/
import Canon.Skein.SpecializedSkeinAlgebra
import Canon.Skein.KauffmanBracketSkeinAlgebra.Sanity
import Canon.Lemmas.Skein.AlgebraBaseChange

/-!
# Tests for `Skein.SpecializedSkeinAlgebra`

Write `K(F, A)` for the skein algebra of the surface over `ℤ[A, A⁻¹]` and `x ↦ x(u)` for the
specialization `K(F, A) → K(F, u)`.

* The variable acts as the number.  `(P x)(u) = P(u) x(u)` for every Laurent polynomial `P`; in
  particular `(m Aⁿ x)(u) = m uⁿ x(u)`, and the unit of `ℤ[A, A⁻¹]` used as the parameter is the
  variable `A` itself.
* The relations at `u`.  Isotopic framed links have the same class; `[L₊] = u [L₀] + u⁻¹ [L∞]`
  for every skein triple; `[L ⊔ O] = -(u² + u⁻²) [L]` for every union with a trivial framed
  knot; the classes of framed links span `K(F, u)` over `ℂ`.
* The product.  `[L₁] [L₂]` is the class of `L₁` stacked above `L₂`, the unit is the class of the
  empty link and the complex numbers are its multiples.
* Extension of scalars.  A homomorphism of rings from `K(F, A)` to a complex algebra for which
  `A` acts as `u` factors through the specialization by exactly one homomorphism of complex
  algebras.
* The skein algebra at `A = u`.  The specialized algebra is isomorphic, as a complex algebra and
  on the classes of framed links, to the Kauffman bracket skein algebra of the surface over `ℂ` at
  the unit `u`.
* Values.  In the thickened plane a trivial loop is the number `-(u² + u⁻²)`.  On the torus the
  curves `{(z, 1)}` and `{(1, z)}` have the products `u [(z, z)] + u⁻¹ [(z, z⁻¹)]` and
  `u [(z, z⁻¹)] + u⁻¹ [(z, z)]` in the two orders, and the framed links of these values exist.
* What fails.  At a primitive twelfth root of unity `u` the two curves of the torus do not
  commute, and their product is not the sum with `u` and `u⁻¹` exchanged: the specialization at
  `u` is told from the one at `u⁻¹`.  The algebra is not zero when `u + u⁻¹ = 1`.
-/

namespace Skein.SpecializedSkeinAlgebraSanity

open scoped Manifold ContDiff LaurentPolynomial TensorProduct
open Skein.KauffmanBracketSkeinAlgebraSanity

noncomputable section

/-! ### On every surface -/

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  (o : Manifold.Orientation I F) (u : ℂˣ)

/-- The parameter of the skein algebra over `ℤ[A, A⁻¹]` is the variable: the unit used is `A`,
with inverse `A⁻¹`. -/
theorem coe_unit_T :
    (((LaurentPolynomial.isUnit_T 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1 ∧
      (((LaurentPolynomial.isUnit_T 1).unit⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) =
        LaurentPolynomial.T (-1) := by
  refine ⟨rfl, ?_⟩
  rw [Units.inv_eq_of_mul_eq_one_right]
  change (LaurentPolynomial.T 1 : ℤ[T;T⁻¹]) * LaurentPolynomial.T (-1) = 1
  rw [← LaurentPolynomial.T_add]
  exact LaurentPolynomial.T_zero

/-- The homomorphism `ℤ[A, A⁻¹] → ℂ` of the specialization sends the parameter to `u` and its
inverse to `u⁻¹`. -/
private theorem eval_unit :
    LaurentPolynomial.eval₂ (Int.castRingHom ℂ) u
        (((LaurentPolynomial.isUnit_T 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = u ∧
      LaurentPolynomial.eval₂ (Int.castRingHom ℂ) u
        (((LaurentPolynomial.isUnit_T 1).unit⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) =
          ((u⁻¹ : ℂˣ) : ℂ) := by
  rw [(coe_unit_T).1, (coe_unit_T).2, LaurentPolynomial.eval₂_T, LaurentPolynomial.eval₂_T,
    zpow_one, zpow_neg_one]
  exact ⟨rfl, rfl⟩

/-- A Laurent polynomial acts on the specialized algebra as its value at `u`:
`(P x)(u) = P(u) x(u)`. -/
theorem of_smul [T2Space F] (P : ℤ[T;T⁻¹])
    (x : KauffmanBracketSkeinAlgebra o ℤ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit) :
    SpecializedSkeinAlgebra.of o u (P • x) =
      LaurentPolynomial.eval₂ (Int.castRingHom ℂ) u P • SpecializedSkeinAlgebra.of o u x := by
  let _ : Algebra ℤ[T;T⁻¹] ℂ := (LaurentPolynomial.eval₂ (Int.castRingHom ℂ) u).toAlgebra
  change (1 : ℂ) ⊗ₜ[ℤ[T;T⁻¹]] (P • x) =
    LaurentPolynomial.eval₂ (Int.castRingHom ℂ) u P • ((1 : ℂ) ⊗ₜ[ℤ[T;T⁻¹]] x)
  rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one, smul_eq_mul,
    mul_one]
  rfl

/-- The variable acts as multiplication by `u`: `(m Aⁿ x)(u) = m uⁿ x(u)` for integers `m`
and `n`. -/
theorem of_monomial_smul [T2Space F] (m n : ℤ)
    (x : KauffmanBracketSkeinAlgebra o ℤ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit) :
    SpecializedSkeinAlgebra.of o u
        ((LaurentPolynomial.C m * LaurentPolynomial.T n : ℤ[T;T⁻¹]) • x) =
      ((m : ℂ) * (u : ℂ) ^ n) • SpecializedSkeinAlgebra.of o u x := by
  rw [of_smul, map_mul, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T, Units.val_zpow_eq_zpow_val]
  rfl

/-- Isotopic framed links have the same class. -/
theorem mk_eq_mk_of_isotopic [T2Space F] {L L' : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (h : L.IsotopicB L') :
    SpecializedSkeinAlgebra.mk o u L = SpecializedSkeinAlgebra.mk o u L' :=
  congrArg (SpecializedSkeinAlgebra.of o u)
    (KauffmanBracketSkeinAlgebraSanity.mk_eq_mk_of_isotopic o _ _ h)

/-- The crossing relation at the number `u`: `[L₊] = u [L₀] + u⁻¹ [L∞]` for every skein triple
of the thickened surface. -/
theorem mk_eq_of_isSkeinTriple [T2Space F] {Lp L0 Li : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (h : IsSkeinTriple (thickenedOrientation o) Lp L0 Li) :
    SpecializedSkeinAlgebra.mk o u Lp =
      (u : ℂ) • SpecializedSkeinAlgebra.mk o u L0 +
        ((u⁻¹ : ℂˣ) : ℂ) • SpecializedSkeinAlgebra.mk o u Li := by
  have h1 := congrArg (SpecializedSkeinAlgebra.of o u)
    (KauffmanBracketSkeinAlgebraSanity.mk_eq_of_isSkeinTriple o ℤ[T;T⁻¹]
      (LaurentPolynomial.isUnit_T 1).unit h)
  rw [map_add, of_smul, of_smul, (eval_unit u).1, (eval_unit u).2] at h1
  exact h1

/-- The trivial loop relation at the number `u`: `[L ⊔ O] = -(u² + u⁻²) [L]` for every union of
a framed link with a trivial framed knot. -/
theorem mk_eq_of_isTrivialUnion [T2Space F] {L L' : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (h : IsTrivialUnion (thickenedOrientation o) L L') :
    SpecializedSkeinAlgebra.mk o u L' =
      -(((u : ℂ) ^ 2 + ((u⁻¹ : ℂˣ) : ℂ) ^ 2) • SpecializedSkeinAlgebra.mk o u L) := by
  have h1 := congrArg (SpecializedSkeinAlgebra.of o u)
    (KauffmanBracketSkeinAlgebraSanity.mk_eq_of_isTrivialUnion o ℤ[T;T⁻¹]
      (LaurentPolynomial.isUnit_T 1).unit h)
  rw [map_neg, of_smul, map_add, map_pow, map_pow, (eval_unit u).1, (eval_unit u).2] at h1
  exact h1

/-- The product is stacking: the class of `L₁` times the class of `L₂` is the class of the
framed link made of `L₁` pushed to positive heights and `L₂` pushed to negative heights. -/
theorem mk_mul_mk [T2Space F] (L₁ L₂ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) :
    SpecializedSkeinAlgebra.mk o u L₁ * SpecializedSkeinAlgebra.mk o u L₂ =
      SpecializedSkeinAlgebra.mk o u (L₁.stack L₂) := by
  rw [SpecializedSkeinAlgebra.mk, SpecializedSkeinAlgebra.mk, ← map_mul,
    KauffmanBracketSkeinAlgebraSanity.mk_mul_mk]
  rfl

/-- The unit is the class of the empty link, and the structure map sends a complex number to
that multiple of it. -/
theorem one_eq_mk_empty_and_algebraMap_eq [T2Space F] (z : ℂ) :
    (1 : SpecializedSkeinAlgebra o u) = SpecializedSkeinAlgebra.mk o u ∅ ∧
      algebraMap ℂ (SpecializedSkeinAlgebra o u) z = z • SpecializedSkeinAlgebra.mk o u ∅ := by
  have h1 : (1 : SpecializedSkeinAlgebra o u) = SpecializedSkeinAlgebra.mk o u ∅ :=
    (map_one (SpecializedSkeinAlgebra.of o u)).symm
  exact ⟨h1, by rw [Algebra.algebraMap_eq_smul_one, h1]⟩

/-- Extension of scalars.  Let `f` be a homomorphism of rings from `K(F, A)` to a complex algebra
`B` for which the variable acts as the number: `f (P x) = P(u) f(x)` for every Laurent polynomial
`P`.  Then `f` factors through the specialization by exactly one homomorphism of complex
algebras `K(F, u) → B`. -/
theorem existsUnique_algHom [T2Space F] {B : Type*} [Ring B] [Algebra ℂ B]
    (f : KauffmanBracketSkeinAlgebra o ℤ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit →+* B)
    (hf : ∀ (P : ℤ[T;T⁻¹])
      (x : KauffmanBracketSkeinAlgebra o ℤ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit),
      f (P • x) = LaurentPolynomial.eval₂ (Int.castRingHom ℂ) u P • f x) :
    ∃! g : SpecializedSkeinAlgebra o u →ₐ[ℂ] B,
      ∀ x, g (SpecializedSkeinAlgebra.of o u x) = f x := by
  let _ : Algebra ℤ[T;T⁻¹] ℂ := (LaurentPolynomial.eval₂ (Int.castRingHom ℂ) u).toAlgebra
  let _ : Algebra ℤ[T;T⁻¹] B :=
    ((algebraMap ℂ B).comp (algebraMap ℤ[T;T⁻¹] ℂ)).toAlgebra' fun c x => Algebra.commutes _ x
  have : IsScalarTower ℤ[T;T⁻¹] ℂ B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let fa : KauffmanBracketSkeinAlgebra o ℤ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit
      →ₐ[ℤ[T;T⁻¹]] B :=
    { f with
      commutes' := fun P => by
        change f (algebraMap ℤ[T;T⁻¹] _ P) = algebraMap ℂ B
          (LaurentPolynomial.eval₂ (Int.castRingHom ℂ) u P)
        rw [Algebra.algebraMap_eq_smul_one, hf, map_one, ← Algebra.algebraMap_eq_smul_one] }
  refine ⟨AlgHom.liftEquiv ℤ[T;T⁻¹] ℂ _ B fa, fun x => ?_, fun g hg => ?_⟩
  · exact (AlgHom.liftEquiv_tmul fa 1 x).trans (one_smul ℂ _)
  · refine Algebra.TensorProduct.ext_ring (AlgHom.ext fun x => ?_)
    exact (hg x).trans ((AlgHom.liftEquiv_tmul fa 1 x).trans (one_smul ℂ _)).symm

/-- Change of coefficients as an isomorphism of algebras: for a homomorphism of commutative
rings `R → R'` sending the unit `A` to `A'`, the base change to `R'` of the skein algebra over
`R` at `A` is the skein algebra over `R'` at `A'`, by `r ⊗ [L] ↦ r [L]`. -/
private theorem exists_algEquiv_baseChange [T2Space F] (R : Type*) [CommRing R] (A : Rˣ)
    (R' : Type*)
    [CommRing R'] [Algebra R R'] (A' : R'ˣ)
    (hA' : Units.map (algebraMap R R' : R →* R') A = A') :
    ∃ Φ : (R' ⊗[R] SkeinModule (thickenedOrientation o) R A) ≃ₐ[R']
        SkeinModule (thickenedOrientation o) R' A',
      ∀ (r : R') (L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)),
        Φ (r ⊗ₜ[R] SkeinModule.mk (thickenedOrientation o) R A L) =
          r • SkeinModule.mk (thickenedOrientation o) R' A' L := by
  subst hA'
  have hf : ∀ (r : R') (x : SkeinModule (thickenedOrientation o) R A),
      SkeinModule.baseChangeEquiv (thickenedOrientation o) R A R' (r ⊗ₜ[R] x) =
        r • SkeinAlgebra.coeffHom o R A R' x := by
    intro r x
    have h : r ⊗ₜ[R] x = r • ((1 : R') ⊗ₜ[R] x) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [h, map_smul]
    rfl
  refine ⟨Algebra.TensorProduct.algEquivOfLinearEquivTensorProduct
    (SkeinModule.baseChangeEquiv (thickenedOrientation o) R A R') ?_ ?_, ?_⟩
  · intro a₁ a₂ b₁ b₂
    rw [hf, hf, hf, map_mul, smul_mul_smul_comm]
  · rw [hf, map_one, one_smul]
  · intro r L
    exact SkeinModule.baseChangeEquiv_tmul_mk (thickenedOrientation o) R A R' r L

/-- The skein algebra specialized at `u` is the skein algebra at `A = u`: it is isomorphic, as a
complex algebra, to the Kauffman bracket skein algebra of the surface over `ℂ` at the unit `u`,
by an isomorphism which sends the class of each framed link to its class. -/
theorem exists_algEquiv_kauffmanBracketSkeinAlgebra [T2Space F] :
    ∃ Φ : SpecializedSkeinAlgebra o u ≃ₐ[ℂ] KauffmanBracketSkeinAlgebra o ℂ u,
      ∀ L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ),
        Φ (SpecializedSkeinAlgebra.mk o u L) = KauffmanBracketSkeinAlgebra.mk o ℂ u L := by
  let _ : Algebra ℤ[T;T⁻¹] ℂ := (LaurentPolynomial.eval₂ (Int.castRingHom ℂ) u).toAlgebra
  obtain ⟨Φ, hΦ⟩ := exists_algEquiv_baseChange o ℤ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit ℂ u
    (Units.ext (eval_unit u).1)
  exact ⟨Φ, fun L => (hΦ 1 L).trans (one_smul ℂ _)⟩

/-- The classes of framed links span the specialized algebra over the complex numbers. -/
theorem span_range_mk_eq_top [T2Space F] :
    Submodule.span ℂ (Set.range (SpecializedSkeinAlgebra.mk o u)) = ⊤ := by
  obtain ⟨Φ, hΦ⟩ := exists_algEquiv_kauffmanBracketSkeinAlgebra o u
  have h1 : Submodule.map Φ.toLinearMap
      (Submodule.span ℂ (Set.range (SpecializedSkeinAlgebra.mk o u))) = ⊤ := by
    rw [Submodule.map_span, ← Set.range_comp]
    have h2 : ⇑Φ.toLinearMap ∘ SpecializedSkeinAlgebra.mk o u =
        KauffmanBracketSkeinAlgebra.mk o ℂ u := funext hΦ
    rw [h2]
    exact KauffmanBracketSkeinAlgebraSanity.span_range_mk_eq_top o ℂ u
  refine Submodule.map_injective_of_injective (f := Φ.toLinearMap) Φ.injective ?_
  rw [h1, Submodule.map_top]
  exact (LinearMap.range_eq_top.2 Φ.surjective).symm

/-- For a number with `u + u⁻¹ = 1` the specialized algebra has a homomorphism of algebras to
`ℂ` which takes the value `1` on the class of every framed link. -/
theorem exists_algHom_mk_eq_one [T2Space F] (hu : (u : ℂ) + ((u⁻¹ : ℂˣ) : ℂ) = 1) :
    ∃ ε : SpecializedSkeinAlgebra o u →ₐ[ℂ] ℂ,
      ∀ L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ), ε (SpecializedSkeinAlgebra.mk o u L) = 1 := by
  obtain ⟨Φ, hΦ⟩ := exists_algEquiv_kauffmanBracketSkeinAlgebra o u
  obtain ⟨ε, hε⟩ := KauffmanBracketSkeinAlgebraSanity.exists_algHom_mk_eq_one o ℂ u hu
  exact ⟨ε.comp Φ.toAlgHom, fun L => (congrArg ε (hΦ L)).trans (hε L)⟩

/-- The specialized algebra is not zero for such a number: when `u + u⁻¹ = 1` no product of
classes of framed links vanishes. -/
theorem mk_mul_mk_ne_zero [T2Space F] (hu : (u : ℂ) + ((u⁻¹ : ℂˣ) : ℂ) = 1)
    (L₁ L₂ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) :
    SpecializedSkeinAlgebra.mk o u L₁ * SpecializedSkeinAlgebra.mk o u L₂ ≠ 0 := by
  obtain ⟨ε, hε⟩ := exists_algHom_mk_eq_one o u hu
  intro h
  have h1 := map_mul ε (SpecializedSkeinAlgebra.mk o u L₁) (SpecializedSkeinAlgebra.mk o u L₂)
  rw [h, map_zero, hε, hε, mul_one] at h1
  exact zero_ne_one h1

end General

/-! ### Values in the plane and on the torus -/

section Values

/-- A trivial loop is a number.  In the specialized skein algebra of the plane `ℝ × ℝ`, with any
orientation, some framed link has the round cylinder over the unit circle between the heights
`-1` and `1` as its underlying set, and its class is `-(u² + u⁻²)` times the unit. -/
theorem exists_mk_roundCylinder (o : Manifold.Orientation 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) (u : ℂˣ) :
    ∃ L : FramedLink (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ((ℝ × ℝ) × ℝ),
      (L : Set ((ℝ × ℝ) × ℝ)) = {x : ℝ × ℝ | x.1 ^ 2 + x.2 ^ 2 = 1} ×ˢ Set.Icc (-1 : ℝ) 1 ∧
      SpecializedSkeinAlgebra.mk o u L =
        -(((u : ℂ) ^ 2 + ((u⁻¹ : ℂˣ) : ℂ) ^ 2) • (1 : SpecializedSkeinAlgebra o u)) := by
  obtain ⟨L, hL, h⟩ := exists_mk_roundCylinder_mul o ℤ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit
  refine ⟨L, hL, ?_⟩
  have h1 := congrArg (SpecializedSkeinAlgebra.of o u) (h 1)
  rw [mul_one, map_neg, of_smul, map_add, map_pow, map_pow, (eval_unit u).1, (eval_unit u).2,
    map_one] at h1
  exact h1

/-- Two curves of the torus `Circle × Circle` crossing once.  The class of the vertical annulus
over the curve `{(z, 1)}` times the class of the vertical annulus over the curve `{(1, z)}` is
`u` times the class of the annulus over the diagonal `{(z, z)}` plus `u⁻¹` times the class of the
annulus over the antidiagonal `{(z, z⁻¹)}`; in the opposite order the two coefficients are
exchanged. -/
theorem mk_mul_mk_torus (u : ℂˣ)
    {L₁ L₂ Lp Lm : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ)}
    (h₁ : (L₁ : Set ((Circle × Circle) × ℝ)) =
      (Set.range fun z : Circle => (z, (1 : Circle))) ×ˢ Set.Icc (-1 : ℝ) 1)
    (h₂ : (L₂ : Set ((Circle × Circle) × ℝ)) =
      (Set.range fun z : Circle => ((1 : Circle), z)) ×ˢ Set.Icc (-1 : ℝ) 1)
    (hp : (Lp : Set ((Circle × Circle) × ℝ)) =
      (Set.range fun z : Circle => (z, z)) ×ˢ Set.Icc (-1 : ℝ) 1)
    (hm : (Lm : Set ((Circle × Circle) × ℝ)) =
      (Set.range fun z : Circle => (z, z⁻¹)) ×ˢ Set.Icc (-1 : ℝ) 1) :
    SpecializedSkeinAlgebra.mk Surface.torusOrientation u L₁ *
          SpecializedSkeinAlgebra.mk Surface.torusOrientation u L₂ =
        (u : ℂ) • SpecializedSkeinAlgebra.mk Surface.torusOrientation u Lp +
          ((u⁻¹ : ℂˣ) : ℂ) • SpecializedSkeinAlgebra.mk Surface.torusOrientation u Lm ∧
      SpecializedSkeinAlgebra.mk Surface.torusOrientation u L₂ *
          SpecializedSkeinAlgebra.mk Surface.torusOrientation u L₁ =
        (u : ℂ) • SpecializedSkeinAlgebra.mk Surface.torusOrientation u Lm +
          ((u⁻¹ : ℂˣ) : ℂ) • SpecializedSkeinAlgebra.mk Surface.torusOrientation u Lp := by
  have k1 := congrArg (SpecializedSkeinAlgebra.of Surface.torusOrientation u)
    (KauffmanBracketSkeinAlgebraSanity.mk_mul_mk_torus ℤ[T;T⁻¹]
      (LaurentPolynomial.isUnit_T 1).unit h₁ h₂ hp hm)
  have k2 := congrArg (SpecializedSkeinAlgebra.of Surface.torusOrientation u)
    (KauffmanBracketSkeinAlgebraSanity.mk_mul_mk_torus_swap ℤ[T;T⁻¹]
      (LaurentPolynomial.isUnit_T 1).unit h₁ h₂ hp hm)
  rw [map_mul, map_add, of_smul, of_smul, (eval_unit u).1, (eval_unit u).2] at k1 k2
  exact ⟨k1, k2⟩

/-- The framed links of these values exist: the vertical annuli of heights `[-1, 1]` over the
four curves `{(z, 1)}`, `{(1, z)}`, `{(z, z)}` and `{(z, z⁻¹)}` of the torus are framed links of
the thickened torus. -/
theorem exists_torus_links :
    ∃ L₁ L₂ Lp Lm : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ),
      (L₁ : Set ((Circle × Circle) × ℝ)) =
        (Set.range fun z : Circle => (z, (1 : Circle))) ×ˢ Set.Icc (-1 : ℝ) 1 ∧
      (L₂ : Set ((Circle × Circle) × ℝ)) =
        (Set.range fun z : Circle => ((1 : Circle), z)) ×ˢ Set.Icc (-1 : ℝ) 1 ∧
      (Lp : Set ((Circle × Circle) × ℝ)) =
        (Set.range fun z : Circle => (z, z)) ×ˢ Set.Icc (-1 : ℝ) 1 ∧
      (Lm : Set ((Circle × Circle) × ℝ)) =
        (Set.range fun z : Circle => (z, z⁻¹)) ×ˢ Set.Icc (-1 : ℝ) 1 :=
  KauffmanBracketSkeinAlgebraSanity.exists_torus_links

/-- The specialized skein algebra of the torus is not commutative at a primitive twelfth root of
unity `u`: the classes of the vertical annuli over the curves `{(z, 1)}` and `{(1, z)}` do not
commute. -/
theorem mk_mul_mk_torus_ne_swap {u : ℂˣ} (hu : IsPrimitiveRoot u 12)
    {L₁ L₂ : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ)}
    (h₁ : (L₁ : Set ((Circle × Circle) × ℝ)) =
      (Set.range fun z : Circle => (z, (1 : Circle))) ×ˢ Set.Icc (-1 : ℝ) 1)
    (h₂ : (L₂ : Set ((Circle × Circle) × ℝ)) =
      (Set.range fun z : Circle => ((1 : Circle), z)) ×ˢ Set.Icc (-1 : ℝ) 1) :
    SpecializedSkeinAlgebra.mk Surface.torusOrientation u L₁ *
        SpecializedSkeinAlgebra.mk Surface.torusOrientation u L₂ ≠
      SpecializedSkeinAlgebra.mk Surface.torusOrientation u L₂ *
        SpecializedSkeinAlgebra.mk Surface.torusOrientation u L₁ := by
  obtain ⟨Φ, hΦ⟩ := exists_algEquiv_kauffmanBracketSkeinAlgebra Surface.torusOrientation u
  intro h
  have h1 := congrArg Φ h
  rw [map_mul, map_mul, hΦ, hΦ] at h1
  exact KauffmanBracketSkeinAlgebraSanity.mk_mul_mk_torus_ne_swap hu h₁ h₂ h1

/-- The specialization at `u` is told from the one at `u⁻¹`.  For a primitive twelfth root of
unity `u`, the product of the classes of the vertical annuli over the curves `{(z, 1)}` and
`{(1, z)}` of the torus is not the sum with the two coefficients exchanged,
`u⁻¹ [(z, z)] + u [(z, z⁻¹)]`: that is its value in the algebra specialized at `u⁻¹`. -/
theorem mk_mul_mk_torus_ne_exchanged {u : ℂˣ} (hu : IsPrimitiveRoot u 12)
    {L₁ L₂ Lp Lm : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ)}
    (h₁ : (L₁ : Set ((Circle × Circle) × ℝ)) =
      (Set.range fun z : Circle => (z, (1 : Circle))) ×ˢ Set.Icc (-1 : ℝ) 1)
    (h₂ : (L₂ : Set ((Circle × Circle) × ℝ)) =
      (Set.range fun z : Circle => ((1 : Circle), z)) ×ˢ Set.Icc (-1 : ℝ) 1)
    (hp : (Lp : Set ((Circle × Circle) × ℝ)) =
      (Set.range fun z : Circle => (z, z)) ×ˢ Set.Icc (-1 : ℝ) 1)
    (hm : (Lm : Set ((Circle × Circle) × ℝ)) =
      (Set.range fun z : Circle => (z, z⁻¹)) ×ˢ Set.Icc (-1 : ℝ) 1) :
    SpecializedSkeinAlgebra.mk Surface.torusOrientation u L₁ *
        SpecializedSkeinAlgebra.mk Surface.torusOrientation u L₂ ≠
      ((u⁻¹ : ℂˣ) : ℂ) • SpecializedSkeinAlgebra.mk Surface.torusOrientation u Lp +
        (u : ℂ) • SpecializedSkeinAlgebra.mk Surface.torusOrientation u Lm := by
  intro h
  refine mk_mul_mk_torus_ne_swap hu h₁ h₂ ?_
  rw [(mk_mul_mk_torus u h₁ h₂ hp hm).2, add_comm]
  exact h

/-- The values on the torus, with their framed links.  The thickened torus has framed links
which are the vertical annuli of heights `[-1, 1]` over the curves `{(z, 1)}`, `{(1, z)}`,
`{(z, z)}` and `{(z, z⁻¹)}`, and in the specialized skein algebra of the torus the class of the
first times the class of the second is `u [(z, z)] + u⁻¹ [(z, z⁻¹)]`, while their product in the
opposite order is `u [(z, z⁻¹)] + u⁻¹ [(z, z)]`. -/
theorem exists_torus_mk_mul_mk (u : ℂˣ) :
    ∃ L₁ L₂ Lp Lm : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ),
      (L₁ : Set ((Circle × Circle) × ℝ)) =
        (Set.range fun z : Circle => (z, (1 : Circle))) ×ˢ Set.Icc (-1 : ℝ) 1 ∧
      (L₂ : Set ((Circle × Circle) × ℝ)) =
        (Set.range fun z : Circle => ((1 : Circle), z)) ×ˢ Set.Icc (-1 : ℝ) 1 ∧
      (Lp : Set ((Circle × Circle) × ℝ)) =
        (Set.range fun z : Circle => (z, z)) ×ˢ Set.Icc (-1 : ℝ) 1 ∧
      (Lm : Set ((Circle × Circle) × ℝ)) =
        (Set.range fun z : Circle => (z, z⁻¹)) ×ˢ Set.Icc (-1 : ℝ) 1 ∧
      SpecializedSkeinAlgebra.mk Surface.torusOrientation u L₁ *
          SpecializedSkeinAlgebra.mk Surface.torusOrientation u L₂ =
        (u : ℂ) • SpecializedSkeinAlgebra.mk Surface.torusOrientation u Lp +
          ((u⁻¹ : ℂˣ) : ℂ) • SpecializedSkeinAlgebra.mk Surface.torusOrientation u Lm ∧
      SpecializedSkeinAlgebra.mk Surface.torusOrientation u L₂ *
          SpecializedSkeinAlgebra.mk Surface.torusOrientation u L₁ =
        (u : ℂ) • SpecializedSkeinAlgebra.mk Surface.torusOrientation u Lm +
          ((u⁻¹ : ℂˣ) : ℂ) • SpecializedSkeinAlgebra.mk Surface.torusOrientation u Lp := by
  obtain ⟨L₁, L₂, Lp, Lm, h₁, h₂, hp, hm⟩ := exists_torus_links
  exact ⟨L₁, L₂, Lp, Lm, h₁, h₂, hp, hm, mk_mul_mk_torus u h₁ h₂ hp hm⟩

/-- What fails on the torus, with its framed links.  At a primitive twelfth root of unity `u`
the thickened torus has framed links which are the vertical annuli of heights `[-1, 1]` over the
curves `{(z, 1)}`, `{(1, z)}`, `{(z, z)}` and `{(z, z⁻¹)}`, such that the classes of the first
two do not commute in the specialized skein algebra, and such that their product is not
`u⁻¹ [(z, z)] + u [(z, z⁻¹)]`. -/
theorem exists_torus_mk_mul_mk_ne {u : ℂˣ} (hu : IsPrimitiveRoot u 12) :
    ∃ L₁ L₂ Lp Lm : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ),
      (L₁ : Set ((Circle × Circle) × ℝ)) =
        (Set.range fun z : Circle => (z, (1 : Circle))) ×ˢ Set.Icc (-1 : ℝ) 1 ∧
      (L₂ : Set ((Circle × Circle) × ℝ)) =
        (Set.range fun z : Circle => ((1 : Circle), z)) ×ˢ Set.Icc (-1 : ℝ) 1 ∧
      (Lp : Set ((Circle × Circle) × ℝ)) =
        (Set.range fun z : Circle => (z, z)) ×ˢ Set.Icc (-1 : ℝ) 1 ∧
      (Lm : Set ((Circle × Circle) × ℝ)) =
        (Set.range fun z : Circle => (z, z⁻¹)) ×ˢ Set.Icc (-1 : ℝ) 1 ∧
      SpecializedSkeinAlgebra.mk Surface.torusOrientation u L₁ *
          SpecializedSkeinAlgebra.mk Surface.torusOrientation u L₂ ≠
        SpecializedSkeinAlgebra.mk Surface.torusOrientation u L₂ *
          SpecializedSkeinAlgebra.mk Surface.torusOrientation u L₁ ∧
      SpecializedSkeinAlgebra.mk Surface.torusOrientation u L₁ *
          SpecializedSkeinAlgebra.mk Surface.torusOrientation u L₂ ≠
        ((u⁻¹ : ℂˣ) : ℂ) • SpecializedSkeinAlgebra.mk Surface.torusOrientation u Lp +
          (u : ℂ) • SpecializedSkeinAlgebra.mk Surface.torusOrientation u Lm := by
  obtain ⟨L₁, L₂, Lp, Lm, h₁, h₂, hp, hm⟩ := exists_torus_links
  exact ⟨L₁, L₂, Lp, Lm, h₁, h₂, hp, hm, mk_mul_mk_torus_ne_swap hu h₁ h₂,
    mk_mul_mk_torus_ne_exchanged hu h₁ h₂ hp hm⟩

end Values

end

end Skein.SpecializedSkeinAlgebraSanity
