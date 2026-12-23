import Canon.Other.Proofs.Lemmas.Algebra.Derivation.Dual
import Canon.Other.Proofs.Lemmas.Algebra.EmbeddingDimension
import Canon.Other.Proofs.Lemmas.CharacterVariety.CharacterPoints
import Canon.Other.Proofs.Lemmas.Skein.Torus.QuantumTwist
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Spectrum.Maximal.Basic

/-!
# Regular points of the symmetric quantum torus at parameter one

At parameter one the symmetric part of the quantum torus is a domain on three generators `a`, `b`,
`c` with `a² + b² + c² - a b c = 4`. Its twists along the axes and the diagonal take the values of
the cross products with the gradient of this relation. The gradient vanishes only at the four
points `a = ±2`, `b = ±2`, `2 c = a b`, where there are three independent tangent vectors, so these
points are singular and the twists span the tangent plane at every regular point.

## Main results

* `Canon.QuantumTorus.exists_spanning_twists_of_regular`: the dual system of the twists at a
  regular point.
-/

noncomputable section

namespace Canon.QuantumTorus

open Module

variable {R : Type*} [CommRing R]

/-- At parameter one the quantum torus embeds into the Laurent polynomials in two variables. -/
theorem exists_injective_to_laurent :
    ∃ T : QuantumTorus R ((1 : Rˣ) ^ 2) →ₐ[R] AddMonoidAlgebra R (ℤ × ℤ),
      Function.Injective T := by
  let f : QuantumTorus R ((1 : Rˣ) ^ 2) →ₗ[R] AddMonoidAlgebra R (ℤ × ℤ) :=
    (weylBasis 1).constr R fun x => AddMonoidAlgebra.single x 1
  have hf : ∀ x, f (weylBasis 1 x) = AddMonoidAlgebra.single x 1 := fun x =>
    (weylBasis 1).constr_basis R _ x
  have hmul : ∀ u v, f (u * v) = f u * f v := by
    have h : (LinearMap.mul R _).compr₂ f =
        (LinearMap.mul R (AddMonoidAlgebra R (ℤ × ℤ))).compl₁₂ f f :=
      (weylBasis 1).ext fun x => (weylBasis 1).ext fun y => by
        simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
          weylBasis_mul, hf, one_zpow, Units.val_one, one_smul,
          AddMonoidAlgebra.single_mul_single, mul_one]
    exact fun u v => LinearMap.congr_fun (LinearMap.congr_fun h u) v
  have hone : f 1 = 1 := by
    rw [show (1 : QuantumTorus R ((1 : Rˣ) ^ 2)) = weylBasis 1 0 by simp [weylMonomial_zero], hf]
    rfl
  refine ⟨AlgHom.ofLinearMap f hone hmul, fun u v h => ?_⟩
  exact ((weylBasis (1 : Rˣ)).equiv (AddMonoidAlgebra.basis (ℤ × ℤ) R)
    (Equiv.refl _)).injective.eq_iff.1 <| by
      have e : ∀ z, ((weylBasis (1 : Rˣ)).equiv (AddMonoidAlgebra.basis (ℤ × ℤ) R)
          (Equiv.refl _)) z = f z :=
        fun z => LinearMap.congr_fun ((weylBasis 1).ext fun x => by
          rw [LinearEquiv.coe_coe, Basis.equiv_apply, hf]; simp :
          ((weylBasis (1 : Rˣ)).equiv (AddMonoidAlgebra.basis (ℤ × ℤ) R)
            (Equiv.refl _)).toLinearMap = f) z
      rw [e, e]
      exact h

variable {ε : ℤ × ℤ → R} (hε : ∀ x y, ε (x + y) = ε x * ε y)

include hε in
/-- A character of the exponents gives a multiplicative functional at parameter one. -/
theorem constr_character_mul (f g : QuantumTorus R ((1 : Rˣ) ^ 2)) :
    (weylBasis 1).constr R ε (f * g) =
      (weylBasis 1).constr R ε f * (weylBasis 1).constr R ε g := by
  have h : (LinearMap.mul R _).compr₂ ((weylBasis (1 : Rˣ)).constr R ε) =
      (LinearMap.mul R R).compl₁₂ ((weylBasis 1).constr R ε) ((weylBasis 1).constr R ε) :=
    (weylBasis 1).ext fun x => (weylBasis 1).ext fun y => by
      simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
        weylBasis_mul, Basis.constr_basis, one_zpow, Units.val_one, one_smul, hε]
  exact LinearMap.congr_fun (LinearMap.congr_fun h f) g

include hε in
/-- At a character equal to its inverse, the product of two additive functions of the exponent
gives a derivation of the symmetric part. -/
theorem constr_quadratic_mul (hεneg : ∀ x, ε (-x) = ε x) (p r : ℤ × ℤ →+ R) (h2 : IsUnit (2 : R))
    (f g : symmetricSubalgebra ((1 : Rˣ) ^ 2)) :
    (weylBasis 1).constr R (fun x => ε x * (p x * r x)) (f * g).1 =
      (weylBasis 1).constr R ε f.1 * (weylBasis 1).constr R (fun x => ε x * (p x * r x)) g.1 +
        (weylBasis 1).constr R ε g.1 *
          (weylBasis 1).constr R (fun x => ε x * (p x * r x)) f.1 := by
  let L := fun w : ℤ × ℤ → R => (weylBasis (1 : Rˣ)).constr R w
  have hL : ∀ w x, L w (weylBasis 1 x) = w x := fun w x => (weylBasis 1).constr_basis R w x
  have h : (LinearMap.mul R _).compr₂ (L fun x => ε x * (p x * r x)) =
      (LinearMap.mul R R).compl₁₂ (L fun x => ε x * (p x * r x)) (L ε) +
        (LinearMap.mul R R).compl₁₂ (L ε) (L fun x => ε x * (p x * r x)) +
        ((LinearMap.mul R R).compl₁₂ (L fun x => ε x * p x) (L fun x => ε x * r x) +
          (LinearMap.mul R R).compl₁₂ (L fun x => ε x * r x) (L fun x => ε x * p x)) :=
    (weylBasis 1).ext fun x => (weylBasis 1).ext fun y => by
      simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.add_apply,
        LinearMap.mul_apply', weylBasis_mul, hL, one_zpow, Units.val_one, one_smul, hε,
        map_add]
      ring
  have hodd : ∀ q : ℤ × ℤ →+ R, L (fun x => ε x * q x) f.1 = 0 := fun q => by
    have hcomp : L (fun x => ε x * q x) ∘ₗ (inversion ((1 : Rˣ) ^ 2)).toLinearMap =
        -(L fun x => ε x * q x) := (weylBasis 1).ext fun x => by
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, inversion_weylBasis, hL,
        LinearMap.neg_apply, hεneg, map_neg, mul_neg]
    have h0 := LinearMap.congr_fun hcomp f.1
    rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, mem_symmetricSubalgebra.1 f.2,
      LinearMap.neg_apply, eq_neg_iff_add_eq_zero, ← two_mul] at h0
    exact h2.mul_right_eq_zero.1 h0
  have := LinearMap.congr_fun (LinearMap.congr_fun h f.1) g.1
  simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.add_apply,
    LinearMap.mul_apply', hodd, zero_mul, add_zero] at this
  exact this.trans (by ring)

section Regular

open IsLocalRing CharacterVariety

variable {B : Type*} [CommRing B] [Algebra ℂ B]
  (ι : B ≃ₐ[ℂ] symmetricSubalgebra ((1 : ℂˣ) ^ 2))

/-- The preimages of the symmetric elements multiply by the product-to-sum rule. -/
lemma symm_symmetricElement_mul (x y : ℤ × ℤ) :
    ι.symm (symmetricElement 1 x) * ι.symm (symmetricElement 1 y) =
      ι.symm (symmetricElement 1 (x + y)) + ι.symm (symmetricElement 1 (x - y)) := by
  rw [← map_mul, ← map_add, symmetricElement_mul]
  simp

/-- The coordinate ring is generated by the preimages of the three symmetric elements. -/
lemma adjoin_symm_symmetricElement :
    Algebra.adjoin ℂ ({ι.symm (symmetricElement 1 (1, 0)), ι.symm (symmetricElement 1 (0, 1)),
      ι.symm (symmetricElement 1 (1, 1))} : Set B) = ⊤ := by
  have h := congrArg (Subalgebra.map ι.symm.toAlgHom) (adjoin_symmetricElement (1 : ℂˣ))
  rw [AlgHom.map_adjoin, Algebra.map_top,
    AlgHom.range_eq_top ι.symm.toAlgHom |>.2 ι.symm.surjective] at h
  simpa [Set.image_insert_eq, Set.image_singleton] using h

/-- The symmetric part at parameter one is a domain. -/
lemma isDomain_of_symmetric_equiv
    (ι : B ≃ₐ[ℂ] symmetricSubalgebra ((1 : ℂˣ) ^ 2)) : IsDomain B := by
  obtain ⟨T, hT⟩ := exists_injective_to_laurent (R := ℂ)
  exact Function.Injective.isDomain
    ((T.comp (symmetricSubalgebra ((1 : ℂˣ) ^ 2)).val).comp ι.toAlgHom).toRingHom
    (hT.comp (Subtype.val_injective.comp ι.injective))

/-- The relation of the three generators. -/
lemma symm_symmetricElement_relation :
    ι.symm (symmetricElement 1 (1, 0)) ^ 2 + ι.symm (symmetricElement 1 (0, 1)) ^ 2 +
      ι.symm (symmetricElement 1 (1, 1)) ^ 2 -
      ι.symm (symmetricElement 1 (1, 0)) * ι.symm (symmetricElement 1 (0, 1)) *
        ι.symm (symmetricElement 1 (1, 1)) = 4 := by
  have hm := symm_symmetricElement_mul ι
  have h0 : ι.symm (symmetricElement 1 0) = 2 := by
    rw [symmetricElement_zero, symmetricBasis_zero, map_smul, map_one, two_smul]
    norm_num
  have hn : ∀ x, ι.symm (symmetricElement 1 (-x)) = ι.symm (symmetricElement 1 x) := fun x => by
    rw [symmetricElement_neg]
  have e1 := hm (1, 0) (1, 0)
  have e2 := hm (0, 1) (0, 1)
  have e3 := hm (1, 1) (1, 1)
  have e4 := hm (1, 0) (0, 1)
  have e5 := hm (1, -1) (1, 1)
  have h02 := hn (0, 2)
  norm_num at e1 e2 e3 e4 e5 h02
  rw [h0] at e1 e2 e3
  rw [h02] at e5
  linear_combination e1 + e2 - ι.symm (symmetricElement 1 (1, 1)) * e4 - e5

/-- A multiple of a twist at parameter one is a derivation of the coordinate ring. -/
lemma exists_derivation_symmetricTwist (ℓ : ℂ) (v : ℤ × ℤ) :
    ∃ D : Derivation ℂ B B, ∀ b, ι (D b) = ℓ • symmetricTwist 1 1 v (ι b) := by
  let D : B →ₗ[ℂ] B :=
    ι.symm.toLinearMap ∘ₗ (ℓ • symmetricTwist 1 1 v) ∘ₗ ι.toLinearMap
  have hD : ∀ b, ι (D b) = ℓ • symmetricTwist 1 1 v (ι b) := fun b => ι.apply_symm_apply _
  refine ⟨Derivation.mk' D fun x y => ι.injective ?_, hD⟩
  show ι (D (x * y)) = ι (x * D y + y * D x)
  rw [map_add ι, map_mul ι, map_mul ι, hD, hD, hD, map_mul ι,
    symmetricTwist_mul 1 1 (one_pow _), smul_add, ← smul_mul_assoc, ← mul_smul_comm, add_comm]
  have hcomm : ∀ P Q : symmetricSubalgebra ((1 : ℂˣ) ^ 2), P * Q = Q * P := fun P Q =>
    ι.symm.injective (by rw [map_mul ι.symm, map_mul ι.symm, mul_comm])
  rw [hcomm (ℓ • symmetricTwist 1 1 v (ι x))]

/-- The coordinate ring has transcendence degree at most two. -/
lemma trdeg_le_two (ι : B ≃ₐ[ℂ] symmetricSubalgebra ((1 : ℂˣ) ^ 2)) :
    Algebra.trdeg ℂ B ≤ (2 : ℕ) := by
  have : IsDomain B := isDomain_of_symmetric_equiv ι
  set a := ι.symm (symmetricElement 1 (1, 0))
  set b := ι.symm (symmetricElement 1 (0, 1))
  set c := ι.symm (symmetricElement 1 (1, 1))
  let T := Algebra.adjoin ℂ ({a, b} : Set B)
  have haT : a ∈ T := Algebra.subset_adjoin (by simp)
  have hbT : b ∈ T := Algebra.subset_adjoin (by simp)
  have hc : IsIntegral T c := by
    let ab : T := ⟨a * b, T.mul_mem haT hbT⟩
    let r : T := ⟨a ^ 2 + b ^ 2 - 4,
      T.sub_mem (T.add_mem (T.pow_mem haT 2) (T.pow_mem hbT 2))
        (by simp)⟩
    refine ⟨Polynomial.X ^ 2 - Polynomial.C ab * Polynomial.X + Polynomial.C r, by monicity!, ?_⟩
    simp only [← Polynomial.aeval_def, map_add, map_sub, map_mul, map_pow, Polynomial.aeval_C,
      Polynomial.aeval_X]
    show c ^ 2 - a * b * c + (a ^ 2 + b ^ 2 - 4) = 0
    linear_combination symm_symmetricElement_relation ι
  have : Algebra.IsIntegral T B := ⟨fun z => by
    induction ((adjoin_symm_symmetricElement ι).ge Algebra.mem_top :
        z ∈ Algebra.adjoin ℂ ({a, b, c} : Set B)) using Algebra.adjoin_induction with
    | mem w hw =>
      rcases hw with rfl | rfl | rfl
      · exact isIntegral_algebraMap (R := T) (x := ⟨a, haT⟩)
      · exact isIntegral_algebraMap (R := T) (x := ⟨b, hbT⟩)
      · exact hc
    | algebraMap r => exact isIntegral_algebraMap (R := T) (x := algebraMap ℂ T r)
    | add u w _ _ hu hw => exact hu.add hw
    | mul u w _ _ hu hw => exact hu.mul hw⟩
  have : Algebra.IsAlgebraic (Algebra.adjoin ℂ ({a, b} : Set B)) B :=
    Algebra.IsIntegral.isAlgebraic
  refine (Algebra.IsAlgebraic.trdeg_le_cardinalMk ℂ ({a, b} : Set B)).trans ?_
  refine Cardinal.mk_insert_le.trans ?_
  rw [Cardinal.mk_singleton, Nat.cast_two, one_add_one_eq_two]

/-- At a regular point the gradient of the relation is not zero. -/
lemma gradient_ne_zero_of_regular (φ : B →ₐ[ℂ] ℂ) (m : Ideal B) [m.IsPrime]
    (hm : m = RingHom.ker φ) (hreg : IsRegularLocalRing (Localization.AtPrime m))
    (g : Fin 3 → ℂ)
    (hg : g = ![2 * φ (ι.symm (symmetricElement 1 (1, 0))) -
        φ (ι.symm (symmetricElement 1 (0, 1))) * φ (ι.symm (symmetricElement 1 (1, 1))),
      2 * φ (ι.symm (symmetricElement 1 (0, 1))) -
        φ (ι.symm (symmetricElement 1 (1, 0))) * φ (ι.symm (symmetricElement 1 (1, 1))),
      2 * φ (ι.symm (symmetricElement 1 (1, 1))) -
        φ (ι.symm (symmetricElement 1 (1, 0))) * φ (ι.symm (symmetricElement 1 (0, 1)))]) :
    g ≠ 0 := by
  intro h
  have hgen := adjoin_symm_symmetricElement ι
  have hF₀ := congrArg φ (symm_symmetricElement_relation ι)
  set S : ℤ × ℤ → B := fun x => ι.symm (symmetricElement 1 x)
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat] at hF₀
  rw [h] at hg
  have h0 : 2 * φ (S (1, 0)) - φ (S (0, 1)) * φ (S (1, 1)) = 0 := (congrFun hg 0).symm
  have h1 : 2 * φ (S (0, 1)) - φ (S (1, 0)) * φ (S (1, 1)) = 0 := (congrFun hg 1).symm
  have h2 : 2 * φ (S (1, 1)) - φ (S (1, 0)) * φ (S (0, 1)) = 0 := (congrFun hg 2).symm
  set p := φ (S (1, 0)) / 2 with hp
  set q := φ (S (0, 1)) / 2 with hq
  have ea : φ (S (1, 0)) = 2 * p := by rw [hp]; ring
  have eb : φ (S (0, 1)) = 2 * q := by rw [hq]; ring
  have ec : φ (S (1, 1)) = 2 * (p * q) := by rw [hp, hq]; linear_combination h2 / 2
  change φ (S (1, 0)) ^ 2 + φ (S (0, 1)) ^ 2 + φ (S (1, 1)) ^ 2 -
    φ (S (1, 0)) * φ (S (0, 1)) * φ (S (1, 1)) = 4 at hF₀
  rw [ea, eb, ec] at h0 h1 hF₀
  have hp2 : p * p = 1 := by linear_combination hF₀ / 4 - (q / 4) * h1
  have hq2 : q * q = 1 := by linear_combination hF₀ / 4 - (p / 4) * h0
  have hpinv : p⁻¹ = p := inv_eq_of_mul_eq_one_right hp2
  have hqinv : q⁻¹ = q := inv_eq_of_mul_eq_one_right hq2
  have hp0 : p ≠ 0 := left_ne_zero_of_mul (hp2.trans_ne one_ne_zero)
  have hq0 : q ≠ 0 := left_ne_zero_of_mul (hq2.trans_ne one_ne_zero)
  set ε : ℤ × ℤ → ℂ := fun x => p ^ x.1 * q ^ x.2 with hεd
  have hε : ∀ x y, ε (x + y) = ε x * ε y := fun x y => by
    simp only [hεd, Prod.fst_add, Prod.snd_add, zpow_add₀ hp0, zpow_add₀ hq0]
    ring
  have hεneg : ∀ x, ε (-x) = ε x := fun x => by
    simp only [hεd, Prod.fst_neg, Prod.snd_neg, zpow_neg, ← inv_zpow, hpinv, hqinv]
  let L := fun w : ℤ × ℤ → ℂ =>
    ((weylBasis (1 : ℂˣ)).constr ℂ w) ∘ₗ
      (symmetricSubalgebra ((1 : ℂˣ) ^ 2)).val.toLinearMap ∘ₗ ι.toLinearMap
  have hLdef : ∀ w z, L w z = (weylBasis (1 : ℂˣ)).constr ℂ w (ι z).1 := fun _ _ => rfl
  have hLS : ∀ w x, L w (S x) = w x + w (-x) := fun w x => by
    rw [hLdef, AlgEquiv.apply_symm_apply, coe_symmetricElement, map_add, Basis.constr_basis,
      Basis.constr_basis]
  have hL1 : L ε 1 = 1 := by
    rw [hLdef, map_one ι, OneMemClass.coe_one,
      show (1 : QuantumTorus ℂ ((1 : ℂˣ) ^ 2)) = weylBasis 1 0 by simp [weylMonomial_zero],
      Basis.constr_basis]
    simp [hεd]
  have hLm : ∀ u w, L ε (u * w) = L ε u * L ε w := fun u w => by
    rw [hLdef, hLdef, hLdef, map_mul ι]
    exact constr_character_mul hε _ _
  have hφL : ∀ z, φ z = L ε z := fun z => by
    refine AlgHom.congr_fun (AlgHom.ext_of_adjoin_eq_top hgen ?_ :
      φ = AlgHom.ofLinearMap (L ε) hL1 hLm) z
    rintro w (rfl | rfl | rfl) <;> show φ (S _) = L ε (S _) <;> rw [hLS, hεneg] <;>
      simp [hεd, ea, eb, ec] <;> ring
  have hD : ∀ (r s : ℤ × ℤ →+ ℂ) (u w : B), L (fun x => ε x * (r x * s x)) (u * w) =
      φ u * L (fun x => ε x * (r x * s x)) w + φ w * L (fun x => ε x * (r x * s x)) u :=
    fun r s u w => by
      rw [hφL, hφL, hLdef, hLdef, hLdef, hLdef, hLdef, map_mul ι]
      exact constr_quadratic_mul hε hεneg r s (isUnit_iff_ne_zero.2 two_ne_zero) _ _
  let P₁ : ℤ × ℤ →+ ℂ := (Int.castAddHom ℂ).comp (AddMonoidHom.fst ℤ ℤ)
  let P₂ : ℤ × ℤ →+ ℂ := (Int.castAddHom ℂ).comp (AddMonoidHom.snd ℤ ℤ)
  have hkey : ∀ (r s : ℤ × ℤ →+ ℂ) x, L (fun z => ε z * (r z * s z)) (S x) =
      2 * (ε x * (r x * s x)) := fun r s x => by
    rw [hLS, hεneg, map_neg, map_neg]
    ring
  have : IsDomain B := isDomain_of_symmetric_equiv ι
  classical
  have : Algebra.FiniteType ℂ B :=
    ⟨⟨{S (1, 0), S (0, 1), S (1, 1)}, by simpa using hgen⟩⟩
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing ℂ B
  have hdim := spanFinrank_maximalIdeal_le_of_isRegularLocalRing (trdeg_le_two ι) m (hp := hreg)
  obtain ⟨-, hle⟩ := finrank_le_spanFinrank_maximalIdeal φ m hm
    ![S (1, 0), S (0, 1), S (1, 1)] ⊤ (fun d _ => by
      refine ⟨(d 0 / (2 * p)) • L (fun x => ε x * (P₁ x * P₁ x)) +
        (d 1 / (2 * q)) • L (fun x => ε x * (P₂ x * P₂ x)) +
        (d 2 / (2 * (p * q)) - d 0 / (2 * p) - d 1 / (2 * q)) •
          L (fun x => ε x * (P₁ x * P₂ x)), fun u w => ?_, fun i => ?_⟩
      · simp only [LinearMap.add_apply, LinearMap.smul_apply, hD, smul_eq_mul]
        ring
      · rw [LinearMap.add_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
          LinearMap.smul_apply]
        fin_cases i
        · show _ • L _ (S (1, 0)) + _ • L _ (S (1, 0)) + _ • L _ (S (1, 0)) = d 0
          rw [hkey, hkey, hkey]
          simp [hεd, P₁, P₂]
          field_simp
        · show _ • L _ (S (0, 1)) + _ • L _ (S (0, 1)) + _ • L _ (S (0, 1)) = d 1
          rw [hkey, hkey, hkey]
          simp [hεd, P₁, P₂]
          field_simp
        · show _ • L _ (S (1, 1)) + _ • L _ (S (1, 1)) + _ • L _ (S (1, 1)) = d 2
          rw [hkey, hkey, hkey]
          simp [hεd, P₁, P₂]
          field_simp
          ring)
  rw [finrank_top, Module.finrank_fin_fun] at hle
  omega

/-- A regular point of the symmetric part at parameter one has a system dual, modulo the square of
its ideal, to `ℓ` times the twists along the axes and the diagonal. -/
theorem exists_spanning_twists_of_regular (ℓ : ℕ) (hℓ : ℓ ≠ 0) (m : MaximalSpectrum B)
    (hreg : IsRegularLocalRing (Localization.AtPrime m.asIdeal)) :
    ∃ (δ : Fin 3 → Derivation ℤ B B) (y : Fin 3 → B),
      (∀ i b, ι (δ i b) = (ℓ : ℂ) •
        symmetricTwist 1 1 (![(1, 0), (0, 1), (1, 1)] i) (ι b)) ∧
      (∀ i, y i ∈ m.asIdeal) ∧
      ∀ f ∈ m.asIdeal, ∑ i, y i * δ i f - f ∈ m.asIdeal ^ 2 := by
  choose δ hδι using fun i : Fin 3 =>
    exists_derivation_symmetricTwist ι (ℓ : ℂ) (![(1, 0), (0, 1), (1, 1)] i)
  set S : ℤ × ℤ → B := fun x => ι.symm (symmetricElement 1 x)
  have hgen : Algebra.adjoin ℂ ({S (1, 0), S (0, 1), S (1, 1)} : Set B) = ⊤ :=
    adjoin_symm_symmetricElement ι
  have hSn : ∀ x, S (-x) = S x := fun x => congrArg ι.symm (symmetricElement_neg _ x)
  have hSm : ∀ x y, S x * S y = S (x + y) + S (x - y) := symm_symmetricElement_mul ι
  classical
  have : Algebra.FiniteType ℂ B :=
    ⟨⟨{S (1, 0), S (0, 1), S (1, 1)}, by simpa using hgen⟩⟩
  obtain ⟨φ, hφ⟩ := exists_algHom_le_ker (k := ℂ) m.isMaximal.ne_top
  have hm : m.asIdeal = RingHom.ker φ :=
    m.isMaximal.eq_of_le (RingHom.ker_ne_top φ) fun x hx => hφ x hx
  have hδ : ∀ i v x, (![(1, 0), (0, 1), (1, 1)] i : ℤ × ℤ) = v → φ (δ i (S x)) =
      (ℓ : ℂ) * (((v.1 * x.2 - v.2 * x.1 : ℤ) : ℂ) * (φ (S (v + x)) - φ (S (v - x)))) :=
    fun i v x hv => by
      have h : δ i (S x) = ι.symm ((ℓ : ℂ) • symmetricTwist 1 1 v (symmetricElement 1 x)) :=
        ι.injective (by rw [hδι, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, hv])
      rw [h, symmetricTwist_symmetricElement, map_smul ι.symm, map_add ι.symm, map_smul ι.symm,
        map_smul ι.symm, map_smul φ, map_add φ, map_smul φ, map_smul φ]
      simp only [Nat.cast_one, one_smul, smul_eq_mul, S]
      ring
  have hF₀ : φ (S (1, 0)) ^ 2 + φ (S (0, 1)) ^ 2 + φ (S (1, 1)) ^ 2 -
      φ (S (1, 0)) * φ (S (0, 1)) * φ (S (1, 1)) = 4 := by
    have h := congrArg φ (symm_symmetricElement_relation ι)
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat φ 4] at h
    exact h
  let g : Fin 3 → ℂ := ![2 * φ (S (1, 0)) - φ (S (0, 1)) * φ (S (1, 1)),
    2 * φ (S (0, 1)) - φ (S (1, 0)) * φ (S (1, 1)),
    2 * φ (S (1, 1)) - φ (S (1, 0)) * φ (S (0, 1))]
  have hg : g ≠ 0 := gradient_ne_zero_of_regular ι φ m.asIdeal hm hreg g rfl
  have hrel : algebraMap ℂ B (g 0) * (S (1, 0) - algebraMap ℂ B (φ (S (1, 0)))) +
      algebraMap ℂ B (g 1) * (S (0, 1) - algebraMap ℂ B (φ (S (0, 1)))) +
      algebraMap ℂ B (g 2) * (S (1, 1) - algebraMap ℂ B (φ (S (1, 1)))) ∈
        RingHom.ker φ ^ 2 := by
    set u := S (1, 0) - algebraMap ℂ B (φ (S (1, 0))) with hud
    set w := S (0, 1) - algebraMap ℂ B (φ (S (0, 1))) with hwd
    set z := S (1, 1) - algebraMap ℂ B (φ (S (1, 1))) with hzd
    have hu : u ∈ RingHom.ker φ := by simp [u, RingHom.mem_ker]
    have hw : w ∈ RingHom.ker φ := by simp [w, RingHom.mem_ker]
    have hz : z ∈ RingHom.ker φ := by simp [z, RingHom.mem_ker]
    have hF : S (1, 0) ^ 2 + S (0, 1) ^ 2 + S (1, 1) ^ 2 - S (1, 0) * S (0, 1) * S (1, 1) = 4 :=
      symm_symmetricElement_relation ι
    have hF' : algebraMap ℂ B (φ (S (1, 0))) ^ 2 + algebraMap ℂ B (φ (S (0, 1))) ^ 2 +
        algebraMap ℂ B (φ (S (1, 1))) ^ 2 - algebraMap ℂ B (φ (S (1, 0))) *
          algebraMap ℂ B (φ (S (0, 1))) * algebraMap ℂ B (φ (S (1, 1))) = 4 := by
      simpa [map_ofNat (algebraMap ℂ B) 4] using congrArg (algebraMap ℂ B) hF₀
    have key : algebraMap ℂ B (g 0) * u + algebraMap ℂ B (g 1) * w + algebraMap ℂ B (g 2) * z =
        -(u * u) - w * w + ((algebraMap ℂ B (φ (S (1, 0))) + u) * (w * z) - z * z +
          algebraMap ℂ B (φ (S (0, 1))) * (u * z) +
          algebraMap ℂ B (φ (S (1, 1))) * (u * w)) := by
      simp only [g, Matrix.cons_val, map_sub, map_mul, map_ofNat, hud, hwd, hzd]
      linear_combination hF - hF'
    have hsq : ∀ x ∈ RingHom.ker φ, ∀ y ∈ RingHom.ker φ, x * y ∈ RingHom.ker φ ^ 2 :=
      fun x hx y hy => by rw [pow_two]; exact Ideal.mul_mem_mul hx hy
    rw [key]
    exact add_mem (sub_mem (neg_mem (hsq _ hu _ hu)) (hsq _ hw _ hw))
      (add_mem (add_mem (sub_mem (Ideal.mul_mem_left _ _ (hsq _ hw _ hz)) (hsq _ hz _ hz))
        (Ideal.mul_mem_left _ _ (hsq _ hu _ hz))) (Ideal.mul_mem_left _ _ (hsq _ hu _ hw)))
  have e1 := congrArg φ (hSm (1, 0) (0, 1))
  have e2 := congrArg φ (hSm (1, 0) (1, 1))
  have e3 := congrArg φ (hSm (0, 1) (1, 1))
  have n1 := congrArg φ (hSn (0, 1))
  have n2 := congrArg φ (hSn (1, 0))
  have n3 := congrArg φ (hSn (1, -1))
  have d := fun x => (⟨hδ 0 (1, 0) x rfl, hδ 1 (0, 1) x rfl, hδ 2 (1, 1) x rfl⟩ : _ ∧ _ ∧ _)
  obtain ⟨a0, a1, a2⟩ := d (1, 0)
  obtain ⟨b0, b1, b2⟩ := d (0, 1)
  obtain ⟨c0, c1, c2⟩ := d (1, 1)
  norm_num at e1 e2 e3 n1 n2 n3 a0 a1 a2 b0 b1 b2 c0 c1 c2
  obtain ⟨y, hy, hspan⟩ := exists_dual_system_of_derivations φ δ fun f hf hk =>
    mem_sq_of_cross φ hgen hg hrel δ (u := (ℓ : ℂ)) (Nat.cast_ne_zero.2 hℓ)
      ⟨a0, by rw [b0]; simp only [g, Matrix.cons_val]; linear_combination (ℓ : ℂ) * e1,
        by rw [c0]; simp only [g, Matrix.cons_val]
           linear_combination -(ℓ : ℂ) * e2 - 2 * (ℓ : ℂ) * n1⟩
      ⟨by rw [a1]; simp only [g, Matrix.cons_val]
          linear_combination -(ℓ : ℂ) * e1 + (ℓ : ℂ) * n3,
        b1, by rw [c1]; simp only [g, Matrix.cons_val]
               linear_combination (ℓ : ℂ) * e3 + 2 * (ℓ : ℂ) * n2⟩
      ⟨by rw [a2]; simp only [g, Matrix.cons_val]; linear_combination (ℓ : ℂ) * e2 + (ℓ : ℂ) * n1,
        by rw [b2]; simp only [g, Matrix.cons_val]
           linear_combination -(ℓ : ℂ) * e3 - (ℓ : ℂ) * n2, c2⟩
      hf hk
  exact ⟨fun i => (δ i).restrictScalars ℤ, y, fun i x => hδι i x, fun i => hm ▸ hy i,
    fun f hf => hm ▸ hspan f (hm ▸ hf)⟩

end Regular

end Canon.QuantumTorus

end
