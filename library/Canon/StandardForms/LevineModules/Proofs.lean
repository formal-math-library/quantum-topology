/-
Levine's description of the rational Alexander modules of classical knots: proof.
-/
import Canon.Lemmas.Alexander.Blanchfield.KnotModule
import Canon.Lemmas.Alexander.RationalModule
import Canon.Lemmas.RingTheory.ModuleOrder
import Canon.Lemmas.RingTheory.ModuleOrderBaseChange
import Canon.Lemmas.StandardForms.LevineModules.DiagonalRealisation
import Canon.Lemmas.StandardForms.LevineModules.MatrixPairing
import Canon.Lemmas.StandardForms.LevineModules.SymmetricFactors
import Canon.Lemmas.Tame.Laurent
import Canon.StandardForms.LevineModules.Statements

/-!
# The rational Alexander modules of knots: proof

A Seifert presentation of the Alexander module of a knot gives, over the rationals, a
sesquilinear pairing that splits the module orthogonally into cyclic modules with self-conjugate
orders dividing the Alexander polynomial.  These orders have symmetric integral generators with
value `1` at `1`.  Conversely a diagonal matrix of such polynomials is realised by a knot.
-/

open LaurentPolynomial
open scoped LaurentPolynomial DirectSum

namespace StandardForms.LevineModules

/-- The transpose of the conjugate of `T V - Vᵀ`, read with rational coefficients, is `-T⁻¹`
times the matrix. -/
theorem map_invert_transpose_seifertMatrix {r : ℕ} (V : Matrix (Fin r) (Fin r) ℤ) :
    ((((T 1 : ℤ[T;T⁻¹]) • V.map C - V.transpose.map C).map
        (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ))).map
          ((invert (R := ℚ)).toRingEquiv.toRingHom)).transpose =
      (-T (-1) : ℚ[T;T⁻¹]) • ((T 1 : ℤ[T;T⁻¹]) • V.map C - V.transpose.map C).map
        (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ)) := by
  have hC : ∀ x : ℤ, AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) (C x) = C (x : ℚ) :=
    fun x => by
      have h := Alexander.mapRingHom_C_mul_T x 0
      rwa [T_zero, mul_one, T_zero, mul_one] at h
  have hT : (T (-1) : ℚ[T;T⁻¹]) * T 1 = 1 := by rw [← T_add, neg_add_cancel, T_zero]
  ext i j : 1
  simp only [Matrix.map_apply, Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, map_sub, map_mul, Alexander.mapRingHom_T, hC, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom, AlgEquiv.coe_ringEquiv, invert_T, invert_C]
  linear_combination (C (V i j : ℚ) : ℚ[T;T⁻¹]) * hT

/-- A finite module over the rational Laurent polynomials presented by `T V - Vᵀ`, for an
integral `V` with `det (V - Vᵀ) = ± 1`, is a product of cyclic modules by symmetric integral
Laurent polynomials with value `1` at `1`. -/
theorem exists_linearEquiv_pi_of_seifertMatrix {M : Type*} [AddCommGroup M]
    [_root_.Module ℚ[T;T⁻¹] M] [_root_.Module.Finite ℚ[T;T⁻¹] M] {r : ℕ}
    (V : Matrix (Fin r) (Fin r) ℤ) (hV : IsUnit (V - V.transpose).det)
    (hM : _root_.Module.IsPresentationMatrix ℚ[T;T⁻¹] M
      (((T 1 : ℤ[T;T⁻¹]) • V.map C - V.transpose.map C).map
        (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ)))) :
    ∃ (k : ℕ) (P : Fin k → ℤ[T;T⁻¹]),
      (∀ i, invert (P i) = P i) ∧ (∀ i, eval₂ (RingHom.id ℤ) 1 (P i) = 1) ∧
      Nonempty (M ≃ₗ[ℚ[T;T⁻¹]] ((i : Fin k) → ℚ[T;T⁻¹] ⧸
        Ideal.span {AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) (P i)})) := by
  have : IsPrincipalIdealRing ℚ[T;T⁻¹] := Skein.isPrincipalIdealRing_laurentPolynomial ℚ
  set ι := AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ)
  set S := (T 1 : ℤ[T;T⁻¹]) • V.map C - V.transpose.map C with hS
  let σ : ℚ[T;T⁻¹] →+* ℚ[T;T⁻¹] := (invert (R := ℚ)).toRingEquiv.toRingHom
  have hσS := map_invert_transpose_seifertMatrix V
  have hdet : (S.map ι).det = ι S.det := (RingHom.map_det ι S).symm
  have h1 : IsUnit (eval₂ (RingHom.id ℤ) 1 S.det) := by
    rw [hS, Alexander.eval₂_one_det_seifertMatrix]
    exact hV
  have hdet0 : (S.map ι).det ≠ 0 := fun h => by
    rw [hdet] at h
    have h' := congrArg (eval₂ (RingHom.id ℚ) 1) h
    rw [Alexander.eval₂_one_mapRingHom, map_zero, Int.cast_eq_zero] at h'
    exact h1.ne_zero h'
  obtain ⟨β, hadd, hsmul, haddr, hsmulr, hnd⟩ :=
    exists_sesquilinear_of_isPresentationMatrix (K := FractionRing ℚ[T;T⁻¹]) σ (S.map ι)
      (-T (-1)) hσS hdet0 hM
  obtain ⟨k, d, hd, ⟨E⟩⟩ := exists_linearEquiv_pi_quotient_of_sesquilinear (σ := σ) (β := β)
    (fun n hn => by
      rw [← map_intCast (C : ℚ →+* ℚ[T;T⁻¹])]
      exact (IsUnit.mk0 _ (Int.cast_ne_zero.2 hn)).map C)
    (fun f => LaurentPolynomial.involutive_invert f) hdet0
    (Alexander.det_smul_eq_zero_of_isPresentationMatrix hM)
    (u := T 1) (hdet ▸ isCoprime_T_sub_invert_T h1) hadd hsmul haddr hsmulr hnd
  choose P hPs hP1 hPd using fun i =>
    exists_symmetric_span_eq h1 (hdet ▸ (hd i).2) (hd i).1
  exact ⟨k, P, hPs, hP1,
    ⟨E.trans (LinearEquiv.piCongrRight fun i => Submodule.quotEquivOfEq _ _ (hPd i).symm)⟩⟩

-- The theorem is read with the instances that its statement finds with its fewer imports.
attribute [local instance 2000] DirectSum.instModule Submodule.Quotient.module
  Submodule.Quotient.addCommMonoid

/-- Levine's characterisation of the rational Alexander modules of tame knots; proved.

Route: the page cites Levine for both directions.  For a knot, the Seifert presentation
`T V - Vᵀ` (`Alexander.Module.exists_seifert_presentation_of_isTameKnot`) gives the Blanchfield
pairing over the rationals, and orthogonal splitting off of a cyclic summand
(`StandardForms.LevineModules.exists_linearEquiv_pi_quotient_of_sesquilinear`) gives self-conjugate
orders, normalised by Gauss' lemma and a parity count.  Departure: this splitting replaces the
uniqueness of invariant factors.  Conversely the product of the integral cyclic modules carries a
nonsingular Hermitian pairing, so Levine's realisation
(`Alexander.exists_knot_linearEquiv_of_pairing`) gives the knot, and its diagonal presentation is
read with rational coefficients. -/
theorem exists_knot_rationalAlexanderModule_iff_proved (M : Type*) [AddCommGroup M]
    [_root_.Module ℚ[T;T⁻¹] M] [_root_.Module.Finite ℚ[T;T⁻¹] M] :
    (∃ (K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (_ : Knot.IsTameKnot K)
        (x : ↥Kᶜ) (φ : FundamentalGroup ↥Kᶜ x →* Multiplicative ℤ)
        (hφ : Alexander.IsAbelianizationMap φ),
        Nonempty (M ≃ₗ[ℚ[T;T⁻¹]] rationalAlexanderModule φ hφ.1)) ↔
      ∃ (k : ℕ) (P : Fin k → ℤ[T;T⁻¹]),
        (∀ i, LaurentPolynomial.invert (P i) = P i) ∧
        (∀ i, LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 (P i) = 1) ∧
        Nonempty (M ≃ₗ[ℚ[T;T⁻¹]] ⨁ i : Fin k, ℚ[T;T⁻¹] ⧸
          Ideal.span {AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) (P i)}) := by
  constructor
  · rintro ⟨K, hK, x, φ, hφ, ⟨e⟩⟩
    obtain ⟨r, V, hV, hA⟩ :=
      Alexander.Module.exists_seifert_presentation_of_isTameKnot hK x φ hφ.1
    obtain ⟨k, P, hs, h1, ⟨E⟩⟩ := exists_linearEquiv_pi_of_seifertMatrix V hV
      (_root_.Module.IsPresentationMatrix.map_linearEquiv e.symm
        (Alexander.isPresentationMatrix_rationalModule_map φ hφ.1 hA))
    exact ⟨k, P, hs, h1, ⟨E.trans (DirectSum.linearEquivFunOnFintype _ _ _).symm⟩⟩
  · rintro ⟨k, P, hs, h1, ⟨e⟩⟩
    obtain ⟨K, hK, x, φ, hφ, ⟨E⟩⟩ := exists_knot_linearEquiv_pi_quotient P hs h1
    have hA := Alexander.isPresentationMatrix_rationalModule_map φ hφ.1
      (_root_.Module.IsPresentationMatrix.map_linearEquiv E
        (_root_.Module.isPresentationMatrix_diagonal P))
    rw [Matrix.diagonal_map (map_zero _)] at hA
    obtain ⟨F⟩ := (_root_.Module.isPresentationMatrix_diagonal _).nonempty_linearEquiv hA
    exact ⟨K, hK, x, φ, hφ, ⟨(e.trans (DirectSum.linearEquivFunOnFintype _ _ _)).trans F⟩⟩

end StandardForms.LevineModules
