import Canon.RepresentationTheory.GeometricLanglands.Relative.HamiltonianSpace
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.LinearAlgebra.Matrix.Notation

noncomputable section

open MvPolynomial Algebra.SymplecticForm

namespace HamiltonianSpaceSanity

/-- `T*𝔸¹ = Spec ℚ[x, p]`. -/
abbrev R := MvPolynomial (Fin 2) ℚ

/-- `dx ∧ dp` on vector fields: `(D, E) ↦ D x · E p - D p · E x`. -/
def dxdp : Derivation ℚ R R →ₗ[R] Derivation ℚ R R →ₗ[R] R :=
  LinearMap.mk₂ R (fun D E => D (X 0) * E (X 1) - D (X 1) * E (X 0))
    (fun D D' E => by simp only [Derivation.add_apply]; ring)
    (fun r D E => by simp only [Derivation.smul_apply, smul_eq_mul]; ring)
    (fun D E E' => by simp only [Derivation.add_apply]; ring)
    (fun r D E => by simp only [Derivation.smul_apply, smul_eq_mul]; ring)

lemma decomp (E : Derivation ℚ R R) : E = E (X 0) • pderiv 0 + E (X 1) • pderiv 1 := by
  refine derivation_ext fun i => ?_
  fin_cases i <;> simp

lemma dxdp_injective : Function.Injective dxdp := by
  intro D E h
  have h1 := LinearMap.congr_fun h (pderiv 1)
  have h0 := LinearMap.congr_fun h (pderiv 0)
  simp [dxdp] at h0 h1
  refine derivation_ext fun i => ?_
  fin_cases i
  exacts [h1, h0]

lemma dxdp_surjective : Function.Surjective dxdp := by
  intro φ
  refine ⟨φ (pderiv 1) • pderiv 0 - φ (pderiv 0) • pderiv 1, LinearMap.ext fun E => ?_⟩
  conv_rhs => rw [decomp E]
  simp [dxdp]
  ring

lemma dxdp_alternating (D : Derivation ℚ R R) : dxdp D D = 0 := by simp [dxdp]; ring

lemma dxdp_closed (D E F : Derivation ℚ R R) : D (dxdp E F) - E (dxdp D F) + F (dxdp D E) -
    dxdp ⁅D, E⁆ F + dxdp ⁅D, F⁆ E - dxdp ⁅E, F⁆ D = 0 := by
  simp only [dxdp, LinearMap.mk₂_apply, Derivation.commutator_apply, map_sub,
    Derivation.leibniz, smul_eq_mul]
  ring

/-- `dx ∧ dp` on `T*𝔸¹` is a symplectic form.
Catalogue: rt-def-moment-map. -/
theorem exists_symplecticForm_dx_dp : ∃ ω : Algebra.SymplecticForm ℚ R,
    ∀ D E, ω.toFun D E = D (X 0) * E (X 1) - D (X 1) * E (X 0) :=
  ⟨⟨⟨inferInstance, inferInstance⟩, dxdp, dxdp_alternating, dxdp_closed, ⟨dxdp_injective, dxdp_surjective⟩⟩, fun _ _ => rfl⟩

/-- The symplectic form `ω = -dθ = dx ∧ dp` of `T*𝔸¹`. -/
def canonicalForm : Algebra.SymplecticForm ℚ R where
  smooth := ⟨inferInstance, inferInstance⟩
  toFun := dxdp
  alternating := dxdp_alternating
  closed := dxdp_closed
  nondegenerate := ⟨dxdp_injective, dxdp_surjective⟩

/-- The zero form on `T*𝔸¹` is not symplectic.
Catalogue: rt-def-moment-map. -/
theorem not_symplecticForm_zero : ¬ ∃ ω : Algebra.SymplecticForm ℚ R, ω.toFun = 0 := by
  rintro ⟨ω, h⟩
  have h1 : pderiv 0 = (0 : Derivation ℚ R R) :=
    ω.nondegenerate.1 (by rw [h, LinearMap.zero_apply, LinearMap.zero_apply])
  have h2 := congrArg (fun D : Derivation ℚ R R => D (X 0)) h1
  simp at h2

/-- With `dH(Y) = ω(X_H, Y)` and `ω = dx ∧ dp`, the Hamiltonian vector field of `x` is `-∂ₚ`.
Catalogue: rt-def-moment-map. -/
theorem hamiltonianVectorField_x : canonicalForm.hamiltonianVectorField (X 0) = -pderiv 1 := by
  rw [hamiltonianVectorField, LinearEquiv.symm_apply_eq]
  refine LinearMap.ext fun E => ?_
  simp [canonicalForm, dxdp]

lemma bracket_x_p : canonicalForm.hamiltonianVectorField (X 0) (X 1) = -1 := by
  rw [hamiltonianVectorField_x]; simp

/-- The cotangent lift `x ∂ₓ - p ∂ₚ` of the scaling vector field `x ∂ₓ` on `𝔸¹`. -/
def scalingField : Derivation ℚ R R := (X 0 : R) • pderiv 0 - (X 1 : R) • pderiv 1

/-- The infinitesimal scaling action of `Lie 𝔾_m = ℚ` on `T*𝔸¹`. -/
def scalingAction : ℚ →ₗ[ℚ] Derivation ℚ R R := LinearMap.toSpanSingleton ℚ _ scalingField

/-- For `𝔾_m` scaling `𝔸¹`, the dualized orbit map `μ^ξ = ξ x p` on `T*𝔸¹` is a moment map.
Catalogue: rt-def-moment-map. -/
theorem exists_momentMap_scaling : ∃ μ : canonicalForm.MomentMap scalingAction,
    μ.comoment = LinearMap.toSpanSingleton ℚ R (X 0 * X 1) := by
  refine ⟨⟨_, fun ξ Y => ?_⟩, rfl⟩
  simp [canonicalForm, dxdp, scalingAction, scalingField, Derivation.leibniz, Algebra.smul_def]

/-- The negated orbit map `-x p` is not a moment map for scaling.
Catalogue: rt-def-moment-map. -/
theorem not_momentMap_neg_scaling : ¬ ∃ μ : canonicalForm.MomentMap scalingAction,
    μ.comoment = LinearMap.toSpanSingleton ℚ R (-(X 0 * X 1)) := by
  rintro ⟨μ, h⟩
  have h1 := μ.moment 1 (pderiv 1)
  rw [h] at h1
  simp [canonicalForm, dxdp, scalingAction, scalingField, Derivation.leibniz] at h1
  have h2 := congrArg (MvPolynomial.eval fun _ => (1 : ℚ)) h1
  norm_num at h2

section Cone

/-- `ℚ[x², xp, p²]`, the functions on the quadric cone `𝔸²/±1`. -/
def cone : Subalgebra ℚ R := Algebra.adjoin ℚ {X 0 ^ 2, X 0 * X 1, X 1 ^ 2}

lemma xx_mem : (X 0 ^ 2 : R) ∈ cone := Algebra.subset_adjoin (by simp)
lemma xp_mem : (X 0 * X 1 : R) ∈ cone := Algebra.subset_adjoin (by simp)
lemma pp_mem : (X 1 ^ 2 : R) ∈ cone := Algebra.subset_adjoin (by simp)

/-- The value of a polynomial at the origin. -/
abbrev originValue : R →ₐ[ℚ] ℚ := aeval fun _ => 0

/-- Functions on the cone have no linear term. -/
lemma originValue_pderiv (i : Fin 2) {f : R} (h : f ∈ cone) : originValue (pderiv i f) = 0 := by
  induction h using Algebra.adjoin_induction with
  | mem f h =>
    rcases h with rfl | rfl | rfl <;> simp [Derivation.leibniz, Derivation.leibniz_pow]
  | algebraMap r => rw [Derivation.map_algebraMap, map_zero]
  | add f g _ _ h1 h2 => rw [map_add, map_add, h1, h2, add_zero]
  | mul f g _ _ h1 h2 => simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, h1, h2,
      mul_zero, add_zero]

/-- The coefficient of `xp`. -/
def coeffXP (f : R) : ℚ := originValue (pderiv 0 (pderiv 1 f))

variable {S : Type} [CommRing S] [Algebra ℚ S]

/-- The tangent vector `x² ↦ 0, xp ↦ z, p² ↦ 0` at the vertex of the cone, `z² = 0`. -/
def vertexTangent (z : S) (hz : z ^ 2 = 0) : cone →ₐ[ℚ] S :=
  AlgHom.ofLinearMap
    { toFun f := algebraMap ℚ S (originValue f.1) + algebraMap ℚ S (coeffXP f.1) * z
      map_add' f g := by simp only [coeffXP, AddMemClass.coe_add, map_add]; ring
      map_smul' c f := by
        have h1 : originValue (c • f.1) = c * originValue f.1 := map_smul _ _ _
        have h2 : coeffXP (c • f.1) = c * coeffXP f.1 := by
          simp only [coeffXP, Derivation.map_smul]; exact map_smul _ _ _
        change algebraMap ℚ S (originValue (c • f.1)) + algebraMap ℚ S (coeffXP (c • f.1)) * z =
          c • (_ + _)
        rw [h1, h2, Algebra.smul_def, map_mul, map_mul]; ring }
    (by
      change algebraMap ℚ S (originValue 1) + algebraMap ℚ S (coeffXP 1) * z = 1
      simp [coeffXP])
    (fun f g => by
      have hm : coeffXP (f.1 * g.1) =
          originValue f.1 * coeffXP g.1 + originValue g.1 * coeffXP f.1 := by
        simp only [coeffXP, Derivation.leibniz, smul_eq_mul, map_add, map_mul,
          originValue_pderiv _ f.2, originValue_pderiv _ g.2]; ring
      change algebraMap ℚ S (originValue (f.1 * g.1)) + algebraMap ℚ S (coeffXP (f.1 * g.1)) * z =
        (algebraMap ℚ S (originValue f.1) + algebraMap ℚ S (coeffXP f.1) * z) *
        (algebraMap ℚ S (originValue g.1) + algebraMap ℚ S (coeffXP g.1) * z)
      rw [hm]
      simp only [map_add, map_mul]
      linear_combination -(algebraMap ℚ S (coeffXP f.1) * algebraMap ℚ S (coeffXP g.1)) * hz)

lemma vertexTangent_xx (z : S) (hz : z ^ 2 = 0) : vertexTangent z hz ⟨_, xx_mem⟩ = 0 := by
  change algebraMap ℚ S (originValue (X 0 ^ 2)) + algebraMap ℚ S (coeffXP (X 0 ^ 2)) * z = 0
  simp [coeffXP, Derivation.leibniz_pow]

lemma vertexTangent_pp (z : S) (hz : z ^ 2 = 0) : vertexTangent z hz ⟨_, pp_mem⟩ = 0 := by
  change algebraMap ℚ S (originValue (X 1 ^ 2)) + algebraMap ℚ S (coeffXP (X 1 ^ 2)) * z = 0
  simp [coeffXP, Derivation.leibniz_pow]

lemma vertexTangent_xp (z : S) (hz : z ^ 2 = 0) : vertexTangent z hz ⟨_, xp_mem⟩ = z := by
  change algebraMap ℚ S (originValue (X 0 * X 1)) + algebraMap ℚ S (coeffXP (X 0 * X 1)) * z = z
  simp [coeffXP, Derivation.leibniz]

/-- If the cone were smooth, its tangent vector at the vertex would lift from `t² = 0` to
`t³ = 0`. -/
theorem sq_eq_zero_of_smooth [Algebra.FormallySmooth ℚ cone] (t : S) (h3 : t ^ 3 = 0) :
    t ^ 2 = 0 := by
  let I : Ideal S := Ideal.span {t ^ 2}
  have hI : I ^ 2 = ⊥ := by
    rw [Ideal.span_singleton_pow, Ideal.span_singleton_eq_bot]
    linear_combination t * h3
  have hz : (Ideal.Quotient.mk I t) ^ 2 = 0 := by
    rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  obtain ⟨φ, hφ⟩ := Algebra.FormallySmooth.comp_surjective ℚ cone I hI
    (vertexTangent (Ideal.Quotient.mk I t) hz)
  have H (f : cone) : Ideal.Quotient.mk I (φ f) = vertexTangent _ hz f := DFunLike.congr_fun hφ f
  have ha : φ ⟨_, xx_mem⟩ ∈ I := by rw [← Ideal.Quotient.eq_zero_iff_mem, H, vertexTangent_xx]
  have hc : φ ⟨_, pp_mem⟩ ∈ I := by rw [← Ideal.Quotient.eq_zero_iff_mem, H, vertexTangent_pp]
  have hb : φ ⟨_, xp_mem⟩ - t ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, H, vertexTangent_xp, sub_self]
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.1 ha
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton'.1 hb
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 hc
  have rel : (⟨_, xx_mem⟩ : cone) * ⟨_, pp_mem⟩ = ⟨_, xp_mem⟩ * ⟨_, xp_mem⟩ :=
    Subtype.ext (by change (X 0 ^ 2 * X 1 ^ 2 : R) = X 0 * X 1 * (X 0 * X 1); ring)
  have h := congrArg φ rel
  rw [map_mul, map_mul, ← hu, ← hw, show φ ⟨_, xp_mem⟩ = t + v * t ^ 2 by rw [hv]; ring] at h
  linear_combination -h + (u * w * t - 2 * v - v ^ 2 * t) * h3

/-- Non-instance: the quadric cone `𝔸²/±1` carries no symplectic form, as it is singular at its
vertex. On its vector fields `dx ∧ dp` is alternating, closed and nondegenerate.
Catalogue: rt-def-moment-map. -/
theorem isEmpty_symplecticForm_cone : IsEmpty (Algebra.SymplecticForm ℚ cone) := by
  refine ⟨fun ω => ?_⟩
  have := ω.smooth
  have h := sq_eq_zero_of_smooth
    (Ideal.Quotient.mk (Ideal.span {(Polynomial.X ^ 3 : Polynomial ℚ)}) Polynomial.X)
    (by rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _))
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton,
    pow_dvd_pow_iff Polynomial.X_ne_zero Polynomial.not_isUnit_X] at h
  norm_num at h

end Cone

section Regular

/-- `ad a` on `g/m` is Mathlib's action of `m` on the quotient Lie module `g ⧸ m`. -/
lemma toEnd_mk {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L] (m : LieSubalgebra k L)
    (a : m) (x : L) :
    LieModule.toEnd k m (L ⧸ m.toLieSubmodule) a (LieSubmodule.Quotient.mk x) =
      LieSubmodule.Quotient.mk ⁅(a : L), x⁆ := rfl

/-- The case `M = G`: every element of `g` is `(G, G)`-regular, `m° = g`.
Catalogue: rt-def-regular-element-m-open-locus-m. -/
theorem gmRegularLocus_top {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L] :
    (⊤ : LieSubalgebra k L).gmRegularLocus = Set.univ := by
  have : Subsingleton (L ⧸ (⊤ : LieSubalgebra k L).toLieSubmodule) := by
    change Subsingleton (L ⧸ ((⊤ : LieSubalgebra k L).toLieSubmodule : Submodule k L))
    rw [Submodule.Quotient.subsingleton_iff, LieSubalgebra.coe_toLieSubmodule,
      LieSubalgebra.top_toSubmodule]
  refine Set.eq_univ_of_forall fun a => ?_
  exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨y, Subsingleton.elim _ _⟩⟩

/-- For `m ≠ g`, the element `0 ∈ m` is not `(G, M)`-regular.
Catalogue: rt-def-regular-element-m-open-locus-m. -/
theorem not_isGMRegular_zero {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    (m : LieSubalgebra k L) (hm : m.toSubmodule ≠ ⊤) : ¬ m.IsGMRegular 0 := by
  intro h
  have := Submodule.Quotient.nontrivial_iff.2 hm
  obtain ⟨q, hq⟩ := exists_ne (0 : L ⧸ m.toSubmodule)
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  exact hq (h.1 (a₁ := (LieSubmodule.Quotient.mk x : L ⧸ m.toLieSubmodule)) (a₂ := 0) (by simp))

attribute [local instance 100] LieRing.ofAssociativeRing

/-- `gl₂(ℚ)`. -/
abbrev gl2 := Matrix (Fin 2) (Fin 2) ℚ

/-- The diagonal (Cartan) subalgebra `t ⊆ gl₂(ℚ)`. -/
def diagonal : LieSubalgebra ℚ gl2 where
  carrier := {M | M 0 1 = 0 ∧ M 1 0 = 0}
  add_mem' := by
    rintro a b ⟨h1, h2⟩ ⟨h3, h4⟩
    exact ⟨by simp [h1, h3], by simp [h2, h4]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' := by
    rintro c a ⟨h1, h2⟩
    exact ⟨by simp [h1], by simp [h2]⟩
  lie_mem' := by
    rintro a b ⟨h1, h2⟩ ⟨h3, h4⟩
    exact ⟨by simp [Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_two, h1, h3],
      by simp [Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_two, h2, h4]⟩

lemma mem_diagonal {M : gl2} : M ∈ diagonal.toSubmodule ↔ M 0 1 = 0 ∧ M 1 0 = 0 := Iff.rfl

/-- `diag(1, 0)`, an element of `t`. -/
def diagOneZero : diagonal :=
  ⟨!![1, 0; 0, 0], show (!![1, 0; 0, 0] : gl2) 0 1 = 0 ∧ (!![1, 0; 0, 0] : gl2) 1 0 = 0 by simp⟩

/-- `diag(1, 0)` is `(GL₂, T)`-regular: `ad` of it on `gl₂/t` is invertible (its eigenvalues on
`E₁₂`, `E₂₁` are `±1`).
Catalogue: rt-def-regular-element-m-open-locus-m. -/
theorem isGMRegular_diagOneZero : diagonal.IsGMRegular diagOneZero := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun q hq => ?_
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective diagonal.toSubmodule q
    change (Submodule.Quotient.mk (LieAlgebra.ad ℚ gl2 diagOneZero x) :
      gl2 ⧸ diagonal.toSubmodule) = 0 at hq
    rw [Submodule.Quotient.mk_eq_zero, mem_diagonal, LieAlgebra.ad_apply] at hq
    change (Submodule.Quotient.mk x : gl2 ⧸ diagonal.toSubmodule) = 0
    rw [Submodule.Quotient.mk_eq_zero, mem_diagonal]
    simp [diagOneZero, Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_two] at hq
    simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_two] using hq
  · intro q
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective diagonal.toSubmodule q
    refine ⟨LieSubmodule.Quotient.mk !![0, y 0 1; -y 1 0, 0], ?_⟩
    change (Submodule.Quotient.mk (LieAlgebra.ad ℚ gl2 diagOneZero _) :
      gl2 ⧸ diagonal.toSubmodule) = Submodule.Quotient.mk y
    rw [Submodule.Quotient.eq, mem_diagonal, LieAlgebra.ad_apply]
    simp [diagOneZero, Ring.lie_def]

end Regular

section Quantization

lemma endRat_lie_eq_zero (f g : Module.End ℚ ℚ) : ⁅f, g⁆ = 0 := by
  have key : ∀ h : Module.End ℚ ℚ, ∀ x, h x = x * h 1 := fun h x => by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  rw [Ring.lie_def, sub_eq_zero]
  refine LinearMap.ext fun x => ?_
  simp only [Module.End.mul_apply]
  rw [key f (g x), key g x, key g (f x), key f x]
  ring

/-- The zero state space has no geometric quantization.
Catalogue: rt-def-geometric-quantization-2. -/
theorem isEmpty_geometricQuantization_punit {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    (ω : Algebra.SymplecticForm k A) (c : k) (B : Set A) :
    IsEmpty (ω.GeometricQuantization c PUnit B) :=
  ⟨fun Q => not_nontrivial PUnit Q.nontrivial⟩

/-- Dirac's rule `⁅Q x, Q p⁆ = c • Q {x, p} = -c` cannot hold on the line `V = ℚ`, where all
operators commute: for no basic set `B`, a quantization of `T*𝔸¹` on `ℚ` quantizes both `x`
and `p`.
Catalogue: rt-def-geometric-quantization-2. -/
theorem not_geometricQuantization_line (c : ℚ) (B : Set R) :
    ¬ ∃ Q : canonicalForm.GeometricQuantization c ℚ B,
      X 0 ∈ Q.observables ∧ X 1 ∈ Q.observables := by
  rintro ⟨Q, hx, hp⟩
  have h := Q.dirac ⟨X 0, hx⟩ ⟨X 1, hp⟩
  have hq : Q.quantize ⟨_, Q.lie_mem ⟨X 0, hx⟩ ⟨X 1, hp⟩⟩ = -1 := by
    have : (⟨_, Q.lie_mem ⟨X 0, hx⟩ ⟨X 1, hp⟩⟩ : Q.observables) = -⟨1, Q.one_mem⟩ :=
      Subtype.ext (by rw [Submodule.coe_neg]; exact bracket_x_p)
    rw [this, map_neg, Q.quantize_one]
  rw [endRat_lie_eq_zero, hq] at h
  have h1 := LinearMap.congr_fun h 1
  simp at h1
  exact Q.ne_zero (by linarith)

end Quantization

section Schrodinger

attribute [local instance 100] LieRing.ofAssociativeRing

/-- For `ω = dx ∧ dp` the Hamiltonian vector field of `f` is `X_f = ∂ₚf ∂ₓ - ∂ₓf ∂ₚ`. -/
theorem hamiltonianVectorField_eq (f : R) : canonicalForm.hamiltonianVectorField f =
    pderiv 1 f • pderiv 0 - pderiv 0 f • pderiv 1 := by
  rw [hamiltonianVectorField, LinearEquiv.symm_apply_eq]
  refine LinearMap.ext fun E => ?_
  change E f = dxdp (pderiv 1 f • pderiv 0 - pderiv 0 f • pderiv 1) E
  conv_lhs => rw [decomp E]
  simp [dxdp]
  ring

/-- The infinitesimal translation action `ξ ↦ ξ ∂ₓ` of `Lie 𝔾_a = ℚ` on `T*𝔸¹`, the cotangent
lift of the translation field `∂ₓ` of `𝔸¹`. -/
def translationAction : ℚ →ₗ[ℚ] Derivation ℚ R R := LinearMap.toSpanSingleton ℚ _ (pderiv 0)

/-- The action `ξ ↦ ξ D` of the abelian Lie algebra `ℚ` by a single vector field `D`. -/
def lineAction (D : Derivation ℚ R R) : ℚ →ₗ⁅ℚ⁆ Derivation ℚ R R :=
  { LinearMap.toSpanSingleton ℚ _ D with
    map_lie' := fun {ξ η} => by
      simp [Ring.lie_def, mul_comm ξ η, smul_lie, lie_smul] }

/-- The infinitesimal scaling action of `Lie 𝔾_m = ℚ` on `T*𝔸¹`, as a Lie algebra map. -/
def scalingLieAction : ℚ →ₗ⁅ℚ⁆ Derivation ℚ R R := lineAction scalingField

/-- The infinitesimal translation action of `Lie 𝔾_a = ℚ` on `T*𝔸¹`, as a Lie algebra map. -/
def translationLieAction : ℚ →ₗ⁅ℚ⁆ Derivation ℚ R R := lineAction (pderiv 0)

/-- No orbit-method datum for the scaling action of `𝔾_m` on `T*𝔸¹`, for any basic set `B`, has
the moment map `-x p`.
Catalogue: rt-def-geometric-quantization-2. -/
theorem not_orbitMethod_neg_scaling (c : ℚ) (V : Type) [AddCommGroup V] [Module ℚ V]
    (B : Set R) : ¬ ∃ O : canonicalForm.OrbitMethod c V B scalingLieAction,
      O.moment.comoment = LinearMap.toSpanSingleton ℚ R (-(X 0 * X 1)) :=
  fun ⟨O, h⟩ => not_momentMap_neg_scaling ⟨O.moment, h⟩

/-- The moment map `μ^ξ = ξ x p` of `𝔾_m` scaling `𝔸¹`, lifted to `T*𝔸¹`: the dualized orbit map
`μ^ξ(x, p) = ⟨p, ξ · x⟩` of BZSV §2.10 (first bullet). -/
def scalingMomentMap : canonicalForm.MomentMap scalingAction where
  comoment := LinearMap.toSpanSingleton ℚ R (X 0 * X 1)
  moment ξ Y := by
    simp [canonicalForm, dxdp, scalingAction, scalingField, Derivation.leibniz, Algebra.smul_def]

/-- The moment map `μ^ξ = ξ p` (the momentum) of `𝔾_a` translating `𝔸¹`, lifted to `T*𝔸¹`: the
dualized orbit map `⟨p, ξ ∂ₓ⟩` of BZSV §2.10 (first bullet). -/
def translationMomentMap : canonicalForm.MomentMap translationAction where
  comoment := LinearMap.toSpanSingleton ℚ R (X 1)
  moment ξ Y := by
    simp [canonicalForm, dxdp, translationAction]

/-- The state space `ℚ[x]` of the Schrödinger quantization of `T*𝔸¹` (wave functions of `x`). -/
abbrev Wave := Polynomial ℚ

/-- The position operator `x̂`, multiplication by `x` on `ℚ[x]`. -/
def position : Module.End ℚ Wave := LinearMap.mulLeft ℚ (Polynomial.X : Wave)

/-- The momentum operator `d/dx` on `ℚ[x]`. -/
def momentum : Module.End ℚ Wave := Polynomial.derivative

lemma lie_position_momentum : ⁅position, momentum⁆ = -1 := by
  refine LinearMap.ext fun φ => ?_
  simp [Ring.lie_def, position, momentum, Polynomial.derivative_mul]

/-- Von Neumann's condition for `x̂` and `d/dx`: they act irreducibly on `ℚ[x]` (differentiating
a nonzero `φ ∈ W` down to a nonzero constant gives `1 ∈ W`, multiplying by `x` gives all of
`ℚ[x]`). -/
theorem wave_irreducible (W : Submodule ℚ Wave) (hx : ∀ v ∈ W, position v ∈ W)
    (hp : ∀ v ∈ W, momentum v ∈ W) : W = ⊥ ∨ W = ⊤ := by
  rcases eq_or_ne W ⊥ with h | h
  · exact Or.inl h
  right
  obtain ⟨φ, hφ, hφ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have key : ∀ n, ∀ φ : Wave, φ.natDegree = n → φ ∈ W → φ ≠ 0 → (1 : Wave) ∈ W := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro φ hn hφ hφ0
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · obtain ⟨a, rfl⟩ : ∃ a, φ = Polynomial.C a :=
          ⟨_, Polynomial.eq_C_of_natDegree_eq_zero hn⟩
        have ha : a ≠ 0 := by rintro rfl; simp at hφ0
        have := W.smul_mem a⁻¹ hφ
        rwa [Polynomial.smul_C, smul_eq_mul, inv_mul_cancel₀ ha, Polynomial.C_1] at this
      · refine ih _ (hn ▸ Polynomial.natDegree_derivative_lt (by omega)) _ rfl (hp φ hφ) ?_
        intro hd
        have := Polynomial.derivative_eq_zero.1 hd
        omega
  have h1 := key _ φ rfl hφ hφ0
  have hX : ∀ n, (Polynomial.X ^ n : Wave) ∈ W := by
    intro n
    induction n with
    | zero => simpa using h1
    | succ n ih => simpa [position, pow_succ'] using hx _ ih
  rw [eq_top_iff]
  intro ψ _
  rw [ψ.as_sum_range_C_mul_X_pow]
  exact Submodule.sum_mem _ fun i _ => by
    rw [← Polynomial.smul_eq_C_mul]; exact W.smul_mem _ (hX i)

/-- Evaluation at the origin of `T*𝔸¹`. -/
def ev0 : R →ₗ[ℚ] ℚ := (MvPolynomial.aeval fun _ => (0 : ℚ)).toLinearMap

/-- The first-order rule `f ↦ f(0) + ∂ₓf(0) x̂ + ∂ₚf(0) d/dx`; on `span {1, x, p}` it sends
`1 ↦ 1`, `x ↦ x̂`, `p ↦ d/dx`. -/
def schrodingerRule : R →ₗ[ℚ] Module.End ℚ Wave :=
  ev0.smulRight 1 + (ev0 ∘ₗ (pderiv 0 : Derivation ℚ R R).toLinearMap).smulRight position +
    (ev0 ∘ₗ (pderiv 1 : Derivation ℚ R R).toLinearMap).smulRight momentum

lemma schrodingerRule_apply (a b d : ℚ) :
    schrodingerRule (a • 1 + b • X 0 + d • X 1) = a • 1 + b • position + d • momentum := by
  simp [schrodingerRule, ev0]

lemma schrodingerRule_X0 : schrodingerRule (X 0) = position := by
  simpa using schrodingerRule_apply 0 1 0

lemma schrodingerRule_X1 : schrodingerRule (X 1) = momentum := by
  simpa using schrodingerRule_apply 0 0 1

/-- The observables `span {1, x, p}` of `T*𝔸¹`. -/
def schrodingerObservables : Submodule ℚ R := Submodule.span ℚ {1, X 0, X 1}

lemma mem_schrodingerObservables {f : R} (hf : f ∈ schrodingerObservables) :
    ∃ a b d : ℚ, f = a • 1 + b • X 0 + d • X 1 := by
  obtain ⟨a, z, hz, rfl⟩ := Submodule.mem_span_insert.1 hf
  obtain ⟨b, d, rfl⟩ := Submodule.mem_span_pair.1 hz
  exact ⟨a, b, d, by abel⟩

lemma coordinates_subset : ({X 0, X 1} : Set R) ⊆ schrodingerObservables := by
  rintro g (rfl | rfl)
  · exact Submodule.subset_span (by simp)
  · exact Submodule.subset_span (by simp)

lemma adjoin_coordinates : Algebra.adjoin ℚ ({X 0, X 1} : Set R) = ⊤ := by
  have : Set.range (X : Fin 2 → R) = {X 0, X 1} := by
    ext f
    simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun h => h.imp Eq.symm Eq.symm, fun h => h.imp Eq.symm Eq.symm⟩
  rw [← this, MvPolynomial.adjoin_range_X]

lemma poisson_linear (a b d a' b' d' : ℚ) :
    canonicalForm.hamiltonianVectorField (a • 1 + b • X 0 + d • X 1) (a' • 1 + b' • X 0 + d' • X 1)
      = (d * b' - b * d') • 1 + (0 : ℚ) • X 0 + (0 : ℚ) • X 1 := by
  rw [hamiltonianVectorField_eq]
  simp only [Derivation.sub_apply, Derivation.smul_apply, map_add, smul_eq_C_mul]
  simp
  ring

/-- The Schrödinger quantization of `T*𝔸¹` on `ℚ[x]`, with `c = 1`: the observables
`span {1, x, p}`, closed under the bracket (their brackets are constants), act by `1 ↦ 1`,
`x ↦ x̂`, `p ↦ d/dx`, Dirac's rule is the canonical commutation relation
`⁅x̂, d/dx⁆ = -1 = Q {x, p}`, and the basic observables, the coordinates `x, p`, satisfy von
Neumann's condition (`wave_irreducible`). -/
def schrodingerQuantization : canonicalForm.GeometricQuantization 1 Wave {X 0, X 1} where
  observables := schrodingerObservables
  one_mem := Submodule.subset_span (Set.mem_insert _ _)
  lie_mem f g := by
    obtain ⟨a, b, d, hf⟩ := mem_schrodingerObservables f.2
    obtain ⟨a', b', d', hg⟩ := mem_schrodingerObservables g.2
    change canonicalForm.hamiltonianVectorField f g ∈ schrodingerObservables
    rw [hf, hg, poisson_linear, zero_smul, zero_smul, add_zero, add_zero]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _))
  quantize := schrodingerRule ∘ₗ schrodingerObservables.subtype
  quantize_one := by simpa using schrodingerRule_apply 1 0 0
  dirac f g := by
    obtain ⟨a, b, d, hf⟩ := mem_schrodingerObservables f.2
    obtain ⟨a', b', d', hg⟩ := mem_schrodingerObservables g.2
    change ⁅schrodingerRule f, schrodingerRule g⁆ =
      (1 : ℚ) • schrodingerRule (canonicalForm.hamiltonianVectorField f g)
    rw [hf, hg, poisson_linear, schrodingerRule_apply, schrodingerRule_apply,
      schrodingerRule_apply]
    rw [Ring.lie_def]
    refine LinearMap.ext fun φ => ?_
    simp [position, momentum, Polynomial.derivative_mul, Polynomial.smul_eq_C_mul]
    ring
  ne_zero := one_ne_zero
  nontrivial := inferInstance
  generators_subset := coordinates_subset
  adjoin_generators := adjoin_coordinates
  irreducible W hW := wave_irreducible W
    (fun v hv => by simpa [schrodingerRule_X0] using hW (X 0) (by simp) v hv)
    (fun v hv => by simpa [schrodingerRule_X1] using hW (X 1) (by simp) v hv)

/-- Schrödinger: `T*𝔸¹` has a geometric quantization on `ℚ[x]`, `c = 1`, with basic
observables the coordinates `x, p`, quantized to `x̂` and `d/dx`, which satisfy von Neumann's
condition.
Catalogue: rt-def-geometric-quantization-2. -/
theorem exists_geometricQuantization_schrodinger :
    ∃ Q : canonicalForm.GeometricQuantization 1 Wave {X 0, X 1},
      (∀ h, Q.quantize ⟨X 0, h⟩ = position) ∧ (∀ h, Q.quantize ⟨X 1, h⟩ = momentum) :=
  ⟨schrodingerQuantization, fun _ => schrodingerRule_X0, fun _ => schrodingerRule_X1⟩

/-- In the Schrödinger quantization the momentum `p` is quantized to `d/dx`. -/
theorem schrodingerQuantization_p :
    schrodingerQuantization.quantize ⟨X 1, Submodule.subset_span (by simp)⟩ = momentum :=
  schrodingerRule_X1

/-- `{x^{n+1}, p} = X_{x^{n+1}} p = -(n + 1) x^n`. -/
lemma bracket_pow_p (n : ℕ) : canonicalForm.hamiltonianVectorField (X 0 ^ (n + 1)) (X 1) =
    (-((n : ℚ) + 1)) • (X 0 ^ n : R) := by
  rw [hamiltonianVectorField_eq]
  simp [Derivation.leibniz_pow, pderiv_X, smul_eq_C_mul]
  ring

/-- If `Q f = 0`, then `Q {f, g} = 0`: Dirac's rule gives `c • Q {f, g} = ⁅0, Q g⁆ = 0`. -/
lemma quantize_lie_eq_zero {c : ℚ} {V : Type*} [AddCommGroup V] [Module ℚ V] {B : Set R}
    (Q : canonicalForm.GeometricQuantization c V B) (f g : Q.observables)
    (hf : Q.quantize f = 0) : Q.quantize ⟨_, Q.lie_mem f g⟩ = 0 := by
  have h := Q.dirac f g
  rw [hf, zero_lie] at h
  exact (smul_eq_zero.1 h.symm).resolve_left Q.ne_zero

/-- The observables form a Lie subalgebra (Gotay): no geometric quantization of `T*𝔸¹` with the
coordinates `x, p` as basic observables quantizes `x³` to `0`. With `x³, p` observable, Dirac's
rule gives `Q x² = 0` from `{x³, p} = -3x²`, then `Q x = 0` from `{x², p} = -2x`, then
`Q 1 = 0` from `{x, p} = -1`, against `Q 1 = 1` on `V ≠ 0`.
Catalogue: rt-def-geometric-quantization-2. -/
theorem not_geometricQuantization_cubic_zero (c : ℚ) (V : Type*) [AddCommGroup V]
    [Module ℚ V] : ¬ ∃ Q : canonicalForm.GeometricQuantization c V {X 0, X 1},
      ∃ h : X 0 ^ 3 ∈ Q.observables, Q.quantize ⟨X 0 ^ 3, h⟩ = 0 := by
  rintro ⟨Q, h3, hQ3⟩
  let p : Q.observables := ⟨X 1, Q.generators_subset (by simp)⟩
  have step : ∀ (n : ℕ) (h : X 0 ^ (n + 1) ∈ Q.observables), Q.quantize ⟨_, h⟩ = 0 →
      ∃ h' : X 0 ^ n ∈ Q.observables, Q.quantize ⟨_, h'⟩ = 0 := by
    intro n h hz
    have hn : -((n : ℚ) + 1) ≠ 0 := neg_ne_zero.2 (Nat.cast_add_one_ne_zero n)
    have hm : canonicalForm.hamiltonianVectorField (X 0 ^ (n + 1)) (X 1) ∈ Q.observables :=
      Q.lie_mem ⟨_, h⟩ p
    rw [bracket_pow_p] at hm
    have h' : X 0 ^ n ∈ Q.observables := by
      have := Q.observables.smul_mem (-((n : ℚ) + 1))⁻¹ hm
      rwa [inv_smul_smul₀ hn] at this
    refine ⟨h', ?_⟩
    have hb := quantize_lie_eq_zero Q ⟨_, h⟩ p hz
    have e : (⟨_, Q.lie_mem ⟨_, h⟩ p⟩ : Q.observables) = (-((n : ℚ) + 1)) • ⟨_, h'⟩ :=
      Subtype.ext (bracket_pow_p n)
    rw [e, map_smul] at hb
    exact (smul_eq_zero.1 hb).resolve_left hn
  obtain ⟨h2, hQ2⟩ := step 2 h3 hQ3
  obtain ⟨h1, hQ1⟩ := step 1 h2 hQ2
  obtain ⟨h0, hQ0⟩ := step 0 h1 hQ1
  have e : (⟨_, h0⟩ : Q.observables) = ⟨1, Q.one_mem⟩ := Subtype.ext (pow_zero _)
  rw [e, Q.quantize_one] at hQ0
  have := Q.nontrivial
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  exact hv (by simpa using LinearMap.congr_fun hQ0 v)

/-- The orbit-method representation is `ξ ↦ c⁻¹ • Q μ^ξ`. -/
lemma representation_apply {A 𝔤 V : Type*} [CommRing A] [Algebra ℚ A]
    {ω : Algebra.SymplecticForm ℚ A} [LieRing 𝔤] [LieAlgebra ℚ 𝔤] [AddCommGroup V] [Module ℚ V]
    {c : ℚ} {B : Set A} {act : 𝔤 →ₗ⁅ℚ⁆ Derivation ℚ A A} (O : ω.OrbitMethod c V B act)
    (ξ : 𝔤) :
    O.representation ξ = c⁻¹ • O.quantize ⟨O.moment.comoment ξ, O.moment_mem ξ⟩ := rfl

/-- The orbit method for `𝔾_a` translating `𝔸¹`: the Schrödinger quantization of `T*𝔸¹` with the
moment map `μ^ξ = ξ p`, which is quantizable and (the Lie algebra being abelian) equivariant. -/
def schrodingerOrbit : canonicalForm.OrbitMethod 1 Wave {X 0, X 1} translationLieAction where
  toGeometricQuantization := schrodingerQuantization
  moment := translationMomentMap
  equivariant ξ η := by
    have e : ∀ ζ : ℚ, translationMomentMap.comoment ζ = ζ • X 1 := fun _ => rfl
    rw [e, e, e, hamiltonianVectorField_eq]
    simp [Ring.lie_def, mul_comm ξ η]
  moment_mem ξ := by
    change ξ • X 1 ∈ schrodingerObservables
    exact Submodule.smul_mem _ ξ (Submodule.subset_span (by simp))

/-- The orbit method for translations yields the translation representation of `Lie 𝔾_a` on
`ℚ[x]`: `ξ` acts by `ξ d/dx`.
Catalogue: rt-def-geometric-quantization-2. -/
theorem schrodingerOrbit_representation (ξ : ℚ) :
    schrodingerOrbit.representation ξ = ξ • momentum := by
  have h := schrodingerRule_apply 0 0 ξ
  simp only [zero_smul, zero_add] at h
  simp only [representation_apply, schrodingerOrbit, schrodingerQuantization,
    translationMomentMap, LinearMap.comp_apply, Submodule.subtype_apply,
    LinearMap.toSpanSingleton_apply, inv_one, one_smul, h]

end Schrodinger

section Prequantum

/-- Mixed partial derivatives commute. -/
lemma pderiv_comm {σ : Type*} (i j : σ) (f : MvPolynomial σ ℚ) :
    pderiv i (pderiv j f) = pderiv j (pderiv i f) := by
  classical
  have hc : ∀ (m : σ) (q : Prop) [Decidable q],
      pderiv m (if q then (1 : MvPolynomial σ ℚ) else 0) = 0 := by
    intro m q _
    split_ifs <;> simp
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n h =>
    simp only [pderiv_mul, map_add, pderiv_X, Pi.single_apply, hc, mul_zero, add_zero, h]
    ring

/-- `X_f = ∂ₚf ∂ₓ - ∂ₓf ∂ₚ` (`hamiltonianVectorField_eq`), written out. -/
def xField (f : R) : Derivation ℚ R R := pderiv 1 f • pderiv 0 - pderiv 0 f • pderiv 1

/-- The Kostant–Souriau prequantization of `T*𝔸¹` for the potential `θ = p dx`, on
`V = ℚ[x, p]`: `Q f = c X_f + (f - p ∂ₚf)`. -/
def prequantum (c : ℚ) : R →ₗ[ℚ] Module.End ℚ R where
  toFun f := c • (xField f).toLinearMap + LinearMap.mulLeft ℚ (f - X 1 * pderiv 1 f)
  map_add' f g := by
    refine LinearMap.ext fun φ => ?_
    simp [xField, add_smul, smul_eq_C_mul]; ring
  map_smul' a f := by
    refine LinearMap.ext fun φ => ?_
    simp [xField, smul_eq_C_mul]; ring

/-- The prequantization satisfies Dirac's rule for every pair of observables. -/
theorem prequantum_dirac (c : ℚ) (f g : R) :
    ⁅prequantum c f, prequantum c g⁆ =
      c • prequantum c (canonicalForm.hamiltonianVectorField f g) := by
  rw [hamiltonianVectorField_eq, Ring.lie_def]
  refine LinearMap.ext fun φ => ?_
  have h := fun (u : R) => pderiv_comm (σ := Fin 2) 1 0 u
  simp [prequantum, xField, h, smul_eq_C_mul, pderiv_X]
  ring

/-- The prequantization quantizes `1` to the identity. -/
theorem prequantum_one (c : ℚ) : prequantum c 1 = 1 := by
  refine LinearMap.ext fun φ => ?_
  simp [prequantum, xField]

/-- Groenewold–van Hove for the prequantization: `Q f = c X_f + (f - p ∂ₚf)` on `ℚ[x, p]`
satisfies Dirac's rule on all observables (`prequantum_dirac`) and `Q 1 = 1`, but the basic
observables `B = {x, p}` act with the invariant subspace `ℚ[x] = ker ∂ₚ`, so it is not a geometric
quantization with the coordinates as basic observables (with `B = ℚ[x, p]` it is one:
`exists_geometricQuantization_top`).
Catalogue: rt-def-geometric-quantization-2. -/
theorem not_geometricQuantization_prequantum (c : ℚ) :
    ¬ ∃ Q : canonicalForm.GeometricQuantization c R {X 0, X 1},
      ∀ f : Q.observables, Q.quantize f = prequantum c f := by
  rintro ⟨Q, hQ⟩
  let W : Submodule ℚ R := LinearMap.ker (pderiv 1 : Derivation ℚ R R).toLinearMap
  have hW : ∀ (g : R) (hg' : g ∈ ({X 0, X 1} : Set R)), ∀ v ∈ W,
      Q.quantize ⟨g, Q.generators_subset hg'⟩ v ∈ W := by
    intro g hmem v hv
    have hv' : pderiv 1 v = 0 := hv
    rw [hQ]
    change pderiv 1 (prequantum c g v) = 0
    rcases hmem with rfl | rfl
    · simp [prequantum, xField, hv', pderiv_X]
    · simp [prequantum, xField, pderiv_X, pderiv_comm (σ := Fin 2) 1 0, hv']
  rcases Q.irreducible W hW with h | h
  · have h1 : (1 : R) ∈ W := by
      change pderiv 1 (1 : R) = 0
      simp
    rw [h, Submodule.mem_bot] at h1
    exact one_ne_zero h1
  · have hp : (X 1 : R) ∈ W := h ▸ Submodule.mem_top
    change pderiv 1 (X 1 : R) = 0 at hp
    simp [pderiv_X] at hp

lemma coeff_iterate_pderiv (i : Fin 2) (f : R) :
    ∀ n (m : Fin 2 →₀ ℕ), ∃ r : ℚ,
      coeff m ((⇑(pderiv i : Derivation ℚ R R))^[n] f) = coeff (m + Finsupp.single i n) f * r := by
  intro n
  induction n with
  | zero => intro m; exact ⟨1, by simp⟩
  | succ n ih =>
    intro m
    obtain ⟨r, hr⟩ := ih (m + Finsupp.single i 1)
    refine ⟨r * (m i + 1), ?_⟩
    rw [Function.iterate_succ_apply', coeff_pderiv, hr, add_assoc, ← Finsupp.single_add,
      add_comm 1 n, mul_assoc]

/-- `∂ₓ` and `∂ₚ` are locally nilpotent on `ℚ[x, p]`. -/
lemma iterate_pderiv_nil (i : Fin 2) (f : R) :
    ∃ n, (⇑(pderiv i : Derivation ℚ R R))^[n] f = 0 := by
  refine ⟨(f.support.sup fun s => s i) + 1, MvPolynomial.ext _ _ fun m => ?_⟩
  obtain ⟨r, hr⟩ := coeff_iterate_pderiv i f ((f.support.sup fun s => s i) + 1) m
  rw [hr, coeff_zero]
  convert zero_mul r
  rw [← MvPolynomial.notMem_support_iff]
  intro hm
  have := Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s i) hm
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same] at this
  omega

lemma eq_C_of_pderiv (f : R) (h : ∀ i, pderiv i f = 0) : f = C (coeff 0 f) := by
  ext m
  rw [coeff_C]
  split_ifs with hm
  · rw [hm]
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 (Ne.symm hm)
  have hle : Finsupp.single i 1 ≤ m := by
    rw [Finsupp.single_le_iff]; simp at hi; omega
  have := coeff_pderiv (i := i) f (m - Finsupp.single i 1)
  rw [h i, coeff_zero, tsub_add_cancel_of_le hle] at this
  have hne : (((m - Finsupp.single i 1 : Fin 2 →₀ ℕ) i : ℕ) : ℚ) + 1 ≠ 0 := by positivity
  exact ((mul_eq_zero.1 this.symm).resolve_right hne)

lemma iterate_mem {W : Submodule ℚ R} {g : R → R} (hg : ∀ v ∈ W, g v ∈ W) {v : R} (hv : v ∈ W) :
    ∀ n, g^[n] v ∈ W := by
  intro n
  induction n with
  | zero => exact hv
  | succ n ih => rw [Function.iterate_succ_apply']; exact hg _ ih

lemma exists_kernel {W : Submodule ℚ R} {g : R → R} (hg : ∀ v ∈ W, g v ∈ W)
    (hnil : ∀ v, ∃ n, g^[n] v = 0) {v : R} (hv : v ∈ W) (hv0 : v ≠ 0) :
    ∃ n, g^[n] v ∈ W ∧ g^[n] v ≠ 0 ∧ g (g^[n] v) = 0 := by
  classical
  have hn : Nat.find (hnil v) ≠ 0 := by
    intro h0
    have := Nat.find_spec (hnil v)
    rw [h0] at this
    exact hv0 this
  refine ⟨Nat.find (hnil v) - 1, iterate_mem hg hv _, Nat.find_min (hnil v) (by omega), ?_⟩
  have e : (Nat.find (hnil v) - 1).succ = Nat.find (hnil v) := by omega
  rw [← Function.iterate_succ_apply' g, e]
  exact Nat.find_spec (hnil v)

lemma C_two : (C (2 : ℚ) : R) = 2 := map_ofNat C 2
lemma C_six : (C (6 : ℚ) : R) = 6 := map_ofNat C 6
lemma C_twentyFour : (C (24 : ℚ) : R) = 24 := map_ofNat C 24
lemma pderiv_two : pderiv (1 : Fin 2) (2 : R) = 0 := by rw [← C_two]; exact pderiv_C
lemma pderiv_three : pderiv (1 : Fin 2) (3 : R) = 0 := by
  rw [show (3 : R) = C 3 from (map_ofNat C 3).symm]; exact pderiv_C

lemma prequantum_p_apply (c : ℚ) (v : R) : prequantum c (X 1) v = c • pderiv 0 v := by
  simp [prequantum, xField, pderiv_X]

lemma prequantum_x_apply (c : ℚ) (v : R) :
    prequantum c (X 0) v = X 0 * v - c • pderiv 1 v := by
  simp [prequantum, xField, pderiv_X, smul_eq_C_mul]; ring

lemma prequantum_xx_apply (c : ℚ) (v : R) :
    prequantum c (X 0 ^ 2) v = X 0 ^ 2 * v - (2 * c) • (X 0 * pderiv 1 v) := by
  simp [prequantum, xField, pderiv_X, smul_eq_C_mul, Derivation.leibniz_pow, C_two]; ring

lemma prequantum_ppp_apply (c : ℚ) (v : R) (h : pderiv 0 v = 0) :
    prequantum c (X 1 ^ 3) v = (-2 : ℚ) • (X 1 ^ 3 * v) := by
  simp [prequantum, xField, pderiv_X, smul_eq_C_mul, Derivation.leibniz_pow, h,
    C_two]; ring

lemma prequantum_step (c : ℚ) (g : R) :
    prequantum c g 1 + (prequantum c (pderiv 1 g) (X 1) - prequantum c (X 1 * pderiv 1 g) 1) =
      g - c • pderiv 0 (pderiv 1 g) := by
  simp [prequantum, xField, pderiv_X, smul_eq_C_mul, Derivation.leibniz]; ring

lemma comm_iter (N : ℕ) (y : R) :
    (⇑(pderiv (1 : Fin 2) : Derivation ℚ R R))^[N] (pderiv 0 y) =
      pderiv 0 ((⇑(pderiv (1 : Fin 2) : Derivation ℚ R R))^[N] y) := by
  induction N generalizing y with
  | zero => rfl
  | succ N ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih, pderiv_comm]

/-- The full prequantum representation `f ↦ c X_f + (f - p ∂ₚ f)` on `ℚ[x, p]` is irreducible:
`Q p = c ∂ₓ` and `Q(x)² - Q(x²) = c² ∂ₚ²` reach a nonzero constant, then `1, p` and every `g`. -/
theorem prequantum_irreducible (c : ℚ) (hc : c ≠ 0) (W : Submodule ℚ R)
    (hW : ∀ f : R, ∀ v ∈ W, prequantum c f v ∈ W) : W = ⊥ ∨ W = ⊤ := by
  rcases eq_or_ne W ⊥ with h | h
  · exact Or.inl h
  right
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have h0 : ∀ v ∈ W, pderiv 0 v ∈ W := fun v hv => by
    have := W.smul_mem c⁻¹ (hW (X 1) v hv)
    rwa [prequantum_p_apply, inv_smul_smul₀ hc] at this
  have h11 : ∀ v ∈ W, pderiv 1 (pderiv 1 v) ∈ W := fun v hv => by
    have key : c ^ 2 • pderiv 1 (pderiv 1 v) =
        prequantum c (X 0) (prequantum c (X 0) v) - prequantum c (X 0 ^ 2) v := by
      rw [prequantum_x_apply, prequantum_x_apply, prequantum_xx_apply]
      simp [Derivation.leibniz, pderiv_X, smul_eq_C_mul, C_two]; ring
    have hm : c ^ 2 • pderiv 1 (pderiv 1 v) ∈ W :=
      key ▸ W.sub_mem (hW _ _ (hW _ _ hv)) (hW _ _ hv)
    have := W.smul_mem (c ^ 2)⁻¹ hm
    rwa [inv_smul_smul₀ (pow_ne_zero 2 hc)] at this
  obtain ⟨n1, hw1, hw10, hw1x⟩ := exists_kernel h0 (iterate_pderiv_nil 0) hv hv0
  set w1 := (⇑(pderiv (0 : Fin 2) : Derivation ℚ R R))^[n1] v
  let E : R → R := fun y => pderiv 1 (pderiv 1 y)
  have hEnil : ∀ y, ∃ n, E^[n] y = 0 := fun y => by
    obtain ⟨n, hn⟩ := iterate_pderiv_nil 1 y
    refine ⟨n, ?_⟩
    have : E = (⇑(pderiv (1 : Fin 2) : Derivation ℚ R R))^[2] := rfl
    rw [this, ← Function.iterate_mul, two_mul, Function.iterate_add_apply, hn,
      Function.iterate_fixed (map_zero _)]
  obtain ⟨n2, hw2, hw20, hw2E⟩ := exists_kernel h11 hEnil hw1 hw10
  set w2 := E^[n2] w1
  have hw2x : pderiv 0 w2 = 0 := by
    have : ∀ m (y : R), pderiv 0 y = 0 → pderiv 0 (E^[m] y) = 0 := by
      intro m
      induction m with
      | zero => intro y hy; exact hy
      | succ m ih =>
        intro y hy
        rw [Function.iterate_succ_apply]
        exact ih _ (by simp only [E]; rw [pderiv_comm, pderiv_comm (σ := Fin 2) 0 1 y, hy]; simp)
    exact this n2 w1 hw1x
  set u := pderiv 1 w2
  have hu : u ∈ W := by
    have h3 : X 1 ^ 3 * w2 ∈ W := by
      have := W.smul_mem (-2 : ℚ)⁻¹ (hW (X 1 ^ 3) w2 hw2)
      rwa [prequantum_ppp_apply c w2 hw2x, inv_smul_smul₀ (by norm_num)] at this
    have key : pderiv 1 (pderiv 1 (pderiv 1 (pderiv 1 (X 1 ^ 3 * w2)))) = (24 : ℚ) • u := by
      have hE : pderiv 1 (pderiv 1 w2) = 0 := hw2E
      simp [Derivation.leibniz, Derivation.leibniz_pow, pderiv_X, hE, smul_eq_C_mul, u,
        C_twentyFour, pderiv_two, pderiv_three]; ring
    have := W.smul_mem (24 : ℚ)⁻¹ (key ▸ h11 _ (h11 _ h3))
    rwa [inv_smul_smul₀ (by norm_num)] at this
  obtain ⟨z, hz, hz0, hzd⟩ : ∃ z ∈ W, z ≠ 0 ∧ ∀ i, pderiv i z = 0 := by
    by_cases hu0 : u = 0
    · refine ⟨w2, hw2, hw20, fun i => ?_⟩
      fin_cases i
      · exact hw2x
      · exact hu0
    · refine ⟨u, hu, hu0, fun i => ?_⟩
      fin_cases i
      · show pderiv 0 (pderiv 1 w2) = 0
        rw [← pderiv_comm, hw2x, map_zero]
      · exact hw2E
  have h1 : (1 : R) ∈ W := by
    obtain ⟨a, hzC⟩ : ∃ a, z = C a := ⟨_, eq_C_of_pderiv z hzd⟩
    have ha : a ≠ 0 := fun ha => hz0 (by rw [hzC, ha, C_0])
    have := W.smul_mem a⁻¹ hz
    rwa [hzC, smul_eq_C_mul, ← C_mul, inv_mul_cancel₀ ha, C_1] at this
  have hX1 : (X 1 : R) ∈ W := by
    have h3 : (X 1 ^ 3 : R) ∈ W := by
      have := W.smul_mem (-2 : ℚ)⁻¹ (hW (X 1 ^ 3) 1 h1)
      rwa [prequantum_ppp_apply c 1 (by simp), mul_one, inv_smul_smul₀ (by norm_num)] at this
    have key : pderiv 1 (pderiv 1 (X 1 ^ 3 : R)) = (6 : ℚ) • X 1 := by
      simp [Derivation.leibniz_pow, pderiv_X, smul_eq_C_mul, C_six, pderiv_three]; ring
    have := W.smul_mem (6 : ℚ)⁻¹ (key ▸ h11 _ h3)
    rwa [inv_smul_smul₀ (by norm_num)] at this
  have hstep : ∀ g, g - c • pderiv 0 (pderiv 1 g) ∈ W := fun g =>
    prequantum_step c g ▸ W.add_mem (hW g 1 h1)
      (W.sub_mem (hW (pderiv 1 g) (X 1) hX1) (hW (X 1 * pderiv 1 g) 1 h1))
  have hall : ∀ N (g : R), (⇑(pderiv (1 : Fin 2) : Derivation ℚ R R))^[N] g = 0 → g ∈ W := by
    intro N
    induction N with
    | zero => intro g hg; rw [Function.iterate_zero_apply] at hg; rw [hg]; exact W.zero_mem
    | succ N ih =>
      intro g hg
      have hd : pderiv 0 (pderiv 1 g) ∈ W := ih _ (by
        rw [comm_iter, ← Function.iterate_succ_apply, hg, map_zero])
      have := W.add_mem (hstep g) (W.smul_mem c hd)
      rwa [sub_add_cancel] at this
  rw [eq_top_iff]
  intro g _
  obtain ⟨N, hN⟩ := iterate_pderiv_nil 1 g
  exact hall N g hN

/-- The prequantization of every observable of `T*𝔸¹`, with basic observables all of `ℚ[x, p]`. -/
def prequantumAll (c : ℚ) (hc : c ≠ 0) : canonicalForm.GeometricQuantization c R Set.univ where
  observables := ⊤
  one_mem := Submodule.mem_top
  lie_mem _ _ := Submodule.mem_top
  quantize := prequantum c ∘ₗ (⊤ : Submodule ℚ R).subtype
  quantize_one := prequantum_one c
  dirac f g := prequantum_dirac c f g
  ne_zero := hc
  nontrivial := inferInstance
  generators_subset := fun _ _ => Submodule.mem_top
  adjoin_generators := Algebra.adjoin_univ ℚ R
  irreducible W hW := prequantum_irreducible c hc W fun f v hv => hW f (Set.mem_univ f) v hv

/-- The choice of basic observables matters: with `B = ℚ[x, p]` in place of the coordinates
(`not_geometricQuantization_prequantum`), the Kostant–Souriau prequantization is a geometric
quantization of `T*𝔸¹` whose observables are all polynomials, for every `c ≠ 0`.
Catalogue: rt-def-geometric-quantization-2. -/
theorem exists_geometricQuantization_top (c : ℚ) (hc : c ≠ 0) :
    ∃ Q : canonicalForm.GeometricQuantization c R Set.univ, Q.observables = ⊤ ∧
      ∀ f : Q.observables, Q.quantize f = prequantum c f :=
  ⟨prequantumAll c hc, rfl, fun _ => rfl⟩

end Prequantum

end HamiltonianSpaceSanity

