/-
Tests for `Canon.Published2.LinearSymplectic`.
-/
import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler
import Canon.Geometry.Manifold.Symplectic.Tame
import Canon.Published2.LinearSymplectic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic

/-!
# Tests for tame and compatible linear complex structures

* On a Hermitian vector space multiplication by `i` is compatible with the imaginary part of the
  inner product, and the associated form is the real part.  Multiplication by `-i` is not tamed.
* In coordinates on the plane: the quarter turn is compatible with the area form; twice the quarter
  turn is not tamed, as its square is not `-1`, although the form is positive; nor is the quarter turn
  tamed by a form with a symmetric part.
* On `ℂ²` the complex structure `(z, w) ↦ (i z + a w̄, i w)` is tamed exactly for `|a| < 2` and
  compatible only for `a = 0`.
* A complex structure is compatible with a symplectic form exactly when the associated form is an
  inner product.
* On a plane every tamed structure is compatible.
* A field of complex structures on a symplectic manifold is tame in the sense of the library exactly
  when it is tamed on every tangent space.
-/

namespace Published2.LinearSymplecticSanity

noncomputable section

open scoped InnerProductSpace
open Published2.LinearSymplectic

/-! ### The standard structure -/

section Hermitian

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The symplectic form of a Hermitian vector space, as a bilinear form over the reals. -/
def hermitianForm : LinearMap.BilinForm ℝ E :=
  LinearMap.mk₂ ℝ EmbeddedKahler.symplecticForm
    (fun v v' w => by simp [EmbeddedKahler.symplecticForm, inner_add_left])
    (fun c v w => by
      rw [EmbeddedKahler.symplecticForm, EmbeddedKahler.symplecticForm, ← Complex.coe_smul,
        inner_smul_left, Complex.conj_ofReal, Complex.im_ofReal_mul, smul_eq_mul])
    (fun v w w' => by simp [EmbeddedKahler.symplecticForm, inner_add_right])
    (fun c v w => by
      rw [EmbeddedKahler.symplecticForm, EmbeddedKahler.symplecticForm, ← Complex.coe_smul,
        inner_smul_right, Complex.im_ofReal_mul, smul_eq_mul])

/-- Multiplication by `i`. -/
def timesI : E →ₗ[ℝ] E where
  toFun v := Complex.I • v
  map_add' v w := smul_add _ v w
  map_smul' c v := smul_comm _ c v

variable {E}

theorem hermitianForm_apply (v w : E) : hermitianForm E v w = (⟪v, w⟫_ℂ).im := rfl

theorem timesI_apply (v : E) : timesI E v = Complex.I • v := rfl

/-- On complex lines the form is the square of the norm. -/
theorem hermitianForm_timesI (v w : E) : hermitianForm E v (timesI E w) = (⟪v, w⟫_ℂ).re := by
  rw [hermitianForm_apply, timesI_apply, inner_smul_right, Complex.I_mul_im]

theorem hermitianForm_isAlt : (hermitianForm E).IsAlt := fun v => by
  rw [hermitianForm_apply, inner_self_eq_norm_sq_to_K]
  norm_cast

theorem hermitianForm_pos (v : E) (hv : v ≠ 0) : 0 < hermitianForm E v (timesI E v) := by
  have h : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) v
  rw [hermitianForm_timesI, h]
  have := norm_pos_iff.2 hv
  positivity

theorem hermitianForm_nondegenerate : (hermitianForm E).Nondegenerate := by
  refine ⟨fun v h => ?_, fun v h => ?_⟩ <;> by_contra hv
  · exact (hermitianForm_pos v hv).ne' (h _)
  · exact (hermitianForm_pos v hv).ne' (by rw [← neg_eq_zero, hermitianForm_isAlt.neg_eq, h])

/-- Multiplication by `i` is compatible with the symplectic form of a Hermitian vector space. -/
theorem isCompatible_timesI : IsCompatible (hermitianForm E) (timesI E) where
  isAlt := hermitianForm_isAlt
  nondegenerate := hermitianForm_nondegenerate
  apply_apply v := by simp [timesI_apply, smul_smul]
  pos := hermitianForm_pos
  map_map v w := by
    rw [hermitianForm_apply, hermitianForm_apply, timesI_apply, timesI_apply, inner_smul_left,
      inner_smul_right, ← mul_assoc]
    simp

/-- The associated form is the real part of the inner product. -/
theorem associatedForm_timesI (v w : E) :
    associatedForm (hermitianForm E) (timesI E) v w = (⟪v, w⟫_ℂ).re :=
  hermitianForm_timesI v w

end Hermitian

/-! ### General properties -/

section General

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ω : LinearMap.BilinForm ℝ V} {J : V →ₗ[ℝ] V}

theorem associatedForm_apply (v w : V) : associatedForm ω J v w = ω v (J w) := rfl

/-- The opposite of a tamed structure is tamed by the opposite form. -/
theorem isTamed_neg_neg (h : IsTamed ω J) : IsTamed (-ω) (-J) where
  isAlt v := by simp [h.isAlt v]
  nondegenerate := by
    refine ⟨fun v hv => h.nondegenerate.1 v fun w => ?_, fun v hv => h.nondegenerate.2 v fun w => ?_⟩
    · simpa using hv w
    · simpa using hv w
  apply_apply v := by simp [h.apply_apply]
  pos v hv := by simpa using h.pos v hv

/-- The opposite of a tamed structure is not tamed by the same form. -/
theorem not_isTamed_neg [Nontrivial V] (h : IsTamed ω J) : ¬ IsTamed ω (-J) := fun h' => by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have := h.pos v hv
  have := h'.pos v hv
  simp only [LinearMap.neg_apply, map_neg] at this
  linarith

/-- A complex structure is compatible with a symplectic form exactly when the associated form is an
inner product. -/
theorem isCompatible_iff (hω : ω.IsAlt) (hJ : ∀ v, J (J v) = -v) :
    IsCompatible ω J ↔ (associatedForm ω J).IsSymm ∧ ∀ v, v ≠ 0 → 0 < associatedForm ω J v v := by
  constructor
  · refine fun h => ⟨⟨fun v w => ?_⟩, h.pos⟩
    rw [associatedForm_apply, associatedForm_apply, ← h.map_map v, hJ, map_neg, hω.neg_eq]
  · refine fun ⟨hs, hp⟩ => ?_
    have hp' : ∀ v, v ≠ 0 → 0 < ω v (J v) := hp
    refine ⟨⟨hω, ⟨fun v h => ?_, fun v h => ?_⟩, hJ, hp'⟩, fun v w => ?_⟩
    · by_contra hv
      exact (hp' v hv).ne' (h _)
    · by_contra hv
      exact (hp' v hv).ne' (by rw [← neg_eq_zero, hω.neg_eq, h])
    · have := hs.eq (J v) w
      rw [associatedForm_apply, associatedForm_apply, hJ, map_neg, hω.neg_eq] at this
      exact this

/-- On a plane every tamed complex structure is compatible. -/
theorem isCompatible_of_finrank (hV : Module.finrank ℝ V = 2) (h : IsTamed ω J) :
    IsCompatible ω J := by
  refine ⟨h, fun v w => ?_⟩
  by_cases hv : v = 0
  · simp [hv]
  have hli : LinearIndependent ℝ ![v, J v] := by
    refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    have h₁ : a = 0 := by
      have := congrArg (fun u => ω u (J v)) hab
      simpa [h.isAlt (J v), (h.pos v hv).ne'] using this
    have h₂ : b = 0 := by
      have := congrArg (fun u => ω v u) hab
      simpa [h.isAlt v, (h.pos v hv).ne'] using this
    exact ⟨h₁, h₂⟩
  have : FiniteDimensional ℝ V := .of_finrank_pos (by omega)
  have hw : w ∈ Submodule.span ℝ (Set.range ![v, J v]) := by
    rw [hli.span_eq_top_of_card_eq_finrank' (by simp [hV])]
    trivial
  simp only [Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.singleton_union] at hw
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hw
  have := h.isAlt.neg_eq v (J v)
  simp [h.apply_apply, h.isAlt v, h.isAlt (J v), ← this]

end General

/-! ### Matrices -/

/-- The quarter turn of the plane is compatible with the area form. -/
theorem isCompatible_plane :
    IsCompatible (Matrix.toBilin' !![0, 1; -1, 0]) (Matrix.toLin' !![0, -1; 1, 0]) := by
  have hp (v : Fin 2 → ℝ) (hv : v ≠ 0) : 0 < v 0 * v 0 + v 1 * v 1 := by
    by_contra! h
    exact hv (by ext i; fin_cases i <;> simp <;> nlinarith [mul_self_nonneg (v 0),
      mul_self_nonneg (v 1)])
  refine (isCompatible_iff (fun v => ?_) fun v => ?_).2 ⟨⟨fun v w => ?_⟩, fun v hv => ?_⟩
  · simp [Matrix.toBilin'_apply, Fin.sum_univ_two]
    ring
  · ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct]
  · simp [associatedForm_apply, Matrix.toBilin'_apply, Fin.sum_univ_two, dotProduct]
    ring
  · simpa [associatedForm_apply, Matrix.toBilin'_apply, Fin.sum_univ_two, Matrix.mulVec,
      dotProduct] using hp v hv

/-- The area form and the quarter turn of the plane have the dot product as their associated form. -/
theorem associatedForm_plane (v w : Fin 2 → ℝ) :
    associatedForm (Matrix.toBilin' !![0, 1; -1, 0]) (Matrix.toLin' !![0, -1; 1, 0]) v w =
      v ⬝ᵥ w := by
  simp [associatedForm_apply, Matrix.toBilin'_apply, Fin.sum_univ_two, dotProduct]

/-- Twice the quarter turn is no complex structure. -/
theorem not_isTamed_double :
    ¬ IsTamed (Matrix.toBilin' !![0, 1; -1, 0]) (Matrix.toLin' !![0, -2; 2, 0]) := fun h => by
  have := congrFun (h.apply_apply ![1, 0]) 0
  norm_num [Matrix.mulVec, dotProduct] at this

/-- A form with a symmetric part is not symplectic. -/
theorem not_isTamed_of_not_isAlt :
    ¬ IsTamed (Matrix.toBilin' !![1, 1; -1, 0]) (Matrix.toLin' !![0, -1; 1, 0]) := fun h => by
  have := h.isAlt ![1, 0]
  norm_num [Matrix.toBilin'_apply, Fin.sum_univ_two] at this

/-- In four dimensions a structure that is only tame. -/
theorem not_isCompatible_four :
    ¬ IsCompatible (Matrix.toBilin' !![0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, 1; 0, 0, -1, 0])
      (Matrix.toLin' !![0, -1, 1, 0; 1, 0, 0, -1; 0, 0, 0, -1; 0, 0, 1, 0]) := fun h => by
  have := h.map_map ![1, 0, 0, 0] ![0, 0, 1, 0]
  simp [Matrix.toBilin'_apply, Fin.sum_univ_four] at this

/-! ### A structure that is tamed and not compatible -/

section Shear

open ComplexConjugate

/-- The complex structure `(z, w) ↦ (i z + a w̄, i w)` of `ℂ²`. -/
def shear (a : ℝ) : EuclideanSpace ℂ (Fin 2) →ₗ[ℝ] EuclideanSpace ℂ (Fin 2) where
  toFun v := !₂[Complex.I * v 0 + a * conj (v 1), Complex.I * v 1]
  map_add' v w := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c v := by
    ext i
    fin_cases i <;> simp <;> ring

theorem hermitianForm_shear (a : ℝ) (v : EuclideanSpace ℂ (Fin 2)) :
    hermitianForm _ v (shear a v) =
      ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 - a * (v 0 * v 1).im := by
  rw [hermitianForm_apply, PiLp.inner_apply]
  simp [shear, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

theorem shear_shear (a : ℝ) (v : EuclideanSpace ℂ (Fin 2)) : shear a (shear a v) = -v := by
  ext i
  fin_cases i
  · simp only [shear, LinearMap.coe_mk, AddHom.coe_mk]
    simp
    linear_combination (v 0) * Complex.I_mul_I
  · simp only [shear, LinearMap.coe_mk, AddHom.coe_mk]
    simp
    linear_combination (v 1) * Complex.I_mul_I

/-- It is tamed exactly for `|a| < 2`. -/
theorem isTamed_shear_iff (a : ℝ) : IsTamed (hermitianForm _) (shear a) ↔ |a| < 2 := by
  constructor
  · intro h
    by_contra! ha
    obtain ha | ha := le_abs'.1 ha
    · have := h.pos !₂[1, -Complex.I] fun h => one_ne_zero (congrArg (fun v => v 0) h)
      rw [hermitianForm_shear] at this
      norm_num at this
      linarith
    · have := h.pos !₂[1, Complex.I] fun h => one_ne_zero (congrArg (fun v => v 0) h)
      rw [hermitianForm_shear] at this
      norm_num at this
      linarith
  · refine fun ha => ⟨hermitianForm_isAlt, hermitianForm_nondegenerate, shear_shear a,
      fun v hv => ?_⟩
    rw [hermitianForm_shear]
    have h₁ : a * (v 0 * v 1).im ≤ |a| * (‖v 0‖ * ‖v 1‖) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, ← norm_mul]
      gcongr
      exact Complex.abs_im_le_norm _
    have h₂ : 0 < ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 := by
      have := norm_pos_iff.2 hv
      rw [← Fin.sum_univ_two (fun i => ‖v i‖ ^ 2), ← EuclideanSpace.norm_sq_eq]
      positivity
    nlinarith [two_mul_le_add_sq ‖v 0‖ ‖v 1‖, abs_nonneg a, norm_nonneg (v 0), norm_nonneg (v 1),
      mul_nonneg (norm_nonneg (v 0)) (norm_nonneg (v 1))]

/-- It is compatible only when it is multiplication by `i`. -/
theorem isCompatible_shear_iff (a : ℝ) : IsCompatible (hermitianForm _) (shear a) ↔ a = 0 := by
  constructor
  · intro h
    have := h.map_map !₂[1, 0] !₂[0, 1]
    simpa [hermitianForm_apply, shear, PiLp.inner_apply] using this
  · rintro rfl
    convert! isCompatible_timesI (E := EuclideanSpace ℂ (Fin 2)) using 1
    ext v i
    fin_cases i <;> simp [shear, timesI_apply]

end Shear

/-! ### Symplectic manifolds -/

section Manifold

open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The value of a symplectic form at a point, as a bilinear form on the tangent space. -/
def formAt (σ : SymplecticForm I M) (x : M) : LinearMap.BilinForm ℝ (TangentSpace I x) :=
  have h₀ (v w z : TangentSpace I x) : Function.update ![v, w] 0 z = ![z, w] := by
    ext i
    fin_cases i <;> rfl
  have h₁ (v w z : TangentSpace I x) : Function.update ![v, w] 1 z = ![v, z] := by
    ext i
    fin_cases i <;> rfl
  LinearMap.mk₂ ℝ (fun v w => σ.toFun x ![v, w])
    (fun v v' w => by
      have := (σ.toFun x).map_update_add ![v, w] 0 v v'
      rwa [h₀, h₀, h₀] at this)
    (fun c v w => by
      have := (σ.toFun x).map_update_smul ![v, w] 0 c v
      rwa [h₀, h₀] at this)
    (fun v w w' => by
      have := (σ.toFun x).map_update_add ![v, w] 1 w w'
      rwa [h₁, h₁, h₁] at this)
    (fun c v w => by
      have := (σ.toFun x).map_update_smul ![v, w] 1 c w
      rwa [h₁, h₁] at this)

/-- An almost complex structure on a symplectic manifold is tame exactly when it is tamed on every
tangent space. -/
theorem isTamed_iff_forall {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℝ, E) ∞ X] (σ : SymplecticForm 𝓘(ℝ, E) X)
    (J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
    (hJ : IsAlmostComplexStructure J) :
    σ.IsTamed J ↔ ∀ x, IsTamed (formAt σ x)
      (J x : TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) x) := by
  have hJ' (x : X) (v : TangentSpace 𝓘(ℝ, E) x) : J x (J x v) = -v := by
    first
      | exact hJ.1 x v
      | exact hJ.2 x v
      | exact DFunLike.congr_fun (hJ.1 x) v
      | exact DFunLike.congr_fun (hJ.2 x) v
  refine ⟨fun h x => ?_, fun h => { hJ with pos := fun x => (h x).pos }⟩
  have hσ : (formAt σ x).IsAlt := fun v => (σ.toFun x).map_eq_zero_of_eq ![v, v] (i := 0) (j := 1)
    rfl (by decide)
  refine ⟨hσ, ⟨fun v hv => σ.nondegenerate x v hv, fun v hv => σ.nondegenerate x v fun w => ?_⟩,
    hJ' x, h.pos x⟩
  have := hσ.neg_eq w v
  rw [hv, neg_zero] at this
  exact this.symm

end Manifold

end

end Published2.LinearSymplecticSanity
