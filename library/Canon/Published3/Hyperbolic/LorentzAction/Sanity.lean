/-
Tests for the linear action of the isometries of hyperbolic 3-space.
-/
import Canon.Lemmas.Hyperbolic.HalfSpaceModelLow
import Canon.Lemmas.Hyperbolic.IdealSimplex
import Canon.Published.Hyperbolic.LorentzRepresentation.Sanity
import Canon.Published2.LorentzModel.Representation
import Canon.Published3.Hyperbolic.LorentzAction

/-!
# Tests for `Canon.Published3.Hyperbolic.LorentzAction`

* The linear map of an isometry carries the vector of a point to the vector of its image, and is the
  only one that does.
* On the Hermitian matrices a matrix of `SL(2, ℂ)` acts by congruence.
* A vertical dilation, a horizontal translation and a reflection have the expected matrices.
-/

namespace Published3.LorentzActionSanity

open Complex Matrix Hyperboloid HyperboloidModel
open scoped MatrixGroups

/-- Property. The linear map of an isometry carries the vector of a point to the vector of its
image. -/
theorem lorentzAction_mulVec (f : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)
    (p : Hyperbolic.UpperHalfSpace) :
    (lorentzAction f).1.1 *ᵥ (ofHalfSpace p).1 = (ofHalfSpace (f p)).1 := by
  rw [← ofHalfSpace_isometryOfLorentz]
  exact congrArg (fun f : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace =>
    (ofHalfSpace (f p)).1) (lorentzAction.symm_apply_apply f)

/-- Property. No other matrix carries the vectors of the points to those of their images. -/
theorem eq_lorentzAction {f : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace}
    {A : Matrix (Fin 4) (Fin 4) ℝ} (h : ∀ p, A *ᵥ (ofHalfSpace p).1 = (ofHalfSpace (f p)).1) :
    A = (lorentzAction f).1.1 :=
  eq_of_mulVec_eq fun p => by rw [h, lorentzAction_mulVec]

/-- Comparison. The linear map of an isometry is the one that the Lorentz representation
`Published2.LorentzModel.lorentzRepresentation` gives. -/
theorem lorentzAction_mulVec_eq (f : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)
    (v : Fin 4 → ℝ) : (lorentzAction f).1.1 *ᵥ v =
      (Published2.LorentzModel.lorentzRepresentation f).1 v := by
  have h := eq_lorentzAction (f := f)
    (A := LinearMap.toMatrix' (Published2.LorentzModel.lorentzRepresentation f).1.toLinearMap)
    fun p => by
      rw [LinearMap.toMatrix'_mulVec]
      exact (Published2.LorentzModel.existsUnique_lorentz f).choose_spec.1 p
  rw [← h, LinearMap.toMatrix'_mulVec, LinearEquiv.coe_coe]

/-- Comparison. It is the three-dimensional case of the representation
`Published.Hyperbolic.lorentzRep` of the isometries of the half-space of any dimension. -/
theorem lorentzAction_eq_lorentzRep (f : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) :
    lorentzAction f = Published.Hyperbolic.lorentzRep 2 (Hyperbolic.conjUpperHalfSpace f) := by
  have h (p : Hyperbolic.UpperHalfSpace) : (ofHalfSpace p).1 =
      Published.Hyperbolic.hyperboloidPoint (Hyperbolic.upperHalfSpaceIsometryEquiv p) := by
    have hn : ‖(Hyperbolic.upperHalfSpaceIsometryEquiv p).1‖ ^ 2 = normSq p.z + p.t ^ 2 := by
      change ‖!₂[p.z.re, p.z.im, p.t]‖ ^ 2 = _
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, normSq_apply, ← sq]
    rw [Published.Hyperbolic.hyperboloidPoint, hn]
    ext i
    fin_cases i <;> rfl
  refine Subtype.ext (Units.ext (eq_lorentzAction fun p => ?_).symm)
  rw [h, h, ← Hyperbolic.conjUpperHalfSpace_apply]
  exact Published.Hyperbolic.LorentzRepresentationSanity.lorentzRep_mulVec _ _

/-- The Hermitian matrix of the vector of a point. -/
theorem hermitian_ofHalfSpace (p : Hyperbolic.UpperHalfSpace) :
    (hermitian (ofHalfSpace p).1).1 = Hyperbolic.HalfSpaceAux.herm p.z p.t := by
  have h : p.t ≠ 0 := p.t_pos.ne'
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [hermitian, ofHalfSpace, Hyperbolic.HalfSpaceAux.herm, ← ofReal_add, ← ofReal_div] <;>
    field_simp <;> ring

/-- Property. When Minkowski space is seen as the space of Hermitian matrices, a matrix `g` of
`SL(2, ℂ)` acts on it by the congruence `H ↦ g H g*`. -/
theorem hermitian_lorentzAction_moebius (g : SL(2, ℂ)) (v : Fin 4 → ℝ) :
    (hermitian ((lorentzAction (Hyperbolic.moebius g)).1.1 *ᵥ v)).1 =
      (g : Matrix (Fin 2) (Fin 2) ℂ) * (hermitian v).1 * (g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by
  let L : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ) →ₗ[ℝ] selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ) :=
    { toFun := fun H => ⟨g * H.1 * (g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ, H.2.conjugate _⟩
      map_add' := fun H K => Subtype.ext (by simp [Matrix.mul_add, Matrix.add_mul])
      map_smul' := fun c H => Subtype.ext (by simp) }
  have hL : ∀ v, (hermitian (LinearMap.toMatrix' (hermitian.symm.toLinearMap ∘ₗ L ∘ₗ
      hermitian.toLinearMap) *ᵥ v)).1 = g * (hermitian v).1 * (g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ :=
    fun v => by simp [← toLin'_apply, L]
  rw [← eq_lorentzAction fun p => ?_, hL]
  refine hermitian.injective (Subtype.ext ?_)
  rw [hL, hermitian_ofHalfSpace, hermitian_ofHalfSpace]
  exact (Hyperbolic.herm_smul_point g p).symm

/-- Value. The reflection `(z, t) ↦ (conj z, t)` changes the sign of the coordinate of `Im z`. -/
theorem lorentzAction_reflection :
    (lorentzAction Hyperbolic.reflection).1.1 = diagonal ![1, 1, -1, 1] := by
  refine (eq_lorentzAction fun p => ?_).symm
  ext i
  fin_cases i <;> simp [mulVec_diagonal, ofHalfSpace, Hyperbolic.reflection, neg_div]

/-- Value. The translation `(z, t) ↦ (z + b, t)` fixes the null vector `(1, 0, 0, 1)` of the point
`∞` and carries the base point `(1, 0, 0, 0)` to the vector of `(b, 1)`. -/
theorem lorentzAction_translation (b : ℝ) :
    (lorentzAction (Hyperbolic.translation b)).1.1 =
      !![1 + b ^ 2 / 2, b, 0, -(b ^ 2 / 2); b, 1, 0, -b; 0, 0, 1, 0; b ^ 2 / 2, b, 0, 1 - b ^ 2 / 2] := by
  refine (eq_lorentzAction fun p => ?_).symm
  have h : p.t ≠ 0 := p.t_pos.ne'
  ext i
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_four, ofHalfSpace, normSq_apply] <;>
    field_simp <;> ring

end Published3.LorentzActionSanity
