import Canon.Published.Hyperbolic.LorentzRepresentation

/-!
# Tests for the Lorentz transformations of the isometries of hyperbolic space

The matrix of an isometry `g` maps the point of the hyperboloid that corresponds to `x` to the one
that corresponds to `g x`, and it is the only matrix with this property. For the dilation by `eˢ`
of the upper half-plane it is a boost, and for a horizontal translation it is a unipotent matrix.
-/

noncomputable section

open Hyperbolic (HalfSpaceModel)
open Hyperboloid Matrix

namespace Published.Hyperbolic

namespace LorentzRepresentationSanity

variable {n : ℕ}

/-- The matrix of an isometry `g` maps the point of the hyperboloid that corresponds to `x` to the
one that corresponds to `g x`. -/
theorem lorentzRep_mulVec (g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n) (x : HalfSpaceModel n) :
    ((lorentzRep n g).1 : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) *ᵥ hyperboloidPoint x =
      hyperboloidPoint (g x) := by
  have h : lorentzHom n (lorentzRep n g) = g :=
    (MulEquiv.ofBijective (lorentzHom n) (bijective_lorentzHom n)).apply_symm_apply g
  have h1 : lorentzPerm (lorentzRep n g) x = g x := DFunLike.congr_fun h x
  rw [← hyperboloidPoint_lorentzPerm, h1]

/-- The matrix of an isometry `g` is the only one that maps the image of `x` to the image of `g x`
for all points `x`. -/
theorem coe_lorentzRep_eq (g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n)
    (M : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ)
    (h : ∀ x, M *ᵥ hyperboloidPoint x = hyperboloidPoint (g x)) :
    ((lorentzRep n g).1 : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) = M := by
  refine eq_of_forall_mulVec_eq fun X hX => ?_
  obtain ⟨x, rfl⟩ := exists_hyperboloidPoint_eq hX
  rw [lorentzRep_mulVec, h]

/-- The image of a point `(a, t)` of the upper half-plane on the hyperboloid. -/
theorem hyperboloidPoint_plane (a t : ℝ) (ht : 0 < t) :
    hyperboloidPoint (⟨!₂[a, t], ht⟩ : HalfSpaceModel 1) =
      ![(a ^ 2 + t ^ 2 + 1) / (2 * t), a / t, (a ^ 2 + t ^ 2 - 1) / (2 * t)] := by
  have h : ‖!₂[a, t]‖ ^ 2 = a ^ 2 + t ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    rfl
  rw [← h]
  funext i
  fin_cases i <;> rfl

/-- The points of the upper half-plane are the pairs `(a, t)` with `t > 0`. -/
theorem exists_eq_mk (x : HalfSpaceModel 1) :
    ∃ (a t : ℝ) (ht : 0 < t), x = ⟨!₂[a, t], ht⟩ := by
  refine ⟨x.1 0, x.1 1, x.2, Subtype.ext ?_⟩
  ext i
  fin_cases i <;> rfl

/-- The dilation of the upper half-plane by `eˢ` is the boost by `s` in the plane of the first and
the last coordinate. -/
theorem lorentzRep_dilation (s : ℝ) :
    ((lorentzRep 1 (HalfSpaceModel.dilation (Real.exp s) (Real.exp_pos s))).1 :
      Matrix (Fin 3) (Fin 3) ℝ) =
        !![Real.cosh s, 0, Real.sinh s; 0, 1, 0; Real.sinh s, 0, Real.cosh s] := by
  refine coe_lorentzRep_eq _ _ fun x => ?_
  obtain ⟨a, t, ht, rfl⟩ := exists_eq_mk x
  have h : HalfSpaceModel.dilation (Real.exp s) (Real.exp_pos s) (⟨!₂[a, t], ht⟩) =
      ⟨!₂[Real.exp s * a, Real.exp s * t], mul_pos (Real.exp_pos s) ht⟩ := by
    refine Subtype.ext ?_
    ext i
    fin_cases i <;> rfl
  rw [h, hyperboloidPoint_plane, hyperboloidPoint_plane]
  have he := Real.exp_pos s
  ext i
  fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Real.cosh_eq, Real.sinh_eq, Real.exp_neg]
    field_simp
    ring
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    field_simp
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Real.cosh_eq, Real.sinh_eq, Real.exp_neg]
    field_simp
    ring

/-- The translation of the upper half-plane by `a` is a unipotent Lorentz transformation. -/
theorem lorentzRep_translation (a : ℝ) :
    ((lorentzRep 1 (HalfSpaceModel.translation !₂[a, 0] rfl)).1 :
      Matrix (Fin 3) (Fin 3) ℝ) =
        !![1 + a ^ 2 / 2, a, -(a ^ 2 / 2); a, 1, -a; a ^ 2 / 2, a, 1 - a ^ 2 / 2] := by
  refine coe_lorentzRep_eq _ _ fun x => ?_
  obtain ⟨b, t, ht, rfl⟩ := exists_eq_mk x
  have h : HalfSpaceModel.translation !₂[a, 0] rfl (⟨!₂[b, t], ht⟩) = ⟨!₂[b + a, t], ht⟩ := by
    refine Subtype.ext ?_
    ext i
    fin_cases i
    · rfl
    · exact add_zero t
  rw [h, hyperboloidPoint_plane, hyperboloidPoint_plane]
  ext i
  fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    field_simp
    ring
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    field_simp
    ring
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    field_simp
    ring

end LorentzRepresentationSanity

end Published.Hyperbolic

end
