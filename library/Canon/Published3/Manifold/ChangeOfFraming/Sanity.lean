/-
Tests for the change of a framing by a map to the general linear group.
-/
import Canon.Manifold.Framing.Sanity
import Canon.Published3.Manifold.ChangeOfFraming
import Canon.Topology.VectorBundle.Framing

/-!
# Tests for the change of a framing

* The `i`-th vector of the changed frame is the combination of the vectors of the frame with the
  entries of the `i`-th column of the matrix.
* The maps to `GL(n, ℝ)` act on the right, freely and transitively: a framing is obtained from
  another one by exactly one map.
* The changed frame is the image of the frame under the right action of the matrix on the
  frame bundle.
* A continuous map with values of positive determinant changes a framing of an oriented manifold to
  a framing.  For minus the identity on `ℝ³`, of negative determinant, this fails.
* Example: in the plane, a shear changes the frame `(e₀, e₁)` to `(e₀, e₀ + e₁)`.
-/

namespace Published3.ChangeOfFramingSanity

open scoped Manifold

variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  (τ τ' : (x : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace I x)
  (g h : M → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))

/-- The `i`-th vector of the changed frame is the sum of the vectors of the frame, multiplied by the
entries of the `i`-th column of the matrix. -/
theorem changeFraming_apply_single (x : M) (i : Fin n) :
    changeFraming τ g x (EuclideanSpace.single i 1) =
      ∑ j, g x (EuclideanSpace.single i 1) j • τ x (EuclideanSpace.single j 1) := by
  have h : ∀ v : EuclideanSpace ℝ (Fin n), v = ∑ j, v j • EuclideanSpace.single j (1 : ℝ) := by
    intro v
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  refine (congrArg (τ x) (h (g x (EuclideanSpace.single i 1)))).trans ?_
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => map_smul (τ x) _ _

/-- The change by the identity does nothing. -/
theorem changeFraming_refl : changeFraming τ (fun _ => LinearEquiv.refl ℝ _) = τ := by
  funext x
  ext v
  rfl

/-- The maps to the linear group act on the right: `(τ · g) · h = τ · (g h)`. -/
theorem changeFraming_changeFraming :
    changeFraming (changeFraming τ g) h = changeFraming τ fun x => (h x).trans (g x) := rfl

/-- One framing turns another one into a map to the linear group: there is exactly one map that
changes the first to the second. -/
theorem existsUnique_changeFraming_eq :
    ∃! g : M → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n),
      changeFraming τ g = τ' := by
  refine ⟨fun x => (τ' x).trans (τ x).symm, ?_, ?_⟩
  · funext x
    ext v
    exact (τ x).apply_symm_apply _
  · rintro g rfl
    funext x
    ext1 v
    exact ((τ x).symm_apply_apply _).symm

open Bundle Bundle.FrameBundle in
/-- The changed frame is the image of the frame under the right action on the frame bundle of
the matrix of `g x`. -/
theorem op_smul_frame (x : M) :
    MulOpposite.op (toGL n (((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.trans (g x)).trans
        (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)))) •
      (⟨x, (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.trans (τ x)⟩ :
        TotalSpace (GL (Fin n) ℝ) (Frame n fun y : M => TangentSpace I y)) =
      ⟨x, (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.trans (changeFraming τ g x)⟩ := by
  rw [smul_def, MulOpposite.unop_op, MulEquiv.symm_apply_apply]
  rfl

/-- A continuous map with values of positive determinant changes a framing of an oriented manifold
to a framing. -/
theorem isFraming_changeFraming [IsManifold I 1 M] {o : Manifold.Orientation I M}
    (hτ : Manifold.IsFraming o τ)
    (hg : Continuous fun q : M × EuclideanSpace ℝ (Fin n) => g q.1 q.2)
    (hdet : ∀ x, 0 < LinearMap.det
      (g x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))) :
    Manifold.IsFraming o (changeFraming τ g) :=
  hτ.trans_of_forall_det_pos g hg hdet

/-- Minus the identity does not change the framing of `ℝ³` by the standard basis to a framing for
the same orientation. -/
theorem not_isFraming_changeFraming_neg :
    ¬ Manifold.IsFraming (Manifold.Orientation.euclidean 3)
      (changeFraming (I := 𝓡 3) (M := EuclideanSpace ℝ (Fin 3))
        (fun _ => LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3))) fun _ => LinearEquiv.neg ℝ) :=
  Manifold.not_isFraming_euclidean_neg _ fun _ => rfl

/-- The shear of the plane that fixes `e₀` and takes `e₁` to `e₀ + e₁`. -/
def shear : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun v := !₂[v 0 + v 1, v 1]
  invFun v := !₂[v 0 - v 1, v 1]
  map_add' v w := by ext i; fin_cases i <;> simp; ring
  map_smul' c v := by ext i; fin_cases i <;> simp; ring
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv v := by ext i; fin_cases i <;> simp

/-- In the plane with its standard frame, the second vector of the frame changed by the shear is
`e₀ + e₁`. -/
theorem changeFraming_shear (x : EuclideanSpace ℝ (Fin 2)) :
    changeFraming (I := 𝓡 2) (M := EuclideanSpace ℝ (Fin 2))
      (fun _ => LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2))) (fun _ => shear) x
        (EuclideanSpace.single 1 1) = !₂[(1 : ℝ), 1] := by
  have h : shear (EuclideanSpace.single 1 1) = !₂[(1 : ℝ), 1] := by
    ext i
    fin_cases i <;> simp [shear]
  exact h

end Published3.ChangeOfFramingSanity
