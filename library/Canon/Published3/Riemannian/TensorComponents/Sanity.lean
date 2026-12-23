/-
Tests for the components of covariant tensor fields.
-/
import Canon.Lemmas.Links3.Riemannian.TensorForm
import Canon.Published3.Riemannian.TensorComponents

/-!
# Tests for the components of covariant tensor fields

* Every family of components belongs to exactly one field of multilinear forms.
* The tensor `dx ⊗ dy` on the plane, and the tensors without indices, which are the functions.
* On a point there is no non-zero tensor of positive rank.
-/

namespace Published3.Riemannian

/-- Components and fields of multilinear forms are the same: for every family of components `S`
there is exactly one field of `m`-linear forms on `ℝⁿ` with the value `S_I` on the coordinate
fields `∂_{i₁}, …, ∂_{iₘ}`. -/
theorem CovariantTensor.existsUnique_field {n m : ℕ} (S : CovariantTensor n m) :
    ∃! T : EuclideanSpace ℝ (Fin n) →
        MultilinearMap ℝ (fun _ : Fin m => EuclideanSpace ℝ (Fin n)) ℝ,
      ∀ I y, T y (fun s => EuclideanSpace.single (I s) 1) = S I y :=
  ⟨S.toForm, fun I y => S.toForm_single y I, fun _ hT => funext fun y => eq_toForm fun I => hT I y⟩

/-- The tensor field `dx ⊗ dy` on the plane: the bilinear form `(u, v) ↦ u₀ v₁` has the component
`1` for the indices `(0, 1)` and the component `0` for the three other pairs. -/
theorem CovariantTensor.dx_dy (T : MultilinearMap ℝ (fun _ : Fin 2 => EuclideanSpace ℝ (Fin 2)) ℝ)
    (hT : ∀ v, T v = v 0 0 * v 1 1) (S : CovariantTensor 2 2)
    (hS : ∀ I y, T (fun s => EuclideanSpace.single (I s) 1) = S I y) (y : EuclideanSpace ℝ (Fin 2)) :
    S ![0, 1] y = 1 ∧ S ![1, 0] y = 0 ∧ S ![0, 0] y = 0 ∧ S ![1, 1] y = 0 := by
  simp [← hS, hT]

/-- A tensor field without indices is a function. -/
theorem CovariantTensor.exists_function {n : ℕ} (S : CovariantTensor n 0) :
    ∃! f : EuclideanSpace ℝ (Fin n) → ℝ, ∀ I, S I = f :=
  ⟨S ![], fun I => congrArg S (Subsingleton.elim I ![]), fun _ hf => (hf ![]).symm⟩

/-- On a point there is only one one-form, the form zero. -/
theorem CovariantTensor.subsingleton_point : Subsingleton (CovariantTensor 0 1) :=
  ⟨fun _ _ => funext fun I => (I 0).elim0⟩

end Published3.Riemannian
