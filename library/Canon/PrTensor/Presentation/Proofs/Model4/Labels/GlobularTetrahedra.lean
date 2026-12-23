import Canon.PrTensor.Presentation.Proofs.Model4.Labels.GlobularMem

/-!
# Globular tetrahedra

The vertices of a globular simplex are degenerate in the later directions. So a 3-simplex of the
first direction is globular when it is globular in the slice and two of its faces are globular.

## Main results

* `BraidedDualizability.BrTensModel.mem_globular_tetrahedron`: the criterion.
-/

universe u

noncomputable section

open CategoryTheory Simplicial Opposite
open HigherCat Canon Canon.MultiSimplicialSpace

namespace BraidedDualizability.BrTensModel

variable {n : ℕ} {X : MultiSimplicialSpace.{u} (n + 1)}

/-- The vertices of a globular simplex in the first direction are degenerate. -/
theorem exists_toZero_of_mem_globular {a : SimplexCategory} {κ : MultiSimplex n}
    {d : SimplexCategoryᵒᵖ} {σ : ((X.slice.obj (op a)).obj (op κ)).obj d}
    (h : σ ∈ (globularSubcomplex X (op ((MultiSimplex.cons n).obj (a, κ)))).obj d)
    (θ : ⦋0⦌ ⟶ a) : ∃ x : (X.obj (op (zeroIndex (n + 1)))).obj d,
      (X.map (HigherCat.toZero ((MultiSimplex.cons n).obj (⦋0⦌, κ))).op).app d x =
        ((X.slice.map θ.op).app (op κ)).app d σ := by
  let j : MultiSimplex (n + 1) := (MultiSimplex.cons n).obj (⦋0⦌, κ)
  let c : zeroIndex (n + 1) ⟶ j := fun l => SimplexCategory.const _ _ 0
  have hc : collapseAfter 0 j = HigherCat.toZero j ≫ c := funext fun l => by
    induction l using Fin.cases with
    | zero => exact @Subsingleton.elim (⦋0⦌ ⟶ ⦋0⦌) _ _ _
    | succ l => exact (if_pos (Fin.succ_pos l)).trans rfl
  have e := h 0 j ((MultiSimplex.cons n).map ((θ, 𝟙 κ) : ((⦋0⦌, κ) : SimplexCategory × _) ⟶ (a, κ)))
    rfl
  rw [hc, ← map_app_map_app X] at e
  exact ⟨_, e⟩

/-- A tetrahedron that is globular in the slice is globular when two faces with all the vertices
are. -/
theorem mem_globular_tetrahedron {κ : MultiSimplex n} {d : SimplexCategoryᵒᵖ}
    {σ : ((X.slice.obj (op ⦋3⦌)).obj (op κ)).obj d}
    (h₃ : ((faceMap X 3).app (op κ)).app d σ ∈
      (globularSubcomplex X (op ((MultiSimplex.cons n).obj (⦋2⦌, κ)))).obj d)
    (h₀ : ((faceMap X 0).app (op κ)).app d σ ∈
      (globularSubcomplex X (op ((MultiSimplex.cons n).obj (⦋2⦌, κ)))).obj d)
    (h : σ ∈ (globularSubcomplex (X.slice.obj (op ⦋3⦌)) (op κ)).obj d) :
    σ ∈ (globularSubcomplex X (op ((MultiSimplex.cons n).obj (⦋3⦌, κ)))).obj d := by
  refine mem_globular_cons (fun θ => ?_) h
  have key : ∀ (i : Fin 4) (ν : ⦋0⦌ ⟶ ⦋2⦌),
      ((X.slice.map (ν ≫ SimplexCategory.δ i).op).app (op κ)).app d σ =
        ((X.slice.map ν.op).app (op κ)).app d (((faceMap X i).app (op κ)).app d σ) := fun i ν => by
    rw [op_comp, Functor.map_comp]
    rfl
  obtain ⟨a, rfl⟩ : ∃ a, θ = SimplexCategory.const ⦋0⦌ ⦋3⦌ a :=
    ⟨θ.toOrderHom 0, SimplexCategory.eq_const_of_zero θ⟩
  have hθ : ∀ (i : Fin 4) (b : Fin 3), SimplexCategory.const ⦋0⦌ ⦋2⦌ b ≫ SimplexCategory.δ i =
      SimplexCategory.const ⦋0⦌ ⦋3⦌ (i.succAbove b) := fun i b => rfl
  obtain ⟨b, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last a
  · rw [← Fin.succAbove_last, ← hθ, key]
    exact exists_toZero_of_mem_globular h₃ _
  · rw [← Fin.succ_last, ← Fin.succAbove_zero, ← hθ, key]
    exact exists_toZero_of_mem_globular h₀ _

end BraidedDualizability.BrTensModel

end
