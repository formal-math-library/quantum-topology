/-
Points of labelled pins over pinned points.
-/
import Canon.CobordismProgram.Noncompact.Proofs.HalfDualizable.LabelledPins

/-!
# Labelled points over pinned points

A pinned point whose marks are the points of given labels has exactly one lift among the labelled
pins with these labels: the point and the paths stay, only the labels are added.

## Main results

* `BraidedDualizability.FramedPart.exists_labelled`: labels of the marks give a labelled point.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismProgram.Noncompact CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink

noncomputable section

namespace BraidedDualizability.FramedPart

variable {Y : SimplicialObject (SimplicialObject SSet.{u})} {S : Type u} {o : S → levelPoint Y 0}
  {a b : SimplexCategoryᵒᵖ}

/-- **A pinned point with labels of its marks is a labelled point.** -/
theorem exists_labelled (x : (((pinned Y).obj a).obj b) _⦋0⦌) (l : Fin (a.unop.len + 1) → S)
    (hl : ∀ v, (((marksLeg Y).app a).app b).app (op ⦋0⦌) x v = o (l v)) :
    ∃ y, (((labelsToMarks o).app a).app b).app (op ⦋0⦌) y = x ∧ labelsOf y = l := by
  let F := ((vertexLeg Y).app a).app b
  let G := ((labelLeg o).app a).app b
  let M := ((markLeg Y).app a).app b
  let γ : ((vertexRows (Y _⦋0⦌)).obj a).obj b ⟶ _ := 𝟙 _
  let α : (Y.obj a).obj b ⟶ _ := 𝟙 _
  have ef : F ≫ γ = α ≫ F := (Category.comp_id _).trans (Category.id_comp _).symm
  have e : G ≫ γ = ((labelRows o).app a).app b ≫ M := Category.comp_id _
  let z : Δ[0] ⟶ hoPullback F M := SSet.const x
  have hs : z ≫ hoPullback.snd F M =
      (SSet.const l : Δ[0] ⟶ _) ≫ ((labelRows o).app a).app b := by
    refine (SSet.const_comp _ _).trans (Eq.trans ?_ (SSet.const_comp _ _).symm)
    exact congrArg SSet.const (funext hl)
  have h₁ : (SSet.const l : Δ[0] ⟶ _) ≫ G =
      (z ≫ hoPullback.path F M) ≫ pathSpace.ev _ 1 := by
    rw [Category.assoc, ← hoPullback.condition₁, ← Category.assoc, hs, Category.assoc]
    rfl
  let k : Δ[0] ⟶ hoPullback F G := hoPullback.mk (z ≫ hoPullback.fst F M) (SSet.const l)
    (z ≫ hoPullback.path F M) (by rw [Category.assoc, hoPullback.condition₀, Category.assoc]) h₁
  let φ : hoPullback F G ⟶ hoPullback F M := hoPullback.map α _ γ ef e
  have hk : k ≫ φ = z := by
    refine hoPullback.hom_ext ?_ ?_ ?_
    · simp only [φ, k, Category.assoc, hoPullback.map_fst, α, Category.comp_id]
      exact hoPullback.mk_fst _ _ _ _ _
    · simp only [φ, k, Category.assoc, hoPullback.map_snd, hoPullback.mk_snd_assoc]
      exact hs.symm
    · simp only [φ, k, Category.assoc, hoPullback.map_path, γ, CategoryTheory.Functor.map_id,
        Category.comp_id]
      exact hoPullback.mk_path _ _ _ _ _
  refine ⟨SSet.yonedaEquiv k, ?_, ?_⟩
  · refine (SSet.yonedaEquiv_comp k φ).symm.trans ((congrArg SSet.yonedaEquiv hk).trans ?_)
    exact SSet.yonedaEquiv_const x
  · refine (SSet.yonedaEquiv_comp k (hoPullback.snd F G)).symm.trans ?_
    rw [hoPullback.mk_snd]
    exact SSet.yonedaEquiv_const (X := ((vertexRows (discreteSpace S)).obj a).obj b) l

end BraidedDualizability.FramedPart
