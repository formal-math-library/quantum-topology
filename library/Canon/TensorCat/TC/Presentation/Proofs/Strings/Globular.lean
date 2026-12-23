import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.Anchor
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.CompletionMap
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.GlobularMem
import Canon.TensorCat.TC.Presentation.Proofs.Strings.StrictLabels

/-!
# The globular part of a diagram over finite pointed sets

## Main definitions and results

* `Canon.GammaSpace.globularInclusion`: the inclusion of the globular part.
* `Canon.GammaSpace.constantPart_map_collapseAfter`: collapsing the places above a direction fixes
  the restrictions of an anchored vertex to the vertices in it.
-/

universe w

noncomputable section

open CategoryTheory Simplicial Opposite
open BraidedDualizability.BrTensModel HigherCat.Bridge

namespace Canon.GammaSpace

open MultiSimplicialSpace

variable {n : ℕ}

/-- The inclusion of the globular part of a diagram. -/
def globularInclusion (X : GammaSpace.{w} n) : globularGamma X ⟶ X where
  app p := (globularSubcomplex (X.level p.1.card) p.2).ι
  naturality _ _ _ := rfl

/-- Collapsing the places above a direction changes nothing that is degenerate there. -/
theorem collapseAfter_comp_toZeroAbove (i : Fin n) (k : MultiSimplex n) :
    collapseAfter i k ≫ toZeroAbove i k = toZeroAbove i k := funext fun j ↦ by
  change collapseAfter i k j ≫ toZeroAbove i k j = toZeroAbove i k j
  by_cases h : i < j
  · have : Subsingleton (k j ⟶ zeroAbove i k j) := by
      rw [show zeroAbove i k j = ⦋0⦌ from if_pos h]
      infer_instance
    exact Subsingleton.elim _ _
  · rw [collapseAfter, if_neg h, Category.id_comp]

/-- Collapsing the places above a direction fixes the restrictions of an anchored vertex to the
vertices in it. -/
theorem constantPart_map_collapseAfter (T : SegalGamma × (MultiSimplex n)ᵒᵖ ⥤ Type w)
    {s : Set (Fin n)} (hs : ∀ i : Fin n, (∃ j, i < j) → i ∈ s) {γ : SegalGamma}
    {k j : MultiSimplex n} (x : (constantPart T s).obj (γ, op k)) (i : Fin n) (hj : j i = ⦋0⦌)
    (g : j ⟶ k) :
    (constantPart T s).map (X := (γ, op j)) (Y := (γ, op j)) (𝟙 γ, (collapseAfter i j).op)
        ((constantPart T s).map (X := (γ, op k)) (Y := (γ, op j)) (𝟙 γ, g.op) x) =
      (constantPart T s).map (X := (γ, op k)) (Y := (γ, op j)) (𝟙 γ, g.op) x := by
  refine Subtype.ext ?_
  change T.map (X := (γ, op j)) (Y := (γ, op j)) (𝟙 γ, (collapseAfter i j).op)
    (T.map (X := (γ, op k)) (Y := (γ, op j)) (𝟙 γ, g.op) x.1) = _
  by_cases h : ∃ j, i < j
  · obtain ⟨y, hy⟩ := x.2 i (hs i h) g hj
    rw [← hy, map_map_index, collapseAfter_comp_toZeroAbove]
    exact hy
  · have e : collapseAfter i j = 𝟙 j := funext fun l ↦ if_neg fun hl ↦ h ⟨l, hl⟩
    rw [e]
    exact Functor.map_id_apply T _ _

end Canon.GammaSpace

end
