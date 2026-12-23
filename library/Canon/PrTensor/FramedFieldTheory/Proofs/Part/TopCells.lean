/-
Adjoints of the top cells of a part cut out by path components.
-/
import Canon.Bridge.Proofs.HigherCat.Duals.Reflect
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Full
import Canon.Lemmas.HigherCat.AdjunctionUnit

/-!
# Adjoints of the top cells of a part

A part of a bisimplicial space made of path components, with no condition on the cells of the
second direction beyond their vertices, reflects adjunction cells. So its 1-morphisms have
adjoints up to paths as soon as those of the ambient space do and these adjoints are in the part.
Neither completeness nor the Segal condition of the part is used.

## Main results

* `BraidedDualizability.FramedPart.π₀_mk_edgeOf_eq_of_isAdjunctionCell`: the two copies of each
  1-morphism of an adjunction cell agree up to paths.
* `BraidedDualizability.FramedPart.admitsAdjointCells_of_componentInclusion`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink

namespace BraidedDualizability.FramedPart

variable {Y Y' : SimplicialObject (SimplicialObject SSet.{u})}

/-- In an adjunction cell of a space whose 1-morphisms form a complete Segal space the outer
edges are copies of the inner ones up to paths. -/
theorem π₀_mk_edgeOf_eq_of_isAdjunctionCell (hc : IsCompleteSegalSpace (Y _⦋1⦌))
    {ω : levelPoint Y 4} (h : AdmitsAdjoints.IsAdjunctionCell Y ω) :
    SSet.π₀.mk (edgeOf Y ω 0 1) = SSet.π₀.mk (edgeOf Y ω 2 3) ∧
      SSet.π₀.mk (edgeOf Y ω 1 2) = SSet.π₀.mk (edgeOf Y ω 3 4) := by
  obtain ⟨A, B, C, D, T, T', -, -, -, -, -, -, -, -, hTs, hTt, hT, hT', -⟩ :=
    (unitCounitCell_iff_adjunctionArrows ω).1 h
  have side : ∀ i : Fin 3, SSet.π₀.mk (((Y.δ i).app (op ⦋0⦌)).app (op ⦋0⦌) T.src) =
      SSet.π₀.mk (((Y.δ i).app (op ⦋0⦌)).app (op ⦋0⦌) T.tgt) := fun i => by
    have hi : (T.map (Y.δ i)).IsIso :=
      ⟨⟨T'.map (Y.δ i), by
          have := hT.map (Y.δ i)
          rwa [HoArrow.map_id_arrow, ← HoArrow.src_map] at this⟩,
        ⟨T'.map (Y.δ i), by
          have := hT'.map (Y.δ i)
          rwa [HoArrow.map_id_arrow, ← HoArrow.tgt_map] at this⟩⟩
    have := π₀_eq_of_isIso_arrow hc _ hi
    rwa [HoArrow.src_map, HoArrow.tgt_map] at this
  constructor
  · have := side 2
    rwa [hTs, hTt, δ_two_triangleOf, δ_two_triangleOf] at this
  · have := side 0
    rwa [hTs, hTt, δ_zero_triangleOf ω (by decide) (by decide),
      δ_zero_triangleOf ω (by decide) (by decide)] at this

variable {ψ : Y' ⟶ Y} (hψ : ∀ a b, IsComponentInclusion ((ψ.app a).app b))
  (hY : ∀ a b, SSet.KanComplex ((Y.obj a).obj b)) (hc : IsCompleteSegalSpace (Y _⦋1⦌))
  (harr : ∀ a, ContainsArrows (ψ.app a)) (htri : ∀ a, ContainsTriangles (ψ.app a))
  (hedges : ∀ ω : levelPoint Y 4,
    (∀ i : Fin 4, edgeOf Y ω i.castSucc i.succ ∈
      Set.range (((ψ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌))) →
    ω ∈ Set.range (((ψ.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)))

include hψ hY hc harr htri hedges

/-- An adjunction cell whose two 1-morphisms lie in the part is the image of one. -/
theorem exists_isAdjunctionCell_of_mem_range {ω : levelPoint Y 4}
    (hω : AdmitsAdjoints.IsAdjunctionCell Y ω)
    (h₁ : edgeOf Y ω 1 2 ∈ Set.range (((ψ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)))
    (h₂ : edgeOf Y ω 2 3 ∈ Set.range (((ψ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌))) :
    ∃ ω' : levelPoint Y' 4, mapPoint ψ ω' = ω ∧ AdmitsAdjoints.IsAdjunctionCell Y' ω' := by
  obtain ⟨e₀, e₃⟩ := π₀_mk_edgeOf_eq_of_isAdjunctionCell hc hω
  obtain ⟨ω', hω'⟩ := hedges ω fun i => by
    match i with
    | 0 => exact (hψ _ _).mem_range_of_π₀_eq e₀ |>.2 h₂
    | 1 => exact h₁
    | 2 => exact h₂
    | 3 => exact (hψ _ _).mem_range_of_π₀_eq e₃ |>.1 h₁
  exact ⟨ω', hω', isAdjunctionCell_of_componentInclusion hψ hY harr htri
    (by rw [show mapPoint ψ ω' = ω from hω']; exact hω)⟩

/-- **Adjoints in a part.** If the images of the 1-morphisms of the part have adjoints up to paths
and, in every adjunction cell on such an image, the other 1-morphism is in the part, then all
1-morphisms of the part have adjoints up to paths. -/
theorem admitsAdjointCells_of_componentInclusion
    (hadj : ∀ c : levelPoint Y' 1, HasAdjointCells Y (mapPoint ψ c) ∧
      ∀ ω : levelPoint Y 4, AdmitsAdjoints.IsAdjunctionCell Y ω →
        (SSet.π₀.mk (edgeOf Y ω 1 2) = SSet.π₀.mk (mapPoint ψ c) →
          edgeOf Y ω 2 3 ∈ Set.range (((ψ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌))) ∧
        (SSet.π₀.mk (edgeOf Y ω 2 3) = SSet.π₀.mk (mapPoint ψ c) →
          edgeOf Y ω 1 2 ∈ Set.range (((ψ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)))) :
    AdmitsAdjointCells Y' := by
  intro c
  have inj : Function.Injective (SSet.mapπ₀ ((ψ.app (op ⦋1⦌)).app (op ⦋0⦌))) :=
    have := hY (op ⦋1⦌) (op ⦋0⦌)
    injective_mapπ₀_of_componentInclusion (hψ _ _)
  obtain ⟨⟨⟨ω, hω, e⟩, ω₂, hω₂, e₂⟩, mem⟩ := hadj c
  have key : ∀ (ω' : levelPoint Y' 4) (a b : Fin 5), SSet.π₀.mk (edgeOf Y (mapPoint ψ ω') a b) =
      SSet.π₀.mk (mapPoint ψ c) → SSet.π₀.mk (edgeOf Y' ω' a b) = SSet.π₀.mk c :=
    fun ω' a b h => inj (((π₀_mk_edgeOf_map ψ ω' a b).symm.trans h).trans (SSet.mapπ₀_mk _ _).symm)
  constructor
  · obtain ⟨ω', rfl, h⟩ := exists_isAdjunctionCell_of_mem_range hψ hY hc harr htri hedges hω
      ((hψ _ _).mem_range_of_π₀_eq e |>.2 ⟨c, rfl⟩) ((mem ω hω).1 e)
    exact ⟨ω', h, key ω' 1 2 e⟩
  · obtain ⟨ω', rfl, h⟩ := exists_isAdjunctionCell_of_mem_range hψ hY hc harr htri hedges hω₂
      ((mem ω₂ hω₂).2 e₂) ((hψ _ _).mem_range_of_π₀_eq e₂ |>.2 ⟨c, rfl⟩)
    exact ⟨ω', h, key ω' 2 3 e₂⟩

end BraidedDualizability.FramedPart
