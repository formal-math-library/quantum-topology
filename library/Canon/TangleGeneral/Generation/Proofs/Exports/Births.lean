import Canon.TangleGeneral.Generation.Proofs.Exports
import Canon.TangleGeneral.Generation.Proofs.Pair.Curves
import Canon.TangleGeneral.Generation.Proofs.PathBoundary

/-!
# The births are attached to the maxima

A cell of paths of forms of a pair, whose members have only extrema exactly at the two ends,
attaches to the curves with extrema those with the form of a pair, when at each slot the paths
read the forms and their ends the forms with extrema.  When these include locally in the curves
with framed heights, the births are attached to the maxima.

## Main results

* `TangleGeneral.Generation.mem_maximaCurves_app_iff`: what the cell sends to the extrema.
* `TangleGeneral.Generation.isAttached_framedCurves`: the births are attached to the maxima by a
  cell of paths along its boundary relative to the ends.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set HigherBord HigherTangle
open TangleGeneral.Local (Sub IsLocal)

noncomputable section

namespace TangleGeneral.Generation

variable {k : ℕ}

variable {K : (Fin (k + 1) → SimplexCategory)ᵒᵖ}

/-- Off the boundary the cell is a face of every multi-index over it. -/
theorem exists_comp_eq_id {g : K.unop ⟶ HigherCat.cellIndex (k + 1) (k + 1)}
    (hg : ¬ IsOnBoundary _ g) : ∃ f, f ≫ g = 𝟙 _ := by
  rw [IsOnBoundary, HigherCat.mem_representableBoundaryPresheaf_iff, not_exists] at hg
  have he : ∀ i, Epi (g i) := fun i ↦ SimplexCategory.epi_iff_surjective.2 (not_not.1 (hg i))
  exact ⟨fun i ↦ have := he i; have := isSplitEpi_of_epi (g i); section_ (g i),
    funext fun i ↦ have := he i; have := isSplitEpi_of_epi (g i); IsSplitEpi.id (g i)⟩

variable {S : SSet.{0}} (φ : cellWith k (S ⊗ Δ[1]) ⟶ Marked k)
  (hform : ∀ (L : SimplexCategoryᵒᵖ) (u : (S ⊗ Δ[1] : SSet.{0}).obj L),
    (φ.app (op (HigherCat.cellIndex (k + 1) (k + 1)))).app L (ULift.up (𝟙 _), u) ∈
      (pairPart univ _).obj L)
  (hends : ∀ (L : SimplexCategoryᵒᵖ) (u : (S ⊗ Δ[1] : SSet.{0}).obj L),
    (maximaCurves k).Mem
      ((φ.app (op (HigherCat.cellIndex (k + 1) (k + 1)))).app L (ULift.up (𝟙 _), u)) ↔
        u ∈ (pathEnds S).obj L)
  {L : SimplexCategoryᵒᵖ}

include hform in
/-- The images of the cell have only extrema or the form of a pair. -/
theorem mem_pairCurves_app (z : ((cellWith k (S ⊗ Δ[1])).obj K).obj L) :
    (pairCurves k).Mem ((φ.app K).app L z) := by
  rw [IsCentredStep.app_eq_map_id φ z]
  exact (pairCurves k).mem_app _ (Or.inr (hform L z.2))

include hform hends in
/-- **The cell is sent to the extrema along the boundary and over the two ends.** -/
theorem mem_maximaCurves_app_iff (z : ((cellWith k (S ⊗ Δ[1])).obj K).obj L) :
    (maximaCurves k).Mem ((φ.app K).app L z) ↔
      (relBoundary (HigherCat.cellIndex (k + 1) (k + 1)) (pathEnds S)).Mem z := by
  refine ⟨fun h ↦ or_iff_not_imp_left.2 fun hg ↦ (hends L z.2).1 ?_, fun h ↦ ?_⟩
  · obtain ⟨f, hf⟩ := exists_comp_eq_id hg
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app (φ.naturality
      (f.op : K ⟶ op (HigherCat.cellIndex (k + 1) (k + 1)))) L) z
    have e' : (((cellWith k (S ⊗ Δ[1])).map
        (f.op : K ⟶ op (HigherCat.cellIndex (k + 1) (k + 1)))).app L z) =
          ((ULift.up (𝟙 _), z.2) : ((cellWith k (S ⊗ Δ[1])).obj
            (op (HigherCat.cellIndex (k + 1) (k + 1)))).obj L) :=
      Prod.ext (ULift.ext _ _ hf) rfl
    exact e' ▸ (show (maximaCurves k).Mem ((φ.app _).app L
        (((cellWith k (S ⊗ Δ[1])).map f.op).app L z)) from
      e.symm ▸ (maximaCurves k).mem_app _ h)
  · by_cases hg : IsOnBoundary (HigherCat.cellIndex (k + 1) (k + 1)) z.1.down
    · exact (mem_pairCurves_app φ hform z).resolve_right fun h' ↦
        (mem_pairPart_app_iff φ hform z).1 h' hg
    · rw [IsCentredStep.app_eq_map_id φ z]
      exact (maximaCurves k).mem_app _ ((hends L z.2).2 (h.resolve_left hg))

include hends in
/-- **The births are attached to the maxima.**  When at each slot the paths read the forms and the
ends the forms with extrema by weak equivalences, and the pairs include locally in the framed
heights, the framed heights are the extrema with a cell of paths attached along its boundary
relative to the ends, up to a local map. -/
theorem isAttached_framedCurves (hloc : IsLocal (Sub.homOfLE (pairCurves_le_framedCurves k)))
    (hleg : ∀ K t, Canon.IsWeakEquivalence (partLeg φ ⊤ (pairSlot univ K)
      (fun z ↦ (mem_pairPart_app_iff φ hform z).trans ⟨fun h ↦ ⟨h, trivial⟩, And.left⟩)
      (fun _ z h ↦ pairSlot_app φ hform z h) t))
    (hleg₀ : ∀ K t, Canon.IsWeakEquivalence (partLeg φ (pathEnds S)
      (oldSlot (V := maximaCurves k) (fun K ↦ pairPart univ K) (pairSlot univ) K)
      (mem_inf_iff (pathEnds S) φ (mem_maximaCurves_app_iff φ hform hends)
        (fun K ↦ pairPart univ K) (mem_pairPart_app_iff φ hform))
      (fun _ z h ↦ pairSlot_app φ hform z h.1) t)) :
    IsAttached (relBoundary (HigherCat.cellIndex (k + 1) (k + 1)) (pathEnds S)).ι
      (Sub.lift ((relBoundary (HigherCat.cellIndex (k + 1) (k + 1)) (pathEnds S)).ι ≫ φ)
        (maximaCurves k) fun z ↦ (mem_maximaCurves_app_iff φ hform hends z.1).2 z.2)
      (Sub.lift φ (pairCurves k) (mem_pairCurves_app φ hform) ≫
        Sub.homOfLE (pairCurves_le_framedCurves k))
      (Sub.homOfLE (maximaCurves_le_framedCurves k)) :=
  (isAttached_of_relSlots (pathEnds S) φ (mem_pairCurves_app φ hform)
    (mem_maximaCurves_app_iff φ hform hends) (fun K ↦ pairPart univ K)
    pairPart_sup_maximaCurves (mem_pairPart_app_iff φ hform) (pairSlot univ)
    (fun _ _ z h ↦ pairSlot_app φ hform z h) (maximaCurves_le_pairCurves k) hleg
    hleg₀).comp_isLocal hloc

end TangleGeneral.Generation
