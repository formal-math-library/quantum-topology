import Canon.TangleGeneral.DimensionOne.Proofs.Halves.BoxTransport
import Canon.TangleGeneral.Local.Proofs.AttachMono
import Canon.TangleGeneral.Local.Proofs.Box

/-!
# The parts which generate a moving shape

Let a shape be locally a part with one cell attached.  Its product with the edge is then locally
the product of the part with the edge and the cell at one end, and the whole shape at either end
with the part along the edge includes in it as an equivalence for every target.

## Main definitions

* `TangleGeneral.DimensionOne.endWithSides S v`: the shape at an end with a part along the edge.

## Main results

* `TangleGeneral.DimensionOne.isLocal_endWithSidesι`: it includes locally in the moving shape.
* `TangleGeneral.DimensionOne.isLocal_sides_cellAt`: the part along the edge and the cell at an
  end include locally.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits
open TangleGeneral.Local (Diagram Sub IsLocal insertAt whiskerRight_insertAt isLocal_of_levelwise)

noncomputable section

namespace TangleGeneral.DimensionOne

variable {N : ℕ} {X A B : Diagram N} (S : Sub X)

/-- An end of the edge. -/
abbrev edgeVertex (v : Fin 2) : (Δ[1] : SSet.{0}) _⦋0⦌ :=
  SSet.stdSimplex.obj₀Equiv.symm v

/-- The copy at an end is injective. -/
instance mono_insertAt_edge (F : Diagram N) (v : Fin 2) : Mono (insertAt F (edgeVertex v)) :=
  mono_of_mono_fac (show insertAt F (edgeVertex v) ≫ Local.tensorFst F _ = 𝟙 F by
    ext d : 2
    simp [insertAt, Local.tensorFst])

/-- The copy at an end is local. -/
theorem isLocal_insertAt_edge (F : Diagram N) (v : Fin 2) : IsLocal (insertAt F (edgeVertex v)) :=
  isLocal_of_levelwise (isLevelwiseWeakEquivalence_insertAt F v)

/-- **The shape at an end with a part along the edge.** -/
abbrev endWithSides (v : Fin 2) : Diagram N :=
  pushout (insertAt S.toDiagram (edgeVertex v)) S.ι

/-- Its map to the moving shape. -/
abbrev endWithSidesι (v : Fin 2) : endWithSides S v ⟶ X ⋙ tensorRight (Δ[1] : SSet.{0}) :=
  pushout.desc (Functor.whiskerRight S.ι (tensorRight Δ[1])) (insertAt X (edgeVertex v))
    (whiskerRight_insertAt S.ι (edgeVertex v))

/-- It is a part of the moving shape. -/
instance mono_endWithSidesι (v : Fin 2) : Mono (endWithSidesι S v) := by
  have := Local.mono_whiskerRight S.ι (Δ[1] : SSet.{0})
  exact Local.mono_pushout_desc _ (fun q q' _ _ e ↦ (congrArg Prod.fst e :))
    fun q a hq e ↦ hq ⟨a.1, (congrArg Prod.fst e :).symm⟩

/-- **The shape at an end with a part along the edge includes locally.** -/
theorem isLocal_endWithSidesι (v : Fin 2) : IsLocal (endWithSidesι S v) :=
  (IsLocal.of_isPushout (IsPushout.of_hasPushout (insertAt S.toDiagram (edgeVertex v)) S.ι).flip
    (isLocal_insertAt_edge _ v)).of_comp_left
    (by rw [pushout.inr_desc]; exact isLocal_insertAt_edge X v)

variable {S} {i : A ⟶ B} [Mono i] {φ : B ⟶ X} {a : A ⟶ S.toDiagram} (w : a ≫ S.ι = i ≫ φ)

omit [Mono i] in
include w in
/-- The cell at an end agrees with the part along the edge. -/
theorem sides_cellAt_comm (v : Fin 2) :
    (a ≫ insertAt S.toDiagram (edgeVertex v)) ≫ Functor.whiskerRight S.ι (tensorRight Δ[1]) =
      i ≫ φ ≫ insertAt X (edgeVertex v) := by
  rw [Category.assoc, whiskerRight_insertAt, reassoc_of% w]

omit [Mono i] in
/-- The part along the edge and the cell at an end form a part of the moving shape. -/
theorem mono_sides_cellAt [Mono φ]
    (hS : ∀ {d : (Fin N → SimplexCategory)ᵒᵖ} {n : SimplexCategoryᵒᵖ} (q : (B.obj d).obj n),
      S.Mem ((φ.app d).app n q) → q ∈ Set.range ((i.app d).app n)) (v : Fin 2) :
    Mono (pushout.desc (Functor.whiskerRight S.ι (tensorRight Δ[1]))
      (φ ≫ insertAt X (edgeVertex v)) (sides_cellAt_comm w v)) := by
  have := Local.mono_whiskerRight S.ι (Δ[1] : SSet.{0})
  refine Local.mono_pushout_desc _
    (fun q q' _ _ e ↦ Local.injective_app_of_mono φ _ _ (congrArg Prod.fst e :))
    fun q z hq e ↦ hq (hS q ?_)
  exact cast (congrArg S.Mem (congrArg Prod.fst e :)).symm z.1.2

/-- **The part along the edge and the cell at an end include locally**, when the part and the
cell do in the shape. -/
theorem isLocal_sides_cellAt (h : IsLocal (pushout.desc S.ι φ w)) (v : Fin 2) :
    IsLocal (pushout.desc (Functor.whiskerRight S.ι (tensorRight Δ[1]))
      (φ ≫ insertAt X (edgeVertex v)) (sides_cellAt_comm w v)) := by
  let s := pushout.map a i (a ≫ insertAt S.toDiagram (edgeVertex v)) i
    (insertAt S.toDiagram (edgeVertex v)) (𝟙 B) (𝟙 A) (Category.id_comp _).symm (by simp)
  have hs : IsLocal s := IsLocal.pushout_map (IsPushout.of_hasPushout a i)
    (IsPushout.of_hasPushout (a ≫ insertAt S.toDiagram (edgeVertex v)) i) (p := 𝟙 A)
    (q := insertAt S.toDiagram (edgeVertex v)) (r := 𝟙 B) (Category.id_comp _).symm (by simp)
    (pushout.inl_desc _ _ _) (pushout.inr_desc _ _ _) (Local.isLocal_of_isIso _)
    (isLocal_insertAt_edge _ v) (Local.isLocal_of_isIso _)
  refine hs.of_comp_left ?_
  convert h.comp (isLocal_insertAt_edge X v) using 1
  apply pushout.hom_ext
  · rw [pushout.inl_desc_assoc, Category.assoc, pushout.inl_desc, pushout.inl_desc_assoc,
      whiskerRight_insertAt]
  · rw [pushout.inr_desc_assoc, Category.id_comp, pushout.inr_desc, pushout.inr_desc_assoc]

end TangleGeneral.DimensionOne
