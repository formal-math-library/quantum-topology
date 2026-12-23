import Canon.Lemmas.StandardForms.AnySize.Counits
import Canon.StandardForms.AnySize.Proofs.OnObjectsFamily

/-!
# Counits along maps between 2-fold Segal spaces of two universes

A natural family of maps from a 2-fold Segal space of one universe to one of another takes the
counit of an adjunction with fixed ends to the counit of an adjunction.

## Main results

* `StandardForms.AnySize.IsCounitOver.family`: counits of adjunctions.
* `StandardForms.AnySize.IsCutCounit.family`: counits at cuts of circles.
-/

universe a b

open CategoryTheory Simplicial Opposite HigherCat
open BraidedDualizability.BrTensModel.Small BraidedDualizability.FFTEngine
open IsTwoDualizableObject (IsAdjunctionCellOf)

noncomputable section

namespace StandardForms.AnySize

section Cells

variable {Y : SimplicialObject (SimplicialObject SSet.{a})}
  {Y' : SimplicialObject (SimplicialObject SSet.{b})} (T : ∀ i, UTrans (Y.obj i) (Y'.obj i))
  (hT : ∀ {i i' : SimplexCategoryᵒᵖ} (φ : i ⟶ i'), (T i).Commutes (T i') (Y.map φ) (Y'.map φ))

include hT

/-- Families of bisimplicial spaces keep adjunctions with named unit and counit. -/
theorem isAdjunctionCellOf_families {ω : ((Y _⦋4⦌) _⦋0⦌) _⦋0⦌} {η ε : HoArrow (Y _⦋1⦌)}
    (h : IsAdjunctionCellOf Y ω η ε) :
    IsAdjunctionCellOf Y' (pt (T (op ⦋4⦌)) ω) (hoMap (T (op ⦋1⦌)) η) (hoMap (T (op ⦋1⦌)) ε) := by
  obtain ⟨U, U', η', ε', lη, εl, ηr, rε, hUs, hUt, h₁, h₂, hηs, hηt, hεs, hεt, hη, hε,
    ⟨C, hCs, hCt, hC2, hC0, hC1⟩, ⟨D, hDs, hDt, hD2, hD0, hD1⟩, ⟨A, hAs, hAt, hA2, hA0, hA1⟩,
    ⟨B, hBs, hBt, hB2, hB0, hB1⟩, ⟨z, hz, hz'⟩, ⟨w, hw, hw'⟩⟩ := h
  have tri : ∀ i j k : Fin 5, pt (T (op ⦋2⦌)) (triangleOf Y ω i j k) =
      triangleOf Y' (pt (T (op ⦋4⦌)) ω) i j k := fun i j k => hT _ _ _ ω
  have edge : ∀ i j : Fin 5, pt (T (op ⦋1⦌)) (edgeOf Y ω i j) =
      edgeOf Y' (pt (T (op ⦋4⦌)) ω) i j := fun i j => hT _ _ _ ω
  have hδ : ∀ (u : HoArrow (Y _⦋2⦌)) (i : Fin 3),
      (hoMap (T (op ⦋2⦌)) u).map (Y'.δ i) = hoMap (T (op ⦋1⦌)) (u.map (Y.δ i)) :=
    fun u _ => (hoMap_map (hT _) u).symm
  have hσ : ∀ u : HoArrow (Y _⦋1⦌), ((hoMap (T (op ⦋1⦌)) u).map (Y'.δ 1)).map (Y'.σ 0) =
      hoMap (T (op ⦋1⦌)) ((u.map (Y.δ 1)).map (Y.σ 0)) := fun u => by
    rw [hoMap_map (φ := Y.σ 0) (ψ := Y'.σ 0) (hT _),
      hoMap_map (φ := Y.δ 1) (ψ := Y'.δ 1) (hT _)]
  have hW : ∀ {s t : ((Y _⦋2⦌) _⦋0⦌) _⦋0⦌} {α β γ : HoArrow (Y _⦋1⦌)},
      AdmitsAdjoints.IsHorizontalComposite Y s t α β γ →
      AdmitsAdjoints.IsHorizontalComposite Y' (pt (T (op ⦋2⦌)) s) (pt (T (op ⦋2⦌)) t)
        (hoMap (T (op ⦋1⦌)) α) (hoMap (T (op ⦋1⦌)) β) (hoMap (T (op ⦋1⦌)) γ) := by
    rintro s t α β γ ⟨W, rfl, rfl, rfl, rfl, rfl⟩
    exact ⟨hoMap (T (op ⦋2⦌)) W, rfl, rfl, hδ W 2, hδ W 0, hδ W 1⟩
  have hC := hW ⟨C, hCs, hCt, hC2, hC0, hC1⟩
  have hD := hW ⟨D, hDs, hDt, hD2, hD0, hD1⟩
  have hA := hW ⟨A, hAs, hAt, hA2, hA0, hA1⟩
  have hB := hW ⟨B, hBs, hBt, hB2, hB0, hB1⟩
  simp only [tri, hoMap_id, edge] at hA hB hC hD
  refine ⟨hoMap (T _) U, hoMap (T _) U', hoMap (T _) η', hoMap (T _) ε', hoMap (T _) lη,
    hoMap (T _) εl, hoMap (T _) ηr, hoMap (T _) rε, (congrArg _ hUs).trans (tri _ _ _),
    (congrArg _ hUt).trans (tri _ _ _), ?_, ?_, (congrArg _ hηs).trans (edge _ _),
    (congrArg _ hηt).trans (edge _ _), (congrArg _ hεs).trans (edge _ _),
    (congrArg _ hεt).trans (edge _ _), ?_, ?_, hC, hD, hA, hB, ⟨hoMap (T _) z, ?_, ?_⟩,
    ⟨hoMap (T _) w, ?_, ?_⟩⟩
  · have := isComposite_hoMap (T (op ⦋2⦌)) h₁
    rwa [hoMap_id] at this
  · have := isComposite_hoMap (T (op ⦋2⦌)) h₂
    rwa [hoMap_id] at this
  · simp only [hδ, hσ]
    exact isComposite_hoMap _ hη
  · simp only [hδ]
    exact isComposite_hoMap _ hε
  · exact isComposite_hoMap _ hz
  · simp only [hδ, ← edge, ← hoMap_id]
    exact isComposite_hoMap _ hz'
  · exact isComposite_hoMap _ hw
  · simp only [hδ, ← edge, ← hoMap_id]
    exact isComposite_hoMap _ hw'

end Cells

section Over

variable {B Q : SimplicialObject (SimplicialObject SSet.{a})}
  {B' Q' : SimplicialObject (SimplicialObject SSet.{b})} {T : ∀ i, UTrans (B.obj i) (B'.obj i)}
  {P : ∀ i, UTrans (Q.obj i) (Q'.obj i)} {p : B ⟶ Q} {p' : B' ⟶ Q'}

/-- **Counits along families**: families keep counits of adjunctions. -/
theorem IsCounitOver.family
    (hT : ∀ {i i' : SimplexCategoryᵒᵖ} (φ : i ⟶ i'), (T i).Commutes (T i') (B.map φ) (B'.map φ))
    (hP : ∀ {i i' : SimplexCategoryᵒᵖ} (φ : i ⟶ i'), (P i).Commutes (P i') (Q.map φ) (Q'.map φ))
    (hp : ∀ i, (T i).Commutes (P i) (p.app i) (p'.app i)) {t : ((Q _⦋2⦌) _⦋0⦌) _⦋0⦌}
    {e : HoArrow (Q _⦋1⦌)} (h : IsCounitOver p t e) :
    IsCounitOver p' (pt (P (op ⦋2⦌)) t) (hoMap (P (op ⦋1⦌)) e) := by
  obtain ⟨htgt, ω, η, ε, W, v, hadj, hW, hs, ht, hv, hε⟩ := h
  refine ⟨(congrArg _ htgt).trans (hP _ _ _ t), _, _, _, hoMap (P _) W, hoMap (P _) v,
    isAdjunctionCellOf_families T hT hadj, isIso_hoMap _ hW, ?_, congrArg _ ht, ?_, ?_⟩
  · exact (congrArg _ hs).trans ((hp _ _ _ _).trans (congrArg _ (hT _ _ _ ω)))
  · rw [← hoMap_map (φ := Q.δ 1) (ψ := Q'.δ 1) (hP _)]
    exact isComposite_hoMap _ hv
  · rw [← hoMap_map (hP _), ← hoMap_map (hp _)]
    exact isComposite_hoMap _ hε

end Over

section Counits

variable {X : NUpleSimplicialSpace.{a} 2} {Y : NUpleSimplicialSpace.{b} 2} (T : UTrans X Y)

/-- The family on the bisimplicial spaces of levels. -/
def pairLevelsFamily (i : SimplexCategoryᵒᵖ) :
    UTrans ((pairLevels X).obj i) ((pairLevels Y).obj i) where
  app j := T.app (op ((consFunctor 1).obj (i.unop, fun _ => j.unop)))
  natural _ := T.natural _

/-- The families commute with the maps of the first direction. -/
theorem commutes_pairLevelsFamily {i i' : SimplexCategoryᵒᵖ} (θ : i ⟶ i') :
    (pairLevelsFamily T i).Commutes (pairLevelsFamily T i') ((pairLevels X).map θ)
      ((pairLevels Y).map θ) :=
  fun _ => T.natural _

/-- The families commute with forgetting the labels. -/
theorem commutes_forget {ι : Type a} {κ : Type b} {x : ι → X.Obj} {y : κ → Y.Obj} (φ : ι → κ)
    (h : ∀ i, T.obj (x i) = y (φ i)) (i : SimplexCategoryᵒᵖ) :
    (onObjectsFamily T φ h i).Commutes (pairLevelsFamily T i) ((onObjects.forget X x).app i)
      ((onObjects.forget Y y).app i) := fun j => by
  rw [onObjects.forget_app_app, onObjects.forget_app_app]
  exact UHom.commutes_fst (commutes_vertexMaps T _) (commutes_labelPowers T φ h _)

/-- The value of a disc at a cut along a family. -/
def CutData.family (d : CutData X) : CutData Y where
  glue := hoMap (pairLevelsFamily T (op ⦋1⦌)) d.glue
  side := hoMap (pairLevelsFamily T (op ⦋1⦌)) d.side
  disc := hoMap (pairLevelsFamily T (op ⦋1⦌)) d.disc
  halves := pt (pairLevelsFamily T (op ⦋2⦌)) d.halves

/-- Families keep counits at cuts. -/
theorem IsCutCounit.family {ι : Type a} {κ : Type b} (φ : ι ≃ κ) {d : CutData X}
    (h : IsCutCounit ι X d) : IsCutCounit κ Y (d.family T) := by
  obtain ⟨u, v, q, e, hu, hv, hq, hvq, x, he⟩ := h
  let y : κ → Y.Obj := fun k => T.obj (x (φ.symm k))
  have hφ : ∀ i, T.obj (x i) = y (φ i) := fun i =>
    congrArg (fun i => T.obj (x i)) (φ.symm_apply_apply i).symm
  exact ⟨_, _, _, _, isComposite_hoMap _ hu, isComposite_hoMap _ hv, isIso_hoMap _ hq,
    isComposite_hoMap _ hvq, y, he.family (commutes_onObjectsFamily T φ hφ)
      (commutes_pairLevelsFamily T) (commutes_forget T φ hφ)⟩

end Counits

end StandardForms.AnySize
