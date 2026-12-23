import Canon.TangleGeneral.Excision.Proofs.Inserted
import Canon.TangleGeneral.Excision.Proofs.Stage.Locality

/-!
# The stages of a cut model

Let a subdiagram `Y` of the families of a cut model be hereditary from the direction `i` on.  A
chain of cuts in that direction is valid on a family when its cuts are placed among the intervals
and regular and every slab between neighbouring cuts satisfies the condition of `Y`.  `Y` includes
locally in the families which have a valid chain near each parameter, and these form a subdiagram
hereditary from the next direction on.

## Main definitions

* `TangleGeneral.Excision.CutModel.IsValidChain Y i v S`, `validMarking Y i`.
* `TangleGeneral.Excision.CutModel.nextStage Y i`.

## Main results

* `TangleGeneral.Excision.CutModel.isLocal_le_nextStage`, `isHereditary_nextStage`.
-/

open CategoryTheory Simplicial Opposite Set Canon.Bordism HigherBord
open CobordismLow
open CobordismLow.Cuts (CutChain)

noncomputable section

namespace TangleGeneral.Excision.CutModel

variable {n N : ℕ} {M : CutModel n N} {K K' : Fin N → ℕ} {L L' : SimplexCategoryᵒᵖ}

variable (Y : Local.Sub M.diagram) (i : Fin N)

/-- A chain of cuts in the direction `i` is valid: placed, regular and with slabs in `Y`. -/
def IsValidChain (v : (M.level K).obj L) (S : CutChain) : Prop :=
  Cuts.IsValid (IsRegular v i) (slabCondition Y i v) (intervals v i) S

variable {Y i}

/-- Pieces from the next direction on keep a chain valid. -/
theorem IsValidChain.piece {v : (M.level K).obj L} {w : (M.level K').obj L'}
    {c : C(Canon.TopologicalSimplex L'.unop.len, Canon.TopologicalSimplex L.unop.len)}
    {S : CutChain} (hS : IsValidChain Y i v S) (h : IsPiece ((i : ℕ) + 1) v w c) :
    IsValidChain Y i w S := by
  obtain ⟨θ, hθ⟩ := h.pullback i (Nat.lt_succ_self _)
  exact Cuts.IsValid.pullback hS hθ (fun _ hq ↦ h.isRegular hq)
    fun _ _ hP ↦ (h.mono (Nat.le_succ _)).slabCondition hP

variable (Y i)

/-- The valid chains, as a stable marking. -/
def validMarking : Local.StableMarking M.diagram CutChain where
  Holds v S := IsValidChain Y i v S
  pull f _ _ h := h.piece (isPiece_simplicial _ f _)
  map f _ _ _ h := h.piece (isPiece_map _ f _)

/-- The valid chains on families whose neighbouring intervals already span slabs in `Y`. -/
def slabMarking : Local.Marking M.diagram CutChain where
  Holds {d _} v S := IsValidChain Y i v S ∧
    ∀ x y : Fin ((d.unop i).len + 1), x ≤ y → (y : ℕ) ≤ x + 1 →
      slabCondition Y i v ((intervals v i).lo x) ((intervals v i).hi y)
  pull f _ _ h := ⟨(validMarking Y i).pull f h.1,
    fun x y hx hy ↦ (isPiece_simplicial _ f _).slabCondition (h.2 x y hx hy)⟩

section Insert

variable {Y i} {d d' d'' : Local.Index N} {S S' S'' : CutChain}
  {v : (M.diagram.obj d).obj L} {v' : (M.diagram.obj d').obj L} {v'' : (M.diagram.obj d'').obj L}

/-- The index of a family with a chain inserted. -/
abbrev insertIdx (v : (M.diagram.obj d).obj L) (i : Fin N) (S : CutChain) : Local.Index N :=
  op fun j ↦ SimplexCategory.mk (insertLevels v i S j)

/-- A family with a valid chain inserted. -/
abbrev insertValid (h : (validMarking Y i).Holds v S) :
    (M.diagram.obj (insertIdx v i S)).obj L :=
  insertFamily h.placed h.regular

/-- After insertion the chain is valid and the neighbouring intervals span slabs in `Y`. -/
theorem slabMarking_insertValid (h : (validMarking Y i).Holds v S) :
    (slabMarking Y i).Holds (insertValid h) S := by
  have hw := isPiece_insertFamily h.placed h.regular
  have hI := intervals_insertFamily h.placed h.regular i
  have key : ∀ {T : CutChain}, T = S → ∀ hT : Cuts.IsPlacedChain (intervals v i) T,
      Cuts.IsValid (IsRegular v i) (slabCondition Y i v) (Cuts.insertedFamily hT) S ∧
      ∀ x y : Fin (Cuts.insertCount (intervals v i) T + 1), x ≤ y → (y : ℕ) ≤ x + 1 →
        slabCondition Y i v ((Cuts.insertedFamily hT).lo x) ((Cuts.insertedFamily hT).hi y) := by
    rintro _ rfl hT
    exact ⟨h.insertedFamily, fun x y hx hy ↦ h.fine.neighbours hT hx hy⟩
  obtain ⟨hv, hs⟩ := key (Cuts.single_self i S) (isPlacedChain_single h.placed i)
  rw [← hI] at hv hs
  exact ⟨⟨hv.placed, fun q hq ↦ hw.isRegular (hv.regular q hq),
    fun a b hab hb ↦ hw.slabCondition (hv.fine a b hab hb)⟩,
    fun x y hx hy ↦ hw.slabCondition (hs x y hx hy)⟩

/-- Deleting the inserted cuts. -/
def deleteHom (v : (M.diagram.obj d).obj L) (i : Fin N) (S : CutChain) : insertIdx v i S ⟶ d :=
  Quiver.Hom.op fun j ↦ SimplexCategory.Hom.mk
    (Cuts.insertDelete (intervals v j) (Cuts.single i S j))

/-- The intervals of an image are pulled back. -/
theorem isPullback_map (u : d ⟶ d') (e : (M.diagram.map u).app L v = v') (j : Fin N) :
    Cuts.IsPullback (intervals v j) (intervals v' j) id (u.unop j).toOrderHom := by
  subst e
  exact fun x s ↦ ⟨lo_map u v j x s, hi_map u v j x s⟩

/-- The map of indices between insertions. -/
def insertHom (u : d ⟶ d') (e : (M.diagram.map u).app L v = v')
    (h : (validMarking Y i).Holds v S) (hS : S ≤ S') : insertIdx v i S ⟶ insertIdx v' i S' :=
  Quiver.Hom.op fun j ↦ SimplexCategory.Hom.mk
    (Cuts.insertMap (isPullback_map u e j) (isPlacedChain_single h.placed j)
      (Cuts.single_subset hS j))

variable (Y i) in
/-- Insertion of valid chains. -/
def insertionSystem : Local.InsertionSystem (slabMarking Y i) (validMarking Y i) where
  holds h := h.1
  idx {_ _ v S} _ := insertIdx v i S
  fam h := insertValid h
  source h := slabMarking_insertValid h
  delete {_ _ v S} _ := deleteHom v i S
  map_delete h := Subtype.ext (funext (select_insertFamily_delete h.placed h.regular))
  hom u e h _ hS := insertHom u e h hS
  map_hom u e h h' hS := Subtype.ext <| funext <|
    select_insertFamily_map h.placed h.regular (fun j ↦ (u.unop j).toOrderHom)
      (congrFun (congrArg Subtype.val e)) (isPullback_map u e) h'.placed h'.regular hS
  hom_delete u e h _ hS := Quiver.Hom.unop_inj (funext fun j ↦ SimplexCategory.Hom.ext _ _
    (Cuts.insertMap_comp_insertDelete (isPullback_map u e j) (isPlacedChain_single h.placed j)
      (Cuts.single_subset hS j)))
  hom_id {d _ _ _} e h := Quiver.Hom.unop_inj (funext fun j ↦ SimplexCategory.Hom.ext _ _
    (Cuts.insertMap_id (isPlacedChain_single h.placed j) (isPullback_map (𝟙 d) e j)))
  hom_comp u e w e' e'' h h' _ hS hS' := Quiver.Hom.unop_inj (funext fun j ↦
    SimplexCategory.Hom.ext _ _
      (Cuts.insertMap_comp (isPullback_map u e j) (isPlacedChain_single h.placed j)
        (isPlacedChain_single h'.placed j) (Cuts.single_subset hS j) (isPullback_map w e' j)
        (Cuts.single_subset hS' j) (isPullback_map (u ≫ w) e'' j)))

end Insert

/-- The pullbacks at each multi-index. -/
abbrev diagramPullbacks (d : Local.Index N) : Local.Pullbacks (M.diagram.obj d) :=
  M.pullbacks fun j ↦ (d.unop j).len

/-- Selection of intervals commutes with pullbacks. -/
theorem map_pull {d d' : Local.Index N} (f : d ⟶ d') {a b : ℕ}
    (u : C(Canon.TopologicalSimplex a, Canon.TopologicalSimplex b))
    (σ : (M.diagram.obj d) _⦋b⦌) :
    (M.diagram.map f).app (op ⦋a⦌) ((diagramPullbacks d).pull u σ) =
      (diagramPullbacks d').pull u ((M.diagram.map f).app (op ⦋b⦌) σ) :=
  rfl

/-- The families which have a valid chain near each parameter. -/
def nextStage : Local.Sub M.diagram :=
  Local.locallyMarked (validMarking Y i) diagramPullbacks map_pull

variable {Y i}

/-- Valid chains stay valid along continuous maps of parameters. -/
theorem validMarking_pull {d : Local.Index N} {a b : ℕ}
    (u : C(Canon.TopologicalSimplex a, Canon.TopologicalSimplex b))
    {σ : (M.diagram.obj d) _⦋b⦌} {S : CutChain} (h : (validMarking Y i).Holds σ S) :
    (validMarking Y i).Holds ((diagramPullbacks d).pull u σ) S :=
  IsValidChain.piece h (isPiece_pull _ _ u)

/-- The next stage is hereditary from the next direction on. -/
theorem isHereditary_nextStage : IsHereditary (nextStage Y i) ((i : ℕ) + 1) := by
  intro d d' L L' v w c h hv x
  obtain ⟨S, O, hO, hx, hS⟩ := hv (c x)
  refine ⟨S, c ⁻¹' O, hO.preimage c.continuous, hx, fun {l} u hu ↦ ?_⟩
  have hcu : range (c.comp u) ⊆ O := by
    rintro _ ⟨y, rfl⟩
    exact hu ⟨y, rfl⟩
  exact IsValidChain.piece (hS (c.comp u) hcu) (h.pull u)

/-- Membership in a hereditary subdiagram passes to smaller faces. -/
theorem IsHereditary.isStageMonotone (hY : IsHereditary Y i) : Local.IsStageMonotone Y i :=
  fun σ f g hlo hhi hface h ↦ hY _ _ _ (isPiece_map_map σ f g hlo hhi hface) h

/-- A map whose span in the direction is a unit interval carries marked families into `Y`. -/
theorem mem_of_slabMarking {d d' : Local.Index N} {v : (M.diagram.obj d).obj L} {S : CutChain}
    (h : (slabMarking Y i).Holds v S) (f : d ⟶ d')
    (hf : ((f.unop i).toOrderHom (Fin.last _) : ℕ) ≤ (f.unop i).toOrderHom 0 + 1) :
    Y.Mem ((M.diagram.map f).app L v) :=
  h.2 _ _ ((f.unop i).toOrderHom.monotone (Fin.zero_le _)) hf _ (ContinuousMap.id _)
    (isPiece_map _ f v) fun s ↦ ⟨(lo_map f v i 0 s).ge, (hi_map f v i _ s).le⟩

variable (hY : IsHereditary Y i)

include hY in
/-- A member of `Y` has the chain without cuts valid, and spans slabs in `Y`. -/
theorem slabMarking_empty {d : Local.Index N} {L : SimplexCategoryᵒᵖ}
    {v : (M.diagram.obj d).obj L} (h : Y.Mem v) :
    (slabMarking Y i).Holds v Cuts.CutChain.empty :=
  ⟨⟨fun q hq ↦ absurd hq (Finset.notMem_empty q), fun q hq ↦ absurd hq (Finset.notMem_empty q),
    fun _ _ _ _ ↦ hY.slabCondition h _ _⟩, fun _ _ _ _ ↦ hY.slabCondition h _ _⟩

include hY in
/-- The stage contains `Y`. -/
theorem le_nextStage : Y ≤ nextStage Y i :=
  Local.le_locallyMarked_of_top (insertionSystem Y i) diagramPullbacks map_pull Y
    Cuts.CutChain.empty (slabMarking_empty hY) validMarking_pull

/-- Stage locality: a hereditary subdiagram includes locally in the families which have a valid
chain of cuts near each parameter. -/
theorem isLocal_le_nextStage : Local.IsLocal (Local.Sub.homOfLE (le_nextStage hY)) :=
  Local.isLocal_le_locallyMarked (insertionSystem Y i) diagramPullbacks map_pull Y
    Cuts.CutChain.empty (fun S ↦ Finset.empty_subset S.cuts) (slabMarking_empty hY)
    (fun _ x ↦ Local.isLocal_imageSub hY.isStageMonotone mem_of_slabMarking x) validMarking_pull
    fun _ S hS ↦ Cuts.isContractible_nerve_valid
      (fun _ hq _ _ hq₂ ↦ hq.mono le_rfl hq₂) (isSpanMonotone_slabCondition _) ⟨S, hS⟩

end TangleGeneral.Excision.CutModel
