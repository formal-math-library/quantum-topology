import Canon.Lemmas.HigherCat.LevelComponents
import Canon.TangleGeneral.Generation.Proofs.BirthPath.ReadingMap
import Canon.TangleGeneral.Generation.Proofs.Pair.Legs.Equivalence
import Canon.TangleGeneral.Generation.Proofs.Pair.Legs.Extrema
import Canon.TangleGeneral.Generation.Proofs.Steps.Births

/-!
# The legs of the paths of births

Over the turns with signs with smooth starts the reading of a path of births is its parameter, and
its forms have negative least slopes over the first end and positive ones over the last.  As at
each slot the reading of the forms, and of those of either sign, is a weak equivalence, the
paths and their ends are the forms and those with only extrema, up to weak equivalence, and the
births are attached to the maxima.

## Main results

* `TangleGeneral.Generation.BirthPath.isWeakEquivalence_pathLeg`,
  `isWeakEquivalence_endsLeg`: the two legs at each slot.
* `TangleGeneral.Generation.BirthPath.isAttached_signedBirths`: the attachment.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set HigherBord HigherTangle
open CartesianMonoidalCategory (fst)
open TangleGeneral.Local (Sub IsLocal)

noncomputable section

namespace TangleGeneral.Generation.BirthPath

variable (k : ℕ)

/-- The paths of births over the turns with signs with smooth starts. -/
abbrev signedPaths : cellWith k ((smoothSignedTurnSet 0 k : SSet.{0}) ⊗ Δ[1]) ⟶ Marked k :=
  pathMap (smoothSignedTurnSet 0 k).ι (hasSmoothStarts_smoothSignedTurnSet k)

/-- One end of the edge of parameters. -/
abbrev pathEnd (S : SSet.{0}) (b : Bool) : S ⟶ S ⊗ Δ[1] :=
  cond b SSet.ι₁ SSet.ι₀

/-- The paths over one end. -/
abbrev signedPathsEnd (b : Bool) : cellWith k (smoothSignedTurnSet 0 k : SSet.{0}) ⟶ Marked k :=
  Functor.whiskerLeft _ ((curriedTensor SSet.{0}).flip.map (pathEnd _ b)) ≫ signedPaths k

/-- Forms of the paths over an end. -/
theorem mem_pairPart_whiskerEnd {T T' : SSet.{0}} (e : T ⟶ T') (φ : cellWith k T' ⟶ Marked k)
    {J : Set ℝ} {L : SimplexCategoryᵒᵖ} (u : T.obj L)
    (h : (φ.app (op (HigherCat.cellIndex (k + 1) (k + 1)))).app L
      (ULift.up (𝟙 _), e.app L u) ∈ (pairPart J _).obj L) :
    (((Functor.whiskerLeft _ ((curriedTensor SSet.{0}).flip.map e) :
        cellWith k T ⟶ cellWith k T') ≫ φ).app
          (op (HigherCat.cellIndex (k + 1) (k + 1)))).app L
      (ULift.up (𝟙 _), u) ∈ (pairPart J _).obj L :=
  h

variable {k} {K : (Fin (k + 1) → SimplexCategory)ᵒᵖ}
  (t : OffBoundary (HigherCat.cellIndex (k + 1) (k + 1)) K)

/-- **The least slopes over an end**: negative at the first and positive at the last. -/
theorem signedPathsEnd_mem_pairPart (b : Bool) (L : SimplexCategoryᵒᵖ)
    (u : (smoothSignedTurnSet 0 k : SSet.{0}).obj L) :
    ((signedPathsEnd k b).app (op (HigherCat.cellIndex (k + 1) (k + 1)))).app L
        (ULift.up (𝟙 _), u) ∈ (pairPart (endSlopes b) _).obj L := by
  let y := (pathEnd (smoothSignedTurnSet 0 k : SSet.{0}) b).app L u
  have hc : SSet.stdSimplex.objEquiv y.2 =
      SimplexCategory.const L.unop ⦋1⦌ (cond b 1 0) := by
    induction L using Opposite.rec with
    | op n =>
      induction n using SimplexCategory.rec with
      | _ d =>
        refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j ↦ ?_))
        cases b
        exacts [SSet.ι₀_app_snd_apply u j, SSet.ι₁_app_snd_apply u j]
  refine mem_pairPart_whiskerEnd k _ (signedPaths k) u
    (Set.mem_of_eq_of_mem (pathMap_cell _ _ L y) ?_)
  refine Data.family_mem_pairPart _ fun s ↦ ?_
  have ht : (pathData (smoothSignedTurnSet 0 k).ι (hasSmoothStarts_smoothSignedTurnSet k) y).time
      s.1 = (((cond b 1 0 : Fin 2) : ℕ) : ℝ) := by
    change edgeTime L.unop _ s.1 = _
    rw [hc, edgeTime_const]
  rw [ht]
  cases b <;> norm_num [endSlopes]

/-- **The paths are the forms at each slot** up to weak equivalence. -/
theorem isWeakEquivalence_pathLeg :
    Canon.IsWeakEquivalence (partLeg (signedPaths k) ⊤ (pairSlot univ K)
      (fun z ↦ (mem_pairPart_app_iff _ (pathMap_mem_pairPart _ _) z).trans
        ⟨fun h ↦ ⟨h, trivial⟩, And.left⟩)
      (fun _ z h ↦ pairSlot_app _ (pathMap_mem_pairPart _ _) z h) t) := by
  refine (Canon.IsWeakEquivalence.comp_iff_left
    (isWeakEquivalence_readForm convex_univ (fun _ _ _ _ ↦ trivial) (c₀ := 0) trivial t)).1 ?_
  have e : partLeg (signedPaths k) ⊤ (pairSlot univ K)
      (fun z ↦ (mem_pairPart_app_iff _ (pathMap_mem_pairPart _ _) z).trans
        ⟨fun h ↦ ⟨h, trivial⟩, And.left⟩)
      (fun _ z h ↦ pairSlot_app _ (pathMap_mem_pairPart _ _) z h) t ≫
        (partSlot (pairSlot univ K) t).ι ≫ readForm univ K =
      (SSet.Subcomplex.topIso _).hom ≫ fst _ Δ[1] := by
    ext L s
    exact Subtype.ext (readForm_pathMap _ _
      ((ULift.up t.1, s.1) : ((cellWith k _).obj K).obj L) _)
  rw [e]
  exact (Canon.IsWeakEquivalence.of_isIso _).comp
    ((HigherCat.Bridge.isWeakEquivalence_iff _).2
      (HigherCat.isWeakEquivalence_fst_stdSimplex_one _))

/-- The parameters as the forms of one sign at a slot. -/
def endLeg (b : Bool) : (smoothSignedTurnSet 0 k : SSet.{0}) ⟶
    (partSlot (pairSlot (endSlopes b) K) t : SSet.{0}) :=
  (SSet.Subcomplex.topIso _).inv ≫ partLeg (signedPathsEnd k b) ⊤ (pairSlot (endSlopes b) K)
    (fun z ↦ (mem_pairPart_app_iff _ (signedPathsEnd_mem_pairPart b) z).trans
      ⟨fun h ↦ ⟨h, trivial⟩, And.left⟩)
    (fun _ z h ↦ pairSlot_app _ (signedPathsEnd_mem_pairPart b) z h) t

/-- **An end reads as the parameters.** -/
theorem endLeg_readForm (b : Bool) :
    endLeg t b ≫ (partSlot (pairSlot (endSlopes b) K) t).ι ≫ readForm (endSlopes b) K =
      𝟙 _ := by
  ext L s
  exact Subtype.ext ((readForm_pathMap _ _
    ((ULift.up t.1, (pathEnd _ b).app L s) : ((cellWith k _).obj K).obj L) _).trans
      (by cases b <;> rfl))

/-- At each slot the reading of the forms of one sign is a weak equivalence. -/
theorem isWeakEquivalence_readForm_endSlopes (b : Bool) :
    Canon.IsWeakEquivalence
      ((partSlot (pairSlot (endSlopes b) K) t).ι ≫ readForm (endSlopes b) K) := by
  cases b
  · exact isWeakEquivalence_readForm (convex_Iio 0)
      (fun _ ha _ hx ↦ mul_neg_of_pos_of_neg ha hx) (c₀ := -1) (mem_Iio.2 neg_one_lt_zero) t
  · exact isWeakEquivalence_readForm (convex_Ioi 0) (fun _ ha _ hx ↦ mul_pos ha hx) (c₀ := 1)
      (mem_Ioi.2 one_pos) t

/-- **The ends are the forms with only extrema at each slot** up to weak equivalence. -/
theorem isWeakEquivalence_endsLeg :
    Canon.IsWeakEquivalence (partLeg (signedPaths k) (pathEnds _)
      (oldSlot (V := maximaCurves k) (fun K ↦ pairPart univ K) (pairSlot univ) K)
      (mem_inf_iff (pathEnds _) _ (mem_maximaCurves_pathMap_iff _ _)
        (fun K ↦ pairPart univ K) (mem_pairPart_app_iff _ (pathMap_mem_pairPart _ _)))
      (fun _ z h ↦ pairSlot_app _ (pathMap_mem_pairPart _ _) z h.1) t) := by
  refine isWeakEquivalence_of_ends t _ (endLeg t) ?_ ?_ fun b ↦ ?_
  · ext L s
    rfl
  · ext L s
    rfl
  · refine (Canon.IsWeakEquivalence.comp_iff_left
      (isWeakEquivalence_readForm_endSlopes t b)).1 ?_
    rw [endLeg_readForm]
    exact Canon.IsWeakEquivalence.of_isIso _

/-- **The births are attached to the maxima** by their paths over the turns with signs, when the
forms include locally in the framed heights. -/
theorem isAttached_signedBirths (hloc : IsLocal (Sub.homOfLE (pairCurves_le_framedCurves k))) :
    IsAttached (relBoundary (HigherCat.cellIndex (k + 1) (k + 1))
        (pathEnds (smoothSignedTurnSet 0 k : SSet.{0}))).ι
      (Sub.lift
        ((relBoundary (HigherCat.cellIndex (k + 1) (k + 1)) (pathEnds _)).ι ≫ signedPaths k)
        (maximaCurves k) fun z ↦ (mem_maximaCurves_pathMap_iff _ _ z.1).2 z.2)
      (Sub.lift (signedPaths k) (pairCurves k)
          (mem_pairCurves_app _ (pathMap_mem_pairPart _ _)) ≫
        Sub.homOfLE (pairCurves_le_framedCurves k))
      (Sub.homOfLE (maximaCurves_le_framedCurves k)) :=
  isAttached_births _ _ hloc (fun _ t ↦ isWeakEquivalence_pathLeg t)
    fun _ t ↦ isWeakEquivalence_endsLeg t

end TangleGeneral.Generation.BirthPath
