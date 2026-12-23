import Canon.TangleGeneral.Values.Proofs.Exchange.Letters

/-!
# The rows of the second member of an exchange

The second member gives three rows with the handle over the vertices `0`, `1`, `3`, its handle and
the row after it split at all four vertices, and the row before it cut at the second cut; its
middle row cut in two gives the triangle on the target of the handle.  These are the inputs of
the exchange principle at three letters for the higher index.

## Main definitions

* `TangleGeneral.Values.IsSecondMember.rows`, `splitAfter`, `splitBefore`: the member at triples.
* `TangleGeneral.Values.IsSecondCut.handleTriangle`: the triangle on the target of the handle.

## Main results

* `TangleGeneral.Values.IsSecondMember.exists_before_idle`: the row before the handle is idle
  beside the last letter.
* `TangleGeneral.Values.IsSecondMember.exists_beside_idle`: the factor beside the handle is idle.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge CobordismLow
open CobordismLow.DimensionTwo.DualPart
open CobordismGeneral.Exchange

noncomputable section

namespace TangleGeneral.Values

variable {W : SimplicialObject (SimplicialObject (SimplicialObject SSet.{0}))}

variable (hW : IsTripleSegal W) {o : Bool → Objects W} {S S' C' : Sheet W 3 3 1}

namespace IsSecondMember

variable (hS' : IsSecondMember o S S')
include hS'

/-- The objects at all four vertices. -/
theorem mark_vertex (i : Fin 4) :
    S'.mark ((𝟙 ⦋3⦌ : ⦋3⦌ ⟶ ⦋3⦌).toOrderHom i) = ![o true, o false, o true, o false] i :=
  hS'.mark_eq i

/-- The objects at the ends. -/
theorem mark_ends (i : Fin 2) :
    S'.mark ((between (m := 3) 0 3).toOrderHom i) = ![o true, o false] i := by
  rw [hS'.mark_eq]; fin_cases i <;> rfl

/-- The objects at the vertices of the handle. -/
theorem mark_handle (i : Fin 3) :
    S'.mark ((SimplexCategory.δ (2 : Fin 4)).toOrderHom i) = ![o true, o false, o false] i := by
  rw [hS'.mark_eq]; fin_cases i <;> rfl

/-- The objects at the vertices of the row before the handle. -/
theorem mark_before (i : Fin 3) :
    S'.mark ((SimplexCategory.δ (1 : Fin 4)).toOrderHom i) = ![o true, o true, o false] i := by
  rw [hS'.mark_eq]; fin_cases i <;> rfl

/-- The rows between the ends are admissible. -/
theorem isPiece_row {b : ℕ} (g : ⦋b⦌ ⟶ ⦋3⦌) :
    S'.IsPiece (between (m := 3) 0 3) g (𝟙 ⦋1⦌) :=
  S'.isPiece_of_comp hS'.whole (𝟙 _) g (𝟙 _) (Category.id_comp _) (Category.comp_id _)
    (Category.id_comp _)

section Rows

variable {a : ShapeBicat (isSegalFamily_chainFibre hW) (edgeShape (o true) (o false))}
  {b : ShapeBicat (isSegalFamily_chainFibre hW) (edgeShape (o false) (o false))}
  {d : ShapeBicat (isSegalFamily_chainFibre hW) (edgeShape (o true) (o false))}
  (w : CompObj (isSegalFamily_chainFibre hW) (pairShape hW (o true) (o false) (o false)) a b d)

/-- **The three rows of the second member.** -/
def rows : RawRows w where
  member := S'.point hS'.whole hS'.mark_ends
  handle := S'.point hS'.handle hS'.mark_handle
  middle := by
    rw [S'.faceAt_point_eq hS'.whole hS'.mark_ends _ (Category.comp_id _) (hS'.isPiece_row _)]
    exact (S'.imageAt_point_eq hS'.handle hS'.mark_handle _ (by ext i; fin_cases i <;> rfl)
      (hS'.isPiece_row _) hS'.mark_ends).symm
  regular i hi := by
    have hi' : i ≠ 1 := by revert hi; revert i; decide
    let g := between i.castSucc i.succ (Fin.castSucc_le_succ i)
    have h := hS'.isPiece_row g
    have h₀ := S'.isPiece_of_comp h (𝟙 _) (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
      (Category.id_comp _) (Category.id_comp _) (Category.comp_id _)
    refine ⟨S'.point h₀ hS'.mark_ends, ?_⟩
    rw [S'.faceAt_point_eq hS'.whole hS'.mark_ends _ (Category.comp_id _) h]
    exact Sheet.Joins.π₀_mk_eq_rowAt (hS'.outer_idle i hi') h h₀ hS'.mark_ends

/-- **The factor beside the handle is idle.** -/
theorem exists_beside_idle :
    ∃ u : levelPoint ((chainFibre W).obj (edgeShape (o true) (o false))) 1,
      SSet.π₀.mk (imageAt ((chainFibre W).map
        (pairShape hW (o true) (o false) (o false)).fstMap) (hS'.rows hW w).handle) =
      SSet.π₀.mk (rowAt (SimplexCategory.σ (0 : Fin 1)) u) := by
  have h := S'.isPiece_of_comp hS'.handle (between (m := 2) 0 1) (𝟙 _) (𝟙 _)
    (show _ = between (m := 3) 0 1 by decide) (Category.id_comp _) (Category.id_comp _)
  have h₀ := S'.isPiece_of_comp h (𝟙 _) (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
    (Category.id_comp _) (Category.id_comp _) (Category.comp_id _)
  have hmk : ∀ i : Fin 2, S'.mark ((between (m := 3) 0 1).toOrderHom i) = ![o true, o false] i :=
    fun i ↦ by rw [hS'.mark_eq]; fin_cases i <;> rfl
  exact ⟨S'.point h₀ hmk, (congrArg SSet.π₀.mk (S'.imageAt_point_eq hS'.handle hS'.mark_handle _
    (by ext i; fin_cases i <;> rfl) h hmk)).trans
      (Sheet.Joins.π₀_mk_eq_rowAt hS'.beside_idle h h₀ hmk)⟩

end Rows

/-- The row before the handle ends in the first column of the handle in three parts. -/
theorem columnAt_before :
    columnAt 1 (S'.point hS'.before hS'.mark_before) =
      imageAt ((chainFibre W).map (tripleShape hW (o true) (o false) (o true) (o false)).outerLeft)
        (S'.point (hS'.column 0) hS'.mark_vertex) := by
  have e : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 ≫ between (m := 3) 0 1 =
      SimplexCategory.const ⦋0⦌ ⦋3⦌ ((between (m := 3) 1 2).toOrderHom 0) := by decide
  have h : S'.IsPiece (SimplexCategory.δ (1 : Fin 4))
      (SimplexCategory.const ⦋0⦌ ⦋3⦌ ((between (m := 3) 1 2).toOrderHom 0)) (𝟙 ⦋1⦌) :=
    S'.isPiece_of_comp (hS'.column 0) (SimplexCategory.δ (1 : Fin 4)) (𝟙 _) (𝟙 _)
      (Category.comp_id _) (Category.id_comp _) (Category.id_comp _)
  have eθ : ChainShape.Hom.index
      (tripleShape hW (o true) (o false) (o true) (o false)).outerLeft ≫ 𝟙 ⦋3⦌ =
      SimplexCategory.δ (1 : Fin 4) := by
    ext i; fin_cases i <;> rfl
  have e₁ : faceAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (S'.point hS'.before hS'.mark_before) =
      S'.point h hS'.mark_before :=
    S'.faceAt_point_eq hS'.before hS'.mark_before _ e h
  have e₂ := S'.imageAt_point_eq (hS'.column 0) hS'.mark_vertex
    (tripleShape hW (o true) (o false) (o true) (o false)).outerLeft eθ h hS'.mark_before
  exact e₁.trans e₂.symm

section Splits

variable (hw : ∀ (c : ChainShape (Objects W)) {q q' : SimplexCategoryᵒᵖ} (ψ : q ⟶ q'),
    IsWeakEquivalence ((((chainFibre W).obj c) _⦋0⦌).map ψ))
  (hS : IsFirstMember o S) {D : WordPoints W o} (hD : HasLetters hW hS D)
  (hf : IsAlternating false true 1) (hh : IsAlternating true false 1)

/-- The rows of the second member at the words of the letters. -/
abbrev wordRows : RawRows ((D.wordSystem hW).pair hh (hf.add hh rfl) (rfl : 1 + 2 = 3)) :=
  hS'.rows hW _

include hw hS hD in
/-- The end of the row after the handle is the word of three letters. -/
theorem π₀_mk_end :
    SSet.π₀.mk (columnAt 1 (S'.point hS'.after hS'.mark_vertex)) =
      SSet.π₀.mk (rowAt (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ((D.wordSystem hW).triple hh hf hh
        (rfl : 1 + 1 = 2) (rfl : 1 + 1 = 2) (rfl : 2 + 1 = 3) (rfl : 1 + 2 = 3)).triple.mark) := by
  have h₂ := S'.isPiece_of_comp hS'.after (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 _)
    (Category.id_comp _) (show _ = SimplexCategory.const ⦋0⦌ ⦋3⦌ 3 by decide)
    (Category.id_comp _)
  have h₁ := S'.isPiece_of_comp h₂ (𝟙 _) (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
    (Category.id_comp _) (Category.id_comp _) (Category.comp_id _)
  refine π₀_mk_column_eq_of_row _ 0 (hw _ _) ?_
  refine (congrArg SSet.π₀.mk ((congrArg (rowAt _) (S'.faceAt_point_eq hS'.after hS'.mark_vertex
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (by decide) h₂)).trans
      (S'.rowAt_point_eq h₂ hS'.mark_vertex _ (Category.comp_id _) h₁))).trans ?_
  refine ((D.wordSystem hW).triple hh hf hh (rfl : 1 + 1 = 2) (rfl : 1 + 1 = 2)
    (rfl : 2 + 1 = 3) (rfl : 1 + 2 = 3)).π₀_mk_eq_of_parts ?_ ?_ ?_
  · have h := S'.isPiece_of_comp h₁ (between (m := 3) 0 1) (𝟙 _) (𝟙 _) (Category.comp_id _)
      (Category.id_comp _) (Category.id_comp _)
    refine (congrArg SSet.π₀.mk (S'.imageAt_point_eq h₁ hS'.mark_vertex _
      (by ext i; fin_cases i <;> rfl) h
      (fun i ↦ by rw [hS'.mark_eq]; fin_cases i <;> rfl))).trans ?_
    exact (hS'.first_letter h _ hS.isPiece_letterLeft _).trans (hD hf hh).2.symm
  · have h := S'.isPiece_of_comp h₁ (between (m := 3) 1 2) (𝟙 _) (𝟙 _) (Category.comp_id _)
      (Category.id_comp _) (Category.id_comp _)
    refine (congrArg SSet.π₀.mk (S'.imageAt_point_eq h₁ hS'.mark_vertex _
      (by ext i; fin_cases i <;> rfl) h
      (fun i ↦ by rw [hS'.mark_eq]; fin_cases i <;> rfl))).trans ?_
    exact (hS'.middle_letter h _ hS.isPiece_letterRight _).trans (hD hf hh).1.symm
  · have h := S'.isPiece_of_comp h₁ (between (m := 3) 2 3) (𝟙 _) (𝟙 _) (Category.comp_id _)
      (Category.id_comp _) (Category.id_comp _)
    refine (congrArg SSet.π₀.mk (S'.imageAt_point_eq h₁ hS'.mark_vertex _
      (by ext i; fin_cases i <;> rfl) h
      (fun i ↦ by rw [hS'.mark_eq]; fin_cases i <;> rfl))).trans ?_
    exact (hS'.last_letter h _ hS.isPiece_letterLeft _).trans (hD hf hh).2.symm

include hw hS hD hf in
/-- The start of the row before the handle is the empty word and the letter from above. -/
theorem π₀_mk_start :
    SSet.π₀.mk (columnAt 0 (S'.point hS'.before hS'.mark_before)) =
      SSet.π₀.mk (rowAt (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)
        ((D.wordSystem hW).pair (IsAlternating.zero true) hh
          (rfl : 0 + 1 = 1)).pair.mark) := by
  have h₂ := S'.isPiece_of_comp hS'.before (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 _)
    (Category.id_comp _) (show _ = SimplexCategory.const ⦋0⦌ ⦋3⦌ 0 by decide)
    (Category.id_comp _)
  have h₁ := S'.isPiece_of_comp h₂ (𝟙 _) (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
    (Category.id_comp _) (Category.id_comp _) (Category.comp_id _)
  refine π₀_mk_column_eq_of_row _ 0 (hw _ _) ?_
  refine (congrArg SSet.π₀.mk ((congrArg (rowAt _) (S'.faceAt_point_eq hS'.before hS'.mark_before
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (by decide) h₂)).trans
      (S'.rowAt_point_eq h₂ hS'.mark_before _ (Category.comp_id _) h₁))).trans ?_
  refine ((D.wordSystem hW).pair (IsAlternating.zero true) hh rfl).π₀_mk_eq_of_parts ?_ ?_
  · have h := S'.isPiece_of_comp h₁ (between (m := 2) 0 1) (𝟙 _) (𝟙 _)
      (show _ = between (m := 3) 0 2 by decide) (Category.id_comp _) (Category.id_comp _)
    have h₀ := S'.isPiece_of_comp h (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 _) (𝟙 _)
      (show _ = SimplexCategory.const ⦋0⦌ ⦋3⦌ 0 by decide) (Category.id_comp _)
      (Category.id_comp _)
    refine (congrArg SSet.π₀.mk (S'.imageAt_point_eq h₁ hS'.mark_before _
      (by ext i; fin_cases i <;> rfl) h
      (fun i ↦ by rw [hS'.mark_eq]; fin_cases i <;> rfl))).trans ?_
    exact Sheet.π₀_mk_point_eq_empty hW D true hS'.start_empty h h₀
      (by rw [hS'.mark_eq]; rfl) _
  · have h := S'.isPiece_of_comp h₁ (between (m := 2) 1 2) (𝟙 _) (𝟙 _)
      (show _ = between (m := 3) 2 3 by decide) (Category.id_comp _) (Category.id_comp _)
    refine (congrArg SSet.π₀.mk (S'.imageAt_point_eq h₁ hS'.mark_before _
      (by ext i; fin_cases i <;> rfl) h
      (fun i ↦ by rw [hS'.mark_eq]; fin_cases i <;> rfl))).trans ?_
    exact (hS'.start_letter h _ hS.isPiece_letterLeft _).trans (hD hf hh).2.symm

/-- **The handle of the second member and the row after it split at all four vertices.** -/
def splitAfter :
    SplitAfter (hS'.wordRows hW (D := D) hf hh)
      (tripleShape hW (o true) (o false) (o true) (o false)).outerRight 0
      ((D.wordSystem hW).triple hh hf hh (rfl : 1 + 1 = 2) (rfl : 1 + 1 = 2) (rfl : 2 + 1 = 3)
        (rfl : 1 + 2 = 3)).triple where
  column v := S'.point (hS'.column v) hS'.mark_vertex
  image_column v := by
    have h := S'.isPiece_of_comp (hS'.column v) (SimplexCategory.δ (2 : Fin 4)) (𝟙 _) (𝟙 _)
      (Category.comp_id _) (Category.id_comp _) (Category.id_comp _)
    exact (S'.imageAt_point_eq (hS'.column v) hS'.mark_vertex _ (Category.comp_id _) h
      hS'.mark_handle).trans (S'.faceAt_point_eq hS'.handle hS'.mark_handle
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) (SimplexCategory.const_comp _ _ _) h).symm
  idle := S'.point hS'.idle hS'.mark_vertex
  columnAt_idle v := by
    have h := S'.isPiece_of_comp (hS'.column v) (𝟙 _) (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
      (Category.id_comp _) (Category.id_comp _) (Category.comp_id _)
    exact (S'.faceAt_point_eq hS'.idle hS'.mark_vertex (SimplexCategory.const ⦋0⦌ ⦋1⦌ v)
      (SimplexCategory.const_comp _ _ _) h).trans
        (S'.rowAt_point_eq (hS'.column v) hS'.mark_vertex _ (Category.comp_id _) h).symm
  image_idle := by
    have h := S'.isPiece_of_comp hS'.handle (𝟙 _) (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
      (Category.id_comp _) (Category.id_comp _) (Category.comp_id _)
    exact (S'.imageAt_point_eq hS'.idle hS'.mark_vertex _ (Category.comp_id _) h
      hS'.mark_handle).trans
        (S'.rowAt_point_eq hS'.handle hS'.mark_handle _ (Category.comp_id _) h).symm
  π₀_idle := by
    have h₀ := S'.isPiece_of_comp (hS'.column 1) (𝟙 _) (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
      (Category.id_comp _) (show _ = SimplexCategory.const ⦋0⦌ ⦋3⦌ 2 by decide)
      (Category.comp_id _)
    exact ⟨_, Sheet.Joins.π₀_mk_eq_faceAt hS'.middle_idle hS'.idle h₀ hS'.mark_vertex⟩
  after := S'.point hS'.after hS'.mark_vertex
  columnAt_after :=
    S'.faceAt_point_eq hS'.after hS'.mark_vertex (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (by decide)
      (hS'.column 1)
  image_after :=
    (S'.imageAt_point_eq hS'.after hS'.mark_vertex _ (by ext i; fin_cases i <;> rfl)
      (hS'.isPiece_row _) hS'.mark_ends).trans
        (S'.faceAt_point_eq hS'.whole hS'.mark_ends _ (Category.comp_id _)
          (hS'.isPiece_row _)).symm
  π₀_after := by
    have h₀ := S'.isPiece_of_comp (hS'.column 1) (𝟙 _) (𝟙 _) (𝟙 _) (Category.id_comp _)
      (show _ = SimplexCategory.const ⦋0⦌ ⦋3⦌ 2 by decide) (Category.id_comp _)
    exact ⟨_, Sheet.Joins.π₀_mk_eq_faceAt hS'.after_idle hS'.after h₀ hS'.mark_vertex⟩
  π₀_end := hS'.π₀_mk_end hW hw hS hD hf hh

/-- **The row before the handle of the second member cut at the second cut.** -/
def splitBefore :
    SplitBefore (hS'.splitAfter hW hw hS hD hf hh)
      (tripleShape hW (o true) (o false) (o true) (o false)).outerLeft
      ((D.wordSystem hW).pair (IsAlternating.zero true) hh rfl) where
  square := S'.point hS'.before hS'.mark_before
  columnAt_square := hS'.columnAt_before hW
  image_square :=
    (S'.imageAt_point_eq hS'.before hS'.mark_before _ (by ext i; fin_cases i <;> rfl)
      (hS'.isPiece_row _) hS'.mark_ends).trans
        (S'.faceAt_point_eq hS'.whole hS'.mark_ends _ (Category.comp_id _)
          (hS'.isPiece_row _)).symm
  π₀_start := hS'.π₀_mk_start hW hw hS hD hf hh

/-- **The row before the handle is idle beside the last letter.** -/
theorem exists_before_idle :
    ∃ u : levelPoint ((chainFibre W).obj (edgeShape (o true) (o false))) 0,
      SSet.π₀.mk (edgeSource _ (imageAt ((chainFibre W).map
        (pairShape hW (o true) (o true) (o false)).sndMap)
          (hS'.splitBefore hW hw hS hD hf hh).square)) =
      SSet.π₀.mk (levelMap (SimplexCategory.σ (0 : Fin 1)) u) := by
  have h := S'.isPiece_of_comp hS'.before (between (m := 2) 1 2) (𝟙 _) (𝟙 _)
    (show _ = between (m := 3) 2 3 by decide) (Category.id_comp _) (Category.id_comp _)
  have h₁ := S'.isPiece_of_comp h (𝟙 _) (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
    (Category.id_comp _) (Category.id_comp _) (Category.comp_id _)
  have h₀ := S'.isPiece_of_comp h₁ (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 _)
    (Category.id_comp _) (show _ = SimplexCategory.const ⦋0⦌ ⦋3⦌ 0 by decide) (Category.id_comp _)
  have hmk : ∀ i : Fin 2, S'.mark ((between (m := 3) 2 3).toOrderHom i) = ![o true, o false] i :=
    fun i ↦ by rw [hS'.mark_eq]; fin_cases i <;> rfl
  have e : ChainShape.Hom.index (pairShape hW (o true) (o true) (o false)).sndMap ≫
      SimplexCategory.δ (1 : Fin 4) = between (m := 3) 2 3 := by
    ext i; fin_cases i <;> rfl
  change ∃ u : levelPoint ((chainFibre W).obj (edgeShape (o true) (o false))) 0,
    SSet.π₀.mk (edgeSource _ (imageAt ((chainFibre W).map
      (pairShape hW (o true) (o true) (o false)).sndMap) (S'.point hS'.before hS'.mark_before))) =
    SSet.π₀.mk (levelMap (SimplexCategory.σ (0 : Fin 1)) u)
  exact ⟨_, (congrArg SSet.π₀.mk ((congrArg (rowAt _) (S'.imageAt_point_eq hS'.before
    hS'.mark_before _ e h hmk)).trans
      (S'.rowAt_point_eq h hmk _ (Category.comp_id _) h₁))).trans
        (Sheet.Joins.π₀_mk_eq_faceAt hS'.before_idle h₁ h₀ hmk)⟩

end Splits

end IsSecondMember

namespace IsSecondCut

variable (hS' : IsSecondMember o S S') (hC' : IsSecondCut S S' C') (hS : IsFirstMember o S)
  {D : WordPoints W o} (hD : HasLetters hW hS D)
  (hf : IsAlternating false true 1) (hh : IsAlternating true false 1)
include hS' hC'

/-- The objects of the cut. -/
theorem mark_cut (i : Fin 4) : C'.mark i = ![o true, o false, o true, o false] i :=
  (congrFun hC'.mark_eq i).trans (hS'.mark_eq i)

/-- The objects of the cut at the vertices of the handle. -/
theorem mark_handle (i : Fin 3) :
    C'.mark ((SimplexCategory.δ (2 : Fin 4)).toOrderHom i) = ![o true, o false, o false] i :=
  (congrFun hC'.mark_eq _).trans (hS'.mark_handle i)

/-- The objects of the cut at the ends. -/
theorem mark_ends (i : Fin 2) :
    C'.mark ((between (m := 3) 0 3).toOrderHom i) = ![o true, o false] i :=
  (congrFun hC'.mark_eq _).trans (hS'.mark_ends i)

include hS hD hf in
/-- The middle column of the triangle is the letter from above followed by the empty word. -/
theorem π₀_mk_middle :
    SSet.π₀.mk (columnAt 1 (C'.point hC'.triangle (hC'.mark_handle hS'))) =
      SSet.π₀.mk (rowAt (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) ((D.wordSystem hW).pair hh
        (IsAlternating.zero false) (rfl : 1 + 0 = 1)).pair.mark) := by
  have h := C'.isPiece_of_comp hC'.triangle (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) (𝟙 _)
    (Category.id_comp _) (show _ = SimplexCategory.const ⦋0⦌ ⦋3⦌ 2 by decide)
    (Category.id_comp _)
  refine (congrArg SSet.π₀.mk ((C'.faceAt_point_eq hC'.triangle (hC'.mark_handle hS')
    (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) (by decide) h).trans
      (C'.rowAt_point_eq h (hC'.mark_handle hS') (𝟙 _) (Category.id_comp _) h).symm)).trans ?_
  have hmk₀ := hC'.mark_handle hS'
  refine Eq.trans ?_ (congrArg SSet.π₀.mk (congrArg (fun θ ↦ rowAt θ _)
    (Subsingleton.elim (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0))))
  have hparts : SSet.π₀.mk (C'.point h hmk₀) = SSet.π₀.mk
      ((D.wordSystem hW).pair hh (IsAlternating.zero false) (rfl : 1 + 0 = 1)).pair.mark := by
    refine ((D.wordSystem hW).pair hh (IsAlternating.zero false)
      (rfl : 1 + 0 = 1)).π₀_mk_eq_of_parts ?_ ?_
    · have h₁ := C'.isPiece_of_comp h (between (m := 2) 0 1) (𝟙 _) (𝟙 _)
        (show _ = between (m := 3) 0 1 by decide) (Category.id_comp _) (Category.id_comp _)
      refine (congrArg SSet.π₀.mk (C'.imageAt_point_eq h hmk₀ _
        (by ext i; fin_cases i <;> rfl) h₁
        (fun i ↦ by rw [hC'.mark_cut hS']; fin_cases i <;> rfl))).trans ?_
      exact (hC'.middle_letter h₁ _ hS.isPiece_letterLeft _).trans (hD hf hh).2.symm
    · have h₁ := C'.isPiece_of_comp h (between (m := 2) 1 2) (𝟙 _) (𝟙 _)
        (show _ = between (m := 3) 1 3 by decide) (Category.id_comp _) (Category.id_comp _)
      have h₀ := C'.isPiece_of_comp h₁ (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 _) (𝟙 _)
        (show _ = SimplexCategory.const ⦋0⦌ ⦋3⦌ 3 by decide) (Category.id_comp _)
        (Category.id_comp _)
      refine (congrArg SSet.π₀.mk (C'.imageAt_point_eq h hmk₀ _
        (by ext i; fin_cases i <;> rfl) h₁
        (fun i ↦ by rw [hC'.mark_cut hS']; fin_cases i <;> rfl))).trans ?_
      exact Sheet.π₀_mk_point_eq_empty hW D false hC'.middle_empty h₁ h₀
        (by rw [hC'.mark_cut hS']; rfl) _
  exact π₀_mk_app_eq _ hparts

/-- **The triangle on the target of the second handle** and its curve. -/
def handleTriangle :
    HandleTriangle (pairShape hW (o true) (o false) (o false))
      (pairShape hW (o true) (o false) (o false)).fstMap
      ((D.wordSystem hW).pair hh (IsAlternating.zero false) (rfl : 1 + 0 = 1)).pair 1
      (hS'.wordRows hW (D := D) hf hh).handle
      (faceAt (between (m := 3) 0 1) (hS'.wordRows hW (D := D) hf hh).member) where
  triangle := C'.point hC'.triangle (hC'.mark_handle hS')
  long_eq := by
    have h := C'.isPiece_of_comp hC'.triangle (𝟙 _) (between (m := 2) 0 2) (𝟙 _)
      (Category.id_comp _) (show _ = between (m := 3) 1 3 by decide) (Category.id_comp _)
    have h' := S'.isPiece_of_comp hS'.handle (𝟙 _) (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)
      (Category.id_comp _) (Category.id_comp _) (Category.comp_id _)
    exact ((C'.faceAt_point_eq hC'.triangle _ _ (by decide) h).trans
      (hC'.long_eq h _ h' hS'.mark_handle)).trans
        (S'.rowAt_point_eq hS'.handle hS'.mark_handle _ (Category.comp_id _) h').symm
  middle := hC'.π₀_mk_middle hW hS' hS hD hf hh
  idle := by
    have h := C'.isPiece_of_comp hC'.triangle (𝟙 _) (between (m := 2) 0 1) (𝟙 _)
      (Category.id_comp _) (show _ = between (m := 3) 1 2 by decide) (Category.id_comp _)
    have h₁ := C'.isPiece_of_comp h (between (m := 2) 0 1) (𝟙 _) (𝟙 _)
      (show _ = between (m := 3) 0 1 by decide) (Category.id_comp _) (Category.id_comp _)
    have h₀ := C'.isPiece_of_comp h₁ (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 _)
      (Category.id_comp _) (show _ = SimplexCategory.const ⦋0⦌ ⦋3⦌ 1 by decide) (Category.id_comp _)
    have hmk : ∀ i : Fin 2, C'.mark ((between (m := 3) 0 1).toOrderHom i) =
        ![o true, o false] i := fun i ↦ by rw [hC'.mark_cut hS']; fin_cases i <;> rfl
    exact ⟨_, (congrArg SSet.π₀.mk ((congrArg (imageAt _)
      (C'.faceAt_point_eq hC'.triangle (hC'.mark_handle hS') _ (by decide) h)).trans
        (C'.imageAt_point_eq h (hC'.mark_handle hS') _ (by ext i; fin_cases i <;> rfl) h₁
          hmk))).trans (Sheet.Joins.π₀_mk_eq_faceAt hC'.triangle_idle h₁ h₀ hmk)⟩
  curve := C'.point hC'.curve (hC'.mark_ends hS')
  curve_first := by
    have h := C'.isPiece_of_comp hC'.curve (𝟙 _) (between (m := 2) 0 1) (𝟙 _)
      (Category.id_comp _) (show _ = between (m := 3) 0 1 by decide) (Category.id_comp _)
    have h₁ := hS'.isPiece_row (between (m := 3) 0 1)
    have h' := S'.isPiece_of_comp h₁ (𝟙 _) (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)
      (Category.id_comp _) (Category.id_comp _) (Category.comp_id _)
    exact ((C'.faceAt_point_eq hC'.curve _ _ (by decide) h).trans
      (hC'.first_eq h _ h' hS'.mark_ends)).trans
        ((congrArg (rowAt _) (S'.faceAt_point_eq hS'.whole hS'.mark_ends _ (Category.comp_id _)
          h₁)).trans (S'.rowAt_point_eq h₁ hS'.mark_ends _ (Category.comp_id _) h')).symm
  curve_last := by
    have h := C'.isPiece_of_comp hC'.curve (𝟙 _) (between (m := 2) 1 2) (𝟙 _)
      (Category.id_comp _) (show _ = between (m := 3) 1 2 by decide) (Category.id_comp _)
    have h₁ := C'.isPiece_of_comp hC'.triangle (𝟙 _) (between (m := 2) 0 1) (𝟙 _)
      (Category.id_comp _) (show _ = between (m := 3) 1 2 by decide) (Category.id_comp _)
    exact (C'.faceAt_point_eq hC'.curve (hC'.mark_ends hS') _ (by decide) h).trans
      ((congrArg (imageAt _) (C'.faceAt_point_eq hC'.triangle (hC'.mark_handle hS') _
        (by decide) h₁)).trans (C'.imageAt_point_eq h₁ (hC'.mark_handle hS') _
          (by ext i; fin_cases i <;> rfl) h (hC'.mark_ends hS'))).symm
  curve_idle := by
    have h := C'.isPiece_of_comp hC'.curve (𝟙 _) (between (m := 2) 0 2) (𝟙 _)
      (Category.id_comp _) (show _ = between (m := 3) 0 2 by decide) (Category.id_comp _)
    have h₀ := C'.isPiece_of_comp h (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 _)
      (Category.id_comp _) (show _ = SimplexCategory.const ⦋0⦌ ⦋3⦌ 0 by decide) (Category.id_comp _)
    exact ⟨_, (congrArg SSet.π₀.mk
      (C'.faceAt_point_eq hC'.curve (hC'.mark_ends hS') _ (by decide) h)).trans
        (Sheet.Joins.π₀_mk_eq_faceAt hC'.curve_idle h h₀ (hC'.mark_ends hS'))⟩

end IsSecondCut

end TangleGeneral.Values
