import Canon.TangleGeneral.Values.Proofs.Exchange.Letters

/-!
# The rows of the first member of an exchange

The first member gives three rows with the handle over the second cut, the columns of the handle
and the row after it in three parts, the row before it cut at the first cut, and with its middle
row cut in two the triangle on the source of the handle and its curves.

## Main definitions

* `TangleGeneral.Values.firstRows`, `firstSplitAfter`, `firstSplitBefore`: the rows and parts.
* `TangleGeneral.Values.firstTriangle`: the triangle on the source of the handle.

## Main results

* `TangleGeneral.Values.exists_firstSplitBefore_idle`, `exists_firstRows_idle`: the idle factors.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge CobordismLow
open CobordismLow.DimensionTwo.DualPart
open CobordismGeneral.Exchange

noncomputable section

namespace TangleGeneral.Values

variable {W : SimplicialObject (SimplicialObject (SimplicialObject SSet.{0}))}
  (hW : IsTripleSegal W) {o : Bool → Objects W} {S : Sheet W 3 3 1} (hS : IsFirstMember o S)
  (D : WordPoints W o) (hf : IsAlternating false true 1) (hh : IsAlternating true false 1)

/-- **The three rows of the first member.** -/
def firstRows : RawRows ((D.wordSystem hW).pair (hh.add hf rfl) hh (rfl : 2 + 1 = 3)) where
  member := S.point hS.whole fun i ↦ by rw [hS.mark_eq]; fin_cases i <;> rfl
  handle := S.point hS.handle fun i ↦ by rw [hS.mark_eq]; fin_cases i <;> rfl
  middle := by
    have h : S.IsPiece (between (m := 3) 0 3) (between (m := 3) 1 2) (𝟙 ⦋1⦌) :=
      S.isPiece_of_comp hS.whole (𝟙 _) (between (m := 3) 1 2) (𝟙 _) (Category.id_comp _)
        (Category.comp_id _) (Category.id_comp _)
    refine (S.faceAt_point_eq hS.whole _ _ (Category.comp_id _) h).trans
      (S.imageAt_point_eq hS.handle _ _ ?_ h _).symm
    ext i; fin_cases i <;> rfl
  regular i hi := by
    have h : S.IsPiece (between (m := 3) 0 3) (between i.castSucc i.succ (Fin.castSucc_le_succ i))
        (𝟙 ⦋1⦌) :=
      S.isPiece_of_comp hS.whole (𝟙 _) _ (𝟙 _) (Category.id_comp _) (Category.comp_id _)
        (Category.id_comp _)
    have h₀ := S.isPiece_of_comp h (𝟙 _) (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
      (Category.id_comp _) (Category.id_comp _) (Category.comp_id _)
    refine ⟨S.point h₀ fun i ↦ by rw [hS.mark_eq]; fin_cases i <;> rfl, ?_⟩
    rw [S.faceAt_point_eq hS.whole _ _ (Category.comp_id _) h]
    exact Sheet.Joins.π₀_mk_eq_rowAt (hS.outer_idle i (by rintro rfl; simp at hi)) h h₀ _

variable {hW} (hD : HasLetters hW hS D)
  (hw : ∀ (c : ChainShape (Objects W)) {q q' : SimplexCategoryᵒᵖ} (ψ : q ⟶ q'),
    IsWeakEquivalence ((((chainFibre W).obj c) _⦋0⦌).map ψ))

include hD in
/-- The highest row of the first member is the word of three letters. -/
theorem π₀_mk_firstEnd (h : S.IsPiece (𝟙 ⦋3⦌) (SimplexCategory.const ⦋0⦌ ⦋3⦌ 3)
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))
    (hmk : ∀ i, S.mark ((𝟙 ⦋3⦌ : ⦋3⦌ ⟶ ⦋3⦌).toOrderHom i) =
      ![o true, o false, o true, o false] i) :
    SSet.π₀.mk (S.point h hmk) =
      SSet.π₀.mk (letterTriple hW (D.wordSystem hW) hf hh).triple.mark := by
  have hp : ∀ f : ⦋1⦌ ⟶ ⦋3⦌, S.IsPiece f (SimplexCategory.const ⦋0⦌ ⦋3⦌ 3)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) := fun f ↦
    S.isPiece_of_comp h f (𝟙 _) (𝟙 _) (Category.comp_id _) (Category.id_comp _)
      (Category.id_comp _)
  refine (letterTriple hW (D.wordSystem hW) hf hh).π₀_mk_eq_of_parts ?_ ?_ ?_
  · refine (congrArg SSet.π₀.mk (S.imageAt_point_eq h hmk _ (f₁ := between (m := 3) 0 1)
      (by ext i; fin_cases i <;> rfl) (hp _)
      fun i ↦ by rw [hS.mark_eq]; fin_cases i <;> rfl)).trans ?_
    exact (hS.first_letter (hp _) _ hS.isPiece_letterLeft _).trans (hD hf hh).2.symm
  · refine (congrArg SSet.π₀.mk (S.imageAt_point_eq h hmk _ (f₁ := between (m := 3) 1 2)
      (by ext i; fin_cases i <;> rfl) (hp _)
      fun i ↦ by rw [hS.mark_eq]; fin_cases i <;> rfl)).trans ?_
    exact (hD hf hh).1.symm
  · refine (congrArg SSet.π₀.mk (S.imageAt_point_eq h hmk _ (f₁ := between (m := 3) 2 3)
      (by ext i; fin_cases i <;> rfl) (hp _)
      fun i ↦ by rw [hS.mark_eq]; fin_cases i <;> rfl)).trans ?_
    exact (hS.last_letter (hp _) _ hS.isPiece_letterLeft _).trans (hD hf hh).2.symm

/-- **The parts of the first member after its handle.** -/
def firstSplitAfter : SplitAfter (firstRows hW hS D hf hh)
    (markTriple hW o true false true false).outerLeft 1
    (letterTriple hW (D.wordSystem hW) hf hh).triple where
  column v := S.point (hS.column v) hS.mark_vertex
  image_column v := by
    have h : S.IsPiece (SimplexCategory.δ (1 : Fin 4))
        (SimplexCategory.const ⦋0⦌ ⦋3⦌ ((between (m := 3) 1 2).toOrderHom v)) (𝟙 ⦋1⦌) :=
      S.isPiece_of_comp (hS.column v) _ (𝟙 _) (𝟙 _) (Category.comp_id _) (Category.id_comp _)
        (Category.id_comp _)
    exact (S.imageAt_point_eq (hS.column v) _ _ (by ext i; fin_cases i <;> rfl) h _).trans
      (S.faceAt_point_eq hS.handle _ _ (SimplexCategory.const_comp _ _ _) h).symm
  idle := S.point hS.idle hS.mark_vertex
  columnAt_idle v := by
    have h : S.IsPiece (𝟙 ⦋3⦌)
        (SimplexCategory.const ⦋0⦌ ⦋3⦌ ((between (m := 3) 1 2).toOrderHom v))
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) :=
      S.isPiece_of_comp (hS.column v) (𝟙 _) (𝟙 _) _ (Category.id_comp _) (Category.id_comp _)
        (Category.comp_id _)
    exact (S.faceAt_point_eq hS.idle _ _ (SimplexCategory.const_comp _ _ _) h).trans
      (S.rowAt_point_eq (hS.column v) _ _ (Category.comp_id _) h).symm
  image_idle := by
    have h : S.IsPiece (SimplexCategory.δ (1 : Fin 4)) (between (m := 3) 1 2)
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) :=
      S.isPiece_of_comp hS.idle _ (𝟙 _) (𝟙 _) (Category.comp_id _) (Category.id_comp _)
        (Category.id_comp _)
    exact (S.imageAt_point_eq hS.idle _ _ (by ext i; fin_cases i <;> rfl) h _).trans
      (S.rowAt_point_eq hS.handle _ _ (Category.comp_id _) h).symm
  π₀_idle :=
    ⟨_, Sheet.Joins.π₀_mk_eq_faceAt hS.middle_idle hS.idle
      (S.isPiece_of_comp (hS.column 1) (𝟙 _) (𝟙 _) _ (Category.id_comp _)
        (show _ = SimplexCategory.const ⦋0⦌ ⦋3⦌ 2 by decide) (Category.comp_id _))
      hS.mark_vertex⟩
  after := S.point hS.after hS.mark_vertex
  columnAt_after := S.faceAt_point_eq hS.after _ _ (by decide) (hS.column 1)
  image_after := by
    have h : S.IsPiece (between (m := 3) 0 3) (between (m := 3) 2 3) (𝟙 ⦋1⦌) :=
      S.isPiece_of_comp hS.whole (𝟙 _) _ (𝟙 _) (Category.id_comp _) (Category.comp_id _)
        (Category.id_comp _)
    exact (S.imageAt_point_eq hS.after _ _ (by ext i; fin_cases i <;> rfl) h _).trans
      (S.faceAt_point_eq hS.whole _ _ (Category.comp_id _) h).symm
  π₀_after :=
    ⟨_, Sheet.Joins.π₀_mk_eq_faceAt hS.after_idle hS.after
      (S.isPiece_of_comp hS.after (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 _)
        (Category.id_comp _) (show _ = SimplexCategory.const ⦋0⦌ ⦋3⦌ 3 by decide)
        (Category.id_comp _)) hS.mark_vertex⟩
  π₀_end := by
    have h : S.IsPiece (𝟙 ⦋3⦌) (SimplexCategory.const ⦋0⦌ ⦋3⦌ 3) (𝟙 ⦋1⦌) :=
      S.isPiece_of_comp hS.after (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 _)
        (Category.id_comp _) (by decide) (Category.id_comp _)
    have h₀ := S.isPiece_of_comp h (𝟙 _) (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
      (Category.id_comp _) (Category.id_comp _) (Category.comp_id _)
    refine π₀_mk_column_eq_of_row _ 0 (hw _ _) ?_
    refine (congrArg SSet.π₀.mk ((congrArg (rowAt _) (S.faceAt_point_eq hS.after _ _ (by decide)
      h)).trans (S.rowAt_point_eq h _ _ (Category.comp_id _) h₀))).trans ?_
    exact π₀_mk_firstEnd hS D hf hh hD h₀ _

/-- **The row before the handle of the first member**, cut at the first cut. -/
def firstSplitBefore : SplitBefore (firstSplitAfter hS D hf hh hD hw)
    (markTriple hW o true false true false).outerRight
    ((D.wordSystem hW).pair hh (IsAlternating.zero false) rfl) where
  square := S.point hS.before fun i ↦ by rw [hS.mark_eq]; fin_cases i <;> rfl
  columnAt_square := by
    have h : S.IsPiece (SimplexCategory.δ (2 : Fin 4))
        (SimplexCategory.const ⦋0⦌ ⦋3⦌ ((between (m := 3) 1 2).toOrderHom 0)) (𝟙 ⦋1⦌) :=
      S.isPiece_of_comp (hS.column 0) _ (𝟙 _) (𝟙 _) (Category.comp_id _) (Category.id_comp _)
        (Category.id_comp _)
    exact (S.faceAt_point_eq hS.before _ _ (by decide) h).trans
      (S.imageAt_point_eq (hS.column 0) _ _ (by ext i; fin_cases i <;> rfl) h _).symm
  image_square := by
    have h : S.IsPiece (between (m := 3) 0 3) (between (m := 3) 0 1) (𝟙 ⦋1⦌) :=
      S.isPiece_of_comp hS.whole (𝟙 _) _ (𝟙 _) (Category.id_comp _) (Category.comp_id _)
        (Category.id_comp _)
    exact (S.imageAt_point_eq hS.before _ _ (by ext i; fin_cases i <;> rfl) h _).trans
      (S.faceAt_point_eq hS.whole _ _ (Category.comp_id _) h).symm
  π₀_start := by
    have h : S.IsPiece (SimplexCategory.δ (2 : Fin 4)) (SimplexCategory.const ⦋0⦌ ⦋3⦌ 0) (𝟙 ⦋1⦌) :=
      S.isPiece_of_comp hS.before (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 _)
        (Category.id_comp _) (by decide) (Category.id_comp _)
    have h₀ := S.isPiece_of_comp h (𝟙 _) (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
      (Category.id_comp _) (Category.id_comp _) (Category.comp_id _)
    refine π₀_mk_column_eq_of_row _ 0 (hw _ _) ?_
    refine (congrArg SSet.π₀.mk ((congrArg (rowAt _) (S.faceAt_point_eq hS.before _ _ (by decide)
      h)).trans (S.rowAt_point_eq h _ _ (Category.comp_id _) h₀))).trans ?_
    refine ((D.wordSystem hW).pair hh (IsAlternating.zero false) rfl).π₀_mk_eq_of_parts ?_ ?_
    · have hl := S.isPiece_of_comp h₀ (between (m := 2) 0 1) (𝟙 _) (𝟙 _)
        (show _ = between (m := 3) 0 1 by decide) (Category.id_comp _) (Category.id_comp _)
      refine (congrArg SSet.π₀.mk (S.imageAt_point_eq h₀ _ _ (by ext i; fin_cases i <;> rfl) hl
        fun i ↦ by rw [hS.mark_eq]; fin_cases i <;> rfl)).trans ?_
      exact (hS.start_letter hl _ hS.isPiece_letterLeft _).trans (hD hf hh).2.symm
    · have he := S.isPiece_of_comp h₀ (between (m := 2) 1 2) (𝟙 _) (𝟙 _)
        (show _ = between (m := 3) 1 3 by decide) (Category.id_comp _) (Category.id_comp _)
      have hv := S.isPiece_of_comp h₀ (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) (𝟙 _) (𝟙 _)
        (show _ = SimplexCategory.const ⦋0⦌ ⦋3⦌ 3 by decide) (Category.id_comp _)
        (Category.id_comp _)
      refine (congrArg SSet.π₀.mk (S.imageAt_point_eq h₀ _ _ (by ext i; fin_cases i <;> rfl) he
        fun i ↦ by rw [hS.mark_eq]; fin_cases i <;> rfl)).trans ?_
      exact Sheet.π₀_mk_point_eq_empty hW D false hS.start_empty he hv
        (by rw [hS.mark_eq]; rfl) _

/-- **The row before the handle beside the first letter is idle.** -/
theorem exists_firstSplitBefore_idle :
    ∃ a₀, SSet.π₀.mk (edgeSource _ (imageAt ((chainFibre W).map
        (markPair hW o true false false).fstMap) (firstSplitBefore hS D hf hh hD hw).square)) =
      SSet.π₀.mk (levelMap (SimplexCategory.σ (0 : Fin 1)) a₀) := by
  have h := S.isPiece_of_comp hS.before (between (m := 2) 0 1) (𝟙 _) (𝟙 _)
    (show _ = between (m := 3) 0 1 by decide) (Category.id_comp _) (Category.id_comp _)
  have h₀ := S.isPiece_of_comp h (𝟙 _) (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (Category.id_comp _)
    (Category.id_comp _) (Category.comp_id _)
  have hv := S.isPiece_of_comp h₀ (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 _)
    (Category.id_comp _) (show _ = SimplexCategory.const ⦋0⦌ ⦋3⦌ 0 by decide) (Category.id_comp _)
  have hmk : ∀ i, S.mark ((between (m := 3) 0 1).toOrderHom i) = ![o true, o false] i :=
    fun i ↦ by rw [hS.mark_eq]; fin_cases i <;> rfl
  exact ⟨_, (congrArg SSet.π₀.mk ((congrArg (rowAt _) (S.imageAt_point_eq hS.before _ _
    (by ext i; fin_cases i <;> rfl) h hmk)).trans
      (S.rowAt_point_eq h hmk _ (Category.comp_id _) h₀))).trans
    (Sheet.Joins.π₀_mk_eq_faceAt hS.before_idle h₀ hv hmk)⟩

/-- **The factor beside the handle is idle.** -/
theorem exists_firstRows_idle :
    ∃ o₁, SSet.π₀.mk (imageAt ((chainFibre W).map (markPair hW o true true false).sndMap)
        (firstRows hW hS D hf hh).handle) =
      SSet.π₀.mk (rowAt (SimplexCategory.σ (0 : Fin 1)) o₁) := by
  have h := S.isPiece_of_comp hS.handle (between (m := 2) 1 2) (𝟙 _) (𝟙 _)
    (show _ = between (m := 3) 2 3 by decide) (Category.id_comp _) (Category.id_comp _)
  have h₀ := S.isPiece_of_comp h (𝟙 _) (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (Category.id_comp _)
    (Category.id_comp _) (Category.comp_id _)
  have hmk : ∀ i, S.mark ((between (m := 3) 2 3).toOrderHom i) = ![o true, o false] i :=
    fun i ↦ by rw [hS.mark_eq]; fin_cases i <;> rfl
  exact ⟨_, (congrArg SSet.π₀.mk (S.imageAt_point_eq hS.handle _ _
    (by ext i; fin_cases i <;> rfl) h hmk)).trans
      (Sheet.Joins.π₀_mk_eq_rowAt hS.beside_idle h h₀ hmk)⟩

variable {C : Sheet W 3 3 1} (hC : IsFirstCut S C)

/-- **The triangle on the source of the handle of the first member**, with its curves. -/
def firstTriangle : HandleTriangle (markPair hW o true true false)
    (markPair hW o true true false).sndMap
    ((D.wordSystem hW).pair (IsAlternating.zero true) hh (rfl : 0 + 1 = 1)).pair 0
    (firstRows hW hS D hf hh).handle
    (faceAt (between (m := 3) 0 1) (firstRows hW hS D hf hh).member) where
  triangle := C.point hC.triangle fun i ↦ by rw [hC.mark_eq, hS.mark_eq]; fin_cases i <;> rfl
  long_eq := by
    have h₁ := C.isPiece_of_comp hC.triangle (𝟙 _) (between (m := 2) 0 2) (𝟙 _)
      (Category.id_comp _) (show _ = between (m := 3) 1 3 by decide) (Category.id_comp _)
    have h := S.isPiece_of_comp hS.handle (𝟙 _) (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
      (Category.id_comp _) (Category.id_comp _) (Category.comp_id _)
    exact (C.faceAt_point_eq hC.triangle _ _ (by decide) h₁).trans
      ((hC.long_eq h₁ _ h _).trans (S.rowAt_point_eq hS.handle _ _ (Category.comp_id _) h).symm)
  middle := by
    have h₁ := C.isPiece_of_comp hC.triangle (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) (𝟙 _)
      (Category.id_comp _) (show _ = SimplexCategory.const ⦋0⦌ ⦋3⦌ 2 by decide)
      (Category.id_comp _)
    rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _)]
    simp only [rowAt, op_id, CategoryTheory.Functor.map_id]
    refine (congrArg SSet.π₀.mk (C.faceAt_point_eq hC.triangle _ _ (by decide) h₁)).trans ?_
    refine ((D.wordSystem hW).pair (IsAlternating.zero true) hh rfl).π₀_mk_eq_of_parts ?_ ?_
    · have he := C.isPiece_of_comp h₁ (between (m := 2) 0 1) (𝟙 _) (𝟙 _)
        (show _ = between (m := 3) 0 2 by decide) (Category.id_comp _) (Category.id_comp _)
      have hv := C.isPiece_of_comp h₁ (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) (𝟙 _) (𝟙 _)
        (show _ = SimplexCategory.const ⦋0⦌ ⦋3⦌ 0 by decide) (Category.id_comp _)
        (Category.id_comp _)
      refine (congrArg SSet.π₀.mk (C.imageAt_point_eq h₁ _ _ (by ext i; fin_cases i <;> rfl) he
        fun i ↦ by rw [hC.mark_eq, hS.mark_eq]; fin_cases i <;> rfl)).trans ?_
      exact Sheet.π₀_mk_point_eq_empty hW D true hC.middle_empty he hv
        (by rw [hC.mark_eq, hS.mark_eq]; rfl) _
    · have hl := C.isPiece_of_comp h₁ (between (m := 2) 1 2) (𝟙 _) (𝟙 _)
        (show _ = between (m := 3) 2 3 by decide) (Category.id_comp _) (Category.id_comp _)
      refine (congrArg SSet.π₀.mk (C.imageAt_point_eq h₁ _ _ (by ext i; fin_cases i <;> rfl) hl
        fun i ↦ by rw [hC.mark_eq, hS.mark_eq]; fin_cases i <;> rfl)).trans ?_
      exact (hC.middle_letter hl _ hS.isPiece_letterLeft _).trans (hD hf hh).2.symm
  idle := by
    have h₁ := C.isPiece_of_comp hC.triangle (𝟙 _) (between (m := 2) 0 1) (𝟙 _)
      (Category.id_comp _) (show _ = between (m := 3) 1 2 by decide) (Category.id_comp _)
    have h := C.isPiece_of_comp h₁ (between (m := 2) 1 2) (𝟙 _) (𝟙 _)
      (show _ = between (m := 3) 2 3 by decide) (Category.id_comp _) (Category.id_comp _)
    have hv := C.isPiece_of_comp h (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 _)
      (Category.id_comp _) (show _ = SimplexCategory.const ⦋0⦌ ⦋3⦌ 1 by decide) (Category.id_comp _)
    have hmk : ∀ i, C.mark ((between (m := 3) 2 3).toOrderHom i) = ![o true, o false] i :=
      fun i ↦ by rw [hC.mark_eq, hS.mark_eq]; fin_cases i <;> rfl
    exact ⟨_, (congrArg SSet.π₀.mk ((congrArg (imageAt _) (C.faceAt_point_eq hC.triangle _ _
      (by decide) h₁)).trans (C.imageAt_point_eq h₁ _ _ (by ext i; fin_cases i <;> rfl) h
        hmk))).trans (Sheet.Joins.π₀_mk_eq_faceAt hC.triangle_idle h hv hmk)⟩
  curve := C.point hC.curve fun i ↦ by rw [hC.mark_eq, hS.mark_eq]; fin_cases i <;> rfl
  curve_first := by
    have h₁ := C.isPiece_of_comp hC.curve (𝟙 _) (between (m := 2) 0 1) (𝟙 _)
      (Category.id_comp _) (show _ = between (m := 3) 0 1 by decide) (Category.id_comp _)
    have h := S.isPiece_of_comp hS.whole (𝟙 _) (between (m := 3) 0 1) (𝟙 _) (Category.id_comp _)
      (Category.comp_id _) (Category.id_comp _)
    have h' := S.isPiece_of_comp h (𝟙 _) (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
      (Category.id_comp _) (Category.id_comp _) (Category.comp_id _)
    exact (C.faceAt_point_eq hC.curve _ _ (by decide) h₁).trans ((hC.first_eq h₁ _ h' _).trans
      ((congrArg (rowAt _) (S.faceAt_point_eq hS.whole _ _ (Category.comp_id _) h)).trans
        (S.rowAt_point_eq h _ _ (Category.comp_id _) h')).symm)
  curve_last := by
    have h₁ := C.isPiece_of_comp hC.curve (𝟙 _) (between (m := 2) 1 2) (𝟙 _)
      (Category.id_comp _) (show _ = between (m := 3) 1 2 by decide) (Category.id_comp _)
    have h₂ := C.isPiece_of_comp hC.triangle (𝟙 _) (between (m := 2) 0 1) (𝟙 _)
      (Category.id_comp _) (show _ = between (m := 3) 1 2 by decide) (Category.id_comp _)
    exact (C.faceAt_point_eq hC.curve _ _ (by decide) h₁).trans
      ((congrArg (imageAt _) (C.faceAt_point_eq hC.triangle _ _ (by decide) h₂)).trans
        (C.imageAt_point_eq h₂ _ _ (by ext i; fin_cases i <;> rfl) h₁ _)).symm
  curve_idle := by
    have h₁ := C.isPiece_of_comp hC.curve (𝟙 _) (between (m := 2) 0 2) (𝟙 _)
      (Category.id_comp _) (show _ = between (m := 3) 0 2 by decide) (Category.id_comp _)
    have hv := C.isPiece_of_comp h₁ (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 _)
      (Category.id_comp _) (show _ = SimplexCategory.const ⦋0⦌ ⦋3⦌ 0 by decide) (Category.id_comp _)
    exact ⟨_, (congrArg SSet.π₀.mk (C.faceAt_point_eq hC.curve _ _ (by decide) h₁)).trans
      (Sheet.Joins.π₀_mk_eq_faceAt hC.curve_idle h₁ hv _)⟩

end TangleGeneral.Values
