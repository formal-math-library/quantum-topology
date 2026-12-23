import Canon.TangleGeneral.DimensionOne.Proofs.Halves.Shape

/-!
# The two halves of the shape of a birth

The lower and the upper half are the two faces of the long cell which keep an interval of the
last time.  The part of the shape without their interiors and the disjoint union of the two halves
glue to the two halves in the shape, so their union includes in the shape locally.

## Main definitions

* `TangleGeneral.DimensionOne.halfFace k b`: the lower half for `b = true`, the upper otherwise.
* `TangleGeneral.DimensionOne.halfPieces k`: their disjoint union, at the start of the edge.
* `TangleGeneral.DimensionOne.halfOverlap k`: its part outside the interiors.

## Main results

* `TangleGeneral.DimensionOne.isPushout_halves`: the pieces glue to the halves in the shape.
* `TangleGeneral.DimensionOne.isLocal_halvesDesc`, `mono_halvesDesc`: their union in the shape.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat
open SSet.stdSimplex (asOrderHom)
open TangleGeneral.Local (Diagram Sub nonSpanning IsLocal sigmaDiagram sigmaι sigmaDesc)

noncomputable section

namespace TangleGeneral.DimensionOne

variable (k : ℕ)

/-- The shift of a half in a direction: one for the upper half in the last time. -/
def halfShift (b : Bool) (i : Fin (k + 1)) : ℕ :=
  if i = Fin.last k ∧ b = false then 1 else 0

/-- A shifted gap of the cell is one of the long cell. -/
theorem add_halfShift_lt (b : Bool) (i : Fin (k + 1))
    (x : Fin ((cellIndex (k + 1) (k + 1) i).len + 1)) :
    (x : ℕ) + halfShift k b i < (longCell k i).len + 1 := by
  have hx := x.isLt
  have hc : (cellIndex (k + 1) (k + 1) i).len = 1 := by simp [cellIndex, Nat.le_of_lt_succ i.2]
  cases i using Fin.lastCases with
  | cast i =>
    rw [halfShift, if_neg fun h ↦ (Fin.castSucc_lt_last i).ne h.1, len_longCell_castSucc]
    omega
  | last =>
    rw [len_longCell_last, halfShift]
    split_ifs <;> omega

/-- The selection of a half. -/
def halfSelection (b : Bool) : cellIndex (k + 1) (k + 1) ⟶ longCell k := fun i ↦
  SimplexCategory.Hom.mk
    ⟨fun x ↦ ⟨(x : ℕ) + halfShift k b i, add_halfShift_lt k b i x⟩,
      fun _ _ h ↦ Nat.add_le_add_right h _⟩

/-- **A half**: the lower one for `b = true`, the upper one otherwise. -/
def halfFace (b : Bool) : representable.{0} (cellIndex (k + 1) (k + 1)) ⟶
    representable.{0} (longCell k) :=
  Functor.whiskerRight (Functor.whiskerRight (yoneda.map (halfSelection k b)) uliftFunctor.{0, 0})
    (SimplicialObject.const (Type 0))

/-- The two halves, apart. -/
abbrev halfPieces : Diagram (k + 1) :=
  sigmaDiagram fun _ : Bool ↦ representable.{0} (cellIndex (k + 1) (k + 1))

/-- The two halves at the start of the edge. -/
abbrev halfPiecesMap : halfPieces k ⟶ zigzagDiagram k :=
  sigmaDesc fun b ↦ halfFace k b ≫ shapeStart k

/-- The part of the two halves outside their interiors. -/
abbrev halfOverlap : Sub (halfPieces k) :=
  Sub.preimage (halfPiecesMap k) (birthShapeOuter k)

variable {k}

/-- A half sends a simplex into the halves. -/
theorem mem_birthShapeSplit_halfPieces {K : (Fin (k + 1) → SimplexCategory)ᵒᵖ}
    {l : SimplexCategoryᵒᵖ} (y : ((halfPieces k).obj K).obj l) :
    (birthShapeSplit k).Mem (((halfPiecesMap k).app K).app l y) := by
  obtain ⟨b, g⟩ := y
  refine Or.inl ⟨atStart_shapeStart k _, Fin.last k, ?_⟩
  cases b
  · refine Or.inl fun e ↦ ?_
    have h := congrArg Fin.val e
    change _ + halfShift k false (Fin.last k) = 0 at h
    simp [halfShift] at h
  · refine Or.inr fun e ↦ ?_
    have h := congrArg Fin.val e
    change _ + halfShift k true (Fin.last k) = (longCell k (Fin.last k)).len at h
    rw [halfShift, if_neg (by simp), len_longCell_last, add_zero] at h
    have hx := (((ULift.down (α := K.unop ⟶ cellIndex (k + 1) (k + 1)) g) (Fin.last k)).toOrderHom
      (Fin.last _)).isLt
    simp [cellIndex] at hx h
    omega

/-- A selection missing an end with no such face is in a half. -/
theorem exists_halfFace_eq {K : (Fin (k + 1) → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    {g : ((representable.{0} (longCell k)).obj K).obj l}
    (h : (nonSpanning (longCell k)).Mem g) (hn : ¬(halvesBoundary k).Mem g) :
    ∃ b f, ((halfFace k b).app K).app l f = g := by
  obtain ⟨g⟩ := g
  have hs : ∀ i : Fin k, Function.Surjective (g i.castSucc).toOrderHom := fun i ↦
    by_contra fun hi ↦ hn (Or.inl ⟨i, hi⟩)
  obtain ⟨i, hi⟩ := h
  change (g i).toOrderHom 0 ≠ 0 ∨ (g i).toOrderHom (Fin.last _) ≠ Fin.last _ at hi
  obtain rfl : i = Fin.last k := by
    cases i using Fin.lastCases with
    | last => rfl
    | cast i =>
      exfalso
      obtain ⟨x, hx⟩ := hs i 0
      obtain ⟨y, hy⟩ := hs i (Fin.last _)
      exact hi.elim (fun hi ↦ hi (le_antisymm (hx ▸ (g i.castSucc).toOrderHom.monotone
        (Fin.zero_le x)) (Fin.zero_le _))) fun hi ↦ hi (le_antisymm (Fin.le_last _)
          (hy ▸ (g i.castSucc).toOrderHom.monotone (Fin.le_last y)))
  -- the half is the one whose gap contains the last selection
  let b : Bool := decide (((g (Fin.last k)).toOrderHom 0 : ℕ) = 0)
  have key : ∀ (i : Fin (k + 1)) (x), halfShift k b i ≤ ((g i).toOrderHom x : ℕ) ∧
      ((g i).toOrderHom x : ℕ) < halfShift k b i + (cellIndex (k + 1) (k + 1) i).len + 1 := by
    intro i x
    have hlt := ((g i).toOrderHom x).isLt
    have hc : (cellIndex (k + 1) (k + 1) i).len = 1 := by simp [cellIndex, Nat.le_of_lt_succ i.2]
    cases i using Fin.lastCases with
    | cast i =>
      have := len_longCell_castSucc k i
      rw [halfShift, if_neg fun h ↦ (Fin.castSucc_lt_last i).ne h.1]
      omega
    | last =>
      have h₀ : ((g (Fin.last k)).toOrderHom 0 : ℕ) ≤ (g (Fin.last k)).toOrderHom x :=
        (g (Fin.last k)).toOrderHom.monotone (Fin.zero_le x)
      have h₁ : ((g (Fin.last k)).toOrderHom x : ℕ) ≤ (g (Fin.last k)).toOrderHom (Fin.last _) :=
        (g (Fin.last k)).toOrderHom.monotone (Fin.le_last x)
      have h₂ := ((g (Fin.last k)).toOrderHom (Fin.last _)).isLt
      have := len_longCell_last k
      by_cases h0 : ((g (Fin.last k)).toOrderHom 0 : ℕ) = 0
      · have hb : b = true := decide_eq_true h0
        have h2 : ((g (Fin.last k)).toOrderHom (Fin.last _) : ℕ) ≠ 2 := fun e ↦
          hi.elim (fun hi ↦ hi (Fin.ext h0)) fun hi ↦ hi (Fin.ext (e.trans this.symm))
        rw [halfShift, if_neg (by simp [hb])]
        omega
      · have hb : b = false := decide_eq_false h0
        rw [halfShift, if_pos ⟨rfl, hb⟩]
        omega
  refine ⟨b, ULift.up fun i ↦ SimplexCategory.Hom.mk
    ⟨fun x ↦ ⟨((g i).toOrderHom x : ℕ) - halfShift k b i, by have := key i x; omega⟩,
      fun _ _ h ↦ Nat.sub_le_sub_right ((g i).toOrderHom.monotone h) _⟩, ?_⟩
  refine ULift.ext _ _ (funext fun i ↦ SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
    (funext fun x ↦ Fin.ext ?_)))
  exact Nat.sub_add_cancel (key i x).1

/-- A simplex of a half outside the outer part has a last selection which is not constant. -/
theorem exists_ne_of_not_mem_halfOverlap {K : (Fin (k + 1) → SimplexCategory)ᵒᵖ}
    {l : SimplexCategoryᵒᵖ} {y : ((halfPieces k).obj K).obj l} (hy : ¬(halfOverlap k).Mem y) :
    ∃ x x', ((ULift.down (α := K.unop ⟶ longCell k) ((((halfFace k y.1).app K).app l y.2)))
        (Fin.last k)).toOrderHom x ≠
      ((ULift.down (α := K.unop ⟶ longCell k) ((((halfFace k y.1).app K).app l y.2)))
        (Fin.last k)).toOrderHom x' := by
  by_contra h
  simp only [not_exists, not_not] at h
  exact hy (Or.inl ⟨atStart_shapeStart k _, Or.inr h⟩)

/-- Outside the outer part the halves do not meet, and each is injective. -/
theorem halfPiecesMap_injective {K : (Fin (k + 1) → SimplexCategory)ᵒᵖ}
    {l : SimplexCategoryᵒᵖ} (y y' : ((halfPieces k).obj K).obj l)
    (hy : ¬(halfOverlap k).Mem y) (hy' : ¬(halfOverlap k).Mem y')
    (e : ((halfPiecesMap k).app K).app l y = ((halfPiecesMap k).app K).app l y') : y = y' := by
  obtain ⟨b, ⟨f⟩⟩ := y
  obtain ⟨b', ⟨f'⟩⟩ := y'
  have e' : ∀ i x, ((f i).toOrderHom x : ℕ) + halfShift k b i =
      ((f' i).toOrderHom x : ℕ) + halfShift k b' i := fun i x ↦
    congrArg (fun p : ((representable.{0} (longCell k)).obj K).obj l × (Δ[1] : SSet.{0}).obj l ↦
      (((ULift.down (α := K.unop ⟶ longCell k) p.1) i).toOrderHom x : ℕ)) e
  obtain rfl : b = b' := by
    obtain ⟨x, x', hne⟩ := exists_ne_of_not_mem_halfOverlap hy
    refine by_contra fun hb ↦ hne (Fin.ext ?_)
    change ((f _).toOrderHom x : ℕ) + halfShift k b _ = ((f _).toOrderHom x' : ℕ) + halfShift k b _
    have h₁ := e' (Fin.last k) x
    have h₂ := e' (Fin.last k) x'
    have := ((f (Fin.last k)).toOrderHom x).isLt
    have := ((f (Fin.last k)).toOrderHom x').isLt
    have := ((f' (Fin.last k)).toOrderHom x).isLt
    have := ((f' (Fin.last k)).toOrderHom x').isLt
    have : (cellIndex (k + 1) (k + 1) (Fin.last k)).len = 1 := by simp [cellIndex]
    cases b <;> cases b' <;> (simp_all [halfShift]; try omega)
  refine congrArg (Sigma.mk b) (ULift.ext _ _ (funext fun i ↦ SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun x ↦ Fin.ext ?_))))
  exact Nat.add_right_cancel (e' i x)

variable (k)

/-- **The pieces glue to the halves in the shape.** -/
theorem isPushout_halves :
    IsPushout (Sub.lift ((halfOverlap k).ι ≫ halfPiecesMap k) (birthShapeOuter k) fun z ↦ z.2)
      (halfOverlap k).ι (Sub.homOfLE (birthShapeOuter_le k))
      (Sub.lift (halfPiecesMap k) (birthShapeSplit k) mem_birthShapeSplit_halfPieces) :=
  Sub.isPushout_attach (halfPiecesMap k) (birthShapeOuter_le k) mem_birthShapeSplit_halfPieces
    (fun {d l} z hz ↦ by
      rcases hz with ⟨h₁, h₂⟩ | h
      · by_cases hb : (halvesBoundary k).Mem z.1
        · exact Or.inl (Or.inl ⟨h₁, hb⟩)
        · obtain ⟨b, f, hf⟩ := exists_halfFace_eq h₂ hb
          refine Or.inr ⟨⟨b, f⟩, Prod.ext hf (SSet.stdSimplex.ext _ _ fun j ↦ ?_)⟩
          exact (atStart_shapeStart k z.1 j).trans (h₁ j).symm
      · exact Or.inl (Or.inr h))
    halfPiecesMap_injective

/-- The pieces in the shape agree on their overlap. -/
theorem halves_comm :
    Sub.lift ((halfOverlap k).ι ≫ halfPiecesMap k) (birthShapeOuter k) (fun z ↦ z.2) ≫
        Sub.homOfLE ((birthShapeOuter_le k).trans (birthShapeSplit_le k)) =
      (halfOverlap k).ι ≫ Sub.lift (halfPiecesMap k) (birthShape k)
        (fun y ↦ birthShapeSplit_le k _ (mem_birthShapeSplit_halfPieces y)) :=
  rfl

/-- The union of the pieces in the shape, through the halves. -/
theorem halvesDesc_eq :
    pushout.desc (Sub.homOfLE ((birthShapeOuter_le k).trans (birthShapeSplit_le k)))
        (Sub.lift (halfPiecesMap k) (birthShape k)
          fun y ↦ birthShapeSplit_le k _ (mem_birthShapeSplit_halfPieces y)) (halves_comm k) =
      (isPushout_halves k).isoPushout.inv ≫ Sub.homOfLE (birthShapeSplit_le k) := by
  refine pushout.hom_ext ?_ ?_
  · rw [pushout.inl_desc, IsPushout.inl_isoPushout_inv_assoc]
    exact (Sub.homOfLE_comp _ _).symm
  · rw [pushout.inr_desc, IsPushout.inr_isoPushout_inv_assoc]
    rfl

/-- The union of the pieces is a part of the shape. -/
theorem mono_halvesDesc :
    Mono (pushout.desc (Sub.homOfLE ((birthShapeOuter_le k).trans (birthShapeSplit_le k)))
      (Sub.lift (halfPiecesMap k) (birthShape k)
        fun y ↦ birthShapeSplit_le k _ (mem_birthShapeSplit_halfPieces y)) (halves_comm k)) := by
  rw [halvesDesc_eq]
  exact mono_comp _ _

/-- **The union of the pieces includes in the shape locally.** -/
theorem isLocal_halvesDesc :
    IsLocal (pushout.desc (Sub.homOfLE ((birthShapeOuter_le k).trans (birthShapeSplit_le k)))
      (Sub.lift (halfPiecesMap k) (birthShape k)
        fun y ↦ birthShapeSplit_le k _ (mem_birthShapeSplit_halfPieces y)) (halves_comm k)) := by
  rw [halvesDesc_eq]
  exact (Local.isLocal_of_isIso _).comp (isLocal_birthShapeSplit k)

end TangleGeneral.DimensionOne
