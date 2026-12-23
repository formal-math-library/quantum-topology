import Canon.TangleGeneral.Generation.Proofs.CentredStep
import Canon.TangleGeneral.Generation.Proofs.Pair.FormCentre

/-!
# The slots of forms of a pair

The families with the form of a pair in some cell, with least slopes in a given set, form a part
of the marked curves at each index, and their slot is that of the centre.  In selected intervals
a family with a form keeps one exactly when its slot stays off the boundary of the cell.

## Main definitions

* `TangleGeneral.Generation.pairPart J K`: the families with a form with least slopes in `J`.
* `TangleGeneral.Generation.pairSlot J K`: their slots.

## Main results

* `TangleGeneral.Generation.pairSlot_eq`: the slot is that of the centre of every form.
* `TangleGeneral.Generation.mem_pairPart_app_iff`, `pairSlot_app`: the part and the slots of the
  images of the cell.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Filter HigherBord HigherTangle
open scoped ContDiff

noncomputable section

namespace TangleGeneral

/-- A pair profile in nested outer levels and a wider gap. -/
theorem IsPairProfile.mono_levels {D : Set ℝ} {bot bot' lo lo' hi hi' top top' : ℝ} {h : ℝ → ℝ}
    (hh : IsPairProfile D bot lo hi top h) (hb : bot ≤ bot') (hl : lo' ≤ lo) (hhi : hi ≤ hi')
    (ht : top' ≤ top) : IsPairProfile D bot' lo' hi' top' h :=
  { hh with
    below := fun v hv hv0 ↦ (hh.below v hv hv0).trans_le hhi
    above := fun v hv hv0 ↦ hl.trans_lt (hh.above v hv hv0)
    exit_bot := fun y hy ↦ hh.exit_bot y (hb.trans_lt hy)
    exit_top := fun y hy ↦ hh.exit_top y (hy.trans_le ht) }

namespace Generation

/-- A property of the first of finitely many places and not of the last changes between two. -/
theorem exists_castSucc_succ {n : ℕ} {P : Fin (n + 1) → Prop} (h0 : P 0) (hn : ¬ P (Fin.last n)) :
    ∃ j : Fin n, P j.castSucc ∧ ¬ P j.succ := by
  by_contra h
  push Not at h
  exact hn (Fin.induction (motive := P) h0 h (Fin.last n))

variable {k : ℕ}

section Gap

variable {K l : ℕ} {I : IntSimplex K l} {s : ExtSimplex l} {c : Fin K} {y : ℝ}
  (hy : y ∈ Ioo (I.b c.castSucc s) (I.a c.succ s))
include hy

/-- A number in a gap is between the intervals. -/
theorem isBetween_of_mem_gap : IsBetween I s y := by
  intro j hj
  rcases le_or_gt j c.castSucc with h | h
  · linarith [hj.2, I.b_mono _ _ h s, hy.1]
  · linarith [hj.1, I.a_mono _ _ (Fin.castSucc_lt_iff_succ_le.1 h) s, hy.2]

/-- The sides of a number in a gap are those of the gap. -/
theorem side_of_mem_gap (j : Fin (K + 1)) : side I s y j = 0 ↔ j ≤ c.castSucc := by
  rw [side_eq_zero_iff (isBetween_of_mem_gap hy)]
  refine ⟨fun h ↦ not_lt.1 fun hj ↦ ?_, fun hj ↦ ?_⟩
  · linarith [I.a_mono _ _ (Fin.castSucc_lt_iff_succ_le.1 hj) s, hy.2]
  · linarith [I.b_mono _ _ hj s, I.lt j s, hy.1]

/-- Two numbers in one gap have the same sides. -/
theorem side_eq_of_mem_gap {s' : ExtSimplex l} {y' : ℝ}
    (hy' : y' ∈ Ioo (I.b c.castSucc s') (I.a c.succ s')) : side I s y = side I s' y' := by
  refine OrderHom.ext _ _ (funext fun j ↦ ?_)
  have h := (side_of_mem_gap hy j).trans (side_of_mem_gap hy' j).symm
  rcases Fin.exists_fin_two.1 ⟨side I s y j, rfl⟩ with e | e <;>
    rcases Fin.exists_fin_two.1 ⟨side I s' y' j, rfl⟩ with e' | e' <;> simp_all

end Gap

namespace PairArc.IsFormOf

variable {l : ℕ} {kk : Fin (k + 1) → ℕ} {A : PairArc k l} {σ : MarkedSimplex kk l}
  {c : ∀ i, Fin (kk i)} (hA : A.IsFormOf σ c) (s : ExtSimplex l)
include hA

/-- The centre lies in the gap of the cell. -/
theorem centre_mem_gap (i : Fin (k + 1)) : A.path (0, s.1) i ∈
    Ioo ((σ.I i).b (c i).castSucc s) ((σ.I i).a (c i).succ s) := by
  induction i using Fin.lastCases with
  | last =>
    exact ⟨(hA.profile s).above 0 (A.zero_mem s) le_rfl,
      (hA.profile s).below 0 (A.zero_mem s) le_rfl⟩
  | cast i => exact hA.cell s 0 (A.zero_mem s) i

/-- The centre lies between the intervals. -/
theorem isBetween_centre (i : Fin (k + 1)) : IsBetween (σ.I i) s (A.path (0, s.1) i) :=
  isBetween_of_mem_gap (hA.centre_mem_gap s i)

/-- The sides of the centre are those of the cell. -/
theorem side_centre (i : Fin (k + 1)) (j : Fin (kk i + 1)) :
    side (σ.I i) s (A.path (0, s.1) i) j = 0 ↔ j ≤ (c i).castSucc :=
  side_of_mem_gap (hA.centre_mem_gap s i) j

/-- A form stays one in selected intervals about its centre, at the cell of the centre. -/
theorem reindex {kk' : Fin (k + 1) → ℕ} (g : ∀ i, Fin (kk' i + 1) →o Fin (kk i + 1))
    (h₀ : ∀ i, g i 0 ≤ (c i).castSucc) (h₁ : ∀ i, (c i).castSucc < g i (Fin.last _)) :
    ∃ d, A.IsFormOf (σ.reindex g) d := by
  choose d hd hd' using fun i ↦ exists_castSucc_succ
    (P := fun j ↦ g i j ≤ (c i).castSucc) (h₀ i) (h₁ i).not_ge
  refine ⟨d, ⟨fun x ↦ ⟨fun hx ↦ ⟨hx.2, ((hA.carrier x).1 hx.1).2⟩,
    fun hx ↦ ⟨(hA.carrier x).2 ⟨?_, hx.2⟩, hx.1⟩⟩, fun s v hv i ↦ ?_, fun s ↦ ?_,
    fun s v hv hx ↦ hA.mark s v hv hx.1⟩⟩
  · intro i
    exact ⟨((σ.I i).a_mono _ _ (Fin.zero_le _) x.2.2).trans_lt (hx.1 i).1,
      (hx.1 i).2.trans_le ((σ.I i).b_mono _ _ (Fin.le_last _) x.2.2)⟩
  · exact ⟨((σ.I i.castSucc).b_mono _ _ (hd _) s).trans_lt (hA.cell s v hv i).1,
      (hA.cell s v hv i).2.trans_le
        ((σ.I i.castSucc).a_mono _ _ (Fin.castSucc_lt_iff_succ_le.1 (not_le.1 (hd' _))) s)⟩
  · exact (hA.profile s).mono_levels
      ((σ.I (Fin.last k)).a_mono _ _ (Fin.zero_le _) s)
      ((σ.I (Fin.last k)).b_mono _ _ (hd _) s)
      ((σ.I (Fin.last k)).a_mono _ _ (Fin.castSucc_lt_iff_succ_le.1 (not_le.1 (hd' _))) s)
      ((σ.I (Fin.last k)).b_mono _ _ (Fin.le_last _) s)

/-- A form stays one in selected intervals whose boxes contain the centre. -/
theorem exists_reindex_of_mem {kk' : Fin (k + 1) → ℕ}
    (g : ∀ i, Fin (kk' i + 1) →o Fin (kk i + 1))
    (h : (A.path (0, s.1), s) ∈ boxFamily fun i ↦ (σ.I i).reindex (g i)) :
    ∃ d, A.IsFormOf (σ.reindex g) d := by
  refine hA.reindex g (fun i ↦ (hA.side_centre s i _).1
    ((side_eq_zero_iff (hA.isBetween_centre s i) _).2 (h i).1)) fun i ↦ not_le.1 fun hle ↦ ?_
  exact Fin.zero_ne_one (((hA.side_centre s i _).2 hle).symm.trans
    ((side_eq_one_iff (hA.isBetween_centre s i) _).2 (h i).2))

end PairArc.IsFormOf

variable {K K' : (Fin (k + 1) → SimplexCategory)ᵒᵖ} {L L' : SimplexCategoryᵒᵖ}

/-- **The part of the forms of a pair** with least slopes in `J`. -/
def pairPart (J : Set ℝ) (K : (Fin (k + 1) → SimplexCategory)ᵒᵖ) :
    ((Marked k).obj K).Subcomplex where
  obj L := {z | ∃ c, ∃ A : PairArc k L.unop.len,
    A.IsFormOf z c ∧ ∀ s, deriv (A.height s) 0 ∈ J}
  map f _ := fun ⟨c, A, hA, hJ⟩ ↦ ⟨c, A.comap f.unop.toOrderHom,
    hA.comap f.unop.toOrderHom, fun s ↦ hJ (ExtSimplex.map f.unop.toOrderHom s)⟩

/-- The sides of the centres of two forms of a family agree. -/
theorem slotAt_centre_eq {z : MarkedSimplex (fun i ↦ (K.unop i).len) L.unop.len}
    {c c' : ∀ i, Fin (K.unop i).len} {A A' : PairArc k L.unop.len} (hA : A.IsFormOf z c)
    (hA' : A'.IsFormOf z c') (s s' : ExtSimplex L.unop.len) :
    slotAt z.I s (A.path (0, s.1)) = slotAt z.I s' (A'.path (0, s'.1)) := by
  obtain rfl := hA.cell_eq hA'
  funext i
  refine congrArg (fun f : _ →o Fin 2 ↦ SimplexCategory.Hom.mk
    ((Fin.castOrderIso (two_eq_len i) :
      Fin 2 →o Fin ((HigherCat.cellIndex (k + 1) (k + 1) i).len + 1)).comp f))
    (side_eq_of_mem_gap (hA.centre_mem_gap s i) (hA'.centre_mem_gap s' i))

variable {J : Set ℝ}

/-- The slot of a family with a form, that of its centre. -/
def pairSlotOf (z : (pairPart J K : SSet.{0}).obj L) :
    OffBoundary (HigherCat.cellIndex (k + 1) (k + 1)) K :=
  ⟨slotAt (MarkedSimplex.toTangSimplex z.1).I (ExtSimplex.vertex 0)
      (z.2.choose_spec.choose.path (0, (ExtSimplex.vertex 0).1)),
    slotAt_not_isOnBoundary (z.2.choose_spec.choose_spec.1.isBetween_centre _)
      (z.2.choose_spec.choose_spec.1.zero_mem_boxTimes _).2⟩

/-- **The slot is that of the centre of every form.** -/
theorem pairSlot_eq (z : (pairPart J K : SSet.{0}).obj L) {c : ∀ i, Fin (K.unop i).len}
    {A : PairArc k L.unop.len} (hA : A.IsFormOf z.1 c) (s : ExtSimplex L.unop.len) :
    (pairSlotOf z).1 = slotAt (MarkedSimplex.toTangSimplex z.1).I s (A.path (0, s.1)) :=
  slotAt_centre_eq z.2.choose_spec.choose_spec.1 hA _ s

/-- **The slots of the forms of a pair.** -/
def pairSlot (J : Set ℝ) (K : (Fin (k + 1) → SimplexCategory)ᵒᵖ) :
    (pairPart J K : SSet.{0}) ⟶
      Canon.discreteSSet (OffBoundary (HigherCat.cellIndex (k + 1) (k + 1)) K) where
  app L := ↾fun z ↦ pairSlotOf z
  naturality L L' f := ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext <| by
    obtain ⟨c, A, hA, -⟩ := z.2
    change (pairSlotOf ((pairPart J K : SSet.{0}).map f z)).1 = (pairSlotOf z).1
    refine (pairSlot_eq ((pairPart J K : SSet.{0}).map f z) (A := A.comap f.unop.toOrderHom)
      (hA.comap f.unop.toOrderHom) (ExtSimplex.vertex 0)).trans (Eq.trans ?_
      (pairSlot_eq z hA (ExtSimplex.map f.unop.toOrderHom (ExtSimplex.vertex 0))).symm)
    rfl

/-- In selected intervals a family with a form has one exactly when the slot stays off the
boundary. -/
theorem mem_pairPart_map_iff (g : K ⟶ K') (z : (pairPart J K : SSet.{0}).obj L) :
    ((Marked k).map g).app L z.1 ∈ (pairPart J K').obj L ↔
      ¬ IsOnBoundary _ (g.unop ≫ (pairSlotOf z).1) := by
  obtain ⟨c, A, hA, hJ⟩ := z.2
  rw [pairSlot_eq z hA (ExtSimplex.vertex 0),
    ← mem_boxFamily_reindex_iff (hA.isBetween_centre _) g]
  constructor
  · rintro ⟨d, A', hA', -⟩
    have e := hA.path_zero_eq_of_subset (ExtSimplex.vertex 0) hA' fun x hx ↦ ⟨hx.1, rfl⟩
    exact e ▸ (hA'.zero_mem_boxTimes _).2
  · intro h
    obtain ⟨d, hd⟩ :=
      hA.exists_reindex_of_mem (ExtSimplex.vertex 0) (fun i ↦ (g.unop i).toOrderHom) h
    exact ⟨d, A, hd, hJ⟩

/-- The slot in selected intervals is the selection followed by the slot. -/
theorem pairSlot_map (g : K ⟶ K') (z : (pairPart J K : SSet.{0}).obj L)
    (h : ((Marked k).map g).app L z.1 ∈ (pairPart J K').obj L) :
    (pairSlotOf ⟨_, h⟩).1 = g.unop ≫ (pairSlotOf z).1 := by
  obtain ⟨c, A, hA, -⟩ := z.2
  obtain ⟨d, A', hA', -⟩ := h
  refine (pairSlot_eq (K := K') ⟨((Marked k).map g).app L z.1, _⟩ hA'
    (ExtSimplex.vertex 0)).trans ?_
  refine Eq.trans ?_ (congrArg (g.unop ≫ ·) (pairSlot_eq z hA (ExtSimplex.vertex 0)).symm)
  rw [← hA.path_zero_eq_of_subset (ExtSimplex.vertex 0) hA' fun x hx ↦ ⟨hx.1, rfl⟩]
  exact slotAt_reindex g

section Cell

variable {T : SSet.{0}} (φ : cellWith k T ⟶ Marked k)
  (hform : ∀ (L : SimplexCategoryᵒᵖ) (u : T.obj L),
    (φ.app (op (HigherCat.cellIndex (k + 1) (k + 1)))).app L (ULift.up (𝟙 _), u) ∈
      (pairPart J _).obj L)

include hform

omit hform in
/-- The slot of a family over the cell itself is the identity. -/
theorem pairSlot_cell
    (z : (pairPart J (op (HigherCat.cellIndex (k + 1) (k + 1))) : SSet.{0}).obj L) :
    (pairSlotOf z).1 = 𝟙 _ := by
  obtain ⟨c, A, hA, -⟩ := z.2
  rw [pairSlot_eq z hA (ExtSimplex.vertex 0)]
  exact slotAt_cell (hA.isBetween_centre _) (hA.zero_mem_boxTimes _).2

/-- **An image of the cell has a form exactly off the boundary.** -/
theorem mem_pairPart_app_iff (z : ((cellWith k T).obj K).obj L) :
    (φ.app K).app L z ∈ (pairPart J K).obj L ↔
      ¬ IsOnBoundary (HigherCat.cellIndex (k + 1) (k + 1)) z.1.down := by
  rw [IsCentredStep.app_eq_map_id φ z]
  refine (mem_pairPart_map_iff _ ⟨_, hform L z.2⟩).trans (not_congr (iff_of_eq ?_))
  exact congrArg (IsOnBoundary _)
    ((congrArg (z.1.down ≫ ·) (pairSlot_cell ⟨_, hform L z.2⟩)).trans (Category.comp_id _))

/-- **The slot of an image of the cell is the map.** -/
theorem pairSlot_app (z : ((cellWith k T).obj K).obj L)
    (hz : (φ.app K).app L z ∈ (pairPart J K).obj L) :
    ((pairSlot J K).app L ⟨_, hz⟩ : OffBoundary (HigherCat.cellIndex (k + 1) (k + 1)) K).1 =
      z.1.down := by
  revert hz
  rw [IsCentredStep.app_eq_map_id φ z]
  intro hz
  change (pairSlotOf ⟨_, hz⟩).1 = _
  exact (pairSlot_map _ ⟨_, hform L z.2⟩ hz).trans
    ((congrArg (z.1.down ≫ ·) (pairSlot_cell ⟨_, hform L z.2⟩)).trans (Category.comp_id _))

end Cell

end Generation

end TangleGeneral
