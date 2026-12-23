import Canon.CobordismLow.DimensionTwo.Proofs.Universal.CornerUnit
import Canon.TangleGeneral.Values.Proofs.Pointed.Face

/-!
# Based sides are based edges

The sides with the left short edge are the sides without short edges with this edge attached
along its two ends, and those with the right short edge likewise.  So maps out of either that are
constant at an object on the smaller shape are the maps out of an edge which are constant there on
the two ends.

## Main definitions

* `TangleGeneral.Values.topEdge lo hi`: the edge at the height of the top between two vertices.

## Main results

* `TangleGeneral.Values.isIso_basedLeftEdge`, `isIso_basedRightEdge`: **based sides are based
  edges.**
* `TangleGeneral.Values.faceTrace_mem_iff_left`, `faceTrace_mem_iff_right`: the part of the edge in
  the smaller shape is its two ends.
-/

open CategoryTheory Simplicial Opposite HigherCat
open CobordismLow (Local.pairIndex)
open CobordismLow.DimensionTwo (DualPart.cellIndex)

noncomputable section

namespace TangleGeneral.Values

/-- The edge at the height of the top of the corner between two vertices. -/
abbrev topEdge (lo hi : Fin 4) (h : lo ≤ hi) :
    op Local.pairIndex ⟶ op (DualPart.cellIndex 1 0) :=
  pairMap (SimplexCategory.mkOfLe (n := 3) lo hi h) (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1)

variable {N : ℕ} {K : Fin N → SimplexCategory} {J : (Fin N → SimplexCategory)ᵒᵖ}

/-- A face of a map out of a multi-index carries the label. -/
theorem zero_mem_labelledFace (g : op K ⟶ J) : (0 : Fin 1) ∈ (labelledFace g).2 :=
  CobordismLow.Local.mem_labels.2 (Fin.succ_ne_zero (0 : Fin 1))

/-- The vertices of a face are the values of its map. -/
theorem mem_labelledFace_iff (g : op K ⟶ J) (i : Fin N) (x : Fin ((K i).len + 1)) :
    x ∈ (labelledFace g).1 i ↔ ∃ q, (g.unop i).toOrderHom q = x :=
  Finset.mem_image.trans (exists_congr fun _ ↦ and_iff_right (Finset.mem_univ _))

variable {J : (Fin 2 → SimplexCategory)ᵒᵖ}

/-- A face between two vertices at the height of the top is a face of the edge between them. -/
theorem exists_topEdge_comp {lo hi : Fin 4} (h : lo < hi) (g : op Local.pairIndex ⟶ J)
    (h₀ : (labelledFace g).1 0 ⊆ ({lo, hi} : Finset (Fin 4)))
    (h₁ : (labelledFace g).1 1 ⊆ ({1} : Finset (Fin 3))) :
    ∃ a, topEdge lo hi h.le ≫ a = g := by
  let φ : Fin ((J.unop 0).len + 1) → Fin 4 := fun q ↦ (g.unop 0).toOrderHom q
  have hg : ∀ q, φ q = lo ∨ φ q = hi := fun q ↦ by
    rcases Finset.mem_insert.1 (h₀ ((mem_labelledFace_iff g 0 _).2 ⟨q, rfl⟩)) with e | e
    exacts [Or.inl e, Or.inr (Finset.mem_singleton.1 e)]
  have hg' : ∀ q, (g.unop 1).toOrderHom q = (1 : Fin 3) := fun q ↦
    Finset.mem_singleton.1 (h₁ ((mem_labelledFace_iff g 1 _).2 ⟨q, rfl⟩))
  let e : J.unop 0 ⟶ ⦋1⦌ := SimplexCategory.Hom.mk
    ⟨fun q ↦ if φ q = lo then (0 : Fin 2) else 1, fun p q hpq ↦ by
      have hm : φ p ≤ φ q := (g.unop 0).toOrderHom.monotone hpq
      dsimp only
      by_cases hp : φ p = lo
      · rw [if_pos hp]; exact Fin.zero_le _
      · have hq : φ q ≠ lo := fun hq ↦
          absurd (((hg p).resolve_left hp).symm.trans_le (hm.trans_eq hq)) (not_le.2 h)
        rw [if_neg hp, if_neg hq]⟩
  let e' : J.unop 1 ⟶ ⦋0⦌ := SimplexCategory.const (J.unop 1) ⦋0⦌ 0
  refine ⟨Quiver.Hom.op fun i ↦ match i with
    | 0 => e
    | 1 => e', Quiver.Hom.unop_inj (funext fun i ↦ ?_)⟩
  match i with
  | 0 =>
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun q ↦ ?_))
    change (SimplexCategory.mkOfLe (n := 3) lo hi h.le).toOrderHom
      (if φ q = lo then (0 : Fin 2) else 1) = φ q
    rcases hg q with hq | hq
    · rw [if_pos hq, hq]; rfl
    · rw [if_neg (hq.trans_ne h.ne'), hq]; rfl
  | 1 => exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun q ↦ (hg' q).symm))

/-- An edge between two vertices is a monomorphism. -/
theorem topEdge_comp_injective {lo hi : Fin 4} (h : lo < hi)
    (a a' : op (DualPart.cellIndex 1 0) ⟶ J)
    (e : topEdge lo hi h.le ≫ a = topEdge lo hi h.le ≫ a') : a = a' := by
  refine Quiver.Hom.unop_inj (funext fun i ↦ ?_)
  match i with
  | 0 =>
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun q ↦ ?_))
    have hinj : Function.Injective (SimplexCategory.mkOfLe (n := 3) lo hi h.le).toOrderHom :=
      fun x y hxy ↦ match x, y, hxy with
        | 0, 0, _ => rfl
        | 1, 1, _ => rfl
        | 0, 1, hxy => absurd hxy h.ne
        | 1, 0, hxy => absurd hxy h.ne'
    exact hinj (congrArg (fun t ↦ (t.unop 0).toOrderHom q) e)
  | 1 => exact SimplexCategory.isTerminalZero.hom_ext _ _

/-- The faces of the sides with the left short edge outside the base are faces of this edge. -/
theorem mem_cornerBase_or_of_left {g : op Local.pairIndex ⟶ J}
    (hg : labelledFace g ∈ CobordismLow.Local.cornerLeft) :
    labelledFace g ∈ cornerBase ∨ ∃ a, topEdge 1 2 (by decide) ≫ a = g := by
  by_cases hr : ({1, 2} : Finset (Fin 4)) ⊆ (labelledFace g).1 0 ∧
      ({1} : Finset (Fin 3)) ⊆ (labelledFace g).1 1
  · obtain ⟨⟨⟨⟨⟨ha, hb⟩, h2⟩, -⟩, -⟩, h23⟩ := hg
    refine Or.inr (exists_topEdge_comp (by decide) g ?_ ?_)
    · exact (by decide : ∀ a : Finset (Fin 4), a ⊆ {1, 2, 3} → ¬({2, 3} ⊆ a) → {1, 2} ⊆ a →
        a ⊆ {1, 2}) _ ha (fun h ↦ h23 ⟨zero_mem_labelledFace g, h, hr.2⟩) hr.1
    · exact (by decide : ∀ b : Finset (Fin 3), b ⊆ {0, 1} → ¬({0} ⊆ b) → b ⊆ {1}) _ hb
        fun h ↦ h2 ⟨zero_mem_labelledFace g,
          ((by decide : ({2} : Finset (Fin 4)) ⊆ {1, 2})).trans hr.1, h⟩
  · exact Or.inl ⟨hg, hg.1, fun h ↦ hr h.2⟩

/-- The faces of the sides with the right short edge outside the base are faces of this edge. -/
theorem mem_cornerBase_or_of_right {g : op Local.pairIndex ⟶ J}
    (hg : labelledFace g ∈ cornerRight) :
    labelledFace g ∈ cornerBase ∨ ∃ a, topEdge 2 3 (by decide) ≫ a = g := by
  by_cases hr : ({2, 3} : Finset (Fin 4)) ⊆ (labelledFace g).1 0 ∧
      ({1} : Finset (Fin 3)) ⊆ (labelledFace g).1 1
  · obtain ⟨⟨⟨⟨⟨ha, hb⟩, h2⟩, -⟩, -⟩, h12⟩ := hg
    refine Or.inr (exists_topEdge_comp (by decide) g ?_ ?_)
    · exact (by decide : ∀ a : Finset (Fin 4), a ⊆ {1, 2, 3} → ¬({1, 2} ⊆ a) → {2, 3} ⊆ a →
        a ⊆ {2, 3}) _ ha (fun h ↦ h12 ⟨zero_mem_labelledFace g, h, hr.2⟩) hr.1
    · exact (by decide : ∀ b : Finset (Fin 3), b ⊆ {0, 1} → ¬({0} ⊆ b) → b ⊆ {1}) _ hb
        fun h ↦ h2 ⟨zero_mem_labelledFace g,
          ((by decide : ({2} : Finset (Fin 4)) ⊆ {2, 3})).trans hr.1, h⟩
  · exact Or.inl ⟨⟨hg.1, fun h ↦ hr h.2⟩, hg⟩

/-- The left short edge is one of the sides. -/
theorem topEdge_mem_cornerLeft :
    labelledFace (topEdge 1 2 (by decide)) ∈ CobordismLow.Local.cornerLeft := by
  have h3 : (3 : Fin 4) ∉ (labelledFace (topEdge 1 2 (by decide))).1 0 := fun h ↦ by
    obtain ⟨q, hq⟩ := (mem_labelledFace_iff _ 0 _).1 h
    exact (by decide : ∀ x,
      (SimplexCategory.mkOfLe (n := 3) 1 2 (Fin.le_def.2 one_le_two)).toOrderHom x ≠ 3) q hq
  exact ⟨⟨⟨CobordismLow.DimensionTwo.DualPart.pairFace_mem_corner
      (α := SimplexCategory.mkOfLe (n := 3) 1 2 (by decide))
      (β := SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) (by decide) (by decide) (Or.inr (by decide)),
    fun ⟨_, ha, _⟩ ↦ h3 (ha (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))⟩,
    fun ⟨_, ha, _⟩ ↦ h3 (ha (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))⟩,
    fun ⟨_, ha, _⟩ ↦ h3 (ha (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))⟩

/-- The right short edge is one of the sides. -/
theorem topEdge_mem_cornerRight : labelledFace (topEdge 2 3 (by decide)) ∈ cornerRight := by
  have h1 : (1 : Fin 4) ∉ (labelledFace (topEdge 2 3 (by decide))).1 0 := fun h ↦ by
    obtain ⟨q, hq⟩ := (mem_labelledFace_iff _ 0 _).1 h
    exact (by decide : ∀ x, (SimplexCategory.mkOfLe (n := 3) 2 3 (Fin.le_last 2)).toOrderHom x ≠ 1)
      q hq
  exact ⟨⟨⟨CobordismLow.DimensionTwo.DualPart.pairFace_mem_corner
      (α := SimplexCategory.mkOfLe (n := 3) 2 3 (by decide))
      (β := SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) (by decide) (by decide) (Or.inr (by decide)),
    fun ⟨_, ha, _⟩ ↦ h1 (ha (Finset.mem_insert_self _ _))⟩,
    fun ⟨_, ha, _⟩ ↦ h1 (ha (Finset.mem_insert_self _ _))⟩,
    fun ⟨_, ha, _⟩ ↦ h1 (ha (Finset.mem_insert_self _ _))⟩

/-- A face of an edge misses one of its ends exactly when it is constant. -/
theorem not_ends_subset_iff {lo hi : Fin 4} (h : lo < hi)
    (a : op (DualPart.cellIndex 1 0) ⟶ J) :
    ¬((0 : Fin 1) ∈ (labelledFace (topEdge lo hi h.le ≫ a)).2 ∧
        ({lo, hi} : Finset (Fin 4)) ⊆ (labelledFace (topEdge lo hi h.le ≫ a)).1 0 ∧
        ({1} : Finset (Fin 3)) ⊆ (labelledFace (topEdge lo hi h.le ≫ a)).1 1) ↔
      ∀ p q, (a.unop 0).toOrderHom p = (a.unop 0).toOrderHom q := by
  let φ : Fin ((J.unop 0).len + 1) → Fin 2 := fun q ↦ (a.unop 0).toOrderHom q
  have hval : ∀ x : Fin 4, x ∈ (labelledFace (topEdge lo hi h.le ≫ a)).1 0 ↔
      ∃ q, (SimplexCategory.mkOfLe (n := 3) lo hi h.le).toOrderHom (φ q) = x :=
    fun x ↦ mem_labelledFace_iff (topEdge lo hi h.le ≫ a) 0 x
  constructor
  · intro hn p q
    by_contra hpq
    have hall : ∀ v : Fin 2, ∃ q, φ q = v := fun v ↦
      ((by decide : ∀ u w v : Fin 2, u ≠ w → u = v ∨ w = v) (φ p) (φ q) v hpq).elim
        (fun e ↦ ⟨p, e⟩) fun e ↦ ⟨q, e⟩
    refine hn ⟨zero_mem_labelledFace _, ?_, ?_⟩
    · refine Finset.insert_subset ((hval lo).2 ?_) (Finset.singleton_subset_iff.2 ((hval hi).2 ?_))
      · exact (hall 0).imp fun _ e ↦ by rw [e]; rfl
      · exact (hall 1).imp fun _ e ↦ by rw [e]; rfl
    · exact Finset.singleton_subset_iff.2 ((mem_labelledFace_iff _ 1 _).2 ⟨0, rfl⟩)
  · intro hc hn
    obtain ⟨p, hp⟩ := (hval lo).1 (hn.2.1 (Finset.mem_insert_self _ _))
    obtain ⟨q, hq⟩ :=
      (hval hi).1 (hn.2.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    rw [show φ p = φ q from hc p q] at hp
    exact h.ne (hp.symm.trans hq)

/-- The part of the left short edge in the base is its two ends, whichever shape holds the
edge. -/
theorem faceTrace_mem_iff_left {s : Faces Local.pairIndex} {l : SimplexCategoryᵒᵖ}
    {h : labelledFace (topEdge 1 2 (by decide)) ∈ s}
    (a : ((Canon.mapSpace.corep (op (DualPart.cellIndex 1 0))).obj J).obj l) :
    (faceTrace cornerBase (topEdge 1 2 (by decide)) h).Mem a ↔
      ∀ p q, (a.unop 0).toOrderHom p = (a.unop 0).toOrderHom q :=
  ⟨fun h ↦ (not_ends_subset_iff (by decide) a).1 h.2.2, fun h ↦
    have hl := CobordismLow.Local.cornerLeft.lower (labelledFace_comp_le _ a) topEdge_mem_cornerLeft
    ⟨hl, hl.1, (not_ends_subset_iff (by decide) a).2 h⟩⟩

/-- The part of the right short edge in the base is its two ends, whichever shape holds the
edge. -/
theorem faceTrace_mem_iff_right {s : Faces Local.pairIndex} {l : SimplexCategoryᵒᵖ}
    {h : labelledFace (topEdge 2 3 (by decide)) ∈ s}
    (a : ((Canon.mapSpace.corep (op (DualPart.cellIndex 1 0))).obj J).obj l) :
    (faceTrace cornerBase (topEdge 2 3 (by decide)) h).Mem a ↔
      ∀ p q, (a.unop 0).toOrderHom p = (a.unop 0).toOrderHom q :=
  ⟨fun h ↦ (not_ends_subset_iff (by decide) a).1 h.1.2, fun h ↦
    have hl := cornerRight.lower (labelledFace_comp_le _ a) topEdge_mem_cornerRight
    ⟨⟨hl.1, (not_ends_subset_iff (by decide) a).2 h⟩, hl⟩⟩

variable (Y : Local.Diagram 2) (y : NUpleSimplicialSpace.Obj Y)

/-- **Based left sides are based edges.** -/
theorem isIso_basedLeftEdge :
    IsIso (basedFaceEval Y y cornerBase_le_left _ topEdge_mem_cornerLeft) :=
  isIso_basedFaceEval Y y _ _ _ (fun _ hg ↦ mem_cornerBase_or_of_left hg)
    fun a a' e ↦ topEdge_comp_injective (by decide) a a' e

/-- **Based right sides are based edges.** -/
theorem isIso_basedRightEdge :
    IsIso (basedFaceEval Y y cornerBase_le_right _ topEdge_mem_cornerRight) :=
  isIso_basedFaceEval Y y _ _ _ (fun _ hg ↦ mem_cornerBase_or_of_right hg)
    fun a a' e ↦ topEdge_comp_injective (by decide) a a' e

end TangleGeneral.Values
