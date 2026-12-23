import Canon.Other.Proofs.Lemmas.Skein.Encircling.Loop
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.BandReduction.GraphStraightening
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.BandReduction.StateTangles

/-!
# A loop round a row as a sum over states with turns

A loop round a row whose last strand is the axis is the axis winding round the others in the two
senses, each winding is a zigzag, and the zigzag is the sum of the states of its crossings. The
state without a turn is isotopic to the row; together the two of them give the value of the loop,
so the rest is a combination of states with a turn.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Skein.Encircling

open LineKink (Space)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {o : ManifoldOrientation I M} {φ : Space → M}
  {C : Set (TangentBundle I M)} {L L₀ : FramedLink I M} {R : Type*} [CommRing R] {k : ℕ} {δ : ℝ}
  {x : Fin (k + 1) → ℝ}

/-- The state of the zigzag that has no turn. -/
def straightState (k : ℕ) (up : Bool) : Finset (Fin (k + 1) × Bool) :=
  if up then Finset.univ else ∅

lemma forall_isGraphState_iff {up : Bool} {t : Finset (Fin (k + 1) × Bool)} :
    (∀ p, IsGraphState up t p) ↔ t = straightState k up := by
  cases up <;> simp [IsGraphState, straightState, Finset.eq_univ_iff_forall,
    Finset.eq_empty_iff_forall_notMem]

/-- The states with a turn of the two zigzags. -/
abbrev TurnState (k : ℕ) : Type :=
  {z : Bool × Finset (Fin (k + 1) × Bool) // z.2 ≠ straightState k z.1}

/-- The factor of the winding in each sense. -/
def windingCoef (A : Rˣ) (up : Bool) : R :=
  if up then (A : R) * -(A : R) ^ 3 else ((A⁻¹ : Rˣ) : R) * -((A⁻¹ : Rˣ) : R) ^ 3

/-- The coefficient of a state of a zigzag. -/
def stateCoef (A : Rˣ) (up : Bool) (t : Finset (Fin (k + 1) × Bool)) : R :=
  windingCoef A up *
    ((A ^ (2 * (t.card : ℤ) - (Finset.univ : Finset (Fin (k + 1) × Bool)).card) : Rˣ) : R)

lemma sum_stateCoef_straight (A : Rˣ) (k : ℕ) :
    ∑ up, stateCoef A up (straightState k up) = loopEigen A (k + 2) := by
  simp only [Fintype.univ_bool, Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true,
    Finset.sum_insert, Finset.sum_singleton, stateCoef, straightState, windingCoef, if_true,
    Bool.false_eq_true, if_false, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, Finset.card_empty, loopEigen]
  rw [show 2 * (((k + 1) * 2 : ℕ) : ℤ) - (((k + 1) * 2 : ℕ) : ℤ) = (((k + 1) * 2 : ℕ) : ℤ) by ring,
    show 2 * ((0 : ℕ) : ℤ) - (((k + 1) * 2 : ℕ) : ℤ) = -(((k + 1) * 2 : ℕ) : ℤ) by simp,
    zpow_natCast, Units.val_pow_eq_pow_val, ← inv_zpow', zpow_natCast, Units.val_pow_eq_pow_val]
  ring

lemma image_snoc_zero : Finset.univ.image (Fin.snoc x 0 : Fin (k + 2) → ℝ) =
    insert 0 (Finset.univ.image x) := by
  ext u
  simp [Fin.exists_fin_succ', or_comm, eq_comm]

namespace IsRow

variable (hx : IsRow δ x)
include hx

lemma planarLift_straightState (up : Bool) :
    planarLift (statePlane up δ x (straightState k up)) =
      planarLift {P | ∃ l, P.1 = rowAt δ x P.2 l} := by
  congr 1
  ext P
  exact hx.mem_statePlane_iff fun p _ => forall_isGraphState_iff.2 rfl p

/-- The zigzag's state without a turn is the row. -/
lemma isIsotopic_straightState (hφ : IsPositiveEmbedding o φ) (up : Bool) {W : FramedLink I M}
    (h₀ : HoldsInBox φ C (lineSet (insert 0 (Finset.univ.image x))) L₀)
    (hW : HoldsInBox φ C (planarLift (statePlane up δ x (straightState k up))) W) :
    W.IsIsotopic L₀ := by
  rw [hx.planarLift_straightState] at hW
  obtain ⟨W', hiso, hW'⟩ := hW.exists_isIsotopic_straight hφ (x := Fin.snoc x 0)
    (fun l => contDiff_rowAt δ x l) (fun l y hy => hx.rowAt_outer (by linarith) l)
    (fun y => hx.strictMono_rowGraph _) fun l y => by
      have hmem : ((rowAt δ x y l, y) : ℝ × ℝ) ∈ statePlane up δ x (straightState k up) :=
        (hx.mem_statePlane_iff fun p _ => forall_isGraphState_iff.2 rfl p).2 ⟨l, rfl⟩
      linarith [hx.abs_fst_of_mem_statePlane hmem]
  rw [image_snoc_zero] at hW'
  exact hiso.trans _ _ _ (hW'.isIsotopic h₀ rfl)

/-- A link with one winding is the sum over the states of its zigzag. -/
lemma exists_winding_states (hφ : IsPositiveEmbedding o φ) (A : Rˣ) (up : Bool)
    (h₀ : HoldsInBox φ C (lineSet (insert 0 (Finset.univ.image x))) L₀) {W : FramedLink I M}
    (hW : HoldsInBox φ C (graphSet (excursion (boolSign up) (-1 / 16) 4) ∪
      lineSet (Finset.univ.image x)) W) :
    ∃ L' : Finset (Fin (k + 1) × Bool) → FramedLink I M,
      (∀ t, HoldsInBox φ C (planarLift (statePlane up δ x t)) (L' t)) ∧
      windingCoef A up • SkeinModule.mk o R A W =
        ∑ t, stateCoef A up t • SkeinModule.mk o R A (L' t) := by
  obtain ⟨W', hiso, hW'⟩ := hx.exists_isIsotopic_zigSet up hφ
    (lineSet_insert_zero (Finset.univ.image x) ▸ h₀) hW
  obtain ⟨L', hL', hsum⟩ := exists_crossingSum (R := R) hφ A
    (hx.isPositiveEmbedding_zigChart up) (hx.image_zigChart_subset up) (hx.disjoint_zigChart up)
    (hx.chartPush_crossingModel up) hW' Finset.univ
  refine ⟨L', fun t => hx.stateSet_eq_planarLift up t ▸ hL' t (Finset.subset_univ t), ?_⟩
  rw [SkeinModule.mk_eq_mk_of_isIsotopic hiso, hsum, Finset.powerset_univ, Finset.smul_sum]
  exact Finset.sum_congr rfl fun t _ => smul_smul _ _ _

/-- **The loop as states with turns.** A loop round a row whose last strand is the axis is its
value times the row plus a combination of the states with a turn of the two zigzags. -/
theorem exists_loop_states (hφ : IsPositiveEmbedding o φ) (A : Rˣ)
    (h : HoldsInBox φ C (loopedRow (Fin.snoc x 0 : Fin (k + 2) → ℝ) {0}) L)
    (h₀ : HoldsInBox φ C (loopedRow (Fin.snoc x 0 : Fin (k + 2) → ℝ) ∅) L₀) :
    ∃ L' : TurnState k → FramedLink I M,
      (∀ z : TurnState k, HoldsInBox φ C (planarLift (statePlane z.1.1 δ x z.1.2)) (L' z)) ∧
      SkeinModule.mk o R A L - loopEigen A (k + 2) • SkeinModule.mk o R A L₀ =
        ∑ z : TurnState k, stateCoef A z.1.1 z.1.2 • SkeinModule.mk o R A (L' z) := by
  classical
  simp only [loopedRow, Finset.mem_singleton, iUnion_iUnion_eq_left, Finset.notMem_empty,
    iUnion_of_empty, iUnion_empty, union_empty, meridianAt_zero, image_snoc_zero] at h h₀
  set X := Finset.univ.image x
  have hX : ∀ u ∈ X, u ∈ Ioo (-(1 / 2) : ℝ) 0 := fun u hu => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hu
    exact ⟨by linarith [(hx.mem j).1], (hx.mem j).2⟩
  have hS := isStrand_of_holds hφ (fun u hu => (hX u hu).2) h₀
  have hwind : ∀ up, ∃ W, HoldsInBox φ C
      (graphSet (excursion (boolSign up) (-1 / 16) 4) ∪ lineSet X) W := fun up => by
    obtain ⟨W, hW⟩ := hS.exists_holds_path (hx.isWinding_excursion up).isPath isFrame_vertical
      (fun _ => by simp) (by simpa using (hx.isWinding_excursion up).notMem)
    exact ⟨W, by rwa [framedGraph_vertical] at hW⟩
  choose W hW using hwind
  choose L' hL' hsum using fun up => hx.exists_winding_states (R := R) hφ A up h₀ (hW up)
  refine ⟨fun z => L' z.1.1 z.1.2, fun z => hL' _ _, ?_⟩
  have henc : SkeinModule.mk o R A L =
      ∑ z : Bool × Finset (Fin (k + 1) × Bool),
        stateCoef A z.1 z.2 • SkeinModule.mk o R A (L' z.1 z.2) := by
    rw [mk_encircled_eq hφ A hX h h₀
      (by simpa [boolSign] using hx.isWinding_excursion true)
      (by simpa [boolSign] using hx.isWinding_excursion false)
      (by simpa [boolSign] using hW true) (by simpa [boolSign] using hW false),
      Fintype.sum_prod_type, Fintype.sum_bool, ← hsum true, ← hsum false]
    rfl
  have hrow : ∑ up, stateCoef A up (straightState k up) •
      SkeinModule.mk o R A (L' up (straightState k up)) =
        loopEigen A (k + 2) • SkeinModule.mk o R A L₀ := by
    rw [← sum_stateCoef_straight, Finset.sum_smul]
    refine Finset.sum_congr rfl fun up _ => ?_
    rw [SkeinModule.mk_eq_mk_of_isIsotopic (hx.isIsotopic_straightState hφ up h₀ (hL' _ _))]
  rw [henc, ← hrow, sub_eq_iff_eq_add,
    ← Fintype.sum_subtype_add_sum_subtype (fun z : Bool × Finset (Fin (k + 1) × Bool) =>
      z.2 ≠ straightState k z.1) fun z => stateCoef A z.1 z.2 • SkeinModule.mk o R A (L' z.1 z.2)]
  congr 1
  refine (Fintype.sum_equiv
    (Equiv.ofBijective
      (fun up : Bool => (⟨(up, straightState k up), fun hne => hne rfl⟩ :
        {z : Bool × Finset (Fin (k + 1) × Bool) // ¬z.2 ≠ straightState k z.1}))
      ⟨fun a b e => congrArg (fun z => z.1.1) e, fun z => ⟨z.1.1, Subtype.ext
        (Prod.ext rfl (not_not.1 z.2).symm)⟩⟩) _ _ fun up => rfl).symm

end IsRow

end Canon.Skein.Encircling

end
