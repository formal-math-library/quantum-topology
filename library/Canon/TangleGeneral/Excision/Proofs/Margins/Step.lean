import Canon.TangleGeneral.Excision.Proofs.Margins.Slabs
import Canon.TangleGeneral.Excision.Proofs.TrimPieces
import Canon.TangleGeneral.Local.Proofs.Trimming.Margin

/-!
# The margin property of a cutting stage

When a family at one parameter, trimmed by a number, has a valid chain of cuts with slabs in a
subdiagram, so do, near this parameter, its trimmings by scales below that number, provided that
this subdiagram has the margin property for windows.  So the stage has the margin property for
windows from the next direction on, and the last stage has the margin property of trimmings.

## Main definitions

* `TangleGeneral.Excision.CutModel.HasWindowMargin Y j`: the margin property for windows from
  the direction `j` on.

## Main results

* `TangleGeneral.Excision.CutModel.HasWindowMargin.exists_nhds_isValid`,
  `HasWindowMargin.succ`: one stage.
* `TangleGeneral.Excision.CutModel.HasWindowMargin.hasMargin`: the last direction.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon.Bordism HigherBord
open CobordismLow (Cuts.CutChain Cuts.Slot Cuts.slotLo Cuts.slotHi Cuts.slotKey)
open CobordismLow.Tower (Scale trimGrid pointIntervals pointIntervals_lt_trimGrid)
open scoped Topology

noncomputable section

namespace TangleGeneral.Excision.CutModel

variable {n N : ℕ} {M : CutModel n N} {K : Fin N → ℕ} {l : ℕ}

/-- The intervals of a trimmed family are the trimmed intervals. -/
theorem intervals_trimFamily (r : Scale l) (v : (M.level K) _⦋l⦌) (i : Fin N) (y : Fin (K i + 1))
    (s : Canon.TopologicalSimplex l) :
    (intervals (L := op ⦋l⦌) (trimFamily r v) i).lo y s =
        (trimGrid r (intervals (L := op ⦋l⦌) v) i).lo y s ∧
      (intervals (L := op ⦋l⦌) (trimFamily r v) i).hi y s =
        (trimGrid r (intervals (L := op ⦋l⦌) v) i).hi y s := by
  change (M.base (M.trimMember (r.1 s) (v.1 s))).lo i y = _ ∧
    (M.base (M.trimMember (r.1 s) (v.1 s))).hi i y = _
  unfold trimMember
  rw [M.base_regrid]
  exact ⟨rfl, rfl⟩

variable (Y : Local.Sub M.diagram) (j : ℕ)

/-- The margin property for windows from the direction `j` on: when a window of a family at a
parameter, for a number above the scale, lies in `Y`, near the parameter all pieces of the trimmed
family inside spans strictly inside the window lie in `Y`. -/
def HasWindowMargin : Prop :=
  ∀ {K : Fin N → ℕ} {l : ℕ} {v : (M.level K) _⦋l⦌} {r : Scale l}
    {x : Canon.TopologicalSimplex l} {c : Scale 0}, (∀ s, r.1 x < c.1 s) →
    ∀ {d : (Fin N → SimplexCategory)ᵒᵖ}
      {ρ : (M.diagram.obj d).obj (op (SimplexCategory.mk 0))},
    IsWindowAt (L := op ⦋l⦌) v x c j ρ → Y.Mem ρ →
    ∀ lo hi : Fin N → C(Canon.TopologicalSimplex l, ℝ),
    (∀ i : Fin N, j ≤ (i : ℕ) → ∀ s, (intervals ρ i).lo 0 s < lo i x ∧
      hi i x < (intervals ρ i).hi (Fin.last _) s) →
    ∃ O ∈ 𝓝 x, ∀ {d' : (Fin N → SimplexCategory)ᵒᵖ} {L' : SimplexCategoryᵒᵖ}
      (τ : (M.diagram.obj d').obj L')
      (u : C(Canon.TopologicalSimplex L'.unop.len, Canon.TopologicalSimplex l)), range u ⊆ O →
        IsPiece (L := op ⦋l⦌) j (trimFamily r v) τ u →
        (∀ i : Fin N, j ≤ (i : ℕ) → ∀ s, lo i (u s) ≤ (intervals τ i).lo 0 s ∧
          (intervals τ i).hi (Fin.last _) s ≤ hi i (u s)) →
        Y.Mem τ

/-- The points of a piece of a trimmed family inside spans lie over the closed window. -/
theorem mem_closedWindow_of_isPiece {K' : Fin N → ℕ} {L' : SimplexCategoryᵒᵖ}
    {v : (M.level K) _⦋l⦌} {r : Scale l} {τ : (M.level K').obj L'}
    {u : C(Canon.TopologicalSimplex L'.unop.len, Canon.TopologicalSimplex l)} {j : ℕ}
    (hτ : IsPiece (L := op ⦋l⦌) j (trimFamily r v) τ u) {c₀ : ℝ} {j' : ℕ}
    {lo hi : Fin N → C(Canon.TopologicalSimplex l, ℝ)}
    (hspan : ∀ i : Fin N, j' ≤ (i : ℕ) → ∀ s, lo i (u s) ≤ (intervals τ i).lo 0 s ∧
      (intervals τ i).hi (Fin.last _) s ≤ hi i (u s))
    {s : Canon.TopologicalSimplex L'.unop.len} {e : Canon.Bordism.Ambient N}
    (he : e ∈ (M.base (τ.1 s)).part 0) (hr : r.1 (u s) ≤ c₀) :
    (e, u s) ∈ closedWindow (L := op ⦋l⦌) v r c₀ j' lo hi := by
  rw [hτ.part_eq s] at he
  obtain ⟨het, hbox⟩ := he
  rw [(isPiece_trimFamily r v).part_eq (u s)] at het
  refine ⟨het.1, fun i ↦ ?_, hr, fun i hi' ↦
    ⟨(hspan i hi' s).1.trans (hbox i).1.le, (hbox i).2.le.trans (hspan i hi' s).2⟩⟩
  exact ⟨(intervals_trimFamily r v i 0 (u s)).1.symm.le.trans (het.2 i).1.le,
    (het.2 i).2.le.trans (intervals_trimFamily r v i _ (u s)).2.le⟩

variable {Y} {i : Fin N}

/-- A piece of a trimmed family submerses onto times where the family does. -/
theorem surjectsOntoTimesFrom_of_isPiece {j : ℕ} {v : (M.level K) _⦋l⦌} {r : Scale l}
    {d' : (Fin N → SimplexCategory)ᵒᵖ} {L' : SimplexCategoryᵒᵖ} {τ : (M.diagram.obj d').obj L'}
    {u : C(Canon.TopologicalSimplex L'.unop.len, Canon.TopologicalSimplex l)}
    (hτ : IsPiece (L := op ⦋l⦌) j (trimFamily r v) τ u)
    {s : Canon.TopologicalSimplex L'.unop.len} {e : Canon.Bordism.Ambient N}
    (he : e ∈ (M.base (τ.1 s)).part 0)
    (h : SurjectsOntoTimesFrom
      (Submodule.span ℝ (tangentConeAt ℝ ((M.base (v.1 (u s))).part 0) e)) i) :
    SurjectsOntoTimesFrom
      (Submodule.span ℝ (tangentConeAt ℝ ((M.base (τ.1 s)).part 0) e)) i := by
  have hτv : IsPiece (L := op ⦋l⦌) 0 v τ u :=
    (isPiece_trimFamily r v).trans (hτ.mono (Nat.zero_le _))
  rw [hτv.part_eq s] at he ⊢
  rwa [tangentConeAt_inter_nhds ((isOpen_timesInside _ _).mem_nhds he.2)]

/-- A piece of a piece inside spans, in a span of the direction, is inside the spans with that of
the direction changed. -/
theorem update_span_of_isPiece {d' d'' : (Fin N → SimplexCategory)ᵒᵖ} {L' L'' : SimplexCategoryᵒᵖ}
    {τ : (M.diagram.obj d').obj L'} {ω : (M.diagram.obj d'').obj L''}
    {u : C(Canon.TopologicalSimplex L'.unop.len, Canon.TopologicalSimplex l)}
    {u' : C(Canon.TopologicalSimplex L''.unop.len, Canon.TopologicalSimplex L'.unop.len)}
    (hω : IsPiece i τ ω u') {lo hi : Fin N → C(Canon.TopologicalSimplex l, ℝ)}
    (hspan : ∀ i' : Fin N, (i : ℕ) + 1 ≤ (i' : ℕ) → ∀ s, lo i' (u s) ≤ (intervals τ i').lo 0 s ∧
      (intervals τ i').hi (Fin.last _) s ≤ hi i' (u s))
    {fL fH : C(Canon.TopologicalSimplex l, ℝ)}
    (hωspan : ∀ s, fL (u (u' s)) ≤ (intervals ω i).lo 0 s ∧
      (intervals ω i).hi (Fin.last _) s ≤ fH (u (u' s))) (i' : Fin N) (hi' : (i : ℕ) ≤ (i' : ℕ))
    (s : Canon.TopologicalSimplex L''.unop.len) :
    Function.update lo i fL i' (u (u' s)) ≤ (intervals ω i').lo 0 s ∧
      (intervals ω i').hi (Fin.last _) s ≤ Function.update hi i fH i' (u (u' s)) := by
  rcases eq_or_ne i' i with rfl | hne
  · rw [Function.update_self, Function.update_self]
    exact hωspan s
  · rw [Function.update_of_ne hne, Function.update_of_ne hne]
    have hle : (i : ℕ) + 1 ≤ (i' : ℕ) := lt_of_le_of_ne hi' fun e ↦ hne (Fin.ext e.symm)
    exact ⟨(hspan i' hle _).1.trans (hω.span i' s).1,
      (hω.span i' s).2.trans (hspan i' hle _).2⟩

/-- **Margins of one slab.** Between neighbouring slots of a chain finer than a valid one on a
window, pieces of the trimmed family inside spans which end there and strictly inside the window
in the other directions lie in `Y` near the parameter. -/
theorem HasWindowMargin.exists_nhds_slab (hY : HasWindowMargin Y i) {v : (M.level K) _⦋l⦌}
    {r : Scale l} {x : Canon.TopologicalSimplex l} {c : Scale 0} (hc : ∀ s, r.1 x < c.1 s)
    {d : (Fin N → SimplexCategory)ᵒᵖ} {ρ : (M.diagram.obj d).obj (op (SimplexCategory.mk 0))}
    (hw : IsWindowAt (L := op ⦋l⦌) v x c ((i : ℕ) + 1) ρ) {S T : Cuts.CutChain}
    (hS : CobordismLow.Cuts.IsValid (IsRegular ρ i) (slabCondition Y i ρ) (intervals ρ i) S)
    {lo hi : Fin N → C(Canon.TopologicalSimplex l, ℝ)}
    (hlohi : ∀ i' : Fin N, (i : ℕ) + 1 ≤ (i' : ℕ) → ∀ s, (intervals ρ i').lo 0 s < lo i' x ∧
      hi i' x < (intervals ρ i').hi (Fin.last _) s)
    {I' : IntervalFamily (K i) 0} {pt : Canon.TopologicalSimplex 0}
    (hT : CobordismLow.Cuts.IsPlacedChain I' T)
    (hlo : ∀ y, (pointIntervals (intervals (L := op ⦋l⦌) v) x c i).lo y pt < I'.lo y pt)
    (hhi : ∀ y, I'.hi y pt < (pointIntervals (intervals (L := op ⦋l⦌) v) x c i).hi y pt)
    (hST : ∀ c' ∈ S.cuts, ∃ q ∈ T.cuts, c'.1 < q.1 ∧ q.2 < c'.2) {a b : Cuts.Slot I' T}
    (hb : ∀ q : ↥(CobordismLow.Cuts.insideCuts I' T), ¬(Cuts.slotKey a <
      Cuts.slotKey (Sum.inr q : Cuts.Slot I' T) ∧
        Cuts.slotKey (Sum.inr q : Cuts.Slot I' T) < Cuts.slotKey b))
    {fLo fHi : C(Canon.TopologicalSimplex l, ℝ)} (hfLo : Cuts.slotLo a pt = fLo x)
    (hfHi : Cuts.slotHi b pt = fHi x) :
    ∃ O ∈ 𝓝 x, ∀ {d' : (Fin N → SimplexCategory)ᵒᵖ} {L' : SimplexCategoryᵒᵖ}
      (τ : (M.diagram.obj d').obj L')
      (u : C(Canon.TopologicalSimplex L'.unop.len, Canon.TopologicalSimplex l)), range u ⊆ O →
        IsPiece (L := op ⦋l⦌) i (trimFamily r v) τ u →
        (∀ i' : Fin N, (i : ℕ) ≤ (i' : ℕ) → ∀ s,
          Function.update lo i fLo i' (u s) ≤ (intervals τ i').lo 0 s ∧
            (intervals τ i').hi (Fin.last _) s ≤ Function.update hi i fHi i' (u s)) →
        Y.Mem τ := by
  classical
  obtain ⟨d₁, ρ₁, hρ₁, hw₁, hspan₁, hbox₁⟩ := hw.exists_slab_of_refines (i := i) hS hT hlo hhi
    hST hb
  refine hY hc hw₁ hρ₁ (Function.update lo i fLo) (Function.update hi i fHi) fun i' hi' s ↦ ?_
  obtain rfl := CobordismLow.Tower.point_eq s pt
  rcases eq_or_ne i' i with rfl | hne
  · rw [Function.update_self, Function.update_self, ← hfLo, ← hfHi]
    exact hspan₁
  · rw [(hbox₁ i' hne _).1, (hbox₁ i' hne _).2, Function.update_of_ne hne,
      Function.update_of_ne hne]
    exact hlohi i' (lt_of_le_of_ne hi' fun e ↦ hne (Fin.ext e.symm)) _

/-- **Margins of one window.** A window of a family at a parameter, for a number above the scale,
with a valid chain whose slabs are in `Y` gives a neighbourhood over which all pieces of the
trimmed family inside spans strictly inside the window have such a chain. -/
theorem HasWindowMargin.exists_nhds_isValid (hY : HasWindowMargin Y i) {v : (M.level K) _⦋l⦌}
    {r : Scale l} {x : Canon.TopologicalSimplex l} {c : Scale 0} (hc : ∀ s, r.1 x < c.1 s)
    {d : (Fin N → SimplexCategory)ᵒᵖ} {ρ : (M.diagram.obj d).obj (op (SimplexCategory.mk 0))}
    (hw : IsWindowAt (L := op ⦋l⦌) v x c ((i : ℕ) + 1) ρ) {S : Cuts.CutChain}
    (hS : CobordismLow.Cuts.IsValid (IsRegular ρ i) (slabCondition Y i ρ) (intervals ρ i) S)
    (lo hi : Fin N → C(Canon.TopologicalSimplex l, ℝ))
    (hlohi : ∀ i' : Fin N, (i : ℕ) + 1 ≤ (i' : ℕ) → ∀ s, (intervals ρ i').lo 0 s < lo i' x ∧
      hi i' x < (intervals ρ i').hi (Fin.last _) s) :
    ∃ O ∈ 𝓝 x, ∃ T : Cuts.CutChain, ∀ {d' : (Fin N → SimplexCategory)ᵒᵖ} {L' : SimplexCategoryᵒᵖ}
      (τ : (M.diagram.obj d').obj L')
      (u : C(Canon.TopologicalSimplex L'.unop.len, Canon.TopologicalSimplex l)), range u ⊆ O →
        IsPiece (L := op ⦋l⦌) ((i : ℕ) + 1) (trimFamily r v) τ u →
        (∀ i' : Fin N, (i : ℕ) + 1 ≤ (i' : ℕ) → ∀ s, lo i' (u s) ≤ (intervals τ i').lo 0 s ∧
          (intervals τ i').hi (Fin.last _) s ≤ hi i' (u s)) →
        CobordismLow.Cuts.IsValid (IsRegular τ i) (slabCondition Y i τ) (intervals τ i) T := by
  classical
  let pt : Canon.TopologicalSimplex 0 := stdSimplex.vertex 0
  have hr : r.1 x < 1 := (hc pt).trans_le (c.2 pt).2
  let c₀ : ℝ := (r.1 x + 1) / 2
  have hrc : r.1 x < c₀ := by simp only [c₀]; linarith
  -- the chain of the window and a strictly placed one inside it
  obtain ⟨θ, hθ⟩ := hw.exists_isPullback i (Nat.lt_succ_self _)
  let Iv : IntervalGrid K l := intervals (L := op ⦋l⦌) v
  let I := pointIntervals Iv x c i
  let I' := pointIntervals Iv x (Scale.const 0 (r.1 x) (r.2 x)) i
  have hSI : CobordismLow.Cuts.IsPlacedChain I S := fun q hq ↦ hθ.isPlaced (hS.placed q hq)
  have hin : ∀ y, I.lo y pt < I'.lo y pt ∧ I'.hi y pt < I.hi y pt :=
    fun y ↦ pointIntervals_lt_trimGrid (a := ⦋l⦌) hc Iv i y pt
  obtain ⟨T, hTS, hST, hT⟩ := CobordismLow.Cuts.exists_strict_refinement hSI (fun y ↦ (hin y).1)
    (fun y ↦ (hin y).2)
    fun y y' ↦ CobordismLow.Tower.pointIntervals_hi_lt_hi (a := ⦋l⦌) Iv _ i y y' pt hr
  have hTI' : CobordismLow.Cuts.IsPlacedChain I' T :=
    (CobordismLow.Tower.isPlacedChain_of_strict (J := I') hT
      fun q _ y s ↦ by rw [CobordismLow.Tower.point_eq s pt]; exact ⟨id, id⟩).1
  -- strict positions and regularity persist
  let It := trimGrid r Iv i
  have hnear := CobordismLow.Tower.eventually_strictPositions (a := ⦋l⦌) (r := r) (x := x) Iv i
    T.cuts
  let Z := closedWindow (L := op ⦋l⦌) v r c₀ ((i : ℕ) + 1) lo hi
  have hreg := hw.eventually_regular (L := op ⦋l⦌) hc (c₀ := c₀) (by linarith [(r.2 x).1])
    (by simp only [c₀]; linarith) hlohi i (T := T.cuts) hS.regular hTS
  -- the slabs
  let fLo : Cuts.Slot I' T → C(Canon.TopologicalSimplex l, ℝ) :=
    Sum.elim (fun y ↦ ⟨It.lo y, It.continuous_lo y⟩) fun q ↦ ContinuousMap.const _ (q.1.1 : ℝ)
  let fHi : Cuts.Slot I' T → C(Canon.TopologicalSimplex l, ℝ) :=
    Sum.elim (fun y ↦ ⟨It.hi y, It.continuous_hi y⟩) fun q ↦ ContinuousMap.const _ (q.1.2 : ℝ)
  have hfx : ∀ e : Cuts.Slot I' T,
      Cuts.slotLo e pt = fLo e x ∧ Cuts.slotHi e pt = fHi e x := by
    rintro (y | q) <;> exact ⟨rfl, rfl⟩
  have hslab : ∀ a b : Cuts.Slot I' T, ∃ O ∈ 𝓝 x, Cuts.slotKey a ≤ Cuts.slotKey b →
      (∀ q : ↥(CobordismLow.Cuts.insideCuts I' T), ¬(Cuts.slotKey a <
        Cuts.slotKey (Sum.inr q : Cuts.Slot I' T) ∧
          Cuts.slotKey (Sum.inr q : Cuts.Slot I' T) < Cuts.slotKey b)) →
      ∀ {d' : (Fin N → SimplexCategory)ᵒᵖ} {L' : SimplexCategoryᵒᵖ}
        (τ : (M.diagram.obj d').obj L')
        (u : C(Canon.TopologicalSimplex L'.unop.len, Canon.TopologicalSimplex l)), range u ⊆ O →
        IsPiece (L := op ⦋l⦌) i (trimFamily r v) τ u →
        (∀ i' : Fin N, (i : ℕ) ≤ (i' : ℕ) → ∀ s,
          Function.update lo i (fLo a) i' (u s) ≤ (intervals τ i').lo 0 s ∧
            (intervals τ i').hi (Fin.last _) s ≤ Function.update hi i (fHi b) i' (u s)) →
        Y.Mem τ := by
    intro a b
    by_cases hb : Cuts.slotKey a ≤ Cuts.slotKey b ∧ ∀ q : ↥(CobordismLow.Cuts.insideCuts I' T),
      ¬(Cuts.slotKey a < Cuts.slotKey (Sum.inr q : Cuts.Slot I' T) ∧
        Cuts.slotKey (Sum.inr q : Cuts.Slot I' T) < Cuts.slotKey b)
    swap
    · exact ⟨univ, univ_mem, fun h₁ h₂ ↦ absurd ⟨h₁, h₂⟩ hb⟩
    obtain ⟨O, hO, h⟩ := hY.exists_nhds_slab hc hw hS hlohi hTI' (fun y ↦ (hin y).1)
      (fun y ↦ (hin y).2) hST hb.2 (hfx a).1 (hfx b).2
    exact ⟨O, hO, fun _ _ ↦ h⟩
  choose O hO hOY using hslab
  refine ⟨{s | r.1 s < c₀} ∩ ({s | ∀ q ∈ T.cuts, ∀ y,
      (CobordismLow.Cuts.IsStrictlyBefore I' q y pt →
          CobordismLow.Cuts.IsStrictlyBefore It q y s) ∧
        (CobordismLow.Cuts.IsStrictlyAfter I' q y pt →
          CobordismLow.Cuts.IsStrictlyAfter It q y s)} ∩
      ({s | ∀ z ∈ Z, z.2 = s → ∀ q ∈ T.cuts, z.1.2 i ∈ Icc (q.1 : ℝ) q.2 →
        SurjectsOntoTimesFrom
          (Submodule.span ℝ (tangentConeAt ℝ ((M.base (v.1 z.2)).part 0) z.1)) i} ∩
        ⋂ e, ⋂ e', O e e')),
    inter_mem ((isOpen_lt r.1.continuous continuous_const).mem_nhds hrc) (inter_mem hnear
      (inter_mem hreg (Filter.iInter_mem.2 fun e ↦ Filter.iInter_mem.2 (hO e)))),
    T, fun {d' L'} τ u hu hτ hspan ↦ ?_⟩
  have hus : ∀ s, r.1 (u s) < c₀ ∧ _ := fun s ↦ hu ⟨s, rfl⟩
  obtain ⟨θ', hθ'⟩ := hτ.pullback i (Nat.lt_succ_self _)
  let J := CobordismLow.DimensionOne.pullGrid u (trimGrid r Iv) i
  have hJτ : CobordismLow.Cuts.IsPullback J (intervals τ i) id θ' := fun y s ↦
    ⟨(hθ' y s).1.trans (intervals_trimFamily r v i (θ' y) (u s)).1,
      (hθ' y s).2.trans (intervals_trimFamily r v i (θ' y) (u s)).2⟩
  obtain ⟨-, hTJ, hiff⟩ := CobordismLow.Tower.isPlacedChain_of_strict (J := J) hT
    fun q hq y s ↦ (hus s).2.1 q hq y
  obtain ⟨hcuts, hφ⟩ := CobordismLow.Tower.exists_slot_map_of_first_iff hiff
  let φ : Cuts.Slot J T → Cuts.Slot I' T := Sum.map id fun q ↦ ⟨q.1, hcuts ▸ q.2⟩
  refine ⟨fun q hq ↦ hJτ.isPlaced (hTJ q hq), fun q hq s e he heq ↦ ?_,
    hJτ.isFine (P := slabCondition Y i τ) (fun _ _ h ↦ h) hTJ fun e e' hee' hbetween ↦ ?_⟩
  · have hmem := mem_closedWindow_of_isPiece hτ hspan he (hus s).1.le
    have hregs : ∀ z ∈ Z, z.2 = u s → ∀ q ∈ T.cuts, z.1.2 i ∈ Icc (q.1 : ℝ) q.2 →
        SurjectsOntoTimesFrom
          (Submodule.span ℝ (tangentConeAt ℝ ((M.base (v.1 z.2)).part 0) z.1)) i :=
      (hus s).2.2.1
    exact surjectsOntoTimesFrom_of_isPiece hτ he (hregs (e, u s) hmem rfl q hq heq)
  · intro d'' L'' ω u'' hω hωspan
    have hfe : ∀ f : Cuts.Slot J T, ∀ s,
        Cuts.slotLo f s = fLo (φ f) (u s) ∧ Cuts.slotHi f s = fHi (φ f) (u s) := by
      rintro (y | q) s <;> exact ⟨rfl, rfl⟩
    refine hOY (φ e) (φ e') (by rw [hφ, hφ]; exact hee') (fun q hq ↦ ?_) ω (u.comp u'') ?_
      ((hτ.mono (Nat.le_succ _)).trans hω)
      (update_span_of_isPiece hω hspan fun s ↦
        ⟨le_of_eq_of_le (hfe e (u'' s)).1.symm (hωspan s).1,
          le_of_le_of_eq (hωspan s).2 (hfe e' (u'' s)).2⟩)
    · rw [hφ e, hφ e'] at hq
      have hmem : q.1 ∈ CobordismLow.Cuts.insideCuts J T := by rw [hcuts]; exact q.2
      refine hbetween ⟨q.1, hmem⟩ ?_
      rw [← hφ (Sum.inr ⟨q.1, hmem⟩)]
      exact hq
    · rintro _ ⟨s, rfl⟩
      exact mem_iInter.1 (mem_iInter.1 (hus (u'' s)).2.2.2 _) _

/-- **Margins of one stage.** A subdiagram whose members over points have chains with slabs in `Y`
and which contains every family with such a chain has the margin property for windows from the
next direction on. -/
theorem HasWindowMargin.succ (hY : HasWindowMargin Y i) {Y' : Local.Sub M.diagram}
    (hout : ∀ {d : (Fin N → SimplexCategory)ᵒᵖ}
      {ρ : (M.diagram.obj d).obj (op (SimplexCategory.mk 0))}, Y'.Mem ρ → ∃ S : Cuts.CutChain,
        CobordismLow.Cuts.IsValid (IsRegular ρ i) (slabCondition Y i ρ) (intervals ρ i) S)
    (hmem : ∀ {d : (Fin N → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
      {τ : (M.diagram.obj d).obj L} {T : Cuts.CutChain},
      CobordismLow.Cuts.IsValid (IsRegular τ i) (slabCondition Y i τ) (intervals τ i) T →
        Y'.Mem τ) :
    HasWindowMargin Y' ((i : ℕ) + 1) := by
  intro K l v r x c hc d ρ hw hρ lo hi hlohi
  obtain ⟨S, hS⟩ := hout hρ
  obtain ⟨O, hO, T, h⟩ := hY.exists_nhds_isValid hc hw hS lo hi hlohi
  exact ⟨O, hO, fun τ u hu hτ hspan ↦ hmem (h τ u hu hτ hspan)⟩

/-- **Margins.** The margin property for windows beyond the last direction is the margin property
of trimmings. -/
theorem HasWindowMargin.hasMargin (hY : HasWindowMargin Y N) : (trimming M).HasMargin Y := by
  intro d l y r s c hc hy hrs
  have hw : IsWindowAt (L := op ⦋l⦌) y s (Scale.const 0 c hc) N
      (trimFamily (Scale.const 0 c hc) ((M.pullbacks _).pull
        (ContinuousMap.const (Canon.TopologicalSimplex 0) s) y)) := by
    refine ⟨fun p ↦ ?_, fun i _ ↦ ⟨OrderHom.id, fun t p ↦ ?_⟩⟩
    · change M.trimMember c (y.1 s) = M.regrid (M.base (M.trimMember c (y.1 s))).lo
        (M.base (M.trimMember c (y.1 s))).hi (y.1 s)
      unfold trimMember
      rw [M.base_regrid]
      rfl
    · have h := intervals_trimFamily (Scale.const 0 c hc)
        ((M.pullbacks _).pull (ContinuousMap.const (Canon.TopologicalSimplex 0) s) y) i t p
      exact ⟨h.1.symm, h.2.symm⟩
  obtain ⟨O, hO, h⟩ := hY (r := r) (fun _ ↦ hrs) hw hy
    (fun _ ↦ 0) (fun _ ↦ 0) fun i hi ↦ absurd hi (not_le.2 i.2)
  obtain ⟨O', hsub, hopen, hmem⟩ := mem_nhds_iff.1 hO
  exact ⟨O', hopen, hmem, fun {l'} u hu ↦ h _ u (hu.trans hsub)
    (isPiece_pull N _ u) fun i hi ↦ absurd hi (not_le.2 i.2)⟩

end TangleGeneral.Excision.CutModel
