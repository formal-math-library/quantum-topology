import Canon.CobordismLow.Structured.Proofs.Tower.Margin
import Canon.TangleGeneral.Excision.Proofs.Margins.Regularity
import Canon.TangleGeneral.Excision.Proofs.Pieces

/-!
# Windows of a family of a cut model at one parameter

A family over a point is a window of a trimmed family at a parameter below a direction when it is
the member at this parameter cut to its own box and the trimmed intervals of the directions below
are intervals of it.  The closed windows of a family with boxes given by continuous functions are
compact, and cuts inside regular cuts of a window stay regular along them.

## Main definitions

* `TangleGeneral.Excision.CutModel.IsWindowAt`, `CutModel.closedWindow`.

## Main results

* `TangleGeneral.Excision.CutModel.isCompact_closedWindow`.
* `TangleGeneral.Excision.CutModel.IsWindowAt.eventually_regular`.
-/

open CategoryTheory Opposite Set Filter Canon.Bordism HigherBord
open CobordismLow.Tower (Scale trimGrid pointIntervals closedTimeBox pointIntervals_lt_trimGrid)
open scoped Topology

noncomputable section

namespace TangleGeneral.Excision.CutModel

variable {n N : ℕ} {M : CutModel n N} {K K' : Fin N → ℕ} {L : SimplexCategoryᵒᵖ}

/-- A window below a direction of a family trimmed at a parameter: the member at the parameter cut
to the box, with the trimmed intervals of the directions below among the intervals. -/
structure IsWindowAt (v : (M.level K).obj L) (x : Canon.TopologicalSimplex L.unop.len) (c : Scale 0)
    (j : ℕ) (ρ : (M.level K').obj (op (SimplexCategory.mk 0))) : Prop where
  eq_regrid : ∀ s, ρ.1 s = M.regrid (M.base (ρ.1 s)).lo (M.base (ρ.1 s)).hi (v.1 x)
  exists_isPullback : ∀ i : Fin N, (i : ℕ) < j → ∃ θ, CobordismLow.Cuts.IsPullback
    (intervals ρ i) (pointIntervals (intervals v) x c i) id θ

namespace IsWindowAt

variable {v : (M.level K).obj L} {x : Canon.TopologicalSimplex L.unop.len} {c : Scale 0} {j : ℕ}
  {ρ : (M.level K').obj (op (SimplexCategory.mk 0))}

/-- The points of a window are those of the member inside its box. -/
theorem part_eq (hw : IsWindowAt v x c j ρ)
    (s : Canon.TopologicalSimplex (op (SimplexCategory.mk 0)).unop.len) :
    (M.base (ρ.1 s)).part 0 =
      (M.base (v.1 x)).part 0 ∩ timesInside (M.base (ρ.1 s)).lo (M.base (ρ.1 s)).hi := by
  have h := congrArg M.base (hw.eq_regrid s)
  rw [M.base_regrid] at h
  exact congrArg (fun μ : FamilyMember N 1 K' ↦ μ.part 0) h

/-- The tangent spaces of a window are those of the member. -/
theorem tangentConeAt_eq (hw : IsWindowAt v x c j ρ)
    {s : Canon.TopologicalSimplex (op (SimplexCategory.mk 0)).unop.len}
    {e : Canon.Bordism.Ambient N} (he : e ∈ (M.base (ρ.1 s)).part 0) :
    tangentConeAt ℝ ((M.base (ρ.1 s)).part 0) e =
      tangentConeAt ℝ ((M.base (v.1 x)).part 0) e := by
  rw [hw.part_eq] at he ⊢
  exact tangentConeAt_inter_nhds ((isOpen_timesInside _ _).mem_nhds he.2)

end IsWindowAt

/-- The points of a family over parameters with scale at most `c₀` whose times lie in the closed
trimmed box and, in the directions from `j` on, between the given functions. -/
def closedWindow (v : (M.level K).obj L) (r : Scale L.unop.len) (c₀ : ℝ) (j : ℕ)
    (lo hi : Fin N → C(Canon.TopologicalSimplex L.unop.len, ℝ)) :
    Set (Canon.Bordism.Ambient N × Canon.TopologicalSimplex L.unop.len) :=
  {p | p.1 ∈ (M.base (v.1 p.2)).part 0 ∧
    paramTime p ∈ closedTimeBox (trimGrid r (intervals v)) ∧ r.1 p.2 ≤ c₀ ∧
    ∀ i : Fin N, j ≤ (i : ℕ) → lo i p.2 ≤ p.1.2 i ∧ p.1.2 i ≤ hi i p.2}

/-- A closed window is compact when the bound on the scale is below one. -/
theorem isCompact_closedWindow (v : (M.level K).obj L) (r : Scale L.unop.len) {c₀ : ℝ}
    (hc₀ : 0 < c₀) (hc₁ : c₀ < 1) (j : ℕ)
    (lo hi : Fin N → C(Canon.TopologicalSimplex L.unop.len, ℝ)) :
    IsCompact (closedWindow v r c₀ j lo hi) := by
  let r' : Scale L.unop.len :=
    ⟨⟨fun s ↦ min (r.1 s) c₀, r.1.continuous.min continuous_const⟩,
      fun s ↦ ⟨lt_min (r.2 s).1 hc₀, (min_le_left _ _).trans (r.2 s).2⟩⟩
  let C : Set ((Fin N → ℝ) × Canon.TopologicalSimplex L.unop.len) :=
    closedTimeBox (trimGrid r' (intervals v)) ∩ ({q | r.1 q.2 ≤ c₀} ∩
      ⋂ i : Fin N, ⋂ (_ : j ≤ (i : ℕ)), {q | lo i q.2 ≤ q.1 i ∧ q.1 i ≤ hi i q.2})
  have hC : IsCompact C := (CobordismLow.Tower.isCompact_closedTimeBox _).inter_right
    ((isClosed_le (r.1.continuous.comp continuous_snd) continuous_const).inter
      (isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
        (isClosed_le ((lo i).continuous.comp continuous_snd)
          ((continuous_apply i).comp continuous_fst)).inter
        (isClosed_le ((continuous_apply i).comp continuous_fst)
          ((hi i).continuous.comp continuous_snd))))
  have hbox : C ⊆ IntervalGrid.box (intervals v) := fun q hq ↦
    CobordismLow.Tower.closedTimeBox_trimGrid_subset_box r'
      (fun s ↦ (min_le_right _ _).trans_lt hc₁) _ hq.1
  have hsame : ∀ q : (Fin N → ℝ) × Canon.TopologicalSimplex L.unop.len, r.1 q.2 ≤ c₀ →
      (q ∈ closedTimeBox (trimGrid r (intervals v)) ↔
        q ∈ closedTimeBox (trimGrid r' (intervals v))) := fun q hq ↦ by
    have e : r'.1 q.2 = r.1 q.2 := min_eq_left hq
    simp only [closedTimeBox, trimGrid, CobordismLow.Tower.trimIntervals, mem_ofPred_eq, e]
  obtain ⟨F, hF⟩ := M.isMemberFamily v.2
  obtain ⟨D, hD⟩ := F.isFamily 0
  have hbox' : C ⊆ F.grid.box := fun q hq i ↦ by
    have h : q.1 i ∈ Ioo ((M.base (v.1 q.2)).lo i 0) ((M.base (v.1 q.2)).hi i (Fin.last _)) :=
      hbox hq i
    rw [← congrFun hF q.2] at h
    exact h
  have he : closedWindow v r c₀ j lo hi = F.part 0 ∩ paramTime ⁻¹' C := by
    ext p
    have hp : p.1 ∈ (M.base (v.1 p.2)).part 0 ↔ p ∈ F.part 0 := by rw [← congrFun hF p.2]; rfl
    simp only [closedWindow, C, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_iInter]
    exact ⟨fun ⟨h, h', hr, hw⟩ ↦ ⟨hp.1 h, (hsame _ hr).1 h', hr, hw⟩,
      fun ⟨h, h', hr, hw⟩ ↦ ⟨hp.2 h, (hsame _ hr).2 h', hr, hw⟩⟩
  rw [he]
  exact hD.proper hC hbox'

variable {v : (M.level K).obj L} {r : Scale L.unop.len}
  {x : Canon.TopologicalSimplex L.unop.len} {c : Scale 0} {j : ℕ}
  {ρ : (M.level K').obj (op (SimplexCategory.mk 0))}
  {lo hi : Fin N → C(Canon.TopologicalSimplex L.unop.len, ℝ)}

/-- Over the parameter a closed window for a smaller scale lies in the window. -/
theorem IsWindowAt.mem_part_of_mem_closedWindow (hw : IsWindowAt v x c j ρ)
    (hc : ∀ s, r.1 x < c.1 s) {c₀ : ℝ}
    (hlohi : ∀ i : Fin N, j ≤ (i : ℕ) → ∀ s, (intervals ρ i).lo 0 s < lo i x ∧
      hi i x < (intervals ρ i).hi (Fin.last _) s)
    {p : Canon.Bordism.Ambient N × Canon.TopologicalSimplex L.unop.len}
    (hp : p ∈ closedWindow v r c₀ j lo hi) (hx : p.2 = x)
    (s : Canon.TopologicalSimplex (op (SimplexCategory.mk 0)).unop.len) :
    p.1 ∈ (M.base (ρ.1 s)).part 0 := by
  obtain ⟨hv, hbox, -, hwin⟩ := hp
  subst hx
  rw [hw.part_eq]
  refine ⟨hv, fun i ↦ ?_⟩
  rcases lt_or_ge (i : ℕ) j with hi' | hi'
  · obtain ⟨θ, hθ⟩ := hw.exists_isPullback i hi'
    have h₀ := (pointIntervals_lt_trimGrid (a := L.unop) hc (intervals v) i 0 s).1
    have h₁ := (pointIntervals_lt_trimGrid (a := L.unop) hc (intervals v) i (Fin.last _) s).2
    rw [(hθ 0 s).1] at h₀
    rw [(hθ (Fin.last _) s).2] at h₁
    exact ⟨(((intervals ρ i).monotone_lo s (Fin.zero_le _)).trans_lt h₀).trans_le (hbox i).1,
      ((hbox i).2.trans_lt h₁).trans_le ((intervals ρ i).monotone_hi s (Fin.le_last _))⟩
  · exact ⟨(hlohi i hi' s).1.trans_le (hwin i hi').1, (hwin i hi').2.trans_lt (hlohi i hi' s).2⟩

/-- Cuts inside regular cuts of a window are regular along its closed window over nearby
parameters. -/
theorem IsWindowAt.eventually_regular (hw : IsWindowAt v x c j ρ) (hc : ∀ s, r.1 x < c.1 s)
    {c₀ : ℝ} (h₀ : 0 < c₀) (h₁ : c₀ < 1)
    (hlohi : ∀ i : Fin N, j ≤ (i : ℕ) → ∀ s, (intervals ρ i).lo 0 s < lo i x ∧
      hi i x < (intervals ρ i).hi (Fin.last _) s)
    (i : Fin N) {S T : Finset (ℚ × ℚ)} (hS : ∀ q ∈ S, IsRegular ρ i q)
    (hTS : ∀ q ∈ T, ∃ c' ∈ S, c'.1 < q.1 ∧ q.2 < c'.2) :
    ∀ᶠ s in 𝓝 x, ∀ z ∈ closedWindow v r c₀ j lo hi, z.2 = s → ∀ q ∈ T,
      z.1.2 i ∈ Icc (q.1 : ℝ) q.2 → SurjectsOntoTimesFrom
        (Submodule.span ℝ (tangentConeAt ℝ ((M.base (v.1 z.2)).part 0) z.1)) i := by
  refine CobordismLow.Tower.eventually_forall_fibre continuous_snd
    (isCompact_closedWindow v r h₀ h₁ j lo hi) fun z hz hzx ↦ ?_
  have hti : Continuous fun y : Canon.Bordism.Ambient N × Canon.TopologicalSimplex L.unop.len ↦
      y.1.2 i := (continuous_apply i).comp (continuous_snd.comp continuous_fst)
  have : ∀ᶠ y in 𝓝 z, ∀ q ∈ T, y ∈ closedWindow v r c₀ j lo hi →
      y.1.2 i ∈ Icc (q.1 : ℝ) q.2 → SurjectsOntoTimesFrom
        (Submodule.span ℝ (tangentConeAt ℝ ((M.base (v.1 y.2)).part 0) y.1)) i := by
    refine T.eventually_all.2 fun q hq ↦ ?_
    by_cases hzq : z.1.2 i ∈ Icc (q.1 : ℝ) q.2
    · obtain ⟨c', hc', h₁', h₂'⟩ := hTS q hq
      have hzρ := hw.mem_part_of_mem_closedWindow hc hlohi hz hzx (stdSimplex.vertex 0)
      have hsur := hS c' hc' _ _ hzρ
        ⟨(Rat.cast_le.2 h₁'.le).trans hzq.1, hzq.2.trans (Rat.cast_le.2 h₂'.le)⟩
      rw [hw.tangentConeAt_eq hzρ] at hsur
      subst hzx
      exact (eventually_surjectsOntoTimesFrom_part (M.isMemberFamily v.2) hz.1 hsur).mono
        fun y hy hyZ _ ↦ hy hyZ.1
    · exact ((isClosed_Icc.preimage hti).isOpen_compl.eventually_mem hzq).mono
        fun y hy _ hyq ↦ absurd hyq hy
  exact this.mono fun y hy hyZ q hq ↦ hy q hq hyZ

end TangleGeneral.Excision.CutModel
