import Canon.TangleGeneral.Generation.Proofs.Pair.Legs.Height
import Canon.TangleGeneral.Generation.Proofs.Pair.Legs.Model

/-!
# Contracting pair data to straight lines

Pair data with the standard cubic about their centre as height are cut to the times below the
radius of the cell, and their horizontal part is contracted about the centre by numbers at the
vertices. With numbers `0` nothing moves but the marks, which are the velocities; with numbers
`1` the curves are straight and the turns are those at time `0`. This is a deformation of pair
data.

## Main definitions

* `TangleGeneral.Generation.PairData.contracted`: the contracted data.
* `TangleGeneral.Generation.contractDeformation`: the deformation.

## Main results

* `TangleGeneral.Generation.PairData.agree_contracted_zero`, `agree_contracted_one`: the ends.
* `TangleGeneral.Generation.PairData.contracted_path_one`, `contracted_turn_one`: at numbers `1`.
-/

open Set Filter HigherBord HigherTangle
open scoped ContDiff Topology Matrix

noncomputable section

namespace TangleGeneral.Generation

variable {k l m : ℕ} {kk : Fin (k + 1) → ℕ} {c : ∀ i, Fin (kk i)}

/-- The shrinking by numbers at the vertices. -/
def Shrinking.ramp (w : Fin (l + 1) → ℝ) : Shrinking l l where
  param x := x
  stretch _ := 1
  scale x := 1 - vertexRamp w x
  smooth_param := contDiff_id
  sum_param s := s.2
  smooth_stretch := contDiff_const
  stretch_pos _ := one_pos
  smooth_scale := contDiff_const.sub (contDiff_vertexRamp w)
  scale_mem x := ⟨sub_nonneg.2 (vertexRamp_mem w x).2, sub_le_self _ (vertexRamp_mem w x).1⟩

namespace PairArc

variable {A : PairArc k l} {B : PairArc k m} {n n' : ℕ}

/-- **Contracted curves depend on the curve at the scaled time and at time `0`**, and on the
velocity there. -/
theorem contract_path_castSucc_congr (p : Shrinking l n) (p' : Shrinking m n')
    {s : ExtSimplex n} {s' : ExtSimplex n'} {v : ℝ} (hv : v ∈ A.times (p.map s))
    (hv' : v ∈ B.times (p'.map s')) (hc : p.stretch s.1 = p'.stretch s'.1)
    (ht : p.scale s.1 = p'.scale s'.1)
    (h₀ : A.horizontal (0, (p.map s).1) = B.horizontal (0, (p'.map s').1))
    (h : A.horizontal (p.scale s.1 * v, (p.map s).1) =
      B.horizontal (p.scale s.1 * v, (p'.map s').1))
    (hd : A.dir (p.map s) 0 = B.dir (p'.map s') 0) (i : Fin k) :
    (A.contract p).path (v, s.1) i.castSucc = (B.contract p').path (v, s'.1) i.castSucc := by
  rcases eq_or_ne (p.scale s.1) 0 with h0 | h0
  · rw [A.contract_path_of_scale_zero p h0, B.contract_path_of_scale_zero p' (ht ▸ h0), hc]
    exact congr (congrArg HAdd.hAdd (congrFun h₀ i)) (congrArg (_ * ·) (congrFun hd i))
  · simp only [contract_path_castSucc, contractHorizontal]
    rw [contraction_eq A.isOpen_starDomain A.mul_mem_starDomain A.contDiffOn_horizontal h0 _
        (A.mem_starDomain (A.scale_mul_mem p hv)),
      contraction_eq B.isOpen_starDomain B.mul_mem_starDomain B.contDiffOn_horizontal
        (show p'.scale s'.1 ≠ 0 from ht ▸ h0) _ (B.mem_starDomain (B.scale_mul_mem p' hv'))]
    rw [← ht, ← hc]
    exact congrFun (congr (congrArg HAdd.hAdd h₀) (congrArg (_ • ·)
      (congr (congrArg HSub.hSub h) h₀))) i

end PairArc

namespace PairData

variable (D : PairData kk c l)

/-- The horizontal speed is one. -/
theorem horizontalSpeed_eq_one (s : ExtSimplex l) : D.arc.horizontalSpeed s = 1 := by
  have e : ∑ i : Fin k, D.arc.velocity s 0 i.castSucc ^ 2 = D.arc.dir s 0 ⬝ᵥ D.arc.dir s 0 := by
    simp [dotProduct, PairArc.dir, pow_two]
  rw [PairArc.horizontalSpeed, e, D.unit s, Real.sqrt_one]

/-- The data on the times of size below a bound. -/
def restrict (R : (Fin (l + 1) → ℝ) → ℝ) (hR : Continuous R)
    (hpos : ∀ s : ExtSimplex l, 0 < R s.1)
    (hprofile : ∀ s : ExtSimplex l, IsPairProfile ((D.arc.restrict R hR hpos).times s)
      ((D.I (Fin.last k)).a 0 s) ((D.I (Fin.last k)).b (c (Fin.last k)).castSucc s)
      ((D.I (Fin.last k)).a (c (Fin.last k)).succ s)
      ((D.I (Fin.last k)).b (Fin.last (kk (Fin.last k))) s) (D.arc.height s)) :
    PairData kk c l where
  I := D.I
  arc := D.arc.restrict R hR hpos
  cell s v hv := D.cell s v hv.1
  profile := hprofile
  unit := D.unit
  up := D.up
  turn := D.turn
  continuousOn_turn := D.continuousOn_turn.mono fun _ hq ↦ hq.1
  turn_ne_zero q hq := D.turn_ne_zero q hq.1
  turn_zero s v hv := D.turn_zero s v hv.1
  turn_one s v hv := D.turn_one s v hv.1
  mark := D.mark
  continuousOn_mark := D.continuousOn_mark.mono fun _ hp ↦ hp.1
  mark_pos s v hv := D.mark_pos s v hv.1

variable (c₀ : ℝ) (w : Fin (l + 1) → ℝ) (s : ExtSimplex l)

/-- The times between the half widths are times in the boxes. -/
theorem mem_boxedTimes_of_abs_le {v : ℝ} (hv : |v| ≤ halfWidth D.I c D.centre D.excess s) :
    v ∈ D.boxedTimes s := by
  obtain ⟨hl, hr⟩ := D.halfWidth_le_crossings s
  obtain ⟨hL, hR⟩ := D.crossings_mem_boxedTimes s
  obtain ⟨h₁, h₂⟩ := abs_le.1 hv
  obtain ⟨hL, bL, -⟩ := D.mem_boxedTimes_iff.1 hL
  obtain ⟨hR, -, bR⟩ := D.mem_boxedTimes_iff.1 hR
  have hv' : v ∈ D.arc.times s :=
    (D.arc.ordConnected s).out hL hR ⟨hl.trans h₁, h₂.trans hr⟩
  refine D.mem_boxedTimes_iff.2 ⟨hv', lt_of_not_ge fun h ↦ ?_, lt_of_not_ge fun h ↦ ?_⟩
  · rcases (hl.trans h₁).eq_or_lt with e | hlt
    · exact (e ▸ bL).not_ge h
    · linarith [((D.profile s).lt_iff_lt_of_le (D.arc.isOpen_times s) (D.arc.ordConnected s)
        (D.arc.zero_mem s) hv' (h.trans (D.bot_lt s).le) hL).2 hlt]
  · rcases (h₂.trans hr).eq_or_lt with e | hlt
    · exact (e ▸ bR).not_ge h
    · linarith [((D.profile s).lt_iff_lt_of_ge (D.arc.isOpen_times s) (D.arc.ordConnected s)
        (D.arc.zero_mem s) hv' ((D.lt_top s).le.trans h) hR).2 hlt]

/-- The radius of the cell about the centre. -/
def centreRadius (x : Fin (l + 1) → ℝ) : ℝ :=
  cellRadius D.I c D.centre (OpenCurve.simplexPoint x)

/-- It is continuous. -/
theorem continuous_centreRadius : Continuous D.centreRadius :=
  (contDiff_cellRadius D.isSmooth_centre D.inCell_centre).continuous

/-- On the extended simplex it is the radius. -/
theorem centreRadius_eq : D.centreRadius s.1 = cellRadius D.I c D.centre s := by
  rw [centreRadius, OpenCurve.simplexPoint_val]

/-- It is positive. -/
theorem centreRadius_pos : 0 < D.centreRadius s.1 :=
  D.centreRadius_eq s ▸ cellRadius_pos (D.inCell_centre s)

/-- The ends of the half width are times below the radius. -/
theorem halfWidth_mem_restrict : ∀ v : ℝ, |v| ≤ halfWidth D.I c D.centre D.excess s →
    v ∈ ((D.heighten c₀ fun _ ↦ 1).arc.restrict D.centreRadius D.continuous_centreRadius
      D.centreRadius_pos).times s := fun v hv ↦
  ⟨(D.mem_boxedTimes_of_abs_le s hv).1, show |v| < D.centreRadius s.1 from
    D.centreRadius_eq s ▸ hv.trans_lt
      (halfWidth_bounds (D.inCell_centre s) (D.excess_pos s).le).2.1⟩

/-- The data with the standard cubic as height below the radius. -/
def cut : PairData kk c l :=
  (D.heighten c₀ fun _ ↦ 1).restrict D.centreRadius D.continuous_centreRadius D.centreRadius_pos
    fun s ↦ by
      have hd := (halfWidth_bounds (D.inCell_centre s) (D.excess_pos s).le).1
      rw [height_heighten_one]
      exact isPairProfile_standardHeight (D.inCell_centre s) (D.excess_pos s).le
        (D.gapLo_lt_gapHi s) (D.halfWidth_mem_restrict c₀ s _ (by rw [abs_neg, abs_of_pos hd]))
        (D.halfWidth_mem_restrict c₀ s _ (abs_of_pos hd).le)

/-- The horizontal part of the cut data is the given one. -/
theorem horizontal_cut (q : ℝ × (Fin (l + 1) → ℝ)) :
    (D.cut c₀).arc.horizontal q = D.arc.horizontal q :=
  funext fun i ↦ by
    simp [cut, restrict, PairArc.restrict, PairArc.horizontal, path_heighten_castSucc]

/-- The horizontal velocities of the cut data are the given ones. -/
theorem dir_cut {v : ℝ} (hv : v ∈ D.arc.times s) :
    (D.cut c₀).arc.dir s v = D.arc.dir s v :=
  PairArc.dir_withHeight D.arc _ (D.contDiffOn_blendedHeight c₀ fun _ ↦ 1) hv

/-- The contracted curves stay in the cell. -/
theorem contract_cut_mem_cell : ∀ (s : ExtSimplex l),
    ∀ v ∈ (D.cut c₀).arc.times ((Shrinking.ramp w).map s), ∀ i : Fin k,
      ((D.cut c₀).arc.contract (Shrinking.ramp w)).path (v, s.1) i.castSucc ∈
        Ioo (((D.cut c₀).I i.castSucc).b (c i.castSucc).castSucc ((Shrinking.ramp w).map s))
          (((D.cut c₀).I i.castSucc).a (c i.castSucc).succ ((Shrinking.ramp w).map s)) := by
  intro s v hv i
  refine mem_gap_of_abs_le (D.inCell_centre s) (i := i) ?_
  have h := (D.cut c₀).arc.abs_contract_sub_le (Shrinking.ramp w) hv i
  have e : (D.cut c₀).arc.path (0, s.1) i.castSucc = D.centre s i :=
    congrFun (D.horizontal_cut c₀ (0, s.1)) i
  rw [(D.cut c₀).horizontalSpeed_eq_one, show (Shrinking.ramp w).stretch s.1 = 1 from rfl,
    one_mul, mul_one, show ((Shrinking.ramp w).map s).1 = s.1 from rfl, e] at h
  exact h.trans_lt (D.centreRadius_eq s ▸ hv.2)

/-- **The contracted data**: the standard cubic as height, the horizontal part contracted by the
numbers, marked by the velocities. -/
def contracted : PairData kk c l :=
  ((D.cut c₀).contract (Shrinking.ramp w) (fun _ ↦ rfl)
    (D.contract_cut_mem_cell c₀ w)).velocityMarked

/-- The times of the contracted data. -/
theorem times_contracted :
    (D.contracted c₀ w).arc.times s = D.arc.times s ∩ {v | |v| < D.centreRadius s.1} :=
  ((D.cut c₀).arc.times_contract (Shrinking.ramp w) s).trans rfl

/-- The height of the contracted data. -/
theorem height_contracted :
    (D.contracted c₀ w).arc.height s = standardHeight D.I c D.centre D.excess c₀ s :=
  ((D.cut c₀).arc.height_contract (Shrinking.ramp w) s).trans (D.height_heighten_one c₀ s)

/-- **The times in the boxes are those below the half width with height between the levels.** -/
theorem mem_boxedTimes_contracted {v : ℝ} :
    v ∈ (D.contracted c₀ w).boxedTimes s ↔ |v| < halfWidth D.I c D.centre D.excess s ∧
      standardHeight D.I c D.centre D.excess c₀ s v ∈ Ioo (botLevel D.I s) (topLevel D.I s) := by
  rw [mem_boxedTimes_iff, times_contracted, height_contracted]
  refine ⟨fun h ↦ ⟨lt_of_not_ge fun hv ↦ ?_, h.2⟩, fun h ↦ ⟨⟨?_, ?_⟩, h.2⟩⟩
  · exact standardHeight_notMem_levels (D.inCell_centre s) (D.excess_pos s).le
      (D.gapLo_lt_gapHi s) hv h.2
  · exact (D.mem_boxedTimes_of_abs_le s h.1.le).1
  · change |v| < _
    exact D.centreRadius_eq s ▸ h.1.trans
      (halfWidth_bounds (D.inCell_centre s) (D.excess_pos s).le).2.1

/-- A scaled time in the boxes of the contracted data is in those of the given data. -/
theorem scale_mul_mem_boxedTimes {v : ℝ} (hv : v ∈ (D.contracted c₀ w).boxedTimes s) :
    (1 - vertexRamp w s.1) * v ∈ D.boxedTimes s := by
  obtain ⟨h₀, h₁⟩ := vertexRamp_mem w s.1
  refine D.mem_boxedTimes_of_abs_le s ?_
  rw [abs_mul, abs_of_nonneg (sub_nonneg.2 h₁)]
  exact (mul_le_of_le_one_left (abs_nonneg v) (by linarith)).trans
    ((D.mem_boxedTimes_contracted c₀ w s).1 hv).1.le

/-- The turns of the contracted data are those at the scaled times. -/
theorem turn_contracted (v : ℝ) (t : unitInterval) :
    (D.contracted c₀ w).turn (v, s, t) = D.turn ((1 - vertexRamp w s.1) * v, s, t) :=
  rfl

/-- **With numbers `1` the curves are straight.** -/
theorem contracted_path_one (v : ℝ) (i : Fin k) :
    (D.contracted c₀ fun _ ↦ 1).arc.path (v, s.1) i.castSucc =
      D.centre s i + v * D.arc.dir s 0 i := by
  have h0 : (Shrinking.ramp fun _ : Fin (l + 1) ↦ (1 : ℝ)).scale s.1 = 0 := by
    simp [Shrinking.ramp]
  refine ((D.cut c₀).arc.contract_path_of_scale_zero _ h0 v i).trans ?_
  rw [show (Shrinking.ramp fun _ : Fin (l + 1) ↦ (1 : ℝ)).stretch s.1 = 1 from rfl, one_mul]
  exact congr (congrArg HAdd.hAdd (congrFun (D.horizontal_cut c₀ (0, s.1)) i))
    (congrArg (v * ·) (congrFun (D.dir_cut c₀ s (D.arc.zero_mem s)) i))

/-- **With numbers `1` the turns are those at time `0`.** -/
theorem contracted_turn_one (v : ℝ) (t : unitInterval) :
    (D.contracted c₀ fun _ ↦ 1).turn (v, s, t) = D.turn (0, s, t) := by
  rw [turn_contracted]
  simp

/-- **With numbers `0` nothing moves but the height and the marks.** -/
theorem agree_contracted_zero :
    Agree (D.contracted c₀ fun _ ↦ 0) (D.heighten c₀ fun _ ↦ 1) := by
  have hpath : ∀ s, ∀ v ∈ (D.cut c₀).arc.times s,
      ((D.cut c₀).arc.contract (Shrinking.ramp fun _ ↦ 0)).path (v, s.1) =
        (D.heighten c₀ fun _ ↦ 1).arc.path (v, s.1) := fun s v hv ↦
    (D.cut c₀).arc.contract_path_of_one (Shrinking.ramp fun _ ↦ 0) hv rfl
      (by simp [Shrinking.ramp])
  refine agree_velocityMarked (D' := D.withHeight (D.blendedHeight c₀ fun _ ↦ 1)
    (D.contDiffOn_blendedHeight c₀ _) (D.isPairProfile_blendedHeight c₀ _))
    rfl rfl (fun s ↦ Set.ext fun v ↦ ?_) (fun s v hv ↦ ?_) fun s v hv t ↦ ?_
  · refine (D.mem_boxedTimes_contracted c₀ (fun _ ↦ 0) s).trans
      ⟨fun h ↦ (D.heighten c₀ fun _ ↦ 1).mem_boxedTimes_iff.2
        ⟨(D.mem_boxedTimes_of_abs_le s h.1.le).1, ?_⟩, fun h ↦ ?_⟩
    · rw [height_heighten_one]
      exact h.2
    · obtain ⟨-, h⟩ := (D.heighten c₀ fun _ ↦ 1).mem_boxedTimes_iff.1 h
      rw [height_heighten_one] at h
      exact ⟨lt_of_not_ge fun hv ↦ standardHeight_notMem_levels (D.inCell_centre s)
        (D.excess_pos s).le (D.gapLo_lt_gapHi s) hv h, h⟩
  · exact hpath s v (((D.cut c₀).arc.times_contract _ s).subset hv.1)
  · refine ⟨1, one_pos, ?_⟩
    change D.turn (v, s, t) = (1 : ℝ) • D.turn ((1 - vertexRamp (fun _ ↦ 0) s.1) * v, s, t)
    simp

variable {D} in
/-- Contractions depend on the data up to agreement. -/
theorem Agree.contracted {D' : PairData kk c l} (h : Agree D D') :
    Agree (D.contracted c₀ w) (D'.contracted c₀ w) := by
  have hz : D.centre = D'.centre := funext h.centre_eq
  have he : D.excess = D'.excess := funext h.excess_eq
  refine agree_velocityMarked h.I_eq h.up_eq (fun s ↦ Set.ext fun v ↦ ?_) (fun s v hv ↦ ?_)
    fun s v hv t ↦ h.turn_eq s _ (D.scale_mul_mem_boxedTimes c₀ w s hv) t
  · change v ∈ (D.contracted c₀ w).boxedTimes s ↔ v ∈ (D'.contracted c₀ w).boxedTimes s
    rw [mem_boxedTimes_contracted, mem_boxedTimes_contracted, h.I_eq, hz, he]
  · replace hv : v ∈ (D.contracted c₀ w).boxedTimes s := hv
    have hmem := hv
    have hv' : v ∈ (D'.contracted c₀ w).arc.times s := by
      rw [mem_boxedTimes_contracted, h.I_eq, hz, he, ← mem_boxedTimes_contracted] at hmem
      exact hmem.1
    funext i
    cases i using Fin.lastCases with
    | last =>
      change (D.contracted c₀ w).arc.height s v = (D'.contracted c₀ w).arc.height s v
      rw [height_contracted, height_contracted, h.I_eq, hz, he]
    | cast i =>
      have hu := D.scale_mul_mem_boxedTimes c₀ w s hv
      have h0 := D.zero_mem_boxedTimes s
      have hvel := h.velocity_eq h0
      refine PairArc.contract_path_castSucc_congr (A := (D.cut c₀).arc) (B := (D'.cut c₀).arc)
        (Shrinking.ramp w) (Shrinking.ramp w) (s := s) (s' := s)
        (((D.cut c₀).arc.times_contract _ s).subset hv.1)
        (((D'.cut c₀).arc.times_contract _ s).subset hv') rfl rfl ?_ ?_ ?_ i
      · simp only [horizontal_cut]
        exact funext fun j ↦ congrFun (h.path_eq s 0 h0) j.castSucc
      · simp only [horizontal_cut]
        exact funext fun j ↦ congrFun (h.path_eq s _ hu) j.castSucc
      · refine (D.dir_cut c₀ s (D.arc.zero_mem s)).trans
          (Eq.trans ?_ (D'.dir_cut c₀ s (D'.arc.zero_mem s)).symm)
        exact funext fun j ↦ congrFun hvel j.castSucc

/-- Contractions commute with maps of vertices. -/
theorem agree_comap_contracted (f : Fin (m + 1) → Fin (l + 1)) :
    Agree ((D.contracted c₀ w).comap f) ((D.comap f).contracted c₀ (w ∘ f)) := by
  have hramp : ∀ s : ExtSimplex m, vertexRamp (w ∘ f) s.1 = vertexRamp w (ExtSimplex.map f s).1 :=
    fun s ↦ vertexRamp_comp w f s.1
  have hb : ∀ (s : ExtSimplex m) v, v ∈ (D.contracted c₀ w).boxedTimes (ExtSimplex.map f s) ↔
      v ∈ ((D.comap f).contracted c₀ (w ∘ f)).boxedTimes s := fun s v ↦ by
    rw [mem_boxedTimes_contracted, mem_boxedTimes_contracted]
    rfl
  refine agree_velocityMarked (D := ((D.cut c₀).contract (Shrinking.ramp w) (fun _ ↦ rfl)
    (D.contract_cut_mem_cell c₀ w)).comap f) rfl rfl (fun s ↦ Set.ext fun v ↦ hb s v)
    (fun s v hv ↦ ?_) fun s v hv t ↦ ⟨1, one_pos, ?_⟩
  · replace hv : v ∈ (D.contracted c₀ w).boxedTimes (ExtSimplex.map f s) := hv
    have hv' : v ∈ ((D.comap f).contracted c₀ (w ∘ f)).arc.times s := ((hb s v).1 hv).1
    funext i
    cases i using Fin.lastCases with
    | last =>
      change (D.contracted c₀ w).arc.height (ExtSimplex.map f s) v =
        ((D.comap f).contracted c₀ (w ∘ f)).arc.height s v
      rw [height_contracted, height_contracted]
      rfl
    | cast i =>
      refine PairArc.contract_path_castSucc_congr (A := (D.cut c₀).arc)
        (B := ((D.comap f).cut c₀).arc) (Shrinking.ramp w) (Shrinking.ramp (w ∘ f))
        (s := ExtSimplex.map f s) (s' := s) (((D.cut c₀).arc.times_contract _ _).subset hv.1)
        ((((D.comap f).cut c₀).arc.times_contract _ s).subset hv') rfl
        (congrArg (1 - ·) (hramp s).symm) ?_ ?_ ?_ i
      · simp only [horizontal_cut]
        rfl
      · simp only [horizontal_cut]
        rfl
      · exact (D.dir_cut c₀ _ (D.arc.zero_mem _)).trans
          ((D.comap f).dir_cut c₀ s ((D.comap f).arc.zero_mem s)).symm
  · change D.turn ((1 - vertexRamp (w ∘ f) s.1) * v, ExtSimplex.map f s, t) =
      (1 : ℝ) • D.turn ((1 - vertexRamp w (ExtSimplex.map f s).1) * v, ExtSimplex.map f s, t)
    rw [one_smul, hramp]

/-- **With numbers `1` they are the standard data** of the given ones. -/
theorem agree_contracted_one :
    Agree (D.contracted c₀ fun _ ↦ 1) (D.standardParams.toData c₀) := by
  have hpath : ∀ (s : ExtSimplex l) v,
      (D.contracted c₀ fun _ ↦ 1).arc.path (v, s.1) =
        (D.standardParams.toData c₀).arc.path (v, s.1) := fun s v ↦ by
    rw [show (D.standardParams.toData c₀).arc.path (v, s.1) = _ from
      D.standardParams.path_arc c₀ v s]
    funext i
    cases i using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last]
      exact congrFun (D.height_contracted c₀ (fun _ ↦ 1) s) v
    | cast i =>
      rw [Fin.snoc_castSucc, contracted_path_one]
      rfl
  refine agree_velocityMarked (D' := D.standardParams.toData c₀) rfl rfl
    (fun s ↦ Set.ext fun v ↦ ?_) (fun s v _ ↦ hpath s v) fun s v hv t ↦ ⟨1, one_pos, ?_⟩
  · refine (D.mem_boxedTimes_contracted c₀ (fun _ ↦ 1) s).trans ?_
    rw [mem_boxedTimes_iff, show (D.standardParams.toData c₀).arc.height s = _ from
      D.standardParams.height_arc c₀ s, show (D.standardParams.toData c₀).arc.times s = _ from
      D.standardParams.times_arc c₀ s]
    refine ⟨fun h ↦ ⟨h.1.trans (halfWidth_bounds (D.inCell_centre s) (D.excess_pos s).le).2.1,
      h.2⟩, fun h ↦ ⟨lt_of_not_ge fun hv ↦ ?_, h.2⟩⟩
    exact standardHeight_notMem_levels (D.inCell_centre s) (D.excess_pos s).le
      (D.gapLo_lt_gapHi s) hv h.2
  · rw [one_smul]
    exact (D.contracted_turn_one c₀ s v t).symm

/-- The least slopes of the contracted data lie in each cone that contains the given number. -/
theorem hasSlopes_contracted {J : Set ℝ} (hJ : ∀ a : ℝ, 0 < a → ∀ x ∈ J, a * x ∈ J)
    (hc₀ : c₀ ∈ J) : (D.contracted c₀ w).HasSlopes J := fun s ↦ by
  rw [height_contracted]
  exact deriv_standardHeight_mem (D.inCell_centre s) (D.excess_pos s).le (D.gapLo_lt_gapHi s)
    hJ hc₀

end PairData

variable (kk c) in
/-- **The contraction as a deformation of pair data.** -/
def contractDeformation (J : Set ℝ) (hJ : ∀ a : ℝ, 0 < a → ∀ x ∈ J, a * x ∈ J) (c₀ : ℝ)
    (hc₀ : c₀ ∈ J) : PairDeformation kk c J where
  deform w D := D.contracted c₀ w
  agree w _ _ _ h := h.contracted c₀ w
  comap f w D _ := D.agree_comap_contracted c₀ w f
  slopes w D _ := D.hasSlopes_contracted c₀ w hJ hc₀

end TangleGeneral.Generation
