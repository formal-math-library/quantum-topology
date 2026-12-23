import Canon.TangleGeneral.Higher.Proofs.Birth.InnerProfile
import Canon.TangleGeneral.Higher.Proofs.Birth.LocalLevels
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# The points of a new leg

A family with charts of its members has one point of the fold over each element of the fold and at
most one inflection of its value there at each parameter.  Both are the point and the inflection
of each chart of a part, so where every member has an inflection it moves smoothly with its point,
its value and its slope, and all of them commute with maps of vertices.  After a maximum on the
fold of a star there is an inflection of negative slope.  Over closed spans inside the fold the
points are the restriction of one smooth map of all axis values and parameters.

## Main definitions

* `TangleGeneral.Higher.foldPoint σ z`: the point of the fold, zero off the fold.
* `TangleGeneral.Higher.IsFoldInflection σ s X`, `foldInflection σ s`: the inflection.

## Main results

* `TangleGeneral.Higher.IsBirthChart.foldPoint_single`, `foldInflection_eq_axisInflection`: charts.
* `TangleGeneral.Higher.HasMemberCharts.isSmooth_foldInflection`: the inflection moves smoothly.
* `TangleGeneral.Higher.HasMemberCharts.exists_isFoldInflection_of_max`: the new middle.
* `TangleGeneral.Higher.HasMemberCharts.exists_contDiff_axis`: the smooth axis over a span.
* `TangleGeneral.Higher.foldPoint_map`, `foldInflection_map`: faces.
* `TangleGeneral.Higher.foldInflection_of_inter_box`: cutting down.
-/

open Set Filter Function HigherBord
open CobordismGeneral (axisRestriction)
open CobordismLow.Sites (IsStarFold levelPoint upperLevel isLevel_upperLevel)
open TangleGeneral.Generation.OpenCurve (simplexPoint simplexPoint_val continuous_simplexPoint
  contDiff_simplexPoint_val)
open scoped ContDiff Topology Manifold

noncomputable section

namespace TangleGeneral.Higher

variable {k n l : ℕ} {p : Fin (n + 1)} {K : Fin (k + (n + 1)) → ℕ}
  (σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l)

open Classical in
/-- The point of the fold over an axis value and a parameter, zero off the fold. -/
def foldPoint (z : ℝ × ExtSimplex l) : Fin (k + (n + 1)) → ℝ :=
  if h : (foldPoints σ z).Nonempty then h.some else 0

/-- The value at the fold has no second derivative at this element of the fold. -/
def IsFoldInflection (s : ExtSimplex l) (X : ℝ) : Prop :=
  X ∈ foldSet σ s ∧ iteratedDeriv 2 (fun Y ↦ foldValue σ (Y, s)) X = 0

open Classical in
/-- The inflection of the value at the fold, zero where there is none. -/
def foldInflection (s : ExtSimplex l) : ℝ :=
  if h : ∃ X, IsFoldInflection σ s X then h.choose else 0

variable {σ}

/-- On the fold it is one of its points. -/
theorem foldPoint_mem {z : ℝ × ExtSimplex l} (hz : z.1 ∈ foldSet σ z.2) :
    foldPoint σ z ∈ foldPoints σ z := by
  rw [foldPoint, dif_pos (show (foldPoints σ z).Nonempty from hz)]
  exact Set.Nonempty.some_mem _

/-- Where there is an inflection the chosen one is one. -/
theorem isFoldInflection_foldInflection {s : ExtSimplex l} {X : ℝ}
    (hX : IsFoldInflection σ s X) : IsFoldInflection σ s (foldInflection σ s) := by
  rw [foldInflection, dif_pos ⟨X, hX⟩]
  exact Exists.choose_spec (⟨X, hX⟩ : ∃ X, IsFoldInflection σ s X)

variable (hn : 1 ≤ n) (hc : HasMemberCharts σ p)
include hn hc

namespace HasMemberCharts

/-- It is the only point of the fold there. -/
theorem foldPoint_eq {z : ℝ × ExtSimplex l} {y : Fin (k + (n + 1)) → ℝ}
    (hy : y ∈ foldPoints σ z) : foldPoint σ z = y :=
  hc.foldPoints_eq hn (foldPoint_mem ⟨y, hy⟩) hy

/-- **There is at most one inflection.** -/
theorem eq_of_isFoldInflection {s : ExtSimplex l} {X Y : ℝ} (hX : IsFoldInflection σ s X)
    (hY : IsFoldInflection σ s Y) : X = Y := by
  obtain ⟨dom, φ, F, sh, h⟩ := hc s
  have hopen : IsOpen (foldSet σ s) :=
    (hc.isOpen_foldSet hn).preimage (Continuous.prodMk_left s)
  have e : ∀ {Z}, IsFoldInflection σ s Z → iteratedDeriv 2
      (axisRestriction (fun y ↦ F (y, (ExtSimplex.vertex 0 : ExtSimplex 0).1)) p) Z = 0 :=
    fun {Z} hZ ↦ (Filter.EventuallyEq.iteratedDeriv_eq 2 (eventually_of_mem (hopen.mem_nhds hZ.1)
      fun W hW ↦ foldValue_eq hn h hW)).symm.trans hZ.2
  exact h.eq_of_iteratedDeriv_two (e hX) (e hY)

/-- An inflection is the chosen one. -/
theorem foldInflection_eq {s : ExtSimplex l} {X : ℝ} (hX : IsFoldInflection σ s X) :
    foldInflection σ s = X :=
  hc.eq_of_isFoldInflection hn (isFoldInflection_foldInflection hX) hX

/-- Each element of the fold lies in a chart of a part. -/
theorem exists_chart {s : ExtSimplex l} {X : ℝ} (hX : X ∈ foldSet σ s) :
    ∃ M dom φ F sh, M ⊆ σ.M ∧ IsBirthChart p M dom φ F sh ∧ (Pi.single p X, s.1) ∈ dom := by
  obtain ⟨y, hy, hfold, hyX⟩ := hX
  obtain ⟨dom, φ, F, sh, h⟩ := hc s
  have h' : IsBirthChart p (memberOverPoint σ.M s ∩ {y | y.2.1 ∈ univ}) dom φ F sh := by
    simpa using h
  obtain ⟨V, dom', φ', F', sh', -, hyV, -, hch, -, -, -, -⟩ :=
    exists_isBirthChart_near σ isOpen_univ h' isCompact_singleton (subset_univ {y})
      fun _ e ↦ (mem_singleton_iff.1 e).symm ▸ hy
  obtain ⟨x, hx, rfl⟩ := (hch.mem_iff y s).1 ⟨hy, hyV y rfl⟩
  refine ⟨_, dom', φ', F', sh', inter_subset_left, hch, ?_⟩
  obtain rfl : x p = X := (hch.part_axisDir hn hx).symm.trans hyX
  rwa [← hch.eq_single_of_isFoldTangent hn inter_subset_left hx hfold]

end HasMemberCharts

namespace IsBirthChart

variable {M : Set (Total 0 (k + (n + 1)) l)} {dom : Set ((Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ))}
  {φ : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ}
  {F : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → ℝ}
  {sh : ℝ × (Fin (l + 1) → ℝ) → Fin (n + 1) → ℝ} (h : IsBirthChart p M dom φ F sh)
  (hM : M ⊆ σ.M) {s : ExtSimplex l} {X : ℝ}
include h hM

/-- **The point of the fold is that of the axis of each chart**, and so is its value. -/
theorem foldPoint_single (hx : (Pi.single p X, s.1) ∈ dom) :
    X ∈ foldSet σ s ∧ foldPoint σ (X, s) = φ (Pi.single p X, s.1) ∧
      foldValue σ (X, s) = axisRestriction (fun y ↦ F (y, s.1)) p X := by
  have hmem : φ (Pi.single p X, s.1) ∈ foldPoints σ (X, s) :=
    ⟨hM ((h.mem_iff _ s).2 ⟨_, hx, rfl⟩), h.isFoldTangent_single hn hM hx,
      (h.part_axisDir hn hx).trans (by simp)⟩
  exact ⟨⟨_, hmem⟩, hc.foldPoint_eq hn hmem,
    (hc.foldValue_eq_last hn hmem).trans (h.last_eq _ hx)⟩

/-- The derivatives of the value at the fold are those of the profile. -/
theorem iteratedDeriv_foldValue (hx : (Pi.single p X, s.1) ∈ dom) (i : ℕ) :
    iteratedDeriv i (fun Y ↦ foldValue σ (Y, s)) X =
      iteratedDeriv i (axisRestriction (fun y ↦ F (y, s.1)) p) X :=
  Filter.EventuallyEq.iteratedDeriv_eq i (((continuous_single (A := fun _ : Fin (n + 1) ↦ ℝ)
    p).prodMk (continuous_const (y := s.1))).continuousAt.eventually (h.isOpen.mem_nhds hx)
      |>.mono fun _ hY ↦ (h.foldPoint_single hn hc hM hY).2.2)

/-- **In each chart the inflection is that of the chart.** -/
theorem foldInflection_eq_axisInflection (hs : s.1 ∈ inflectionParams p dom F) :
    IsFoldInflection σ s (foldInflection σ s) ∧ foldInflection σ s = axisInflection p F s.1 := by
  obtain ⟨hx, h₂⟩ := h.axisInflection_spec hs
  have hX : IsFoldInflection σ s (axisInflection p F s.1) :=
    ⟨(h.foldPoint_single hn hc hM hx).1, (h.iteratedDeriv_foldValue hn hc hM hx 2).trans h₂⟩
  exact ⟨isFoldInflection_foldInflection hX, hc.foldInflection_eq hn hX⟩

end IsBirthChart

namespace HasMemberCharts

variable (hex : ∀ s, ∃ X, IsFoldInflection σ s X)
include hex

/-- Near each parameter the inflection is that of one chart. -/
theorem exists_inflectionChart (s : ExtSimplex l) :
    ∃ M dom φ F sh, M ⊆ σ.M ∧ IsBirthChart p M dom φ F sh ∧ s.1 ∈ inflectionParams p dom F := by
  obtain ⟨X, hX⟩ := hex s
  obtain ⟨M, dom, φ, F, sh, hM, h, hx⟩ := hc.exists_chart hn hX.1
  exact ⟨M, dom, φ, F, sh, hM, h, X, hx, (h.iteratedDeriv_foldValue hn hc hM hx 2).symm.trans hX.2⟩

/-- **The inflection moves smoothly.** -/
theorem isSmooth_foldInflection : ExtSimplex.IsSmooth (foldInflection σ) :=
  isSmooth_of_contDiffAt fun s ↦ by
    obtain ⟨M, dom, φ, F, sh, hM, h, hs⟩ := hc.exists_inflectionChart hn hex s
    refine ⟨axisInflection p F, h.contDiffOn_axisInflection.contDiffAt
      (h.isOpen_inflectionParams.mem_nhds hs), ?_⟩
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
      (h.isOpen_inflectionParams.mem_nhds hs)] with t ht
    exact (h.foldInflection_eq_axisInflection hn hc hM ht).2.symm

/-- **Its point moves smoothly.** -/
theorem isSmooth_foldPoint_inflection :
    ExtSimplex.IsSmooth fun s ↦ foldPoint σ (foldInflection σ s, s) :=
  isSmooth_of_contDiffAt fun s ↦ by
    obtain ⟨M, dom, φ, F, sh, hM, h, hs⟩ := hc.exists_inflectionChart hn hex s
    refine ⟨fun w ↦ φ (Pi.single p (axisInflection p F w), w),
      h.contDiffOn_inflectionPoint.contDiffAt (h.isOpen_inflectionParams.mem_nhds hs), ?_⟩
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
      (h.isOpen_inflectionParams.mem_nhds hs)] with t ht
    rw [(h.foldInflection_eq_axisInflection hn hc hM ht).2]
    exact (h.foldPoint_single hn hc hM (h.axisInflection_spec ht).1).2.1.symm

/-- **Its value moves smoothly.** -/
theorem isSmooth_foldValue_inflection :
    ExtSimplex.IsSmooth fun s ↦ foldValue σ (foldInflection σ s, s) :=
  isSmooth_of_contDiffAt fun s ↦ by
    obtain ⟨M, dom, φ, F, sh, hM, h, hs⟩ := hc.exists_inflectionChart hn hex s
    refine ⟨fun w ↦ axisRestriction (fun y ↦ F (y, w)) p (axisInflection p F w),
      h.contDiffOn_inflectionValue.contDiffAt (h.isOpen_inflectionParams.mem_nhds hs), ?_⟩
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
      (h.isOpen_inflectionParams.mem_nhds hs)] with t ht
    rw [(h.foldInflection_eq_axisInflection hn hc hM ht).2]
    exact (h.foldPoint_single hn hc hM (h.axisInflection_spec ht).1).2.2.symm

/-- **Its slope moves smoothly.** -/
theorem isSmooth_deriv_foldValue_inflection :
    ExtSimplex.IsSmooth fun s ↦ deriv (fun Y ↦ foldValue σ (Y, s)) (foldInflection σ s) :=
  isSmooth_of_contDiffAt fun s ↦ by
    obtain ⟨M, dom, φ, F, sh, hM, h, hs⟩ := hc.exists_inflectionChart hn hex s
    refine ⟨fun w ↦ iteratedDeriv 1 (axisRestriction (fun y ↦ F (y, w)) p) (axisInflection p F w),
      ?_, ?_⟩
    · refine ((contDiffOn_iteratedDeriv_axisRestriction (p := p) h.isOpen
        h.contDiff_height.contDiffOn 1).comp (h.contDiffOn_axisInflection.prodMk contDiffOn_id)
        fun t ht ↦ (h.axisInflection_spec ht).1).contDiffAt
        (h.isOpen_inflectionParams.mem_nhds hs)
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
      (h.isOpen_inflectionParams.mem_nhds hs)] with t ht
    rw [(h.foldInflection_eq_axisInflection hn hc hM ht).2, ← iteratedDeriv_one]
    exact (h.iteratedDeriv_foldValue hn hc hM (h.axisInflection_spec ht).1 1).symm

omit hex

/-- **After a maximum there is an inflection of negative slope**, before each later element of
the fold at which the value does not fall. -/
theorem exists_isFoldInflection_Ioo {s : ExtSimplex l} {X Y : ℝ} (hXY : X < Y)
    (hI : Icc X Y ⊆ foldSet σ s) (h₁ : deriv (fun Z ↦ foldValue σ (Z, s)) X = 0)
    (h₂ : iteratedDeriv 2 (fun Z ↦ foldValue σ (Z, s)) X < 0)
    (hY : 0 ≤ deriv (fun Z ↦ foldValue σ (Z, s)) Y) :
    ∃ Z ∈ Ioo X Y, IsFoldInflection σ s Z ∧ deriv (fun W ↦ foldValue σ (W, s)) Z < 0 := by
  obtain ⟨dom, φ, F, sh, h⟩ := hc s
  set o : ExtSimplex 0 := ExtSimplex.vertex 0
  set f : ℝ → ℝ := axisRestriction (fun y ↦ F (y, o.1)) p
  have hf : ContDiff ℝ ∞ f := h.contDiff_height.comp
    ((contDiff_single (𝕜 := ℝ) (F' := fun _ : Fin (n + 1) ↦ ℝ) ∞ p).prodMk contDiff_const)
  have hopen : IsOpen (foldSet σ s) :=
    (hc.isOpen_foldSet hn).preimage (Continuous.prodMk_left s)
  have hev : ∀ Z ∈ foldSet σ s, (fun W ↦ foldValue σ (W, s)) =ᶠ[𝓝 Z] f := fun Z hZ ↦
    eventually_of_mem (hopen.mem_nhds hZ) fun W hW ↦ foldValue_eq hn h hW
  have hd : Differentiable ℝ (deriv f) :=
    (contDiff_infty_iff_deriv.1 hf).2.differentiable (by simp)
  have hd₂ : Continuous (deriv (deriv f)) :=
    (contDiff_infty_iff_deriv.1 (contDiff_infty_iff_deriv.1 hf).2).2.continuous
  have e₂ : ∀ Z ∈ foldSet σ s,
      iteratedDeriv 2 (fun W ↦ foldValue σ (W, s)) Z = deriv (deriv f) Z := fun Z hZ ↦ by
    rw [(hev Z hZ).iteratedDeriv_eq 2, iteratedDeriv_succ, iteratedDeriv_one]
  rw [(hev X (hI (left_mem_Icc.2 hXY.le))).deriv_eq] at h₁
  rw [e₂ X (hI (left_mem_Icc.2 hXY.le))] at h₂
  rw [(hev Y (hI (right_mem_Icc.2 hXY.le))).deriv_eq] at hY
  -- the curvature is somewhere not negative
  obtain ⟨c, hc', hc₂⟩ := exists_deriv_eq_slope (deriv f) hXY hd.continuous.continuousOn
    hd.differentiableOn
  have hpos : 0 ≤ deriv (deriv f) c := by
    rw [hc₂, h₁, sub_zero]
    exact div_nonneg hY (sub_nonneg.2 hXY.le)
  obtain ⟨Z, hZ, hZ₀⟩ := intermediate_value_Icc hc'.1.le hd₂.continuousOn ⟨h₂.le, hpos⟩
  have hXZ : X < Z := lt_of_le_of_ne hZ.1 fun e ↦ h₂.ne (e ▸ hZ₀)
  have hZI : Z ∈ Icc X Y := ⟨hZ.1, hZ.2.trans hc'.2.le⟩
  refine ⟨Z, ⟨hXZ, hZ.2.trans_lt hc'.2⟩, ⟨hI hZI, (e₂ Z (hI hZI)).trans hZ₀⟩, ?_⟩
  rw [(hev Z (hI hZI)).deriv_eq, ← h₁]
  refine strictAntiOn_of_deriv_neg (convex_Icc X Z) hd.continuous.continuousOn (fun W hW ↦ ?_)
    (left_mem_Icc.2 hXZ.le) (right_mem_Icc.2 hXZ.le) hXZ
  rw [interior_Icc] at hW
  rw [← hZ₀]
  exact h.strictMono_deriv_deriv o.1 hW.2

/-- **On the fold of a star each maximum is followed by the inflection**, of negative slope. -/
theorem exists_isFoldInflection_of_max
    (hs : IsStarFold (lastTwoIntervals σ.I) (foldValue σ) (foldSet σ)) {s : ExtSimplex l} {X : ℝ}
    (hX : X ∈ foldSet σ s) (h₁ : deriv (fun Z ↦ foldValue σ (Z, s)) X = 0)
    (h₂ : iteratedDeriv 2 (fun Z ↦ foldValue σ (Z, s)) X < 0) :
    X < foldInflection σ s ∧ IsFoldInflection σ s (foldInflection σ s) ∧
      deriv (fun Z ↦ foldValue σ (Z, s)) (foldInflection σ s) < 0 := by
  set T := σ.I (Fin.last (k + n))
  have hθ := isLevel_upperLevel (D := lastTwoIntervals σ.I) (θ := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨j, hj⟩ := hθ s
  obtain ⟨hb, hbv⟩ := hs.levelPoint_spec hθ s
  have hT : (lastTwoIntervals σ.I).lo 1 (Fin.last _) s = T.a (Fin.last _) s ∧
      (lastTwoIntervals σ.I).hi 1 (Fin.last _) s = T.b (Fin.last _) s := ⟨rfl, rfl⟩
  have hlt : foldValue σ (X, s) < upperLevel (lastTwoIntervals σ.I) (1 / 2) s := by
    obtain ⟨g, -, -, he, hhor⟩ := hc.exists_profile hn (z := (X, s)) hX
    obtain ⟨-, hhi⟩ := foldValue_mem_Ioo (z := (X, s)) hX
    have hlast : foldValue σ (X, s) < T.a (Fin.last _) s := lt_of_not_ge fun hge ↦
      hc.deriv_foldValue_ne_zero hn (z := (X, s)) hX ⟨hge, hhi.le⟩ h₁
    refine hlast.trans ?_
    have := T.lt (Fin.last _) s
    simp only [upperLevel, ContinuousMap.coe_mk, hT]
    linarith
  have hXb := (hc.lt_levelPoint_iff hn hs hθ hX).1 hlt
  obtain ⟨Z, hZ, hZi, hZd⟩ := hc.exists_isFoldInflection_Ioo hn hXb
    (hc.Icc_subset_foldSet hn hs hX hb) h₁ h₂ (hs.rise s j _ hj _ hb hbv).le
  rw [hc.foldInflection_eq hn hZi]
  exact ⟨hZ.1, hZi, hZd⟩

/-- **The axis over a span inside the fold** is one smooth map of all axis values and
parameters. -/
theorem exists_contDiff_axis {lo hi : ExtSimplex l → ℝ} (hlo : Continuous lo) (hhi : Continuous hi)
    (hspan : ∀ s, Icc (lo s) (hi s) ⊆ foldSet σ s) :
    ∃ A : ℝ × (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ, ContDiff ℝ ∞ A ∧
      ∀ s, ∀ X ∈ Icc (lo s) (hi s), A (X, s.1) = foldPoint σ (X, s) := by
  classical
  let pt : ℝ × (Fin (l + 1) → ℝ) → ExtSimplex l := fun z ↦ simplexPoint z.2
  let Cl : Set (ℝ × (Fin (l + 1) → ℝ)) := {z | z.1 ∈ Icc (lo (pt z)) (hi (pt z))}
  have hpt : Continuous pt := continuous_simplexPoint.comp continuous_snd
  have hCl : IsClosed Cl :=
    (isClosed_le (hlo.comp hpt) continuous_fst).inter (isClosed_le continuous_fst (hhi.comp hpt))
  let t : ℝ × (Fin (l + 1) → ℝ) → Set (Fin (k + (n + 1)) → ℝ) := fun z ↦
    if z ∈ Cl then {foldPoint σ (z.1, pt z)} else univ
  have ht : ∀ z, Convex ℝ (t z) := fun z ↦ by
    simp only [t]
    split_ifs
    exacts [convex_singleton _, convex_univ]
  obtain ⟨A, hA⟩ := exists_contMDiffMap_forall_mem_convex_of_local
    (𝓘(ℝ, ℝ × (Fin (l + 1) → ℝ))) (n := ⊤) ht fun z₀ ↦ by
      by_cases hz₀ : z₀ ∈ Cl
      · obtain ⟨M, dom, φ, F, sh, hM, h, hx⟩ := hc.exists_chart hn (hspan _ hz₀)
        let r : ℝ × (Fin (l + 1) → ℝ) → (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) :=
          fun z ↦ (Pi.single p z.1, (pt z).1)
        have hr : ContDiff ℝ ∞ r :=
          ((contDiff_single (𝕜 := ℝ) (F' := fun _ : Fin (n + 1) ↦ ℝ) ∞ p).comp
            contDiff_fst).prodMk (contDiff_simplexPoint_val.comp contDiff_snd)
        refine ⟨r ⁻¹' dom, (h.isOpen.preimage hr.continuous).mem_nhds hx, φ ∘ r,
          (h.contDiffOn.comp hr.contDiffOn fun _ hz ↦ hz).contMDiffOn, fun z hz ↦ ?_⟩
        simp only [t]
        split_ifs
        · exact mem_singleton_iff.2 (h.foldPoint_single hn hc hM (X := z.1) (s := pt z) hz).2.1.symm
        · exact mem_univ _
      · exact ⟨Clᶜ, hCl.isOpen_compl.mem_nhds hz₀, fun _ ↦ 0, contMDiffOn_const,
          fun z hz ↦ by simp [t, show z ∉ Cl from hz]⟩
  refine ⟨A, contMDiff_iff_contDiff.1 A.contMDiff, fun s X hX ↦ ?_⟩
  have e : pt (X, s.1) = s := simplexPoint_val s
  have h := hA (X, s.1)
  simp only [t, if_pos (show (X, s.1) ∈ Cl by simpa [Cl, e] using hX), e] at h
  exact mem_singleton_iff.1 h

end HasMemberCharts

section Faces

omit hn hc
variable {m : ℕ} {σ' : PBordSimplex 0 (n + 1) (k + (n + 1)) K m} {f : Fin (m + 1) → Fin (l + 1)}
  (hM : σ'.M = Total.map f ⁻¹' σ.M) {z : ℝ × ExtSimplex m}
include hM

/-- The point of the fold of a face. -/
theorem foldPoint_map : foldPoint σ' z = foldPoint σ (z.1, ExtSimplex.map f z.2) := by
  classical
  exact congrArg (fun S : Set (Fin (k + (n + 1)) → ℝ) ↦ if h : S.Nonempty then h.some else 0)
    (foldPoints_map hM)

variable (hI : ∀ s, (σ'.I (Fin.last (k + n))).a 0 s =
  (σ.I (Fin.last (k + n))).a 0 (ExtSimplex.map f s))
include hI

/-- The inflections of a face. -/
theorem isFoldInflection_map {s : ExtSimplex m} {X : ℝ} :
    IsFoldInflection σ' s X ↔ IsFoldInflection σ (ExtSimplex.map f s) X := by
  simp only [IsFoldInflection, foldSet_map hM (z := (X, s)), foldValue_map hM hI]

/-- **The inflection of a face.** -/
theorem foldInflection_map (s : ExtSimplex m) :
    foldInflection σ' s = foldInflection σ (ExtSimplex.map f s) := by
  have e : IsFoldInflection σ' s = IsFoldInflection σ (ExtSimplex.map f s) :=
    funext fun X ↦ propext (isFoldInflection_map hM hI)
  classical
  exact congrArg (fun P : ℝ → Prop ↦ if h : ∃ X, P X then h.choose else 0) e

end Faces

section Cut

omit hn hc
variable {σ' : PBordSimplex 0 (n + 1) (k + (n + 1)) K l} {J : ∀ i, IntSimplex (K i) l}
  (hM : σ'.M = σ.M ∩ Prod.snd ⁻¹' boxFamily J) {z : ℝ × ExtSimplex l}
include hM

/-- A point of the fold of a family cut down is one of the family. -/
theorem foldPoints_subset_of_inter_box : foldPoints σ' z ⊆ foldPoints σ z := fun y ⟨hy, hf, hX⟩ ↦ by
  rw [hM] at hy
  refine ⟨hy.1, ?_, hX⟩
  simpa only [IsFoldTangent, hM, verticalSpace_inter_box σ.M _ hy.2] using hf

include hn hc

/-- **Cutting down keeps the point of the fold.** -/
theorem foldPoint_of_inter_box (hz : z.1 ∈ foldSet σ' z.2) : foldPoint σ' z = foldPoint σ z :=
  (hc.foldPoint_eq hn (foldPoints_subset_of_inter_box hM (foldPoint_mem hz))).symm

/-- An element of the fold is one of the family cut down exactly when its point is in the boxes,
and near it the values are then the same. -/
theorem mem_foldSet_inter_box_iff {s : ExtSimplex l} {X : ℝ} (hX : X ∈ foldSet σ s) :
    (X ∈ foldSet σ' s ↔ (foldPoint σ (X, s), s) ∈ boxFamily J) ∧
      (X ∈ foldSet σ' s →
        (fun Y ↦ foldValue σ' (Y, s)) =ᶠ[𝓝 X] fun Y ↦ foldValue σ (Y, s)) := by
  have key : ∀ Y ∈ foldSet σ s, (foldPoint σ (Y, s), s) ∈ boxFamily J →
      foldPoint σ (Y, s) ∈ foldPoints σ' (Y, s) := fun Y hY hbox ↦ by
    obtain ⟨hy, hf, hYp⟩ := foldPoint_mem (z := (Y, s)) hY
    refine ⟨hM ▸ ⟨hy, hbox⟩, ?_, hYp⟩
    simpa only [IsFoldTangent, hM, verticalSpace_inter_box σ.M
      (x := ((0 : Fin 0 → ℝ), foldPoint σ (Y, s), s)) _ hbox] using hf
  have hmem : X ∈ foldSet σ' s → (foldPoint σ (X, s), s) ∈ boxFamily J := fun h ↦ by
    have h' := (foldPoint_mem (z := (X, s)) h).1
    rw [hM, foldPoint_of_inter_box hn hc hM (z := (X, s)) h] at h'
    exact h'.2
  refine ⟨⟨hmem, fun h ↦ ⟨_, key X hX h⟩⟩, fun h ↦ ?_⟩
  obtain ⟨M, dom, φ, F, sh, hMσ, hch, hx⟩ := hc.exists_chart hn hX
  set r : ℝ → (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) := fun Y ↦ (Pi.single p Y, s.1)
  have hr : Continuous r :=
    (continuous_single (A := fun _ : Fin (n + 1) ↦ ℝ) p).prodMk continuous_const
  have hbox : IsOpen {y : Fin (k + (n + 1)) → ℝ | (y, s) ∈ boxFamily J} := by
    have e : {y : Fin (k + (n + 1)) → ℝ | (y, s) ∈ boxFamily J} =
        univ.pi fun i ↦ Ioo ((J i).a 0 s) ((J i).b (Fin.last _) s) :=
      ext fun y ↦ ⟨fun h i _ ↦ h i, fun h i ↦ h i trivial⟩
    rw [e]
    exact isOpen_set_pi finite_univ fun i _ ↦ isOpen_Ioo
  have hφ : ContinuousAt (φ ∘ r) X :=
    ContinuousAt.comp (g := φ) (f := r)
      (hch.contDiffOn.continuousOn.continuousAt (hch.isOpen.mem_nhds hx)) hr.continuousAt
  filter_upwards [hr.continuousAt.preimage_mem_nhds (hch.isOpen.mem_nhds hx),
    hφ.preimage_mem_nhds (hbox.mem_nhds (by
      rw [mem_ofPred_eq, comp_apply, ← (hch.foldPoint_single hn hc hMσ hx).2.1]
      exact hmem h))] with Y hY hYbox
  obtain ⟨hYf, hYp, -⟩ := hch.foldPoint_single hn hc hMσ hY
  have hY' : Y ∈ foldSet σ' s := ⟨_, key Y hYf (by rw [hYp]; exact hYbox)⟩
  rw [foldValue, dif_pos hY']
  exact (hc.foldValue_eq_last hn (foldPoints_subset_of_inter_box hM hY'.some_mem)).symm

/-- **Cutting down keeps the inflection** when its point stays. -/
theorem foldInflection_of_inter_box {s : ExtSimplex l} {X : ℝ} (hX : IsFoldInflection σ s X)
    (hbox : (foldPoint σ (X, s), s) ∈ boxFamily J) :
    IsFoldInflection σ' s X ∧ foldInflection σ' s = X := by
  have key : ∀ {Z}, Z ∈ foldSet σ' s → iteratedDeriv 2 (fun Y ↦ foldValue σ' (Y, s)) Z =
      iteratedDeriv 2 (fun Y ↦ foldValue σ (Y, s)) Z := fun {Z} hZ ↦
    Filter.EventuallyEq.iteratedDeriv_eq 2 ((mem_foldSet_inter_box_iff hn hc hM
      (X := Z) ⟨_, foldPoints_subset_of_inter_box hM (foldPoint_mem hZ)⟩).2 hZ)
  have hX' := (mem_foldSet_inter_box_iff hn hc hM hX.1).1.2 hbox
  have hi : IsFoldInflection σ' s X := ⟨hX', (key hX').trans hX.2⟩
  obtain ⟨hZ, hZ₂⟩ := isFoldInflection_foldInflection hi
  exact ⟨hi, hc.eq_of_isFoldInflection hn
    ⟨⟨_, foldPoints_subset_of_inter_box hM (foldPoint_mem hZ)⟩, (key hZ).symm.trans hZ₂⟩ hX⟩

end Cut

end TangleGeneral.Higher
