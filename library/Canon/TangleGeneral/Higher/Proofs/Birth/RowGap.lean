import Canon.TangleGeneral.Higher.Proofs.Birth.NewLegPoints

/-!
# The gaps of a birth and the rates of its rows

The rows are the directions read by the coordinates before the axis.  Over a span inside the fold
its points avoid every interval other than those of the last time, so some gap is kept from them;
the gaps kept are open in the parameters and contain the smaller ones, and one is kept on one side
of each interval.  With a gap and a bound, the rates at which the outer intervals of the rows
shrink below both are open, contain the smaller ones and exist.

## Main definitions

* `TangleGeneral.Higher.IsNarrowRow k n p r`: the rows.
* `TangleGeneral.Higher.IsRowGap σ lo hi s g`: a gap kept by the fold over a span.
* `TangleGeneral.Higher.IsRowRate I g ρ s R`: a rate small against a gap and a bound.

## Main results

* `TangleGeneral.Higher.exists_isRowGap`, `isOpen_setOf_isRowGap`, `convex_setOf_isRowGap`,
  `isRowGap_map`: gaps can be chosen.
* `TangleGeneral.Higher.IsRowGap.side`, `IsRowGap.outer`: what a gap gives.
* `TangleGeneral.Higher.exists_isRowRate`, `isOpen_setOf_isRowRate`: rates can be chosen.
-/

open Set Filter HigherBord
open scoped ContDiff Topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n l : ℕ} {p : Fin (n + 1)} {K : Fin (k + (n + 1)) → ℕ}

/-- **The rows**: the horizontal directions with a time read by the coordinates before the axis. -/
def IsNarrowRow (k n : ℕ) (p : Fin (n + 1)) (r : Fin (k + (n + 1))) : Prop :=
  k ≤ (r : ℕ) ∧ (r : ℕ) + 1 < k + n ∧ k + n ≤ (r : ℕ) + ((p : ℕ) + 1)

instance (k n : ℕ) (p : Fin (n + 1)) : DecidablePred (IsNarrowRow k n p) :=
  fun _ ↦ inferInstanceAs (Decidable (_ ∧ _))

/-- A row is neither the axis nor the last time. -/
theorem IsNarrowRow.ne {r : Fin (k + (n + 1))} (h : IsNarrowRow k n p r) :
    r ≠ axisDir k n ∧ r ≠ Fin.last (k + n) := by
  obtain ⟨-, h, -⟩ := h
  constructor <;> intro e <;> have := congrArg Fin.val e <;> simp [axisDir] at this <;> omega

/-- A row reads a coordinate before the axis. -/
theorem IsNarrowRow.exists_coord {r : Fin (k + (n + 1))} (h : IsNarrowRow k n p r) :
    ∃ i : Fin (n + 1), i < p ∧ (p : ℕ) + 1 ≤ n + i ∧ (r : ℕ) = k + n + i - ((p : ℕ) + 1) := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  refine ⟨⟨(r : ℕ) + ((p : ℕ) + 1) - (k + n), by omega⟩, Fin.lt_def.2 ?_, ?_, ?_⟩ <;>
    simp only <;> omega

/-- Over a span the points of the fold keep the gap from the intervals other than those of the
last time. -/
def IsRowGap (σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l)
    (lo hi : ExtSimplex l → ℝ) (s : ExtSimplex l) (g : ℝ) : Prop :=
  0 < g ∧ ∀ X ∈ Icc (lo s) (hi s), ∀ r, r ≠ Fin.last (k + n) → ∀ j,
    foldPoint σ (X, s) r + g < (σ.I r).a j s ∨ (σ.I r).b j s + g < foldPoint σ (X, s) r

/-- The rate shrinks the outer intervals of the rows below a gap and a bound. -/
def IsRowRate (p : Fin (n + 1)) (I : ∀ i, IntSimplex (K i) l) (g ρ : ℝ) (s : ExtSimplex l)
    (R : ℝ) : Prop :=
  R ∈ Ioo (0 : ℝ) 1 ∧
    ∀ r, IsNarrowRow k n p r → R * ((I r).b (Fin.last _) s - (I r).a 0 s) < min g ρ

/-- **A gap is on one side along the axis**: a continuous function on an interval which keeps a gap
from an interval keeps it on one side. -/
theorem forall_left_or_forall_right {K : Set ℝ} (hK : IsPreconnected K) {f : ℝ → ℝ}
    (hf : ContinuousOn f K) {a b g : ℝ} (hg : 0 < g) (hab : a ≤ b)
    (h : ∀ X ∈ K, f X + g ≤ a ∨ b + g ≤ f X) :
    (∀ X ∈ K, f X + g ≤ a) ∨ ∀ X ∈ K, b + g ≤ f X := by
  by_contra hne
  push Not at hne
  obtain ⟨⟨X, hX, hXa⟩, Y, hY, hYb⟩ := hne
  have hX' := (h X hX).resolve_left hXa.not_ge
  have hY' := (h Y hY).resolve_right hYb.not_ge
  obtain ⟨Z, hZ, hZe⟩ := hK.intermediate_value hY hX hf
    (show a ∈ Icc (f Y) (f X) from ⟨by linarith, by linarith⟩)
  rcases h Z hZ with e | e <;> linarith

variable {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l} {lo hi : ExtSimplex l → ℝ}
  {s : ExtSimplex l} {g : ℝ}

/-- Smaller gaps are kept. -/
theorem IsRowGap.anti (h : IsRowGap σ lo hi s g) {g' : ℝ} (h₀ : 0 < g') (hle : g' ≤ g) :
    IsRowGap σ lo hi s g' :=
  ⟨h₀, fun X hX r hr j ↦ (h.2 X hX r hr j).imp (fun _ ↦ by linarith) fun _ ↦ by linarith⟩

/-- The gaps kept form a convex set. -/
theorem convex_setOf_isRowGap : Convex ℝ {g | IsRowGap σ lo hi s g} :=
  OrdConnected.convex ⟨fun _ ha _ hb _ hc ↦ hb.anti (ha.1.trans_le hc.1) hc.2⟩

/-- The gap is kept from the outer ends. -/
theorem IsRowGap.outer (hspan : Icc (lo s) (hi s) ⊆ foldSet σ s) (h : IsRowGap σ lo hi s g)
    {X : ℝ} (hX : X ∈ Icc (lo s) (hi s)) {r : Fin (k + (n + 1))} (hr : r ≠ Fin.last (k + n)) :
    (σ.I r).b 0 s + g < foldPoint σ (X, s) r ∧
      foldPoint σ (X, s) r + g < (σ.I r).a (Fin.last _) s := by
  obtain ⟨h₀, h₁⟩ := σ.subset_box _ (foldPoint_mem (z := (X, s)) (hspan hX)).1 r
  dsimp only at h₀ h₁
  exact ⟨(h.2 X hX r hr 0).resolve_left fun e ↦ by linarith [h.1],
    (h.2 X hX r hr _).resolve_right fun e ↦ by linarith [h.1]⟩

variable (hn : 1 ≤ n) (hc : HasMemberCharts σ p) (hlo : Continuous lo) (hhi : Continuous hi)
  (hspan : ∀ s, Icc (lo s) (hi s) ⊆ foldSet σ s) (hle : ∀ s, lo s ≤ hi s)
include hn hc hlo hhi hspan

/-- **A gap is kept on one side of each interval.** -/
theorem IsRowGap.side (h : IsRowGap σ lo hi s g) {r : Fin (k + (n + 1))}
    (hr : r ≠ Fin.last (k + n)) (j : Fin (K r + 1)) :
    (∀ X ∈ Icc (lo s) (hi s), foldPoint σ (X, s) r + g ≤ (σ.I r).a j s) ∨
      ∀ X ∈ Icc (lo s) (hi s), (σ.I r).b j s + g ≤ foldPoint σ (X, s) r := by
  obtain ⟨A, hA, hAe⟩ := hc.exists_contDiff_axis hn hlo hhi hspan
  refine forall_left_or_forall_right isPreconnected_Icc
    (((continuous_apply r).comp (hA.continuous.comp
      (Continuous.prodMk_left s.1))).continuousOn.congr fun X hX ↦ ?_)
    h.1 ((σ.I r).lt j s).le fun X hX ↦ (h.2 X hX r hr j).imp le_of_lt le_of_lt
  exact (congrFun (hAe s X hX) r).symm

include hle

/-- A gap kept strictly, at the size zero as well, is kept nearby. -/
theorem eventually_rowGap (h : ∀ X ∈ Icc (lo s) (hi s), ∀ r, r ≠ Fin.last (k + n) → ∀ j,
    foldPoint σ (X, s) r + g < (σ.I r).a j s ∨ (σ.I r).b j s + g < foldPoint σ (X, s) r) :
    ∀ᶠ q : ExtSimplex l × ℝ in 𝓝 (s, g), ∀ X ∈ Icc (lo q.1) (hi q.1), ∀ r,
      r ≠ Fin.last (k + n) → ∀ j, foldPoint σ (X, q.1) r + q.2 < (σ.I r).a j q.1 ∨
        (σ.I r).b j q.1 + q.2 < foldPoint σ (X, q.1) r := by
  obtain ⟨A, hA, hAe⟩ := hc.exists_contDiff_axis hn hlo hhi hspan
  have hsub : ∀ (q : ExtSimplex l), ∀ τ ∈ Icc (0 : ℝ) 1,
      lo q + τ * (hi q - lo q) ∈ Icc (lo q) (hi q) := fun q τ hτ ↦ by
    constructor <;> nlinarith [hle q, hτ.1, hτ.2]
  have hev : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ᶠ z : (ExtSimplex l × ℝ) × ℝ in 𝓝 ((s, g), τ),
      ∀ r, r ≠ Fin.last (k + n) → ∀ j,
        A (lo z.1.1 + z.2 * (hi z.1.1 - lo z.1.1), z.1.1.1) r + z.1.2 < (σ.I r).a j z.1.1 ∨
        (σ.I r).b j z.1.1 + z.1.2 < A (lo z.1.1 + z.2 * (hi z.1.1 - lo z.1.1), z.1.1.1) r := by
    intro τ hτ
    refine eventually_all.2 fun r ↦ ?_
    by_cases hr : r ≠ Fin.last (k + n)
    swap
    · exact Eventually.of_forall fun _ h ↦ absurd h hr
    refine (eventually_all.2 fun j ↦ ?_).mono fun z hz _ ↦ hz
    have hAc : Continuous fun z : (ExtSimplex l × ℝ) × ℝ ↦
        A (lo z.1.1 + z.2 * (hi z.1.1 - lo z.1.1), z.1.1.1) r :=
      ((continuous_apply r).comp hA.continuous).comp (by fun_prop)
    have hg : Continuous fun z : (ExtSimplex l × ℝ) × ℝ ↦ z.1.2 :=
      continuous_snd.comp continuous_fst
    have ha := ((σ.I r).continuous_a j).comp
      (continuous_fst.comp continuous_fst : Continuous fun z : (ExtSimplex l × ℝ) × ℝ ↦ z.1.1)
    have hb := ((σ.I r).continuous_b j).comp
      (continuous_fst.comp continuous_fst : Continuous fun z : (ExtSimplex l × ℝ) × ℝ ↦ z.1.1)
    rcases h _ (hsub s τ hτ) r hr j with e | e <;> rw [← hAe s _ (hsub s τ hτ)] at e
    · exact ((hAc.add hg).continuousAt.eventually_lt ha.continuousAt (x₀ := ((s, g), τ)) e).mono
        fun _ ↦ Or.inl
    · exact ((hb.add hg).continuousAt.eventually_lt hAc.continuousAt (x₀ := ((s, g), τ)) e).mono
        fun _ ↦ Or.inr
  filter_upwards [isCompact_Icc.eventually_forall_of_forall_eventually
    (P := fun (q : ExtSimplex l × ℝ) (τ : ℝ) ↦ ∀ r, r ≠ Fin.last (k + n) → ∀ j,
      A (lo q.1 + τ * (hi q.1 - lo q.1), q.1.1) r + q.2 < (σ.I r).a j q.1 ∨
      (σ.I r).b j q.1 + q.2 < A (lo q.1 + τ * (hi q.1 - lo q.1), q.1.1) r) hev] with q hq
  intro X hX r hr j
  obtain ⟨τ, hτ, rfl⟩ : ∃ τ ∈ Icc (0 : ℝ) 1, lo q.1 + τ * (hi q.1 - lo q.1) = X := by
    rw [← segment_eq_Icc (hle q.1), segment_eq_image'] at hX
    exact hX
  rw [← hAe q.1 _ (hsub q.1 τ hτ)]
  exact hq τ hτ r hr j

/-- **Keeping a gap is open.** -/
theorem isOpen_setOf_isRowGap :
    IsOpen {q : ExtSimplex l × ℝ | IsRowGap σ lo hi q.1 q.2} :=
  isOpen_iff_eventually.2 fun q hq ↦ by
    filter_upwards [eventually_rowGap hn hc hlo hhi hspan hle hq.2,
      continuous_snd.continuousAt.eventually (lt_mem_nhds hq.1)] with z h₁ h₂
    exact ⟨h₂, h₁⟩

/-- **Some gap is kept.** -/
theorem exists_isRowGap : ∃ g, IsRowGap σ lo hi s g := by
  have h : ∀ X ∈ Icc (lo s) (hi s), ∀ r, r ≠ Fin.last (k + n) → ∀ j,
      foldPoint σ (X, s) r + 0 < (σ.I r).a j s ∨ (σ.I r).b j s + 0 < foldPoint σ (X, s) r := by
    intro X hX r hr j
    obtain ⟨hy, hf, -⟩ := foldPoint_mem (z := (X, s)) (hspan s hX)
    simpa only [add_zero, not_and_or, not_le] using hf.notMem_interval hn hy hr j
  obtain ⟨g, hg, h₀⟩ := ((((Continuous.prodMk_right s).tendsto (0 : ℝ)).eventually
    (eventually_rowGap hn hc hlo hhi hspan hle h)).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ))) |>.exists
  exact ⟨g, h₀, hg⟩

omit hn hc hlo hhi hspan hle

/-- **The gaps of a face.** -/
theorem isRowGap_map {m : ℕ} {τ : PBordSimplex 0 (n + 1) (k + (n + 1)) K m}
    {f : Fin (m + 1) → Fin (l + 1)} (hM : τ.M = Total.map f ⁻¹' σ.M)
    (hI : τ.I = fun i ↦ (σ.I i).spatial f) {lo' hi' : ExtSimplex m → ℝ} {t : ExtSimplex m}
    (hlo' : lo' t = lo (ExtSimplex.map f t)) (hhi' : hi' t = hi (ExtSimplex.map f t)) :
    IsRowGap τ lo' hi' t g ↔ IsRowGap σ lo hi (ExtSimplex.map f t) g := by
  simp only [IsRowGap, hlo', hhi', foldPoint_map hM, hI]
  exact Iff.rfl

variable {I : ∀ i, IntSimplex (K i) l} {ρ R : ℝ}

/-- Smaller rates are small enough. -/
theorem IsRowRate.anti (h : IsRowRate p I g ρ s R) {R' : ℝ} (h₀ : 0 < R') (hle : R' ≤ R) :
    IsRowRate p I g ρ s R' :=
  ⟨⟨h₀, hle.trans_lt h.1.2⟩, fun r hr ↦ (mul_le_mul_of_nonneg_right hle (sub_nonneg.2
    (((I r).lt 0 s).le.trans ((I r).b_mono 0 _ (Fin.zero_le _) s)))).trans_lt (h.2 r hr)⟩

/-- The rates which are small enough form a convex set. -/
theorem convex_setOf_isRowRate : Convex ℝ {R | IsRowRate p I g ρ s R} :=
  OrdConnected.convex ⟨fun _ ha _ hb _ hc ↦ hb.anti (ha.1.1.trans_le hc.1) hc.2⟩

/-- **Being small enough is open.** -/
theorem isOpen_setOf_isRowRate {g ρ : ExtSimplex l → ℝ} (hg : Continuous g) (hρ : Continuous ρ) :
    IsOpen {q : ExtSimplex l × ℝ | IsRowRate p I (g q.1) (ρ q.1) q.1 q.2} := by
  simp only [IsRowRate, ofPred_and, ofPred_forall]
  exact (isOpen_Ioo.preimage continuous_snd).inter (isOpen_iInter_of_finite fun r ↦
    isOpen_iInter_of_finite fun _ ↦ isOpen_lt (continuous_snd.mul
      ((((I r).continuous_b _).comp continuous_fst).sub
        (((I r).continuous_a 0).comp continuous_fst)))
      ((hg.min hρ).comp continuous_fst))

/-- **Some rate is small enough.** -/
theorem exists_isRowRate (hg : 0 < g) (hρ : 0 < ρ) : ∃ R, IsRowRate p I g ρ s R := by
  have h : ∀ r, ∀ᶠ R : ℝ in 𝓝 0, R * ((I r).b (Fin.last _) s - (I r).a 0 s) < min g ρ :=
    fun r ↦ (continuous_mul_const _).continuousAt.eventually_lt continuousAt_const
      (by simp [hg, hρ])
  obtain ⟨R, hR, h₀, h₁⟩ := (((eventually_all.2 h).filter_mono nhdsWithin_le_nhds).and
    (Ioo_mem_nhdsGT (zero_lt_one (α := ℝ)))).exists
  exact ⟨R, ⟨h₀, h₁⟩, fun r _ ↦ hR r⟩

end TangleGeneral.Higher
