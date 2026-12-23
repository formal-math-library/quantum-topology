import Canon.TangleGeneral.Generation.Proofs.StepLocal.MemberMiddle
import Canon.TangleGeneral.Generation.Proofs.StepLocal.StableExtrema
import Canon.TangleGeneral.Higher.Proofs.StepLocal.PatchNear

/-!
# Morse patches are open along families

Let the points of a family which lie in a continuously moving closed box be a closed set there.
Then near each parameter they lie in any open set which holds those of the member at it, and so,
patches carrying to nearby parameters, the parameters whose members have an aligned Morse patch on
the box form an open set.  For a family of members of tangles the box between the centres of the
outer intervals is such a box.

## Main results

* `TangleGeneral.Higher.eventually_forall_box_mem`: the points in the boxes nearby.
* `TangleGeneral.Higher.isOpen_setOf_hasMorsePatchOn`: openness.
* `TangleGeneral.Higher.isOpen_setOf_hasMorsePatchOn_centredBox`: the families of members.
-/

open Set Filter Canon.Bordism HigherBord
open TangleGeneral.Generation (memberTimes continuous_lo_hi lo_lt_hi_member
  eventually_notMem_part isFibrewiseSubmanifold_memberTimes)
open scoped ContDiff Topology

noncomputable section

namespace TangleGeneral.Higher

section Box

variable {d : ℕ} {P : Type} [TopologicalSpace P] {S : Set ((Fin d → ℝ) × P)}
  {a b : P → Fin d → ℝ}

/-- The points of a member in its box form a compact set when the others have a neighbourhood
without points of the family. -/
theorem isCompact_slice_inter_box {x : P}
    (hS : ∀ y ∈ Icc (a x) (b x), (y, x) ∉ S → ∀ᶠ p in 𝓝 (y, x), p ∉ S) :
    IsCompact ({y | (y, x) ∈ S} ∩ Icc (a x) (b x)) := by
  refine isCompact_Icc.of_isClosed_subset (closure_subset_iff_isClosed.1 fun y hy ↦ ?_)
    inter_subset_right
  have hyb : y ∈ Icc (a x) (b x) := isClosed_Icc.closure_subset (closure_mono inter_subset_right hy)
  refine ⟨by_contra fun h ↦ ?_, hyb⟩
  obtain ⟨U, hU, hUo, hyU⟩ :=
    eventually_nhds_iff.1 ((Continuous.prodMk_left x).tendsto y |>.eventually (hS y hyb h))
  obtain ⟨z, hzU, hz⟩ := mem_closure_iff.1 hy U hUo hyU
  exact hU z hzU hz.1

/-- **The points in the boxes nearby** lie in an open set which holds those in the box. -/
theorem eventually_forall_box_mem (ha : Continuous a) (hb : Continuous b) {x : P}
    (hS : ∀ y ∈ Icc (a x) (b x), (y, x) ∉ S → ∀ᶠ p in 𝓝 (y, x), p ∉ S)
    {W : Set ((Fin d → ℝ) × P)} (hW : IsOpen W)
    (hxW : ∀ y ∈ Icc (a x) (b x), (y, x) ∈ S → (y, x) ∈ W) :
    ∀ᶠ s in 𝓝 x, ∀ y ∈ Icc (a s) (b s), (y, s) ∈ S → (y, s) ∈ W := by
  have hall : ∀ y ∈ Icc (a x - 1) (b x + 1),
      ∀ᶠ p in 𝓝 (x, y), p.2 ∈ Icc (a p.1) (b p.1) → (p.2, p.1) ∈ S → (p.2, p.1) ∈ W := by
    intro y _
    have hsw : Tendsto Prod.swap (𝓝 (x, y)) (𝓝 (y, x)) := continuous_swap.tendsto (x, y)
    by_cases hy : y ∈ Icc (a x) (b x)
    · by_cases hyS : (y, x) ∈ S
      · exact (hsw.eventually (hW.mem_nhds (hxW y hy hyS))).mono fun p hp _ _ ↦ hp
      · exact (hsw.eventually (hS y hy hyS)).mono fun p hp _ h ↦ absurd h hp
    · rcases not_and_or.1 hy with hy | hy
      all_goals obtain ⟨i, hi⟩ := not_forall.1 hy
      · exact eventually_of_mem ((isOpen_lt (f := fun p : P × (Fin d → ℝ) ↦ p.2 i)
          (g := fun p ↦ a p.1 i) (by fun_prop) (by fun_prop)).mem_nhds (not_le.1 hi))
            fun p hp h _ ↦ absurd (h.1 i) (not_le.2 hp)
      · exact eventually_of_mem ((isOpen_lt (f := fun p : P × (Fin d → ℝ) ↦ b p.1 i)
          (g := fun p ↦ p.2 i) (by fun_prop) (by fun_prop)).mem_nhds (not_le.1 hi))
            fun p hp h _ ↦ absurd (h.2 i) (not_le.2 hp)
  have hin : ∀ᶠ s in 𝓝 x, ∀ i, a x i - 1 < a s i ∧ b s i < b x i + 1 :=
    eventually_all.2 fun i ↦
      (((continuous_apply i).comp ha).continuousAt.eventually
        (lt_mem_nhds (sub_one_lt (a x i)))).and
      (((continuous_apply i).comp hb).continuousAt.eventually
        (gt_mem_nhds (lt_add_one (b x i))))
  filter_upwards [isCompact_Icc.eventually_forall_of_forall_eventually
    (P := fun s y ↦ y ∈ Icc (a s) (b s) → (y, s) ∈ S → (y, s) ∈ W) hall, hin]
    with s hs hi y hy hyS
  exact hs y ⟨fun i ↦ (hi i).1.le.trans (hy.1 i), fun i ↦ (hy.2 i).trans (hi i).2.le⟩ hy hyS

end Box

section Patch

variable {k n j : ℕ} {P : Type} [MetricSpace P]

/-- **Patches on moving boxes are open** along a continuous family of submanifolds. -/
theorem isOpen_setOf_hasMorsePatchOn {S : Set ((Fin (k + (n + 1)) → ℝ) × P)}
    {a b : P → Fin (k + (n + 1)) → ℝ} (ha : Continuous a) (hb : Continuous b)
    (hfam : IsFibrewiseSubmanifold (n + 1) S)
    (hS : ∀ x, ∀ y ∈ Icc (a x) (b x), (y, x) ∉ S → ∀ᶠ p in 𝓝 (y, x), p ∉ S) :
    IsOpen {x | HasMorsePatchOn j {y | (y, x) ∈ S} (Icc (a x) (b x))} := by
  refine isOpen_iff_mem_nhds.2 fun x hx ↦ ?_
  obtain ⟨A, hA, hxA, dom, φ, F, hc⟩ := hx.exists_isMorseChart_near hfam
    (isCompact_slice_inter_box (hS x)) (fun y hy ↦ hy.1) inter_subset_right
  filter_upwards [eventually_forall_box_mem ha hb (hS x) hA fun y hy hyS ↦ hxA y ⟨hyS, hy⟩]
    with s hs
  exact ⟨{y | (y, s) ∈ A}, (fun q : (Fin (n + 1) → ℝ) × Unit ↦ (q.1, s)) ⁻¹' dom,
    fun q ↦ φ (q.1, s), fun q ↦ F (q.1, s), hA.preimage (Continuous.prodMk_left s),
    fun y hy ↦ hs y hy.2 hy.1,
    hc.pullback (continuous_const (y := s) : Continuous fun _ : Unit ↦ s)⟩

variable {m : ℕ} {K : Fin (k + n + 1) → ℕ} {v : P → FamilyMember (k + n + 1) 1 K}

/-- The centred box of a member is a closed box. -/
theorem centredBox_eq_Icc (μ : FamilyMember (k + n + 1) 1 K) :
    centredBox μ.lo μ.hi = Icc (fun i ↦ (μ.lo i 0 + μ.hi i 0) / 2)
      fun i ↦ (μ.lo i (Fin.last _) + μ.hi i (Fin.last _)) / 2 :=
  pi_univ_Icc _ _

/-- The centred box lies inside the box of a member of a family. -/
theorem mem_Ioo_of_mem_centredBox (hv : IsMemberFamily m v) (x : P) {y : Fin (k + n + 1) → ℝ}
    (hy : y ∈ centredBox (v x).lo (v x).hi) (i : Fin (k + n + 1)) :
    y i ∈ Ioo ((v x).lo i 0) ((v x).hi i (Fin.last _)) := by
  have h₀ := (lo_lt_hi_member hv x i 0).1
  have h₁ := (lo_lt_hi_member hv x i (Fin.last _)).1
  exact ⟨lt_of_lt_of_le (by linarith) (hy i trivial).1,
    lt_of_le_of_lt (hy i trivial).2 (by linarith)⟩

/-- **Patches on the centred boxes are open along families of members without heights.** -/
theorem isOpen_setOf_hasMorsePatchOn_centredBox (hv : IsMemberFamily (n + 1) v)
    (h0 : ∀ s, ∀ e ∈ (v s).part 0, e.1 = 0) :
    IsOpen {x | HasMorsePatchOn (k := k) (n := n) j {y | (y, x) ∈ memberTimes v}
      (centredBox (v x).lo (v x).hi)} := by
  simp only [centredBox_eq_Icc]
  refine isOpen_setOf_hasMorsePatchOn (k := k) (n := n) (S := memberTimes v)
    (continuous_pi fun i ↦
      ((continuous_lo_hi hv i 0).1.add (continuous_lo_hi hv i 0).2).div_const _)
    (continuous_pi fun i ↦
      ((continuous_lo_hi hv i _).1.add (continuous_lo_hi hv i _).2).div_const _)
    (isFibrewiseSubmanifold_memberTimes hv h0) fun x y hy h ↦ ?_
  have hι : Continuous fun p : (Fin (k + n + 1) → ℝ) × P ↦
      ((((0 : ℕ → ℝ), p.1) : Canon.Bordism.Ambient (k + n + 1)), p.2) := by fun_prop
  exact hι.tendsto (y, x) |>.eventually
    (eventually_notMem_part hv h fun i ↦
      mem_Ioo_of_mem_centredBox hv x ((centredBox_eq_Icc (v x)).symm ▸ hy) i)

end Patch

end TangleGeneral.Higher
