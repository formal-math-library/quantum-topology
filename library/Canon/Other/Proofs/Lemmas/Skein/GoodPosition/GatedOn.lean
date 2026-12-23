import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.Graph
import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.SlabExists
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Strands in gates are graphs

Strands that run transversally through disjoint gates, one at a level in each gate at most, meet the
same gates at all levels of the interval, and are there the graphs of smooth data.
-/

noncomputable section

open Set Filter Bundle Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {n m N : ℕ}

/-- Over the strip the strands run transversally through the gates, one at a level in each gate at
most. -/
structure IsGatedOn (b : LevelBand F) (a c : ℝ) (gate : Fin N → Set ℂ) (γ : Strands F n m) :
    Prop where
  isOpen_gate : ∀ j, IsOpen (gate j)
  convex_gate : ∀ j, Convex ℝ (gate j)
  disjoint_gate : Pairwise (Disjoint on gate)
  height_mem : ∀ j, ∀ P ∈ gate j, P.im ∈ Ioo (0 : ℝ) 1
  covered : ∀ k, ∀ s ∈ times k, (γ k s).proj.1 ∈ b.strip a c →
    (coordVelocity b (γ k) s).1 ≠ 0 ∧ ∃ j, (b.coords (γ k s)).1.2 ∈ gate j
  separated : ∀ k k', ∀ s ∈ times k, ∀ s' ∈ times k', ∀ j, (γ k s).proj.1 ∈ b.strip a c →
    (γ k' s').proj.1 ∈ b.strip a c → (b.coords (γ k s)).1.2 ∈ gate j →
    (b.coords (γ k' s')).1.2 ∈ gate j → b.level (γ k s).proj.1 = b.level (γ k' s').proj.1 →
    SameTime k s k' s'

/-- A strand of `γ` passes the gate at the level `x`. -/
def Hits (b : LevelBand F) (γ : Strands F n m) (g : Set ℂ) (x : ℝ) : Prop :=
  ∃ k, ∃ s ∈ times k, (γ k s).proj.1 ∈ b.range ∧ b.level (γ k s).proj.1 = x ∧
    (b.coords (γ k s)).1.2 ∈ g

variable {γ : Strands F n m} {b : LevelBand F}

/-- Near a transversal time a strand is parametrised by the level. -/
lemma exists_level_branch (hT : IsTangle γ) {k : Fin n ⊕ Fin m} {s : ℝ} (hs : s ∈ times k)
    (hr : (γ k s).proj.1 ∈ b.range) (hv : (coordVelocity b (γ k) s).1 ≠ 0) :
    s ∈ innerTimes k ∧ ∃ g : ℝ → ℝ, ContDiffAt ℝ ∞ g (b.level (γ k s).proj.1) ∧
      g (b.level (γ k s).proj.1) = s ∧
      deriv g (b.level (γ k s).proj.1) * (coordVelocity b (γ k) s).1 = 1 ∧
      ∀ᶠ z in 𝓝 (b.level (γ k s).proj.1), g z ∈ innerTimes k ∧ (γ k (g z)).proj.1 ∈ b.range ∧
        b.level (γ k (g z)).proj.1 = z := by
  have hi := hT.mem_innerTimes hs (b.isInteriorPoint hr)
  refine ⟨hi, ?_⟩
  have hd := b.contDiffAt_coords_comp (hT.contMDiffAt hi) hr
  set f : ℝ → ℝ := fun u => (b.coords (γ k u)).1.1
  set d : ℝ := (coordVelocity b (γ k) s).1
  have hf : HasDerivAt f d s :=
    (ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt s
      (hd.fst.differentiableAt (by simp)).hasDerivAt
  set L : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 d hv)
  have hL : HasFDerivAt f (L : ℝ →L[ℝ] ℝ) s := hf.hasFDerivAt.congr_fderiv (by ext; simp [L])
  have hfs : ContDiffAt ℝ ∞ f s := hd.fst.fst
  set g := hfs.localInverse hL (by simp)
  have hg : ContDiffAt ℝ ∞ g (f s) := hfs.to_localInverse hL (by simp)
  have hg0 : g (f s) = s := hfs.localInverse_apply_image hL (by simp)
  have hfg : ∀ᶠ z in 𝓝 (f s), f (g z) = z :=
    (hfs.hasStrictFDerivAt' hL (by simp)).eventually_right_inverse
  refine ⟨g, hg, hg0, ?_, ?_⟩
  · have h₂ : HasDerivAt f d (g (f s)) := hg0.symm ▸ hf
    have h₁ : HasDerivAt (f ∘ g) (d * deriv g (f s)) (f s) :=
      h₂.comp (f s) (hg.differentiableAt (by simp)).hasDerivAt
    have h₃ := h₁.unique ((hasDerivAt_id (f s)).congr_of_eventuallyEq hfg)
    rw [mul_comm]
    exact h₃
  · have hc : ContinuousAt g (f s) := hg.continuousAt
    have h₁ : ∀ᶠ z in 𝓝 (f s), g z ∈ innerTimes k :=
      hc.eventually_mem ((isOpen_innerTimes k).mem_nhds (by rw [hg0]; exact hi))
    have hp : ContinuousAt (fun u => (γ k u).proj.1) s :=
      (contMDiffAt_proj_comp (hT.contMDiffAt hi)).continuousAt.fst
    have h₂ : ∀ᶠ z in 𝓝 (f s), (γ k (g z)).proj.1 ∈ b.range :=
      (ContinuousAt.comp (g := fun u => (γ k u).proj.1) (by rw [hg0]; exact hp) hc).eventually_mem
        (by rw [comp_apply, hg0]; exact b.isOpen_range.mem_nhds hr)
    filter_upwards [h₁, h₂, hfg] with z h h' h''
    exact ⟨h, h', h''⟩

variable {a c : ℝ} {gate : Fin N → Set ℂ}

/-- The gates met are the same at all levels inside. -/
lemma IsGatedOn.hits_iff (h : IsGatedOn b a c gate γ) (hT : IsTangle γ) (j : Fin N) {x y : ℝ}
    (hx : x ∈ Ioo a c) (hy : y ∈ Ioo a c) : Hits b γ (gate j) x ↔ Hits b γ (gate j) y := by
  have hopen : ∀ z ∈ Ioo a c, Hits b γ (gate j) z → ∀ᶠ u in 𝓝 z, Hits b γ (gate j) u := by
    rintro z hz ⟨k, s, hs, hr, rfl, hj⟩
    obtain ⟨hv, -⟩ := h.covered k s hs (b.mem_strip.2 ⟨hr, Ioo_subset_Icc_self hz⟩)
    obtain ⟨hi, g, hg, hg0, -, hev⟩ := exists_level_branch hT hs hr hv
    have hc : ContinuousAt (fun u => (b.coords (γ k (g u))).1.2) (b.level (γ k s).proj.1) :=
      ContinuousAt.comp (g := fun u => (b.coords (γ k u)).1.2)
        (by rw [hg0]; exact (b.contDiffAt_coords_comp (hT.contMDiffAt hi) hr).continuousAt.fst.snd)
        hg.continuousAt
    filter_upwards [hev, hc.eventually_mem ((h.isOpen_gate j).mem_nhds (by rw [hg0]; exact hj))]
      with u ⟨hu, hur, hul⟩ hug
    exact ⟨k, g u, innerTimes_subset_times k hu, hur, hul, hug⟩
  have hclosed : ∀ a₁ c₁, a < a₁ → c₁ < c → IsClosed {z ∈ Icc a₁ c₁ | Hits b γ (gate j) z} := by
    intro a₁ c₁ ha hc
    set T : Fin n ⊕ Fin m → Set ℝ := fun k => {s ∈ Icc (0 : ℝ) 1 | (γ k s).proj.1 ∈ b.strip a₁ c₁}
    have hcont : ∀ k, ContinuousOn (fun s => (γ k s).proj.1) (Icc (0 : ℝ) 1) := fun k => by
      have : ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞ (γ k) (Icc (0 : ℝ) 1) := by
        rcases k with i | i
        · exact (hT.loops.smooth i).contMDiffOn
        · exact hT.smooth i
      exact continuous_fst.comp_continuousOn
        ((FiberBundle.continuous_proj _ _).comp_continuousOn this.continuousOn)
    have hTc : ∀ k, IsCompact (T k) := fun k => isCompact_Icc.of_isClosed_subset
      ((hcont k).preimage_isClosed_of_isClosed isClosed_Icc (b.isClosed_strip a₁ c₁))
      fun s hs => hs.1
    have hco : ∀ k, ContinuousOn (fun s => (b.coords (γ k s)).1) (T k) := fun k s hs => by
      have hr := b.strip_subset_range _ _ hs.2
      exact (b.contDiffAt_coords_comp (hT.contMDiffAt (hT.mem_innerTimes
        (Icc_subset_times k hs.1) (b.isInteriorPoint hr))) hr).continuousAt.fst.continuousWithinAt
    set U : Set ℂ := ⋃ i ∈ {i | i ≠ j}, gate i
    have hU : IsOpen U := isOpen_biUnion fun i _ => h.isOpen_gate i
    set Tj : Fin n ⊕ Fin m → Set ℝ := fun k => T k ∩ (fun s => (b.coords (γ k s)).1.2) ⁻¹' Uᶜ
    have hTj : ∀ k, IsCompact (Tj k) := fun k => (hTc k).of_isClosed_subset
      ((continuous_snd.comp_continuousOn (hco k)).preimage_isClosed_of_isClosed (hTc k).isClosed
        hU.isClosed_compl) inter_subset_left
    have he : {z ∈ Icc a₁ c₁ | Hits b γ (gate j) z} =
        ⋃ k, (fun s => (b.coords (γ k s)).1.1) '' Tj k := by
      ext z
      simp only [mem_iUnion, mem_image]
      constructor
      · rintro ⟨hz, k, s, hs, hr, rfl, hj⟩
        obtain ⟨s₀, hs₀, hst⟩ := exists_sameTime_mem_Icc hs
        have he := hT.eq_of_sameTime hst
        rw [he] at hr hz hj ⊢
        refine ⟨k, s₀, ⟨⟨hs₀, b.mem_strip.2 ⟨hr, hz⟩⟩, ?_⟩, rfl⟩
        simp only [U, mem_preimage, mem_compl_iff, mem_iUnion, not_exists]
        exact fun i hi hm => (h.disjoint_gate hi).notMem_of_mem_left hm hj
      · rintro ⟨k, s, ⟨⟨hs, hm⟩, hnU⟩, rfl⟩
        obtain ⟨hr, hl⟩ := b.mem_strip.1 hm
        refine ⟨hl, k, s, Icc_subset_times k hs, hr, rfl, ?_⟩
        obtain ⟨-, i, hi⟩ := h.covered k s (Icc_subset_times k hs) (b.strip_mono ha.le hc.le hm)
        obtain rfl : i = j :=
          by_contra fun hne => hnU (mem_biUnion (show i ∈ {i | i ≠ j} from hne) hi)
        exact hi
    rw [he]
    exact isClosed_iUnion_of_finite fun k =>
      ((hTj k).image_of_continuousOn
        (continuous_fst.comp_continuousOn ((hco k).mono inter_subset_left))).isClosed
  refine (isPreconnected_Ioo.induction₂ (fun u w => Hits b γ (gate j) u ↔ Hits b γ (gate j) w)
    (fun z hz => ?_) (fun u w z _ _ _ h₁ h₂ => h₁.trans h₂) (fun u w _ _ h₁ => h₁.symm) hx hy)
  by_cases hhit : Hits b γ (gate j) z
  · filter_upwards [nhdsWithin_le_nhds (hopen z hz hhit)] with u hu
    exact iff_of_true hhit hu
  · obtain ⟨a₁, ha₁, haz⟩ := exists_between hz.1
    obtain ⟨c₁, hzc, hc₁⟩ := exists_between hz.2
    filter_upwards [nhdsWithin_le_nhds (Icc_mem_nhds haz hzc), nhdsWithin_le_nhds
      ((hclosed a₁ c₁ ha₁ hc₁).isOpen_compl.mem_nhds fun hm => hhit hm.2)] with u hu hu'
    exact iff_of_false hhit fun hh => hu' ⟨hu, hh⟩

/-- **Strands in gates**: over a smaller interval they are graphs with places in the gates. -/
theorem IsGatedOn.exists_graph (h : IsGatedOn b a c gate γ) (hT : IsTangle γ) {a₁ c₁ : ℝ}
    (ha : a < a₁) (hac : a₁ < c₁) (hc : c₁ < c) :
    ∃ (N' : ℕ) (G : GraphData N') (o : Fin N' → Fin N), Injective o ∧ G.IsProper a₁ c₁ ∧
      IsGraphOn b a₁ c₁ γ G ∧ ∀ i, ∀ x ∈ Icc a₁ c₁, G.place i x ∈ gate (o i) := by
  classical
  have hm₀ : a₁ ∈ Ioo a c := ⟨ha, hac.trans hc⟩
  set e := Fintype.equivFin {j // Hits b γ (gate j) a₁}
  set o : Fin (Fintype.card {j // Hits b γ (gate j) a₁}) → Fin N := fun i => (e.symm i).1
  have ho : Injective o := Subtype.val_injective.comp e.symm.injective
  have hhit : ∀ i x, x ∈ Ioo a c → Hits b γ (gate (o i)) x := fun i x hx =>
    (h.hits_iff hT (o i) hm₀ hx).1 (e.symm i).2
  set ξ : Fin (Fintype.card {j // Hits b γ (gate j) a₁}) → ℝ → (ℝ × ℂ) × (ℝ × ℂ) := fun i x =>
    if hx : x ∈ Ioo a c then
      b.coords (γ (hhit i x hx).choose (hhit i x hx).choose_spec.choose) else 0 with hξ
  have hpoint : ∀ i x, x ∈ Ioo a c → ∀ k, ∀ s ∈ times k, (γ k s).proj.1 ∈ b.range →
      b.level (γ k s).proj.1 = x → (b.coords (γ k s)).1.2 ∈ gate (o i) →
      ξ i x = b.coords (γ k s) := fun i x hx k s hs hr hl hj => by
    obtain ⟨hs₀, hr₀, hl₀, hj₀⟩ := (hhit i x hx).choose_spec.choose_spec
    simp only [hξ, dif_pos hx]
    exact congrArg b.coords (hT.eq_of_sameTime (h.separated _ _ _ hs _ hs₀ _
      (b.mem_strip.2 ⟨hr, hl ▸ Ioo_subset_Icc_self hx⟩)
      (b.mem_strip.2 ⟨hr₀, by rw [hl₀]; exact Ioo_subset_Icc_self hx⟩) hj hj₀ (hl.trans hl₀.symm)))
  have hmem : ∀ i x, x ∈ Ioo a c → ∃ k, ∃ s ∈ times k, (γ k s).proj.1 ∈ b.range ∧
      b.level (γ k s).proj.1 = x ∧ (b.coords (γ k s)).1.2 ∈ gate (o i) ∧
      ξ i x = b.coords (γ k s) := fun i x hx => by
    obtain ⟨k, s, hs, hr, hl, hj⟩ := hhit i x hx
    exact ⟨k, s, hs, hr, hl, hj, hpoint i x hx k s hs hr hl hj⟩
  have hlocal : ∀ i x, x ∈ Ioo a c → ContDiffAt ℝ ∞ (ξ i) x ∧
      residual 1 (deriv (fun u => (ξ i u).1.2) x) (ξ i x).2 ≠ 0 := by
    intro i x hx
    obtain ⟨k, s, hs, hr, hl, hj, hξx⟩ := hmem i x hx
    have hm := b.mem_strip.2 ⟨hr, hl ▸ Ioo_subset_Icc_self hx⟩
    obtain ⟨hv, -⟩ := h.covered k s hs hm
    obtain ⟨hi, g, hg, hg0, hg1, hev⟩ := exists_level_branch hT hs hr hv
    rw [hl] at hg hg0 hg1 hev
    have hd := b.contDiffAt_coords_comp (hT.contMDiffAt hi) hr
    have hco : ContDiffAt ℝ ∞ (fun u => b.coords (γ k (g u))) x :=
      ContDiffAt.comp x (g := fun u => b.coords (γ k u)) (by rw [hg0]; exact hd) hg
    have hgate : ∀ᶠ z in 𝓝 x, (b.coords (γ k (g z))).1.2 ∈ gate (o i) :=
      hco.continuousAt.fst.snd.eventually_mem
        ((h.isOpen_gate _).mem_nhds (by show (b.coords (γ k (g x))).1.2 ∈ _; rw [hg0]; exact hj))
    have heq : ξ i =ᶠ[𝓝 x] fun u => b.coords (γ k (g u)) := by
      filter_upwards [isOpen_Ioo.eventually_mem hx, hev, hgate] with z hz ⟨hz₁, hz₂, hz₃⟩ hz₄
      exact hpoint i z hz k _ (innerTimes_subset_times k hz₁) hz₂ hz₃ hz₄
    refine ⟨hco.congr_of_eventuallyEq heq, ?_⟩
    set v := coordVelocity b (γ k) s
    have hp : HasDerivAt (fun u => (b.coords (γ k u)).1.2) v.2 (g x) := by
      rw [hg0]
      exact (ContinuousLinearMap.snd ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt s
        (hd.fst.differentiableAt (by simp)).hasDerivAt
    have hP : HasDerivAt (fun u => (b.coords (γ k (g u))).1.2) (deriv g x • v.2) x :=
      hp.scomp x (hg.differentiableAt (by simp)).hasDerivAt
    rw [(show (fun u => (ξ i u).1.2) =ᶠ[𝓝 x] _ from
      heq.mono fun u hu => congrArg (fun q => q.1.2) hu).deriv_eq, hP.deriv, hξx]
    have hne : residual v.1 v.2 (b.coords (γ k s)).2 ≠ 0 :=
      residual_ne_zero hv ((b.linearIndependent_curve_iff (hT.contMDiffAt hi) hr).2
        (hT.independent hi))
    convert hne using 1
    simp only [residual, div_one, smul_smul]
    rw [show ((b.coords (γ k s)).2.1 * deriv g x) = (b.coords (γ k s)).2.1 / v.1 by
      rw [eq_div_iff hv, mul_assoc, hg1, mul_one]]
  obtain ⟨δ, hδ, hδa, hδc⟩ : ∃ δ > (0 : ℝ), a < a₁ - δ ∧ c₁ + δ < c := ⟨min (a₁ - a) (c - c₁) / 2,
    by have := lt_min (sub_pos.2 ha) (sub_pos.2 hc); positivity,
    by linarith [min_le_left (a₁ - a) (c - c₁), sub_pos.2 ha],
    by linarith [min_le_right (a₁ - a) (c - c₁), sub_pos.2 hc]⟩
  set χ : ContDiffBump ((a₁ + c₁) / 2) :=
    ⟨(c₁ - a₁) / 2 + δ / 2, (c₁ - a₁) / 2 + δ, by linarith, by linarith⟩
  have hsmooth : ∀ i, ContDiff ℝ ∞ fun x => χ x • ξ i x := fun i =>
    contDiff_iff_contDiffAt.2 fun x => by
      by_cases hx : x ∈ Ioo a c
      · exact χ.contDiffAt.smul (hlocal i x hx).1
      · have hout : x ∉ tsupport (χ : ℝ → ℝ) := fun hm => hx (by
          rw [χ.tsupport_eq, Metric.mem_closedBall, Real.dist_eq, abs_le] at hm
          obtain ⟨h₁, h₂⟩ : -((c₁ - a₁) / 2 + δ) ≤ x - (a₁ + c₁) / 2 ∧
            x - (a₁ + c₁) / 2 ≤ (c₁ - a₁) / 2 + δ := hm
          exact ⟨by linarith, by linarith⟩)
        refine (contDiffAt_const (c := (0 : (ℝ × ℂ) × (ℝ × ℂ)))).congr_of_eventuallyEq ?_
        filter_upwards [(isClosed_tsupport _).isOpen_compl.eventually_mem hout] with z hz
        simp [image_eq_zero_of_notMem_tsupport hz]
  have hone : ∀ x ∈ Ioo (a₁ - δ / 2) (c₁ + δ / 2), χ x = 1 := fun x hx =>
    χ.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      show -((c₁ - a₁) / 2 + δ / 2) ≤ x - (a₁ + c₁) / 2 ∧
        x - (a₁ + c₁) / 2 ≤ (c₁ - a₁) / 2 + δ / 2
      constructor <;> linarith [hx.1, hx.2])
  let G : GraphData (Fintype.card {j // Hits b γ (gate j) a₁}) :=
    ⟨fun i x => (χ x • ξ i x).1.2, fun i x => (χ x • ξ i x).2⟩
  have hIcc : ∀ x ∈ Icc a₁ c₁, x ∈ Ioo (a₁ - δ / 2) (c₁ + δ / 2) ∧ x ∈ Ioo a c := fun x hx =>
    ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩
  have hG : ∀ i, ∀ x ∈ Icc a₁ c₁, G.place i x = (ξ i x).1.2 ∧ G.vector i x = (ξ i x).2 :=
    fun i x hx => by simp [G, hone x (hIcc x hx).1]
  have hgate : ∀ i, ∀ x ∈ Icc a₁ c₁, G.place i x ∈ gate (o i) := fun i x hx => by
    obtain ⟨k, s, -, -, -, hj, hξx⟩ := hmem i x (hIcc x hx).2
    rw [(hG i x hx).1, hξx]
    exact hj
  refine ⟨_, G, o, ho, ⟨fun i => (hsmooth i).fst.snd, fun i => (hsmooth i).snd,
    fun x hx i j (he : G.place i x = G.place j x) => ho (by_contra fun hne =>
      (h.disjoint_gate hne).notMem_of_mem_left (hgate i x hx) (by rw [he]; exact hgate j x hx)),
    fun i x hx => h.height_mem _ _ (hgate i x hx),
    fun i x hx => ?_⟩, ⟨fun k s hs hm => ?_, fun i x hx => ?_⟩, hgate⟩
  · rw [(show G.place i =ᶠ[𝓝 x] fun u => (ξ i u).1.2 from
      (isOpen_Ioo.eventually_mem (hIcc x hx).1).mono fun z hz => by simp [G, hone z hz]).deriv_eq,
      (hG i x hx).2]
    exact (hlocal i x (hIcc x hx).2).2
  · obtain ⟨hr, hl⟩ := b.mem_strip.1 hm
    have hm' := b.strip_mono ha.le hc.le hm
    obtain ⟨hv, j, hj⟩ := h.covered k s hs hm'
    refine ⟨hv, ?_⟩
    have hj₁ : Hits b γ (gate j) a₁ :=
      (h.hits_iff hT j (hIcc _ hl).2 hm₀).1 ⟨k, s, hs, hr, rfl, hj⟩
    refine ⟨e ⟨j, hj₁⟩, ?_⟩
    have hξx := hpoint (e ⟨j, hj₁⟩) _ (hIcc _ hl).2 k s hs hr rfl (by simpa [o] using hj)
    obtain ⟨h₁, h₂⟩ := hG (e ⟨j, hj₁⟩) _ hl
    rw [GraphData.coordsAt, h₁, h₂, hξx]
    rfl
  · obtain ⟨k, s, hs, hr, hl, -, hξx⟩ := hmem i x (hIcc x hx).2
    refine ⟨k, s, hs, hr, ?_⟩
    obtain ⟨h₁, h₂⟩ := hG i x hx
    rw [GraphData.coordsAt, h₁, h₂, hξx, ← hl]
    rfl

end Canon.Skein
