/-
The squeeze of space at the handles of a plumbing.
-/
import Canon.Trisection.Proofs.Evaluation.SquareSqueeze

/-!
# Squeezing space at the handles

In the charts of a plumbing the shadows of the points are squeezed, towards the second axis below
the level and towards the first one above it; the heights stay.

## Main definitions

* `HandleCalculus.PlumbingCharts.squeeze`: the squeeze at a strength.

## Main results

* `HandleCalculus.PlumbingCharts.squeeze_of_over`: in a chart it is the squeeze of the square.
* `HandleCalculus.PlumbingCharts.injective_squeeze`: it is injective.
* `HandleCalculus.IsPlumbed.contDiff_squeeze_curve`: it keeps curves of plumbed links smooth.
-/

noncomputable section

open Set Function Filter
open scoped ContDiff Topology

namespace HandleCalculus

open Canon.Link (planeCross)

namespace PlumbingCharts

variable {n : ℕ} (P : PlumbingCharts n)

/-- A closed square of half side below three lies in the domains of the charts. -/
theorem closedSquare_subset {r : ℝ} (hr : r < 3) : closedSquare r ⊆ openSquare 3 := fun _ hz =>
  ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, by linarith [hz.2.1], by linarith [hz.2.2]⟩

/-- Coordinates in the square of half side two. -/
theorem mem_closedSquare_iff {r : ℝ} {z : ℝ × ℝ} :
    z ∈ closedSquare r ↔ |z.1| ≤ r ∧ |z.2| ≤ r := by
  rw [closedSquare, mem_prod, mem_Icc, mem_Icc, abs_le, abs_le]

/-- A chart is injective on its domain. -/
theorem injOn_map (i : Fin n) : InjOn (P.map i) (openSquare 3) := fun a ha b hb h => by
  rw [← P.inv_map i a ha, h, P.inv_map i b hb]

/-- The image of a closed square is compact. -/
theorem isCompact_image (i : Fin n) (r : ℝ) : IsCompact (P.map i '' closedSquare r) :=
  (isCompact_Icc.prod isCompact_Icc).image (P.contDiff_map i).continuous

/-- The derivative of a chart is injective. -/
theorem injective_fderiv_map (i : Fin n) {z : ℝ × ℝ} (hz : z ∈ openSquare 3) :
    Injective (fderiv ℝ (P.map i) z) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have hd := P.det_pos i z hz
  set A := fderiv ℝ (P.map i) z (1, 0)
  set B := fderiv ℝ (P.map i) z (0, 1)
  have hv' : v.1 • A + v.2 • B = 0 := by
    rw [← map_smul, ← map_smul, ← map_add, ← hv]
    congr 1
    ext <;> simp
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hv'
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    Prod.fst_zero, Prod.snd_zero] at h1 h2
  rw [planeCross] at hd
  ext
  · exact (mul_eq_zero.1 (show (A.1 * B.2 - A.2 * B.1) * v.1 = 0 by
      linear_combination B.2 * h1 - B.1 * h2)).resolve_left hd.ne'
  · exact (mul_eq_zero.1 (show (A.1 * B.2 - A.2 * B.1) * v.2 = 0 by
      linear_combination A.1 * h2 - A.2 * h1)).resolve_left hd.ne'

/-- The map of the plane that squeezes at the handle `i`. -/
def planeSqueeze (u : ℝ) (i : Fin n) (b : Bool) (x : ℝ × ℝ) : ℝ × ℝ :=
  open Classical in
  if x ∈ P.map i '' closedSquare 2 then P.map i (squareSqueeze u b (P.inv i x)) else x

/-- In the image of the domain it is the squeeze of the square. -/
theorem planeSqueeze_map (u : ℝ) (i : Fin n) (b : Bool) {z : ℝ × ℝ} (hz : z ∈ openSquare 3) :
    P.planeSqueeze u i b (P.map i z) = P.map i (squareSqueeze u b z) := by
  rw [planeSqueeze, P.inv_map i z hz]
  split_ifs with h
  · rfl
  · have h2 : z ∉ closedSquare 2 := fun h' => h (mem_image_of_mem _ h')
    rw [mem_closedSquare_iff, not_and_or, not_le, not_le] at h2
    rw [squareSqueeze_of_le u b (h2.imp (fun h => by linarith) fun h => by linarith)]

/-- Outside the square of half side two nothing moves. -/
theorem planeSqueeze_of_notMem (u : ℝ) (i : Fin n) (b : Bool) {x : ℝ × ℝ}
    (hx : x ∉ P.map i '' closedSquare 2) : P.planeSqueeze u i b x = x := by
  rw [planeSqueeze, if_neg hx]

/-- The squeeze of the plane is smooth, jointly in the strength. -/
theorem contDiff_planeSqueeze (i : Fin n) (b : Bool) :
    ContDiff ℝ ∞ (uncurry fun u => P.planeSqueeze u i b) := by
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  by_cases hp : p.2 ∈ P.map i '' openSquare 3
  · have hinv : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ => P.inv i q.2) p :=
      ((P.contDiffOn_inv i).contDiffAt ((P.isOpen_image i).mem_nhds hp)).comp p contDiffAt_snd
    refine ((P.contDiff_map i).contDiffAt.comp p ((contDiff_squareSqueeze b).contDiffAt.comp p
      (contDiffAt_fst.prodMk hinv))).congr_of_eventuallyEq ?_
    filter_upwards [(continuous_snd.tendsto p).eventually ((P.isOpen_image i).mem_nhds hp)]
      with q hq
    obtain ⟨z, hz, hzq⟩ := hq
    show P.planeSqueeze q.1 i b q.2 = P.map i (squareSqueeze q.1 b (P.inv i q.2))
    rw [← hzq, P.planeSqueeze_map q.1 i b hz, P.inv_map i z hz]
  · have hp' : p.2 ∉ P.map i '' closedSquare 2 := fun h =>
      hp (image_mono (closedSquare_subset (by norm_num)) h)
    refine contDiffAt_snd.congr_of_eventuallyEq ?_
    filter_upwards [(continuous_snd.tendsto p).eventually
      ((P.isCompact_image i 2).isClosed.isOpen_compl.mem_nhds hp')] with q hq
    exact P.planeSqueeze_of_notMem q.1 i b hq

variable {u : ℝ}

/-- The squeeze keeps the square of half side two. -/
theorem squareSqueeze_mem (hu : u ∈ Ico (0 : ℝ) 1) (b : Bool) {z : ℝ × ℝ}
    (hz : z ∈ closedSquare 2) : squareSqueeze u b z ∈ closedSquare 2 := by
  rw [mem_closedSquare_iff] at hz ⊢
  exact ⟨(abs_squareSqueeze_le hu b z).1.trans hz.1, (abs_squareSqueeze_le hu b z).2.trans hz.2⟩

/-- The squeeze of space: the shadow moves at the handles, the height stays. -/
def squeeze (u : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  open Classical in
  x + ∑ i, !₂[(P.planeSqueeze u i (decide (P.level i < x 2)) (x 0, x 1)).1 - x 0,
    (P.planeSqueeze u i (decide (P.level i < x 2)) (x 0, x 1)).2 - x 1, 0]

/-- The squeeze keeps heights. -/
theorem squeeze_height (u : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : P.squeeze u x 2 = x 2 := by
  simp [squeeze]

/-- No squeeze at the strength zero. -/
theorem squeeze_zero (x : EuclideanSpace ℝ (Fin 3)) : P.squeeze 0 x = x := by
  classical
  have h : ∀ i b y, P.planeSqueeze 0 i b y = y := fun i b y => by
    rw [planeSqueeze]
    split_ifs with hy
    · obtain ⟨z, hz, rfl⟩ := hy
      rw [P.inv_map i z (closedSquare_subset (by norm_num) hz), squareSqueeze_zero]
    · rfl
  ext j
  fin_cases j <;> simp [squeeze, h]

/-- Off all charts nothing moves. -/
theorem squeeze_of_notMem (u : ℝ) {x : EuclideanSpace ℝ (Fin 3)} (hx : ∀ i, x ∉ P.over i 2) :
    P.squeeze u x = x := by
  classical
  have h : ∀ i b, P.planeSqueeze u i b (x 0, x 1) = (x 0, x 1) := fun i b =>
    P.planeSqueeze_of_notMem u i b (hx i)
  ext j
  fin_cases j <;> simp [squeeze, h]

/-- Over the square of a handle the shadow is squeezed there. -/
theorem shadow_squeeze_of_over (u : ℝ) {i : Fin n} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ P.over i 2) : (P.squeeze u x 0, P.squeeze u x 1) =
      P.planeSqueeze u i (decide (P.level i < x 2)) (x 0, x 1) := by
  classical
  have h : ∀ i' ≠ i, ∀ b, P.planeSqueeze u i' b (x 0, x 1) = (x 0, x 1) := fun i' hi b =>
    P.planeSqueeze_of_notMem u i' b fun h' => disjoint_left.1 (P.disjoint hi) h' hx
  simp only [squeeze]
  rw [Finset.sum_eq_single i (fun i' _ hi => by
    ext j
    fin_cases j <;> simp [h i' hi]) (by simp)]
  ext <;> simp

/-- In coordinates the shadow is squeezed by the squeeze of the square. -/
theorem squeeze_of_over (u : ℝ) {i : Fin n} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ P.over i 2) : (P.squeeze u x 0, P.squeeze u x 1) =
      P.map i (squareSqueeze u (decide (P.level i < x 2)) (P.coord i x)) := by
  obtain ⟨z, hz, hzx⟩ := hx
  rw [shadow_squeeze_of_over P u ⟨z, hz, hzx⟩, coord, ← hzx,
    P.planeSqueeze_map u i _ (closedSquare_subset (by norm_num) hz),
    P.inv_map i z (closedSquare_subset (by norm_num) hz)]

/-- Coordinates of a point over a square. -/
theorem coord_mem {r : ℝ} (hr : r < 3) {i : Fin n} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ P.over i r) :
    P.coord i x ∈ closedSquare r ∧ P.map i (P.coord i x) = (x 0, x 1) := by
  obtain ⟨z, hz, hzx⟩ := hx
  rw [coord, ← hzx, P.inv_map i z (closedSquare_subset hr hz)]
  exact ⟨hz, rfl⟩

/-- The squeeze keeps points over a square over it. -/
theorem squeeze_mem_over (hu : u ∈ Ico (0 : ℝ) 1) {i : Fin n} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ P.over i 2) : P.squeeze u x ∈ P.over i 2 :=
  ⟨_, squareSqueeze_mem hu _ (P.coord_mem (by norm_num) hx).1, (P.squeeze_of_over u hx).symm⟩

/-- The squeeze is injective. -/
theorem injective_squeeze (hu : u ∈ Ico (0 : ℝ) 1) : Injective (P.squeeze u) := by
  intro x y h
  have h2 : x 2 = y 2 := by rw [← P.squeeze_height u x, h, P.squeeze_height]
  by_cases hx : ∃ i, x ∈ P.over i 2
  · obtain ⟨i, hxi⟩ := hx
    have hmem := P.squeeze_mem_over hu hxi
    rw [h] at hmem
    have hyi : y ∈ P.over i 2 := by
      by_contra hc
      by_cases hy : ∃ i', y ∈ P.over i' 2
      · obtain ⟨i', hyi'⟩ := hy
        refine disjoint_left.1 (P.disjoint fun e : i = i' => hc (e ▸ hyi')) hmem
          (P.squeeze_mem_over hu hyi')
      · rw [P.squeeze_of_notMem u (not_exists.1 hy)] at hmem
        exact hc hmem
    have e := (P.squeeze_of_over u hxi).symm.trans (h ▸ P.squeeze_of_over u hyi)
    obtain ⟨hqx, hmx⟩ := P.coord_mem (by norm_num) hxi
    obtain ⟨hqy, hmy⟩ := P.coord_mem (by norm_num) hyi
    rw [h2] at e
    have e' := injective_squareSqueeze hu _ (P.injOn_map i
      (closedSquare_subset (by norm_num) (squareSqueeze_mem hu _ hqx))
      (closedSquare_subset (by norm_num) (squareSqueeze_mem hu _ hqy)) e)
    obtain ⟨e0, e1⟩ := Prod.ext_iff.1 (hmx.symm.trans ((congrArg (P.map i) e').trans hmy))
    ext j
    fin_cases j
    exacts [e0, e1, h2]
  · rw [P.squeeze_of_notMem u (not_exists.1 hx)] at h
    by_cases hy : ∃ i, y ∈ P.over i 2
    · obtain ⟨i, hyi⟩ := hy
      exact absurd (h ▸ P.squeeze_mem_over hu hyi) (not_exists.1 hx i)
    · rwa [P.squeeze_of_notMem u (not_exists.1 hy)] at h

end PlumbingCharts

namespace IsPlumbed

variable {n : ℕ} {P : PlumbingCharts n} {M : Canon.Link} (h : IsPlumbed P M)
include h

/-- Near a parameter the squeeze of a component is a fixed map of the plane on its shadow. -/
theorem eventually_squeeze_eq (j : Fin M.numComponents) (t : ℝ) :
    ∀ᶠ s in 𝓝 t, ∀ i, M.curve j s ∈ P.over i 2 →
      (P.level i < M.curve j s 2 ↔ P.level i < M.curve j t 2) := by
  refine eventually_all.2 fun i => ?_
  have hc : Continuous (M.curve j) := (M.smooth j).continuous
  have hsh : Continuous (M.shadow j) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp hc).prodMk
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp hc)
  have hz : Continuous fun s => M.curve j s 2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp hc
  by_cases hi : M.curve j t ∈ P.over i 2
  · rcases (h.level_ne i j t hi).lt_or_gt with hl | hl
    · filter_upwards [hz.continuousAt.eventually (eventually_lt_nhds hl)] with s hs _
      exact iff_of_false hs.asymm hl.asymm
    · filter_upwards [hz.continuousAt.eventually (eventually_gt_nhds hl)] with s hs _
      exact iff_of_true hs hl
  · filter_upwards [hsh.continuousAt.eventually
      ((P.isCompact_image i 2).isClosed.isOpen_compl.mem_nhds hi)] with s hs hs'
    exact absurd hs' hs

/-- The squeeze of a component is smooth, jointly in the strength. -/
theorem contDiff_squeeze_curve (j : Fin M.numComponents) :
    ContDiff ℝ ∞ (uncurry fun u t => P.squeeze u (M.curve j t)) := by
  classical
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  let F : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun q => M.curve j q.2 + ∑ i,
    !₂[(P.planeSqueeze q.1 i (decide (P.level i < M.curve j p.2 2)) (M.shadow j q.2)).1 -
        M.curve j q.2 0,
      (P.planeSqueeze q.1 i (decide (P.level i < M.curve j p.2 2)) (M.shadow j q.2)).2 -
        M.curve j q.2 1, 0]
  have hc : ∀ l : Fin 3, ContDiff ℝ ∞ fun q : ℝ × ℝ => M.curve j q.2 l := fun l =>
    ((EuclideanSpace.proj (𝕜 := ℝ) l).contDiff.comp (M.smooth j)).comp contDiff_snd
  have hF : ContDiff ℝ ∞ F := by
    refine ((M.smooth j).comp contDiff_snd).add (ContDiff.sum fun i _ => ?_)
    have hp := (P.contDiff_planeSqueeze i (decide (P.level i < M.curve j p.2 2))).comp
      (contDiff_fst.prodMk ((hc 0).prodMk (hc 1)))
    refine contDiff_euclidean.2 fun l => ?_
    fin_cases l
    · exact hp.fst.sub (hc 0)
    · exact hp.snd.sub (hc 1)
    · exact contDiff_const
  refine hF.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [(continuous_snd.tendsto p).eventually (h.eventually_squeeze_eq j p.2)]
    with q hq
  refine congrArg (M.curve j q.2 + ·) (Finset.sum_congr rfl fun i _ => ?_)
  by_cases hi : M.curve j q.2 ∈ P.over i 2
  · rw [decide_eq_decide.2 (hq i hi)]
    rfl
  · have e : ∀ b, P.planeSqueeze q.1 i b (M.curve j q.2 0, M.curve j q.2 1) = M.shadow j q.2 :=
      fun b => P.planeSqueeze_of_notMem q.1 i b hi
    have e' : ∀ b, P.planeSqueeze q.1 i b (M.shadow j q.2) = M.shadow j q.2 := e
    simp only [e, e']

/-- The shadow of a squeezed component is immersed. -/
theorem deriv_squeeze_curve {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) (j : Fin M.numComponents) (t : ℝ) :
    deriv (fun s => (P.squeeze u (M.curve j s) 0, P.squeeze u (M.curve j s) 1)) t ≠ 0 := by
  classical
  have hsh : HasDerivAt (M.shadow j) (deriv (M.shadow j) t) t := by
    refine (DifferentiableAt.hasDerivAt ?_)
    exact ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp (M.smooth j)).prodMk
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp
        (M.smooth j))).differentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0) t)
  by_cases hi : ∃ i, M.curve j t ∈ P.over i 2
  · obtain ⟨i, hi⟩ := hi
    obtain ⟨z, hz, hzt⟩ := hi
    have hz3 : z ∈ openSquare 3 := PlumbingCharts.closedSquare_subset (by norm_num) hz
    have hmem : M.shadow j t ∈ P.map i '' openSquare 3 := ⟨z, hz3, hzt⟩
    set b := decide (P.level i < M.curve j t 2)
    -- near the point the shadow is that of the squeeze at this handle
    have hev : ∀ᶠ s in 𝓝 t, (P.squeeze u (M.curve j s) 0, P.squeeze u (M.curve j s) 1) =
        P.planeSqueeze u i b (M.shadow j s) := by
      have hfix : ∀ i' ≠ i, ∀ᶠ s in 𝓝 t, M.curve j s ∉ P.over i' 2 := fun i' hi' =>
        hsh.continuousAt.eventually ((P.isCompact_image i' 2).isClosed.isOpen_compl.mem_nhds
          fun h' => disjoint_left.1 (P.disjoint hi') h' ⟨z, hz, hzt⟩)
      filter_upwards [h.eventually_squeeze_eq j t,
        eventually_all.2 fun i' => eventually_imp_distrib_left.2 (hfix i')] with s hs hs'
      by_cases his : M.curve j s ∈ P.over i 2
      · rw [P.shadow_squeeze_of_over u his, decide_eq_decide.2 (hs i his)]
        rfl
      · rw [P.squeeze_of_notMem u fun i' => if e : i' = i then e ▸ his else hs' i' e]
        exact (P.planeSqueeze_of_notMem u i b his).symm
    have hG : HasFDerivAt (P.planeSqueeze u i b)
        (fderiv ℝ (P.planeSqueeze u i b) (M.shadow j t)) (M.shadow j t) :=
      (((P.contDiff_planeSqueeze i b).comp (contDiff_const.prodMk contDiff_id)).differentiable
        (by simp) _).hasFDerivAt
    rw [((hG.comp_hasDerivAt t hsh).congr_of_eventuallyEq hev).deriv]
    intro h0
    refine h.immersed j t ?_
    -- the squeeze after the chart is the chart after the squeeze of the square
    have hmapd := ((P.contDiff_map i).differentiable (by simp) z).hasFDerivAt
    have hsq : ContDiff ℝ ∞ (squareSqueeze u b) :=
      (contDiff_squareSqueeze b).comp (contDiff_const.prodMk contDiff_id)
    have hsz : squareSqueeze u b z ∈ openSquare 3 :=
      PlumbingCharts.closedSquare_subset (by norm_num) (PlumbingCharts.squareSqueeze_mem hu b hz)
    have e : P.planeSqueeze u i b ∘ P.map i =ᶠ[𝓝 z] P.map i ∘ squareSqueeze u b :=
      Filter.eventuallyEq_of_mem ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hz3)
        fun w hw => P.planeSqueeze_map u i b hw
    have hzt' : P.map i z = M.shadow j t := hzt
    have hL : HasFDerivAt (P.planeSqueeze u i b ∘ P.map i)
        ((fderiv ℝ (P.planeSqueeze u i b) (M.shadow j t)).comp (fderiv ℝ (P.map i) z)) z :=
      HasFDerivAt.comp z (by rwa [hzt']) hmapd
    have hR := (((P.contDiff_map i).differentiable (by simp) _).hasFDerivAt.comp z
      (hsq.differentiable (by simp) z).hasFDerivAt).congr_of_eventuallyEq e
    have hcomp := hL.unique hR
    have hsurj : Surjective (fderiv ℝ (P.map i) z).toLinearMap :=
      LinearMap.injective_iff_surjective.1 (P.injective_fderiv_map i hz3)
    obtain ⟨v, hv⟩ := hsurj (deriv (M.shadow j) t)
    have hv0 : fderiv ℝ (P.map i) (squareSqueeze u b z) (fderiv ℝ (squareSqueeze u b) z v) = 0 := by
      rw [← ContinuousLinearMap.comp_apply, ← hcomp, ContinuousLinearMap.comp_apply]
      exact (congrArg _ hv).trans h0
    rw [← hv, (injective_iff_map_eq_zero _).1 (injective_fderiv_squareSqueeze hu b z) v
      ((injective_iff_map_eq_zero _).1 (P.injective_fderiv_map i hsz) _ hv0)]
    exact map_zero _
  · have hev : ∀ᶠ s in 𝓝 t, (P.squeeze u (M.curve j s) 0, P.squeeze u (M.curve j s) 1) =
        M.shadow j s := by
      filter_upwards [eventually_all.2 fun i : Fin n => hsh.continuousAt.eventually
        ((P.isCompact_image i 2).isClosed.isOpen_compl.mem_nhds (not_exists.1 hi i))] with s hs
      rw [P.squeeze_of_notMem u hs]
      rfl
    rw [(hsh.congr_of_eventuallyEq hev).deriv]
    exact h.immersed j t

end IsPlumbed

end HandleCalculus
