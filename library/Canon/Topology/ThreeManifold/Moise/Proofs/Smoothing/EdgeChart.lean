import Canon.Topology.ThreeManifold.Moise.Proofs.Smoothing.EdgeFan
import Canon.Topology.ThreeManifold.Moise.Proofs.Smoothing.Regular
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Smooth charts along the edges

Along an edge the axial coordinate is that of the vertex map of an end near that end and the
barycentric one in the middle, and the rays of the fan pass through fans from those of one end to
those of the other while the axial coordinate is barycentric.  This gives a regular chart which
near each end is an affine image of its vertex map.  When the ends of the edge have sign zero the
first coordinate of the chart has the sign of the height.

## Main results

* `Manifold3.VertexMaps.exists_edgeChart`
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Manifold3

/-- A smooth step from `0` up to `1` across the interval from `c` to `c + 1 / 8`. -/
def step (c s : ℝ) : ℝ := Real.smoothTransition (8 * (s - c))

theorem contDiff_step (c : ℝ) : ContDiff ℝ ∞ (step c) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))

theorem step_of_le {c s : ℝ} (h : s ≤ c) : step c s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem step_of_ge {c s : ℝ} (h : c + 1 / 8 ≤ s) : step c s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem step_mem_Icc (c s : ℝ) : step c s ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

namespace VertexMaps

open Weights

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {V : Type*}
  [DecidableEq V] {W : Weights M V} (P : VertexMaps W) {v w : V}

/-- An edge has a regular chart on a neighbourhood of its middle part which near each end is a
smooth function of the vertex map of that end, and, for an edge with ends of sign zero, whose
first coordinate has the sign of the height. -/
theorem exists_edgeChart (side : V → SignType) (hvw : v ≠ w) (he : ({v, w} : Finset V) ∈ W.faces) :
    ∃ (φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))) (δ : ℝ),
      0 < δ ∧ δ ≤ 1 / 16 ∧
      φ.source = {p | p ∈ W.openStar {v, w} ∧ W.weight w p ∈ Ioo (1 / 8 : ℝ) (7 / 8) ∧
        1 - W.weight v p - W.weight w p < δ} ∧
      (∀ p ∈ φ.source, W.IsRegularAt φ p) ∧
      (∀ t ∈ W.faces, v ∈ t → w ∈ t → ∃ G : (t → ℝ) → EuclideanSpace ℝ (Fin 3),
        ContDiff ℝ ∞ G ∧ ∀ q ∈ W.closedFace t, φ q = G (W.wt t q)) ∧
      (∀ p ∈ φ.source, W.weight w p < 1 / 4 →
        ∃ T : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ T ∧
          ∀ᶠ q in 𝓝 p, φ q = T (W.linearMapAt (P.pos v) v q)) ∧
      (∀ p ∈ φ.source, 3 / 4 < W.weight w p →
        ∃ T : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ T ∧
          ∀ᶠ q in 𝓝 p, φ q = T (W.linearMapAt (P.pos w) w q)) ∧
      (P.IsSided side → side v = 0 → side w = 0 →
        ∀ p ∈ φ.source, SignType.sign (φ p 0) = SignType.sign (W.height side p)) := by
  classical
  obtain ⟨n, idx, Φ, Ψ', L, L', hL, hL', hΦ, hΨ', hper, hinj, hidxN,
    hrange, hexp, hexp', hconsec, hsided⟩ :=
    P.exists_edgeFans side hvw he
  set N := W.linkOfEdge v w
  choose! sel hsel using hrange
  -- the shears and the rays at the axial coordinate `s`
  let α₀ : V → ℝ := fun i => (Φ (P.pos v i - P.pos v v)).1
  let α₁ : V → ℝ := fun i => (Ψ' (P.pos w i - P.pos w v)).1
  let a : ℝ → V → ℝ := fun s i => (1 - step (1 / 4) s) * α₀ i + step (5 / 8) s * α₁ i
  let Ls : ℝ → ℤ → ℂ := fun s k => (1 - step (7 / 16) s) • L k + step (7 / 16) s • L' k
  let q : ℝ → V → ℂ := fun s i => Complex.exp (Ls s (sel i))
  have hfan : ∀ s, IsFanLog n (Ls s) := fun s =>
    hL.convexCombination hL' (step_mem_Icc _ s)
  have hqidx : ∀ s k, q s (idx k) = Complex.exp (Ls s k) := fun s k =>
    (hfan s).exp_eq_of_dvd (hinj _ _ (hsel _ (hidxN k)))
  have hexp₀ : ∀ i ∈ N, Complex.exp (L (sel i)) = (Φ (P.pos v i - P.pos v v)).2 := fun i hi => by
    rw [hexp, hsel i hi]
  have hexp₁ : ∀ i ∈ N, Complex.exp (L' (sel i)) = (Ψ' (P.pos w i - P.pos w v)).2 := fun i hi => by
    rw [hexp', hsel i hi]
  have ha_mid : ∀ s ∈ Icc (3 / 8 : ℝ) (5 / 8), ∀ i, a s i = 0 := fun s hs i => by
    simp only [a, step_of_ge (show (1 / 4 : ℝ) + 1 / 8 ≤ s by linarith [hs.1]), step_of_le hs.2]
    ring
  have hLs_le : ∀ s ≤ (7 / 16 : ℝ), Ls s = L := fun s hs => by
    funext k
    simp [Ls, step_of_le hs]
  have hLs_ge : ∀ s, (9 / 16 : ℝ) ≤ s → Ls s = L' := fun s hs => by
    funext k
    simp [Ls, step_of_ge (show (7 / 16 : ℝ) + 1 / 8 ≤ s by linarith)]
  have hLs_mem : ∀ s, s < 7 / 16 ∨ 9 / 16 < s →
      ∀ i, HasDerivAt (fun r => q r i) 0 s := fun s hs i => by
    have hconst : ∀ f : ℤ → ℂ, (∀ᶠ r in 𝓝 s, Ls r = f) → HasDerivAt (fun r => q r i) 0 s :=
      fun f hf => (hasDerivAt_const s (Complex.exp (f (sel i)))).congr_of_eventuallyEq
        (hf.mono fun r hr => by simp only [q, hr])
    rcases hs with hs | hs
    · exact hconst L (Filter.Eventually.mono (Iio_mem_nhds hs) fun r hr => hLs_le r (le_of_lt hr))
    · exact hconst L' (Filter.Eventually.mono (Ioi_mem_nhds hs) fun r hr => hLs_ge r (le_of_lt hr))
  have hacd : ∀ i, ContDiff ℝ ∞ fun s => a s i := fun i =>
    ((contDiff_const.sub (contDiff_step _)).mul contDiff_const).add
      ((contDiff_step _).mul contDiff_const)
  have hqcd : ∀ i, ContDiff ℝ ∞ fun s => q s i := fun i =>
    Complex.contDiff_exp.comp (((contDiff_const.sub (contDiff_step _)).smul contDiff_const).add
      ((contDiff_step _).smul contDiff_const))
  -- one bound for the shears and their derivatives
  have hbound : ∀ i, ∃ C : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, |a s i| ≤ C ∧
    |deriv (fun r => a r i) s| ≤ C := by
    intro i
    obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hacd i).continuous.continuousOn (s := Icc (0 : ℝ) 1)
    obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((hacd i).continuous_deriv (by simp)).continuousOn (s := Icc (0 : ℝ) 1)
    exact ⟨max C₁ C₂, fun s hs => ⟨(hC₁ s hs).trans (le_max_left _ _),
      (hC₂ s hs).trans (le_max_right _ _)⟩⟩
  choose C hC using hbound
  obtain ⟨B, hB0, hB⟩ : ∃ B, 0 ≤ B ∧ ∀ i ∈ N, ∀ s ∈ Icc (0 : ℝ) 1,
      |a s i| ≤ B ∧ |deriv (fun r => a r i) s| ≤ B := by
    refine ⟨∑ i ∈ N, |C i|, Finset.sum_nonneg fun i _ => abs_nonneg _, fun i hi s hs => ?_⟩
    have h := Finset.single_le_sum (fun k _ => abs_nonneg (C k)) hi
    exact ⟨((hC i s hs).1.trans (le_abs_self _)).trans h,
      ((hC i s hs).2.trans (le_abs_self _)).trans h⟩
  set δ : ℝ := (64 * (B + 1))⁻¹
  have hδ0 : 0 < δ := by positivity
  have hδB : δ * B ≤ 1 / 64 := by
    rw [inv_mul_le_iff₀ (by positivity)]
    linarith
  have hδ16 : δ ≤ 1 / 16 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    linarith
  set D := {p | p ∈ W.openStar {v, w} ∧ W.weight w p ∈ Ioo (1 / 8 : ℝ) (7 / 8) ∧
    1 - W.weight v p - W.weight w p < δ}
  let e₃ : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℝ × ℂ := Φ
  let f : M → EuclideanSpace ℝ (Fin 3) := fun p => e₃.symm
    (W.weight w p + ∑ i ∈ N, W.weight i p • a (W.weight w p) i,
      ∑ i ∈ N, W.weight i p • q (W.weight w p) i)
  -- the chart is one smooth function of the weights on each tetrahedron at the edge
  let S : (t : Finset V) → Finset t := fun t => Finset.univ.filter fun i => i.1 ∈ N
  let G : (t : Finset V) → w ∈ t → (t → ℝ) → ℝ × ℂ := fun t hw b =>
    (b ⟨w, hw⟩ + ∑ i ∈ S t, b i • a (b ⟨w, hw⟩) i,
      ∑ i ∈ S t, b i • q (b ⟨w, hw⟩) i)
  have hsumN : ∀ {X : Type} [AddCommGroup X] [Module ℝ X] (t : Finset V), t ∈ W.faces →
      v ∈ t → w ∈ t → ∀ p, W.carrier p ⊆ t → ∀ g : V → X,
      ∑ i ∈ N, W.weight i p • g i = ∑ i ∈ S t, W.weight i p • g i := by
    intro X _ _ t ht hv hw p hp g
    simp only [S]
    rw [sum_linkOfEdge ht hv hw hp g, Finset.sum_filter,
      Finset.sum_coe_sort t fun i => if i ∈ N then W.weight i p • g i else 0, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_filter]
    refine and_congr_right fun hi => ⟨fun h => ?_, fun h h' => ?_⟩
    · exact (Finset.mem_union.1 (subset_linkOfEdge ht hv hw hi)).resolve_left h
    · obtain ⟨h1, h2, -⟩ := mem_linkOfEdge.1 h
      simp [h1, h2] at h'
  have hfG : ∀ t ∈ W.faces, ∀ (_ : v ∈ t) (hw : w ∈ t), ∀ p ∈ W.closedFace t,
      f p = e₃.symm (G t hw (W.wt t p)) := fun t ht hv hw p hp => by
    simp only [f, G, wt]
    rw [hsumN t ht hv hw p hp, hsumN t ht hv hw p hp]
  have hGcd : ∀ t hw, ContDiff ℝ ∞ (G t hw) := fun t hw => by
    simp only [G]
    exact ((contDiff_apply ℝ ℝ _).add (ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).smul
      ((hacd i.1).comp (contDiff_apply ℝ ℝ (⟨w, hw⟩ : t))))).prodMk
      (ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).smul
        ((hqcd i.1).comp (contDiff_apply ℝ ℝ (⟨w, hw⟩ : t))))
  -- facts at the points of the domain
  have hmem : ∀ p ∈ D, W.weight w p ∈ Icc (0 : ℝ) 1 ∧
      (∀ i, 0 ≤ W.weight i p) ∧ ∑ i ∈ N, W.weight i p < δ := fun p hp =>
    ⟨⟨W.weight_nonneg w p, weight_le_one w p⟩, fun i => W.weight_nonneg i p, by
      have := sum_linkOfEdge_weight hvw hp.1
      linarith [hp.2.2]⟩
  have hshear : ∀ p ∈ D, ∀ s ∈ Icc (0 : ℝ) 1,
      |∑ i ∈ N, W.weight i p • a s i| ≤ 1 / 64 := by
    intro p hp s hs
    obtain ⟨-, h0, hlt⟩ := hmem p hp
    refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)).trans
      ((Finset.sum_mul N (fun i => W.weight i p) B).symm.trans_le
        ((mul_le_mul_of_nonneg_right hlt.le hB0).trans hδB))
    rw [smul_eq_mul, abs_mul, abs_of_nonneg (h0 i)]
    exact mul_le_mul_of_nonneg_left (hB i hi s hs).1 (h0 i)
  have hinjD : InjOn f D := by
    intro p hp p' hp' h
    obtain ⟨hX, hZ⟩ := Prod.mk.inj (e₃.symm.injective h)
    obtain ⟨hs, h0, hlt⟩ := hmem p hp
    obtain ⟨hs', h0', hlt'⟩ := hmem p' hp'
    set s := W.weight w p with hsdef
    set s' := W.weight w p' with hs'def
    have h1 := abs_le.1 (hshear p hp s hs)
    have h2 := abs_le.1 (hshear p' hp' s' hs')
    -- equal points of one fan have equal weights
    have hfibre : q s = q s' → ∀ i ∈ N, W.weight i p = W.weight i p' := by
      intro hq i hi
      have hpair : ∀ p ∈ W.openStar {v, w}, ∃ k, ∃ b b' : ℝ, 0 ≤ b ∧ 0 ≤ b' ∧
          (∑ j ∈ N, W.weight j p • q s j) =
            (b : ℂ) * Complex.exp (Ls s k) + b' * Complex.exp (Ls s (k + 1)) ∧
          W.weight i p = b • (if idx k = i then (1 : ℝ) else 0) +
            b' • (if idx (k + 1) = i then (1 : ℝ) else 0) := by
        intro p hp
        obtain ⟨x, y, hxy, hsub⟩ :=
          P.exists_edgeAdj hvw (W.carrier_mem p) (hp (by simp)) (hp (by simp))
        obtain ⟨k, hk⟩ := hconsec x y hxy
        obtain ⟨hxv, hxw, -⟩ := mem_linkOfEdge.1 hxy.2.1
        obtain ⟨hyv, hyw, -⟩ := mem_linkOfEdge.1 hxy.2.2.1
        have hset : ({idx k, idx (k + 1)} : Finset V) = {x, y} ∧ idx k ≠ idx (k + 1) := by
          rcases hk with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, h']
          exacts [⟨rfl, hxy.1⟩, ⟨Finset.pair_comm _ _, hxy.1.symm⟩]
        have hsum : ∀ {X : Type} [AddCommGroup X] [Module ℝ X] (g : V → X),
            ∑ j ∈ N, W.weight j p • g j =
              W.weight (idx k) p • g (idx k) + W.weight (idx (k + 1)) p • g (idx (k + 1)) := by
          intro X _ _ g
          rw [sum_linkOfEdge hxy.2.2.2 (by simp) (by simp) hsub g, ← Finset.sum_pair hset.2
            (f := fun j => W.weight j p • g j), hset.1]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext u
          simp
          constructor
          · tauto
          · rintro (rfl | rfl) <;> simp_all
        refine ⟨k, _, _, W.weight_nonneg (idx k) p, W.weight_nonneg (idx (k + 1)) p, ?_, ?_⟩
        · rw [hsum, hqidx, hqidx, Complex.real_smul, Complex.real_smul]
        · have := hsum fun j => if j = i then (1 : ℝ) else 0
          simpa [hi] using this
      obtain ⟨k, b₁, b₂, hb₁, hb₂, he₁, he₂⟩ := hpair p hp.1
      obtain ⟨l, c₁, c₂, hc₁, hc₂, hc, hc'⟩ := hpair p' hp'.1
      rw [he₂, hc']
      refine (hfan s).eq_of_combination hb₁ hb₂ hc₁ hc₂ ?_
        (F := fun j => if idx j = i then (1 : ℝ) else 0) fun j m => by simp only [hper]
      rw [← he₁, ← hc, hZ, hq]
    have hq : q s = q s' ∧ s = s' := by
      by_cases hmid : s ∈ Icc (3 / 8 : ℝ) (5 / 8) ∧ s' ∈ Icc (3 / 8 : ℝ) (5 / 8)
      · have hss : s = s' := by
          simpa [fun i => ha_mid s hmid.1 i, fun i => ha_mid s' hmid.2 i] using hX
        exact ⟨by rw [hss], hss⟩
      · have hq : q s = q s' := by
          rcases not_and_or.1 hmid with hns | hns <;>
            simp only [mem_Icc, not_and_or, not_le] at hns <;>
            rcases hns with hns | hns <;> funext i <;> simp only [q]
          all_goals first
            | rw [hLs_le s (by linarith), hLs_le s' (by linarith)]
            | rw [hLs_ge s (by linarith), hLs_ge s' (by linarith)]
        refine ⟨hq, by_contra fun hne => ?_⟩
        have hw' := hfibre hq
        have hlip : ∀ i ∈ N, |a s' i - a s i| ≤ B * |s' - s| := fun i hi =>
          (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
            (fun r _ => ((hacd i).differentiable (by simp)).differentiableAt)
            (fun r hr => (hB i hi r hr).2) hs hs'
        have heq : s - s' = ∑ i ∈ N, W.weight i p • (a s' i - a s i) := by
          simp only [smul_sub, Finset.sum_sub_distrib]
          rw [Finset.sum_congr rfl (fun i hi => by rw [hw' i hi] :
            ∀ i ∈ N, W.weight i p • a s' i = W.weight i p' • a s' i)]
          linarith
        have h3 : |s - s'| ≤ δ * B * |s' - s| := by
          rw [heq, mul_assoc]
          refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)).trans
            ((Finset.sum_mul N (fun i => W.weight i p) (B * |s' - s|)).symm.trans_le
              (mul_le_mul_of_nonneg_right hlt.le (by positivity)))
          rw [smul_eq_mul, abs_mul, abs_of_nonneg (h0 i)]
          exact mul_le_mul_of_nonneg_left (hlip i hi) (h0 i)
        rw [abs_sub_comm s' s] at h3
        have h4 := abs_pos.2 (sub_ne_zero.2 hne)
        nlinarith
    have hN := hfibre hq.1
    have hv : W.weight v p = W.weight v p' := by
      have h3 := sum_linkOfEdge_weight hvw hp.1
      have h4 := sum_linkOfEdge_weight hvw hp'.1
      rw [Finset.sum_congr rfl hN] at h3
      linarith [hq.2]
    refine W.eq_of_weight p p' fun u => ?_
    rcases eq_or_ne u v with rfl | huv
    · exact hv
    rcases eq_or_ne u w with rfl | huw
    · exact hq.2
    by_cases hu : u ∈ N
    · exact hN u hu
    · have hout : ∀ p ∈ W.openStar {v, w}, W.weight u p = 0 := fun p hp =>
      weight_eq_zero fun h => by
        have := subset_linkOfEdge (v := v) (w := w) (W.carrier_mem p) (hp (by simp)) (hp (by simp))
          h
        simp [huv, huw] at this
        exact hu this
      rw [hout p hp.1, hout p' hp'.1]
  have hDo : IsOpen D := (isOpen_openStar _).inter
    ((isOpen_Ioo.preimage (W.continuous_weight w)).inter (isOpen_lt
      ((continuous_const.sub (W.continuous_weight v)).sub (W.continuous_weight w))
      continuous_const))
  have hf : Continuous f := e₃.symm.continuous.comp
    (((W.continuous_weight w).add (continuous_finsetSum _ fun i _ => (W.continuous_weight i).smul
      ((hacd i).continuous.comp (W.continuous_weight w)))).prodMk
      (continuous_finsetSum _ fun i _ => (W.continuous_weight i).smul
        ((hqcd i).continuous.comp (W.continuous_weight w))))
  have : Nonempty M := by
    obtain ⟨p, -⟩ := W.exists_point _ he (fun _ => (1 / 2 : ℝ)) (fun _ _ => by norm_num)
      (by simp [Finset.sum_pair hvw]; norm_num)
    exact ⟨p⟩
  obtain ⟨φ, hφs, hφf⟩ := Canon.PLSmoothing.exists_openPartialHomeomorph_of_injOn
    (fun x => (Canon.manifoldInterior_eq_univ_of_chartedSpace (n := 3) (M := M)).symm ▸ mem_univ x)
    (fun y => (Canon.manifoldInterior_eq_univ_of_chartedSpace (n := 3)
      (M := EuclideanSpace ℝ (Fin 3))).symm ▸ mem_univ y) hDo hf.continuousOn hinjD
  have hend : ∀ (x : V) (Ω : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℝ × ℂ) (p : M),
      x ∈ ({v, w} : Finset V) → Ω (P.pos x w - P.pos x v) = (1, 0) → p ∈ D →
      (∀ᶠ r in 𝓝 p, ∀ i ∈ N, a (W.weight w r) i = (Ω (P.pos x i - P.pos x v)).1 ∧
        q (W.weight w r) i = (Ω (P.pos x i - P.pos x v)).2) →
      ∃ T : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ T ∧
        ∀ᶠ r in 𝓝 p, φ r = T (W.linearMapAt (P.pos x) x r) := by
    intro x Ω p hx hΩ hp hev
    refine ⟨fun y => e₃.symm (Ω (y - P.pos x v)),
      e₃.symm.contDiff.comp (Ω.contDiff.comp (contDiff_id.sub contDiff_const)), ?_⟩
    filter_upwards [hev, (isOpen_openStar _).mem_nhds hp.1] with r hr hre
    rw [hφf]
    refine congrArg e₃.symm ?_
    have hrv : v ∈ W.carrier r := hre (by simp)
    have hrw : w ∈ W.carrier r := hre (by simp)
    have hsub : ({v, w} : Finset V) ⊆ W.carrier r :=
      Finset.insert_subset hrv (Finset.singleton_subset_iff.2 hrw)
    have h1 : W.linearMapAt (P.pos x) x r - P.pos x v =
        ∑ u ∈ W.carrier r, W.weight u r • (P.pos x u - P.pos x v) := by
      rw [linearMapAt_eq_carrier _ (Finset.singleton_subset_iff.2 (hre hx))]
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, W.sum_carrier, one_smul]
    rw [h1, map_sum, ← Finset.sum_sdiff hsub, Finset.sum_pair hvw]
    simp only [map_smul, sub_self, map_zero, smul_zero, zero_add, hΩ]
    rw [sum_linkOfEdge (W.carrier_mem r) hrv hrw subset_rfl,
      sum_linkOfEdge (W.carrier_mem r) hrv hrw subset_rfl]
    have hmemN : ∀ i ∈ W.carrier r \ {v, w}, i ∈ N := fun i hi => by
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hi
      exact (Finset.mem_union.1 (subset_linkOfEdge (W.carrier_mem r) hrv hrw h1)).resolve_left h2
    have h2 : ∀ i ∈ W.carrier r \ {v, w},
        W.weight i r • a (W.weight w r) i = W.weight i r • (Ω (P.pos x i - P.pos x v)).1 ∧
        W.weight i r • q (W.weight w r) i = W.weight i r • (Ω (P.pos x i - P.pos x v)).2 :=
      fun i hi => ⟨by rw [(hr i (hmemN i hi)).1], by rw [(hr i (hmemN i hi)).2]⟩
    rw [Finset.sum_congr rfl fun i hi => (h2 i hi).1,
      Finset.sum_congr rfl fun i hi => (h2 i hi).2]
    ext <;> simp [Prod.fst_sum, Prod.snd_sum, add_comm]
  refine ⟨φ, δ, hδ0, hδ16, hφs, fun p hp t ht htc hpt => ?_, fun t ht hv hw =>
    ⟨fun b => e₃.symm (G t hw b), e₃.symm.contDiff.comp (hGcd t hw),
      fun r hr => hφf ▸ hfG t ht hv hw r hr⟩, fun p hp hs => ?_, fun p hp hs => ?_,
    fun hP hv0 hw0 p hp => ?_⟩
  · rw [hφs] at hp
    have hpv : v ∈ W.carrier p := hp.1 (by simp)
    have hpw : w ∈ W.carrier p := hp.1 (by simp)
    have hv := hpt hpv
    have hw := hpt hpw
    refine ⟨fun b => e₃.symm (G t hw b),
      Eventually.of_forall fun _ => (e₃.symm.contDiff.comp (hGcd t hw)).contDiffAt,
      fun d hd h0 => ?_,
      eventually_nhdsWithin_of_forall fun r hr => hφf ▸ hfG t ht hv hw r hr⟩
    -- the other two vertices are neighbours in the fan
    obtain ⟨x, y, hxy, hsub⟩ := P.exists_edgeAdj hvw ht hv hw
    obtain ⟨hxv, hxw, -⟩ := mem_linkOfEdge.1 hxy.2.1
    obtain ⟨hyv, hyw, -⟩ := mem_linkOfEdge.1 hxy.2.2.1
    have hteq : t = {v, w, x, y} := Finset.eq_of_subset_of_card_le hsub (by
      rw [htc]; exact Finset.card_le_four)
    let jw : t := ⟨w, hw⟩
    let jx : t := ⟨x, by simp [hteq]⟩
    let jy : t := ⟨y, by simp [hteq]⟩
    set s := W.weight w p with hs
    set b := W.wt t p
    have hfilter : S t = {jx, jy} := by
      ext ⟨u, hu⟩
      simp only [hteq, Finset.mem_insert, Finset.mem_singleton] at hu
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Subtype.ext_iff, jx, jy]
      constructor
      · intro h
        obtain ⟨h1, h2, -⟩ := mem_linkOfEdge.1 h
        tauto
      · rintro (rfl | rfl)
        exacts [hxy.2.1, hxy.2.2.1]
    have hjne : jx ≠ jy := fun h => hxy.1 (congrArg Subtype.val h)
    -- the differential
    have hd1 : ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (g : ℝ → X),
      Differentiable ℝ g →
        ∀ j : t, HasFDerivAt (fun c : t → ℝ => c j • g (c jw))
          (b j • (ContinuousLinearMap.toSpanSingleton ℝ (deriv g s)).comp
            (ContinuousLinearMap.proj jw) +
            (ContinuousLinearMap.proj j : (t → ℝ) →L[ℝ] ℝ).smulRight (g s)) b := by
      intro X _ _ g hg j
      exact (hasFDerivAt_apply j b).smul
        ((hg s).hasDerivAt.hasFDerivAt.comp b (hasFDerivAt_apply jw b))
    have hG : HasFDerivAt (G t hw) _ b := ((hasFDerivAt_apply jw b).add
      ((hd1 (fun r => a r x) ((hacd x).differentiable (by simp)) jx).add
        (hd1 (fun r => a r y) ((hacd y).differentiable (by simp)) jy))).prodMk
      ((hd1 (fun r => q r x) ((hqcd x).differentiable (by simp)) jx).add
        (hd1 (fun r => q r y) ((hqcd y).differentiable (by simp)) jy)) |>.congr_of_eventuallyEq
      (Eventually.of_forall fun c => by
        simp only [G, hfilter, Finset.sum_pair hjne, Pi.add_apply]
        rfl)
    change fderiv ℝ (e₃.symm.toContinuousLinearMap ∘ G t hw) b d = 0 at h0
    rw [(e₃.symm.toContinuousLinearMap.hasFDerivAt.comp b hG).fderiv] at h0
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearEquiv.coe_coe,
      map_eq_zero_iff _ e₃.symm.injective, ContinuousLinearMap.prod_apply, Prod.mk_eq_zero,
      add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.toSpanSingleton_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul] at h0
    obtain ⟨h01, h02⟩ := h0
    obtain ⟨hsI, hb0, hblt⟩ := hmem p hp
    have hsumxy : b jx + b jy < δ := by
      have := hsumN t ht hv hw p hpt fun _ => (1 : ℝ)
      rw [hfilter, Finset.sum_pair hjne] at this
      simp only [smul_eq_mul, mul_one] at this
      exact this ▸ hblt
    obtain ⟨k, hk⟩ := hconsec x y hxy
    have hrays : ∀ c c' : ℝ, (c : ℂ) * q s x + c' * q s y = 0 → c = 0 ∧ c' = 0 := by
      intro c c' h
      rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [hqidx, hqidx] at h
      · exact eq_zero_of_combination ((hfan s).gap_mem k) h
      · exact (eq_zero_of_combination ((hfan s).gap_mem k)
          ((add_comm _ _).trans h)).symm
    have hdw : d jw = 0 ∧ d jx = 0 ∧ d jy = 0 := by
      by_cases hmid : s ∈ Ioo (3 / 8 : ℝ) (5 / 8)
      · have hz : ∀ i, a s i = 0 ∧ deriv (fun r => a r i) s = 0 := fun i =>
          ⟨ha_mid s (Ioo_subset_Icc_self hmid) i, by
            rw [EventuallyEq.deriv_eq (f := fun _ : ℝ => (0 : ℝ))
              (Filter.Eventually.mono (isOpen_Ioo.mem_nhds hmid) fun r hr =>
                ha_mid r (Ioo_subset_Icc_self hr) i),
              deriv_const]⟩
        have hdw : d jw = 0 := by simpa [(hz x).1, (hz x).2, (hz y).1, (hz y).2] using h01
        refine ⟨hdw, hrays _ _ ?_⟩
        simpa [hdw, Complex.real_smul] using h02
      · have hs' : s < 7 / 16 ∨ 9 / 16 < s := by
          simp only [mem_Ioo, not_and_or, not_lt] at hmid
          rcases hmid with h | h <;> [left; right] <;> linarith
        have hxy0 := hrays (d jx) (d jy) (by
          simpa [(hLs_mem s hs' x).deriv, (hLs_mem s hs' y).deriv, Complex.real_smul] using h02)
        refine ⟨?_, hxy0⟩
        rw [hxy0.1, hxy0.2] at h01
        have hx' := abs_le.1 (hB x hxy.2.1 s hsI).2
        have hy' := abs_le.1 (hB y hxy.2.2.1 s hsI).2
        have hb1 : 0 ≤ b jx := hb0 x
        have hb2 : 0 ≤ b jy := hb0 y
        have hpos : 0 < 1 + b jx * deriv (fun r => a r x) s + b jy * deriv (fun r => a r y) s := by
          nlinarith
        exact (mul_eq_zero.1 (show d jw * (1 + b jx * deriv (fun r => a r x) s +
          b jy * deriv (fun r => a r y) s) = 0 by linear_combination h01)).resolve_right hpos.ne'
    funext ⟨u, hu⟩
    obtain ⟨hdw, hdx, hdy⟩ := hdw
    have hu' : u ∈ ({v, w, x, y} : Finset V) := hteq ▸ hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu'
    rcases hu' with rfl | rfl | rfl | rfl
    · refine (Fintype.sum_eq_single ⟨u, hu⟩ fun ⟨z, hz⟩ hne => ?_).symm.trans hd
      simp only [hteq, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      exacts [absurd rfl hne, hdw, hdx, hdy]
    exacts [hdw, hdx, hdy]
  · refine hend v Φ p (by simp) hΦ (hφs ▸ hp) ?_
    filter_upwards [(isOpen_Iio.preimage (W.continuous_weight w)).mem_nhds
      (show W.weight w p ∈ Iio (1 / 4 : ℝ) from hs)] with r hr i hi
    have hr' : W.weight w r < 1 / 4 := hr
    refine ⟨?_,
      by simp [q, hLs_le _ (show W.weight w r ≤ 7 / 16 by linarith), hexp₀ i hi]⟩
    simp only [a, α₀, step_of_le hr'.le, step_of_le (show W.weight w r ≤ 5 / 8 by linarith)]
    ring
  · refine hend w Ψ' p (by simp) hΨ' (hφs ▸ hp) ?_
    filter_upwards [(isOpen_Ioi.preimage (W.continuous_weight w)).mem_nhds
      (show W.weight w p ∈ Ioi (3 / 4 : ℝ) from hs)] with r hr i hi
    have hr' : (3 / 4 : ℝ) < W.weight w r := hr
    refine ⟨?_,
      by simp [q, hLs_ge _ (show (9 / 16 : ℝ) ≤ W.weight w r by linarith), hexp₁ i hi]⟩
    simp only [a, α₁, step_of_ge (show (1 / 4 : ℝ) + 1 / 8 ≤ W.weight w r by linarith),
      step_of_ge (show (5 / 8 : ℝ) + 1 / 8 ≤ W.weight w r by linarith)]
    ring
  · rw [hφs] at hp
    obtain ⟨him, hray⟩ := hsided hP hv0 hw0
    have hpv : v ∈ W.carrier p := hp.1 (by simp)
    have hpw : w ∈ W.carrier p := hp.1 (by simp)
    have hsub : ({v, w} : Finset V) ⊆ W.carrier p :=
      Finset.insert_subset hpv (Finset.singleton_subset_iff.2 hpw)
    have hcoord : φ p 0 = ∑ i ∈ W.carrier p \ {v, w},
        W.weight i p * (q (W.weight w p) i).im := by
      rw [hφf, ← him]
      simp only [f, e₃, ContinuousLinearEquiv.apply_symm_apply]
      rw [sum_linkOfEdge (W.carrier_mem p) hpv hpw subset_rfl, Complex.im_sum]
      simp only [Complex.smul_im, smul_eq_mul]
    have hheight : W.height side p =
        ∑ i ∈ W.carrier p \ {v, w}, W.weight i p * (side i : ℝ) := by
      rw [Weights.height, ← Finset.sum_sdiff hsub, Finset.sum_pair hvw, hv0, hw0]
      simp
    rw [hcoord, hheight]
    refine sign_sum_eq (fun i _ => W.weight_nonneg i p) (fun i hi => ?_)
      ((hP.cast_nonneg_or_nonpos (W.carrier_mem p)).imp
        (fun h i hi => h i (Finset.mem_sdiff.1 hi).1) fun h i hi => h i (Finset.mem_sdiff.1 hi).1)
    obtain ⟨hi1, hi2⟩ := Finset.mem_sdiff.1 hi
    have hiN : i ∈ N :=
      (Finset.mem_union.1 (subset_linkOfEdge (W.carrier_mem p) hpv hpw hi1)).resolve_left hi2
    rw [hray _ _ (step_mem_Icc _ _), hsel i hiN]
    cases side i <;> simp

end VertexMaps

end Manifold3
