import Canon.Other.Proofs.Lemmas.Analysis.IncreasingGerms
import Canon.Other.Proofs.Lemmas.Analysis.SmoothExtension
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Incidence
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# The parameter of a strand as a function near its points

Near each point of a strand of a ribbon graph, ends included, a smooth function of the manifold
returns the parameter of the strand, and no other strand comes near.

## Main results

* `Canon.EmbeddedRibbonGraph.exists_localParameter`.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.EmbeddedRibbonGraph

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Near a point of a strand a smooth function of the manifold is the parameter of the strand, and
the only strand through the points nearby is this one. -/
theorem exists_localParameter [T2Space M] (T : EmbeddedRibbonGraph κ Coupon I M) (e : T.Strand)
    {u₀ : ℝ} (hu₀ : u₀ ∈ T.domain e) :
    ∃ (L : M → ℝ) (N : Set M), IsOpen N ∧ T.curve e u₀ ∈ N ∧ ContMDiffOn I 𝓘(ℝ) ∞ L N ∧
      (∀ᶠ u in 𝓝[T.domain e] u₀, L (T.curve e u) = u) ∧
      ∀ e' u', u' ∈ T.domain e' → T.curve e' u' ∈ N →
        e' = e ∧ L (T.curve e' u') ∈ T.domain e ∧
          T.band e (L (T.curve e' u')) = T.band e' u' := by
  set γ := T.curve e
  set κ₀ := extChartAt I (γ u₀)
  set N₀ := (chartAt H (γ u₀)).source
  have hN₀ : IsOpen N₀ := (chartAt H (γ u₀)).open_source
  have hκ : ContMDiffOn I 𝓘(ℝ, E) ∞ κ₀ N₀ := contMDiffOn_extChartAt
  obtain ⟨α, β, hαβ, hu₀J, hJsub, hJnhds⟩ : ∃ α β : ℝ, α < β ∧ u₀ ∈ Icc α β ∧
      Icc α β ⊆ T.domain e ∩ γ ⁻¹' N₀ ∧ Icc α β ∈ 𝓝[T.domain e] u₀ := by
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.1
      (((T.contMDiffOn_curve e).continuousOn u₀ hu₀).preimage_mem_nhdsWithin
        (hN₀.mem_nhds (mem_chart_source H _)))
    have hin : ∀ u ∈ Icc (u₀ - r / 2) (u₀ + r / 2), u ∈ T.domain e → γ u ∈ N₀ := fun u hu hd =>
      hball ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2],
        hd⟩
    have hnear : Icc (u₀ - r / 2) (u₀ + r / 2) ∈ 𝓝[T.domain e] u₀ :=
      nhdsWithin_le_nhds (Icc_mem_nhds (by linarith) (by linarith))
    rcases e with i | i
    · exact ⟨u₀ - r / 2, u₀ + r / 2, by linarith, ⟨by linarith, by linarith⟩,
        fun u hu => ⟨mem_univ _, hin u hu (mem_univ _)⟩, hnear⟩
    · have h01 : u₀ ∈ Icc (0 : ℝ) 1 := hu₀
      refine ⟨max 0 (u₀ - r / 2), min 1 (u₀ + r / 2), ?_, ⟨?_, ?_⟩, fun u hu => ?_, ?_⟩
      · refine max_lt (lt_min one_pos ?_) (lt_min ?_ ?_) <;> linarith [h01.1, h01.2]
      · exact max_le h01.1 (by linarith)
      · exact le_min h01.2 (by linarith)
      · have h1 := max_le_iff.1 hu.1
        have h2 := le_min_iff.1 hu.2
        exact ⟨⟨h1.1, h2.1⟩, hin u ⟨h1.2, h2.2⟩ ⟨h1.1, h2.1⟩⟩
      · filter_upwards [self_mem_nhdsWithin, hnear] with u hu hu'
        exact ⟨max_le hu.1 hu'.1, le_min hu.2 hu'.2⟩
  have hJ : UniqueDiffOn ℝ (Icc α β) := uniqueDiffOn_Icc hαβ
  have hγJ : ContMDiffOn 𝓘(ℝ) I ∞ γ (Icc α β) :=
    (T.contMDiffOn_curve e).mono fun u hu => (hJsub hu).1
  have hsm : ContDiffOn ℝ ∞ (κ₀ ∘ γ) (Icc α β) :=
    (hκ.comp hγJ fun u hu => (hJsub hu).2).contDiffOn
  have hne : derivWithin (κ₀ ∘ γ) (Icc α β) u₀ ≠ 0 := by
    intro h0
    rw [← fderivWithin_derivWithin, ← mfderivWithin_eq_fderivWithin,
      mfderiv_comp_mfderivWithin u₀
        ((hκ.contMDiffAt (hN₀.mem_nhds (mem_chart_source H _))).mdifferentiableAt (by simp))
        ((hγJ u₀ hu₀J).mdifferentiableWithinAt (by simp)) (hJ.uniqueMDiffOn u₀ hu₀J)] at h0
    obtain ⟨D, hD⟩ := isInvertible_mfderiv_extChartAt (I := I)
      (mem_extChartAt_source (I := I) (γ u₀))
    rw [← hD] at h0
    have hv := D.injective (h0.trans (map_zero _).symm)
    rw [mfderivWithin_subset (fun u hu => (hJsub hu).1) (hJ.uniqueMDiffOn u₀ hu₀J)
      (((T.contMDiffOn_curve e) u₀ hu₀).mdifferentiableWithinAt (by simp))] at hv
    exact (T.linearIndependent_band e hu₀).ne_zero (0 : Fin 2) hv
  obtain ⟨l, hl⟩ := SeparatingDual.exists_eq_one (R := ℝ) hne
  obtain ⟨F, hF, hFeq⟩ := exists_contDiff_eqOn_Icc hαβ (l.contDiff.comp_contDiffOn hsm)
  have hFd : deriv F u₀ = 1 := by
    rw [← (hF.differentiable (by simp) u₀).derivWithin (hJ u₀ hu₀J), derivWithin_congr hFeq
      (hFeq hu₀J)]
    exact ((l.hasFDerivAt.comp_hasDerivWithinAt u₀
      (hsm.differentiableOn (by simp) u₀ hu₀J).hasDerivWithinAt).derivWithin (hJ u₀ hu₀J)).trans hl
  obtain ⟨G, hG, hG', hGF⟩ := exists_increasing_of_germ
    (Eventually.of_forall fun x => hF.contDiffAt (x := x)) (hFd ▸ one_pos)
  obtain ⟨g, hg, -, -, hgG, -⟩ := exists_increasing_inverse hG hG' u₀
  set L : M → ℝ := fun y => g (l (κ₀ y))
  have hL : ∀ᶠ u in 𝓝[T.domain e] u₀, u ∈ Icc α β ∧ L (γ u) = u := by
    filter_upwards [hJnhds, nhdsWithin_le_nhds hgG, nhdsWithin_le_nhds hGF] with u hu h1 h2
    refine ⟨hu, ?_⟩
    show g (l (κ₀ (γ u))) = u
    rw [← show F u = l (κ₀ (γ u)) from hFeq hu, ← h2, h1]
  obtain ⟨O, hO, hOu, hOL⟩ := mem_nhdsWithin.1 hL
  set win := Icc (u₀ - 1 / 2) (u₀ + 1 / 2)
  set W : T.Strand → Set ℝ := fun e' =>
    Sum.elim (fun _ => win) (fun _ => Icc 0 1) e' ∩ {u | e' = e → u ∉ O}
  have hWdom : ∀ e', W e' ⊆ T.domain e' := fun e' u hu => by
    rcases e' with i | i
    exacts [mem_univ _, hu.1]
  have hK : IsClosed (⋃ e', T.curve e' '' W e') := by
    refine (isCompact_iUnion fun e' => ?_).isClosed
    refine IsCompact.image_of_continuousOn ?_
      ((T.contMDiffOn_curve e').continuousOn.mono (hWdom e'))
    refine IsCompact.inter_right ?_ ?_
    · rcases e' with i | i <;> exact isCompact_Icc
    · by_cases he : e' = e
      · rw [show {u | e' = e → u ∉ O} = Oᶜ from Set.ext fun u => by simp [he]]
        exact hO.isClosed_compl
      · simp only [he, IsEmpty.forall_iff, ofPred_true, isClosed_univ]
  have hnot : γ u₀ ∉ ⋃ e', T.curve e' '' W e' := by
    rintro hm
    obtain ⟨e', u', hu', heq⟩ := mem_iUnion.1 hm
    obtain ⟨rfl, k, hk, hk0, -⟩ := T.exists_shift_of_curve_eq (hWdom _ hu') hu₀ heq
    refine hu'.2 rfl ?_
    rcases e' with i | i
    · have hw : u' ∈ win := hu'.1
      have hk1 : |(k : ℝ)| < 1 := by
        rw [abs_lt]
        constructor <;> linarith [hw.1, hw.2, hk]
      obtain rfl : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hk1)
      simpa [hk] using hOu
    · obtain rfl := hk0 i rfl
      simpa [hk] using hOu
  refine ⟨L, N₀ ∩ (⋃ e', T.curve e' '' W e')ᶜ, hN₀.inter hK.isOpen_compl,
    ⟨mem_chart_source H _, hnot⟩, (hg.comp l.contDiff).contMDiff.comp_contMDiffOn
      (hκ.mono inter_subset_left), hL.mono fun u hu => hu.2, fun e' u' hu' hm => ?_⟩
  obtain ⟨w, hw, hwb⟩ : ∃ w ∈ Sum.elim (fun _ => win) (fun _ => Icc (0 : ℝ) 1) e',
      T.band e' w = T.band e' u' := by
    rcases e' with i | i
    · refine ⟨u' - (⌊u' - u₀ + 1 / 2⌋ : ℝ), ?_, ?_⟩
      · show u' - (⌊u' - u₀ + 1 / 2⌋ : ℝ) ∈ win
        constructor <;>
          linarith [Int.floor_le (u' - u₀ + 1 / 2), Int.lt_floor_add_one (u' - u₀ + 1 / 2)]
      · have := T.band_inl_add_int i u' (-⌊u' - u₀ + 1 / 2⌋)
        simpa [sub_eq_add_neg] using this
    · exact ⟨u', hu', rfl⟩
  have hwc : T.curve e' w = T.curve e' u' := congrArg Bundle.TotalSpace.proj hwb
  have hin : e' = e ∧ w ∈ O := by
    by_contra hn
    exact hm.2 (mem_iUnion.2 ⟨e', w, ⟨hw, fun he hO => hn ⟨he, hO⟩⟩, hwc⟩)
  obtain ⟨rfl, hwO⟩ := hin
  have hwd : w ∈ T.domain e' := by
    rcases e' with i | i
    exacts [mem_univ _, hw]
  obtain ⟨-, hLw⟩ := hOL ⟨hwO, hwd⟩
  have hLu : L (T.curve e' u') = w := by rw [← hwc]; exact hLw
  rw [hLu]
  exact ⟨rfl, hwd, hwb⟩

end Canon.EmbeddedRibbonGraph

end
