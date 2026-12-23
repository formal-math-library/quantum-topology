import Canon.Other.Proofs.Lemmas.StableHomotopy.BaseCut
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Connectivity of a suspended space with a disjoint base point

Let `X` be `B` times the collapsed cube of dimension `N`, with `B` times the base point collapsed.
By general position a loop of dimension less than `N` in `X` is null-homotopic. If `B` is path
connected a loop of dimension `N` lies over any given point up to homotopy: near the finitely many
regular zeros of a smooth approximation of its vector coordinate the map to `B` contracts. So its
class is a multiple of the class of the fibre, and every self map of `X` that keeps the vector
fixes it.
-/

noncomputable section

open Set Metric unitInterval Topology.Homotopy
open scoped Topology

namespace Canon

namespace CubeLoop

open LinkHomology

variable {B X : Type} [TopologicalSpace B] [TopologicalSpace X]

namespace IsBaseCollapse

section

variable {N m : ℕ} {π : C(B × SphereWedge N Unit, X)} {x₀ : X} (hπ : IsBaseCollapse π x₀)
include hπ

/-- Every loop is that of data whose map is any map near the coordinates of the loop, times
eight. -/
theorem exists_homotopic_cut (f : Ω^ (Fin m) X x₀) :
    ∃ G : C(Fin m → ℝ, Fin N → ℝ), ∀ Q : C(Fin m → ℝ, Fin N → ℝ),
      (∀ y, ‖Q y - G y‖ ≤ 1 / 32) →
        ∃ d : BaseCut B m N, d.map = (8 : ℝ) • Q ∧ GenLoop.Homotopic f (d.loop hπ) := by
  let w : C(Fin m → ℝ, SphereWedge N Unit) := hπ.sphereCoord.comp (extend f)
  refine ⟨(centreCoordinates N).comp w, fun Q hQ => ?_⟩
  let R : (Fin m → ℝ) → ℝ := fun y => centreDistance N (w y)
  have hR : Continuous R := (map_continuous _).comp (map_continuous w)
  let K := {y | R y ≤ 3 / 16} ∩ Icc (0 : Fin m → ℝ) 1
  have hK : IsClosed K := (isClosed_le hR continuous_const).inter isClosed_Icc
  have hfr : ∀ y ∈ frontier K, R y = 3 / 16 := fun y hy => by
    rcases frontier_inter_subset _ _ hy with h | h
    · exact frontier_le_subset_eq hR continuous_const h.1
    · obtain ⟨i, hi⟩ := frontier_cube h.2
      have hb : extend f y = x₀ := f.2 _ ⟨i, hi.imp
        (fun e => Subtype.ext (by simp [toUnitCube, e]))
        fun e => Subtype.ext (by simp [toUnitCube, e])⟩
      have h' : R y ≤ 3 / 16 := (isClosed_le hR continuous_const).closure_eq.subset h.1
      have hw : w y = SphereWedge.base := by
        show hπ.sphereCoord (extend f y) = _
        rw [hb, hπ.sphereCoord_base]
      rw [show R y = (1 : ℝ) / 2 by show centreDistance N (w y) = _; rw [hw]; rfl] at h'
      norm_num at h'
  have hbound : ∀ u : I, ∀ y ∈ frontier K, 1 / 2 ≤
      ‖(8 : ℝ) • ((1 - (u : ℝ)) • centreCoordinates N (w y) + (u : ℝ) • Q y)‖ := fun u y hy => by
    have hn : ‖centreCoordinates N (w y)‖ = 3 / 16 :=
      (norm_centreCoordinates (show R y ≤ 1 / 4 by rw [hfr y hy]; norm_num)).trans (hfr y hy)
    have he : (1 - (u : ℝ)) • centreCoordinates N (w y) + (u : ℝ) • Q y =
        centreCoordinates N (w y) + (u : ℝ) • (Q y - centreCoordinates N (w y)) := by
      rw [smul_sub, sub_smul, one_smul]; abel
    have h2 : ‖(u : ℝ) • (Q y - centreCoordinates N (w y))‖ ≤ 1 / 32 := by
      rw [norm_smul, Real.norm_of_nonneg u.2.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) u.2.2).trans (hQ y)
    have h3 := norm_sub_norm_le (centreCoordinates N (w y))
      (-((u : ℝ) • (Q y - centreCoordinates N (w y))))
    rw [norm_neg, sub_neg_eq_add] at h3
    rw [norm_smul, he, Real.norm_of_nonneg (by norm_num)]
    linarith
  have hβ : ContinuousOn (fun y => hπ.baseCoord (extend f y)) K :=
    hπ.continuousOn_baseCoord.comp (map_continuous (extend f)).continuousOn fun y hy h => by
      have h' : centreDistance N (w y) ≤ 3 / 16 := hy.1
      rw [show w y = SphereWedge.base from h] at h'
      exact absurd h' (by show ¬((1 : ℝ) / 2 ≤ 3 / 16); norm_num)
  let dG : BaseCut B m N := ⟨K, hK, inter_subset_right, fun y => hπ.baseCoord (extend f y), hβ,
    (8 : ℝ) • (centreCoordinates N).comp w, fun y hy => by simpa using hbound 0 y hy⟩
  let dQ : BaseCut B m N := ⟨K, hK, inter_subset_right, fun y => hπ.baseCoord (extend f y), hβ,
    (8 : ℝ) • Q, fun y hy => by simpa using hbound 1 y hy⟩
  refine ⟨dQ, rfl, .trans ?_ (BaseCut.homotopic_of_family hπ dG dQ rfl
    (fun p => hπ.baseCoord (extend f p.2))
    (hβ.comp continuous_snd.continuousOn fun _ hp => hp.2)
    (fun p => (8 : ℝ) • ((1 - (p.1 : ℝ)) • centreCoordinates N (w p.2) + (p.1 : ℝ) • Q p.2))
    (by fun_prop) (fun _ _ => rfl) (fun _ _ => rfl) (fun y _ => by simp [dG])
    (fun y _ => by simp [dQ]) hbound)⟩
  -- the space is stretched over the collapsed cube
  let S : I × X → X := fun p => π (hπ.baseCoord p.2, centreStretch N (p.1, hπ.sphereCoord p.2))
  have hS : Continuous S := by
    refine hπ.isQuotientMap.continuous_lift_prod_right ?_
    refine (π.continuous.comp ((continuous_fst.comp continuous_snd).prodMk
      ((map_continuous (centreStretch N)).comp
        (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))).congr
        fun p => ?_
    show π (p.2.1, centreStretch N (p.1, p.2.2)) =
      π (hπ.baseCoord (π p.2), centreStretch N (p.1, hπ.sphereCoord (π p.2)))
    rw [hπ.sphereCoord_apply]
    by_cases h : p.2.2 = SphereWedge.base
    · rw [h, centreStretch_base, hπ.apply_base, hπ.apply_base]
    · rw [hπ.baseCoord_apply p.2 h]
  refine ⟨⟨⟨⟨fun p => S (p.1, f p.2), hS.comp
    (continuous_fst.prodMk (f.1.continuous.comp continuous_snd))⟩, fun y => ?_, fun y => ?_⟩,
    fun t y hy => ?_⟩⟩
  · show π (_, centreStretch N (0, _)) = f y
    rw [centreStretch_zero, hπ.apply_coord]
  · show π (_, centreStretch N (1, _)) = dG.loop hπ y
    have hext : extend f (cubeCoe m y) = f y := congrArg f (toUnitCube_cubeCoe y)
    have hmem : cubeCoe m y ∈ K ↔ centreDistance N (hπ.sphereCoord (f y)) ≤ 3 / 16 := by
      show centreDistance N (hπ.sphereCoord (extend f (cubeCoe m y))) ≤ 3 / 16 ∧ _ ↔ _
      rw [hext]
      exact and_iff_left ⟨fun j => (y j).2.1, fun j => (y j).2.2⟩
    rw [BaseCut.loop_apply, centreStretch_one]
    by_cases h : centreDistance N (hπ.sphereCoord (f y)) ≤ 3 / 16
    · rw [if_pos h, if_pos (hmem.2 h)]
      show _ = π (hπ.baseCoord (extend f (cubeCoe m y)),
        collapseOutside N ((8 : ℝ) • centreCoordinates N (w (cubeCoe m y))))
      simp only [w, ContinuousMap.comp_apply, hext]
    · rw [if_neg h, if_neg (fun hy => h (hmem.1 hy)), hπ.apply_base]
  · show π (hπ.baseCoord (f y), centreStretch N (t, hπ.sphereCoord (f y))) = f y
    rw [show f y = x₀ from f.2 y hy, hπ.sphereCoord_base, centreStretch_base, hπ.apply_base]

/-- A loop of dimension less than `N` is null-homotopic. -/
theorem homotopic_const_of_lt (hmN : m < N) (f : Ω^ (Fin m) X x₀) :
    GenLoop.Homotopic f GenLoop.const := by
  obtain ⟨G, hG⟩ := hπ.exists_homotopic_cut f
  obtain ⟨P, hP, hPG, -⟩ := G.continuous.exists_contDiff_approx (n := 1) (ε := fun _ => 1 / 64)
    continuous_const fun _ => by norm_num
  obtain ⟨c, hc, hcd⟩ := (ContDiff.dense_compl_range_of_finrank_lt_finrank hP
    (by simpa using hmN)).exists_dist_lt (0 : Fin N → ℝ) (show (0 : ℝ) < 1 / 64 by norm_num)
  obtain ⟨d, hd, hf⟩ := hG ⟨fun y => P y - c, hP.continuous.sub continuous_const⟩ fun y => by
    show ‖P y - c - G y‖ ≤ 1 / 32
    rw [show P y - c - G y = P y - G y - c by abel]
    have h1 := hPG y
    rw [dist_eq_norm] at h1
    rw [dist_zero_left] at hcd
    linarith [norm_sub_le (P y - G y) c]
  obtain ⟨s, -, hs⟩ := exists_scale (isCompact_Icc.of_isClosed_subset d.isClosed_support
    d.subset_cube) d.map.continuous.continuousOn fun y _ h0 => hc ⟨y, by
      rw [hd, ContinuousMap.smul_apply, smul_eq_zero] at h0
      exact sub_eq_zero.1 (h0.resolve_left (by norm_num))⟩
  refine hf.trans ((d.homotopic_scale hπ (le_max_right s 1)).trans ?_)
  rw [show (d.scale (le_max_right s 1)).loop hπ = GenLoop.const from GenLoop.ext _ _ fun y =>
    (d.scale (le_max_right s 1)).loop_eq_base hπ fun hy => hs _ (le_max_left _ _) _ hy]

end

variable {N : ℕ} {π : C(B × SphereWedge N Unit, X)} {x₀ : X} (hπ : IsBaseCollapse π x₀)
include hπ

/-- Over a path connected space a loop of dimension `N` is homotopic to one over a given
point. -/
theorem exists_homotopic_fibreLoop [PathConnectedSpace B] (b₀ : B) (f : Ω^ (Fin N) X x₀) :
    ∃ g, GenLoop.Homotopic f (hπ.fibreLoop b₀ g) := by
  classical
  obtain ⟨G, hG⟩ := hπ.exists_homotopic_cut f
  obtain ⟨Q, hQG, hreg⟩ := exists_approx_regular G.continuous (show (0 : ℝ) < 1 / 32 by norm_num)
  obtain ⟨d, hd, hf⟩ := hG Q hQG
  have hmap : ∀ y, d.map y = 0 → Q y = 0 := fun y h => by
    rw [hd, ContinuousMap.smul_apply, smul_eq_zero] at h
    exact h.resolve_left (by norm_num)
  have hKc : IsCompact d.support :=
    isCompact_Icc.of_isClosed_subset d.isClosed_support d.subset_cube
  have hfin := finite_regular_zeros Q hKc hreg
  let Z := hfin.toFinset
  have hint : ∀ a ∈ Z, a ∈ interior d.support := fun a ha => by_contra fun hn => by
    obtain ⟨haK, ha0⟩ := hfin.mem_toFinset.1 ha
    have := d.le_norm a ⟨subset_closure haK, hn⟩
    rw [hd, ContinuousMap.smul_apply, ha0, smul_zero, norm_zero] at this
    norm_num at this
  -- disjoint balls about the zeros
  obtain ⟨r, hr, hball, hsep⟩ : ∃ r > 0, (∀ a ∈ Z, closedBall a r ⊆ d.support) ∧
      ∀ a ∈ Z, ∀ b ∈ Z, ∀ y ∈ closedBall a r, y ∈ closedBall b r → a = b := by
    have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ a ∈ Z, closedBall a r ⊆ d.support :=
      (Filter.eventually_all_finset Z).2 fun a ha => by
        obtain ⟨ε, hε, hsub⟩ :=
          nhds_basis_closedBall.mem_iff.1 (mem_interior_iff_mem_nhds.1 (hint a ha))
        filter_upwards [Ioo_mem_nhdsGT hε] with r hr
        exact (closedBall_subset_closedBall hr.2.le).trans hsub
    have h2 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ a ∈ Z, ∀ b ∈ Z,
        ∀ y ∈ closedBall a r, y ∈ closedBall b r → a = b :=
      (Filter.eventually_all_finset Z).2 fun a _ => (Filter.eventually_all_finset Z).2 fun b _ => by
        rcases eq_or_ne a b with rfl | hab
        · exact .of_forall fun _ _ _ _ => rfl
        filter_upwards [Ioo_mem_nhdsGT (half_pos (dist_pos.2 hab))] with r hr y hy hy'
        have := dist_triangle_right a b y
        rw [mem_closedBall, dist_comm] at hy hy'
        linarith [hr.2, dist_comm y b]
    obtain ⟨r, hr, h1, h2⟩ :=
      ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))).and (h1.and h2)).exists
    exact ⟨r, hr, h1, h2⟩
  let K' : Set (Fin N → ℝ) := ⋃ a : Z, closedBall a.1 r
  have hK' : IsClosed K' := isClosed_iUnion_of_finite fun _ => isClosed_closedBall
  have hK'K : K' ⊆ d.support := iUnion_subset fun a => hball a a.2
  obtain ⟨s₀, -, hs₀⟩ := exists_scale
    (hKc.diff (isOpen_iUnion fun a : Z => isOpen_ball (x := a.1) (ε := r)))
    d.map.continuous.continuousOn fun y hy h0 => hy.2 (mem_iUnion.2
      ⟨⟨y, hfin.mem_toFinset.2 ⟨hy.1, hmap y h0⟩⟩, mem_ball_self hr⟩)
  let s := max s₀ 1
  -- the centre of the ball of a point
  let ctr : (Fin N → ℝ) → Fin N → ℝ := fun y =>
    if h : ∃ a ∈ Z, y ∈ closedBall a r then h.choose else y
  have hctr : ∀ a ∈ Z, ∀ y ∈ closedBall a r, ctr y = a := fun a ha y hy => by
    have h : ∃ a ∈ Z, y ∈ closedBall a r := ⟨a, ha, hy⟩
    simp only [ctr, dif_pos h]
    exact hsep _ h.choose_spec.1 a ha y h.choose_spec.2 hy
  have hfr : ∀ y ∈ frontier K', 1 / 2 ≤ ‖(d.scale (le_max_right s₀ 1)).map y‖ := fun y hy => by
    refine hs₀ s (le_max_left _ _) y ⟨hK'K (hK'.frontier_subset hy), fun hu => ?_⟩
    exact hy.2 (interior_maximal (t := ⋃ a : Z, ball a.1 r) (s := K')
      (iUnion_mono fun b => ball_subset_closedBall) (isOpen_iUnion fun _ => isOpen_ball) hu)
  let d₁ : BaseCut B N N := ⟨K', hK', hK'K.trans d.subset_cube, d.base,
    d.continuousOn_base.mono hK'K, (d.scale (le_max_right s₀ 1)).map, hfr⟩
  have e₁ : (d.scale (le_max_right s₀ 1)).loop hπ = d₁.loop hπ := GenLoop.ext _ _ fun y => by
    by_cases hy : cubeCoe N y ∈ K'
    · rw [BaseCut.loop_apply, BaseCut.loop_apply,
        if_pos (show cubeCoe N y ∈ (d.scale (le_max_right s₀ 1)).support from hK'K hy),
        if_pos (show cubeCoe N y ∈ d₁.support from hy)]
      rfl
    · rw [d₁.loop_eq_base hπ fun h => absurd h hy,
        (d.scale (le_max_right s₀ 1)).loop_eq_base hπ fun h =>
          hs₀ s (le_max_left _ _) _ ⟨h, fun hu => hy
            (iUnion_mono (fun _ => ball_subset_closedBall) hu)⟩]
  have hcc : ContinuousOn ctr K' := (locallyFinite_of_finite _).continuousOn_iUnion
    (fun _ => isClosed_closedBall) fun a =>
      continuousOn_const.congr fun y hy => hctr a a.2 y hy
  let d₂ : BaseCut B N N := ⟨K', hK', hK'K.trans d.subset_cube, fun y => d.base (ctr y),
    d.continuousOn_base.comp hcc fun y hy => by
      obtain ⟨a, ha⟩ := mem_iUnion.1 hy
      rw [hctr a a.2 y ha]
      exact hball a a.2 (mem_closedBall_self hr.le), d₁.map, hfr⟩
  have e₂ : GenLoop.Homotopic (d₁.loop hπ) (d₂.loop hπ) := by
    refine BaseCut.homotopic_of_family hπ d₁ d₂ rfl
      (fun p => d.base ((1 - (p.1 : ℝ)) • p.2 + (p.1 : ℝ) • ctr p.2)) ?_ (fun p => d₁.map p.2)
      (d₁.map.continuous.comp continuous_snd) (fun y _ => by simp [d₁]) (fun y _ => by simp [d₂])
      (fun y _ => rfl) (fun y _ => rfl) fun _ y hy => hfr y hy
    refine d.continuousOn_base.comp ((((continuous_const.sub
      (continuous_subtype_val.comp continuous_fst)).smul continuous_snd).continuousOn).add
        (((continuous_subtype_val.comp continuous_fst).continuousOn).smul
          (hcc.comp continuous_snd.continuousOn fun _ hp => hp.2))) fun p hp => ?_
    obtain ⟨a, ha⟩ := mem_iUnion.1 hp.2
    show (1 - (p.1 : ℝ)) • p.2 + (p.1 : ℝ) • ctr p.2 ∈ d.support
    rw [hctr a a.2 _ ha]
    exact hball a a.2 ((convex_closedBall a.1 r) ha (mem_closedBall_self hr.le)
      (by linarith [p.1.2.2]) p.1.2.1 (by ring))
  let γ : (Fin N → ℝ) → C(I, B) := fun a =>
    (PathConnectedSpace.somePath (d.base a) b₀).toContinuousMap
  let d₃ : BaseCut B N N :=
    ⟨K', hK', hK'K.trans d.subset_cube, fun _ => b₀, continuousOn_const, d₁.map, hfr⟩
  have e₃ : GenLoop.Homotopic (d₂.loop hπ) (d₃.loop hπ) := by
    refine BaseCut.homotopic_of_family hπ d₂ d₃ rfl (fun p => γ (ctr p.2) p.1) ?_
      (fun p => d₁.map p.2) (d₁.map.continuous.comp continuous_snd)
      (fun y _ => (PathConnectedSpace.somePath _ b₀).source)
      (fun y _ => (PathConnectedSpace.somePath _ b₀).target)
      (fun y _ => rfl) (fun y _ => rfl) fun _ y hy => hfr y hy
    show ContinuousOn _ ((univ : Set I) ×ˢ K')
    rw [show (univ : Set I) ×ˢ K' = ⋃ a : Z, univ ×ˢ closedBall a.1 r from prod_iUnion]
    exact (locallyFinite_of_finite _).continuousOn_iUnion
      (fun _ => isClosed_univ.prod isClosed_closedBall) fun a =>
      ((γ a).continuous.comp continuous_fst).continuousOn.congr fun p hp => by
        show γ (ctr p.2) p.1 = γ a p.1
        rw [hctr a a.2 _ hp.2]
  obtain ⟨g, hg⟩ := d₃.exists_fibreLoop_eq hπ b₀ fun _ _ => rfl
  refine ⟨g, ?_⟩
  rw [← hg]
  exact (hf.trans (d.homotopic_scale hπ (le_max_right s₀ 1))).trans
    (e₁ ▸ e₂.trans e₃)

/-- A self map that keeps the point of the collapsed cube fixes every class of dimension `N`. -/
theorem homotopic_map [PathConnectedSpace B] (ψ : C(X, X)) (hψ₀ : ψ x₀ = x₀) (τ : B → B)
    (hψ : ∀ b w, ψ (π (b, w)) = π (τ b, w)) (f : Ω^ (Fin N) X x₀) :
    GenLoop.Homotopic (⟨ψ.comp f.1, fun y hy => (congrArg ψ (f.2 y hy)).trans hψ₀⟩ :
      Ω^ (Fin N) X x₀) f := by
  obtain ⟨b₀, -⟩ := hπ.exists_eq x₀
  obtain ⟨g, hg⟩ := hπ.exists_homotopic_fibreLoop b₀ f
  refine .trans ?_ hg.symm
  refine .trans ?_ (hπ.fibreLoop_homotopic (PathConnectedSpace.somePath (τ b₀) b₀) g)
  obtain ⟨H⟩ := hg
  refine ⟨(H.compContinuousMap ψ).cast rfl (ContinuousMap.ext fun y => ?_)⟩
  exact hψ b₀ (g y)

end IsBaseCollapse

end CubeLoop

end Canon

end
