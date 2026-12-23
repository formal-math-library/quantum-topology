import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SlitRegion

/-!
# The blocks of the rim over a region seen as a plane with two punctures

The rim points of a slit picture are, end by end, as many as the rays of the end. So if no pair of
the rim joins two points of one block, no end has more rays than the other two together. A pair
inside one block stays one at a larger radius, as the rays continue it outwards.

## Main results

* `Canon.IsSlitWindow.two_mul_le_of_blocks`
* `Canon.IsSlitWindow.exists_equiv_blocks`
* `Canon.IsSlitWindow.exists_pair_of_le`
-/

noncomputable section

open Set Function Filter Topology Complex
open scoped Manifold ContDiff Real

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
  {o : ManifoldOrientation J M} {p : M → F}
  {ψ : ℂ → F} {c ε ρ : ℝ} {W : FibreWindow I o p} {n : Fin 3 → ℕ}
  {a : ∀ l, Fin (n l) → ℝ} {L L₀ : FramedLink J M}

namespace IsSlitWindow

variable (hW : IsSlitWindow ψ c ε W)
include hW

/-- A point of the link over the circle of the radius is on the rim. -/
lemma mem_rim_of_norm_eq {y : M} (hy : y ∈ L.image) {z : ℂ} (hz : z ∈ doubleSlitPlane)
    (hyz : p y = ψ z) (hzc : ‖slitMap.symm z‖ = c) : y ∈ W.rim L := by
  obtain ⟨q, rfl, hq⟩ := W.exists_space_eq (y := y)
    (by rw [hyz, hW.range_base]; exact ⟨_, hz, rfl⟩)
  refine ⟨hy, q, ?_, rfl⟩
  have e : slitCoord c ε (planeProj q) = z :=
    hW.injOn (doubleSlitPlane_subset_compl (slitCoord_mem _ _ _))
      (doubleSlitPlane_subset_compl hz) (by rw [← hyz, ← hq, hW.base_eq, comp_apply])
  rw [← e, norm_slitMap_symm_slitCoord_eq_iff hW.pos hW.lt_one hW.sq_eq] at hzc
  simpa [axisDistSq, planeProj] using hzc

variable (hS : IsSlitPicture ψ ρ a (p '' L.image)) (hR : IsSlitRadius ψ ρ a (p '' L.image) c)
include hS hR

/-- There is a map of the rim to the ends whose fibres are the blocks and have as many points as
the ends have rays. -/
theorem exists_endMap (hs : W.IsSimpleOverDisc L) :
    ∃ e : M → Fin 3, (∀ y ∈ W.rim L, ∀ z ∈ W.rim L,
      (slitBlock (W.rimPlace y) = slitBlock (W.rimPlace z) ↔ e y = e z)) ∧
      ∀ l, {y ∈ W.rim L | e y = l}.ncard = n l := by
  have hex : ∀ y, ∃ l : Fin 3, y ∈ W.rim L → ∃ j, ∃ r ∈ Ioo 0 (ρ / 4),
      p y = ψ (slitEnd l r (a l j)) ∧ ‖slitMap.symm (slitEnd l r (a l j))‖ = c := fun y => by
    by_cases hy : y ∈ W.rim L
    · obtain ⟨l, h⟩ := hW.exists_ray_of_mem_rim hR hy
      exact ⟨l, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hy⟩
  choose e he using hex
  refine ⟨e, fun y hy z hz => ?_, fun l => ?_⟩
  · obtain ⟨j, r, hr, hyr, hyc⟩ := he y hy
    obtain ⟨j', r', hr', hzr, hzc⟩ := he z hz
    exact hW.slitBlock_rimPlace_eq_iff hS hr hr' hyr hyc hzr hzc
  have hρ4 : ρ / 4 ≤ 1 / 200 := by linarith [hS.le, hS.pos]
  have hIcc : ∀ k, a l k ∈ Icc (-(1 / 8) : ℝ) (1 / 8) := fun k => abs_le.1 (hS.abs_lt l k).le
  obtain ⟨g, -, hg⟩ := exists_slitLevel l (by linarith [hS.pos] : (0 : ℝ) < ρ / 4) hρ4
    (fun t ht => hR.inner l t (abs_le.2 ht) _ ⟨le_rfl, by linarith [hS.pos]⟩) hW.lt_one
  have hmem : ∀ k, slitEnd l (g (a l k)) (a l k) ∈ doubleSlitPlane := fun k =>
    slitEnd_mem l (hS.abs_lt l k).le (hg _ (hIcc k)).1.1 ((hg _ (hIcc k)).1.2.le.trans hρ4)
  have hX : ∀ k, ψ (slitEnd l (g (a l k)) (a l k)) ∈ p '' L.image := fun k =>
    (hS.ends l _ _ (hg _ (hIcc k)).1.1 (by linarith [(hg _ (hIcc k)).1.2, hS.pos])).2
      ⟨k, 0, by simp⟩
  choose φ hφ hφp using hX
  have hrim : ∀ k, φ k ∈ W.rim L := fun k =>
    hW.mem_rim_of_norm_eq (hφ k) (hmem k) (hφp k) (hg _ (hIcc k)).2.1
  have hinj : Injective φ := fun k k' h => by
    obtain ⟨-, -, m, hm⟩ := eq_of_slitEnd_eq (hg _ (hIcc k)).1.1 ((hg _ (hIcc k)).1.2.le.trans hρ4)
      (hg _ (hIcc k')).1.1 ((hg _ (hIcc k')).1.2.le.trans hρ4)
      (hW.injOn (doubleSlitPlane_subset_compl (hmem k)) (doubleSlitPlane_subset_compl (hmem k'))
        (by rw [← hφp k, ← hφp k', h]))
    have hm1 : |(m : ℝ)| < 1 := by
      rw [abs_lt]
      constructor <;> linarith [abs_lt.1 (hS.abs_lt l k), abs_lt.1 (hS.abs_lt l k')]
    obtain rfl : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hm1)
    exact (hS.injective l (by simpa using hm)).symm
  have himage : {y ∈ W.rim L | e y = l} = range φ := by
    ext y
    constructor
    · rintro ⟨hy, rfl⟩
      obtain ⟨j, r, hr, hyr, hyc⟩ := he y hy
      have hrg : r = g (a (e y) j) :=
        ((strictAntiOn_norm_slitEnd (e y) (hS.abs_lt _ j).le).injOn.eq_iff
          ⟨hr.1, hr.2.le.trans hρ4⟩
          ⟨(hg _ (hIcc j)).1.1, (hg _ (hIcc j)).1.2.le.trans hρ4⟩).1
            (hyc.trans (hg _ (hIcc j)).2.1.symm)
      exact ⟨j, hs (W.rim_subset L (hrim j)) (W.rim_subset L hy)
        ((hφp j).trans (by rw [hyr, hrg]))⟩
    · rintro ⟨k, rfl⟩
      refine ⟨hrim k, ?_⟩
      obtain ⟨j, r, hr, hyr, -⟩ := he _ (hrim k)
      exact (eq_of_slitEnd_eq hr.1 (hr.2.le.trans hρ4) (hg _ (hIcc k)).1.1
        ((hg _ (hIcc k)).1.2.le.trans hρ4)
        (hW.injOn (doubleSlitPlane_subset_compl (slitEnd_mem _ (hS.abs_lt _ j).le hr.1
          (hr.2.le.trans hρ4))) (doubleSlitPlane_subset_compl (hmem k))
          (by rw [← hyr, hφp k]))).1
  rw [himage, ← Nat.card_coe_set_eq, Nat.card_range_of_injective hinj, Nat.card_fin]

variable [T2Space F] [T2Space M] (hp : Continuous p) (ht : W.IsTransverseToRim L)
  (hs : W.IsSimpleOverDisc L)
include hp ht hs

/-- **Three triangle inequalities.** If no pair of the rim lies in one block, no end has more rays
than the other two together. -/
theorem two_mul_le_of_blocks (hb : ∀ y ∈ W.rim L, ∀ z ∈ W.rim L, W.IsJoined L y z →
      slitBlock (W.rimPlace y) = slitBlock (W.rimPlace z) → z = y) (l : Fin 3) :
    2 * n l ≤ n 0 + n 1 + n 2 := by
  obtain ⟨e, he, hn⟩ := hW.exists_endMap hS hR hs
  have hfin := W.finite_rim hp ht
  have hle : ∀ k, {y ∈ W.rim L | e y = k} ⊆ W.rim L := fun k y hy => hy.1
  have h1 : {y ∈ W.rim L | e y = l}.ncard ≤ {y ∈ W.rim L | e y ≠ l}.ncard := by
    refine ncard_le_ncard_of_injOn (W.rimPartner L) (fun y hy => ?_) (fun y hy z hz h => ?_)
      (hfin.subset fun y hy => hy.1)
    · obtain ⟨hr, hne, hj⟩ := W.rimPartner_spec hp ht hy.1
      refine ⟨hr, fun h => hne (hb y hy.1 _ hr ((hj _ hr).2 (Or.inr rfl)) ?_)⟩
      exact (he y hy.1 _ hr).2 (hy.2.trans h.symm)
    · rw [← W.rimPartner_rimPartner hp ht hy.1, h, W.rimPartner_rimPartner hp ht hz.1]
  have h2 : {y ∈ W.rim L | e y = l}.ncard + {y ∈ W.rim L | e y ≠ l}.ncard = (W.rim L).ncard := by
    rw [← ncard_union_eq (disjoint_left.2 fun y hy hy' => hy'.2 hy.2) (hfin.subset (hle l))
      (hfin.subset fun y hy => hy.1)]
    congr 1
    ext y
    exact ⟨fun h => h.elim And.left And.left, fun h => (em (e y = l)).imp (⟨h, ·⟩) (⟨h, ·⟩)⟩
  have h3 : (W.rim L).ncard = n 0 + n 1 + n 2 := by
    rw [← hn 0, ← hn 1, ← hn 2, ← ncard_union_eq (disjoint_left.2 fun y hy hy' => by
        have := hy.2.symm.trans hy'.2; simp at this) (hfin.subset (hle 0)) (hfin.subset (hle 1)),
      ← ncard_union_eq (disjoint_left.2 fun y hy hy' => by
        rcases hy with hy | hy <;> have := hy.2.symm.trans hy'.2 <;> simp at this)
        ((hfin.subset (hle 0)).union (hfin.subset (hle 1))) (hfin.subset (hle 2))]
    congr 1
    ext y
    refine ⟨fun h => ?_, fun h => h.elim (fun h => h.elim And.left And.left) And.left⟩
    rcases (show e y = 0 ∨ e y = 1 ∨ e y = 2 by generalize e y = v; revert v; decide)
      with h' | h' | h'
    exacts [Or.inl (Or.inl ⟨h, h'⟩), Or.inl (Or.inr ⟨h, h'⟩), Or.inr ⟨h, h'⟩]
  rw [← hn l]
  omega

omit [T2Space F] [T2Space M] hp ht in
/-- When every end has a ray, the three blocks have the sizes of the three ends in some order. -/
theorem exists_equiv_blocks (hpos : ∀ l, 0 < n l) :
    ∃ σ : Fin 3 ≃ Fin 3,
      ∀ l, {y ∈ W.rim L | slitBlock (W.rimPlace y) = σ l}.ncard = n l := by
  obtain ⟨e, he, hn⟩ := hW.exists_endMap hS hR hs
  choose y hy using fun l => nonempty_of_ncard_ne_zero (s := {y ∈ W.rim L | e y = l})
    (by rw [hn l]; exact (hpos l).ne')
  have hinj : Injective fun l => slitBlock (W.rimPlace (y l)) := fun k k' h => by
    have := (he _ (hy k).1 _ (hy k').1).1 h
    rwa [(hy k).2, (hy k').2] at this
  refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hinj), fun l => ?_⟩
  rw [← hn l]
  congr 1
  ext z
  exact and_congr_right fun hz => by rw [Equiv.ofBijective_apply, he z hz _ (hy l).1, (hy l).2]

omit hS hR hs ht

/-- **A pair in a block stays one at a larger radius.** Beyond the radius the shadow is that of a
picture, whose rays continue the two points. -/
theorem exists_pair_of_le {ρ' c₂ ε₂ : ℝ} {W₂ : FibreWindow I o p}
    (hW₂ : IsSlitWindow ψ c₂ ε₂ W₂) (hcc : c ≤ c₂) (hψ : ∀ z, z ≠ -1 → z ≠ 1 → ContinuousAt ψ z)
    (hS : IsSlitPicture ψ ρ a (p '' L₀.image)) (hR : IsSlitRadius ψ ρ a (p '' L₀.image) c)
    (hX : ∀ z ∈ doubleSlitPlane, c ≤ ‖slitMap.symm z‖ →
      (ψ z ∈ p '' L.image ↔ ψ z ∈ p '' L₀.image))
    (hS₂ : IsSlitPicture ψ ρ' a (p '' L.image)) (hR₂ : IsSlitRadius ψ ρ' a (p '' L.image) c₂)
    (hs : InjOn p L.image) {y z : M} (hy : y ∈ W.rim L) (hz : z ∈ W.rim L)
    (hyz : W.IsJoined L y z) (hne : z ≠ y)
    (hblock : slitBlock (W.rimPlace y) = slitBlock (W.rimPlace z)) :
    ∃ y' ∈ W₂.rim L, ∃ z' ∈ W₂.rim L, W₂.IsJoined L y' z' ∧ z' ≠ y' ∧
      slitBlock (W₂.rimPlace y') = slitBlock (W₂.rimPlace z') := by
  have hρ4 : ρ / 4 ≤ 1 / 200 := by linarith [hS.le, hS.pos]
  have hρ'4 : ρ' / 4 ≤ 1 / 200 := by linarith [hS₂.le, hS₂.pos]
  have hray : ∀ {w}, w ∈ W.rim L → ∃ l j, ∃ r ∈ Ioo 0 (ρ / 4),
      p w = ψ (slitEnd l r (a l j)) ∧ ‖slitMap.symm (slitEnd l r (a l j))‖ = c := fun {w} hw => by
    obtain ⟨v, hv, hwv, hvc⟩ := hW.exists_of_mem_rim hw
    obtain ⟨l, j, r, hr, rfl⟩ :=
      hR.outer v hv ((hX v hv hvc.ge).1 (hwv ▸ mem_image_of_mem p hw.1)) hvc.ge
    exact ⟨l, j, r, hr, hwv, hvc⟩
  set Y := p '' L.image ∩ W₂.closedDisc 1
  have hdisc : ∀ {v}, v ∈ doubleSlitPlane → (ψ v ∈ W₂.closedDisc 1 ↔ ‖slitMap.symm v‖ ≤ c₂) :=
    fun {v} hv => by
      have h := hW₂.mem_closedDisc_iff hv hW₂.pos.le hW₂.lt_one
      rwa [div_self (ballScale_pos hW₂.pos hW₂.lt_one).ne'] at h
  -- the ray out to the larger circle
  have hout : ∀ {w : M} {l : Fin 3} {j : Fin (n l)} {r : ℝ}, w ∈ W.rim L → r ∈ Ioo 0 (ρ / 4) →
      p w = ψ (slitEnd l r (a l j)) → ‖slitMap.symm (slitEnd l r (a l j))‖ = c →
      ∃ w' ∈ W₂.rim L, ∃ r₂ ∈ Ioo 0 (ρ' / 4), p w' = ψ (slitEnd l r₂ (a l j)) ∧
        ‖slitMap.symm (slitEnd l r₂ (a l j))‖ = c₂ ∧ p w' ∈ connectedComponentIn Y (p w) := by
    intro w l j r hw hr hwr hwc
    have hat := abs_le.1 (hS.abs_lt l j).le
    obtain ⟨g, -, hg⟩ := exists_slitLevel l (by linarith [hS₂.pos] : (0 : ℝ) < ρ' / 4) hρ'4
      (fun t ht => hR₂.inner l t (abs_le.2 ht) _ ⟨le_rfl, by linarith [hS₂.pos]⟩) hW₂.lt_one
    obtain ⟨hr₂, hc₂, -⟩ := hg _ hat
    set r₂ := g (a l j)
    have hanti := strictAntiOn_norm_slitEnd l (hS.abs_lt l j).le
    have hle : r₂ ≤ r := (hanti.le_iff_ge ⟨hr.1, hr.2.le.trans hρ4⟩
      ⟨hr₂.1, hr₂.2.le.trans hρ'4⟩).1 (by rw [hwc, hc₂]; exact hcc)
    have hpl : ∀ x ∈ Icc r₂ r, slitEnd l x (a l j) ∈ doubleSlitPlane := fun x hx =>
      slitEnd_mem l (hS.abs_lt l j).le (hr₂.1.trans_le hx.1) (hx.2.trans (hr.2.le.trans hρ4))
    have hseg : (fun x => ψ (slitEnd l x (a l j))) '' Icc r₂ r ⊆ Y := by
      rintro _ ⟨x, hx, rfl⟩
      have hxI : x ∈ Ioc 0 (1 / 200 : ℝ) :=
        ⟨hr₂.1.trans_le hx.1, hx.2.trans (hr.2.le.trans hρ4)⟩
      refine ⟨(hX _ (hpl x hx) ?_).2 ((hS.ends l x _ hxI.1 (by linarith [hx.2, hr.2, hS.pos])).2
        ⟨j, 0, by simp⟩), (hdisc (hpl x hx)).2 ?_⟩
      · exact hwc.ge.trans (hanti.antitoneOn hxI ⟨hr.1, hr.2.le.trans hρ4⟩ hx.2)
      · exact (hanti.antitoneOn ⟨hr₂.1, hr₂.2.le.trans hρ'4⟩ hxI hx.1).trans hc₂.le
    have hcont : ContinuousOn (fun x => ψ (slitEnd l x (a l j))) (Icc r₂ r) := fun x hx => by
      have hne := doubleSlitPlane_subset_compl (hpl x hx)
      exact ((hψ _ (fun e => hne (Or.inl e)) fun e => hne (Or.inr e)).comp
        (f := fun x => slitEnd l x (a l j))
        (differentiableAt_slitEnd l (hr₂.1.trans_le hx.1).ne' _).continuousAt).continuousWithinAt
    obtain ⟨w', hw', hpw'⟩ := (hseg (mem_image_of_mem _ (left_mem_Icc.2 hle))).1
    refine ⟨w', hW₂.mem_rim_of_norm_eq hw' (hpl _ (left_mem_Icc.2 hle)) hpw' hc₂, r₂, hr₂, hpw',
      hc₂, ?_⟩
    exact (isPreconnected_Icc.image _ hcont).subset_connectedComponentIn
      ⟨r, right_mem_Icc.2 hle, hwr.symm⟩ hseg ⟨r₂, left_mem_Icc.2 hle, hpw'.symm⟩
  obtain ⟨l, j, r, hr, hyr, hyc⟩ := hray hy
  obtain ⟨l', j', r', hr', hzr, hzc⟩ := hray hz
  obtain rfl : l = l' :=
    (hW.slitBlock_rimPlace_eq_iff hS hr hr' hyr hyc hzr hzc).1 hblock
  obtain ⟨y', hy', r₂, hr₂, hyr₂, hyc₂, hyY⟩ := hout hy hr hyr hyc
  obtain ⟨z', hz', r₂', hr₂', hzr₂, hzc₂, hzY⟩ := hout hz hr' hzr hzc
  refine ⟨y', hy', z', hz', ?_, fun h => hne ?_,
    (hW₂.slitBlock_rimPlace_eq_iff hS₂ hr₂ hr₂' hyr₂ hyc₂ hzr₂ hzc₂).2 rfl⟩
  · rw [FibreWindow.isJoined_iff_mem_connectedComponentIn hp (hs.mono inter_subset_left)
      (W₂.rim_subset L hy') (W₂.rim_subset L hz'), ← connectedComponentIn_eq hyY]
    have hsub : p '' L.image ∩ W.closedDisc 1 ⊆ Y := by
      rintro _ ⟨hw, v, hv, rfl⟩
      have hvm := slitCoord_mem c ε v
      have hb : W.base v = ψ (slitCoord c ε v) := by rw [hW.base_eq, comp_apply]
      refine ⟨hw, hb ▸ (hdisc hvm).2 (le_trans ?_ hcc)⟩
      rw [(norm_slitMap_symm_slitCoord_le_iff hW.pos hW.lt_one hW.pos.le hW.lt_one hW.sq_eq v).1,
        div_self (ballScale_pos hW.pos hW.lt_one).ne']
      exact hv
    have hzy : p z ∈ connectedComponentIn Y (p y) := connectedComponentIn_mono _ hsub
      ((FibreWindow.isJoined_iff_mem_connectedComponentIn hp (hs.mono inter_subset_left)
        (W.rim_subset L hy) (W.rim_subset L hz)).1 hyz)
    rwa [connectedComponentIn_eq hzy]
  · obtain ⟨-, -, m, hm⟩ := eq_of_slitEnd_eq hr₂.1 (hr₂.2.le.trans hρ'4) hr₂'.1
      (hr₂'.2.le.trans hρ'4) (hW₂.injOn
        (doubleSlitPlane_subset_compl
          (slitEnd_mem l (hS.abs_lt l j).le hr₂.1 (hr₂.2.le.trans hρ'4)))
        (doubleSlitPlane_subset_compl
          (slitEnd_mem l (hS.abs_lt l j').le hr₂'.1 (hr₂'.2.le.trans hρ'4)))
        (by rw [← hyr₂, ← hzr₂, h]))
    have hm1 : |(m : ℝ)| < 1 := by
      rw [abs_lt]
      constructor <;> linarith [abs_lt.1 (hS.abs_lt l j), abs_lt.1 (hS.abs_lt l j')]
    obtain rfl : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hm1)
    obtain rfl : j' = j := hS.injective l (by simpa using hm)
    rw [((strictAntiOn_norm_slitEnd l (hS.abs_lt l j').le).injOn.eq_iff
      ⟨hr'.1, hr'.2.le.trans hρ4⟩ ⟨hr.1, hr.2.le.trans hρ4⟩).1 (hzc.trans hyc.symm)] at hzr
    exact hs hz.1 hy.1 (hzr.trans hyr.symm)

end IsSlitWindow

end Canon

end
