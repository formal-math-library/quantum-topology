/-
The exchange between the levels on the two sides of a birth of indices one and two.
-/
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Births.OneTwo.Exchange
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Presentation.HollowLevel

/-!
# The exchange of levels

In the chart of a birth the exchange carries the old level off the circle onto the born level off
the oval and beyond the radius sixty nothing moves.  So it is a map between copies of the two
levels, a diffeomorphism of the complements of the two circles that preserves the orientations,
as it carries upward vectors to upward vectors.

## Main results

* `HandleCalculus.IsLevelCopy.preservesAt_lift`
* `HandleCalculus.exists_levelExchange`
-/

noncomputable section

open Set Filter Function Module Metric
open scoped Manifold ContDiff Topology
open Kirby Kirby.Straightening
open Canon (ClosedOrientedManifold PreservesOrientationAt)

namespace HandleCalculus

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {M : Type} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]
  {N N' : Cerf.Node M} {o : Manifold.Orientation (𝓡 4) M} {Y Y' : ClosedOrientedManifold 3}
  {j : Y.carrier → M} {j' : Y'.carrier → M}

/-- A map between copies of two levels that is read by an orientation preserving map of the
four-manifold which carries an upward vector to an upward vector preserves the orientations. -/
theorem IsLevelCopy.preservesAt_lift (hN : N.IsRegular) (hj : IsLevelCopy N o Y j)
    (hj' : IsLevelCopy N' o Y' j') {f : Y.carrier → Y'.carrier} {y : Y.carrier}
    (hf : MDifferentiableAt (𝓡 3) (𝓡 3) f y) (hbij : Bijective (mfderiv (𝓡 3) (𝓡 3) f y))
    {Ψ : M → M} (hΨd : MDifferentiableAt (𝓡 4) (𝓡 4) Ψ (j y)) (hΨ : o.PreservesAt o Ψ (j y))
    (hev : j' ∘ f =ᶠ[𝓝 y] Ψ ∘ j)
    (hup : ∃ v : TangentSpace (𝓡 4) (j y),
      (0 : ℝ) < mfderiv (𝓡 4) 𝓘(ℝ, ℝ) N.cut (j y) v ∧
        (0 : ℝ) < mfderiv (𝓡 4) 𝓘(ℝ, ℝ) N'.cut (Ψ (j y))
          (mfderiv (𝓡 4) (𝓡 4) Ψ (j y) v)) :
    (Manifold.Orientation.ofOther Y.orientation).PreservesAt
      (Manifold.Orientation.ofOther Y'.orientation) f y := by
  obtain ⟨B, hB, hBo⟩ := hΨ
  obtain ⟨v, hv, hv'⟩ := hup
  let v₀ : E4 := v
  let D : E3 →L[ℝ] E3 := mfderiv (𝓡 3) (𝓡 3) f y
  let A : E3 ≃ₗ[ℝ] E3 := LinearEquiv.ofBijective D.toLinearMap hbij
  refine ⟨A, fun _ => rfl, ?_⟩
  obtain ⟨hrk, hor⟩ := hj.2.2.2.2
  obtain ⟨hrk', hor'⟩ := hj'.2.2.2.2
  have : Nonempty (Fin (finrank ℝ E3)) := ⟨⟨0, by simp⟩⟩
  let ro : _root_.Orientation ℝ E3 (Fin (finrank ℝ E3)) :=
    (Manifold.Orientation.ofOther Y.orientation).toFun y
  let b : Basis (Fin (finrank ℝ E3)) ℝ E3 := (finBasis ℝ E3).adjustToOrientation ro
  have hb : b.orientation = ro := Basis.orientation_adjustToOrientation _ _
  let Dj : E3 →L[ℝ] E4 := mfderiv (𝓡 3) (𝓡 4) j y
  let Dj' : E3 →L[ℝ] E4 := mfderiv (𝓡 3) (𝓡 4) j' (f y)
  let Dh : E4 →L[ℝ] ℝ := mfderiv (𝓡 4) 𝓘(ℝ, ℝ) N.cut (j y)
  let B' : E4 ≃ₗ[ℝ] E4 := B
  have hd : ∀ u, Dj' (A u) = B' (Dj u) := fun u => by
    have hc := hev.mfderiv_eq (I := 𝓡 3) (I' := 𝓡 4)
    rw [mfderiv_comp y (hj'.1.mdifferentiableAt (by simp)) hf,
      mfderiv_comp y hΨd (hj.1.mdifferentiableAt (by simp))] at hc
    exact (DFunLike.congr_fun hc u).trans (hB _).symm
  have hlevel : ∀ a, Dh (Dj a) = 0 := fun a => by
    have hc := mfderiv_comp y (hN.contMDiff_cut.mdifferentiableAt (by simp) (x := j y))
      (hj.1.mdifferentiableAt (by simp))
    have h0 : N.cut ∘ j = fun _ => (0 : ℝ) :=
      funext fun z => (hj.2.2.1 ▸ mem_range_self z : j z ∈ N.level)
    rw [h0, mfderiv_const] at hc
    exact (congrArg (fun L : E3 →L[ℝ] ℝ => L a) hc).symm
  let w : Fin (finrank ℝ E3 + 1) → E4 := Fin.cons v₀ fun i => Dj (b i)
  have hw : LinearIndependent ℝ w := by
    rw [linearIndependent_finCons]
    refine ⟨b.linearIndependent.map' Dj.toLinearMap (LinearMap.ker_eq_bot.2 (hj.2.2.2.1 y)),
      fun hm => ?_⟩
    have hle : Submodule.span ℝ (range fun i => Dj (b i)) ≤ LinearMap.ker Dh.toLinearMap :=
      Submodule.span_le.2 (range_subset_iff.2 fun i => hlevel _)
    have h0 : Dh v₀ = 0 := hle hm
    exact (ne_of_gt (show (0 : ℝ) < Dh v₀ from hv)) h0
  let c : Basis (Fin (finrank ℝ E4)) ℝ E4 :=
    (basisOfLinearIndependentOfCardEqFinrank hw (by simp)).reindex (finCongr hrk)
  have hc : ∀ k, c (Fin.cast hrk k) = w k := fun k => by simp [c, finCongr]
  have hc0 : 0 < Dh (c (Fin.cast hrk 0)) := by
    rw [hc]
    exact hv
  have hcs : ∀ i : Fin (finrank ℝ E3), c (Fin.cast hrk i.succ) = Dj (b i) := fun i => hc i.succ
  have ho := (hor y b c hc0 hcs).1 hb
  have hx : j' (f y) = Ψ (j y) := hev.self_of_nhds
  let c' : Basis (Fin (finrank ℝ E4)) ℝ E4 := c.map B'
  let oj : _root_.Orientation ℝ E4 (Fin (finrank ℝ E4)) := o.toFun (j y)
  have hco : c'.orientation = o.toFun (Ψ (j y)) := by
    refine Eq.trans ?_ hBo
    refine ((Basis.orientation_map c B').trans ?_)
    rw [show c.orientation = oj from ho]
    show _root_.Orientation.map _ B' oj = _root_.Orientation.reindex ℝ E4
      (finCongr (rfl : finrank ℝ E4 = finrank ℝ E4)) (_root_.Orientation.map _ B' oj)
    simp
  have hb' := hor' (f y) (b.map A) c'
  rw [hx] at hb'
  have hres := (hb' (lt_of_lt_of_eq hv' (congrArg _ ?_)) fun i => ?_).2 hco
  · show _root_.Orientation.reindex ℝ E3 (finCongr A.finrank_eq)
      (_root_.Orientation.map _ A ro) = _
    rw [← hb, ← Basis.orientation_map, ← hres]
    rfl
  · show _ = B' (c (Fin.cast hrk 0))
    rw [hc]
    exact (hB v).symm
  · show B' (c (Fin.cast hrk i.succ)) = Dj' (A (b i))
    rw [hd, hcs]

variable {ψ : OpenPartialHomeomorph M E4}

omit [IsManifold (𝓡 4) ∞ M] in
/-- The differential of the inverse of a chart is bijective. -/
theorem bijective_mfderiv_symm (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 4) ∞ M) {q : E4}
    (hq : q ∈ ψ.target) : Bijective (mfderiv (𝓡 4) (𝓡 4) ψ.symm q) :=
  OpenPartialHomeomorph.MDifferentiable.mfderiv_bijective
    (OpenPartialHomeomorph.MDifferentiable.symm
      ⟨(contMDiffOn_of_mem_maximalAtlas hψ).mdifferentiableOn (by simp),
        (contMDiffOn_symm_of_mem_maximalAtlas hψ).mdifferentiableOn (by simp)⟩) hq

/-- An orientation preserving map of the chart preserves every orientation of the manifold. -/
theorem preservesAt_conj (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 4) ∞ M) {r : ℝ}
    (hball : ball (0 : E4) r ⊆ ψ.target) {g : E4 → E4} {q : E4} (hq : q ∈ ball (0 : E4) r)
    (hgq : g q ∈ ball (0 : E4) r) (hg : ContDiffAt ℝ ∞ g q) (hdet : 0 < (fderiv ℝ g q).det) :
    o.PreservesAt o (ψ.symm ∘ g ∘ ψ) (ψ.symm q) := by
  have hs : ∀ p ∈ ball (0 : E4) r, ContMDiffAt (𝓡 4) (𝓡 4) ∞ ψ.symm p := fun p hp =>
    (contMDiffOn_symm_of_mem_maximalAtlas hψ).contMDiffAt (ψ.open_target.mem_nhds (hball hp))
  have hb : ∀ p ∈ ball (0 : E4) r, Bijective (mfderiv (𝓡 4) (𝓡 4) ψ.symm p) := fun p hp =>
    bijective_mfderiv_symm hψ (hball hp)
  have hr : (0 : ℝ) < r := (norm_nonneg q).trans_lt (mem_ball_zero_iff.1 hq)
  have key : ∀ o' : Manifold.Orientation (𝓡 4) M,
      (Manifold.Orientation.euclidean 4).PreservesAt o' ψ.symm 0 →
      o'.PreservesAt o' (ψ.symm ∘ g ∘ ψ) (ψ.symm q) := fun o' h₀ => by
    have hall : ∀ p ∈ ball (0 : E4) r,
        (Manifold.Orientation.euclidean 4).PreservesAt o' ψ.symm p := fun p hp =>
      h₀.of_isPreconnected (convex_ball (0 : E4) r).isPreconnected
        (fun x hx => (hs x hx).of_le (by simp)) hb (mem_ball_self hr) hp
    have hgp : (Manifold.Orientation.euclidean 4).PreservesAt
        (Manifold.Orientation.euclidean 4) g q := by
      rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos]
      exact (Manifold.Orientation.basisFun_det_apply_single (fderiv ℝ g q).toLinearMap).symm ▸ hdet
    have hgd : MDifferentiableAt (𝓡 4) (𝓡 4) g q := hg.contMDiffAt.mdifferentiableAt (by simp)
    have hψd : MDifferentiableAt (𝓡 4) (𝓡 4) ψ (ψ.symm q) :=
      (contMDiffOn_of_mem_maximalAtlas hψ).contMDiffAt
        (ψ.open_source.mem_nhds (ψ.map_target (hball hq))) |>.mdifferentiableAt (by simp)
    have e : ψ (ψ.symm q) = q := ψ.right_inv (hball hq)
    refine (hall q hq).of_comp_right ?_ ?_ ((hs q hq).mdifferentiableAt (by simp))
    · refine ((hall _ hgq).comp hgp ((hs _ hgq).mdifferentiableAt (by simp)) hgd
        ).congr_of_eventuallyEq ?_
      filter_upwards [ψ.open_target.mem_nhds (hball hq)] with p hp
      simp [ψ.right_inv hp]
    · exact MDifferentiableAt.comp _ ((e.symm ▸ (hs _ hgq).mdifferentiableAt (by simp)))
        (MDifferentiableAt.comp _ (e.symm ▸ hgd) hψd)
  rcases Manifold.Orientation.preservesAt_or_neg (Manifold.Orientation.euclidean 4) o
    (hb 0 (mem_ball_self hr)) with h | h
  · exact key o h
  · exact Manifold.Orientation.preservesAt_neg_neg_iff.1 (key (-o) h)

/-- The circle and the oval lie in the ball of radius three. -/
theorem norm_le_of_mem_ring_or_oval {q : E4} (h : q ∈ birthRing ∨ q ∈ birthOval) : ‖q‖ ≤ 3 := by
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero,
    Kirby.Straightening.norm_sq_eq]
  rcases h with ⟨h0, h1⟩ | ⟨-, h2, h3⟩
  · rw [sheet_eq_of_birthFlat h0, h1]
    norm_num [sheet]
  · have := norm_sub_le (firstCoord q + 1) 1
    simp only [add_sub_cancel_right, norm_one] at this
    rw [h2, norm_zero]
    nlinarith [norm_nonneg (firstCoord q)]

/-- **The exchange of levels.**  A copy of the old level off the circle is carried onto a copy of
the born level off the oval by an orientation preserving diffeomorphism that is the exchange in the
chart and does not move what lies beyond the radius sixty. -/
theorem exists_levelExchange [T2Space M] (hN : N.IsRegular) (hN' : N'.IsRegular) {a : ℝ}
    (ha : 0 < a) (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 4) ∞ M)
    (hball : closedBall (0 : E4) 128 ⊆ ψ.target)
    (hcut : ∀ x ∈ ψ.source,
      N.cut x = a * Cerf.birthFlat (ψ x) ∧ N'.cut x = a * Cerf.birthHeight (ψ x))
    (hout : ∀ x ∉ ψ.source, N'.cut x = N.cut x) (hj : IsLevelCopy N o Y j)
    (hj' : IsLevelCopy N' o Y' j') :
    ∃ ι : Y.carrier → Y'.carrier,
      (∀ y, j y ∉ ψ.symm '' birthRing → IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ι y ∧
        PreservesOrientationAt Y.orientation Y'.orientation ι y) ∧
      InjOn ι {y | j y ∉ ψ.symm '' birthRing} ∧
      ι '' {y | j y ∉ ψ.symm '' birthRing} = {y | j' y ∉ ψ.symm '' birthOval} ∧
      (∀ y, j y ∈ ψ.source → ‖ψ (j y)‖ ≤ 128 → j y ∉ ψ.symm '' birthRing →
        j' (ι y) = ψ.symm (exchangeMap (ψ (j y)))) ∧
      ∀ y, j y ∉ ψ.symm '' closedBall 0 60 → j' (ι y) = j y := by
  classical
  set R : Set M := ψ.symm '' birthRing
  set O : Set M := ψ.symm '' birthOval
  set Q : Set M := ψ.symm '' closedBall 0 60
  have h60 : closedBall (0 : E4) 60 ⊆ ψ.target :=
    (closedBall_subset_closedBall (by norm_num)).trans hball
  have hQ : IsClosed Q := ((isCompact_closedBall (0 : E4) 60).image_of_continuousOn
    (ψ.continuousOn_symm.mono h60)).isClosed
  have hROQ : ∀ q, q ∈ birthRing ∨ q ∈ birthOval → q ∈ closedBall (0 : E4) 60 := fun q hq =>
    mem_closedBall_zero_iff.2 ((norm_le_of_mem_ring_or_oval hq).trans (by norm_num))
  have hRc : IsClosed R := by
    have h : IsCompact birthRing := by
      refine (isCompact_closedBall (0 : E4) 60).of_isClosed_subset ?_ fun q hq => hROQ q (.inl hq)
      exact (isClosed_eq (show Continuous Cerf.birthFlat by unfold Cerf.birthFlat; fun_prop)
        continuous_const).inter (isClosed_eq contDiff_firstCoord.continuous continuous_const)
    exact (h.image_of_continuousOn
      (ψ.continuousOn_symm.mono fun q hq => h60 (hROQ q (.inl hq)))).isClosed
  have hQsrc : ∀ x ∈ Q, x ∈ ψ.source ∧ ‖ψ x‖ ≤ 60 := by
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨ψ.map_target (h60 hq), by rw [ψ.right_inv (h60 hq)]; exact mem_closedBall_zero_iff.1 hq⟩
  have hQof : ∀ x ∈ ψ.source, ‖ψ x‖ ≤ 60 → x ∈ Q := fun x hx hn =>
    ⟨ψ x, mem_closedBall_zero_iff.2 hn, ψ.left_inv hx⟩
  have hoff : ∀ x ∉ Q, N'.cut x = N.cut x := fun x hx => by
    by_cases hs : x ∈ ψ.source
    · have hn : 60 < ‖ψ x‖ := not_le.1 fun h => hx (hQof x hs h)
      rw [(hcut x hs).1, (hcut x hs).2, Cerf.birthHeight, Cerf.birthCutoff,
        Real.smoothTransition.zero_of_nonpos (by nlinarith : 2 - ‖ψ x‖ ^ 2 / 1024 ≤ 0)]
      simp
    · exact hout x hs
  have hflat : ∀ y, j y ∈ ψ.source → Cerf.birthFlat (ψ (j y)) = 0 := fun y hy => by
    have h0 : N.cut (j y) = 0 := (hj.2.2.1 ▸ mem_range_self y : j y ∈ N.level)
    rw [(hcut _ hy).1] at h0
    exact (mul_eq_zero.1 h0).resolve_left ha.ne'
  have hnR : ∀ y, j y ∈ ψ.source → j y ∉ R → ψ (j y) ∉ birthRing := fun y hy hR hm =>
    hR ⟨_, hm, ψ.left_inv hy⟩
  have hle : ∀ q, Cerf.birthFlat q = 0 → q ∉ birthRing → ‖q‖ ≤ 60 → ‖exchangeMap q‖ ≤ 60 :=
    fun q h hr hn => (hn.lt_or_eq).elim (fun h' => (norm_exchangeMap_lt h hr h').le) fun h' => by
      rw [(exchangeMap_eq_self_of_far h h'.ge).2]
      exact hn
  set E : Y.carrier → M := fun y =>
    if j y ∈ Q then ψ.symm (exchangeMap (ψ (j y))) else j y
  -- in the ball it is the exchange
  have hEin : ∀ y, j y ∈ ψ.source → j y ∉ R → E y = ψ.symm (exchangeMap (ψ (j y))) :=
    fun y hy hR => by
      by_cases h : j y ∈ Q
      · exact if_pos h
      · have hn : 60 < ‖ψ (j y)‖ := not_le.1 fun h' => h (hQof _ hy h')
        rw [show E y = j y from if_neg h, (exchangeMap_eq_self_of_far (hflat y hy) hn.le).2,
          ψ.left_inv hy]
  have hEmem : ∀ y, j y ∉ R → E y ∈ N'.level ∧ E y ∉ O := fun y hR => by
    by_cases h : j y ∈ Q
    · obtain ⟨hy, hn⟩ := hQsrc _ h
      obtain ⟨h0, hO, -⟩ := exchangeMap_mem (hflat y hy) (hnR y hy hR)
      have ht : exchangeMap (ψ (j y)) ∈ ψ.target :=
        h60 (mem_closedBall_zero_iff.2 (hle _ (hflat y hy) (hnR y hy hR) hn))
      rw [hEin y hy hR]
      refine ⟨?_, fun ⟨q, hq, e⟩ => hO ?_⟩
      · show N'.cut _ = 0
        rw [(hcut _ (ψ.map_target ht)).2, ψ.right_inv ht, h0, mul_zero]
      · rwa [← ψ.symm.injOn (h60 (hROQ q (.inr hq))) ht e]
    · rw [show E y = j y from if_neg h]
      refine ⟨(hoff _ h).trans (hj.2.2.1 ▸ mem_range_self y : j y ∈ N.level), ?_⟩
      rintro ⟨q, hq, e⟩
      exact h (e ▸ mem_image_of_mem _ (hROQ q (.inr hq)))
  have hne : Nonempty Y'.carrier := by
    set q : E4 := WithLp.toLp 2 ![0, Real.sqrt 5000, Real.sqrt 5000, 0]
    have hqn : ‖q‖ = 100 := by
      rw [EuclideanSpace.norm_eq, Real.sqrt_eq_iff_eq_sq (Finset.sum_nonneg fun i _ =>
        sq_nonneg _) (by norm_num)]
      simp [q, Fin.sum_univ_four]
      norm_num
    have hqt : q ∈ ψ.target := hball (mem_closedBall_zero_iff.2 (by linarith))
    have hmem : ψ.symm q ∈ N'.level := by
      show N'.cut _ = 0
      rw [(hcut _ (ψ.map_target hqt)).2, ψ.right_inv hqt, Cerf.birthHeight, Cerf.birthCutoff,
        Real.smoothTransition.zero_of_nonpos (by rw [hqn]; norm_num)]
      simp [q, Cerf.birthFlat]
    obtain ⟨y, -⟩ : ψ.symm q ∈ range j' := hj'.2.2.1.symm ▸ hmem
    exact ⟨y⟩
  set ι : Y.carrier → Y'.carrier := invFun j' ∘ E
  have hjι : ∀ y, j y ∉ R → j' (ι y) = E y := fun y hR => hj'.apply_invFun (hEmem y hR).1
  -- near every point the map is read by a map of the four-manifold
  have hloc : ∀ y, j y ∉ R → ∃ Ψ : M → M, ContMDiffAt (𝓡 4) (𝓡 4) ∞ Ψ (j y) ∧
      o.PreservesAt o Ψ (j y) ∧ E =ᶠ[𝓝 y] Ψ ∘ j ∧ ∃ v : TangentSpace (𝓡 4) (j y),
        (0 : ℝ) < mfderiv (𝓡 4) 𝓘(ℝ, ℝ) N.cut (j y) v ∧
          (0 : ℝ) < mfderiv (𝓡 4) 𝓘(ℝ, ℝ) N'.cut (Ψ (j y))
            (mfderiv (𝓡 4) (𝓡 4) Ψ (j y) v) := by
    intro y hR
    by_cases hQy : j y ∈ Q
    · obtain ⟨hy, hn⟩ := hQsrc _ hQy
      set q := ψ (j y)
      have hr := hnR y hy hR
      have hp : firstCoord q ≠ -1 := firstCoord_ne (hflat y hy) hr
      have hq : q ∈ ball (0 : E4) 128 := mem_ball_zero_iff.2 (hn.trans_lt (by norm_num))
      have hgq : exchangeMap q ∈ ball (0 : E4) 128 :=
        mem_ball_zero_iff.2 ((hle q (hflat y hy) hr hn).trans_lt (by norm_num))
      have hb : ball (0 : E4) 128 ⊆ ψ.target := ball_subset_closedBall.trans hball
      have e : ψ.symm q = j y := ψ.left_inv hy
      have hψy : ContMDiffAt (𝓡 4) (𝓡 4) ∞ ψ (j y) :=
        (contMDiffOn_of_mem_maximalAtlas hψ).contMDiffAt (ψ.open_source.mem_nhds hy)
      have hsq : ContMDiffAt (𝓡 4) (𝓡 4) ∞ ψ.symm (exchangeMap q) :=
        (contMDiffOn_symm_of_mem_maximalAtlas hψ).contMDiffAt (ψ.open_target.mem_nhds (hb hgq))
      have hΨs : ContMDiffAt (𝓡 4) (𝓡 4) ∞ (ψ.symm ∘ exchangeMap ∘ ψ) (j y) :=
        ContMDiffAt.comp (g := ψ.symm) (f := exchangeMap ∘ ψ) (j y) hsq
          ((contDiffAt_exchangeMap hp).contMDiffAt.comp (j y) hψy)
      refine ⟨ψ.symm ∘ exchangeMap ∘ ψ, ?_, ?_, ?_, ?_⟩
      · exact hΨs
      · rw [← e]
        exact preservesAt_conj hψ hb hq hgq (contDiffAt_exchangeMap hp)
          (det_fderiv_exchangeMap_pos hp)
      · have hU : ∀ᶠ z in 𝓝 (j y), z ∈ ψ.source ∧ z ∉ R :=
          Filter.Eventually.and (ψ.open_source.mem_nhds hy) (hRc.isOpen_compl.mem_nhds hR)
        exact (hj.1.continuous.continuousAt.eventually hU).mono fun z hz => hEin z hz.1 hz.2
      · obtain ⟨v, hv, hv'⟩ := exists_upward_exchange (hflat y hy) hr
        have hs : MDifferentiableAt (𝓡 4) (𝓡 4) ψ.symm q :=
          ((contMDiffOn_symm_of_mem_maximalAtlas hψ).contMDiffAt
            (ψ.open_target.mem_nhds (hb hq))).mdifferentiableAt (by simp)
        refine ⟨mfderiv (𝓡 4) (𝓡 4) ψ.symm q v, ?_, ?_⟩
        · have hev : N.cut ∘ ψ.symm =ᶠ[𝓝 q] fun p => a * Cerf.birthFlat p :=
            eventually_of_mem (ψ.open_target.mem_nhds (hb hq)) fun p hp => by
              show N.cut _ = _
              rw [(hcut _ (ψ.map_target hp)).1, ψ.right_inv hp]
          have hc := DFunLike.congr_fun (hev.mfderiv_eq (I := 𝓡 4) (I' := 𝓘(ℝ, ℝ))) v
          rw [mfderiv_comp q (hN.contMDiff_cut.mdifferentiableAt (by simp)) hs,
            mfderiv_eq_fderiv, fderiv_const_mul (by unfold Cerf.birthFlat; fun_prop)] at hc
          rw [← e]
          exact lt_of_lt_of_eq (mul_pos ha hv) hc.symm
        · have hev : (N'.cut ∘ ψ.symm ∘ exchangeMap ∘ ψ) ∘ ψ.symm =ᶠ[𝓝 q]
              fun p => a * Cerf.birthHeight (exchangeMap p) := by
            filter_upwards [ψ.open_target.mem_nhds (hb hq),
              (contDiffAt_exchangeMap hp).continuousAt.preimage_mem_nhds
                (ψ.open_target.mem_nhds (hb hgq))] with p hp1 hp2
            show N'.cut (ψ.symm (exchangeMap (ψ (ψ.symm p)))) = _
            rw [ψ.right_inv hp1, (hcut _ (ψ.map_target hp2)).2, ψ.right_inv hp2]
          have hΨ : MDifferentiableAt (𝓡 4) (𝓡 4) (ψ.symm ∘ exchangeMap ∘ ψ) (ψ.symm q) :=
            e.symm ▸ hΨs.mdifferentiableAt (by simp)
          have hH : ContDiff ℝ ∞ Cerf.birthHeight := by
            rw [show Cerf.birthHeight =
              fun q => planeHeight (firstCoord q) (‖secondCoord q‖ ^ 2) from funext birthHeight_eq]
            exact ContDiff.comp (f := fun q : E4 => (firstCoord q, ‖secondCoord q‖ ^ 2))
              contDiff_planeHeight (contDiff_firstCoord.prodMk
                ((contDiff_norm_sq ℝ).comp contDiff_secondCoord))
          have hd : HasFDerivAt (fun p => a * Cerf.birthHeight (exchangeMap p))
              (a • (fderiv ℝ Cerf.birthHeight (exchangeMap q)).comp (fderiv ℝ exchangeMap q)) q :=
            (((hH.differentiable (by simp)) _).hasFDerivAt.comp q
              ((contDiffAt_exchangeMap hp).differentiableAt (by simp)).hasFDerivAt).const_mul a
          have hc := DFunLike.congr_fun (hev.mfderiv_eq (I := 𝓡 4) (I' := 𝓘(ℝ, ℝ))) v
          rw [mfderiv_comp q ((hN'.contMDiff_cut.mdifferentiableAt (by simp)).comp _ hΨ) hs,
            mfderiv_comp (ψ.symm q) (hN'.contMDiff_cut.mdifferentiableAt (by simp)) hΨ,
            mfderiv_eq_fderiv, hd.fderiv] at hc
          rw [← e]
          exact lt_of_lt_of_eq (mul_pos ha hv') hc.symm
    · refine ⟨id, contMDiffAt_id, o.preservesAt_id _, ?_, ?_⟩
      · exact (hj.1.continuous.continuousAt.eventually (hQ.isOpen_compl.mem_nhds hQy)).mono
          fun z hz => if_neg hz
      · have hev : N'.cut =ᶠ[𝓝 (j y)] N.cut := eventually_of_mem (hQ.isOpen_compl.mem_nhds hQy) hoff
        let D : E4 →L[ℝ] ℝ := mfderiv (𝓡 4) 𝓘(ℝ, ℝ) N.cut (j y)
        obtain ⟨v, hv⟩ := LinearMap.surjective_of_ne_zero (f := D.toLinearMap) (fun h0 =>
          hN.mfderiv_ne_zero (j y) (hj.2.2.1 ▸ mem_range_self y : j y ∈ N.level)
            (ContinuousLinearMap.ext fun v => LinearMap.congr_fun h0 v)) 1
        refine ⟨v, lt_of_lt_of_eq one_pos hv.symm, ?_⟩
        rw [mfderiv_id, id, hev.mfderiv_eq]
        exact lt_of_lt_of_eq one_pos hv.symm
  have hU : IsOpen {y | j y ∉ R} := hRc.isOpen_compl.preimage hj.1.continuous
  have hEs : ContMDiffOn (𝓡 3) (𝓡 4) ∞ E {y | j y ∉ R} := fun y hy => by
    obtain ⟨Ψ, hΨs, -, hev, -⟩ := hloc y hy
    exact ((hΨs.comp y (hj.1 y)).congr_of_eventuallyEq hev).contMDiffWithinAt
  have hιs : ContMDiffOn (𝓡 3) (𝓡 3) ∞ ι {y | j y ∉ R} :=
    hj'.contMDiffOn_invFun hN' hEs fun y hy => (hEmem y hy).1
  refine ⟨ι, fun y hy => ?_, fun y hy y₂ hy₂ e => ?_, ?_, fun y hys hn hy => ?_, fun y hy => ?_⟩
  · obtain ⟨Ψ, hΨs, hΨ, hev, hup⟩ := hloc y hy
    have hev' : j' ∘ ι =ᶠ[𝓝 y] Ψ ∘ j :=
      (show j' ∘ ι =ᶠ[𝓝 y] E from eventually_of_mem (hU.mem_nhds hy) hjι).trans hev
    have hιd : MDifferentiableAt (𝓡 3) (𝓡 3) ι y :=
      (hιs.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)
    have hb : Bijective (mfderiv (𝓡 3) (𝓡 3) ι y) := by
      refine hj'.bijective_mfderiv finrank_euclideanSpace_fin hιd hev' ?_
      rw [mfderiv_comp y (hΨs.mdifferentiableAt (by simp)) (hj.1.mdifferentiableAt (by simp))]
      obtain ⟨B, hB, -⟩ := hΨ
      let B' : E4 ≃ₗ[ℝ] E4 := B
      let DΨ : E4 →L[ℝ] E4 := mfderiv (𝓡 4) (𝓡 4) Ψ (j y)
      have hB' : ∀ u : E4, B' u = DΨ u := hB
      let Dj : E3 →L[ℝ] E4 := mfderiv (𝓡 3) (𝓡 4) j y
      show Injective (DΨ ∘ Dj)
      exact Injective.comp (g := DΨ) (f := Dj) (fun u u' h =>
        B'.injective ((hB' u).trans (h.trans (hB' u').symm))) (hj.2.2.2.1 y)
    refine ⟨Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (eventually_of_mem (hU.mem_nhds hy) fun z hz =>
        hιs.contMDiffAt (hU.mem_nhds hz)) hb, ?_⟩
    exact (Manifold.Orientation.preservesAt_iff_other _ _ ι y).1
      (hj.preservesAt_lift hN hj' hιd hb (hΨs.mdifferentiableAt (by simp)) hΨ hev' hup)
  · have e' : E y = E y₂ := by rw [← hjι y hy, ← hjι y₂ hy₂, e]
    by_cases h1 : j y ∈ Q <;> by_cases h2 : j y₂ ∈ Q
    · obtain ⟨hs1, hn1⟩ := hQsrc _ h1
      obtain ⟨hs2, hn2⟩ := hQsrc _ h2
      rw [hEin y hs1 hy, hEin y₂ hs2 hy₂] at e'
      have e2 := ψ.symm.injOn
        (h60 (mem_closedBall_zero_iff.2 (hle _ (hflat y hs1) (hnR y hs1 hy) hn1)))
        (h60 (mem_closedBall_zero_iff.2 (hle _ (hflat y₂ hs2) (hnR y₂ hs2 hy₂) hn2))) e'
      have e3 := congrArg exchangeInv e2
      rw [exchangeInv_exchangeMap (firstCoord_ne (hflat y hs1) (hnR y hs1 hy)),
        exchangeInv_exchangeMap (firstCoord_ne (hflat y₂ hs2) (hnR y₂ hs2 hy₂))] at e3
      exact hj.2.1.injective (ψ.injOn hs1 hs2 e3)
    · obtain ⟨hs1, hn1⟩ := hQsrc _ h1
      rw [hEin y hs1 hy, show E y₂ = j y₂ from if_neg h2] at e'
      exact absurd (e' ▸ mem_image_of_mem _
        (mem_closedBall_zero_iff.2 (hle _ (hflat y hs1) (hnR y hs1 hy) hn1))) h2
    · obtain ⟨hs2, hn2⟩ := hQsrc _ h2
      rw [hEin y₂ hs2 hy₂, show E y = j y from if_neg h1] at e'
      exact absurd (e'.symm ▸ mem_image_of_mem _
        (mem_closedBall_zero_iff.2 (hle _ (hflat y₂ hs2) (hnR y₂ hs2 hy₂) hn2))) h1
    · rw [show E y = j y from if_neg h1, show E y₂ = j y₂ from if_neg h2] at e'
      exact hj.2.1.injective e'
  · refine Subset.antisymm ?_ fun y' hy' => ?_
    · rintro _ ⟨y, hy, rfl⟩
      show j' (ι y) ∉ O
      rw [hjι y hy]
      exact (hEmem y hy).2
    set x := j' y' with hx
    have hxl : x ∈ N'.level := hj'.2.2.1 ▸ mem_range_self y'
    have hxO : x ∉ O := hy'
    by_cases h : x ∈ Q
    · obtain ⟨hs, hn⟩ := hQsrc x h
      have h0 : Cerf.birthHeight (ψ x) = 0 := by
        have h' : N'.cut x = 0 := hxl
        rw [(hcut x hs).2] at h'
        exact (mul_eq_zero.1 h').resolve_left ha.ne'
      have ho : ψ x ∉ birthOval := fun hm => hxO ⟨_, hm, ψ.left_inv hs⟩
      obtain ⟨hf, hr⟩ := exchangeInv_mem h0 ho
      have hle' : ‖exchangeInv (ψ x)‖ ≤ 60 := (hn.lt_or_eq).elim
        (fun h' => (norm_exchangeInv_lt h0 ho h').le) fun h' => by
          rw [(exchangeInv_eq_self_of_far h0 h'.ge).2]
          exact hn
      set q := exchangeInv (ψ x) with hq
      have hqt : q ∈ ψ.target := h60 (mem_closedBall_zero_iff.2 hle')
      obtain ⟨y, hy⟩ : ψ.symm q ∈ range j := by
        rw [hj.2.2.1]
        show N.cut _ = 0
        rw [(hcut _ (ψ.map_target hqt)).1, ψ.right_inv hqt, hf, mul_zero]
      have hyR : j y ∉ R := by
        rintro ⟨q', hq', e⟩
        exact hr (ψ.symm.injOn (h60 (hROQ q' (.inl hq'))) hqt (e.trans hy) ▸ hq')
      refine ⟨y, hyR, hj'.2.1.injective ?_⟩
      rw [hjι y hyR, hEin y (hy ▸ ψ.map_target hqt) hyR, hy, ψ.right_inv hqt, hq,
        exchangeMap_exchangeInv (mem_outsideOval_of_birthHeight h0 ho), ψ.left_inv hs]
    · obtain ⟨y, hy⟩ : x ∈ range j := by
        rw [hj.2.2.1]
        exact (hoff x h).symm.trans hxl
      have hyR : j y ∉ R := by
        rintro ⟨q', hq', e⟩
        exact h (hy ▸ e ▸ mem_image_of_mem _ (hROQ q' (.inl hq')))
      refine ⟨y, hyR, hj'.2.1.injective ?_⟩
      rw [hjι y hyR, show E y = j y from if_neg (hy ▸ h), hy]
  · rw [hjι y hy, hEin y hys hy]
  · have hyR : j y ∉ R := by
      rintro ⟨q', hq', e⟩
      exact hy (e ▸ mem_image_of_mem _ (hROQ q' (.inl hq')))
    rw [hjι y hyR]
    exact if_neg hy

end HandleCalculus

end
