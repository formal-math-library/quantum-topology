/-
The points of a handle space on and near its outgoing end.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Quotient
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Recognition.Absorb
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Surface.PinchCohomology

/-!
# The outgoing end of a handle space

A point over a disc reaches the outgoing end only at the top of a disc which stays.  So the lines
over the marked points keep away from a thin outgoing collar, except near the top of the circles
which stay, where they run along it.

## Main results

* `BordismPresentation.ModularFunctor.IsHandleMap.eq_top_disc`.
* `BordismPresentation.ModularFunctor.IsHandleMap.disc_notMem_range_outEnd`.
* `BordismPresentation.ModularFunctor.IsHandleMap.exists_collarDepth`.
-/

open scoped Manifold ContDiff Topology
open BordismB BordismB.ParametrizedSurface Metric Set Filter Manifold

noncomputable section

namespace BordismPresentation.ModularFunctor

variable {S T : ParametrizedSurface} {a b : S.index} {G : Gluing S a b T} {X : SmoothModel S}
  {Y : SmoothModel T} {B : BordismB X.surface Y.surface}
  {q : X.surface.carrier × ℝ → B.carrier} {r : ℝ}

/-- A disc of a model determines the circle and the parameter. -/
theorem SmoothModel.disc_eq_iff (X : SmoothModel S) {i i' : S.index} {z z' : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) (hz' : z' ∈ closedBall (0 : ℂ) 1) :
    X.disc i z = X.disc i' z' ↔ i = i' ∧ z = z' :=
  ⟨fun h => disc_eq_disc_imp hz hz' (X.homeo.injective h), by rintro ⟨rfl, rfl⟩; rfl⟩

/-- Corresponding points lie in the discs of the glued circles. -/
theorem CapPair.mem_pair {i : S.index} {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1)
    {y : X.surface.carrier}
    (h : CapPair X a b (X.disc i z) y ∨ CapPair X a b y (X.disc i z)) :
    (i = a ∨ i = b) ∧ ∃ i' w, (i' = a ∨ i' = b) ∧ ‖w‖ = ‖z‖ ∧ y = X.disc i' w := by
  have hr : ∀ w : ℂ, w ∈ closedBall (0 : ℂ) 1 → seamReflection w ∈ closedBall (0 : ℂ) 1 :=
    fun w hw => by simpa [seamReflection] using hw
  rcases h with ⟨w, hw, h1, h2⟩ | ⟨w, hw, h1, h2⟩
  · obtain ⟨rfl, rfl⟩ := (X.disc_eq_iff hz hw).1 h1
    exact ⟨Or.inl rfl, b, seamReflection z, Or.inr rfl, by simp [seamReflection], h2⟩
  · obtain ⟨rfl, rfl⟩ := (X.disc_eq_iff hz (hr w hw)).1 h2
    exact ⟨Or.inr rfl, a, w, Or.inl rfl, by simp [seamReflection], h1⟩

/-- A circle which stays is none of the glued circles. -/
theorem keep_ne_glued (G : Gluing S a b T) (j : T.index) :
    G.keep j ≠ a ∧ G.keep j ≠ b := by
  have h : G.keep j ∈ range G.keep := mem_range_self j
  rw [G.range_keep] at h
  simpa [not_or] using h

/-- The points of the top of a disc which stays come from that point only. -/
theorem IsHandleMap.eq_top_disc (hq : IsHandleMap G X Y B q r) {p : X.surface.carrier × ℝ}
    (hp : p ∈ (univ : Set X.surface.carrier) ×ˢ Icc (0 : ℝ) 1) {j : T.index} {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) (h : q p = B.outEnd (Y.disc j z)) :
    p = (X.disc (G.keep j) z, 1) := by
  rw [← hq.top_disc j z hz, hq.eq_iff p hp _ ⟨trivial, zero_le_one, le_rfl⟩] at h
  rcases h with h | ⟨-, -, h⟩
  · exact h
  · obtain ⟨h', -⟩ := CapPair.mem_pair hz h.symm
    exact absurd h' (not_or.2 (keep_ne_glued G j))

/-- A point over an open disc is on the outgoing end only at the top of a circle which stays. -/
theorem IsHandleMap.disc_notMem_range_outEnd (hq : IsHandleMap G X Y B q r) {i : S.index}
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : t < 1 ∨ i ∉ range G.keep) : q (X.disc i z, t) ∉ range B.outEnd := by
  rintro ⟨y, hy⟩
  have hz' := ball_subset_closedBall hz
  obtain ⟨y₀, rfl⟩ := Y.homeo.surjective y
  by_cases hy₀ : y₀ ∈ T.body
  · rw [← G.image_body] at hy₀
    obtain ⟨x, hx, rfl⟩ := hy₀
    rw [← hq.top_body x hx, hq.eq_iff _ ⟨trivial, zero_le_one, le_rfl⟩ _ ⟨trivial, ht⟩] at hy
    rcases hy with hy | ⟨-, -, hy⟩
    · have : x = S.disc i z := X.homeo.injective (Prod.ext_iff.1 hy).1
      exact (mem_ball_zero_iff.1 hz).ne
        (mem_sphere_zero_iff_norm.1 (mem_sphere_of_disc_mem_body i hz' (this ▸ hx)))
    · obtain ⟨-, i', w, -, hw, hxw⟩ := CapPair.mem_pair hz' hy.symm
      have hw' : w ∈ closedBall (0 : ℂ) 1 :=
        mem_closedBall_zero_iff.2 (hw.trans_le (mem_closedBall_zero_iff.1 hz'))
      exact (hw.trans_lt (mem_ball_zero_iff.1 hz)).ne
        (mem_sphere_zero_iff_norm.1 (mem_sphere_of_disc_mem_body i' hw'
          ((X.homeo.injective hxw : x = S.disc i' w) ▸ hx)))
  · obtain ⟨j, w, hw, rfl⟩ := mem_iUnion.1 (not_not.1 hy₀)
    obtain ⟨h1, rfl⟩ := Prod.ext_iff.1 (hq.eq_top_disc (p := (X.disc i z, t)) ⟨trivial, ht⟩
      (ball_subset_closedBall hw) hy.symm)
    obtain ⟨rfl, -⟩ := (X.disc_eq_iff hz' (ball_subset_closedBall hw)).1 h1
    exact h.elim (fun h => lt_irrefl _ h) fun h => h (mem_range_self j)

/-- Above the bottom a handle space does not meet the incoming end. -/
theorem IsHandleMap.notMem_range_inEnd (hq : IsHandleMap G X Y B q r) {p : X.surface.carrier × ℝ}
    (hp : p.2 ∈ Ioc (0 : ℝ) 1) : q p ∉ range B.inEnd := by
  rintro ⟨y, hy⟩
  rw [← hq.bottom, hq.eq_iff _ ⟨trivial, le_rfl, zero_le_one⟩ _
    ⟨trivial, hp.1.le, hp.2⟩] at hy
  rcases hy with hy | ⟨h, -⟩
  · exact hp.1.ne (Prod.ext_iff.1 hy).2
  · exact zero_ne_one h

/-- **A thin outgoing collar avoids the lines over the marked points, except at the top of the
circles which stay, where the lines run along it.** -/
theorem IsHandleMap.exists_collarDepth (hq : IsHandleMap G X Y B q (1 / 4)) :
    ∃ δ > (0 : ℝ), δ ≤ 1 / 2 ∧
      (∀ j, ∀ z ∈ ball (0 : ℂ) (1 / 4), ∀ t ∈ Ico 0 (2 * δ),
        q (X.disc (G.keep j) z, 1 - t) = B.outCollar (halfLineMk t, Y.disc j z)) ∧
      ∀ i, ∀ z ∈ ball (0 : ℂ) (1 / 4), ∀ t ∈ Icc (0 : ℝ) 1, (t ≤ 1 - δ ∨ i ∉ range G.keep) →
        q (X.disc i z, t) ∉ B.outCollar '' {p | halfLineCoord p.1 < 3 * δ / 4} := by
  classical
  obtain ⟨δ₁, hδ₁, h₁⟩ := hq.eq_outCollar
  set top : S.index → ℝ := fun i => if i ∈ range G.keep then 1 - δ₁ / 2 else 1 with htop
  have htop1 : ∀ i, top i ≤ 1 := fun i => by
    simp only [htop]
    split_ifs <;> linarith
  set K : Set B.carrier :=
    ⋃ i, (fun p : ℂ × ℝ => q (X.disc i p.1, p.2)) '' (closedBall 0 (1 / 4) ×ˢ Icc 0 (top i))
  have hball : closedBall (0 : ℂ) (1 / 4) ⊆ ball 0 1 := closedBall_subset_ball (by norm_num)
  have hK : IsClosed K := by
    refine isClosed_iUnion_of_finite fun i =>
      (((isCompact_closedBall 0 (1 / 4)).prod isCompact_Icc).image_of_continuousOn ?_).isClosed
    refine hq.continuousOn.comp ?_ fun p hp => ⟨trivial, hp.2.1, hp.2.2.trans (htop1 i)⟩
    exact ((X.homeo.continuous.comp_continuousOn (S.continuousOn_disc i)).comp continuousOn_fst
      fun p hp => ball_subset_closedBall (hball hp.1)).prodMk continuousOn_snd
  obtain ⟨δ', hδ', hfar⟩ := exists_depth_le B.continuous_outCollar hK isOpen_empty fun y hy => by
    obtain ⟨i, ⟨z, t⟩, ⟨hz, ht⟩, he⟩ := mem_iUnion.1 hy
    refine absurd ⟨y, he.symm⟩ (hq.disc_notMem_range_outEnd (i := i) (hball hz)
      ⟨ht.1, ht.2.trans (htop1 i)⟩ ?_)
    by_cases hi : i ∈ range G.keep
    · refine Or.inl (ht.2.trans_lt ?_)
      simp only [htop, if_pos hi]
      linarith
    · exact Or.inr hi
  refine ⟨min (min δ' (δ₁ / 2)) (1 / 2), lt_min (lt_min hδ' (by linarith)) (by norm_num),
    min_le_right _ _, fun j z hz t ht => h₁ j z hz t ⟨ht.1, ht.2.trans_le ?_⟩, ?_⟩
  · linarith [min_le_left (min δ' (δ₁ / 2)) (1 / 2), min_le_right δ' (δ₁ / 2)]
  intro i z hz t ht hi
  have hδle : min (min δ' (δ₁ / 2)) (1 / 2) ≤ δ' :=
    (min_le_left _ _).trans (min_le_left _ _)
  set δ := min (min δ' (δ₁ / 2)) (1 / 2) with hδdef
  have hδ0 : 0 < δ := lt_min (lt_min hδ' (by linarith)) (by norm_num)
  rintro ⟨p, hp, he⟩
  have hp' : halfLineCoord p.1 < 3 * δ / 4 := hp
  have hne : B.outCollar p ∉ K := fun h => hfar p (by linarith) h
  by_cases hit : t ≤ top i
  · exact hne (mem_iUnion.2 ⟨i, (z, t), ⟨ball_subset_closedBall hz, ht.1, hit⟩, he.symm⟩)
  · obtain ⟨j, rfl⟩ : i ∈ range G.keep := by_contra fun h =>
      hit (by simpa only [htop, if_neg h] using ht.2)
    simp only [htop, mem_range_self, if_true, not_le] at hit
    have h1t : t ≤ 1 - δ := hi.resolve_right fun h => h (mem_range_self j)
    have e := h₁ j z hz (1 - t) ⟨by linarith [ht.2], by linarith⟩
    rw [sub_sub_cancel, ← he] at e
    have := congrArg (fun p => halfLineCoord p.1) (B.injective_outCollar e)
    rw [halfLineCoord_mk_of_nonneg (by linarith [ht.2])] at this
    linarith

end BordismPresentation.ModularFunctor

end
