import Canon.Other.Proofs.Lemmas.Manifold.Surface.PlanarRegion
import Canon.Other.Proofs.Lemmas.Topology.Plane.OutermostLeaves

/-!
# An innermost leaf in a half disc

Of finitely many disjoint chords of a half disc with their ends inside the straight side one cuts
off a half disc that meets no other chord and is a neighbourhood in the whole disc of each of its
points off the chord.

## Main results

* `Canon.IsOutermostLeaf.image_upper`, `Canon.IsOutermostLeaf.inter_sphere`
* `Canon.IsOutermostLeaf.mem_nhdsWithin`
* `Canon.IsDiscMap.exists_innermost_leaf`
-/

noncomputable section

open Complex Set Metric Function Filter Topology
open scoped Real

namespace Canon

variable {ι : Type*} {u : ι → ℝ → ℂ} {i : ι} {x y : ℝ} {P : ℂ → ℂ}

private theorem upper_subset : {z : ℂ | ‖z‖ = 1 ∧ 0 ≤ z.im} ⊆ closedBall 0 1 := fun _ hz =>
  mem_closedBall_zero_iff.2 hz.1.le

private theorem lower_subset : {z : ℂ | ‖z‖ = 1 ∧ z.im ≤ 0} ⊆ closedBall 0 1 := fun _ hz =>
  mem_closedBall_zero_iff.2 hz.1.le

/-- The arc of a leaf meets the circle only at its ends. -/
private theorem IsDiscArc.eq_of_norm_eq_one {v : ℝ → ℂ} (hv : IsDiscArc v) {z : ℂ}
    (hz : z ∈ v '' Icc 0 1) (hz1 : ‖z‖ = 1) : z = v 0 ∨ z = v 1 := by
  obtain ⟨t, ht, rfl⟩ := hz
  rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht
  exacts [.inl rfl, .inr rfl, absurd hz1 (mem_ball_zero_iff.1 (hv.mapsTo ht)).ne]

/-- The upper half circle of a leaf runs over the whole arc. -/
theorem IsOutermostLeaf.image_upper (hu : IsDiscArc (u i)) (hP : IsOutermostLeaf u i x y P) :
    P '' {z | ‖z‖ = 1 ∧ 0 ≤ z.im} = u i '' Icc 0 1 := by
  refine hP.upper.image_subset.antisymm ?_
  have h1 : (1 : ℂ) ∈ {z : ℂ | ‖z‖ = 1 ∧ 0 ≤ z.im} ∩ {z | ‖z‖ = 1 ∧ z.im ≤ 0} := by simp
  have hm1 : (-1 : ℂ) ∈ {z : ℂ | ‖z‖ = 1 ∧ 0 ≤ z.im} ∩ {z | ‖z‖ = 1 ∧ z.im ≤ 0} := by simp
  have hne : P 1 ≠ P (-1) := fun h => by
    have := hP.injOn (upper_subset h1.1) (upper_subset hm1.1) h
    norm_num at this
  have hend : ∀ z ∈ {z : ℂ | ‖z‖ = 1 ∧ 0 ≤ z.im} ∩ {z | ‖z‖ = 1 ∧ z.im ≤ 0},
      P z = u i 0 ∨ P z = u i 1 := fun z hz =>
    hu.eq_of_norm_eq_one (hP.upper hz.1) (mem_sphere_zero_iff_norm.1 (hP.lower hz.2))
  rintro _ ⟨t, ht, rfl⟩
  rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht'
  · rcases hend 1 h1, hend (-1) hm1 with ⟨h | h, h' | h'⟩
    exacts [absurd (h.trans h'.symm) hne, h ▸ mem_image_of_mem P h1.1,
      h' ▸ mem_image_of_mem P hm1.1, absurd (h.trans h'.symm) hne]
  · rcases hend 1 h1, hend (-1) hm1 with ⟨h | h, h' | h'⟩
    exacts [absurd (h.trans h'.symm) hne, h' ▸ mem_image_of_mem P hm1.1,
      h ▸ mem_image_of_mem P h1.1, absurd (h.trans h'.symm) hne]
  · obtain ⟨z, hz, hzt⟩ := hP.image_sphere.ge (.inl (mem_image_of_mem _ ht))
    rw [mem_sphere_zero_iff_norm] at hz
    rcases le_total 0 z.im with h | h
    · exact ⟨z, ⟨hz, h⟩, hzt⟩
    · exact absurd (mem_sphere_zero_iff_norm.1 (hzt ▸ hP.lower ⟨hz, h⟩))
        (mem_ball_zero_iff.1 (hu.mapsTo ht')).ne

/-- A leaf meets the circle in its lower half circle. -/
theorem IsOutermostLeaf.inter_sphere (hu : IsDiscArc (u i)) (hP : IsOutermostLeaf u i x y P) :
    P '' closedBall 0 1 ∩ sphere 0 1 = P '' {z | ‖z‖ = 1 ∧ z.im ≤ 0} := by
  refine Subset.antisymm ?_ (subset_inter (image_mono lower_subset) hP.lower.image_subset)
  rintro _ ⟨⟨z, hz, rfl⟩, hPz⟩
  rw [mem_sphere_zero_iff_norm] at hPz
  rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h | h
  · exact absurd hPz (mem_ball_zero_iff.1 (hP.mapsTo (mem_ball_zero_iff.2 h))).ne
  by_contra hno
  have him : 0 ≤ z.im := le_of_not_ge fun h' => hno (mem_image_of_mem P ⟨h, h'⟩)
  rcases hu.eq_of_norm_eq_one (hP.upper ⟨h, him⟩) hPz with e | e <;>
    rcases hu.eq_of_norm_eq_one (hP.upper (show (1 : ℂ) ∈ _ by simp))
      (mem_sphere_zero_iff_norm.1 (hP.lower (by simp))) with e₁ | e₁ <;>
    rcases hu.eq_of_norm_eq_one (hP.upper (show (-1 : ℂ) ∈ _ by simp))
      (mem_sphere_zero_iff_norm.1 (hP.lower (by simp))) with e₂ | e₂
  all_goals first
    | exact hno ⟨1, by simp, e₁.trans e.symm⟩
    | exact hno ⟨-1, by simp, e₂.trans e.symm⟩
    | (have := hP.injOn (by simp) (by simp) (e₁.trans e₂.symm); norm_num at this)

/-- A leaf is a neighbourhood in the closed disc of each of its points off its arc. -/
theorem IsOutermostLeaf.mem_nhdsWithin (hu : IsDiscArc (u i)) (hP : IsOutermostLeaf u i x y P)
    {w : ℂ} (hw : w ∈ P '' closedBall 0 1) (hwu : w ∉ u i '' Icc 0 1) :
    P '' closedBall 0 1 ∈ 𝓝[closedBall 0 1] w := by
  have hcl : IsClosed (P '' closedBall 0 1) :=
    ((isCompact_closedBall _ _).image_of_continuousOn hP.continuousOn).isClosed
  have hop : IsOpen (P '' ball 0 1) := isOpen_image_of_continuousOn_injOn isOpen_ball
    (hP.continuousOn.mono ball_subset_closedBall) (hP.injOn.mono ball_subset_closedBall)
  have hucl : IsClosed (u i '' Icc 0 1) :=
    (isCompact_Icc.image_of_continuousOn hu.continuousOn).isClosed
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hucl.isOpen_compl w hwu
  have hconv : IsPreconnected (ball w ε ∩ ball (0 : ℂ) 1) :=
    ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
  have hsub : ball w ε ∩ ball (0 : ℂ) 1 ⊆ P '' ball 0 1 := by
    refine hconv.subset_left_of_subset_union hop hcl.isOpen_compl
      (disjoint_compl_right.mono_left (image_mono ball_subset_closedBall)) (fun v hv => ?_) ?_
    · by_cases h : v ∈ P '' closedBall 0 1
      · obtain ⟨z, hz, rfl⟩ := h
        rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h | h
        · exact .inl ⟨z, mem_ball_zero_iff.2 h, rfl⟩
        rcases hP.image_sphere.subset (mem_image_of_mem P (mem_sphere_zero_iff_norm.2 h)) with
          h' | ⟨r, -, h'⟩
        · exact absurd h' (hball hv.1)
        · exact absurd (mem_ball_zero_iff.1 hv.2) (by rw [← h', Circle.norm_coe]; exact lt_irrefl 1)
      · exact .inr h
    · have hwcl : w ∈ closure (P '' ball 0 1) := by
        obtain ⟨z, hz, rfl⟩ := hw
        exact ((hP.continuousOn z hz).mono ball_subset_closedBall).mem_closure_image
          (closure_ball (0 : ℂ) one_ne_zero ▸ hz)
      obtain ⟨v, hv, hvP⟩ := mem_closure_iff.1 hwcl (ball w ε) isOpen_ball (mem_ball_self hε)
      exact ⟨v, ⟨hv, hP.mapsTo.image_subset hvP⟩, hvP⟩
  refine _root_.mem_nhdsWithin.2 ⟨ball w ε, isOpen_ball, mem_ball_self hε, fun v hv => ?_⟩
  refine hcl.closure_subset_iff.2 (hsub.trans (image_mono ball_subset_closedBall))
    (isOpen_ball.inter_closure ?_)
  rwa [closure_ball _ one_ne_zero]

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- **An innermost leaf in a half disc.** -/
theorem IsDiscMap.exists_innermost_leaf [Finite ι] [Nonempty ι] {f : ℂ → X} (hf : IsDiscMap f)
    (hu : ∀ i, IsDiscArc (u i)) (hd : Pairwise (Disjoint on fun i => u i '' Icc 0 1))
    (h0 : ∀ i, (u i 0).im < 0) (h1 : ∀ i, (u i 1).im < 0) :
    ∃ i g, IsDiscMap g ∧ g '' closedBall 0 1 ⊆ f '' closedBall 0 1 ∧
      g '' {z | ‖z‖ = 1 ∧ 0 ≤ z.im} = f '' (u i '' Icc 0 1) ∧
      g '' closedBall 0 1 ∩ f '' sphere 0 1 = g '' {z | ‖z‖ = 1 ∧ z.im ≤ 0} ∧
      g '' {z | ‖z‖ = 1 ∧ z.im ≤ 0} ⊆ f '' {z | ‖z‖ = 1 ∧ z.im < 0} ∧
      (∀ j, g '' closedBall 0 1 ∩ f '' (u j '' Icc 0 1) ⊆ g '' {z | ‖z‖ = 1 ∧ 0 ≤ z.im}) ∧
      ∀ v ∈ g '' closedBall 0 1, v ∉ g '' {z | ‖z‖ = 1 ∧ 0 ≤ z.im} →
        g '' closedBall 0 1 ∈ 𝓝[f '' closedBall 0 1] v := by
  have hangle : ∀ z : ℂ, ‖z‖ = 1 → z.im < 0 → ∃ t ∈ Ioo π (2 * π), (Circle.exp t : ℂ) = z :=
    fun z hz him => by
    refine ⟨z.arg + 2 * π, ⟨by linarith [neg_pi_lt_arg z], by linarith [arg_neg_iff.2 him]⟩, ?_⟩
    rw [Circle.exp_add, Circle.exp_two_pi, mul_one, Circle.coe_exp]
    simpa [hz] using norm_mul_exp_arg_mul_I z
  obtain ⟨i, x, y, P, hP, hx, hy⟩ := exists_isOutermostLeaf hu hd
    (by linarith [Real.pi_pos] : 2 * π ≤ π + 2 * π)
    (fun j => hangle _ (hu j).norm_zero (h0 j)) fun j => hangle _ (hu j).norm_one (h1 j)
  have hPm : MapsTo P (closedBall 0 1) (closedBall 0 1) := fun z hz =>
    hP.image_subset (hu i) (mem_image_of_mem P hz)
  have hum : ∀ j, u j '' Icc 0 1 ⊆ closedBall 0 1 := fun j => by
    rintro _ ⟨t, ht, rfl⟩
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht'
    exacts [mem_closedBall_zero_iff.2 (hu j).norm_zero.le,
      mem_closedBall_zero_iff.2 (hu j).norm_one.le, ball_subset_closedBall ((hu j).mapsTo ht')]
  have hinter : ∀ {S T : Set ℂ}, S ⊆ closedBall 0 1 → T ⊆ closedBall 0 1 →
      f '' S ∩ f '' T = f '' (S ∩ T) := fun hS hT => (hf.injOn.image_inter hS hT).symm
  refine ⟨i, f ∘ P, hf.comp ⟨hP.continuousOn, hP.injOn⟩ hPm,
    by rw [image_comp]; exact image_mono hPm.image_subset,
    by rw [image_comp, hP.image_upper (hu i)], ?_, ?_, fun j => ?_, ?_⟩
  · rw [image_comp, image_comp, hinter hPm.image_subset sphere_subset_closedBall,
      hP.inter_sphere (hu i)]
  · rw [image_comp]
    refine image_mono ?_
    rintro _ ⟨z, hz, rfl⟩
    have hs := hP.image_sphere.subset
      (mem_image_of_mem P (mem_sphere_zero_iff_norm.2 hz.1))
    rcases hs with h | ⟨r, hr, h⟩
    · rcases (hu i).eq_of_norm_eq_one h (mem_sphere_zero_iff_norm.1 (hP.lower hz)) with e | e <;>
        rw [e]
      exacts [⟨(hu i).norm_zero, h0 i⟩, ⟨(hu i).norm_one, h1 i⟩]
    · simp only at h
      rw [← h]
      refine ⟨Circle.norm_coe _, ?_⟩
      rw [Circle.coe_exp, exp_ofReal_mul_I_im]
      have := Real.sin_pos_of_pos_of_lt_pi (x := r - π) (by linarith [hr.1]) (by linarith [hr.2])
      rw [Real.sin_sub_pi] at this
      linarith
  · rw [image_comp, image_comp, hinter hPm.image_subset (hum j), hP.image_upper (hu i)]
    refine image_mono ?_
    rintro _ ⟨⟨z, hz, rfl⟩, hzj⟩
    rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h | h
    · exact absurd hzj ((hP.disjoint_arc j).notMem_of_mem_left
        ⟨z, mem_ball_zero_iff.2 h, rfl⟩)
    rcases hP.image_sphere.subset (mem_image_of_mem P (mem_sphere_zero_iff_norm.2 h)) with
      h' | ⟨r, hr, h'⟩
    · exact h'
    simp only at h'
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hr with rfl | rfl | hr
    · rw [← h']
      rcases hP.ends with ⟨e, -⟩ | ⟨e, -⟩ <;> exact e ▸ mem_image_of_mem _ (by simp)
    · rw [← h']
      rcases hP.ends with ⟨-, e⟩ | ⟨-, e⟩ <;> exact e ▸ mem_image_of_mem _ (by simp)
    · exact absurd (h' ▸ hzj) (hP.free r hr j)
  · rw [image_comp, image_comp, hP.image_upper (hu i)]
    rintro _ ⟨w, hw, rfl⟩ hwu
    obtain ⟨O, hO, hwO, hsub⟩ := mem_nhdsWithin.1
      (hP.mem_nhdsWithin (hu i) hw fun h => hwu (mem_image_of_mem f h))
    have hfar : IsClosed (f '' (closedBall 0 1 \ O)) :=
      (((isCompact_closedBall _ _).diff hO).image_of_continuousOn
        (hf.continuousOn.mono sdiff_subset)).isClosed
    refine mem_nhdsWithin.2 ⟨(f '' (closedBall 0 1 \ O))ᶜ, hfar.isOpen_compl,
      fun ⟨z, hz, e⟩ => hz.2 (hf.injOn hz.1 (hP.image_subset (hu i) hw) e ▸ hwO), ?_⟩
    rintro _ ⟨hv, z, hz, rfl⟩
    by_cases hzO : z ∈ O
    · exact mem_image_of_mem f (hsub ⟨hzO, hz⟩)
    · exact absurd ⟨z, ⟨hz, hzO⟩, rfl⟩ hv

end Canon

end
