import Canon.Lemmas.Topology.RadialExtension
import Canon.Published3.Tangle.TangleGluing
import Canon.Published3.Topology.SphereDouble.Sanity
import Mathlib.Analysis.Normed.Group.BallSphere

/-!
# Tests for unions of tangles and extensions over tangles
-/

namespace Published3.TangleGluingTests

open Metric SphereDoubleSanity

variable {n : ℕ} {T₁ T₂ : Set (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)}

/-- The union of a tangle with itself is its double. -/
theorem tangleUnion_self : tangleUnion T₁ T₁ = sphereDouble T₁ := by
  ext x
  change 0 ≤ x.1 (Fin.last n) ∧ sphereFold x ∈ T₁ ∨ x.1 (Fin.last n) ≤ 0 ∧ sphereFold x ∈ T₁ ↔
    sphereFold x ∈ T₁
  have := le_total 0 (x.1 (Fin.last n))
  tauto

/-- Two straight trivial tangles with one arc form the unknot, a great circle. -/
theorem tangleUnion_diameter :
    tangleUnion {y : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 | y.1 1 = 0 ∧ y.1 2 = 0}
      {y | y.1 1 = 0 ∧ y.1 2 = 0} = {x | x.1 1 = 0 ∧ x.1 2 = 0} := by
  rw [tangleUnion_self]
  rfl

/-- The whole ball and the empty tangle form the upper hemisphere. -/
theorem tangleUnion_univ_empty :
    tangleUnion (Set.univ : Set (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) ∅ =
      {x | 0 ≤ x.1 (Fin.last n)} := by
  ext x
  simp [tangleUnion]

section Glue

variable (G H : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₜ
  closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)

open Classical in
/-- The map of the sphere that is `G` on the upper and `H` on the lower hemisphere. -/
noncomputable def glue (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  if 0 ≤ x.1 (Fin.last n) then lift (G (sphereFold x), true) else lift (H (sphereFold x), false)

variable {G H}

theorem norm_sphereFold_eq_one_iff (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    ‖(sphereFold x).1‖ = 1 ↔ x.1 (Fin.last n) = 0 := by
  have h := norm_sphereFold_sq x
  constructor
  · intro h'
    rw [h', one_pow, add_eq_left] at h
    exact pow_eq_zero_iff two_ne_zero |>.1 h
  · intro h'
    rw [h', zero_pow two_ne_zero, add_zero] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

theorem continuous_glue (h : ∀ y, ‖y.1‖ = 1 → G y = H y ∧ ‖(G y).1‖ = 1) :
    Continuous (glue G H) := by
  classical
  have hc : ∀ (K : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₜ
      closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) (b : Bool),
      Continuous fun x => lift (K (sphereFold x), b) := fun K b =>
    continuous_lift.comp ((K.continuous.comp continuous_sphereFold).prodMk continuous_const)
  refine Continuous.if_le (hc G true) (hc H false) continuous_const (by fun_prop) fun x hx => ?_
  have hx' := h _ ((norm_sphereFold_eq_one_iff x).2 hx.symm)
  exact (lift_eq_lift_iff _ _).2 (.inr hx')

theorem glue_glue (h : ∀ y, ‖y.1‖ = 1 → G.symm y = H.symm y ∧ ‖(G.symm y).1‖ = 1)
    (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    glue G.symm H.symm (glue G H x) = x := by
  by_cases hx : 0 ≤ x.1 (Fin.last n)
  · have e : glue G H x = lift (G (sphereFold x), true) := if_pos hx
    have he : 0 ≤ (lift (G (sphereFold x), true)).1 (Fin.last n) := by
      rw [lift_last]
      simp [Real.sqrt_nonneg]
    rw [e, glue, if_pos he, sphereFold_lift, Homeomorph.symm_apply_apply]
    exact lift_fold x true (by simpa using hx)
  · have e : glue G H x = lift (H (sphereFold x), false) := if_neg hx
    have he : ¬ 0 ≤ (lift (H (sphereFold x), false)).1 (Fin.last n) := fun hl => by
      have h0 : (lift (H (sphereFold x), false)).1 (Fin.last n) = 0 := by
        refine le_antisymm ?_ hl
        rw [lift_last]
        simp [Real.sqrt_nonneg]
      have h1 := (norm_sphereFold_eq_one_iff _).2 h0
      rw [sphereFold_lift] at h1
      have h2 := h _ h1
      rw [h2.1, Homeomorph.symm_apply_apply] at h2
      exact hx ((norm_sphereFold_eq_one_iff x).1 h2.2).ge
    rw [e, glue, if_neg he, sphereFold_lift, Homeomorph.symm_apply_apply]
    exact lift_fold x false (by simpa using (not_le.1 hx).le)

theorem glue_mem (h : ∀ y, ‖y.1‖ = 1 → G y = H y ∧ ‖(G y).1‖ = 1)
    {x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1} (hx : x ∈ tangleUnion T₁ T₂) :
    glue G H x ∈ tangleUnion (G '' T₁) (H '' T₂) := by
  by_cases hl : 0 ≤ x.1 (Fin.last n)
  · have e : glue G H x = lift (G (sphereFold x), true) := if_pos hl
    rw [e]
    rcases hx with hx | hx
    · refine .inl ⟨?_, ?_⟩
      · rw [lift_last]
        simp [Real.sqrt_nonneg]
      · rw [sphereFold_lift]
        exact ⟨_, hx.2, rfl⟩
    · have h0 := h _ ((norm_sphereFold_eq_one_iff x).2 (le_antisymm hx.1 hl))
      refine .inr ⟨?_, ?_⟩
      · rw [lift_last, h0.2]
        simp
      · rw [sphereFold_lift, h0.1]
        exact ⟨_, hx.2, rfl⟩
  · have e : glue G H x = lift (H (sphereFold x), false) := if_neg hl
    rw [e]
    refine .inr ⟨?_, ?_⟩
    · rw [lift_last]
      simp [Real.sqrt_nonneg]
    · rw [sphereFold_lift]
      exact ⟨_, (hx.resolve_left fun hx => hl hx.1).2, rfl⟩

end Glue

/-- **Gluing by a homeomorphism that extends over a tangle does not change the link type.**  Let the
homeomorphism `G` of the ball be `h` on its boundary, and let `h` extend over the tangle `T₂`.  Then
the union of `G '' T₁` and `T₂` is the image of the union of `T₁` and `T₂` under a homeomorphism of
the sphere. -/
theorem exists_homeomorph_tangleUnion
    {h : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hh : ExtendsOverTangle T₂ h)
    {G : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hG : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      (G ⟨x, sphere_subset_closedBall x.2⟩ : EuclideanSpace ℝ (Fin n)) = h x) :
    ∃ F : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ≃ₜ
        sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      F '' tangleUnion T₁ T₂ = tangleUnion (G '' T₁) T₂ := by
  obtain ⟨H, hH, hT⟩ := hh
  have h1 : ∀ y : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, ‖y.1‖ = 1 →
      G y = H y ∧ ‖(G y).1‖ = 1 := fun y hy => by
    have e1 := hG ⟨y.1, mem_sphere_zero_iff_norm.2 hy⟩
    have e2 := hH ⟨y.1, mem_sphere_zero_iff_norm.2 hy⟩
    exact ⟨Subtype.ext (e1.trans e2.symm), by
      rw [show (G y).1 = _ from e1]
      exact norm_eq_of_mem_sphere _⟩
  have h2 : ∀ y : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, ‖y.1‖ = 1 →
      G.symm y = H.symm y ∧ ‖(G.symm y).1‖ = 1 := fun y hy => by
    set z := h.symm ⟨y.1, mem_sphere_zero_iff_norm.2 hy⟩
    have hz : (h z : EuclideanSpace ℝ (Fin n)) = y := by simp [z]
    have e1 : G.symm y = ⟨z, sphere_subset_closedBall z.2⟩ :=
      G.symm_apply_eq.2 (Subtype.ext ((hG z).trans hz).symm)
    have e2 : H.symm y = ⟨z, sphere_subset_closedBall z.2⟩ :=
      H.symm_apply_eq.2 (Subtype.ext ((hH z).trans hz).symm)
    rw [e1, e2]
    exact ⟨rfl, norm_eq_of_mem_sphere z⟩
  have hT' : H.symm '' T₂ = T₂ := by
    conv_lhs => rw [← hT, ← Set.image_comp, H.symm_comp_self, Set.image_id]
  refine ⟨⟨⟨glue G H, glue G.symm H.symm, glue_glue h2, glue_glue h1⟩, continuous_glue h1,
    continuous_glue h2⟩, Set.Subset.antisymm ?_ fun y hy =>
      ⟨glue G.symm H.symm y, ?_, glue_glue h1 y⟩⟩
  · rintro _ ⟨x, hx, rfl⟩
    have := glue_mem h1 hx
    rwa [hT] at this
  · have := glue_mem h2 hy
    rwa [hT', ← Set.image_comp, G.symm_comp_self, Set.image_id] at this

section Extends

variable {E : Type*} [SeminormedAddCommGroup E] {T : Set (closedBall (0 : E) 1)}
  {h k : sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1}

/-- The homeomorphisms that extend over a tangle form a group: the identity extends. -/
theorem extendsOverTangle_refl : ExtendsOverTangle T (Homeomorph.refl _) :=
  ⟨Homeomorph.refl _, fun _ => rfl, Set.image_id T⟩

/-- The homeomorphisms that extend over a tangle form a group: composites extend. -/
theorem extendsOverTangle_trans (hh : ExtendsOverTangle T h) (hk : ExtendsOverTangle T k) :
    ExtendsOverTangle T (h.trans k) := by
  obtain ⟨H, hH, hT⟩ := hh
  obtain ⟨K, hK, hT'⟩ := hk
  refine ⟨H.trans K, fun x => ?_, ?_⟩
  · rw [Homeomorph.trans_apply, show H ⟨x, _⟩ = ⟨h x, sphere_subset_closedBall (h x).2⟩ from
      Subtype.ext (hH x)]
    exact hK (h x)
  · exact (Set.image_comp K H T).trans (by rw [hT, hT'])

/-- The homeomorphisms that extend over a tangle form a group: inverses extend. -/
theorem extendsOverTangle_symm (hh : ExtendsOverTangle T h) : ExtendsOverTangle T h.symm := by
  obtain ⟨H, hH, hT⟩ := hh
  refine ⟨H.symm, fun x => ?_, ?_⟩
  · have : H ⟨h.symm x, sphere_subset_closedBall (h.symm x).2⟩ =
        ⟨x, sphere_subset_closedBall x.2⟩ :=
      Subtype.ext ((hH _).trans (by rw [h.apply_symm_apply]))
    rw [← this, H.symm_apply_apply]
  · conv_lhs => rw [← hT, ← Set.image_comp, H.symm_comp_self, Set.image_id]

/-- A homeomorphism that extends over a tangle permutes its end points. -/
theorem mem_of_extendsOverTangle (hh : ExtendsOverTangle T h) (x : sphere (0 : E) 1)
    (hx : (⟨x, sphere_subset_closedBall x.2⟩ : closedBall (0 : E) 1) ∈ T) :
    (⟨h x, sphere_subset_closedBall (h x).2⟩ : closedBall (0 : E) 1) ∈ T := by
  obtain ⟨H, hH, hT⟩ := hh
  rw [← hT]
  exact ⟨_, hx, Subtype.ext (hH x)⟩

end Extends

/-- Every homeomorphism of the sphere extends over the empty tangle: the Alexander trick. -/
theorem extendsOverTangle_empty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1) : ExtendsOverTangle ∅ h :=
  ⟨h.radialExtensionClosedBall, fun x => h.radialExtension_of_mem_sphere x, Set.image_empty _⟩

/-- The trivial tangle with two arcs: the two chords `x₁ = ± √(1/2)`, `x₂ = 0` of the ball. -/
def twoChords : Set (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  {x | x.1 1 ^ 2 = 1 / 2 ∧ x.1 2 = 0}

/-- The antipodal map extends over the two chords. -/
theorem extendsOverTangle_twoChords_neg : ExtendsOverTangle twoChords (Homeomorph.neg _) := by
  refine ⟨Homeomorph.neg _, fun _ => rfl, Set.Subset.antisymm ?_ fun x hx => ⟨-x, ?_, neg_neg x⟩⟩
  · rintro _ ⟨x, hx, rfl⟩
    simpa [twoChords] using hx
  · simpa [twoChords] using hx

/-- The exchange of the coordinates `x₀` and `x₁`, on the sphere. -/
noncomputable def swapSphere : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 3) 1)).toHomeomorph.subtype
    fun x => by simp

/-- The exchange of `x₀` and `x₁` permutes the four ends of the two chords, but it does not extend
over them: it takes the two ends of one chord to ends of different chords. -/
theorem not_extendsOverTangle_twoChords_swap : ¬ ExtendsOverTangle twoChords swapSphere := by
  rintro ⟨H, hH, hT⟩
  set c : ℝ := √(1 / 2)
  have hc : c ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hnorm (t : ℝ) : ‖(!₂[t, c, 0] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = t ^ 2 + 1 / 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, hc]
  let γ : Set.Icc (-c) c → closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun t =>
    ⟨!₂[t.1, c, 0], by
      have ht := t.2
      rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), hnorm]
      nlinarith [ht.1, ht.2]⟩
  have hγ : Continuous γ := Continuous.subtype_mk (by fun_prop) _
  have hmem : ∀ t, H (γ t) ∈ twoChords := fun t => hT ▸ ⟨γ t, ⟨hc, rfl⟩, rfl⟩
  have hend : ∀ t : Set.Icc (-c) c, t.1 ^ 2 = 1 / 2 → (H (γ t)).1 1 = t.1 := fun t ht => by
    have hs : !₂[t.1, c, 0] ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
      rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, hnorm, ht]
      norm_num
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) (hH ⟨_, hs⟩)
    simpa [swapSphere] using this
  have hc' : -c ≤ c := by linarith
  have : PreconnectedSpace (Set.Icc (-c) c) := Subtype.preconnectedSpace isPreconnected_Icc
  obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge (c := 0)
    (f := fun t => (H (γ t)).1 1) (by fun_prop)
    ⟨⟨-c, le_rfl, hc'⟩, by rw [hend _ (by rw [neg_sq, hc])]; simpa using hc0⟩
    ⟨⟨c, hc', le_rfl⟩, by rw [hend _ hc]; exact hc0⟩
  have h1 := (hmem t).1
  rw [show (H (γ t)).1 1 = 0 from ht] at h1
  norm_num at h1

end Published3.TangleGluingTests
