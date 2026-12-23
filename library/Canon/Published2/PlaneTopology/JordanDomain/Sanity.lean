import Canon.Published2.PlaneTopology.JordanDomain
import Canon.Lemmas.Jordan.SchoenfliesTheorem

/-!
# Tests for Jordan domains

The Jordan domains are the insides of the Jordan curves, one for each curve. Their closures are
closed discs, and they are the interiors of their closures. Round discs are Jordan domains; half
planes, punctured discs, slit discs and annuli are not.
-/

namespace Published2.PlaneTopologyTests.JordanDomain

open PlaneTopology Set Metric Jordan Topology

/-- A simple closed curve of the plane is the image of the circle under a continuous injective
map. -/
private lemma exists_range {C : Set ℂ} (hC : Surface.IsSimpleClosedCurve C) :
    ∃ γ : Circle → ℂ, Continuous γ ∧ Function.Injective γ ∧ range γ = C := by
  obtain ⟨γ, hγ, rfl⟩ := hC
  exact ⟨γ, hγ.continuous, hγ.injective, rfl⟩

/-- The inside of a Jordan curve is a Jordan domain. -/
theorem isJordanDomain_inside {C : Set ℂ} (hC : Surface.IsSimpleClosedCurve C) :
    IsJordanDomain (inside C) := by
  obtain ⟨γ, hγ, hinj, rfl⟩ := exists_range hC
  refine ⟨isOpen_inside (isCompact_range hγ).isClosed, isConnected_inside_range hγ hinj,
    isBounded_inside (isCompact_range hγ), ?_⟩
  rwa [frontier_inside_range hγ hinj]

/-- A bounded open set whose boundary is a Jordan curve is the inside of that curve. -/
theorem eq_inside_frontier_of_isOpen {G : Set ℂ} (ho : IsOpen G) (hb : Bornology.IsBounded G)
    (hC : Surface.IsSimpleClosedCurve (frontier G)) : G = inside (frontier G) := by
  obtain ⟨γ, hγ, hinj, hJ⟩ := exists_range hC
  have hdisj : G ⊆ (frontier G)ᶜ := fun y hy h => ho.inter_frontier_eq.subset ⟨hy, h⟩
  have hcomp : ∀ x ∈ G, connectedComponentIn (frontier G)ᶜ x ⊆ G := fun x hx =>
    isPreconnected_connectedComponentIn.subset_of_closure_inter_subset ho
      ⟨x, mem_connectedComponentIn (hdisj hx), hx⟩ fun y ⟨hy, hyc⟩ => by
        by_contra hyG
        exact connectedComponentIn_subset _ _ hyc ⟨hy, fun h => hyG (interior_subset h)⟩
  have hin : ∀ x ∈ G, connectedComponentIn (frontier G)ᶜ x = inside (frontier G) := fun x hx => by
    refine (hJ ▸ connectedComponentIn_compl_range hγ hinj (hJ ▸ hdisj hx)).resolve_right fun h => ?_
    exact not_isBounded_outside (hJ ▸ isCompact_range hγ) (hb.subset (h ▸ hcomp x hx))
  obtain ⟨x, hx⟩ : G.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    exact (hJ.trans frontier_empty).subset ⟨1, rfl⟩
  exact Subset.antisymm (fun y hy => hin y hy ▸ mem_connectedComponentIn (hdisj hy))
    (hin x hx ▸ hcomp x hx)

/-- A Jordan domain is the inside of its boundary curve. -/
theorem eq_inside_frontier {G : Set ℂ} (hG : IsJordanDomain G) : G = inside (frontier G) :=
  eq_inside_frontier_of_isOpen hG.isOpen hG.isBounded hG.isSimpleClosedCurve_frontier

/-- The Jordan domains are the insides of the Jordan curves. -/
theorem isJordanDomain_iff {G : Set ℂ} :
    IsJordanDomain G ↔ ∃ C, Surface.IsSimpleClosedCurve C ∧ G = inside C :=
  ⟨fun h => ⟨_, h.isSimpleClosedCurve_frontier, eq_inside_frontier h⟩,
    fun ⟨_, hC, hG⟩ => hG ▸ isJordanDomain_inside hC⟩

/-- Each Jordan curve is the boundary of exactly one Jordan domain. -/
theorem existsUnique_frontier_eq {C : Set ℂ} (hC : Surface.IsSimpleClosedCurve C) :
    ∃! G, IsJordanDomain G ∧ frontier G = C := by
  refine ⟨inside C, ⟨isJordanDomain_inside hC, ?_⟩, fun G ⟨hG, h⟩ => h ▸ eq_inside_frontier hG⟩
  obtain ⟨γ, hγ, hinj, rfl⟩ := exists_range hC
  exact frontier_inside_range hγ hinj

/-- A Jordan domain is the interior of its closure. -/
theorem interior_closure {G : Set ℂ} (hG : IsJordanDomain G) : interior (closure G) = G := by
  obtain ⟨γ, hγ, hinj, hJ⟩ := exists_range hG.isSimpleClosedCurve_frontier
  have hin : G = inside (range γ) := hJ ▸ eq_inside_frontier hG
  refine Subset.antisymm (fun x hx => ?_) (hG.isOpen.subset_interior_iff.2 subset_closure)
  by_contra hxG
  have hxJ : x ∈ frontier (outside (range γ)) := by
    rw [frontier_outside_range hγ hinj, hJ]
    exact ⟨interior_subset hx, fun h => hxG (interior_subset h)⟩
  obtain ⟨y, hy, hyo⟩ := mem_closure_iff.1 (frontier_subset_closure hxJ) _ isOpen_interior hx
  have hyG : y ∈ closure G := interior_subset hy
  rw [closure_eq_self_union_frontier, ← hJ, hin] at hyG
  rcases hyG with h | h
  · exact (disjoint_inside_outside _).le_bot ⟨h, hyo⟩
  · exact hyo.1 h

/-- A round disc is a Jordan domain. -/
theorem isJordanDomain_ball (c : ℂ) {r : ℝ} (hr : 0 < r) : IsJordanDomain (ball c r) := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  refine ⟨isOpen_ball, ⟨nonempty_ball.2 hr, (convex_ball c r).isPreconnected⟩, isBounded_ball, ?_⟩
  rw [frontier_ball c hr.ne']
  refine ⟨fun z => c + r * z, (Continuous.isClosedEmbedding (by fun_prop)
    fun z w h => Circle.ext (by simpa [hr'] using h)).isEmbedding, ?_⟩
  ext z
  simp only [mem_range, mem_sphere, dist_eq_norm]
  constructor
  · rintro ⟨w, rfl⟩
    simp [abs_of_pos hr, Circle.norm_coe]
  · intro hz
    refine ⟨⟨(z - c) / r, ?_⟩, ?_⟩
    · simp [Submonoid.unitSphere, hz, abs_of_pos hr, hr.ne']
    · change c + r * ((z - c) / r) = z
      field_simp
      ring

/-- The closure of a Jordan domain is a closed disc, by the Schoenflies theorem. -/
theorem nonempty_homeomorph_closedBall {G : Set ℂ} (hG : IsJordanDomain G) :
    Nonempty (closedBall (0 : ℂ) 1 ≃ₜ closure G) := by
  obtain ⟨γ, hγ, hinj, hJ⟩ := exists_range hG.isSimpleClosedCurve_frontier
  have hcell : ∀ {G : Set ℂ}, IsJordanDomain G → cell (frontier G) = closure G := fun h => by
    rw [cell, ← eq_inside_frontier h, closure_eq_self_union_frontier]
  have hball := isJordanDomain_ball 0 one_pos
  obtain ⟨γ₀, hγ₀, hinj₀, hJ₀⟩ := exists_range hball.isSimpleClosedCurve_frontier
  obtain ⟨H, hc, hi, him, -⟩ := schoenflies hγ₀ hinj₀ hγ hinj
  rw [hJ₀, hcell hball, closure_ball 0 one_ne_zero] at hc hi him
  rw [hJ, hcell hG] at him
  let F : closedBall (0 : ℂ) 1 → closure G := fun z => ⟨H z, him ▸ mem_image_of_mem H z.2⟩
  have hF : Continuous F :=
    (continuousOn_iff_continuous_domRestrict.1 hc).subtype_mk _
  refine ⟨hF.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F ⟨fun z w h => ?_, fun w => ?_⟩)⟩
  · exact Subtype.ext (hi z.2 w.2 (congrArg Subtype.val h))
  · obtain ⟨z, hz, h⟩ := him.symm.subset w.2
    exact ⟨⟨z, hz⟩, Subtype.ext h⟩

/-- What is left of an open set after a nowhere dense part has been taken out is no Jordan domain,
since it is not the interior of its closure. -/
theorem not_isJordanDomain_diff {U S : Set ℂ} (hU : IsOpen U) (hS : Dense Sᶜ)
    (h : (U ∩ S).Nonempty) : ¬ IsJordanDomain (U \ S) := by
  intro hG
  obtain ⟨x, hxU, hxS⟩ := h
  have : U ⊆ U \ S := by
    rw [← interior_closure hG]
    exact hU.subset_interior_iff.2 (hS.open_subset_closure_inter hU)
  exact (this hxU).2 hxS

/-- A closed disc is no Jordan domain: it is not open. -/
theorem not_isJordanDomain_closedBall : ¬ IsJordanDomain (closedBall 0 1) := fun h =>
  absurd (interior_closure h) (by
    rw [isClosed_closedBall.closure_eq, interior_closedBall _ one_ne_zero]
    exact fun h => by simpa using h.ge (by simp : (1 : ℂ) ∈ closedBall (0 : ℂ) 1))

/-- A punctured disc is no Jordan domain. -/
theorem not_isJordanDomain_puncturedDisc : ¬ IsJordanDomain (ball 0 1 \ {0}) :=
  not_isJordanDomain_diff isOpen_ball (dense_compl_singleton 0) ⟨0, by simp⟩

/-- A disc slit along a radius is no Jordan domain, although it is simply connected. -/
theorem not_isJordanDomain_slitDisc :
    ¬ IsJordanDomain (ball 0 1 \ {z | 0 ≤ z.re ∧ z.im = 0}) := by
  refine not_isJordanDomain_diff isOpen_ball ?_ ⟨0, by simp⟩
  refine ((dense_compl_singleton (0 : ℝ)).preimage Complex.isOpenMap_im).mono fun z hz h => ?_
  exact hz h.2

/-- The upper half plane is no Jordan domain: it is not bounded. -/
theorem not_isJordanDomain_upperHalfPlane : ¬ IsJordanDomain {z | 0 < z.im} := by
  intro h
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 h.isBounded
  have := hR ((|R| + 1 : ℝ) * Complex.I) (by simp; positivity)
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity)] at this
  linarith [le_abs_self R]

/-- An annulus is no Jordan domain: its boundary is not connected. -/
theorem not_isJordanDomain_annulus : ¬ IsJordanDomain (ball 0 2 \ closedBall 0 1) := by
  intro h
  obtain ⟨γ, hγ, -, hJ⟩ := exists_range h.isSimpleClosedCurve_frontier
  have hcon : IsPreconnected (norm '' frontier (ball (0 : ℂ) 2 \ closedBall 0 1)) := by
    rw [← hJ]
    exact (isPreconnected_range hγ).image _ continuous_norm.continuousOn
  have hmem : ∀ t ∈ Icc (1 : ℝ) 2, (t : ℂ) ∈ closure (ball (0 : ℂ) 2 \ closedBall 0 1) := by
    intro t ht
    rw [← closure_Ioo (by norm_num)] at ht
    refine map_mem_closure Complex.continuous_ofReal ht fun s hs => ?_
    simp [abs_of_pos (one_pos.trans hs.1), hs.1, hs.2]
  have h1 : (1 : ℝ) ∈ norm '' frontier (ball (0 : ℂ) 2 \ closedBall 0 1) :=
    ⟨1, ⟨by simpa using hmem 1 (by norm_num), fun h => (interior_subset h).2 (by simp)⟩, by simp⟩
  have h2 : (2 : ℝ) ∈ norm '' frontier (ball (0 : ℂ) 2 \ closedBall 0 1) :=
    ⟨2, ⟨by simpa using hmem 2 (by norm_num), fun h => by simpa using (interior_subset h).1⟩,
      by simp⟩
  obtain ⟨z, hz, hz'⟩ := hcon.Icc_subset h1 h2 (⟨by norm_num, by norm_num⟩ : (3 / 2 : ℝ) ∈ Icc 1 2)
  refine hz.2 (h.isOpen.interior_eq.symm ▸ ⟨?_, ?_⟩)
  · simp [hz']; norm_num
  · simp [hz']; norm_num

end Published2.PlaneTopologyTests.JordanDomain
