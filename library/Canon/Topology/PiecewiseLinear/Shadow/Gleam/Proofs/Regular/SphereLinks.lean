/-
Links in spheres and at interior points.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.InteriorChart
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.TetrahedronSide
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Cells.DualCells
import Mathlib.Topology.Order.IntermediateValue

/-!
# Links in spheres and at interior points

A vertex of a manifold whose link is a ball is a boundary point.  So at interior points, and in a
piecewise-linear sphere everywhere, links are spheres, dual cells of vertices are cells bounded by
their bases, and no sphere is a cone.

## Main results

* `HandleCalculus.mem_plBoundary_of_link_ball`: links that are balls.
* `HandleCalculus.isPLManifoldSet_space`: combinatorial manifolds are piecewise-linear manifolds.
* `HandleCalculus.exists_link_sphere`, `HandleCalculus.exists_link_sphere_of_plSphere`: spheres.
* `HandleCalculus.isPLCell_dualCell`: the cell of a vertex.
* `HandleCalculus.exists_insert_notMem_of_plSphere`: a sphere is not a cone.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Canon Canon.Ends Topology

namespace HandleCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] {K : SimplicialComplex ℝ E} {m : ℕ} {v : E}

omit [DecidableEq E] in
/-- A combinatorial sphere is carried onto by the boundary of the cube. -/
theorem exists_bijOn_plSphere (hK : K.faces.Finite) (h : K.IsCombinatorialSphere m) :
    ∃ ψ : (Fin (m + 1) → ℝ) → E, IsPiecewiseAffineBijOn ψ (plSphere m) K.space := by
  obtain ⟨f, hf⟩ := (isCombinatorialSphere_iff hK).1 h
  obtain ⟨q, hq⟩ := exists_bijOn_sphereModel m
  obtain ⟨ψ, hψ, -⟩ := exists_symm_space hK (plSphere_eq_sphere m ▸ hq.comp hf)
  exact ⟨ψ, hψ⟩

omit [DecidableEq E] in
/-- A complex onto which the boundary of the cube is carried is a combinatorial sphere. -/
theorem isCombinatorialSphere_of_plSphere (hK : K.faces.Finite)
    {ψ : (Fin (m + 1) → ℝ) → E} (hψ : IsPiecewiseAffineBijOn ψ (plSphere m) K.space) :
    K.IsCombinatorialSphere m := by
  obtain ⟨Q, hQ, hQs⟩ := exists_complex_plSphere m
  obtain ⟨p, hp, -⟩ := exists_symm_space hQ (hQs.symm ▸ hψ)
  obtain ⟨q, hq⟩ := exists_bijOn_sphereModel m
  obtain ⟨r, hr, -⟩ := exists_symm_space finite_properFaceComplex (plSphere_eq_sphere m ▸ hq)
  exact (isCombinatorialSphere_iff hK).2 ⟨r ∘ p, hr.comp (hQs ▸ hp)⟩

/-- The star of a vertex whose link is a ball is a cell with the vertex on its boundary. -/
theorem exists_isPLCell_starComplex_of_ball (hK : K.faces.Finite) (hv : {v} ∈ K.faces)
    (h : (K.link {v}).IsCombinatorialBall m) :
    ∃ R, IsPLCell m (starComplex K v).space R ∧ v ∈ R := by
  obtain ⟨f, hf⟩ := (isCombinatorialBall_iff (finite_link hK {v})).1 h
  obtain ⟨p, hp⟩ := exists_bijOn_ballModel m
  have hRs : ∀ y ∈ orthant (m + 1), ∀ t : ℝ, 0 ≤ t → t • y ∈ orthant (m + 1) :=
    fun y hy t ht i ↦ mul_nonneg ht (hy i)
  have hne := inter_sphere_nonempty (m := m) (R := orthant (m + 1)) (.inr rfl)
  obtain ⟨y₀, hy₀, -⟩ := (hp.comp hf).bijOn.surjOn hne.choose_spec
  obtain ⟨Φ, hΦ, hval⟩ := exists_bijOn_coneOver (finite_link hK {v})
    (isRadialBase_space_link hv) (isRadialBase_of_subset_sphere inter_subset_right) (hp.comp hf)
  rw [← space_starComplex_eq_coneOver ⟨y₀, hy₀⟩, coneOver_inter_sphere hRs hne] at hΦ
  have hapex : Φ v = 0 := by simpa using hval y₀ hy₀ 0 (by simp)
  -- the orthant part of the cube is a cube
  let a : (Fin (m + 1) → ℝ) →ᴬ[ℝ] (Fin (m + 1) → ℝ) :=
    (2 : ℝ) • ContinuousAffineMap.id ℝ _ - ContinuousAffineMap.const ℝ _ 1
  have ha : ∀ q j, a q j = 2 * q j - 1 := fun q j ↦ by simp [a]
  have hab : BijOn a (orthant (m + 1) ∩ Metric.closedBall 0 1) (plBall (m + 1)) := by
    refine ⟨fun q hq j ↦ ?_, fun q _ q' _ he ↦ funext fun j ↦ ?_, fun q hq ↦ ?_⟩
    · have h1 : q j ≤ 1 := (le_abs_self _).trans
        ((norm_le_pi_norm q j).trans (mem_closedBall_zero_iff.1 hq.2))
      rw [ha, abs_le]
      constructor <;> linarith [hq.1 j]
    · have := congrFun he j
      rw [ha, ha] at this
      linarith
    · refine ⟨fun j ↦ (q j + 1) / 2, ⟨fun j ↦ by linarith [(abs_le.1 (hq j)).1], ?_⟩,
        funext fun j ↦ by rw [ha]; ring⟩
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
      intro j
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [(abs_le.1 (hq j)).1, (abs_le.1 (hq j)).2]
  have hcell := (IsPiecewiseAffineBijOn.of_affine a hab).comp hΦ
  have hfin : (starComplex K v).faces.Finite := hK.subset fun _ h ↦ h.1
  obtain ⟨j, hj, hjinv⟩ := exists_symm_space hfin hcell
  have hR : IsPLCell m (starComplex K v).space (j '' plSphere m) := ⟨j, hj, rfl⟩
  have hvS : v ∈ (starComplex K v).space := by
    rw [space_starComplex_eq_coneOver ⟨y₀, hy₀⟩]
    simpa using add_smul_mem_coneOver (v := v) hy₀ (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by simp)
  have hvR : v ∈ j '' plSphere m := by
    refine ⟨(a ∘ Φ) v, ⟨hcell.bijOn.mapsTo hvS, 0, ?_⟩, hjinv.1 hvS⟩
    rw [Function.comp_apply, hapex, ha]
    norm_num
  exact ⟨_, hR, hvR⟩

/-- A chart of the star of a vertex is, near a point with positive coordinate there, one of the
space. -/
theorem exists_chart_of_starComplex (hK : K.faces.Finite) {x : E} (hx : x ∈ K.space)
    (hpos : 0 < bary K v x) {n : ℕ} [NeZero n] {U : Set E} {g : E → Fin n → ℝ}
    (hg : IsPLChartOn n (starComplex K v).space U g) (hxU : x ∈ U) :
    ∃ U', IsPLChartOn n K.space U' g ∧ x ∈ U' := by
  obtain ⟨t, ht, hxt⟩ := Canon.exists_face_mem_openFace K hx
  have hvt : v ∈ t := (bary_pos_iff ht hxt v).1 hpos
  obtain ⟨O, hO, hxO, hst⟩ := exists_star_nhds hK ht hxt
  have he : K.space ∩ (U ∩ O) = (starComplex K v).space ∩ (U ∩ O) := by
    refine Subset.antisymm (fun y hy ↦ ⟨?_, hy.2⟩) fun y hy ↦ ⟨starComplex_space_subset hy.1, hy.2⟩
    obtain ⟨r, hr, htr, hyr⟩ := hst y ⟨hy.1, hy.2.2⟩
    exact mem_starComplex_of_bary_pos hy.1 ((bary_pos_iff hr hyr v).2 (htr hvt))
  have hg' := hg.mono (hg.isOpen.inter hO) inter_subset_left
  exact ⟨U ∩ O, ⟨hg'.isOpen, he.symm ▸ hg'.isPiecewiseAffineOn, he.symm ▸ hg'.isEmbedding,
    he.symm ▸ hg'.exists_isOpen⟩, hxU, hxO⟩

/-- A vertex whose link is a ball lies on the boundary. -/
theorem mem_plBoundary_of_link_ball (hK : K.faces.Finite) (hv : {v} ∈ K.faces)
    (h : (K.link {v}).IsCombinatorialBall m) : v ∈ plBoundary (m + 1) K.space := by
  obtain ⟨R, hR, hvR⟩ := exists_isPLCell_starComplex_of_ball hK hv h
  obtain ⟨hvS, U, g, hg, hvU, h0⟩ := hR.subset_plBoundary hvR
  obtain ⟨U', hg', hvU'⟩ := exists_chart_of_starComplex hK (starComplex_space_subset hvS)
    (by rw [bary_self hv]; exact one_pos) hg hvU
  exact ⟨starComplex_space_subset hvS, U', g, hg', hvU', h0⟩

/-- A combinatorial manifold with boundary is a piecewise-linear manifold. -/
theorem isPLManifoldSet_space (hK : K.IsCombinatorialManifoldWithBoundary (m + 1)) :
    IsPLManifoldSet (m + 1) K.space := fun x hx ↦ by
  obtain ⟨t, ht, hxt⟩ := Canon.exists_face_mem_openFace K hx
  obtain ⟨w, hw⟩ := K.nonempty_of_mem_faces ht
  have hwK : {w} ∈ K.faces :=
    K.down_closed ht (Finset.singleton_subset_iff.2 hw) (Finset.singleton_nonempty w)
  have hpos : 0 < bary K w x := (bary_pos_iff ht hxt w).2 hw
  have hxS := mem_starComplex_of_bary_pos hx hpos
  obtain ⟨R, hR⟩ : ∃ R, IsPLCell m (starComplex K w).space R := by
    rcases (hK.2 w hwK : (K.link {w}).IsCombinatorialSphere m ∨
      (K.link {w}).IsCombinatorialBall m) with h | h
    · obtain ⟨φ, hφ⟩ := exists_bijOn_plSphere (finite_link hK.1 _) h
      rw [space_starComplex_eq_coneOver ⟨_, hφ.bijOn.mapsTo
        (show (fun _ ↦ (1 : ℝ)) ∈ plSphere m from ⟨fun _ ↦ by simp, 0, by simp⟩)⟩]
      exact ⟨_, isPLCell_coneOver hφ w (eq_of_radial_eq (isRadialBase_space_link hwK))⟩
    · exact (exists_isPLCell_starComplex_of_ball hK.1 hwK h).imp fun _ h ↦ h.1
  obtain ⟨U, g, hg, hxU⟩ : ∃ U g, IsPLChartOn (m + 1) (starComplex K w).space U g ∧ x ∈ U := by
    by_cases hxR : x ∈ R
    · obtain ⟨-, U, g, hg, hxU, -⟩ := hR.subset_plBoundary hxR
      exact ⟨U, g, hg, hxU⟩
    · obtain ⟨U, g, hg, hxU, -⟩ := hR.exists_interior_chart hxS hxR
      exact ⟨U, g, hg, hxU⟩
  obtain ⟨U', hg', hxU'⟩ := exists_chart_of_starComplex hK.1 hx hpos hg hxU
  exact ⟨U', g, hg', hxU'⟩

/-- At a vertex off the boundary of a manifold the link is a sphere. -/
theorem exists_link_sphere (hK : K.IsCombinatorialManifoldWithBoundary (m + 1))
    (hv : {v} ∈ K.faces) (hint : v ∉ plBoundary (m + 1) K.space) :
    ∃ ψ : (Fin (m + 1) → ℝ) → E, IsPiecewiseAffineBijOn ψ (plSphere m) (K.link {v}).space := by
  rcases (hK.2 v hv : (K.link {v}).IsCombinatorialSphere m ∨ (K.link {v}).IsCombinatorialBall m)
    with h | h
  · exact exists_bijOn_plSphere (finite_link hK.1 _) h
  · exact absurd (mem_plBoundary_of_link_ball hK.1 hv h) hint

omit [DecidableEq E] in
/-- A sphere has no boundary. -/
theorem plBoundary_eq_empty_of_plSphere {ψ : (Fin (m + 2) → ℝ) → E}
    (hψ : IsPiecewiseAffineBijOn ψ (plSphere (m + 1)) K.space) :
    plBoundary (m + 1) K.space = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx ↦ ?_
  obtain ⟨U, f, hf, hxU, h0⟩ := exists_interior_chart_of_plSphere hψ hx.1
  exact h0.ne' ((hf.mem_plBoundary_iff ⟨hx.1, hxU⟩).1 hx)

/-- In a sphere the link of each vertex is a sphere. -/
theorem exists_link_sphere_of_plSphere (hK : K.faces.Finite) {ψ : (Fin (m + 2) → ℝ) → E}
    (hψ : IsPiecewiseAffineBijOn ψ (plSphere (m + 1)) K.space) (hv : {v} ∈ K.faces) :
    ∃ φ : (Fin (m + 1) → ℝ) → E, IsPiecewiseAffineBijOn φ (plSphere m) (K.link {v}).space :=
  exists_link_sphere (isCombinatorialManifoldWithBoundary_sphere_or_ball hK
    (.inl (isCombinatorialSphere_of_plSphere hK hψ))) hv
    (by simp [plBoundary_eq_empty_of_plSphere hψ])

/-- The dual cell of a vertex with a sphere as link is a cell bounded by its base. -/
theorem isPLCell_dualCell {c : Finset E → E} (hK : K.faces.Finite) (hc : IsCentreMap K c)
    (hv : {v} ∈ K.faces) {ψ : (Fin (m + 1) → ℝ) → E}
    (hψ : IsPiecewiseAffineBijOn ψ (plSphere m) (K.link {v}).space) :
    IsPLCell m (dualCell K c {v}) (upperLink K c hc {v}).space := by
  obtain ⟨q, hq⟩ := exists_bijOn_upperLink (c := c) (hc := hc) (s := {v}) hK
  obtain ⟨p, hp, -⟩ := exists_symm_space (finite_upperLink hK) hq
  obtain ⟨w, hw⟩ : (plSphere m).Nonempty :=
    ⟨fun _ ↦ 1, fun _ ↦ by simp, 0, by simp⟩
  rw [dualCell_eq_coneOver (hc := hc) hv ⟨_, (hp.comp hψ).bijOn.mapsTo hw⟩]
  exact isPLCell_coneOver (hp.comp hψ) (c {v}) (eq_of_radial_eq (isRadialBase_upperLink hv))

/-- A sphere is not a cone with a vertex as apex. -/
theorem exists_insert_notMem_of_plSphere (hK : K.faces.Finite) {ψ : (Fin (m + 1) → ℝ) → E}
    (hψ : IsPiecewiseAffineBijOn ψ (plSphere m) K.space) (a : E) :
    ∃ u ∈ K.faces, insert a u ∉ K.faces := by
  by_contra! hcone
  have hp : ∀ b : ℝ, |b| = 1 → (fun _ ↦ b : Fin (m + 1) → ℝ) ∈ plSphere m := fun b hb ↦
    ⟨fun _ ↦ hb.le, 0, hb⟩
  obtain ⟨u₀, hu₀, hxu₀⟩ := mem_space_iff.1 (hψ.bijOn.mapsTo (hp 1 abs_one))
  have ha : ({a} : Finset E) ∈ K.faces := K.down_closed (hcone u₀ hu₀)
    (Finset.singleton_subset_iff.2 (Finset.mem_insert_self a u₀)) (Finset.singleton_nonempty a)
  match m, ψ, hψ, hp with
  | 0, ψ, hψ, hp =>
    obtain ⟨φ, hφ, hφψ⟩ := exists_symm_space (exists_complex_plSphere 0).choose_spec.1
      ((exists_complex_plSphere 0).choose_spec.2.symm ▸ hψ)
    rw [(exists_complex_plSphere 0).choose_spec.2] at hφ hφψ
    have hpm : ∀ y ∈ K.space, φ y 0 = 1 ∨ φ y 0 = -1 := fun y hy ↦ by
      obtain ⟨-, i, hi⟩ := hφ.bijOn.mapsTo hy
      rw [Fin.fin_one_eq_zero i] at hi
      exact eq_or_eq_neg_of_abs_eq hi
    have key : ∀ b : ℝ, |b| = 1 → φ a 0 = b := fun b hb ↦ by
      obtain ⟨u, hu, hxu⟩ := mem_space_iff.1 (hψ.bijOn.mapsTo (hp b hb))
      have hsub : convexHull ℝ ((insert a u : Finset E) : Set E) ⊆ K.space :=
        K.convexHull_subset_space (hcone u hu)
      have hcont : ContinuousOn (fun y ↦ φ y 0)
          (convexHull ℝ ((insert a u : Finset E) : Set E)) :=
        ((continuous_apply 0).comp_continuousOn hφ.isPiecewiseAffineOn.1).mono hsub
      have himg := (convex_convexHull ℝ ((insert a u : Finset E) : Set E)).isPreconnected.image _
        hcont
      have hya : a ∈ convexHull ℝ ((insert a u : Finset E) : Set E) :=
        subset_convexHull ℝ _ (by simp)
      have hyb : ψ (fun _ ↦ b) ∈ convexHull ℝ ((insert a u : Finset E) : Set E) :=
        convexHull_mono (by simp) hxu
      have hb' : φ (ψ fun _ ↦ b) 0 = b := by rw [hφψ.1 (hp b hb)]
      by_contra hne
      have h0 : (0 : ℝ) ∈ (fun y ↦ φ y 0) '' convexHull ℝ ((insert a u : Finset E) : Set E) := by
        rcases eq_or_eq_neg_of_abs_eq hb with rfl | rfl <;>
          rcases hpm a (hsub hya) with h | h
        · exact absurd h hne
        · exact himg.Icc_subset ⟨a, hya, h⟩ ⟨_, hyb, hb'⟩ (by norm_num)
        · exact himg.Icc_subset ⟨_, hyb, hb'⟩ ⟨a, hya, h⟩ (by norm_num)
        · exact absurd h hne
      obtain ⟨y, hy, hy0⟩ := h0
      rcases hpm y (hsub hy) with h | h <;> simp_all
    linarith [key 1 abs_one, key (-1) (by simp)]
  | k + 1, ψ, hψ, _ =>
    obtain ⟨φ, hφ⟩ := exists_link_sphere_of_plSphere hK hψ ha
    obtain ⟨w, hw⟩ : (plSphere k).Nonempty := ⟨fun _ ↦ 1, fun _ ↦ by simp, 0, by simp⟩
    have hwB := hφ.bijOn.mapsTo hw
    have hspace : K.space = coneOver a (K.link {a}).space := by
      rw [← space_starComplex_eq_coneOver ⟨_, hwB⟩]
      refine Subset.antisymm (fun y hy ↦ ?_) starComplex_space_subset
      obtain ⟨u, hu, hyu⟩ := mem_space_iff.1 hy
      exact (starComplex K a).convexHull_subset_space
        (show u ∈ (starComplex K a).faces from ⟨hu, hcone u hu⟩) hyu
    have hcell := isPLCell_coneOver hφ a (eq_of_radial_eq (isRadialBase_space_link ha))
    rw [← hspace] at hcell
    have := hcell.subset_plBoundary hwB
    rw [plBoundary_eq_empty_of_plSphere hψ] at this
    exact this

end HandleCalculus
