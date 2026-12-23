/-
Adding a vertex to a derived neighbourhood in a circle.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.FrameConnected
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Regular.Circle
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Regular.Meet

/-!
# Adding a vertex to a derived neighbourhood in a circle

In a circle the neighbourhoods concerned are arcs as soon as they are connected, so a step of a
cone ordering keeps the neighbourhood an arc and does not matter for the complementary one.

## Main results

* `HandleCalculus.exists_cells_step_circle`: one step in a circle.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Canon Canon.Ends Topology

namespace HandleCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] {T : SimplicialComplex ℝ E} {c : Finset E → E} {v : E}

/-- A neighbourhood in a circle which is connected, has more than one point and misses a vertex
is a cell. -/
theorem exists_isPLCell_derivedNhd_circle (hT : T.faces.Finite) {ψ : (Fin 2 → ℝ) → E}
    (hψ : IsPiecewiseAffineBijOn ψ (plSphere 1) T.space) (hc : IsCentreMap T c) {U : Set E}
    (hconn : IsPreconnected (derivedNhd T c U)) (hne : (derivedNhd T c U).Nontrivial) {w : E}
    (hw : {w} ∈ T.faces) (hwU : w ∉ U) : ∃ B, IsPLCell 0 (derivedNhd T c U) B := by
  obtain ⟨K, hK, hKs⟩ := isCompactPolyhedron_derivedNhd (c := c) (V := U) hT
  refine exists_isPLCell_of_isPreconnected hψ ?_ (derivedNhd_subset_space hc) hconn hne fun h ↦ ?_
  · exact hKs ▸ hK.isClosed_biUnion fun s _ ↦ s.finite_toSet.isClosed_convexHull ℝ
  · exact hwU ((vertex_mem_derivedNhd_iff hc hw).1
      (h (T.convexHull_subset_space hw (subset_convexHull ℝ _ (by simp)))))

/-- In a circle a step of a cone ordering keeps the neighbourhood an arc, and the complementary
one is an arc after the step exactly when it is before. -/
theorem exists_cells_step_circle (hT : T.faces.Finite) {ψ : (Fin 2 → ℝ) → E}
    (hψ : IsPiecewiseAffineBijOn ψ (plSphere 1) T.space) (hc : IsCentreMap T c)
    {V : Set E} {a : E} (hv : {v} ∈ T.faces) (hvV : v ∉ V) (haV : a ∈ V)
    (ha : {a} ∈ (T.link {v}).faces)
    (hcone : ∀ u ∈ (T.link {v}).faces, ↑u ⊆ V → insert a u ∈ (T.link {v}).faces) :
    ((∃ B, IsPLCell 0 (derivedNhd T c V) B) →
        ∃ B, IsPLCell 0 (derivedNhd T c (insert v V)) B) ∧
      ((∃ B, IsPLCell 0 (derivedNhd T c Vᶜ) B) ↔
        ∃ B, IsPLCell 0 (derivedNhd T c (insert v V)ᶜ) B) := by
  obtain ⟨φ, hφ⟩ := exists_link_sphere_of_plSphere hT hψ hv
  have hlk := finite_link hT {v}
  -- a vertex of the link which is still out
  obtain ⟨u, hu, hua⟩ := exists_insert_notMem_of_plSphere hlk hφ a
  obtain ⟨b, hbu, hbV⟩ : ∃ b ∈ u, b ∉ V := by
    by_contra! h
    exact hua (hcone u hu h)
  have hb : {b} ∈ (T.link {v}).faces := (T.link {v}).down_closed hu
    (Finset.singleton_subset_iff.2 hbu) (Finset.singleton_nonempty b)
  have hedge : ∀ {w}, {w} ∈ (T.link {v}).faces → ({v, w} : Finset E) ∈ T.faces := fun hw ↦ by
    rw [Finset.insert_eq]
    exact hw.2.2
  have hbv : b ≠ v := fun h ↦ Finset.disjoint_singleton.1 hb.2.1 h.symm
  have hbins : b ∈ (insert v V)ᶜ := by simp [hbv, hbV]
  have hcentre : ∀ {w}, {w} ∈ (T.link {v}).faces →
      c {v, w} ∈ dualCell T c {v} ∩ dualCell T c {w} := fun hw ↦
    ⟨dualCell_anti (by simp) (centre_mem_dualCell (hedge hw)),
      dualCell_anti (by simp) (centre_mem_dualCell (hedge hw))⟩
  have hsubset : ∀ {w} {U : Set E}, w ∈ U → dualCell T c {w} ⊆ derivedNhd T c U :=
    fun hwU ↦ subset_biUnion_of_mem (u := fun w ↦ dualCell T c {w}) hwU
  have hH := isPLCell_dualCell hT hc hv hφ
  have hHc := isPreconnected_of_isPLCell hH
  have hclosed : ∀ U : Set E, IsClosed (derivedNhd T c U) := fun U ↦ by
    obtain ⟨K, hK, hKs⟩ := isCompactPolyhedron_derivedNhd (c := c) (V := U) hT
    exact hKs ▸ hK.isClosed_biUnion fun s _ ↦ s.finite_toSet.isClosed_convexHull ℝ
  refine ⟨fun ⟨B, hB⟩ ↦ ?_, fun ⟨B, hB⟩ ↦ ?_, fun ⟨B, hB⟩ ↦ ?_⟩
  · refine exists_isPLCell_derivedNhd_circle hT hψ hc ?_ ?_ hb.1 hbins
    · rw [derivedNhd_insert]
      exact hHc.union _ (hcentre ha).1 (hsubset haV (hcentre ha).2)
        (isPreconnected_of_isPLCell hB)
    · exact (nontrivial_of_isPLCell hB).mono (derivedNhd_mono (subset_insert v V))
  · refine exists_isPLCell_derivedNhd_circle hT hψ hc ?_ ?_ hv fun h ↦ h (mem_insert v V)
    · have hun : derivedNhd T c (insert v V)ᶜ ∪ dualCell T c {v} = derivedNhd T c Vᶜ := by
        rw [union_comm, ← derivedNhd_insert]
        congr 1
        ext w
        by_cases h : w = v <;> simp [h, hvV]
      refine GluingSpines.isPreconnected_of_union_of_inter (hclosed _) hH.isCompact.isClosed
        (hun.symm ▸ isPreconnected_of_isPLCell hB) (Set.Subsingleton.isPreconnected ?_)
      -- the cell meets this neighbourhood in one point
      obtain ⟨d, hd⟩ := GluingSpines.exists_isCentreMap (T.link {v})
      obtain ⟨g, hg, hgN⟩ := exists_bijOn_meet hT hc hd
      rw [inter_comm, ← hgN _ (fun h : v ∈ (insert v V)ᶜ ↦ h (mem_insert v V))]
      refine Set.Subsingleton.image ?_ g
      obtain ⟨r, hr, hrφ⟩ := exists_symm_space (exists_complex_plSphere 0).choose_spec.1
        ((exists_complex_plSphere 0).choose_spec.2.symm ▸ hφ)
      rw [(exists_complex_plSphere 0).choose_spec.2] at hr
      have hasp : a ∈ (T.link {v}).space :=
        (T.link {v}).convexHull_subset_space ha (subset_convexHull ℝ _ (by simp))
      have haN : a ∉ derivedNhd (T.link {v}) d (insert v V)ᶜ := fun h ↦
        (vertex_mem_derivedNhd_iff hd ha).1 h (mem_insert_of_mem v haV)
      intro x hx y hy
      have hx' := derivedNhd_subset_space hd hx
      have hy' := derivedNhd_subset_space hd hy
      have hpm : ∀ z ∈ (T.link {v}).space, r z 0 = 1 ∨ r z 0 = -1 := fun z hz ↦ by
        obtain ⟨-, i, hi⟩ := hr.bijOn.mapsTo hz
        rw [Fin.fin_one_eq_zero i] at hi
        exact eq_or_eq_neg_of_abs_eq hi
      have hinj : ∀ z ∈ (T.link {v}).space, ∀ z' ∈ (T.link {v}).space, r z 0 = r z' 0 → z = z' :=
        fun z hz z' hz' h ↦ hr.bijOn.injOn hz hz' (funext fun i ↦ by rwa [Fin.fin_one_eq_zero i])
      have hxa : r x 0 ≠ r a 0 := fun h ↦ haN (hinj x hx' a hasp h ▸ hx)
      have hya : r y 0 ≠ r a 0 := fun h ↦ haN (hinj y hy' a hasp h ▸ hy)
      refine hinj x hx' y hy' ?_
      rcases hpm x hx' with h1 | h1 <;> rcases hpm y hy' with h2 | h2 <;>
        rcases hpm a hasp with h3 | h3 <;> simp_all
    · exact (nontrivial_of_isPLCell (isPLCell_dualCell hT hc hb.1
        (exists_link_sphere_of_plSphere hT hψ hb.1).choose_spec)).mono (hsubset hbins)
  · refine exists_isPLCell_derivedNhd_circle hT hψ hc ?_ ?_
      (show {a} ∈ T.faces from ha.1) fun h ↦ h haV
    · rw [show Vᶜ = insert v (insert v V)ᶜ by
        ext w
        by_cases h : w = v <;> simp [h, hvV], derivedNhd_insert]
      exact hHc.union _ (hcentre hb).1 (hsubset hbins (hcentre hb).2)
        (isPreconnected_of_isPLCell hB)
    · exact (nontrivial_of_isPLCell hB).mono
        (derivedNhd_mono (compl_subset_compl.2 (subset_insert v V)))

end HandleCalculus
