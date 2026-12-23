/-
The boundary of a derived neighbourhood.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.InteriorChart
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Regular.DerivedIso
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Cells.CellCharts

/-!
# The boundary of a derived neighbourhood

A derived neighbourhood is a compact polyhedron, it and that of the other vertices cover the
space, and their common part lies in the boundary of each.  When a neighbourhood is a cell in a
manifold without boundary, this common part is the boundary of the cell.

## Main results

* `HandleCalculus.derivedNhd_union_compl`: the cover.
* `HandleCalculus.inter_subset_plBoundary_derivedNhd`: the common part lies in the boundary.
* `HandleCalculus.rim_derivedNhd_eq`: the boundary of a cell.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Canon Canon.Ends Topology

namespace HandleCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {T : SimplicialComplex ℝ E} {c : Finset E → E} {V : Set E}

/-- The neighbourhoods of a set of vertices and of the others cover the space. -/
theorem derivedNhd_union_compl (hc : IsCentreMap T c) :
    derivedNhd T c V ∪ derivedNhd T c Vᶜ = T.space := by
  rw [← derivedNhd_union, union_compl_self]
  refine Subset.antisymm (derivedNhd_subset_space hc) fun y hy ↦ ?_
  obtain ⟨t, ht, hyt⟩ := exists_face_mem_openFace T hy
  obtain ⟨C, hC, hne, -, hy⟩ := exists_chain_mem_convexHull hc ht hyt
  obtain ⟨m, hm, hmin⟩ := C.exists_min_image Finset.card hne
  obtain ⟨v, hv⟩ := T.nonempty_of_mem_faces (hC.1 m hm)
  exact mem_derivedNhd.2 ⟨C, hC, hne, ⟨v, mem_univ v, fun r hr ↦
    (hC.2 m hm r hr).elim (fun h ↦ h hv) fun h ↦
      (Finset.eq_of_subset_of_card_le h (hmin r hr)).symm ▸ hv⟩, hy⟩

/-- A vertex lies in the neighbourhood of a set exactly when it belongs to the set. -/
theorem vertex_mem_derivedNhd_iff [FiniteDimensional ℝ E] (hc : IsCentreMap T c) {w : E}
    (hw : {w} ∈ T.faces) :
    w ∈ derivedNhd T c V ↔ w ∈ V := by
  refine ⟨fun h ↦ ?_, fun h ↦ mem_biUnion h
    (by simpa [hc.apply_singleton hw] using centre_mem_dualCell (c := c) hw)⟩
  obtain ⟨v, hv, hwv⟩ := mem_iUnion₂.1 h
  rw [← hc.apply_singleton hw] at hwv
  rwa [← Finset.mem_singleton.1 (subset_of_centre_mem_dualCell hc hw hwv
    (Finset.mem_singleton_self v))]

variable [FiniteDimensional ℝ E]

/-- A derived neighbourhood is a compact polyhedron. -/
theorem isCompactPolyhedron_derivedNhd (hT : T.faces.Finite) :
    IsCompactPolyhedron (derivedNhd T c V) := by
  let S := {C : Finset (Finset E) | IsFaceChain T C ∧ C.Nonempty ∧ ∃ v ∈ V, ∀ r ∈ C, v ∈ r}
  have hfin : S.Finite := hT.toFinset.powerset.finite_toSet.subset fun C hC ↦
    Finset.mem_powerset.2 fun r hr ↦ hT.mem_toFinset.2 (hC.1.1 r hr)
  have : derivedNhd T c V = ⋃ x ∈ (Finset.image c ·) '' S, convexHull ℝ (x : Set E) := by
    ext y
    simp only [biUnion_image, mem_iUnion, mem_derivedNhd, S, mem_ofPred_eq, exists_prop, and_assoc]
  exact this ▸ GluingSpines.isCompactPolyhedron_biUnion_convexHull (hfin.image _)

omit [DecidableEq E] in
/-- A piecewise-affine bijection of polyhedra carries boundary to boundary. -/
theorem image_mem_plBoundary {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {n : ℕ} [NeZero n] {X : Set E} (hX : IsCompactPolyhedron X)
    {Y : Set F} {h : E → F} (hh : IsPiecewiseAffineBijOn h X Y) {x : E}
    (hx : x ∈ plBoundary n X) : h x ∈ plBoundary n Y := by
  obtain ⟨L, hL, rfl⟩ := hX
  obtain ⟨g, hg, hgh⟩ := exists_symm_space hL hh
  obtain ⟨hxX, U, f, hf, hxU, h0⟩ := hx
  obtain ⟨V, hV, hVeq⟩ := hf.transfer (X := Y) (W := univ) (W' := univ) isOpen_univ isOpen_univ
    (by rw [inter_univ]; exact hg.isPiecewiseAffineOn)
    (by rw [inter_univ]; exact hh.isPiecewiseAffineOn.1)
    (by rw [inter_univ, inter_univ]; exact hg.bijOn.mapsTo)
    (by rw [inter_univ, inter_univ]; exact hh.bijOn.mapsTo)
    (by rw [inter_univ]; exact hgh.2) (by rw [inter_univ]; exact hgh.1)
  have hgx : g (h x) = x := hgh.1 hxX
  exact ⟨hh.bijOn.mapsTo hxX, V, _, hV,
    (hVeq.symm.subset ⟨⟨hh.bijOn.mapsTo hxX, trivial⟩, show g (h x) ∈ U by rwa [hgx]⟩).2,
    by simpa [hgx] using h0⟩

/-- In a manifold the common part of the neighbourhoods of a set of vertices and of the others
lies in the boundary of the first; if there is no boundary it is all of it. -/
theorem inter_subset_plBoundary_derivedNhd {n : ℕ} [NeZero n] (hT : T.faces.Finite)
    (hc : IsCentreMap T c) (hX : IsPLManifoldSet n T.space) :
    derivedNhd T c V ∩ derivedNhd T c Vᶜ ⊆ plBoundary n (derivedNhd T c V) ∧
      (plBoundary n T.space = ∅ →
        plBoundary n (derivedNhd T c V) = derivedNhd T c V ∩ derivedNhd T c Vᶜ) := by
  classical
  let P : E → ℝ := fun w ↦ if w ∈ V then 1 else 0
  have hne : ∀ w, P w ≠ 1 / 2 := fun w ↦ by simp only [P]; split_ifs <;> norm_num
  have habove : {w | 1 / 2 < P w} = V := Set.ext fun w ↦ by
    by_cases h : w ∈ V
    · simp only [mem_ofPred_eq, P, if_pos h, h, iff_true]; norm_num
    · simp only [mem_ofPred_eq, P, if_neg h, h, iff_false]; norm_num
  have hbelow : {w | P w < 1 / 2} = Vᶜ := Set.ext fun w ↦ by
    by_cases h : w ∈ V
    · simp only [mem_ofPred_eq, P, if_pos h, mem_compl_iff, h, not_true_eq_false, iff_false]
      norm_num
    · simp only [mem_ofPred_eq, P, if_neg h, mem_compl_iff, h, not_false_iff, iff_true]; norm_num
  obtain ⟨d, hd, hlev, -⟩ := exists_levelCentres hc P (1 / 2)
  have hsup := derivedNhd_eq_superlevel hd (fun w _ ↦ hne w) hlev
  have hlevel := derivedNhd_inter_eq_level hd (fun w _ ↦ hne w) hlev
  rw [habove] at hsup
  rw [habove, hbelow] at hlevel
  obtain ⟨-, hbd⟩ := isPLManifoldSet_superlevel hT (P := P) (c := 1 / 2)
    (fun t _ w _ ↦ hne w) fun x hx _ ↦ hX x hx
  rw [← hsup, ← hlevel] at hbd
  obtain ⟨h, hh, hN, -, -⟩ := exists_bijOn_centres hT hd hc
  have himg : h '' (derivedNhd T d V ∩ derivedNhd T d Vᶜ) =
      derivedNhd T c V ∩ derivedNhd T c Vᶜ := by
    rw [hh.bijOn.injOn.image_inter (derivedNhd_subset_space hd) (derivedNhd_subset_space hd),
      hN, hN]
  have hres : IsPiecewiseAffineBijOn h (derivedNhd T d V) (derivedNhd T c V) :=
    ⟨hh.isPiecewiseAffineOn.mono (derivedNhd_subset_space hd),
      hN V ▸ (hh.bijOn.injOn.mono (derivedNhd_subset_space hd)).bijOn_image⟩
  refine ⟨fun y hy ↦ ?_, fun hemp ↦ Subset.antisymm (fun y hy ↦ ?_) fun y hy ↦ ?_⟩
  · obtain ⟨x, hx, rfl⟩ := himg.superset hy
    exact image_mem_plBoundary (isCompactPolyhedron_derivedNhd hT) hres
      (hbd.superset (.inl hx))
  · obtain ⟨L, hL, hLs⟩ := isCompactPolyhedron_derivedNhd (c := d) (V := V) hT
    obtain ⟨g, hg, hgh⟩ := exists_symm_space hL (hLs.symm ▸ hres)
    rw [hLs] at hg hgh
    have hgy := image_mem_plBoundary (isCompactPolyhedron_derivedNhd hT) hg hy
    rcases hbd.subset hgy with h' | h'
    · rw [← himg]
      exact ⟨g y, h', hgh.2 hy.1⟩
    · rw [hemp] at h'
      exact h'.1.elim
  · obtain ⟨x, hx, rfl⟩ := himg.superset hy
    exact image_mem_plBoundary (isCompactPolyhedron_derivedNhd hT) hres
      (hbd.superset (.inl hx))

/-- The boundary of a neighbourhood which is a cell in a manifold without boundary. -/
theorem rim_derivedNhd_eq {m : ℕ} (hT : T.faces.Finite) (hc : IsCentreMap T c)
    (hX : IsPLManifoldSet (m + 1) T.space) (hemp : plBoundary (m + 1) T.space = ∅) {B : Set E}
    (h : IsPLCell m (derivedNhd T c V) B) : B = derivedNhd T c V ∩ derivedNhd T c Vᶜ :=
  h.plBoundary_eq.symm.trans ((inter_subset_plBoundary_derivedNhd hT hc hX).2 hemp)

end HandleCalculus
