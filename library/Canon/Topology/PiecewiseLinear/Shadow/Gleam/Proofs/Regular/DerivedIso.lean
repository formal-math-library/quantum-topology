/-
Bijections of derived subdivisions and the dual cells.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Regular.Levels

/-!
# Maps of derived subdivisions

An order isomorphism between faces of two complexes gives a piecewise-affine bijection of the
chains, which carries dual cells to dual cells.  So the dual cells do not depend on the centres,
and those of the faces around a face form a copy of those in its link.

## Main results

* `HandleCalculus.exists_bijOn_chains`: the bijection.
* `HandleCalculus.exists_bijOn_centres`: change of centres.
* `HandleCalculus.exists_bijOn_link_cells`: the cells in the link.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Canon Canon.Ends

namespace HandleCalculus

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ E] [DecidableEq E] [DecidableEq F]
  {T : SimplicialComplex ℝ E} {T' : SimplicialComplex ℝ F} {c : Finset E → E}
  {c' : Finset F → F} {i : Finset E → Finset F}

omit [DecidableEq E] in
/-- The map with given values at the vertices carries a face onto the hull of its values. -/
theorem image_vertexMap_convexHull {A : SimplicialComplex ℝ E} {x : Finset E} (hx : x ∈ A.faces)
    (P : E → F) : vertexMap A P '' convexHull ℝ (x : Set E) =
      convexHull ℝ ((x.image P : Finset F) : Set F) := by
  obtain ⟨g, hg⟩ := exists_affine_interpolation (A.indep hx) P
  rw [EqOn.image_eq (fun y hy ↦ vertexMap_eq_affine hx hy hg),
    ← ContinuousAffineMap.coe_toAffineMap, AffineMap.image_convexHull, Finset.coe_image,
    ContinuousAffineMap.coe_toAffineMap, image_congr fun v hv ↦ hg v hv]

/-- An order isomorphism of faces gives a bijection of the chains, which carries dual cells to
dual cells and is affine where the centres are moved affinely. -/
theorem exists_bijOn_chains (hT : T.faces.Finite) (hc : IsCentreMap T c) (hc' : IsCentreMap T' c')
    {p : Finset E → Prop} {A : SimplicialComplex ℝ E}
    (hA : ∀ x, x ∈ A.faces ↔ ∃ C, IsFaceChain T C ∧ C.Nonempty ∧ (∀ r ∈ C, p r) ∧ C.image c = x)
    (hi : BijOn i {r | r ∈ T.faces ∧ p r} T'.faces)
    (hmono : ∀ r ∈ T.faces, p r → ∀ s ∈ T.faces, p s → (r ⊆ s ↔ i r ⊆ i s)) :
    ∃ h : E → F, IsPiecewiseAffineBijOn h A.space T'.space ∧
      (∀ r ∈ T.faces, p r → h (c r) = c' (i r)) ∧
      (∀ s ∈ T.faces, p s → (∀ r ∈ T.faces, s ⊆ r → p r) →
        h '' dualCell T c s = dualCell T' c' (i s)) ∧
      ∀ (g : E →ᴬ[ℝ] F) (C : Finset (Finset E)), IsFaceChain T C → C.Nonempty → (∀ r ∈ C, p r) →
        (∀ r ∈ C, g (c r) = c' (i r)) →
          EqOn h g (convexHull ℝ ((C.image c : Finset E) : Set E)) := by
  classical
  let P : E → F := fun z ↦ c' (i (Function.invFunOn c T.faces z))
  have hP : ∀ r ∈ T.faces, P (c r) = c' (i r) := fun r hr ↦ by
    simp only [P, hc.injOn.leftInvOn_invFunOn hr]
  have hface : ∀ {C : Finset (Finset E)}, IsFaceChain T C → C.Nonempty → (∀ r ∈ C, p r) →
      C.image c ∈ A.faces := fun hC hne hp ↦ (hA _).2 ⟨_, hC, hne, hp, rfl⟩
  have hvert : ∀ z ∈ A.vertices, ∃ r ∈ T.faces, p r ∧ c r = z := fun z hz ↦ by
    obtain ⟨C, hC, -, hp, he⟩ := (hA {z}).1 hz
    obtain ⟨r, hr, hrz⟩ := Finset.mem_image.1 (he.symm ▸ Finset.mem_singleton_self z)
    exact ⟨r, hC.1 r hr, hp r hr, hrz⟩
  have hinj : InjOn P A.vertices := fun z hz w hw he ↦ by
    obtain ⟨r, hr, hpr, rfl⟩ := hvert z hz
    obtain ⟨s, hs, hps, rfl⟩ := hvert w hw
    rw [hP r hr, hP s hs] at he
    rw [hi.injOn ⟨hr, hpr⟩ ⟨hs, hps⟩ (hc'.injOn (hi.mapsTo ⟨hr, hpr⟩) (hi.mapsTo ⟨hs, hps⟩) he)]
  have hmap : ∀ {C : Finset (Finset E)}, IsFaceChain T C → (∀ r ∈ C, p r) →
      IsFaceChain T' (C.image i) ∧ (C.image c).image P = (C.image i).image c' := fun {C} hC hp ↦ by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp only [Finset.forall_mem_image]
      exact fun r hr ↦ hi.mapsTo ⟨hC.1 r hr, hp r hr⟩
    · simp only [Finset.forall_mem_image]
      exact fun r hr s hs ↦ (hC.2 r hr s hs).imp
        (hmono r (hC.1 r hr) (hp r hr) s (hC.1 s hs) (hp s hs)).1
        (hmono s (hC.1 s hs) (hp s hs) r (hC.1 r hr) (hp r hr)).1
    · rw [Finset.image_image, Finset.image_image]
      exact Finset.image_congr fun r hr ↦ hP r (hC.1 r hr)
  have hback : ∀ {D : Finset (Finset F)}, IsFaceChain T' D → ∃ C, IsFaceChain T C ∧
      (∀ r ∈ C, p r) ∧ C.image i = D := fun {D} hD ↦ by
    refine ⟨hT.toFinset.filter fun r ↦ p r ∧ i r ∈ D, ⟨fun r hr ↦ ?_, fun r hr s hs ↦ ?_⟩,
      fun r hr ↦ (Finset.mem_filter.1 hr).2.1, ?_⟩
    · exact hT.mem_toFinset.1 (Finset.mem_filter.1 hr).1
    · simp only [Finset.mem_filter, Set.Finite.mem_toFinset] at hr hs
      exact (hD.2 _ hr.2.2 _ hs.2.2).imp (hmono r hr.1 hr.2.1 s hs.1 hs.2.1).2
        (hmono s hs.1 hs.2.1 r hr.1 hr.2.1).2
    · ext q
      simp only [Finset.mem_image, Finset.mem_filter, Set.Finite.mem_toFinset]
      refine ⟨fun ⟨r, ⟨_, _, h⟩, he⟩ ↦ he ▸ h, fun hq ↦ ?_⟩
      obtain ⟨r, hr, rfl⟩ := hi.surjOn (hD.1 q hq)
      exact ⟨r, ⟨hr.1, hr.2, hq⟩, rfl⟩
  have himg : (derived T' c' hc').faces = Finset.image P '' A.faces := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨D, hD, hne, rfl⟩
      obtain ⟨C, hC, hp, rfl⟩ := hback hD
      exact ⟨C.image c, hface hC (Finset.image_nonempty.1 hne) hp, (hmap hC hp).2⟩
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨C, hC, hne, hp, rfl⟩ := (hA x).1 hx
      exact ⟨C.image i, (hmap hC hp).1, hne.image i, (hmap hC hp).2.symm⟩
  have hfin : A.faces.Finite := (finite_derived (c := c) (hc := hc) hT).subset fun x hx ↦ by
    obtain ⟨C, hC, hne, -, rfl⟩ := (hA x).1 hx
    exact mem_derived.2 ⟨C, hC, hne, rfl⟩
  have hh := isPiecewiseAffineBijOn_vertexMap hfin hinj himg
  rw [(isSubdivision_derived hc').space_eq] at hh
  refine ⟨_, hh, fun r hr hpr ↦ ?_, fun s hs hps hup ↦ ?_, fun g C hC hne hp hg y hy ↦ ?_⟩
  · rw [vertexMap_vertex (hface (C := {r}) ⟨by simpa using hr, by simp⟩
      (Finset.singleton_nonempty r) (by simpa using hpr)) (by simp), hP r hr]
  · refine Subset.antisymm ?_ fun z hz ↦ ?_
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨C, hC, hne, hCs, hy⟩ := mem_dualCell.1 hy
      have hp : ∀ r ∈ C, p r := fun r hr ↦ hup r (hC.1 r hr) (hCs r hr)
      have := mem_image_of_mem (vertexMap A P) hy
      rw [image_vertexMap_convexHull (hface hC hne hp), (hmap hC hp).2] at this
      refine convexHull_subset_dualCell (hmap hC hp).1 (hne.image i) ?_ this
      simp only [Finset.forall_mem_image]
      exact fun r hr ↦ (hmono s hs hps r (hC.1 r hr) (hp r hr)).1 (hCs r hr)
    · obtain ⟨D, hD, hne, hDs, hz⟩ := mem_dualCell.1 hz
      obtain ⟨C, hC, hp, rfl⟩ := hback hD
      rw [← (hmap hC hp).2,
        ← image_vertexMap_convexHull (hface hC (Finset.image_nonempty.1 hne) hp)] at hz
      refine image_mono (convexHull_subset_dualCell hC (Finset.image_nonempty.1 hne)
        fun r hr ↦ ?_) hz
      exact (hmono s hs hps r (hC.1 r hr) (hp r hr)).2 (hDs _ (Finset.mem_image_of_mem i hr))
  · refine vertexMap_eq_affine (hface hC hne hp) hy fun z hz ↦ ?_
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hz
    rw [hP r (hC.1 r hr), hg r hr]

/-- An isomorphism of the face orders gives a bijection of the spaces carrying dual cells to dual
cells, affine on the faces where the centres are moved affinely. -/
theorem exists_bijOn_faceOrder (hT : T.faces.Finite) (hc : IsCentreMap T c)
    (hc' : IsCentreMap T' c') (hi : BijOn i T.faces T'.faces)
    (hmono : ∀ r ∈ T.faces, ∀ s ∈ T.faces, (r ⊆ s ↔ i r ⊆ i s)) :
    ∃ h : E → F, IsPiecewiseAffineBijOn h T.space T'.space ∧
      (∀ r ∈ T.faces, h (c r) = c' (i r)) ∧
      (∀ s ∈ T.faces, h '' dualCell T c s = dualCell T' c' (i s)) ∧
      ∀ (g : E →ᴬ[ℝ] F), ∀ t ∈ T.faces, (∀ r ∈ T.faces, r ⊆ t → g (c r) = c' (i r)) →
        EqOn h g (convexHull ℝ (t : Set E)) := by
  obtain ⟨h, hh, hval, hcell, haff⟩ := exists_bijOn_chains hT hc hc' (p := fun _ ↦ True)
    (A := derived T c hc) (fun x ↦ by
      simp only [mem_derived, imp_true_iff, true_and, eq_comm]) (by simpa using hi)
    fun r hr _ s hs _ ↦ hmono r hr s hs
  rw [(isSubdivision_derived hc).space_eq] at hh
  refine ⟨h, hh, fun r hr ↦ hval r hr trivial,
    fun s hs ↦ hcell s hs trivial fun _ _ _ ↦ trivial, fun g t ht hg y hy ↦ ?_⟩
  obtain ⟨u, hu, hyu⟩ := exists_face_mem_openFace T (T.convexHull_subset_space ht hy)
  obtain ⟨C, hC, hne, hCu, hyC⟩ := exists_chain_mem_convexHull hc hu hyu
  have hut := face_subset_of_mem hu ht hyu hy
  exact haff g C hC hne (fun _ _ ↦ trivial)
    (fun r hr ↦ hg r (hC.1 r hr) ((hCu r hr).trans hut)) hyC

/-- The dual cells at two systems of centres correspond by a bijection of the space, the identity
on the faces below which the centres agree. -/
theorem exists_bijOn_centres (hT : T.faces.Finite) (hc : IsCentreMap T c) {d : Finset E → E}
    (hd : IsCentreMap T d) :
    ∃ h : E → E, IsPiecewiseAffineBijOn h T.space T.space ∧
      (∀ V, h '' derivedNhd T c V = derivedNhd T d V) ∧
      (∀ s ∈ T.faces, h '' dualCell T c s = dualCell T d s) ∧
      ∀ t ∈ T.faces, (∀ r ∈ T.faces, r ⊆ t → c r = d r) → EqOn h id (convexHull ℝ (t : Set E)) := by
  obtain ⟨h, hh, -, hcell, haff⟩ := exists_bijOn_faceOrder (i := id) hT hc hd (bijOn_id _)
    fun _ _ _ _ ↦ Iff.rfl
  refine ⟨h, hh, fun V ↦ ?_, hcell, fun t ht he y hy ↦ ?_⟩
  · simp only [derivedNhd, image_iUnion₂]
    refine iUnion₂_congr fun v _ ↦ ?_
    by_cases hv : {v} ∈ T.faces
    · exact hcell _ hv
    · have he : ∀ e : Finset E → E, dualCell T e {v} = ∅ := fun e ↦ eq_empty_of_forall_notMem
        fun z hz ↦ by
          obtain ⟨C, hC, ⟨r, hr⟩, hCv, -⟩ := mem_dualCell.1 hz
          exact hv (T.down_closed (hC.1 r hr) (hCv r hr) (Finset.singleton_nonempty v))
      rw [he, he, image_empty]
  · simpa using haff (ContinuousAffineMap.id ℝ E) t ht (fun r hr hrt ↦ by simpa using he r hr hrt) hy

/-- The base of the dual cell of a face with the cells in it is a copy of the link with its dual
cells. -/
theorem exists_bijOn_link_cells (hT : T.faces.Finite) (hc : IsCentreMap T c) {s : Finset E}
    {d : Finset E → E} (hd : IsCentreMap (T.link s) d) :
    ∃ h : E → E, IsPiecewiseAffineBijOn h (upperLink T c hc s).space (T.link s).space ∧
      ∀ t ∈ T.faces, s ⊂ t → h '' dualCell T c t = dualCell (T.link s) d (t \ s) := by
  have hi : BijOn (· \ s) {r | r ∈ T.faces ∧ s ⊂ r} (T.link s).faces := by
    refine ⟨fun r ⟨hr, hsr⟩ ↦ ⟨T.down_closed hr Finset.sdiff_subset
      (Finset.sdiff_nonempty.2 hsr.not_subset), Finset.disjoint_sdiff,
      by rwa [Finset.union_sdiff_of_subset hsr.subset]⟩, fun r hr r' hr' he ↦ ?_, fun u hu ↦ ?_⟩
    · rw [← Finset.union_sdiff_of_subset hr.2.subset, show r \ s = r' \ s from he,
        Finset.union_sdiff_of_subset hr'.2.subset]
    · refine ⟨s ∪ u, ⟨hu.2.2, Finset.subset_union_left.ssubset_of_ne fun h ↦ ?_⟩,
        Finset.union_sdiff_cancel_left hu.2.1⟩
      obtain ⟨z, hz⟩ := (T.link s).nonempty_of_mem_faces hu
      exact Finset.disjoint_left.1 hu.2.1 (h.symm ▸ Finset.mem_union_right s hz) hz
  obtain ⟨h, hh, -, hcell, -⟩ := exists_bijOn_chains hT hc hd (p := (s ⊂ ·))
    (A := upperLink T c hc s) (fun _ ↦ mem_upperLink) hi fun r _ hsr q _ hsq ↦
      ⟨fun h ↦ Finset.sdiff_subset_sdiff h subset_rfl, fun h ↦ by
        rw [← Finset.union_sdiff_of_subset hsr.subset, ← Finset.union_sdiff_of_subset hsq.subset]
        exact Finset.union_subset_union_right h⟩
  exact ⟨h, hh, fun t ht hst ↦ hcell t ht hst fun r _ htr ↦ hst.trans_subset htr⟩

end HandleCalculus
