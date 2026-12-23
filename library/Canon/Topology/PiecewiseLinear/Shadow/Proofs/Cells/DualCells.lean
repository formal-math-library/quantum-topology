/-
Cells dual to the faces of a complex.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Cells.LocalLinks

/-!
# Dual cells

The cell dual to a face `s` consists of the chains of faces containing `s` in a derived
subdivision.  Two cells meet in the cell of the union of their faces, the cell is the cone from
the centre of `s` over the chains of faces containing `s` properly, and these form a copy of the
link of `s`.

## Main results

* `HandleCalculus.dualCell`, `HandleCalculus.upperLink`: the cell and its base.
* `HandleCalculus.dualCell_inter_subset`: two cells meet in a cell.
* `HandleCalculus.dualCell_eq_coneOver`, `HandleCalculus.exists_bijOn_upperLink`: the structure.
* `HandleCalculus.biUnion_dualCell_mem_nhds`: the neighbourhood of an inner point.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Canon Canon.Ends Topology

namespace HandleCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {T : SimplicialComplex ℝ E} {c : Finset E → E} {hc : IsCentreMap T c} {s t : Finset E}

/-- The union of the chains whose faces all contain `s`. -/
def dualCell (T : SimplicialComplex ℝ E) (c : Finset E → E) (s : Finset E) : Set E :=
  ⋃ C ∈ {C : Finset (Finset E) | IsFaceChain T C ∧ C.Nonempty ∧ ∀ r ∈ C, s ⊆ r},
    convexHull ℝ ((C.image c : Finset E) : Set E)

/-- The chains whose faces all contain `s` properly, as a complex. -/
def upperLink (T : SimplicialComplex ℝ E) (c : Finset E → E) (hc : IsCentreMap T c)
    (s : Finset E) : SimplicialComplex ℝ E where
  faces := {x | x ∈ (derived T c hc).faces ∧ ∀ z ∈ x, ∃ r ∈ T.faces, s ⊂ r ∧ c r = z}
  isRelLowerSet_faces := fun _ hx ↦ ⟨(derived T c hc).nonempty_of_mem_faces hx.1,
    fun _ hu hne ↦ ⟨(derived T c hc).down_closed hx.1 hu hne, fun z hz ↦ hx.2 z (hu hz)⟩⟩
  indep hx := (derived T c hc).indep hx.1
  inter_subset_convexHull hx hy := (derived T c hc).inter_subset_convexHull hx.1 hy.1

/-- The base is finite. -/
theorem finite_upperLink (hT : T.faces.Finite) : (upperLink T c hc s).faces.Finite :=
  (finite_derived hT).subset fun _ hx ↦ hx.1

/-- The faces of the base are the chains of faces containing `s` properly. -/
theorem mem_upperLink {x : Finset E} :
    x ∈ (upperLink T c hc s).faces ↔
      ∃ C, IsFaceChain T C ∧ C.Nonempty ∧ (∀ r ∈ C, s ⊂ r) ∧ C.image c = x := by
  constructor
  · rintro ⟨⟨C, hC, hne, rfl⟩, h⟩
    refine ⟨C, hC, hne, fun r hr ↦ ?_, rfl⟩
    obtain ⟨q, hq, hsq, he⟩ := h (c r) (Finset.mem_image_of_mem c hr)
    rwa [← hc.injOn hq (hC.1 r hr) he]
  · rintro ⟨C, hC, hne, h, rfl⟩
    refine ⟨⟨C, hC, hne, rfl⟩, fun z hz ↦ ?_⟩
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hz
    exact ⟨r, hC.1 r hr, h r hr, rfl⟩

/-- A chain lies in the cell. -/
theorem convexHull_subset_dualCell {C : Finset (Finset E)} (hC : IsFaceChain T C)
    (hne : C.Nonempty) (h : ∀ r ∈ C, s ⊆ r) :
    convexHull ℝ ((C.image c : Finset E) : Set E) ⊆ dualCell T c s :=
  subset_biUnion_of_mem
    (u := fun C : Finset (Finset E) ↦ convexHull ℝ ((C.image c : Finset E) : Set E))
    (show C ∈ {C : Finset (Finset E) | IsFaceChain T C ∧ C.Nonempty ∧ ∀ r ∈ C, s ⊆ r} from
      ⟨hC, hne, h⟩)

/-- The points of the cell. -/
theorem mem_dualCell {y : E} : y ∈ dualCell T c s ↔ ∃ C, IsFaceChain T C ∧ C.Nonempty ∧
    (∀ r ∈ C, s ⊆ r) ∧ y ∈ convexHull ℝ ((C.image c : Finset E) : Set E) := by
  simp only [dualCell, mem_iUnion, mem_ofPred_eq, exists_prop, and_assoc]

/-- Larger faces have smaller cells. -/
theorem dualCell_anti (h : s ⊆ t) : dualCell T c t ⊆ dualCell T c s := fun y hy ↦ by
  obtain ⟨C, hC, hne, hCt, hy⟩ := mem_dualCell.1 hy
  exact convexHull_subset_dualCell hC hne (fun r hr ↦ h.trans (hCt r hr)) hy

/-- The cell lies in the space. -/
theorem dualCell_subset_space (hc : IsCentreMap T c) : dualCell T c s ⊆ T.space := fun y hy ↦ by
  obtain ⟨C, hC, hne, -, hy⟩ := mem_dualCell.1 hy
  exact (isSubdivision_derived hc).space_eq.subset
    ((derived T c hc).convexHull_subset_space (mem_derived.2 ⟨C, hC, hne, rfl⟩) hy)

/-- The centre lies in the cell. -/
theorem centre_mem_dualCell (hs : s ∈ T.faces) : c s ∈ dualCell T c s :=
  convexHull_subset_dualCell (C := {s}) ⟨by simpa using hs, by simp⟩ (Finset.singleton_nonempty s)
    (by simp) (subset_convexHull ℝ _ (by simp))

/-- Two cells meet only inside the cell of the union of their faces, which is then a face. -/
theorem dualCell_inter_subset (hc : IsCentreMap T c) (hs : s.Nonempty) :
    dualCell T c s ∩ dualCell T c t ⊆ {y | s ∪ t ∈ T.faces ∧ y ∈ dualCell T c (s ∪ t)} := by
  rintro y ⟨hys, hyt⟩
  obtain ⟨C, hC, hne, hCs, hyC⟩ := mem_dualCell.1 hys
  obtain ⟨D, hD, hne', hDt, hyD⟩ := mem_dualCell.1 hyt
  have h := (derived T c hc).inter_subset_convexHull (mem_derived.2 ⟨C, hC, hne, rfl⟩)
    (mem_derived.2 ⟨D, hD, hne', rfl⟩) ⟨hyC, hyD⟩
  have hsub : ((C.image c : Finset E) : Set E) ∩ (D.image c : Finset E) ⊆
      ((C ∩ D).image c : Finset E) := fun z hz ↦ by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hz.1
    obtain ⟨b, hb, he⟩ := Finset.mem_image.1 hz.2
    exact Finset.mem_image_of_mem c (Finset.mem_inter.2
      ⟨ha, hc.injOn (hD.1 b hb) (hC.1 a ha) he ▸ hb⟩)
  have h' := convexHull_mono hsub h
  have hne'' : (C ∩ D).Nonempty :=
    Finset.image_nonempty.1 (Finset.coe_nonempty.1 (convexHull_nonempty_iff.1 ⟨y, h'⟩))
  have hall : ∀ r ∈ C ∩ D, s ∪ t ⊆ r := fun r hr ↦
    Finset.union_subset (hCs r (Finset.mem_inter.1 hr).1) (hDt r (Finset.mem_inter.1 hr).2)
  obtain ⟨r, hr⟩ := hne''
  exact ⟨T.down_closed (hC.1 r (Finset.mem_inter.1 hr).1) (hall r hr)
      (hs.mono Finset.subset_union_left),
    convexHull_subset_dualCell (hC.mono Finset.inter_subset_left) ⟨r, hr⟩ hall h'⟩

/-- The base lies in the cell. -/
theorem space_upperLink_subset : (upperLink T c hc s).space ⊆ dualCell T c s := fun y hy ↦ by
  obtain ⟨x, hx, hyx⟩ := mem_space_iff.1 hy
  obtain ⟨C, hC, hne, h, rfl⟩ := mem_upperLink.1 hx
  exact convexHull_subset_dualCell hC hne (fun r hr ↦ (h r hr).subset) hyx

/-- The cells of larger faces lie in the base. -/
theorem dualCell_subset_upperLink (hst : s ⊂ t) :
    dualCell T c t ⊆ (upperLink T c hc s).space := fun y hy ↦ by
  obtain ⟨C, hC, hne, h, hy⟩ := mem_dualCell.1 hy
  exact (upperLink T c hc s).convexHull_subset_space
    (mem_upperLink.2 ⟨C, hC, hne, fun r hr ↦ hst.trans_subset (h r hr), rfl⟩) hy

/-- The base is radial from the centre. -/
theorem isRadialBase_upperLink (hs : s ∈ T.faces) :
    IsRadialBase (c s) (upperLink T c hc s).space := by
  have hv : {c s} ∈ (derived T c hc).faces := singleton_mem_derived.2 ⟨s, hs, rfl⟩
  have hsub : (upperLink T c hc s).space ⊆ ((derived T c hc).link {c s}).space := fun y hy ↦ by
    obtain ⟨x, hx, hyx⟩ := mem_space_iff.1 hy
    obtain ⟨C, hC, hne, h, rfl⟩ := mem_upperLink.1 hx
    refine ((derived T c hc).link {c s}).convexHull_subset_space
      ⟨mem_derived.2 ⟨C, hC, hne, rfl⟩, Finset.disjoint_singleton_left.2 fun hm ↦ ?_,
        mem_derived.2 ⟨insert s C, ⟨?_, ?_⟩, Finset.insert_nonempty s C, ?_⟩⟩ hyx
    · obtain ⟨r, hr, he⟩ := Finset.mem_image.1 hm
      exact (h r hr).ne (hc.injOn (hC.1 r hr) hs he).symm
    · exact (Finset.forall_mem_insert _ _ _).2 ⟨hs, hC.1⟩
    · intro a ha b hb
      rcases Finset.mem_insert.1 ha with ha' | ha' <;> rcases Finset.mem_insert.1 hb with hb' | hb'
      · exact .inl (ha'.trans hb'.symm).le
      · exact .inl (ha'.le.trans (h b hb').subset)
      · exact .inr (hb'.le.trans (h a ha').subset)
      · exact hC.2 a ha' b hb'
    · rw [Finset.image_insert, Finset.insert_eq]
  obtain ⟨hn, hray⟩ := isRadialBase_space_link hv
  exact ⟨fun hm ↦ hn (hsub hm), fun b hb b' hb' ↦ hray b (hsub hb) b' (hsub hb')⟩

/-- The cell is the cone over its base. -/
theorem dualCell_eq_coneOver (hs : s ∈ T.faces) (hne : (upperLink T c hc s).space.Nonempty) :
    dualCell T c s = coneOver (c s) (upperLink T c hc s).space := by
  refine Subset.antisymm (fun y hy ↦ ?_) ?_
  · obtain ⟨C, hC, hCne, hCs, hyC⟩ := mem_dualCell.1 hy
    have hsubC : ((C.image c : Finset E) : Set E) ⊆
        insert (c s) ((C.erase s).image c : Finset E) := fun z hz ↦ by
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hz
      rcases eq_or_ne r s with rfl | hne
      · exact mem_insert _ _
      · exact mem_insert_of_mem _ (Finset.mem_image_of_mem c (Finset.mem_erase.2 ⟨hne, hr⟩))
    have hy' := convexHull_mono hsubC hyC
    rcases (C.erase s).eq_empty_or_nonempty with he | he
    · rw [he, Finset.image_empty, Finset.coe_empty, insert_empty_eq, convexHull_singleton,
        mem_singleton_iff] at hy'
      obtain ⟨b, hb⟩ := hne
      simpa [hy'] using add_smul_mem_coneOver (v := c s) hb
        (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by simp)
    · rw [convexHull_insert (Finset.coe_nonempty.2 (he.image c)), convexJoin_singleton_left,
        mem_iUnion₂] at hy'
      obtain ⟨b, hb, hyb⟩ := hy'
      rw [segment_eq_image'] at hyb
      obtain ⟨u, hu, rfl⟩ := hyb
      exact add_smul_mem_coneOver ((upperLink T c hc s).convexHull_subset_space
        (mem_upperLink.2 ⟨_, hC.mono (Finset.erase_subset s C), he, fun r hr ↦
          (hCs r (Finset.mem_of_mem_erase hr)).ssubset_of_ne (Finset.ne_of_mem_erase hr).symm,
          rfl⟩) hb) hu
  · rintro _ ⟨⟨b, u⟩, ⟨hb, hu⟩, rfl⟩
    obtain ⟨x, hx, hbx⟩ := mem_space_iff.1 hb
    obtain ⟨C, hC, hCne, h, rfl⟩ := mem_upperLink.1 hx
    have hchain : IsFaceChain T (insert s C) := by
      refine ⟨(Finset.forall_mem_insert _ _ _).2 ⟨hs, hC.1⟩, fun a ha b hb ↦ ?_⟩
      rcases Finset.mem_insert.1 ha with ha' | ha' <;> rcases Finset.mem_insert.1 hb with hb' | hb'
      · exact .inl (ha'.trans hb'.symm).le
      · exact .inl (ha'.le.trans (h b hb').subset)
      · exact .inr (hb'.le.trans (h a ha').subset)
      · exact hC.2 a ha' b hb'
    refine convexHull_subset_dualCell hchain (Finset.insert_nonempty s C)
      ((Finset.forall_mem_insert _ _ _).2 ⟨subset_rfl, fun r hr ↦ (h r hr).subset⟩) ?_
    exact (convex_convexHull ℝ _).add_smul_sub_mem (subset_convexHull ℝ _ (by simp))
      (convexHull_mono (Finset.coe_subset.2 (Finset.image_subset_image (Finset.subset_insert _ _)))
        hbx) hu

/-- Near a point of the cell off its base the space is covered by the cells of the vertices. -/
theorem biUnion_dualCell_mem_nhds (hT : T.faces.Finite) (hs : s ∈ T.faces) {y : E}
    (hy : y ∈ dualCell T c s) (hyb : y ∉ (upperLink T c hc s).space) :
    (⋃ v ∈ s, dualCell T c {v}) ∈ 𝓝[T.space] y := by
  obtain ⟨C₀, hC₀, hne₀, hC₀s, hyC₀⟩ := mem_dualCell.1 hy
  have hD := isSubdivision_derived hc
  obtain ⟨x, hx, hyx⟩ := Canon.exists_face_mem_openFace (derived T c hc)
    (hD.space_eq.symm ▸ dualCell_subset_space hc hy)
  have hxC₀ := face_subset_of_mem hx (mem_derived.2 ⟨C₀, hC₀, hne₀, rfl⟩) hyx hyC₀
  have hsx : c s ∈ x := by
    by_contra hsx
    refine hyb ((upperLink T c hc s).convexHull_subset_space
      (show x ∈ (upperLink T c hc s).faces from ⟨hx, fun z hz ↦ ?_⟩)
      (openFace_subset_convexHull x hyx))
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 (hxC₀ hz)
    exact ⟨r, hC₀.1 r hr, (hC₀s r hr).ssubset_of_ne (fun h ↦ hsx (h ▸ hz)), rfl⟩
  obtain ⟨U, hU, hyU, hst⟩ := exists_star_nhds (finite_derived hT) hx hyx
  refine mem_nhdsWithin.2 ⟨U, hU, hyU, fun z ⟨hzU, hzT⟩ ↦ ?_⟩
  obtain ⟨x', hx', hxx', hzx'⟩ := hst z ⟨hD.space_eq.symm ▸ hzT, hzU⟩
  obtain ⟨C, hC, hne, rfl⟩ := mem_derived.1 hx'
  obtain ⟨q, hq, he⟩ := Finset.mem_image.1 (hxx' hsx)
  obtain rfl := hc.injOn (hC.1 q hq) hs he
  obtain ⟨m, hm, hmin⟩ := C.exists_min_image Finset.card hne
  have hmle : ∀ r ∈ C, m ⊆ r := fun r hr ↦ (hC.2 m hm r hr).elim id fun h ↦
    (Finset.eq_of_subset_of_card_le h (hmin r hr)).ge
  obtain ⟨v, hv⟩ := T.nonempty_of_mem_faces (hC.1 m hm)
  exact mem_biUnion (hmle q hq hv) (convexHull_subset_dualCell hC hne
    (fun r hr ↦ Finset.singleton_subset_iff.2 (hmle r hr hv))
    (openFace_subset_convexHull _ hzx'))

variable [FiniteDimensional ℝ E]

/-- The cell is a compact polyhedron. -/
theorem isCompactPolyhedron_dualCell (hT : T.faces.Finite) :
    IsCompactPolyhedron (dualCell T c s) := by
  have hfin : {C : Finset (Finset E) | IsFaceChain T C ∧ C.Nonempty ∧ ∀ r ∈ C, s ⊆ r}.Finite :=
    hT.toFinset.powerset.finite_toSet.subset fun C hC ↦
      Finset.mem_powerset.2 fun r hr ↦ hT.mem_toFinset.2 (hC.1.1 r hr)
  have : dualCell T c s = ⋃ x ∈ (Finset.image c ·) ''
      {C : Finset (Finset E) | IsFaceChain T C ∧ C.Nonempty ∧ ∀ r ∈ C, s ⊆ r},
      convexHull ℝ (x : Set E) := by
    rw [biUnion_image]
    rfl
  exact this ▸ GluingSpines.isCompactPolyhedron_biUnion_convexHull (hfin.image _)

/-- The base is a copy of the link. -/
theorem exists_bijOn_upperLink (hT : T.faces.Finite) :
    ∃ q : E → E, IsPiecewiseAffineBijOn q (upperLink T c hc s).space (T.link s).space := by
  classical
  let c' : Finset E → E := fun u ↦ ∑ v ∈ u, (u.card : ℝ)⁻¹ • v
  have hc' : IsCentreMap (T.link s) c' := fun u hu ↦ by
    have hn : (0 : ℝ) < u.card := Nat.cast_pos.2 ((T.link s).nonempty_of_mem_faces hu).card_pos
    exact ⟨fun _ ↦ (u.card : ℝ)⁻¹, fun _ _ ↦ inv_pos.2 hn, by simp [hn.ne'], rfl⟩
  have hdiff : ∀ r ∈ T.faces, s ⊂ r → r \ s ∈ (T.link s).faces := fun r hr hsr ↦
    ⟨T.down_closed hr Finset.sdiff_subset (Finset.sdiff_nonempty.2 hsr.not_subset),
      Finset.disjoint_sdiff, by rwa [Finset.union_sdiff_of_subset hsr.subset]⟩
  let P : E → E := fun z ↦ c' (Function.invFunOn c T.faces z \ s)
  have hP : ∀ r ∈ T.faces, P (c r) = c' (r \ s) := fun r hr ↦ by
    simp only [P, hc.injOn.leftInvOn_invFunOn hr]
  have hinj : InjOn P (upperLink T c hc s).vertices := fun z hz z' hz' he ↦ by
    obtain ⟨r, hr, hsr, rfl⟩ := hz.2 z (Finset.mem_singleton_self z)
    obtain ⟨r', hr', hsr', rfl⟩ := hz'.2 z' (Finset.mem_singleton_self z')
    rw [hP r hr, hP r' hr'] at he
    have := hc'.injOn (hdiff r hr hsr) (hdiff r' hr' hsr') he
    rw [← Finset.union_sdiff_of_subset hsr.subset, this,
      Finset.union_sdiff_of_subset hsr'.subset]
  have himg : (derived (T.link s) c' hc').faces =
      Finset.image P '' (upperLink T c hc s).faces := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨D, hD, hne, rfl⟩
      refine ⟨(D.image (s ∪ ·)).image c, mem_upperLink.2 ⟨D.image (s ∪ ·), ⟨?_, ?_⟩,
        hne.image _, ?_, rfl⟩, ?_⟩
      · simp only [Finset.forall_mem_image]
        exact fun u hu ↦ (hD.1 u hu).2.2
      · simp only [Finset.forall_mem_image]
        exact fun u hu w hw ↦ (hD.2 u hu w hw).imp Finset.union_subset_union_right
          Finset.union_subset_union_right
      · simp only [Finset.forall_mem_image]
        intro u hu
        refine Finset.subset_union_left.ssubset_of_ne fun h ↦ ?_
        have hus : u ⊆ s := h.symm ▸ Finset.subset_union_right
        obtain ⟨z, hz⟩ := (T.link s).nonempty_of_mem_faces (hD.1 u hu)
        exact Finset.disjoint_left.1 (hD.1 u hu).2.1 (hus hz) hz
      · rw [Finset.image_image, Finset.image_image]
        refine Finset.image_congr fun u hu ↦ ?_
        show P (c (s ∪ u)) = c' u
        rw [hP _ (hD.1 u hu).2.2, Finset.union_sdiff_cancel_left (hD.1 u hu).2.1]
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨C, hC, hne, h, rfl⟩ := mem_upperLink.1 hx
      refine ⟨C.image (· \ s), ⟨?_, ?_⟩, hne.image _, ?_⟩
      · simp only [Finset.forall_mem_image]
        exact fun r hr ↦ hdiff r (hC.1 r hr) (h r hr)
      · simp only [Finset.forall_mem_image]
        exact fun r hr w hw ↦ (hC.2 r hr w hw).imp
          (Finset.sdiff_subset_sdiff · subset_rfl) (Finset.sdiff_subset_sdiff · subset_rfl)
      · rw [Finset.image_image, Finset.image_image]
        exact Finset.image_congr fun r hr ↦ (hP r (hC.1 r hr)).symm
  have h := isPiecewiseAffineBijOn_vertexMap (finite_upperLink hT) hinj himg
  rw [(isSubdivision_derived hc').space_eq] at h
  exact ⟨_, h⟩

end HandleCalculus
