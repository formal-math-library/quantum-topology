/-
Piecewise affine homeomorphisms of listed complexes as encoded ones.
-/
import Canon.Manifold3.Hierarchy.Proofs.HomeoComplete.RationalMotion
import Canon.Surface.ConjugacyProblem.Proofs.Encoded.ListComplex
import Canon.Surface.ExtendedMappingClassGroup
import Canon.Topology.ThreeManifold.Moise.Proofs.PLHomeomorphism

/-!
# Rational positions for a piecewise affine homeomorphism

A piecewise affine homeomorphism of the space of a listed complex is affine on the simplices of a
subdivision whose images make a second one.  Moving the vertices of both to rational points by
motions that are isotopic to the identity gives an isotopic homeomorphism that has an encoding.

## Main results

* `NormalSurfaces.Conjugacy.exists_isEncodingOf_of_isPiecewiseAffineOn`.
-/

open Set Homeomorph Manifold3 AbstractSimplicialComplex PLEncoding Canon
open NormalSurfaces.Haken (memberFace exists_rationalMotion exists_image_face_iff)

namespace NormalSurfaces.Conjugacy

variable {c : ℕ × List (List ℕ)}

/-- A motion along whose straight segments the space goes onto itself one to one gives a
homeomorphism isotopic to the identity. -/
private theorem exists_isotopicThrough_of_motion
    {G : (Fin (c.1 + 1) → ℝ) → Fin (c.1 + 1) → ℝ} (hG : Continuous G)
    (h : ∀ u ∈ Icc (0 : ℝ) 1,
      BijOn (fun x => x + u • (G x - x)) (tetrahedraSpace c) (tetrahedraSpace c)) :
    ∃ k : tetrahedraSpace c ≃ₜ tetrahedraSpace c,
      IsotopicThrough ⊤ k 1 ∧ ∀ x, (k x : Fin (c.1 + 1) → ℝ) = G x := by
  have : CompactSpace (tetrahedraSpace c) := isCompact_iff_compactSpace.1 (space_listComplex c ▸
    (finite_faces_listComplex c).isCompact_biUnion fun s _ =>
      s.finite_toSet.isCompact_convexHull ℝ)
  let k : unitInterval → tetrahedraSpace c ≃ₜ tetrahedraSpace c := fun u =>
    Continuous.homeoOfEquivCompactToT2 (f := (h u u.2).equiv)
      (Continuous.subtype_mk (by fun_prop) _)
  have hk : ∀ (u : unitInterval) x,
      (k u x : Fin (c.1 + 1) → ℝ) = (x : Fin (c.1 + 1) → ℝ) + (u : ℝ) • (G x - x) :=
    fun _ _ => rfl
  refine ⟨k 1, (isotopicThrough_iff.2 ⟨⟨fun p => k p.1 p.2, ?_⟩, fun x => ?_, fun _ => rfl,
    fun u => ⟨k u, Subgroup.mem_top _, fun _ => rfl⟩⟩).symm, fun x => by simp [hk]⟩
  · refine continuous_induced_rng.2 ?_
    simp only [Function.comp_def, hk]
    fun_prop
  · exact Subtype.ext (by simp [hk])

/-- A piecewise affine map of a listed space into itself is affine on the simplices of a finite
subdivision that lie, with the images of their vertices, in the members. -/
private theorem exists_subdivision_into_members
    {t : (Fin (c.1 + 1) → ℝ) → Fin (c.1 + 1) → ℝ}
    (ht : IsPiecewiseAffineOn t (tetrahedraSpace c))
    (hmaps : MapsTo t (tetrahedraSpace c) (tetrahedraSpace c)) :
    ∃ K : Geometry.SimplicialComplex ℝ (Fin (c.1 + 1) → ℝ), K.space = tetrahedraSpace c ∧
      K.faces.Finite ∧ ∀ s ∈ K.faces, ∃ g : (Fin (c.1 + 1) → ℝ) →ᴬ[ℝ] (Fin (c.1 + 1) → ℝ),
        EqOn t g (convexHull ℝ (s : Set _)) ∧
        (∃ l ∈ c.2, (s : Set _) ⊆ closedFace (memberFace c l)) ∧
        ∃ l ∈ c.2, ∀ v ∈ s, t v ∈ closedFace (memberFace c l) := by
  have hface : ∀ s ∈ (listComplex c).faces,
      ∃ l ∈ c.2, convexHull ℝ (s : Set _) ⊆ closedFace (memberFace c l) := by
    intro s hs
    obtain ⟨u, rfl⟩ := exists_map_eq_of_mem_faces c hs
    obtain ⟨-, l, hl, hul⟩ := (mem_faces_listComplex c).1 hs
    refine ⟨l, hl, convexHull_min ?_ (convex_closedFace _)⟩
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hx)
    exact single_mem_closedFace (by simp [memberFace, hul i hi])
  have hK₀ := finite_faces_listComplex c
  obtain ⟨K, -, ⟨hspace, href, hfin⟩, hlin⟩ :=
    Geometry.SimplicialComplex.exists_subdivision_linear_into_faces (K := listComplex c)
      (L := listComplex c) (τ := t) (fun _ _ => hK₀.subset (sep_subset _ _)) hK₀.countable
      (by rwa [space_listComplex])
      (fun s hs => ht.mono (space_listComplex c ▸ (listComplex c).convexHull_subset_space hs))
      fun _ _ => hK₀.subset (sep_subset _ _)
  rw [space_listComplex] at hspace
  refine ⟨K, hspace, (hK₀.biUnion hfin).subset fun s hs =>
    let ⟨q, hq, hsq⟩ := href s hs
    mem_biUnion hq ⟨hs, hsq⟩, fun s hs => ?_⟩
  obtain ⟨q, hq, g, hg, himg⟩ := hlin s hs
  obtain ⟨r, hr, hsr⟩ := href s hs
  obtain ⟨m, hm, hrm⟩ := hface r hr
  obtain ⟨l, hl, hql⟩ := hface q hq
  exact ⟨g, hg, ⟨m, hm, (subset_convexHull ℝ _).trans (hsr.trans hrm)⟩, l, hl,
    fun v hv => hql (himg (mem_image_of_mem t (subset_convexHull ℝ _ hv)))⟩

/-- A finite complex has a numbering of its vertices with lists for its faces. -/
private theorem exists_faceLists {E : Type*} [AddCommGroup E] [Module ℝ E]
    {K : Geometry.SimplicialComplex ℝ E} (hK : K.faces.Finite) :
    ∃ (vs : List E) (L : List (List ℕ)), vs.Nodup ∧ (∀ v ∈ vs, ∃ s ∈ K.faces, v ∈ s) ∧
      (∀ l ∈ L, ∀ j ∈ l, j < vs.length) ∧
      (∀ l ∈ L, ∃ s ∈ K.faces, (fun j => vs.getD j 0) '' {j | j ∈ l} = (s : Set E)) ∧
      ∀ s, s ∈ K.faces ↔ s.Nonempty ∧ ∃ l ∈ L,
        (s : Set E) ⊆ (fun j => vs.getD j 0) '' {j | j ∈ l} := by
  classical
  set vs := (hK.toFinset.biUnion id).toList
  let idx : Finset E → List ℕ := fun s =>
    (List.range vs.length).filter fun j => decide (vs.getD j 0 ∈ s)
  have hidx : ∀ s ∈ K.faces, (fun j => vs.getD j 0) '' {j | j ∈ idx s} = (s : Set E) := by
    refine fun s hs => Subset.antisymm ?_ fun v hv => ?_
    · rintro _ ⟨j, hj, rfl⟩
      exact of_decide_eq_true (p := vs.getD j 0 ∈ s) (List.mem_filter.1 hj).2
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (Finset.mem_toList.2
        (Finset.mem_biUnion.2 ⟨s, hK.mem_toFinset.2 hs, hv⟩) : v ∈ vs)
      refine ⟨j, List.mem_filter.2 ⟨List.mem_range.2 hj, ?_⟩, List.getD_eq_getElem vs 0 hj⟩
      rw [List.getD_eq_getElem vs 0 hj]
      exact decide_eq_true hv
  have hlist : ∀ l ∈ hK.toFinset.toList.map idx, ∃ s ∈ K.faces,
      (fun j => vs.getD j 0) '' {j | j ∈ l} = (s : Set E) := by
    intro l hl
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hl
    have hs' := hK.mem_toFinset.1 (Finset.mem_toList.1 hs)
    exact ⟨s, hs', hidx s hs'⟩
  refine ⟨vs, hK.toFinset.toList.map idx, Finset.nodup_toList _, fun v hv => ?_,
    fun l hl j hj => ?_, hlist, fun s => ⟨fun hs => ?_, fun ⟨hne, l, hl, hsl⟩ => ?_⟩⟩
  · obtain ⟨s, hs, hvs⟩ := Finset.mem_biUnion.1 (Finset.mem_toList.1 hv)
    exact ⟨s, hK.mem_toFinset.1 hs, hvs⟩
  · obtain ⟨s, -, rfl⟩ := List.mem_map.1 hl
    exact List.mem_range.1 (List.mem_filter.1 hj).1
  · exact ⟨K.nonempty_of_mem_faces hs, idx s,
      List.mem_map.2 ⟨s, Finset.mem_toList.2 (hK.mem_toFinset.2 hs), rfl⟩, (hidx s hs).superset⟩
  · obtain ⟨u, hu, h⟩ := hlist l hl
    exact K.down_closed hu (Finset.coe_subset.1 (h ▸ hsl)) hne

/-- **A piecewise affine homeomorphism of a listed complex is isotopic to an encoded one.** -/
theorem exists_isEncodingOf_of_isPiecewiseAffineOn
    {f : tetrahedraSpace c ≃ₜ tetrahedraSpace c}
    {t : (Fin (c.1 + 1) → ℝ) → Fin (c.1 + 1) → ℝ}
    (ht : IsPiecewiseAffineOn t (tetrahedraSpace c))
    (htf : ∀ x : tetrahedraSpace c, t x = f x) :
    ∃ e g, IsEncodingOf c e g ∧ MappingClassGroup.mk g = MappingClassGroup.mk f := by
  classical
  have hinj : InjOn t (tetrahedraSpace c) := fun x hx y hy hxy => congrArg Subtype.val
    (f.injective (Subtype.ext (by rwa [← htf, ← htf]) :
      f ⟨x, hx⟩ = f ⟨y, hy⟩))
  have hrange : t '' tetrahedraSpace c = tetrahedraSpace c := by
    ext y
    refine ⟨?_, fun hy => ⟨f.symm ⟨y, hy⟩, (f.symm ⟨y, hy⟩).2, by simp [htf]⟩⟩
    rintro ⟨x, hx, rfl⟩
    rw [htf ⟨x, hx⟩]
    exact (f _).2
  obtain ⟨K, hspace, hK, hprops⟩ := exists_subdivision_into_members ht
    (mapsTo_iff_image_subset.2 hrange.subset)
  have hhull : ∀ s ∈ K.faces, convexHull ℝ (s : Set _) ⊆ tetrahedraSpace c := fun s hs =>
    hspace ▸ K.convexHull_subset_space hs
  choose! g hg hsrc htgt using hprops
  obtain ⟨K', hK'faces, hK', hK'space⟩ := exists_imageComplex hK (fun s hs => ⟨g s, hg s hs⟩)
    (fun s hs => hinj.mono (hhull s hs)) fun s hs u hu x hx y hy hxy =>
      ⟨u, hu, rfl, hinj (hhull s hs hx) (hhull u hu hy) hxy ▸ hy⟩
  rw [hspace, hrange] at hK'space
  -- the common lists
  obtain ⟨vs, L, hnd, hvmem, hlt, hlist, hL⟩ := exists_faceLists hK
  have hvs : ∀ v ∈ vs, v ∈ tetrahedraSpace c := fun v hv => by
    obtain ⟨s, hs, hvs⟩ := hvmem v hv
    exact hhull s hs (subset_convexHull ℝ _ hvs)
  have hget : ∀ l ∈ L, ∀ j ∈ l, (vs.map t).getD j 0 = t (vs.getD j 0) := fun l hl j hj => by
    simp [hlt l hl j hj]
  have hL' : ∀ s, s ∈ K'.faces ↔ s.Nonempty ∧ ∃ l ∈ L,
      (s : Set _) ⊆ (fun j => (vs.map t).getD j 0) '' {j | j ∈ l} := by
    intro s
    rw [hK'faces]
    exact exists_image_face_iff hL hget s
  obtain ⟨P, G, hP, hG, hGm, hGv, hGa, -⟩ :=
    exists_rationalMotion hK hspace hsrc hnd hlt hL
  obtain ⟨Q, H, hQ, hH, hHm, hHv, hHa, -⟩ :=
    exists_rationalMotion (vs := vs.map t) hK' hK'space
      (by
        rw [hK'faces]
        rintro _ ⟨u, hu, rfl⟩
        obtain ⟨l, hl, h⟩ := htgt u hu
        exact ⟨l, hl, by simpa [Set.subset_def] using h⟩)
      (hnd.map_on fun x hx y hy => hinj (hvs x hx) (hvs y hy))
      (by simpa using hlt) hL'
  obtain ⟨G', hG'iso, hG'eq⟩ := exists_isotopicThrough_of_motion hG hGm
  obtain ⟨H', hH'iso, hH'eq⟩ := exists_isotopicThrough_of_motion hH hHm
  refine ⟨(P, Q, L), H' * f * G'⁻¹, ⟨hP, hQ, fun l hl w hw hw1 x hx => ?_⟩, ?_⟩
  · obtain ⟨s, hs, hls⟩ := hlist l hl
    have hmem : ∀ j ∈ l.toFinset, vs.getD j 0 ∈ convexHull ℝ (s : Set _) := fun j hj =>
      subset_convexHull ℝ _ (hls.subset ⟨j, List.mem_toFinset.1 hj, rfl⟩)
    have hy : ∑ j ∈ l.toFinset, w j • vs.getD j 0 ∈ convexHull ℝ (s : Set _) :=
      (convex_convexHull ℝ _).sum_mem (fun j _ => hw j) hw1 hmem
    set y : tetrahedraSpace c := ⟨_, hhull s hs hy⟩
    obtain ⟨a, ha⟩ := hGa s hs
    have hxy : G' y = x := Subtype.ext <| by
      rw [hG'eq, hx, show G y = _ from ha hy, affine_map_finsetSum a l.toFinset hw1 _]
      exact Finset.sum_congr rfl fun j hj => by
        rw [hGv l hl j (List.mem_toFinset.1 hj), ha (hmem j hj)]
    have hfy : (f y : (Fin (c.1 + 1) → ℝ)) = ∑ j ∈ l.toFinset, w j • t (vs.getD j 0) := by
      rw [← htf, show t y = _ from hg s hs hy, affine_map_finsetSum (g s) l.toFinset hw1 _]
      exact Finset.sum_congr rfl fun j hj => by rw [hg s hs (hmem j hj)]
    have hs' : s.image t ∈ K'.faces := hK'faces ▸ mem_image_of_mem _ hs
    obtain ⟨b, hb⟩ := hHa _ hs'
    have hmem' : ∀ j ∈ l.toFinset,
        t (vs.getD j 0) ∈ convexHull ℝ (↑(s.image t) : Set _) := fun j hj => by
      refine subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem t ?_))
      exact hls.subset ⟨j, List.mem_toFinset.1 hj, rfl⟩
    show ((H' (f (G'.symm x)) : tetrahedraSpace c) : (Fin (c.1 + 1) → ℝ)) = _
    rw [← hxy, G'.symm_apply_apply, hH'eq, hfy,
      show H _ = _ from hb ((convex_convexHull ℝ _).sum_mem (fun j _ => hw j) hw1 hmem'),
      affine_map_finsetSum b l.toFinset hw1 _]
    exact Finset.sum_congr rfl fun j hj => by
      rw [hHv l hl j (List.mem_toFinset.1 hj), hget l hl j (List.mem_toFinset.1 hj),
        hb (hmem' j hj)]
  · refine mk_eq_mk_iff_isotopicThrough.2 ?_
    simpa using (hH'iso.mul (IsotopicThrough.refl (Subgroup.mem_top f))).mul hG'iso.inv

end NormalSurfaces.Conjugacy
