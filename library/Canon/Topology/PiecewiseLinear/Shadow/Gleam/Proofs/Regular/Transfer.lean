/-
Star complements under subdivision and bijection.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.ClassNames
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Regular.Boundary
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.StarComplex

/-!
# Star complements under subdivision and bijection

The neighbourhood of all vertices but one does not change, up to a bijection of the space, when
the complex is subdivided, and a bijection affine on the faces carries it to the corresponding
one.  In a connected space any two vertices are joined by edges.

## Main results

* `HandleCalculus.exists_bijOn_compl_subdivision`: subdivisions.
* `HandleCalculus.exists_bijOn_derivedNhd_vertices`, `HandleCalculus.exists_bijOn_compl_image`:
  bijections.
* `HandleCalculus.reflTransGen_edge`: connectedness.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Canon Canon.Ends Topology

namespace HandleCalculus

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [DecidableEq F]
  {T T₁ : SimplicialComplex ℝ E} {c c₁ : Finset E → E} {v : E}

omit [DecidableEq E] in
/-- A function affine on the faces is affine on those of a subdivision. -/
theorem vertexMap_subdivision (hsub : IsSubdivision T₁ T) (P : E → ℝ) {y : E}
    (hy : y ∈ T₁.space) : vertexMap T₁ (vertexMap T P) y = vertexMap T P y := by
  obtain ⟨u, hu, hyu⟩ := mem_space_iff.1 hy
  obtain ⟨t, ht, hut⟩ := hsub.exists_face u hu
  obtain ⟨g, hg⟩ := exists_affine_interpolation (T.indep ht) P
  have hut' := convexHull_min hut (convex_convexHull ℝ _)
  rw [vertexMap_eq_affine ht (hut' hyu) hg,
    vertexMap_eq_affine hu hyu (g := g) fun w hw ↦ (vertexMap_eq_affine ht (hut hw) hg).symm]

/-- Up to a bijection of the space, a subdivision does not change the neighbourhood of all
vertices but one common one. -/
theorem exists_bijOn_compl_subdivision (hT : T.faces.Finite) (hT₁ : T₁.faces.Finite)
    (hsub : IsSubdivision T₁ T) (hc : IsCentreMap T c) (hc₁ : IsCentreMap T₁ c₁)
    (hv : {v} ∈ T.faces) (hv₁ : {v} ∈ T₁.faces) :
    ∃ h : E → E, IsPiecewiseAffineBijOn h (derivedNhd T₁ c₁ {v}ᶜ) (derivedNhd T c {v}ᶜ) := by
  classical
  let S : Finset E := hT₁.toFinset.biUnion id
  -- a level above the values at the other vertices
  let θ : ℝ := (insert (0 : ℝ) ((S.erase v).image (bary T v))).max' (Finset.insert_nonempty _ _)
  let θ' : ℝ := (θ + 1) / 2
  have hθ : θ < 1 := by
    refine (Finset.max'_lt_iff _ _).2 fun b hb ↦ ?_
    rcases Finset.mem_insert.1 hb with rfl | hb
    · exact one_pos
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hb
    obtain ⟨hwv, hwS⟩ := Finset.mem_erase.1 hw
    obtain ⟨u, hu, hwu⟩ := Finset.mem_biUnion.1 hwS
    have hwT : w ∈ T.space :=
      hsub.space_eq ▸ T₁.convexHull_subset_space (hT₁.mem_toFinset.1 hu) (subset_convexHull ℝ _ hwu)
    exact (bary_le_one hwT).lt_of_ne fun h ↦ hwv (eq_of_bary_eq_one hwT h)
  have h0 : 0 ≤ θ := Finset.le_max' _ _ (Finset.mem_insert_self _ _)
  let P : E → ℝ := fun w ↦ if w = v then 1 else 0
  let P₁ : E → ℝ := vertexMap T P
  have hPv : P₁ v = 1 := (vertexMap_vertex hv (Finset.mem_singleton_self v) P).trans (if_pos rfl)
  have hP₁ : ∀ w, {w} ∈ T₁.faces → w ≠ v → P₁ w < θ' := fun w hw hwv ↦ by
    have hwT : w ∈ T.space :=
      hsub.space_eq ▸ T₁.convexHull_subset_space hw (subset_convexHull ℝ _ (by simp))
    have hmem : bary T v w ∈ insert (0 : ℝ) ((S.erase v).image (bary T v)) :=
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_erase.2
        ⟨hwv, Finset.mem_biUnion.2 ⟨{w}, hT₁.mem_toFinset.2 hw, Finset.mem_singleton_self w⟩⟩))
    have := Finset.le_max' _ _ hmem
    rw [show P₁ w = bary T v w from (bary_eq_vertexMap v hwT).symm]
    show _ < (θ + 1) / 2
    linarith
  obtain ⟨d, hd, hlev, -⟩ := exists_levelCentres hc P θ'
  obtain ⟨d₁, hd₁, hlev₁, -⟩ := exists_levelCentres hc₁ P₁ θ'
  have hθ' : 0 < θ' ∧ θ' < 1 := by constructor <;> simp only [θ'] <;> linarith
  have hlow := derivedNhd_eq_sublevel hd (fun w _ ↦ by
    simp only [P]; split_ifs <;> [exact hθ'.2.ne'; exact hθ'.1.ne]) hlev
  have hlow₁ := derivedNhd_eq_sublevel hd₁ (fun w hw ↦ by
    rcases eq_or_ne w v with rfl | hne
    · rw [hPv]; exact hθ'.2.ne'
    · exact (hP₁ w hw hne).ne) hlev₁
  rw [derivedNhd_congr (V' := {v}ᶜ) fun w _ ↦ by
    simp only [mem_ofPred_eq, P, mem_compl_iff, mem_singleton_iff]
    split_ifs with h <;> simp [h, hθ'.1, hθ'.2.le]] at hlow
  rw [derivedNhd_congr (V' := {v}ᶜ) fun w hw ↦ by
    simp only [mem_ofPred_eq, mem_compl_iff, mem_singleton_iff]
    rcases eq_or_ne w v with rfl | hne
    · simp [hPv, hθ'.2.le]
    · simp [hne, hP₁ w hw hne]] at hlow₁
  have heq : derivedNhd T₁ d₁ {v}ᶜ = derivedNhd T d {v}ᶜ := by
    rw [hlow, hlow₁, hsub.space_eq]
    ext y
    exact and_congr_right fun hy ↦ by rw [vertexMap_subdivision hsub P (hsub.space_eq.symm ▸ hy)]
  obtain ⟨h, hh, hN, -, -⟩ := exists_bijOn_centres hT₁ hc₁ hd₁
  obtain ⟨k, hk, hkN, -, -⟩ := exists_bijOn_centres hT hd hc
  have hh' : IsPiecewiseAffineBijOn h (derivedNhd T₁ c₁ {v}ᶜ) (derivedNhd T₁ d₁ {v}ᶜ) :=
    ⟨hh.isPiecewiseAffineOn.mono (derivedNhd_subset_space hc₁),
      hN {v}ᶜ ▸ (hh.bijOn.injOn.mono (derivedNhd_subset_space hc₁)).bijOn_image⟩
  have hk' : IsPiecewiseAffineBijOn k (derivedNhd T d {v}ᶜ) (derivedNhd T c {v}ᶜ) :=
    ⟨hk.isPiecewiseAffineOn.mono (derivedNhd_subset_space hd),
      hkN {v}ᶜ ▸ (hk.bijOn.injOn.mono (derivedNhd_subset_space hd)).bijOn_image⟩
  exact ⟨k ∘ h, (heq ▸ hk').comp hh'⟩

omit [FiniteDimensional ℝ F] in
/-- A bijection of the vertices of two complexes which carries faces to faces gives a bijection of
the spaces which carries derived neighbourhoods to derived neighbourhoods, and is affine on the
faces where the centres are moved affinely. -/
theorem exists_bijOn_derivedNhd_vertices {B : SimplicialComplex ℝ F} {c' : Finset F → F}
    {f : E → F} (hT : T.faces.Finite) (hc : IsCentreMap T c) (hc' : IsCentreMap B c')
    (hf : InjOn f T.vertices) (hB : B.faces = Finset.image f '' T.faces) :
    ∃ h : E → F, IsPiecewiseAffineBijOn h T.space B.space ∧
      (∀ (V : Set E) (V' : Set F), (∀ w, {w} ∈ T.faces → (w ∈ V ↔ f w ∈ V')) →
        h '' derivedNhd T c V = derivedNhd B c' V') ∧
      ∀ (g : E →ᴬ[ℝ] F), ∀ t ∈ T.faces, (∀ r ∈ T.faces, r ⊆ t → g (c r) = c' (r.image f)) →
        EqOn h g (convexHull ℝ (t : Set E)) := by
  have hvert : ∀ s ∈ T.faces, (s : Set E) ⊆ T.vertices := fun s hs w hw ↦
    T.down_closed hs (Finset.singleton_subset_iff.2 hw) (Finset.singleton_nonempty w)
  have hmono : ∀ r ∈ T.faces, ∀ s ∈ T.faces, (r ⊆ s ↔ r.image f ⊆ s.image f) := fun r hr s hs ↦
    ⟨fun h ↦ Finset.image_subset_image h, fun h w hw ↦ by
      obtain ⟨z, hz, he⟩ := Finset.mem_image.1 (h (Finset.mem_image_of_mem f hw))
      exact hf (hvert s hs hz) (hvert r hr hw) he ▸ hz⟩
  have hi : BijOn (Finset.image f) T.faces B.faces := hB ▸ InjOn.bijOn_image fun r hr s hs he ↦
    ((hmono r hr s hs).2 he.subset).antisymm ((hmono s hs r hr).2 he.symm.subset)
  obtain ⟨h, hh, -, hcell, haff⟩ := exists_bijOn_faceOrder hT hc hc' hi hmono
  have hcell' : ∀ w, {w} ∈ T.faces → h '' dualCell T c {w} = dualCell B c' {f w} := fun w hw ↦ by
    rw [hcell _ hw, Finset.image_singleton]
  refine ⟨h, hh, fun V V' hV ↦ Subset.antisymm ?_ fun y hy ↦ ?_, haff⟩
  · rw [derivedNhd, image_iUnion₂]
    refine iUnion₂_subset fun w hw ↦ ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨C, hC, ⟨r, hr⟩, hCw, -⟩ := mem_dualCell.1 hx
    have hwT := T.down_closed (hC.1 r hr) (hCw r hr) (Finset.singleton_nonempty w)
    exact mem_biUnion ((hV w hwT).1 hw) ((hcell' w hwT).subset (mem_image_of_mem h hx))
  · obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 hy
    obtain ⟨C, hC, ⟨r, hr⟩, hCz, -⟩ := mem_dualCell.1 hyz
    obtain ⟨s, hs, he⟩ := hB.subset
      (B.down_closed (hC.1 r hr) (hCz r hr) (Finset.singleton_nonempty z))
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 (he.symm ▸ Finset.mem_singleton_self z)
    have hwT := T.down_closed hs (Finset.singleton_subset_iff.2 hw) (Finset.singleton_nonempty w)
    obtain ⟨x, hx, rfl⟩ := (hcell' w hwT).superset hyz
    exact mem_image_of_mem h (mem_biUnion ((hV w hwT).2 hz) hx)

omit [FiniteDimensional ℝ F] in
/-- A bijection of the vertices of two complexes which carries faces to faces carries the
neighbourhood of all vertices but one to the corresponding one. -/
theorem exists_bijOn_compl_image {B : SimplicialComplex ℝ F} {c' : Finset F → F} {f : E → F}
    (hT : T.faces.Finite) (hc : IsCentreMap T c) (hc' : IsCentreMap B c')
    (hf : InjOn f T.vertices) (hB : B.faces = Finset.image f '' T.faces) (hv : {v} ∈ T.faces) :
    ∃ h : E → F, IsPiecewiseAffineBijOn h (derivedNhd T c {v}ᶜ) (derivedNhd B c' {f v}ᶜ) := by
  obtain ⟨h, hh, hN, -⟩ := exists_bijOn_derivedNhd_vertices hT hc hc' hf hB
  refine ⟨h, hh.isPiecewiseAffineOn.mono (derivedNhd_subset_space hc), ?_⟩
  rw [← hN {v}ᶜ {f v}ᶜ fun w hw ↦ not_congr (hf.eq_iff hw hv).symm]
  exact (hh.bijOn.injOn.mono (derivedNhd_subset_space hc)).bijOn_image

/-- In a connected space any two vertices are joined by a chain of edges. -/
theorem reflTransGen_edge (hT : T.faces.Finite) (hconn : IsPreconnected T.space) {a b : E}
    (ha : {a} ∈ T.faces) (hb : {b} ∈ T.faces) :
    Relation.ReflTransGen (fun x y ↦ x ≠ y ∧ ({x, y} : Finset E) ∈ T.faces) a b := by
  by_contra hnot
  set R := fun x y ↦ x ≠ y ∧ ({x, y} : Finset E) ∈ T.faces
  let S : Set E := {w | Relation.ReflTransGen R a w}
  obtain ⟨c, hc⟩ := GluingSpines.exists_isCentreMap T
  have hclosed : ∀ U : Set E, IsClosed (derivedNhd T c U) := fun U ↦ by
    obtain ⟨K, hK, hKs⟩ := isCompactPolyhedron_derivedNhd (c := c) (V := U) hT
    exact hKs ▸ hK.isClosed_biUnion fun s _ ↦ s.finite_toSet.isClosed_convexHull ℝ
  have hsp : ∀ w, {w} ∈ T.faces → w ∈ T.space := fun w hw ↦
    T.convexHull_subset_space hw (subset_convexHull ℝ _ (by simp))
  obtain ⟨y, -, hy, hy'⟩ := isPreconnected_closed_iff.1 hconn _ _ (hclosed S) (hclosed Sᶜ)
    (derivedNhd_union_compl hc).ge
    ⟨a, hsp a ha, (vertex_mem_derivedNhd_iff hc ha).2 .refl⟩
    ⟨b, hsp b hb, (vertex_mem_derivedNhd_iff hc hb).2 hnot⟩
  obtain ⟨v, hv, hyv⟩ := mem_iUnion₂.1 hy
  obtain ⟨w, hw, hyw⟩ := mem_iUnion₂.1 hy'
  obtain ⟨hf, -⟩ := dualCell_inter_subset hc (Finset.singleton_nonempty v) ⟨hyv, hyw⟩
  rw [← Finset.insert_eq] at hf
  exact hw (hv.tail ⟨fun h ↦ hw (h ▸ hv), hf⟩)

end HandleCalculus
