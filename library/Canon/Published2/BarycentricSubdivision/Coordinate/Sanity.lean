/-
Tests of the barycentric coordinates with respect to the first barycentric subdivision.
-/
import Canon.Lemmas.Links2.BarycentricSubdivision.Coordinate
import Canon.Lemmas.SimplicialComplex.LinearImage
import Canon.Published2.BarycentricSubdivision.Coordinate
import Canon.Published2.GeometricComplex.Barycentric.Sanity

/-!
# Tests of the barycentric coordinates in the barycentric subdivision

Every point of the polyhedron of a complex has exactly one family of coordinates with respect to
the subdivision, and no other point has one.  The coordinate at the barycentre of a face is the
number of vertices of the face times the amount by which the least coordinate on the face exceeds
the greatest one off the face.  The subdivision is also a geometric complex, whose vertices are the
barycentres of the faces, and the coordinates are the barycentric coordinates with respect to it.
-/

namespace Published2.BarycentricSubdivision.CoordinateSanity

open DefectTQFT

variable {V : Type*} {K : PreAbstractSimplicialComplex V} {x : V →₀ ℝ} {c : Finset V →₀ ℝ}

/-- The coordinates of a point from its coordinates in the subdivision. -/
theorem apply_eq [DecidableEq V] (h : IsCoordinates K x c) (v : V) :
    x v = ∑ s ∈ c.support with v ∈ s, c s / s.card :=
  h.apply_eq v

/-- The coordinates of a point are nonnegative. -/
theorem apply_nonneg (h : IsCoordinates K x c) (v : V) : 0 ≤ x v :=
  h.apply_nonneg v

/-- The weight of a face is the number of its vertices times the amount by which the least
coordinate of the point on the face exceeds the greatest one off the face, or zero. -/
theorem weight_eq (h : IsCoordinates K x c) {s : Finset V} (hs : s.Nonempty) :
    c s = s.card * max 0 ((⨅ v : s, x v) - ⨆ w : {w // w ∉ s}, x w) :=
  h.weight_eq hs

/-- The empty set is not a corner of a simplex of the subdivision. -/
theorem weight_empty (h : IsCoordinates K x c) : c ∅ = 0 :=
  h.weight_empty

/-- A point has at most one family of coordinates, which does not depend on the complex. -/
theorem unique {L : PreAbstractSimplicialComplex V} {c' : Finset V →₀ ℝ} (h : IsCoordinates K x c)
    (h' : IsCoordinates L x c') : c = c' :=
  h.unique h'

/-- The barycentric coordinate at a face is the weight of the face in the family of coordinates. -/
theorem coordinate_eq (h : IsCoordinates K x c) (s : Finset V) : coordinate K x s = c s :=
  h.coordinate_eq s

/-- The points that have coordinates with respect to the subdivision of a complex are those of the
polyhedron of the complex. -/
theorem exists_isCoordinates_iff [DecidableEq V] :
    (∃ c, IsCoordinates K x c) ↔ x ∈ K.realization.space :=
  BarycentricSubdivision.exists_isCoordinates_iff

/-- The barycentric coordinates of a point of the polyhedron are coordinates in the sense of
`IsCoordinates`: they are carried by a chain of faces and give back the point. -/
theorem exists_eq_coordinate [DecidableEq V] (hx : x ∈ K.realization.space) :
    ∃ c, IsCoordinates K x c ∧ ∀ s, coordinate K x s = c s := by
  obtain ⟨c, h⟩ := exists_isCoordinates_iff.2 hx
  exact ⟨c, h, coordinate_eq h⟩

/-- The barycentric coordinate at a face in terms of the coordinates of the point in `K`. -/
theorem coordinate_eq_iInf_sub_iSup [DecidableEq V] (hx : x ∈ K.realization.space) {s : Finset V}
    (hs : s.Nonempty) :
    coordinate K x s = s.card * max 0 ((⨅ v : s, x v) - ⨆ w : {w // w ∉ s}, x w) :=
  BarycentricSubdivision.coordinate_eq_iInf_sub_iSup hx hs

/-- Off the polyhedron the value is zero. -/
theorem coordinate_of_notMem [DecidableEq V] (hx : x ∉ K.realization.space) (s : Finset V) :
    coordinate K x s = 0 :=
  BarycentricSubdivision.coordinate_of_notMem hx s

/-! ### The subdivision as a geometric complex -/

/-- The barycentre of the face `s` as a point of the polyhedron. -/
noncomputable def barycentre (s : Finset V) : V →₀ ℝ :=
  s.centroid ℝ fun v => Finsupp.single v (1 : ℝ)

/-- Different faces have different barycentres. -/
theorem injOn_barycentre : Set.InjOn (barycentre (V := V)) {s | s.Nonempty} := by
  classical
  intro s hs t ht h
  have key {r : Finset V} (hr : r.Nonempty) (v : V) : barycentre r v ≠ 0 ↔ v ∈ r := by
    have : (r.card : ℝ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast hr.card_pos.ne')
    rw [barycentre, centroid_single_apply hr]
    split_ifs with hv <;> simp [hv, this]
  ext v
  rw [← key hs, ← key ht, h]

open Classical Geometry.SimplicialComplex in
/-- The first barycentric subdivision is a geometric complex `L`, whose simplices have the
barycentres of the faces in a chain as vertices, and the coordinates of a point are its barycentric
coordinates with respect to `L`, the weight of a face being the coordinate at its barycentre. -/
theorem exists_isBarycentric_iff (K : PreAbstractSimplicialComplex V) :
    ∃ L : Geometry.SimplicialComplex ℝ (V →₀ ℝ),
      (∀ t, t ∈ L.faces ↔ ∃ d ∈ (barycentricSubdivision K).faces, d.image barycentre = t) ∧
      ∀ x t, GeometricComplex.IsBarycentric L x t ↔
        ∃ c, IsCoordinates K x c ∧ c.mapDomain barycentre = t := by
  let Φ : (Finset V →₀ ℝ) →ₗ[ℝ] V →₀ ℝ := Finsupp.linearCombination ℝ barycentre
  let S := onFinsupp (𝕜 := ℝ) (barycentricSubdivision K)
  have hS (c : Finset V →₀ ℝ) : c ∈ S.space ↔ IsCoordinates K (Φ c) c := by
    rw [mem_space_onFinsupp_iff_support,
      coordSum_eq_sum fun s hs => Finsupp.notMem_support_iff.1 hs]
    exact ⟨fun h => ⟨h.2.2, h.1, h.2.1, (Finsupp.linearCombination_apply ℝ c).symm⟩,
      fun h => ⟨h.nonneg, h.sum_eq_one, h.support_mem⟩⟩
  have hΦ : Set.InjOn Φ S.space := fun c hc c' hc' h =>
    ((hS c).1 hc).unique (h ▸ (hS c').1 hc')
  have hL (t : Finset (V →₀ ℝ)) : t ∈ (S.imageOfInjOn Φ hΦ).faces ↔
      ∃ d ∈ (barycentricSubdivision K).faces, d.image barycentre = t := by
    have e (d : Finset (Finset V)) :
        (d.image fun s => Finsupp.single s (1 : ℝ)).image Φ = d.image barycentre := by
      rw [Finset.image_image]
      exact Finset.image_congr fun s _ => by simp [Φ]
    rw [mem_faces_imageOfInjOn]
    constructor
    · rintro ⟨_, ⟨d, hd, rfl⟩, rfl⟩
      exact ⟨d, hd, (e d).symm⟩
    · rintro ⟨d, hd, rfl⟩
      exact ⟨_, ⟨d, hd, rfl⟩, e d⟩
  have key {x : V →₀ ℝ} {c : Finset V →₀ ℝ} (h : IsCoordinates K x c) :
      GeometricComplex.IsBarycentric (S.imageOfInjOn Φ hΦ) x (c.mapDomain barycentre) := by
    have hinj : Set.InjOn barycentre (c.support : Set (Finset V)) :=
      injOn_barycentre.mono fun s hs => (K.isRelLowerSet_faces (h.support_mem.2.1 s hs)).1
    have hsupp := Finsupp.mapDomain_support_of_injOn c hinj
    have happ {s : Finset V} (hs : s ∈ c.support) : c.mapDomain barycentre (barycentre s) = c s :=
      Finsupp.mapDomain_apply' _ c subset_rfl hinj hs
    refine ⟨(hL _).2 ⟨_, h.support_mem, hsupp.symm⟩, fun v => ?_, ?_, ?_⟩
    · by_cases hv : v ∈ (c.mapDomain barycentre).support
      · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 (hsupp ▸ hv)
        exact (happ hs).symm ▸ h.nonneg s
      · exact (Finsupp.notMem_support_iff.1 hv).ge
    · rw [hsupp, Finset.sum_image hinj, ← h.sum_eq_one]
      exact Finset.sum_congr rfl fun s hs => happ hs
    · rw [hsupp, Finset.sum_image hinj, ← h.sum_smul_centroid]
      exact Finset.sum_congr rfl fun s hs => by rw [happ hs]; rfl
  refine ⟨S.imageOfInjOn Φ hΦ, hL, fun x t => ⟨fun ht => ?_, ?_⟩⟩
  · obtain ⟨c, hc, rfl⟩ := (space_imageOfInjOn S Φ hΦ).subset
      (GeometricComplex.BarycentricSanity.exists_isBarycentric_iff.1 ⟨t, ht⟩)
    exact ⟨c, (hS c).1 hc, GeometricComplex.BarycentricSanity.unique (key ((hS c).1 hc)) ht⟩
  · rintro ⟨c, hc, rfl⟩
    exact key hc

/-! ### Examples -/

/-- The barycentre of a face is a vertex of the subdivision: its coordinate is one at the face. -/
theorem isCoordinates_centroid {s : Finset V} (hs : s ∈ K.faces) :
    IsCoordinates K (s.centroid ℝ fun v => Finsupp.single v (1 : ℝ)) (Finsupp.single s 1) := by
  have hsupp : (Finsupp.single s (1 : ℝ)).support = {s} := Finsupp.support_single _ one_ne_zero
  refine ⟨?_, fun t => ?_, ?_, ?_⟩
  · rw [hsupp]
    exact ⟨Finset.singleton_nonempty s, by simpa using hs, by simp⟩
  · classical
    rw [Finsupp.single_apply]
    split_ifs <;> norm_num
  · rw [hsupp, Finset.sum_singleton, Finsupp.single_eq_same]
  · rw [hsupp, Finset.sum_singleton, Finsupp.single_eq_same, one_smul]

/-- A vertex of the complex stays a vertex of the subdivision. -/
theorem coordinate_vertex {v : V} (hv : {v} ∈ K.faces) :
    coordinate K (Finsupp.single v 1) {v} = 1 := by
  have h := isCoordinates_centroid hv
  rw [Finset.centroid_singleton] at h
  rw [h.coordinate_eq, Finsupp.single_eq_same]

/-- The point that divides an edge in the ratio one to three is the midpoint between the end `a`
and the barycentre of the edge. -/
theorem isCoordinates_edge [DecidableEq V] {a b : V} (hab : a ≠ b) (hK : {a, b} ∈ K.faces) :
    IsCoordinates K (Finsupp.single a (3 / 4) + Finsupp.single b (1 / 4))
      (Finsupp.single {a} (1 / 2) + Finsupp.single {a, b} (1 / 2)) := by
  have hne : ({a} : Finset V) ≠ {a, b} := fun h => hab (by
    have : b ∈ ({a} : Finset V) := h ▸ by simp
    exact (Finset.mem_singleton.1 this).symm)
  have hd : Disjoint (Finsupp.single ({a} : Finset V) (1 / 2 : ℝ)).support
      (Finsupp.single ({a, b} : Finset V) (1 / 2 : ℝ)).support := by
    rw [Finsupp.support_single _ (by norm_num), Finsupp.support_single _ (by norm_num)]
    exact Finset.disjoint_singleton.2 hne
  have hsupp : (Finsupp.single ({a} : Finset V) (1 / 2 : ℝ) +
      Finsupp.single ({a, b} : Finset V) (1 / 2 : ℝ)).support = {{a}, {a, b}} := by
    rw [Finsupp.support_add_eq hd, Finsupp.support_single _ (by norm_num),
      Finsupp.support_single _ (by norm_num)]
    rfl
  refine ⟨?_, fun t => ?_, ?_, ?_⟩
  · rw [hsupp]
    refine ⟨by simp, fun s hs => ?_, fun s hs t ht _ => ?_⟩
    · rcases Finset.mem_insert.1 hs with rfl | hs
      · exact (K.isRelLowerSet_faces hK).2 (by simp) (by simp)
      · rwa [Finset.mem_singleton.1 hs]
    · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hs ht
      rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> simp
  · rw [Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
    split_ifs <;> norm_num
  · rw [hsupp, Finset.sum_pair hne]
    simp [hne, hne.symm]
    norm_num
  · rw [hsupp, Finset.sum_pair hne]
    ext v
    simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul,
      centroid_single_apply (Finset.singleton_nonempty a),
      centroid_single_apply (Finset.insert_nonempty a {b}),
      Finset.mem_singleton, Finset.mem_insert, Finset.card_singleton, Finset.card_pair hab,
      if_true, if_neg hne, if_neg hne.symm]
    by_cases hva : v = a
    · subst hva
      simp [hab.symm]
      norm_num
    · by_cases hvb : v = b
      · subst hvb
        simp [hab, hva]
        norm_num
      · simp [hva, hvb, Ne.symm hva, Ne.symm hvb]

/-- The two ends of an edge are not joined in the subdivision: the coordinates of a point inside
the edge with respect to `K` are not coordinates with respect to the subdivision. -/
theorem not_isCoordinates_ends [DecidableEq V] {a b : V} (hab : a ≠ b) :
    ¬IsCoordinates K (Finsupp.single a (3 / 4) + Finsupp.single b (1 / 4))
      (Finsupp.single {a} (3 / 4) + Finsupp.single {b} (1 / 4)) := by
  intro h
  have hne : ({a} : Finset V) ≠ {b} := fun h' => hab (Finset.singleton_injective h')
  have ha : ({a} : Finset V) ∈ (Finsupp.single ({a} : Finset V) (3 / 4 : ℝ) +
      Finsupp.single {b} (1 / 4)).support := by
    rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne hne]
    norm_num
  have hb : ({b} : Finset V) ∈ (Finsupp.single ({a} : Finset V) (3 / 4 : ℝ) +
      Finsupp.single {b} (1 / 4)).support := by
    rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne hne.symm]
    norm_num
  rcases h.support_mem.2.2 ha hb hne with h' | h'
  · exact hab (Finset.mem_singleton.1 (h' (Finset.mem_singleton_self a)))
  · exact hab (Finset.mem_singleton.1 (h' (Finset.mem_singleton_self b))).symm

end Published2.BarycentricSubdivision.CoordinateSanity
