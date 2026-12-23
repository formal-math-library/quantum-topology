import Canon.Lemmas.Links3.Triangulation.StellarHomeomorph
import Canon.Published3.Triangulation.StellarSubdivision

/-!
# Tests of the stellar subdivision

The homeomorphism is linear, fixes the old vertices and sends the new one to the barycentre. The
simplices that do not contain `s` stay as they are, and every new simplex lies in an old one. It is
the canonical homeomorphism of the subdivision.
-/

namespace Published3.StellarSubdivisionSanity

open Finset

section Complex

variable {n : ℕ} {K : AbstractSimplicialComplex (Fin n)} {s : Finset (Fin n)} (hs : s ∈ K.faces)
  (h : 1 < s.card)

/-- The homeomorphism fixes the vertices of `K`. -/
theorem stellarHomeomorph_vertex (i : Fin n) (y : (stellarComplex K s hs h).stdRealization)
    (hy : y.1 = Pi.single i.castSucc 1) : (stellarHomeomorph K s hs h y).1 = Pi.single i 1 := by
  funext j
  change y.1 j.castSucc + (if j ∈ s then y.1 (Fin.last n) / s.card else 0) = _
  rw [hy, Pi.single_eq_of_ne (Fin.castSucc_ne_last i).symm, zero_div, ite_self, add_zero]
  simp [Pi.single_apply]

/-- The homeomorphism sends the new vertex to the barycentre of `s`. -/
theorem stellarHomeomorph_last (y : (stellarComplex K s hs h).stdRealization)
    (hy : y.1 = Pi.single (Fin.last n) 1) :
    (stellarHomeomorph K s hs h y).1 = fun i => if i ∈ s then (s.card : ℝ)⁻¹ else 0 := by
  funext j
  change y.1 j.castSucc + (if j ∈ s then y.1 (Fin.last n) / s.card else 0) = _
  rw [hy, Pi.single_eq_same, Pi.single_eq_of_ne (Fin.castSucc_ne_last j), zero_add, one_div]

/-- The homeomorphism is linear, so that these values determine it. -/
theorem stellarHomeomorph_linear : ∃ L : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin n → ℝ),
    ∀ y, (stellarHomeomorph K s hs h y).1 = L y.1 := by
  refine ⟨LinearMap.pi fun i => LinearMap.proj i.castSucc + (if i ∈ s then (s.card : ℝ)⁻¹ else 0) •
    LinearMap.proj (Fin.last n), fun y => funext fun i => ?_⟩
  change y.1 i.castSucc + (if i ∈ s then y.1 (Fin.last n) / s.card else 0) =
    y.1 i.castSucc + (if i ∈ s then (s.card : ℝ)⁻¹ else 0) * y.1 (Fin.last n)
  split_ifs <;> ring

end Complex

section Triangulation

variable {X : Type*} [TopologicalSpace X] {T : TriangulationB X} {s : Finset (Fin T.numVertices)}
  (hs : s ∈ T.faces) (h : 1 < s.card)

/-- There is one new vertex. -/
theorem numVertices_stellarTriangulation :
    (stellarTriangulation T s hs h).numVertices = T.numVertices + 1 :=
  rfl

/-- Every simplex of the subdivision lies in a simplex of the triangulation. -/
theorem exists_simplex_subset {t : Finset (Fin (T.numVertices + 1))}
    (ht : t ∈ (stellarTriangulation T s hs h).faces) :
    ∃ u ∈ T.faces, (stellarTriangulation T s hs h).simplex t ⊆ T.simplex u := by
  obtain ⟨u, hu, hy⟩ := AbstractSimplicialComplex.exists_closedFace (K := T.complex) hs ht
  refine ⟨u, hu, ?_⟩
  rintro _ ⟨y, hyt, rfl⟩
  exact ⟨stellarHomeomorph T.complex s hs h y, hy y.1 hyt, rfl⟩

/-- A simplex that does not contain `s` is a simplex of the subdivision. -/
theorem simplex_image {u : Finset (Fin T.numVertices)} (hu : u ∈ T.faces) (hsu : ¬ s ⊆ u) :
    u.image Fin.castSucc ∈ (stellarTriangulation T s hs h).faces ∧
      (stellarTriangulation T s hs h).simplex (u.image Fin.castSucc) = T.simplex u := by
  refine ⟨(AbstractSimplicialComplex.mem_stellarSubdivision_iff (K := T.complex) _).2
    (.inl ⟨u, hu, hsu, rfl⟩), ?_⟩
  have key (y : (stellarComplex T.complex s hs h).stdRealization) :
      y.1 ∈ AbstractSimplicialComplex.closedFace (u.image Fin.castSucc) ↔
        (stellarHomeomorph T.complex s hs h y).1 ∈ AbstractSimplicialComplex.closedFace u := by
    obtain ⟨_, -, hy⟩ := Set.mem_iUnion₂.1 y.2
    obtain ⟨_, -, hy'⟩ := Set.mem_iUnion₂.1 (stellarHomeomorph T.complex s hs h y).2
    have hφ (i) : (stellarHomeomorph T.complex s hs h y).1 i =
      y.1 i.castSucc + if i ∈ s then y.1 (Fin.last T.numVertices) / s.card else 0 := rfl
    constructor
    · refine fun hu => ⟨hy'.1, fun i hi => ?_⟩
      rw [hφ, hu.2 (Fin.last _) (by simp [Fin.castSucc_ne_last]), hu.2 _ (by simpa using hi)]
      simp
    · refine fun hu => ⟨hy.1, ?_⟩
      obtain ⟨i₀, hi₀, hu₀⟩ := not_subset.1 hsu
      have h1 := hu.2 i₀ hu₀
      have h2 : 0 ≤ y.1 (Fin.last T.numVertices) / s.card :=
        div_nonneg (hy.1.1 _) (Nat.cast_nonneg _)
      rw [hφ, if_pos hi₀, add_eq_zero_iff_of_nonneg (hy.1.1 _) h2] at h1
      refine Fin.lastCases (fun _ => ?_) fun i hi => ?_
      · exact (div_eq_zero_iff.1 h1.2).resolve_right (Nat.cast_ne_zero.2 (by omega))
      · have h3 := hu.2 i (by simpa using hi)
        rwa [hφ, h1.2, ite_self, add_zero] at h3
  ext p
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, (key y).1 hy, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨y, rfl⟩ := (stellarHomeomorph T.complex s hs h).surjective x
    exact ⟨y, (key y).2 hx, rfl⟩

end Triangulation

/-- The canonical homeomorphism of a stellar subdivision has the coordinates of the
homeomorphism. -/
theorem weights_canonicalHomeomorph {n : ℕ} {K : AbstractSimplicialComplex (Fin n)}
    {s : Finset (Fin n)} {hs : s ∈ K.faces} {h : 1 < s.card}
    {e : Published2.SimplicialRealization
        (stellarComplex K s hs h).toPreAbstractSimplicialComplex ≃ₜ
      Published2.SimplicialRealization (K.toPreAbstractSimplicialComplex.map Fin.castSucc)}
    (he : Published2.StellarMove.IsCanonicalHomeomorph (s := s.image Fin.castSucc) (a := Fin.last n)
      e) (y : Published2.SimplicialRealization
        (stellarComplex K s hs h).toPreAbstractSimplicialComplex) (i : Fin n) :
    (e y).1.weights i.castSucc =
      (stellarHomeomorph K s hs h ⟨_, weights_mem_stdRealization y⟩).1 i :=
  weights_eq_stellarHomeomorph he y i

end Published3.StellarSubdivisionSanity
