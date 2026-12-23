import Canon.Quantum.HamiltonianSchema
import Canon.Quantum.LocalHamiltonian
import Canon.Lemmas.Quantum.HamiltonianSchema
import Canon.Lemmas.Quantum.DiagonalLevels
import Canon.Lemmas.Quantum.SurfaceComplex
import Canon.Lemmas.Triangulation.FundamentalClassMap
import Canon.Triangulation.Basic

/-!
# Tests for Hamiltonian schemas

The sites, the closed stars and the disks are computed on a path with two edges. The boundary
of the tetrahedron and the disjoint union of two of them triangulate closed surfaces, a point
does not; a schema has no terms on a point and is determined by its terms on triangulations of
closed surfaces. The laws of a schema give Hermitian Hamiltonians, `k`-local for every `k > 0`,
and corresponding terms on triangulations that differ by a relabelling of the vertices; a rule
of Hermitian terms on closed stars that obeys the locality law on triangulations is a schema,
the uniformity law holding with `k = 1`. A rule whose terms see the number of vertices of the
whole triangulation is not a schema: a vertex has the same closed star in one sphere and in two.

The product-state schema on qubits, with the term `1 - |0…0⟩⟨0…0|` on the closed star of each
simplex, is a schema: on a triangulation its Hamiltonian is diagonal, the energy of a
configuration is the number of the closed stars with a qubit that is not in the state `0`, the
ground energy is `0` and the ground states are the multiples of the product state `|0…0⟩`. On
the path the energies of two configurations of the sum of these terms are computed.

The `k`-local Hamiltonians of a complex are closed under sums, and a sum of operators on two
disks need not be an operator on one disk. When the sites have places in the graph of the
complex, at their own vertices, the `k`-local Hamiltonians are those of
`Quantum.IsLocalHamiltonian` for the system on the graph; such places exist when the qudits sit
on vertices and edges, and there is at most one choice of them. A qubit on a triangle has no
place in the graph, and the `k`-local Hamiltonians still have their meaning there. The radius
matters: on the path with a qubit on each edge, and on the triangle with a qubit on the
triangle, the `0`-local Hamiltonians are the multiples of the identity, and the sum of the
terms of the product state, which is `1`-local, is not `0`-local; the same holds of the
product-state schema on the boundary of the tetrahedron.
-/

namespace Quantum

namespace HamiltonianSchema.Test

variable {n m : ℕ} {d : ℕ} {c : Set ℕ}

/-- The simplices of a complex are non-empty, so the empty set of vertices, whose closed star
would be the whole complex, has no term. -/
theorem localTerm_empty (S : HamiltonianSchema d c) (K : AbstractSimplicialComplex (Fin n)) :
    S.localTerm K ∅ = 0 :=
  S.localTerm_eq_zero K ∅ fun h => Finset.not_nonempty_empty h.1

/-- Every term is carried by a simplex, with at least one vertex, of a triangulation of a closed
surface. -/
theorem nonempty_of_localTerm_ne_zero (S : HamiltonianSchema d c)
    (K : AbstractSimplicialComplex (Fin n)) (s : Finset (Fin n)) (h : S.localTerm K s ≠ 0) :
    IsSurfaceComplex K ∧ s ∈ K.faces ∧ s.Nonempty := by
  have hs : s ∈ K.faces := by
    by_contra hs
    exact h (S.localTerm_eq_zero K s fun h' => hs h'.2)
  have hK : IsSurfaceComplex K := by
    by_contra hK
    exact h (S.localTerm_eq_zero_of_not_isSurfaceComplex K s hK)
  exact ⟨hK, hs, (K.isRelLowerSet_faces hs).1⟩

open Classical in
/-- So the Hamiltonian is the sum of the terms of the simplices alone. -/
theorem hamiltonian_eq_sum_faces (S : HamiltonianSchema d c)
    (K : AbstractSimplicialComplex (Fin n)) :
    S.hamiltonian K = ∑ s ∈ Finset.univ.filter (fun s => s ∈ K.faces),
      localOpOn (starSites c K s) (S.localTerm K s) := by
  unfold HamiltonianSchema.hamiltonian sumLocalTerms
  refine (Finset.sum_subset (Finset.subset_univ _) fun s _ hs => ?_).symm
  rw [S.localTerm_eq_zero K s fun h' => hs (by simpa using h'.2)]
  simp [localOpOn, ← Matrix.ext_iff]

/-- The complex of `n` points with no edge. -/
def points (n : ℕ) : AbstractSimplicialComplex (Fin n) where
  faces := {s | ∃ v, s = {v}}
  isRelLowerSet_faces := by
    rintro s ⟨v, rfl⟩
    refine ⟨Finset.singleton_nonempty v, fun t hts ht => ⟨v, ?_⟩⟩
    exact (Finset.subset_singleton_iff.mp hts).resolve_left ht.ne_empty
  singleton_mem := fun v => ⟨v, rfl⟩

/-- The path with the vertices `0`, `1`, `2` and the edges `{0, 1}` and `{1, 2}`. -/
def path : AbstractSimplicialComplex (Fin 3) where
  faces := {s | s.Nonempty ∧ (s ⊆ {0, 1} ∨ s ⊆ {1, 2})}
  isRelLowerSet_faces := by
    rintro s ⟨hs, h⟩
    exact ⟨hs, fun t hts ht => ⟨ht, h.imp hts.trans hts.trans⟩⟩
  singleton_mem := fun v => ⟨Finset.singleton_nonempty v, by fin_cases v <;> simp⟩

/-- The simplices of the path. -/
theorem mem_path {s : Finset (Fin 3)} :
    s ∈ path.faces ↔ s.Nonempty ∧ (s ⊆ {0, 1} ∨ s ⊆ {1, 2}) :=
  Iff.rfl

/-! ### The domain -/

/-- The boundary of the tetrahedron triangulates a closed surface, the sphere. -/
theorem isSurfaceComplex_tetrahedron :
    IsSurfaceComplex (AbstractSimplicialComplex.simplexBoundaryB 2) :=
  isSurfaceComplex_simplexBoundary

/-- The complex of any triangulation of a space with charts in the plane is in the domain. -/
theorem isSurfaceComplex_triangulation {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] (T : TriangulationB Y) :
    IsSurfaceComplex T.complex :=
  isSurfaceComplex_complex T

/-- Two disjoint boundaries of tetrahedra, on eight vertices. -/
noncomputable def twoTetrahedra : AbstractSimplicialComplex (Fin (4 + 4)) :=
  ((TriangulationB.simplexBoundaryB 2).sum (TriangulationB.simplexBoundaryB 2)).complex

/-- Two disjoint spheres are a closed surface, not a connected one. -/
theorem isSurfaceComplex_twoTetrahedra : IsSurfaceComplex twoTetrahedra := by
  obtain ⟨h⟩ := isSurfaceComplex_simplexBoundary
  exact isSurfaceComplex_complex
    ((TriangulationB.simplexBoundaryB 2).sum (TriangulationB.simplexBoundaryB 2))

/-- A point triangulates no closed surface. -/
theorem not_isSurfaceComplex_point : ¬IsSurfaceComplex (points 1) := by
  have hsub : Subsingleton (points 1).stdRealization :=
    ⟨fun x y => Subtype.ext (funext fun i => by
    obtain ⟨s, -, hx⟩ := Set.mem_iUnion₂.1 x.2
    obtain ⟨t, -, hy⟩ := Set.mem_iUnion₂.1 y.2
    have h1 : x.1 0 = 1 := by simpa using hx.1.2
    have h2 : y.1 0 = 1 := by simpa using hy.1.2
    rw [Subsingleton.elim i 0, h1, h2])⟩
  have hne : Nonempty (points 1).stdRealization :=
    ⟨⟨fun _ => 1, Set.mem_iUnion₂.2 ⟨{0}, ⟨0, rfl⟩,
      ⟨fun _ => zero_le_one, by simp⟩, fun i hi =>
        absurd (Finset.mem_singleton.2 (Subsingleton.elim i 0)) hi⟩⟩⟩
  exact not_isSurfaceComplex_of_subsingleton

/-- A schema says nothing on a point: it gives it the Hamiltonian `0`. -/
theorem hamiltonian_point (S : HamiltonianSchema d c) : S.hamiltonian (points 1) = 0 :=
  S.hamiltonian_eq_zero not_isSurfaceComplex_point

/-- A schema is determined by what it does on triangulations of closed surfaces: two schemas
with the same terms on them are equal. The default outside carries no data. -/
theorem eq_of_localTerm_eq_on_surfaces (S S' : HamiltonianSchema d c)
    (h : ∀ (n : ℕ) (K : AbstractSimplicialComplex (Fin n)), IsSurfaceComplex K →
      ∀ s : Finset (Fin n), S.localTerm K s = S'.localTerm K s) : S = S' := by
  have key : ∀ (n : ℕ) (K : AbstractSimplicialComplex (Fin n)) (s : Finset (Fin n)),
      S.localTerm K s = S'.localTerm K s := fun n K s => by
    by_cases hK : IsSurfaceComplex K
    · exact h n K hK s
    · rw [S.localTerm_eq_zero_of_not_isSurfaceComplex K s hK,
        S'.localTerm_eq_zero_of_not_isSurfaceComplex K s hK]
  cases S
  cases S'
  simp only [HamiltonianSchema.mk.injEq]
  funext n K s
  exact key n K s

/-! ### Sites, closed stars and disks of the path -/

/-- The sites of the path for `c = {2}` are its two edges. -/
theorem sites_path (t : Finset (Fin 3)) :
    t ∈ sites {2} path ↔ t = {0, 1} ∨ t = {1, 2} := by
  simp only [mem_sites, mem_path]
  revert t
  decide

/-- The sites of the path for `c = {1}` are its three vertices. -/
theorem sites_one_path (t : Finset (Fin 3)) :
    t ∈ sites {1} path ↔ t = {0} ∨ t = {1} ∨ t = {2} := by
  simp only [mem_sites, mem_path]
  revert t
  decide

/-- The closed star of the end `0` of the path has one edge. -/
theorem starSites_path_zero (t : sites {2} path) :
    t ∈ starSites {2} path {0} ↔ (t : Finset (Fin 3)) = {0, 1} := by
  obtain ⟨t, ht⟩ := t
  rw [mem_starSites]
  rcases (sites_path t).mp ht with rfl | rfl <;> simp only [mem_path] <;> decide

/-- The closed star of the middle vertex of the path has both edges. -/
theorem starSites_path_one (t : sites {2} path) : t ∈ starSites {2} path {1} := by
  obtain ⟨t, ht⟩ := t
  rw [mem_starSites]
  rcases (sites_path t).mp ht with rfl | rfl <;> simp only [mem_path] <;> decide

/-- The closed star of an edge of the path contains this edge alone. -/
theorem starSites_path_edge (t : sites {2} path) :
    t ∈ starSites {2} path {0, 1} ↔ (t : Finset (Fin 3)) = {0, 1} := by
  obtain ⟨t, ht⟩ := t
  rw [mem_starSites]
  rcases (sites_path t).mp ht with rfl | rfl <;> simp only [mem_path] <;> decide

/-- With a qudit on each vertex, the closed star of the end `0` of the path holds the vertices
`0` and `1`: the vertex `1` does not contain `0`, but spans an edge with it. -/
theorem starSites_one_path_zero (t : sites {1} path) :
    t ∈ starSites {1} path {0} ↔ (t : Finset (Fin 3)) = {0} ∨ (t : Finset (Fin 3)) = {1} := by
  obtain ⟨t, ht⟩ := t
  rw [mem_starSites]
  rcases (sites_one_path t).mp ht with rfl | rfl | rfl <;> simp only [mem_path] <;> decide

/-- In the graph of the path, `0` and `1` are adjacent, `1` and `2` are adjacent, `0` and `2`
are not. -/
theorem skeleton_path : (skeleton path).Adj 0 1 ∧ (skeleton path).Adj 1 2 ∧
    ¬(skeleton path).Adj 0 2 := by
  simp only [skeleton, mem_path]
  decide

/-- The disk of radius `1` about the end `0` of the path has one edge. -/
theorem siteDisk_path_zero_one (t : sites {2} path) :
    t ∈ siteDisk {2} path 0 1 ↔ (t : Finset (Fin 3)) = {0, 1} := by
  obtain ⟨t, ht⟩ := t
  rw [mem_siteDisk]
  have h : ∀ x : Fin 3, (skeleton path).edist 0 x ≤ (1 : ℕ) ↔ x = 0 ∨ x = 1 := by
    intro x
    rw [Nat.cast_one, SimpleGraph.edist_le_one_iff_adj_or_eq]
    simp only [skeleton, mem_path]
    revert x
    decide
  simp only [h]
  rcases (sites_path t).mp ht with rfl | rfl <;> decide

/-- The disk of radius `2` about the end `0` of the path has both edges. -/
theorem siteDisk_path_zero_two (t : sites {2} path) : t ∈ siteDisk {2} path 0 2 := by
  rw [mem_siteDisk]
  intro x _
  have h01 : (skeleton path).edist 0 1 = 1 :=
    SimpleGraph.edist_eq_one_iff_adj.mpr skeleton_path.1
  have h12 : (skeleton path).edist 1 2 = 1 :=
    SimpleGraph.edist_eq_one_iff_adj.mpr skeleton_path.2.1
  have h02 : (skeleton path).edist 0 2 ≤ 2 := by
    refine (SimpleGraph.edist_triangle (v := 1)).trans ?_
    rw [h01, h12]
    norm_num
  fin_cases x
  · simp
  · simpa using h01.le.trans (by norm_num)
  · simpa using h02

/-- The disk of radius `0` about a vertex of the path has no edge. -/
theorem siteDisk_path_zero (v : Fin 3) (t : sites {2} path) : t ∉ siteDisk {2} path v 0 := by
  obtain ⟨t, ht⟩ := t
  rw [mem_siteDisk]
  simp only [Nat.cast_zero, nonpos_iff_eq_zero, SimpleGraph.edist_eq_zero_iff]
  rcases (sites_path t).mp ht with rfl | rfl <;> revert v <;> decide

/-! ### Properties of a schema -/

/-- The Hamiltonians of a schema are Hermitian. -/
theorem isSelfAdjoint_hamiltonian (S : HamiltonianSchema d c)
    (K : AbstractSimplicialComplex (Fin n)) : IsSelfAdjoint (S.hamiltonian K) :=
  S.isSelfAdjoint_hamiltonian K

/-- The Hamiltonians of a schema are `k`-local for every `k > 0`: the terms sit on closed stars,
which lie in disks of radius `1`. -/
theorem isSiteLocal_hamiltonian (S : HamiltonianSchema d c)
    (K : AbstractSimplicialComplex (Fin n)) {k : ℕ} (hk : 0 < k) :
    IsSiteLocal d c K k (S.hamiltonian K) :=
  (S.isSiteLocal_hamiltonian K).mono hk

/-- On a triangulation of a space, for instance of a surface, a schema gives a Hermitian
`1`-local Hamiltonian on the qudits of the complex of the triangulation. -/
theorem hamiltonian_triangulation (S : HamiltonianSchema d c) {Y : Type*} [TopologicalSpace Y]
    (T : TriangulationB Y) :
    IsSelfAdjoint (S.hamiltonian T.complex) ∧
      IsSiteLocal d c T.complex 1 (S.hamiltonian T.complex) :=
  ⟨S.isSelfAdjoint_hamiltonian _, S.isSiteLocal_hamiltonian _⟩

/-- A rule of Hermitian terms on closed stars, with no term at the sets that are not simplices,
that obeys the locality law on the triangulations of closed surfaces is a schema on them: the
uniformity law holds with `k = 1`. -/
theorem exists_localTerm_eq
    (h : ∀ (n : ℕ) (K : AbstractSimplicialComplex (Fin n)) (s : Finset (Fin n)),
      Matrix (starSites c K s → Fin d) (starSites c K s → Fin d) ℂ)
    (hh : ∀ n K s, (h n K s).IsHermitian) (h0 : ∀ n K s, s ∉ K.faces → h n K s = 0)
    (hloc : ∀ (n m : ℕ) (K : AbstractSimplicialComplex (Fin n))
      (K' : AbstractSimplicialComplex (Fin m)) (s : Finset (Fin n)) (f : Fin n → Fin m),
      IsSurfaceComplex K → IsSurfaceComplex K' → IsStarIso K K' s f →
      ∀ (x y : starSites c K s → Fin d) (x' y' : starSites c K' (s.image f) → Fin d),
        (∀ (t : starSites c K s) (t' : starSites c K' (s.image f)),
          ((t' : sites c K') : Finset (Fin m)) = ((t : sites c K) : Finset (Fin n)).image f →
            x' t' = x t ∧ y' t' = y t) →
        h m K' (s.image f) x' y' = h n K s x y) :
    ∃ S : HamiltonianSchema d c, ∀ (n : ℕ) (K : AbstractSimplicialComplex (Fin n)),
      IsSurfaceComplex K → ∀ s : Finset (Fin n), S.localTerm K s = h n K s :=
  ⟨HamiltonianSchema.ofRule (fun {n} K s => h n K s) (fun {n} K s => hh n K s)
    (fun {n} K s => h0 n K s) (fun {n m} K K' s f => hloc n m K K' s f),
    fun _ _ hK s => HamiltonianSchema.ofRule_localTerm hK s⟩

/-- A relabelling of the vertices of a complex is an isomorphism of every closed star. -/
theorem isStarIso_of_equiv (e : Fin n ≃ Fin m) (K : AbstractSimplicialComplex (Fin n))
    (K' : AbstractSimplicialComplex (Fin m))
    (h : ∀ t : Finset (Fin n), t.image e ∈ K'.faces ↔ t ∈ K.faces) (s : Finset (Fin n)) :
    IsStarIso K K' s e := by
  refine ⟨e.injective.injOn, fun w hw => ⟨e.symm w, ?_, e.apply_symm_apply w⟩, fun t _ => ?_⟩
  · rw [← h, Finset.image_insert, e.apply_symm_apply]
    exact hw
  · rw [← h, Finset.image_union]

/-- A schema gives corresponding terms to corresponding simplices of two triangulations of
closed surfaces that differ by a relabelling of the vertices. -/
theorem localTerm_eq_of_equiv (S : HamiltonianSchema d c) (e : Fin n ≃ Fin m)
    (K : AbstractSimplicialComplex (Fin n)) (K' : AbstractSimplicialComplex (Fin m))
    (hK : IsSurfaceComplex K) (hK' : IsSurfaceComplex K')
    (h : ∀ t : Finset (Fin n), t.image e ∈ K'.faces ↔ t ∈ K.faces) (s : Finset (Fin n))
    (x y : starSites c K s → Fin d) (x' y' : starSites c K' (s.image e) → Fin d)
    (hx : ∀ (t : starSites c K s) (t' : starSites c K' (s.image e)),
      ((t' : sites c K') : Finset (Fin m)) = ((t : sites c K) : Finset (Fin n)).image e →
        x' t' = x t ∧ y' t' = y t) :
    S.localTerm K' (s.image e) x' y' = S.localTerm K s x y :=
  S.localTerm_eq_of_isStarIso K K' s e hK hK' (isStarIso_of_equiv e K K' h s) x y x' y' hx

/-! ### A rule that is not local -/

/-- Adding an isolated point to a point does not change the closed star of the point: the
inclusion of the one-point complex into the two-point complex is an isomorphism of the closed
stars of the first point. -/
theorem isStarIso_points : IsStarIso (points 1) (points 2) {0} Fin.castSucc := by
  refine ⟨fun a _ b _ _ => Subsingleton.elim a b, fun w hw => ⟨0, ?_, ?_⟩, fun t ht => ?_⟩
  · exact ⟨0, by simp⟩
  · obtain ⟨v, hv⟩ := hw
    have : w ∈ ({v} : Finset (Fin 2)) := hv ▸ Finset.mem_insert_self _ _
    have h0 : (0 : Fin 2) ∈ ({v} : Finset (Fin 2)) := hv ▸ by simp
    rw [Finset.mem_singleton] at this h0
    rw [this, ← h0]
    rfl
  · have ht0 : t ∪ {0} = {0} := by
      ext a
      simp [Subsingleton.elim a 0]
    have ht1 : t.image Fin.castSucc ∪ ({0} : Finset (Fin 1)).image Fin.castSucc = {0} := by
      ext a
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton]
      constructor
      · rintro (⟨b, _, rfl⟩ | ⟨b, rfl, rfl⟩)
        · rw [Subsingleton.elim b 0]; rfl
        · rfl
      · rintro rfl
        exact Or.inr ⟨0, rfl, rfl⟩
    rw [ht0, ht1]
    exact ⟨fun _ => ⟨0, rfl⟩, fun _ => ⟨0, rfl⟩⟩

/-- A set of vertices of the first of two disjoint tetrahedra spans a simplex of the union
exactly when it spans one of the boundary of the tetrahedron. -/
theorem image_castAdd_mem_twoTetrahedra (u : Finset (Fin 4)) :
    u.image (Fin.castAdd 4) ∈ twoTetrahedra.faces ↔
      u ∈ (AbstractSimplicialComplex.simplexBoundaryB 2).faces := by
  constructor
  · rintro (⟨t, ht, htu⟩ | ⟨t, ht, htu⟩)
    · have htu' : (t : Finset (Fin 4)).map (Fin.castAddEmb 4) = u.map (Fin.castAddEmb 4) :=
        htu.trans (Finset.map_eq_image (Fin.castAddEmb 4) u).symm
      exact Finset.map_injective _ htu' ▸ ht
    · obtain ⟨a, ha⟩ := ((TriangulationB.simplexBoundaryB 2).nonempty_of_mem t ht)
      have htu' : (t : Finset (Fin 4)).map (Fin.natAddEmb 4) = u.image (Fin.castAdd 4) := htu
      have hm : Fin.natAdd 4 (a : Fin 4) ∈ u.image (Fin.castAdd 4) :=
        htu' ▸ Finset.mem_map.2 ⟨a, ha, rfl⟩
      obtain ⟨b, -, hb⟩ := Finset.mem_image.1 hm
      have h : (b : ℕ) = 4 + (a : Fin 4).val := congrArg Fin.val hb
      exact absurd b.isLt (by omega)
  · exact fun hu => Or.inl ⟨u, hu, Finset.map_eq_image (Fin.castAddEmb 4) u⟩

/-- A vertex has the same closed star in one sphere as in two disjoint spheres. -/
theorem isStarIso_twoTetrahedra :
    IsStarIso (AbstractSimplicialComplex.simplexBoundaryB 2) twoTetrahedra {0}
      (Fin.castAdd 4) := by
  refine ⟨(Fin.castAdd_injective 4 4).injOn, fun w hw => ?_, fun t _ => ?_⟩
  · induction w using Fin.addCases with
    | left v =>
      refine ⟨v, ?_, rfl⟩
      rw [← image_castAdd_mem_twoTetrahedra, Finset.image_insert]
      exact hw
    | right v =>
      exfalso
      rcases hw with ⟨t, -, ht⟩ | ⟨t, -, ht⟩
      · have ht' : (t : Finset (Fin 4)).map (Fin.castAddEmb 4) =
            insert (Fin.natAdd 4 v) (({0} : Finset (Fin 4)).image (Fin.castAdd 4)) := ht
        have hm : Fin.natAdd 4 v ∈ (t : Finset (Fin 4)).map (Fin.castAddEmb 4) := by
          rw [ht']
          exact Finset.mem_insert_self _ _
        obtain ⟨b, -, hb⟩ := Finset.mem_map.1 hm
        have h : (b : ℕ) = 4 + (v : ℕ) := congrArg Fin.val hb
        exact absurd (show (b : ℕ) < 4 from b.isLt) (by omega)
      · have ht' : (t : Finset (Fin 4)).map (Fin.natAddEmb 4) =
            insert (Fin.natAdd 4 v) (({0} : Finset (Fin 4)).image (Fin.castAdd 4)) := ht
        have hm : Fin.castAdd 4 (0 : Fin 4) ∈ (t : Finset (Fin 4)).map (Fin.natAddEmb 4) := by
          rw [ht']
          exact Finset.mem_insert_of_mem (by simp)
        obtain ⟨b, -, hb⟩ := Finset.mem_map.1 hm
        have h : 4 + (b : ℕ) = 0 := congrArg Fin.val hb
        omega
  · rw [← image_castAdd_mem_twoTetrahedra, Finset.image_union]

/-- A rule whose terms depend on the number of vertices of the whole triangulation is not a
Hamiltonian schema: no schema has the term `n • 1` at every simplex of every triangulation of a
closed surface with `n` vertices, since a vertex has the same closed star in the boundary of a
tetrahedron and in the union of two disjoint ones. -/
theorem not_exists_localTerm_eq_card (hd : 0 < d) (c : Set ℕ) :
    ¬∃ S : HamiltonianSchema d c, ∀ (n : ℕ) (K : AbstractSimplicialComplex (Fin n)),
      IsSurfaceComplex K → ∀ s : Finset (Fin n), s ∈ K.faces →
        S.localTerm K s = (n : ℂ) • 1 := by
  rintro ⟨S, hS⟩
  have h := S.localTerm_eq_of_isStarIso _ twoTetrahedra {0} (Fin.castAdd 4)
    isSurfaceComplex_tetrahedron isSurfaceComplex_twoTetrahedra isStarIso_twoTetrahedra
    (fun _ => ⟨0, hd⟩) (fun _ => ⟨0, hd⟩) (fun _ => ⟨0, hd⟩) (fun _ => ⟨0, hd⟩)
    (fun _ _ _ => ⟨rfl, rfl⟩)
  rw [hS _ _ isSurfaceComplex_tetrahedron {0}
      ((AbstractSimplicialComplex.simplexBoundaryB 2).singleton_mem 0),
    hS _ _ isSurfaceComplex_twoTetrahedra (Finset.image (Fin.castAdd 4) {0})
      ((image_castAdd_mem_twoTetrahedra _).2
        ((AbstractSimplicialComplex.simplexBoundaryB 2).singleton_mem 0))] at h
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h
  norm_num at h

/-! ### The product-state schema -/

open Classical in
/-- The term of the product state at a set `s` of vertices: for a simplex the projector
`1 - |0…0⟩⟨0…0|` on the qubits of the closed star of `s`, onto the configurations of the star
that are not identically `0`. -/
noncomputable def productTerm (c : Set ℕ) (K : AbstractSimplicialComplex (Fin n))
    (s : Finset (Fin n)) : Matrix (starSites c K s → Fin 2) (starSites c K s → Fin 2) ℂ :=
  if s ∈ K.faces then Matrix.diagonal (fun x => if x = 0 then 0 else 1) else 0

/-- The product-state schema on qubits, with a qubit on each simplex whose size is in `c`: on a
triangulation of a closed surface the term of a simplex `s` is `productTerm c K s`. -/
noncomputable def productSchema (c : Set ℕ) : HamiltonianSchema 2 c :=
  HamiltonianSchema.ofRule (fun K s => productTerm c K s)
  (fun K s => by
    unfold productTerm
    split_ifs
    · refine Matrix.isHermitian_diagonal_of_self_adjoint _ ?_
      ext x
      simp only [Pi.star_apply]
      split_ifs <;> simp
    · exact Matrix.isHermitian_zero)
  (fun K s hs => if_neg hs)
  fun K K' s f _ _ hf x y x' y' h => by
    have hxy : x' = y' ↔ x = y := hf.config_eq_iff h
    have hx0 : x' = 0 ↔ x = 0 :=
      hf.config_eq_iff (y := 0) (y' := 0) fun t t' ht => ⟨(h t t' ht).1, rfl⟩
    by_cases hs : s ∈ K.faces
    · rw [productTerm, productTerm, if_pos (hf.image_mem_faces_iff.2 hs), if_pos hs]
      simp only [Matrix.diagonal_apply, hxy, hx0]
    · rw [productTerm, productTerm, if_neg fun h' => hs (hf.image_mem_faces_iff.1 h'), if_neg hs]
      rfl

open Classical in
/-- The energy of a configuration of the qubits of `K` in the product-state schema: the number
of the simplices of `K` whose closed star has a qubit that is not in the state `0`. -/
noncomputable def productEnergy (c : Set ℕ) (K : AbstractSimplicialComplex (Fin n))
    (x : sites c K → Fin 2) : ℝ :=
  ((Finset.univ.filter fun s : Finset (Fin n) =>
    s ∈ K.faces ∧ ∃ t ∈ starSites c K s, x t ≠ 0).card : ℝ)

/-- The sum of the terms of the product state on a complex is diagonal in the basis of
configurations: a configuration has one unit of energy for each simplex whose closed star has a
qubit that is not in the state `0`. -/
theorem sumLocalTerms_productTerm (c : Set ℕ) (K : AbstractSimplicialComplex (Fin n)) :
    sumLocalTerms 2 c K (productTerm c K) = diagonalHamiltonian (productEnergy c K) := by
  classical
  have hterm : ∀ s : Finset (Fin n),
      localOpOn (starSites c K s) (productTerm c K s) =
        Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal fun x : sites c K → Fin 2 =>
          if s ∈ K.faces ∧ ∃ t ∈ starSites c K s, x t ≠ 0 then (1 : ℂ) else 0) := by
    intro s
    by_cases hs : s ∈ K.faces
    · have h1 : productTerm c K s =
          Matrix.diagonal (fun x => if x = 0 then 0 else 1) := if_pos hs
      rw [h1, localOpOn_diagonal (L := fun _ => Fin 2)]
      congr 2
      funext x
      have h2 : (fun i : starSites c K s => x i) = 0 ↔ ¬∃ t ∈ starSites c K s, x t ≠ 0 := by
        constructor
        · rintro h ⟨t, ht, hxt⟩
          exact hxt (congrFun h ⟨t, ht⟩)
        · intro h
          funext t
          by_contra hxt
          exact h ⟨t, t.2, hxt⟩
      by_cases h3 : ∃ t ∈ starSites c K s, x t ≠ 0
      · rw [if_neg (fun h => h2.mp h h3), if_pos ⟨hs, h3⟩]
      · rw [if_pos (h2.mpr h3), if_neg fun h => h3 h.2]
    · have h1 : productTerm c K s = 0 := if_neg hs
      rw [h1, localOpOn_zero]
      have h2 : (Matrix.diagonal fun x : sites c K → Fin 2 =>
          if s ∈ K.faces ∧ ∃ t ∈ starSites c K s, x t ≠ 0 then (1 : ℂ) else 0) = 0 := by
        ext x y
        simp [hs]
      rw [h2, map_zero]
  rw [sumLocalTerms]
  simp only [hterm]
  rw [← map_sum]
  congr 1
  ext x y
  rw [Matrix.sum_apply]
  by_cases hxy : x = y
  · subst hxy
    simp only [Matrix.diagonal_apply_eq, productEnergy]
    rw [Finset.sum_boole]
    push_cast
    rfl
  · simp [Matrix.diagonal_apply_ne _ hxy]

/-- Each configuration is an eigenvector of the sum of the terms of the product state, with its
energy as eigenvalue. -/
theorem sumLocalTerms_productTerm_single (c : Set ℕ) (K : AbstractSimplicialComplex (Fin n))
    (x : sites c K → Fin 2) :
    sumLocalTerms 2 c K (productTerm c K) (EuclideanSpace.single x 1) =
      (productEnergy c K x : ℂ) • EuclideanSpace.single x 1 := by
  rw [sumLocalTerms_productTerm]
  ext y
  rw [diagonalHamiltonian_apply]
  by_cases hxy : y = x
  · subst hxy
    simp
  · simp [hxy]

/-- The Hamiltonian of the product-state schema on a triangulation of a closed surface is
diagonal in the basis of configurations, with the energies `productEnergy`. -/
theorem productSchema_hamiltonian (c : Set ℕ) {K : AbstractSimplicialComplex (Fin n)}
    (hK : IsSurfaceComplex K) :
    (productSchema c).hamiltonian K = diagonalHamiltonian (productEnergy c K) :=
  (HamiltonianSchema.ofRule_hamiltonian hK).trans (sumLocalTerms_productTerm c K)

/-- A configuration has energy `0` in the product-state schema exactly when all qubits are in
the state `0`: each site lies in its own closed star. -/
theorem productEnergy_eq_zero_iff (c : Set ℕ) (K : AbstractSimplicialComplex (Fin n))
    (x : sites c K → Fin 2) : productEnergy c K x = 0 ↔ x = 0 := by
  classical
  rw [productEnergy, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h
    funext t
    by_contra hxt
    have ht := mem_sites.mp t.2
    refine h (Finset.mem_univ (t : Finset (Fin n))) ⟨ht.1, t, ?_, hxt⟩
    rw [mem_starSites, Finset.union_self]
    exact ht.1
  · rintro rfl s _ ⟨_, t, _, ht⟩
    exact ht rfl

/-- The ground energy of the product-state schema is `0` on every triangulation of a closed
surface. -/
theorem groundEnergy_productSchema (c : Set ℕ) {K : AbstractSimplicialComplex (Fin n)}
    (hK : IsSurfaceComplex K) : groundEnergy ((productSchema c).hamiltonian K) = 0 := by
  rw [productSchema_hamiltonian c hK]
  refine groundEnergy_diagonalHamiltonian _ 0
    ⟨⟨0, (productEnergy_eq_zero_iff c K 0).mpr rfl⟩, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact Nat.cast_nonneg _

/-- The ground states of the product-state schema are the multiples of the product state
`|0…0⟩`: a vector is a ground state exactly when its coefficients at the other configurations
vanish. -/
theorem mem_groundSpace_productSchema (c : Set ℕ) {K : AbstractSimplicialComplex (Fin n)}
    (hK : IsSurfaceComplex K) (ψ : EuclideanSpace ℂ (sites c K → Fin 2)) :
    ψ ∈ groundSpace ((productSchema c).hamiltonian K) ↔ ∀ x, x ≠ 0 → ψ.ofLp x = 0 := by
  rw [productSchema_hamiltonian c hK, mem_groundSpace_diagonalHamiltonian_iff _ 0
    ⟨⟨0, (productEnergy_eq_zero_iff c K 0).mpr rfl⟩, by
      rintro _ ⟨x, rfl⟩
      exact Nat.cast_nonneg _⟩]
  exact forall_congr' fun x => by rw [Ne, productEnergy_eq_zero_iff]

/-- On the path, the configuration with the qubit of the edge `{0, 1}` in the state `1` and the
other in the state `0` has energy `3`: the closed stars of `0`, of `1` and of the edge `{0, 1}`
contain that edge, those of `2` and of the edge `{1, 2}` do not. -/
theorem productEnergy_path_edge :
    productEnergy {2} path (fun t => if (t : Finset (Fin 3)) = {0, 1} then 1 else 0) = 3 := by
  classical
  rw [productEnergy]
  have h : (Finset.univ.filter fun s : Finset (Fin 3) => s ∈ path.faces ∧
      ∃ t ∈ starSites {2} path s, (if (t : Finset (Fin 3)) = {0, 1} then (1 : Fin 2) else 0) ≠ 0) =
      {{0}, {1}, {0, 1}} := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_starSites, Subtype.exists,
      sites_path, mem_path]
    revert s
    decide
  rw [h]
  have hc : ({{0}, {1}, {0, 1}} : Finset (Finset (Fin 3))).card = 3 := by decide
  rw [hc]
  norm_num

/-- On the path, the configuration with both qubits in the state `1` has energy `5`, the number
of the simplices of the path. -/
theorem productEnergy_path_all : productEnergy {2} path (fun _ => 1) = 5 := by
  classical
  rw [productEnergy]
  have h : (Finset.univ.filter fun s : Finset (Fin 3) => s ∈ path.faces ∧
      ∃ t ∈ starSites {2} path s, (1 : Fin 2) ≠ 0) = {{0}, {1}, {2}, {0, 1}, {1, 2}} := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_starSites, Subtype.exists,
      sites_path, mem_path]
    revert s
    decide
  rw [h]
  have hc : ({{0}, {1}, {2}, {0, 1}, {1, 2}} : Finset (Finset (Fin 3))).card = 5 := by decide
  rw [hc]
  norm_num

/-- On the path, the sum of the terms of the product state multiplies by `3` the configuration
with the qubit of the edge `{0, 1}` alone in the state `1`. -/
theorem sumLocalTerms_productTerm_path_edge :
    sumLocalTerms 2 {2} path (productTerm {2} path) (EuclideanSpace.single
        (fun t : sites {2} path => if (t : Finset (Fin 3)) = {0, 1} then 1 else 0) 1) =
      (3 : ℂ) • EuclideanSpace.single
        (fun t : sites {2} path => if (t : Finset (Fin 3)) = {0, 1} then 1 else 0) 1 := by
  rw [sumLocalTerms_productTerm_single, productEnergy_path_edge]
  norm_num

/-! ### The local Hamiltonians of a system on a graph -/

/-- For sites placed in the graph of the complex at their own vertices, the disks of
`Quantum.siteDisk` are the disks of `Quantum.disk`. -/
theorem siteDisk_eq_disk (K : AbstractSimplicialComplex (Fin n))
    (pos : sites c K → Fin n ⊕ (skeleton K).edgeSet)
    (hpos : ∀ t : sites c K,
      siteVertices (skeleton K) (pos t) = ((t : Finset (Fin n)) : Set (Fin n)))
    (v : Fin n) (k : ℕ) : siteDisk c K v k = disk (skeleton K) pos v k := by
  classical
  ext t
  simp [siteDisk, disk, hpos]

/-- The `k`-local Hamiltonians of `Quantum.IsSiteLocal` are the `k`-local Hamiltonians of the
many-body system on the graph of the complex (`Quantum.IsLocalHamiltonian`) whose sites are
placed at their own vertices: a site that is a vertex at that vertex, a site that is an edge at
that edge. There is at most one such placement. -/
theorem isSiteLocal_iff_isLocalHamiltonian (K : AbstractSimplicialComplex (Fin n))
    (pos : sites c K → Fin n ⊕ (skeleton K).edgeSet)
    (hpos : ∀ t : sites c K,
      siteVertices (skeleton K) (pos t) = ((t : Finset (Fin n)) : Set (Fin n)))
    (k : ℕ)
    (H : EuclideanSpace ℂ (sites c K → Fin d) →L[ℂ] EuclideanSpace ℂ (sites c K → Fin d)) :
    IsSiteLocal d c K k H ↔ IsLocalHamiltonian (L := fun _ => Fin d) (skeleton K) pos k H :=
  isSiteLocal_iff_isLocalHamiltonian_skeleton pos hpos k H

/-- The sites of a complex have at most one placement in its graph at their own vertices. -/
theorem pos_unique (K : AbstractSimplicialComplex (Fin n))
    (pos pos' : sites c K → Fin n ⊕ (skeleton K).edgeSet)
    (hpos : ∀ t : sites c K,
      siteVertices (skeleton K) (pos t) = ((t : Finset (Fin n)) : Set (Fin n)))
    (hpos' : ∀ t : sites c K,
      siteVertices (skeleton K) (pos' t) = ((t : Finset (Fin n)) : Set (Fin n))) :
    pos = pos' :=
  pos_eq_of_siteVertices_eq hpos hpos'

/-- The `k`-local Hamiltonians of a complex are closed under sums. -/
theorem isSiteLocal_add (K : AbstractSimplicialComplex (Fin n)) (k : ℕ)
    (H H' : EuclideanSpace ℂ (sites c K → Fin d) →L[ℂ] EuclideanSpace ℂ (sites c K → Fin d))
    (hH : IsSiteLocal d c K k H) (hH' : IsSiteLocal d c K k H') :
    IsSiteLocal d c K k (H + H') :=
  hH.add hH'

/-- An operator on the qudits in the disk of radius `k` about a vertex is a `k`-local
Hamiltonian. -/
theorem isSiteLocal_localOpOn_siteDisk (K : AbstractSimplicialComplex (Fin n)) (v : Fin n)
    (k : ℕ) (A : Matrix (siteDisk c K v k → Fin d) (siteDisk c K v k → Fin d) ℂ) :
    IsSiteLocal d c K k (localOpOn (siteDisk c K v k) A) :=
  isSiteLocal_localOpOn (Finset.Subset.refl _) A

/-- When the qudits sit on vertices and edges only, every site has a place in the graph of the
complex: a vertex or an edge with the same vertices. -/
theorem exists_pos (hc : c ⊆ {1, 2}) (K : AbstractSimplicialComplex (Fin n)) :
    ∃ pos : sites c K → Fin n ⊕ (skeleton K).edgeSet, ∀ t : sites c K,
      siteVertices (skeleton K) (pos t) = ((t : Finset (Fin n)) : Set (Fin n)) := by
  have key : ∀ t : sites c K, ∃ p : Fin n ⊕ (skeleton K).edgeSet,
      siteVertices (skeleton K) p = ((t : Finset (Fin n)) : Set (Fin n)) := by
    rintro ⟨t, ht⟩
    rw [mem_sites] at ht
    rcases hc ht.2 with h1 | h2
    · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
      exact ⟨.inl x, by simp [siteVertices]⟩
    · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp h2
      have hadj : (skeleton K).Adj x y := ⟨hxy, ht.1⟩
      refine ⟨.inr ⟨s(x, y), (SimpleGraph.mem_edgeSet _).mpr hadj⟩, ?_⟩
      ext z
      simp [siteVertices]
  choose pos hpos using key
  exact ⟨pos, hpos⟩

/-- Uniformity, in the words of `Quantum.IsLocalHamiltonian`: when the qudits sit on vertices
and edges, there is a `k > 0` such that the Hamiltonian that the schema gives any triangulation is a
`k`-local Hamiltonian of the system on the graph of the complex, the sites placed at their own
vertices. -/
theorem exists_isLocalHamiltonian (S : HamiltonianSchema d c) (hc : c ⊆ {1, 2}) :
    ∃ k : ℕ, 0 < k ∧ ∀ (n : ℕ) (K : AbstractSimplicialComplex (Fin n)), IsSurfaceComplex K →
      ∃ pos : sites c K → Fin n ⊕ (skeleton K).edgeSet,
        (∀ t : sites c K,
          siteVertices (skeleton K) (pos t) = ((t : Finset (Fin n)) : Set (Fin n))) ∧
        IsLocalHamiltonian (L := fun _ => Fin d) (skeleton K) pos k (S.hamiltonian K) := by
  obtain ⟨k, hk, hS⟩ := S.exists_isSiteLocal
  refine ⟨k, hk, fun n K hK => ?_⟩
  obtain ⟨pos, hpos⟩ := exists_pos hc K
  exact ⟨pos, hpos, (isSiteLocal_iff_isLocalHamiltonian K pos hpos k _).mp (hS K hK)⟩

/-! ### A local Hamiltonian that is no local operator -/

/-- With a qudit on each vertex, the disk of radius `0` about a vertex holds this vertex alone. -/
theorem mem_siteDisk_one_zero {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) (v : Fin n)
    (t : sites {1} K) : t ∈ siteDisk {1} K v 0 ↔ (t : Finset (Fin n)) = {v} := by
  obtain ⟨t, ht⟩ := t
  rw [mem_siteDisk]
  simp only [Nat.cast_zero, nonpos_iff_eq_zero, SimpleGraph.edist_eq_zero_iff]
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (mem_sites.mp ht).2
  simp [eq_comm]

/-- The number operator of the qubit at the vertex `v` of a complex with a qubit on each
vertex: the projector `|1⟩⟨1|` on this qubit, an operator on the disk of radius `0` about
`v`. -/
noncomputable def numberAt {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) (v : Fin n) :
    EuclideanSpace ℂ (sites {1} K → Fin 2) →L[ℂ] EuclideanSpace ℂ (sites {1} K → Fin 2) :=
  localOpOn (siteDisk {1} K v 0) (Matrix.diagonal fun x => if x = 0 then 0 else 1)

/-- On two points with a qubit on each, the sum of the number operators of two distinct
vertices is no operator on the disk of radius `0` about one of them. -/
theorem numberAt_add_numberAt_ne_localOpOn {u v : Fin 2} (huv : u ≠ v)
    (A : Matrix (siteDisk {1} (points 2) v 0 → Fin 2) (siteDisk {1} (points 2) v 0 → Fin 2) ℂ) :
    numberAt (points 2) v + numberAt (points 2) u ≠
      localOpOn (siteDisk {1} (points 2) v 0) A := by
  classical
  intro hA
  rw [numberAt, numberAt, localOpOn_diagonal (L := fun _ => Fin 2),
    localOpOn_diagonal (L := fun _ => Fin 2), ← map_add, localOpOn] at hA
  have hM := (Matrix.toEuclideanCLM (𝕜 := ℂ)).injective hA
  -- the configuration with the qubit at `u` in the state `1` and the one at `v` in the state `0`
  set x : sites {1} (points 2) → Fin 2 := fun t => if (t : Finset (Fin 2)) = {u} then 1 else 0
    with hx
  have hv : (fun i : siteDisk {1} (points 2) v 0 => x i) = fun _ => 0 := by
    funext i
    have hi := (mem_siteDisk_one_zero (points 2) v i.1).mp i.2
    simp only [hx, hi, Finset.singleton_inj]
    rw [if_neg (Ne.symm huv)]
  have hu : (fun i : siteDisk {1} (points 2) u 0 => x i) ≠ 0 := fun h => by
    have hmem : (⟨{u}, mem_sites.mpr ⟨⟨u, rfl⟩, by simp⟩⟩ : sites {1} (points 2)) ∈
        siteDisk {1} (points 2) u 0 := (mem_siteDisk_one_zero (points 2) u _).mpr rfl
    have := congrFun h ⟨_, hmem⟩
    simp [hx] at this
  have e0 := congrFun (congrFun hM 0) 0
  have e1 := congrFun (congrFun hM x) x
  simp only [Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.of_apply] at e0 e1
  rw [if_pos (fun _ _ => trivial)] at e0 e1
  rw [hv, if_pos (show (fun _ : siteDisk {1} (points 2) v 0 => (0 : Fin 2)) = 0 from rfl),
    if_neg hu] at e1
  rw [if_pos (show (fun i : siteDisk {1} (points 2) v 0 =>
      (0 : sites {1} (points 2) → Fin 2) i) = 0 from rfl),
    if_pos (show (fun i : siteDisk {1} (points 2) u 0 =>
      (0 : sites {1} (points 2) → Fin 2) i) = 0 from rfl)] at e0
  exact zero_ne_one (((zero_add (0 : ℂ)).symm.trans e0).trans (e1.symm.trans (zero_add 1)))

/-- On two points with a qubit on each, the sum of the two number operators is a `0`-local
Hamiltonian, a sum of two operators on disks of radius `0`, but it is no `0`-local operator:
it is not an operator on the disk of radius `0` about one vertex. -/
theorem isSiteLocal_add_numberAt_and_not_exists_localOpOn :
    IsSiteLocal 2 {1} (points 2) 0 (numberAt (points 2) 0 + numberAt (points 2) 1) ∧
      ¬∃ (v : Fin 2) (A : Matrix (siteDisk {1} (points 2) v 0 → Fin 2)
          (siteDisk {1} (points 2) v 0 → Fin 2) ℂ),
        numberAt (points 2) 0 + numberAt (points 2) 1 =
          localOpOn (siteDisk {1} (points 2) v 0) A := by
  refine ⟨(isSiteLocal_localOpOn_siteDisk _ 0 0 _).add (isSiteLocal_localOpOn_siteDisk _ 1 0 _),
    ?_⟩
  rintro ⟨v, A, hA⟩
  fin_cases v
  · exact numberAt_add_numberAt_ne_localOpOn (u := 1) (v := 0) (by decide) A hA
  · exact numberAt_add_numberAt_ne_localOpOn (u := 0) (v := 1) (by decide) A
      ((add_comm _ _).trans hA)

/-! ### The radius of the disks matters -/

/-- On the path with a qubit on each edge, a `0`-local Hamiltonian is a multiple of the
identity: the disks of radius `0` hold no edge. -/
theorem exists_eq_smul_one_of_isSiteLocal_path_zero
    (H : EuclideanSpace ℂ (sites {2} path → Fin 2) →L[ℂ]
      EuclideanSpace ℂ (sites {2} path → Fin 2))
    (hH : IsSiteLocal 2 {2} path 0 H) : ∃ a : ℂ, H = a • 1 := by
  obtain ⟨N, h, hh, rfl⟩ := hH
  have key : ∀ j, ∃ a : ℂ, h j = a • 1 := by
    intro j
    obtain ⟨v, A, hA⟩ := hh j
    have hempty : IsEmpty (siteDisk {2} path v 0) := ⟨fun t => siteDisk_path_zero v t.1 t.2⟩
    refine ⟨A default default, ?_⟩
    rw [hA, ← localOpOn_smul_one (L := fun _ => Fin 2)]
    congr 1
    ext x y
    rw [Subsingleton.elim x default, Subsingleton.elim y default]
    simp
  choose a ha using key
  refine ⟨∑ j, a j, ?_⟩
  simp only [ha]
  exact (Finset.sum_smul ..).symm

/-- The sum of the terms of the product state on the path is `1`-local, as every sum of terms on
closed stars, but it is not `0`-local: it is no multiple of the identity, having the eigenvalues
`0` and `3`. -/
theorem not_isSiteLocal_zero_productTerm_path :
    ¬IsSiteLocal 2 {2} path 0 (sumLocalTerms 2 {2} path (productTerm {2} path)) := by
  intro hH
  obtain ⟨a, ha⟩ := exists_eq_smul_one_of_isSiteLocal_path_zero _ hH
  have h0 := sumLocalTerms_productTerm_single {2} path 0
  have h3 := sumLocalTerms_productTerm_path_edge
  rw [ha] at h0 h3
  rw [(productEnergy_eq_zero_iff {2} path 0).mpr rfl] at h0
  have e0 := congrArg (fun ψ : EuclideanSpace ℂ (sites {2} path → Fin 2) => ψ.ofLp 0) h0
  have e3 := congrArg (fun ψ : EuclideanSpace ℂ (sites {2} path → Fin 2) =>
    ψ.ofLp (fun t : sites {2} path => if (t : Finset (Fin 3)) = {0, 1} then 1 else 0)) h3
  simp at e0 e3
  rw [e0] at e3
  norm_num at e3

/-! ### A qubit on a triangle -/

/-- The triangle with the vertices `0`, `1`, `2`: every nonempty set of vertices is a simplex. -/
def triangle : AbstractSimplicialComplex (Fin 3) where
  faces := {s | s.Nonempty}
  isRelLowerSet_faces := fun _ hs => ⟨hs, fun _ _ ht => ht⟩
  singleton_mem := fun v => Finset.singleton_nonempty v

/-- With a qudit on each triangle, the triangle has one site, the triangle itself. -/
theorem sites_three_triangle (t : Finset (Fin 3)) :
    t ∈ sites {3} triangle ↔ t = Finset.univ := by
  simp only [mem_sites, triangle]
  revert t
  decide

/-- No vertex and no edge of the graph of the triangle has the three vertices of the triangle. -/
theorem siteVertices_ne_univ (p : Fin 3 ⊕ (skeleton triangle).edgeSet) :
    siteVertices (skeleton triangle) p ≠ ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)) := by
  intro h
  have hmem : ∀ z : Fin 3, z ∈ siteVertices (skeleton triangle) p := fun z => by
    rw [h]
    exact Finset.mem_coe.mpr (Finset.mem_univ z)
  rcases p with x | ⟨e, he⟩
  · have h0 : (0 : Fin 3) = x := hmem 0
    have h1 : (1 : Fin 3) = x := hmem 1
    exact absurd (h0.trans h1.symm) (by decide)
  · induction e using Sym2.ind with
    | _ a b =>
      have key : ∀ z : Fin 3, z = a ∨ z = b := fun z => Sym2.mem_iff.mp (hmem z)
      clear he hmem h
      revert a b
      decide

/-- The triangle has no place in the graph of its vertices and edges, at its own vertices. -/
theorem not_exists_pos_triangle :
    ¬∃ pos : sites {3} triangle → Fin 3 ⊕ (skeleton triangle).edgeSet, ∀ t : sites {3} triangle,
      siteVertices (skeleton triangle) (pos t) = ((t : Finset (Fin 3)) : Set (Fin 3)) := by
  rintro ⟨pos, hpos⟩
  exact siteVertices_ne_univ _ (hpos ⟨Finset.univ, (sites_three_triangle _).mpr rfl⟩)

/-- The disk of radius `0` about a vertex of the triangle does not hold the triangle, which has
vertices other than this one. -/
theorem siteDisk_triangle_zero (v : Fin 3) (t : sites {3} triangle) :
    t ∉ siteDisk {3} triangle v 0 := by
  obtain ⟨t, ht⟩ := t
  rw [mem_siteDisk]
  simp only [Nat.cast_zero, nonpos_iff_eq_zero, SimpleGraph.edist_eq_zero_iff]
  rw [(sites_three_triangle t).mp ht]
  revert v
  decide

/-- The disk of radius `1` about a vertex of the triangle holds the triangle. -/
theorem siteDisk_triangle_one (v : Fin 3) (t : sites {3} triangle) :
    t ∈ siteDisk {3} triangle v 1 := by
  rw [mem_siteDisk]
  intro x _
  rw [Nat.cast_one, SimpleGraph.edist_le_one_iff_adj_or_eq]
  by_cases hvx : v = x
  · exact Or.inr hvx
  · exact Or.inl ⟨hvx, Finset.insert_nonempty _ _⟩

/-- On the triangle with a qubit on the triangle, a `0`-local Hamiltonian is a multiple of the
identity: the disks of radius `0` do not hold the triangle. -/
theorem exists_eq_smul_one_of_isSiteLocal_triangle_zero
    (H : EuclideanSpace ℂ (sites {3} triangle → Fin 2) →L[ℂ]
      EuclideanSpace ℂ (sites {3} triangle → Fin 2))
    (hH : IsSiteLocal 2 {3} triangle 0 H) : ∃ a : ℂ, H = a • 1 := by
  obtain ⟨N, h, hh, rfl⟩ := hH
  have key : ∀ j, ∃ a : ℂ, h j = a • 1 := by
    intro j
    obtain ⟨v, A, hA⟩ := hh j
    have hempty : IsEmpty (siteDisk {3} triangle v 0) :=
      ⟨fun t => siteDisk_triangle_zero v t.1 t.2⟩
    refine ⟨A default default, ?_⟩
    rw [hA, ← localOpOn_smul_one (L := fun _ => Fin 2)]
    congr 1
    ext x y
    rw [Subsingleton.elim x default, Subsingleton.elim y default]
    simp
  choose a ha using key
  refine ⟨∑ j, a j, ?_⟩
  simp only [ha]
  exact (Finset.sum_smul ..).symm

/-- The sum of the terms of the product state on the triangle, with a qubit on the triangle, is
`1`-local, though the triangle has no place in the graph, and it is not `0`-local: it is no
multiple of the identity, the state `0` of the qubit having energy `0` and the state `1`
another energy. -/
theorem isSiteLocal_one_and_not_zero_productTerm_triangle :
    IsSiteLocal 2 {3} triangle 1 (sumLocalTerms 2 {3} triangle (productTerm {3} triangle)) ∧
      ¬IsSiteLocal 2 {3} triangle 0
        (sumLocalTerms 2 {3} triangle (productTerm {3} triangle)) := by
  refine ⟨isSiteLocal_sumLocalTerms _ fun s hs => if_neg hs, fun hH => ?_⟩
  obtain ⟨a, ha⟩ := exists_eq_smul_one_of_isSiteLocal_triangle_zero _ hH
  have h0 := sumLocalTerms_productTerm_single {3} triangle 0
  have h1 := sumLocalTerms_productTerm_single {3} triangle (fun _ => 1)
  rw [ha] at h0 h1
  rw [(productEnergy_eq_zero_iff {3} triangle 0).mpr rfl] at h0
  have e0 := congrArg (fun ψ : EuclideanSpace ℂ (sites {3} triangle → Fin 2) => ψ.ofLp 0) h0
  have e1 := congrArg (fun ψ : EuclideanSpace ℂ (sites {3} triangle → Fin 2) =>
    ψ.ofLp (fun _ => 1)) h1
  simp at e0 e1
  rw [e0] at e1
  have hne : productEnergy {3} triangle (fun _ => 1) ≠ 0 := fun h => by
    have h' := congrFun ((productEnergy_eq_zero_iff {3} triangle _).mp h)
      ⟨Finset.univ, (sites_three_triangle _).mpr rfl⟩
    exact absurd h' (by decide)
  exact hne (by exact_mod_cast e1.symm)

/-! ### The radius on a closed surface -/

/-- With a qubit on each edge, a `0`-local Hamiltonian of any complex is a multiple of the
identity: an edge has two vertices, so the disks of radius `0` hold no edge. -/
theorem exists_eq_smul_one_of_isSiteLocal_two_zero (K : AbstractSimplicialComplex (Fin n))
    (H : EuclideanSpace ℂ (sites {2} K → Fin 2) →L[ℂ] EuclideanSpace ℂ (sites {2} K → Fin 2))
    (hH : IsSiteLocal 2 {2} K 0 H) : ∃ a : ℂ, H = a • 1 := by
  obtain ⟨N, h, hh, rfl⟩ := hH
  have key : ∀ j, ∃ a : ℂ, h j = a • 1 := by
    intro j
    obtain ⟨v, A, hA⟩ := hh j
    have hempty : IsEmpty (siteDisk {2} K v 0) := ⟨fun t => by
      have h2 : ((t : sites {2} K) : Finset (Fin n)).card = 2 := (mem_sites.1 t.1.2).2
      have hsub : ((t : sites {2} K) : Finset (Fin n)) ⊆ {v} := fun x hx => by
        have h0 := mem_siteDisk.1 t.2 x hx
        rw [Nat.cast_zero, nonpos_iff_eq_zero, SimpleGraph.edist_eq_zero_iff] at h0
        exact Finset.mem_singleton.2 h0.symm
      have h1 := Finset.card_le_card hsub
      rw [h2, Finset.card_singleton] at h1
      omega⟩
    refine ⟨A default default, ?_⟩
    rw [hA, ← localOpOn_smul_one (L := fun _ => Fin 2)]
    congr 1
    ext x y
    rw [Subsingleton.elim x default, Subsingleton.elim y default]
    simp
  choose a ha using key
  refine ⟨∑ j, a j, ?_⟩
  simp only [ha]
  exact (Finset.sum_smul ..).symm

/-- On the boundary of the tetrahedron, with a qubit on each edge, the Hamiltonian of the
product-state schema is `1`-local and not `0`-local: the all-`0` configuration has energy `0`
and the all-`1` configuration another energy. -/
theorem isSiteLocal_one_and_not_zero_productSchema_tetrahedron :
    IsSiteLocal 2 {2} (AbstractSimplicialComplex.simplexBoundaryB 2) 1
        ((productSchema {2}).hamiltonian (AbstractSimplicialComplex.simplexBoundaryB 2)) ∧
      ¬IsSiteLocal 2 {2} (AbstractSimplicialComplex.simplexBoundaryB 2) 0
        ((productSchema {2}).hamiltonian (AbstractSimplicialComplex.simplexBoundaryB 2)) := by
  refine ⟨(productSchema {2}).isSiteLocal_hamiltonian _, fun hH => ?_⟩
  obtain ⟨a, ha⟩ := exists_eq_smul_one_of_isSiteLocal_two_zero _ _ hH
  rw [productSchema_hamiltonian {2} isSurfaceComplex_tetrahedron,
    ← sumLocalTerms_productTerm] at ha
  have h0 := sumLocalTerms_productTerm_single {2} (AbstractSimplicialComplex.simplexBoundaryB 2) 0
  have h1 := sumLocalTerms_productTerm_single {2} (AbstractSimplicialComplex.simplexBoundaryB 2)
    fun _ => 1
  rw [ha] at h0 h1
  rw [(productEnergy_eq_zero_iff {2} _ 0).mpr rfl] at h0
  have e0 := congrArg (fun ψ : EuclideanSpace ℂ
    (sites {2} (AbstractSimplicialComplex.simplexBoundaryB 2) → Fin 2) => ψ.ofLp 0) h0
  have e1 := congrArg (fun ψ : EuclideanSpace ℂ
    (sites {2} (AbstractSimplicialComplex.simplexBoundaryB 2) → Fin 2) => ψ.ofLp fun _ => 1) h1
  simp at e0 e1
  rw [e0] at e1
  have hne : productEnergy {2} (AbstractSimplicialComplex.simplexBoundaryB 2) (fun _ => 1) ≠ 0 :=
    fun h => by
      have hedge : ({0, 1} : Finset (Fin 4)) ∈
          sites {2} (AbstractSimplicialComplex.simplexBoundaryB 2) :=
        mem_sites.2 ⟨AbstractSimplicialComplex.mem_faces_simplexBoundary.2
          ⟨Finset.insert_nonempty _ _, by decide⟩, by decide⟩
      exact (show (1 : Fin 2) ≠ 0 by decide)
        (congrFun ((productEnergy_eq_zero_iff {2} _ _).mp h) ⟨_, hedge⟩)
  exact hne (by exact_mod_cast e1.symm)

end HamiltonianSchema.Test

end Quantum
