/-
Tests for the boundary matrices with local coefficients.
-/
import Canon.Lemmas.Links2.LocalCoefficients.Simplicial
import Canon.Lemmas.Triangulation.TwistedFace
import Canon.Published2.LocalCoefficients.BoundaryMatrix
import Canon.Published2.LocalCoefficients.OfRepresentation

/-!
# Tests for the boundary matrices with local coefficients

* The matrix acts on coordinates as the boundary does on chains, and two successive matrices have
  the product zero.
* The entries: for the `i`-th face the sign `(-1) ^ i` times the matrix of the transport.
* For the local system of a representation it is the matrix `TriangulationB.twistedBoundary`.
-/

namespace Published2.BoundaryMatrixSanity

open CategoryTheory LocalCoefficients TriangulatedSpace

universe u v w t

variable {R : Type v} [CommRing R] {X : Type u} [TopologicalSpace X] (L : LocalSystem.{u, v, w} R X)
  (T : TriangulationB X) {ι : Type t}
  (b : ∀ v : Fin T.numVertices, Module.Basis ι R (L.obj ⟨T.vertex v⟩))

/-- The coordinates of a chain for bases of the fibres over the vertices. -/
noncomputable def coords {n : ℕ} (c : SimplicialChain L T n) (p : T.Simplex n × ι) : R :=
  (b (p.1.vertex 0)).repr (c p.1) p.2

/-- A chain is the sum of the simplices with the basis vectors as coefficients, multiplied by its
coordinates. -/
theorem sum_coords_smul_single [Fintype ι] {n : ℕ} (c : SimplicialChain L T n) :
    ∑ q : T.Simplex n × ι, coords L T b c q •
      (DFinsupp.single q.1 (b (q.1.vertex 0) q.2) : SimplicialChain L T n) = c := by
  refine DFinsupp.ext fun s => ?_
  rw [Fintype.sum_prod_type, DFinsupp.finsetSum_apply, Finset.sum_eq_single s]
  · simp only [DFinsupp.finsetSum_apply, DFinsupp.smul_apply, DFinsupp.single_eq_same]
    exact (b (s.vertex 0)).sum_repr (c s)
  · intro t _ ht
    simp [DFinsupp.finsetSum_apply, DFinsupp.single_eq_of_ne ht.symm]
  · exact fun h => absurd (Finset.mem_univ s) h

/-- The matrix acts on the coordinates as the boundary does on the chains. -/
theorem coords_simplicialBoundary [Fintype ι] {n : ℕ} (c : SimplicialChain L T (n + 1)) :
    coords L T b (simplicialBoundary L T n c) =
      (boundaryMatrix L T b n).mulVec (coords L T b c) := by
  ext p
  conv_lhs => rw [← sum_coords_smul_single L T b c, map_sum]
  simp only [coords, DFinsupp.finsetSum_apply, map_smul, map_sum, DFinsupp.smul_apply,
    Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun q _ => mul_comm _ _

/-- Two successive boundary matrices have the product zero. -/
theorem boundaryMatrix_mul_boundaryMatrix [Fintype ι] (n : ℕ) :
    boundaryMatrix L T b n * boundaryMatrix L T b (n + 1) = 0 := by
  ext p r
  refine (congrFun (coords_simplicialBoundary L T b (simplicialBoundary L T (n + 1)
    (DFinsupp.single r.1 (b (r.1.vertex 0) r.2)))) p).symm.trans ?_
  rw [simplicialBoundary_simplicialBoundary]
  simp [coords]

/-- The entries at the `i`-th face of a simplex. -/
theorem boundaryMatrix_face {n : ℕ} (s : T.Simplex (n + 1)) (i : Fin (n + 2)) (j k : ι) :
    boundaryMatrix L T b n (s.face i, k) (s, j) = (-1) ^ (i : ℕ) *
      (b ((s.face i).vertex 0)).repr (L.map
        (FundamentalGroupoid.fromPath (.mk (T.edgePath (first_pair_mem_faces s i))))
          (b (s.vertex 0) j)) k := by
  classical
  change (b ((s.face i).vertex 0)).repr (simplicialBoundary L T n (DFinsupp.single s _) _) k = _
  rw [simplicialBoundary_single, DFinsupp.finsetSum_apply, Finset.sum_eq_single i]
  · rw [DFinsupp.smul_apply, DFinsupp.single_eq_same, map_zsmul]
    simp
  · intro j _ hj
    rw [DFinsupp.smul_apply, DFinsupp.single_eq_of_ne, smul_zero]
    refine fun h => hj (s.vertex.injective ?_)
    exact ((Finset.erase_inj s.1 (s.vertex_mem j)).1 (congrArg Subtype.val h.symm))
  · exact fun h => absurd (Finset.mem_univ i) h

/-- The entries at the simplices that are no faces are zero. -/
theorem boundaryMatrix_of_ne {n : ℕ} (s : T.Simplex (n + 1)) (p : T.Simplex n)
    (hp : ∀ i, s.face i ≠ p) (j k : ι) : boundaryMatrix L T b n (p, k) (s, j) = 0 := by
  classical
  change (b (p.vertex 0)).repr (simplicialBoundary L T n (DFinsupp.single s _) _) k = _
  rw [simplicialBoundary_single, DFinsupp.finsetSum_apply, Finset.sum_eq_zero, map_zero,
    Finsupp.zero_apply]
  intro i _
  rw [DFinsupp.smul_apply, DFinsupp.single_eq_of_ne (hp i).symm, smul_zero]

/-- A representation by matrices, as a representation on column vectors. -/
noncomputable def ofMatrices {F G : Type*} [Field F] [Group G] {r : ℕ}
    (ρ : G →* Matrix.GeneralLinearGroup (Fin r) F) : Representation F G (Fin r → F) :=
  ((Matrix.toLinAlgEquiv' (R := F) (n := Fin r) : _ →* _).comp (Units.coeHom _)).comp ρ

/-- For the local system of a representation of the fundamental group, with the standard basis in
every fibre, the matrix is the one of the twisted chain complex. -/
theorem boundaryMatrix_ofRepresentation {F : Type v} [Field F] {x₀ : X} {r : ℕ}
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x)
    (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin r) F) (n : ℕ) :
    boundaryMatrix (ofRepresentation γ (ofMatrices ρ)) T (fun _ => Pi.basisFun F (Fin r)) n =
      T.twistedBoundary ρ γ n := by
  ext ⟨p, k⟩ ⟨s, j⟩
  by_cases h : ∃ i, s.face i = p
  · obtain ⟨i, rfl⟩ := h
    refine (boundaryMatrix_face _ T _ s i j k).trans ?_
    rw [T.twistedBoundary_apply_of_erase_eq ρ γ n (s.face i, k) (s, j) (s.vertex_mem i) rfl,
      s.card_filter_lt_vertex i, T.edgeLoop_of_mem γ (first_pair_mem_faces s i)]
    let g : FundamentalGroup X x₀ := FundamentalGroupoid.fromPath (γ (T.vertex (s.vertex 0))) ≫
      FundamentalGroupoid.fromPath (.mk (T.edgePath (first_pair_mem_faces s i))) ≫
        Groupoid.inv (FundamentalGroupoid.fromPath (γ (T.vertex ((s.face i).vertex 0))))
    have hg : g = FundamentalGroup.fromPath (((γ (T.vertex (s.vertex 0))).trans
        (.mk (T.edgePath (first_pair_mem_faces s i)))).trans
          (γ (T.vertex ((s.face i).vertex 0))).symm) := (Category.assoc _ _ _).symm
    rw [← hg]
    change _ * ((ρ g).1.mulVec (Pi.basisFun F (Fin r) j)) k = _
    simp
  · refine (boundaryMatrix_of_ne _ T _ s p (not_exists.1 h) j k).trans ?_
    refine (Finset.sum_eq_zero fun v hv => if_neg fun hvp => h ?_).symm
    rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin s.1 s.2.2] at hv
    obtain ⟨i, rfl⟩ := hv
    exact ⟨i, Subtype.ext hvp⟩

end Published2.BoundaryMatrixSanity
