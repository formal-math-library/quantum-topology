/-
Tests for the CW structure of a sphere as the boundary of a simplex.
-/
import Canon.Lemmas.Links2.SphereCells
import Canon.Published2.SphereCells
import Canon.Published2.TriangulationCells.Basic.Sanity

/-!
# Tests for spheres as boundaries of simplices

* Every sphere has a CW structure of this kind, and only one up to a homeomorphism of the sphere.
* The number of its cells of dimension `k` is that of the faces of this dimension of a simplex with
  `n + 2` vertices.
* The circle has another CW structure, with six vertices: the barycentric subdivision.
-/

namespace Published2.SphereCells.Sanity

open Metric Set Topology

variable {n : ℕ}

/-- Every sphere has the CW structure of the boundary of a simplex. -/
theorem isSimplexBoundary_cwComplex (n : ℕ) :
    letI := (Manifold.sphereTriangulation n).cwComplex
    IsSimplexBoundary n :=
  ⟨Manifold.sphereTriangulation n, fun _ => Iff.rfl,
    TriangulationCells.Sanity.isCellStructure_cwComplex _⟩

/-- The cells of dimension `k` are as many as the faces of this dimension of a simplex with `n + 2`
vertices. -/
theorem card_cell [CWComplex (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))]
    (h : IsSimplexBoundary n) {k : ℕ} (hk : k ≤ n) :
    Nat.card (RelCWComplex.cell (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) k) =
      (n + 2).choose (k + 1) := by
  obtain ⟨T, hT, hc⟩ := h
  obtain ⟨e, -⟩ := hc k
  have hN := numVertices_eq T hT
  have h1 (s : Finset (Fin T.numVertices)) :
      s ∈ T.complex.faces ∧ s.card = k + 1 ↔ s ∈ Finset.univ.powersetCard (k + 1) := by
    rw [hT, Finset.mem_powersetCard_univ, and_iff_right_iff_imp]
    refine fun hs => ⟨Finset.card_pos.1 (by omega), fun hs' => ?_⟩
    rw [hs', Finset.card_univ, Fintype.card_fin] at hs
    omega
  rw [Nat.card_congr e, Nat.card_congr (Equiv.subtypeEquivRight h1), Nat.card_eq_fintype_card,
    Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, hN]

/-- There are no cells of dimension greater than `n`. -/
theorem isEmpty_cell [CWComplex (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))]
    (h : IsSimplexBoundary n) {k : ℕ} (hk : n < k) :
    IsEmpty (RelCWComplex.cell (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) k) := by
  obtain ⟨T, hT, hc⟩ := h
  obtain ⟨e, -⟩ := hc k
  refine ⟨fun c => ((hT _).1 (e c).2.1).2 (Finset.eq_univ_of_card _ ?_)⟩
  have h1 := Finset.card_le_univ (e c).1
  rw [Fintype.card_fin, (e c).2.2, numVertices_eq T hT] at h1
  rw [Fintype.card_fin, (e c).2.2, numVertices_eq T hT]
  omega

/-- There is only one CW structure of this kind up to homeomorphisms of the sphere. -/
theorem exists_homeomorph_of_isSimplexBoundary
    (c c' : CWComplex (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)))
    (h : @IsSimplexBoundary n c) (h' : @IsSimplexBoundary n c') :
    ∃ φ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ≃ₜ
        sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      ∀ k (e : c.cell k), ∃ e' : c'.cell k,
        φ '' (c.map k e '' ball 0 1) = c'.map k e' '' ball 0 1 := by
  obtain ⟨T, hT, hc⟩ := h
  obtain ⟨T', hT', hc'⟩ := h'
  obtain ⟨φ, hφ⟩ := exists_homeomorph hT hT'
  refine ⟨φ, fun k e => ?_⟩
  obtain ⟨f, hf⟩ := hc k
  obtain ⟨f', hf'⟩ := hc' k
  obtain ⟨s', hs'⟩ := hφ k (f e)
  refine ⟨f'.symm s', ?_⟩
  have h1 := hf e
  have h2 := hf' (f'.symm s')
  rw [f'.apply_symm_apply] at h2
  exact (congrArg (φ '' ·) h1).trans (hs'.trans h2.symm)

/-- The barycentric subdivision is a CW structure of the circle with six vertices, and not that of
the boundary of a triangle. -/
theorem exists_not_isSimplexBoundary :
    ∃ c : CWComplex (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1)),
      Nat.card (c.cell 0) = 6 ∧ ¬ @IsSimplexBoundary 1 c := by
  obtain ⟨S, b, -⟩ :=
    TriangulationCells.Sanity.exists_isBarycentricSubdivision (Manifold.sphereTriangulation 1)
  have h : Nat.card (S.cwComplex.cell 0) = 6 := by
    have h1 : S.numVertices = 6 := by
      have h2 := Nat.card_congr b
      rw [Nat.card_fin] at h2
      rw [h2]
      change Nat.card {s : Finset (Fin 3) // s.Nonempty ∧ s ≠ Finset.univ} = 6
      rw [Nat.card_eq_fintype_card]
      decide
    let f (v : Fin S.numVertices) : S.Simplex 0 := ⟨{v}, S.singleton_mem v, Finset.card_singleton v⟩
    have hf : Function.Bijective f := by
      refine ⟨fun v w h => Finset.singleton_injective (congrArg Subtype.val h), fun s => ?_⟩
      obtain ⟨v, hv⟩ := Finset.card_eq_one.1 s.2.2
      exact ⟨v, Subtype.ext hv.symm⟩
    exact (Nat.card_congr (Equiv.ulift.trans (Equiv.ofBijective f hf).symm)).trans
      ((Nat.card_fin _).trans h1)
  refine ⟨S.cwComplex, h, fun h' => ?_⟩
  let := S.cwComplex
  have h1 := card_cell h' (Nat.zero_le 1)
  exact absurd (h.symm.trans h1) (by decide)

end Published2.SphereCells.Sanity
