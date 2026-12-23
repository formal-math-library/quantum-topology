import Canon.Other.Proofs.Lemmas.TQFT.BHMV.AnnulusHone
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.BigCrossing
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.CrossingParity
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.DiscTriangular
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.FlatPosition
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.RegionColourings
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.RegionLine
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.TriangularBasis

/-!
# The eigenbasis indexed by the colourings of a dual spine

The crossing numbers of the flat diagrams of even class with a pants decomposition correspond to
the even colourings of a dual spine: they are even, and the admissibility at the vertices is the
admissibility round the pieces. So the reductions of the diagrams round the pieces and a bound on
the dimension give a basis indexed by the colourings, in which the curves act diagonally.

## Main results

* `Canon.exists_colouring_basis`
-/

noncomputable section

open Set Function Module
open scoped Manifold ContDiff

namespace Canon

open Skein.Encircling (loopEigen)

/-- A basis indexed by the even admissible colourings of a dual spine in which the operators of the
curves are diagonal, if the dimension is at least the number of colourings. -/
theorem exists_colouring_basis {K : Type*} [Field K] {A : Kˣ} {N : ℕ} (hN : Odd N) (hN3 : 3 ≤ N)
    (hA : IsPrimitiveRoot (A : K) N) {g : ℕ} (hg : 1 ≤ g)
    {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
    [IsManifold (𝓡 2) ∞ F] [T2Space F] [CompactSpace F] (o : ManifoldOrientation (𝓡 2) F)
    {c : F × openUnitInterval → standardHandlebodyUnion [g]}
    (hc : IsBoundaryCollar (Skein.thickeningOrientation o) (standardHandlebodyOrientation [g]) c)
    {P : SimpleDiagram (𝓡 2) F} (hP : P.IsPantsDecomposition)
    {d : Fin P.numComponents → openUnitDisc → standardHandlebodyUnion [g]}
    (hd : ∀ i, IsMeridianDisc hc (P.component i) (d i))
    (Γ : EmbeddedTrivalentGraph (standardHandlebodyUnion [g]))
    (hΓ : IsDeformationRetract Γ.carrier) (φ : Fin P.numComponents ≃ Fin Γ.numEdges)
    (hdual : Γ.IsDualTo d φ) {b : Fin P.numComponents → ℝ × ℝ → F}
    (hb : ∀ i, IsAnnularBand (𝓡 2) (b i) ∧ ∀ t, b i (t, 0) = P.component i t)
    (hbd : Pairwise (Disjoint on fun i => Set.range (b i)))
    (hlow : Nat.card {σ : Fin Γ.numEdges → ℕ // Γ.IsEvenAdmissibleColouring N σ} ≤
      finrank K (bhmvStateSpace K A [g])) :
    ∃ u : Basis {σ : Fin Γ.numEdges → ℕ // Γ.IsEvenAdmissibleColouring N σ} K
        (bhmvStateSpace K A [g]),
      (∀ σ, σ.1 = 0 → u σ = bhmvStateSpace.vector K A (FramedLink.emptyLink _ _)) ∧
        ∀ i, ∃ T, IsTQFTOperator hc (P.component i).flatLift T ∧
          ∀ σ, T (u σ) = loopEigen A (σ.1 (φ i)) • u σ := by
  classical
  have hn : 2 ≤ g → 1 < P.numComponents := fun hg2 => by
    have := Γ.numEdges_add_one hΓ hg2
    have := Γ.numVertices_add_two hΓ hg2
    have : P.numComponents = Γ.numEdges := by simpa using Fintype.card_congr φ
    omega
  have : Nonempty F := by
    rcases Nat.lt_or_ge g 2 with hg1 | hg2
    · obtain rfl : g = 1 := by omega
      exact ⟨P.component (φ.symm ⟨0, by
        rw [(Γ.numVertices_eq_zero_and_numEdges_eq_one hΓ).2]; exact Nat.one_pos⟩) 0⟩
    · exact ⟨P.component ⟨0, by have := hn hg2; omega⟩ 0⟩
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) F
  have := BHMVPlanar.pathConnectedSpace_of_collar hc
  let S : Finset (Fin P.numComponents → ℕ) := (Fintype.piFinset fun _ => Finset.range N).filter
    fun m => Γ.IsEvenAdmissibleColouring N (m ∘ φ.symm)
  have hS : ∀ m, m ∈ S ↔ Γ.IsEvenAdmissibleColouring N (m ∘ φ.symm) := fun m => by
    refine ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2 ⟨?_, h⟩⟩
    refine Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 ?_
    have := (h.2.1 (φ i)).2
    rw [comp_apply, φ.symm_apply_apply] at this
    omega
  have hgood : ∀ m ∈ S, ∀ i, Even (m i) ∧ m i ≤ N - 2 := fun m hm i => by
    simpa using ((hS m).1 hm).2.1 (φ i)
  have h0 : (0 : Fin P.numComponents → ℕ) ∈ S :=
    (hS 0).2 ⟨⟨hN3, hN⟩, fun e => ⟨Even.zero, Nat.zero_le _⟩,
      fun v k _ _ => by simp [IsAdmissibleTriple]⟩
  let e : {σ : Fin Γ.numEdges → ℕ // Γ.IsEvenAdmissibleColouring N σ} ≃ S :=
    { toFun := fun σ => ⟨σ.1 ∘ φ, (hS _).2 (by
        simpa [comp_assoc] using σ.2)⟩
      invFun := fun m => ⟨m.1 ∘ φ.symm, (hS _).1 m.2⟩
      left_inv := fun σ => Subtype.ext (by simp [comp_assoc])
      right_inv := fun m => Subtype.ext (by simp [comp_assoc]) }
  have hbad : ∀ L, L.IsTransverseFlat P → collarSigns c L = 1 →
      (∀ i, Even (crossingNumbers P L i) ∧ crossingNumbers P L i ≤ N - 2) →
      crossingNumbers P L ∉ S → collarVector hc K A (SkeinModule.mk _ K A L) ∈
        crossingSpan hc K A P 1 (· < crossingNumbers P L) := fun L hL hσ hev hout => by
    have hno : ¬ Γ.IsEvenAdmissibleColouring N (crossingNumbers P L ∘ φ.symm) :=
      fun h => hout ((hS _).2 h)
    rcases Nat.lt_or_ge g 2 with hg1 | hg2
    · obtain rfl : g = 1 := by omega
      obtain ⟨hV, -⟩ := Γ.numVertices_eq_zero_and_numEdges_eq_one hΓ
      exact absurd ⟨⟨hN3, hN⟩, fun e => hev _,
        fun v => absurd v.2 (by omega)⟩ hno
    · rw [Γ.isEvenAdmissibleColouring_iff_sides hg2 o hc hP hd hΓ φ hdual hb hbd] at hno
      simp only [not_and, not_forall] at hno
      obtain ⟨q, hq, hqs, hadm⟩ := hno ⟨hN3, hN⟩ fun e => hev _
      exact hσ ▸ hP.mem_crossingSpan_of_not_isAdmissibleTriple hc (hn hg2) hd hN hN3 hA hb hbd
        hL hev hq hqs (by simpa using hadm)
  obtain ⟨u, hu0, hu⟩ := exists_basis_of_crossingSpan hN hN3 hA hc P d hd S hgood h0
    (collarVector_mk_mem_crossingSpan_collarSigns finrank_euclideanSpace_fin hc K A
      (fun j => (hb j).1) (fun j => (hb j).2) hbd)
    (fun L hL hσ i => (hd i).even_ncard_shadow_inter o hL.1 (hL.2 i) (congrFun hσ))
    (fun i T hT L hL hσ => hσ ▸ IsMeridianDisc.apply_sub_smul_mem_crossingSpan_of_isTransverseFlat
      hb hbd (hd i) hT hL)
    (fun i _ hL => collarVector_mem_crossingSpan_of_le_crossingNumbers hc
      finrank_euclideanSpace_fin hN hN3 hA (fun j => (hb j).1) (fun j => (hb j).2) hbd i hL)
    hbad
    (fun m hm => by
      rcases Nat.lt_or_ge g 2 with hg1 | hg2
      · obtain rfl : g = 1 := by omega
        have hn : P.numComponents = 1 := by
          rw [← (Γ.numVertices_eq_zero_and_numEdges_eq_one hΓ).2]
          simpa using Fintype.card_congr φ
        exact hP.exists_vector_span_of_isPrimitiveRoot hn hc hd hN hN3 hA m
      · exact hP.exists_vector_span_of_one_lt hc (hn hg2) hd (neg_sq_sub_inv_sq_ne_zero hN hN3 hA)
          m 1)
    (by rwa [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe] at hlow)
  refine ⟨u.reindex e.symm, fun σ hσ => ?_, fun i => ?_⟩
  · rw [Basis.reindex_apply, Equiv.symm_symm, show e σ = ⟨0, h0⟩ from
      Subtype.ext (by show σ.1 ∘ φ = 0; rw [hσ]; rfl)]
    exact hu0
  · obtain ⟨T, hT, hTu⟩ := hu i
    refine ⟨T, hT, fun σ => ?_⟩
    rw [Basis.reindex_apply, Equiv.symm_symm]
    exact hTu (e σ)

end Canon
