/-
Tests for unknottedness certificates.
-/
import Canon.Published3.NormalSurface.UnknottednessCertificate
import Canon.Lemmas.Links3.NormalSurface.SolidTorus

/-!
# Tests for `Published3.NormalSurface.IsUnknottednessCertificate`

* Two meridian discs of a triangulated solid torus are certificates: the solid torus is the exterior
  of a trivial knot, whose meridian runs once round the solid torus.
* The disc is no certificate when the marked curve bounds a disc in the solid torus, nor are discs
  that cross each other.
* The Euler characteristic of a vertex link in a triangulated 3-sphere is `2`.
-/

namespace Published3.NormalSurface

open Finset _root_.NormalSurface

variable {n : ℕ}

/-- The cells in a face, when the tetrahedra and the discs are listed. -/
theorem cellCount_discVector {𝒯 : Finset (Finset (Fin n))} (h : ∀ t ∈ 𝒯, t.card = 4)
    (L : List (Finset (Fin n) × Fin 7)) (A : Finset (Fin n)) :
    cellCount (facetComplex 𝒯) (discVector (facetComplex 𝒯) L) A =
      (∑ i ∈ 𝒯 ×ˢ univ with A ⊆ i.1 ∧ (A ∩ discCut i.1 i.2).Nonempty ∧
        (A \ discCut i.1 i.2).Nonempty, if i ∈ L then (1 : ℤ) else 0) / #{s ∈ 𝒯 | A ⊆ s} := by
  classical
  unfold cellCount
  congr 1
  · refine Finset.sum_bij (fun i _ => (i.1.1, i.2)) ?_ ?_ ?_ fun _ _ => rfl
    · rintro ⟨s, k⟩ hi
      rw [mem_filter] at hi ⊢
      exact ⟨mem_product.2 ⟨(mem_facetComplex_card_four h).1 s.2, mem_univ _⟩, hi.2⟩
    · rintro ⟨s, k⟩ _ ⟨s', k'⟩ _ hi
      simp only [Prod.mk.injEq] at hi
      exact Prod.ext (Subtype.ext hi.1) hi.2
    · rintro ⟨s, k⟩ hi
      rw [mem_filter, mem_product] at hi
      exact ⟨(⟨s, (mem_facetComplex_card_four h).2 hi.1.1⟩, k),
        mem_filter.2 ⟨mem_univ _, hi.2⟩, rfl⟩
  · rw [Nat.cast_inj]
    refine Finset.card_bij (fun s _ => s.1) ?_ (fun _ _ _ _ => Subtype.ext) ?_
    · intro s hs
      exact mem_filter.2 ⟨(mem_facetComplex_card_four h).1 s.2, (mem_filter.1 hs).2⟩
    · intro s hs
      exact ⟨⟨s, (mem_facetComplex_card_four h).2 (mem_filter.1 hs).1⟩,
        mem_filter.2 ⟨mem_univ _, (mem_filter.1 hs).2⟩, rfl⟩

/-- The Euler characteristic, when the tetrahedra and the discs are listed. -/
theorem eulerChar_discVector {𝒯 : Finset (Finset (Fin n))} (h : ∀ t ∈ 𝒯, t.card = 4)
    (L : List (Finset (Fin n) × Fin 7)) :
    eulerChar (facetComplex 𝒯) (discVector (facetComplex 𝒯) L) =
      ∑ A : Finset (Fin n) with A.Nonempty ∧ ((∃ t ∈ 𝒯, A ⊆ t) ∨ ∃ v, A = {v}),
        (-1) ^ A.card * ((∑ i ∈ 𝒯 ×ˢ univ with A ⊆ i.1 ∧ (A ∩ discCut i.1 i.2).Nonempty ∧
          (A \ discCut i.1 i.2).Nonempty, if i ∈ L then (1 : ℤ) else 0) / #{s ∈ 𝒯 | A ⊆ s}) :=
  Finset.sum_congr (by ext A; simp only [mem_filter, mem_facetComplex]) fun A _ =>
    congrArg _ (cellCount_discVector h L A)

/-- A meridian disc of a solid torus is an unknottedness certificate for the trivial knot whose
exterior the solid torus is: the meridian of this knot runs once round the solid torus. -/
theorem isUnknottednessCertificate_meridianDisc :
    IsUnknottednessCertificate solidTorus ringCore (discVector solidTorus meridianDisc) := by
  refine ⟨isMinimalVertexSolution_meridianDisc, fun s k l hk hl h h' => ?_, ?_, ?_⟩
  · have hd : ∀ p ∈ meridianDisc, ∀ q ∈ meridianDisc, p.1 = q.1 → 4 ≤ p.2 → 4 ≤ q.2 →
        p.2 = q.2 := by decide +kernel
    exact hd (s.1, k) (by_contra fun hn => h (if_neg hn)) (s.1, l)
      (by_contra fun hn => h' (if_neg hn)) rfl hk hl
  · exact (eulerChar_discVector card_ringTets meridianDisc).trans (by decide +kernel)
  · rw [Finset.sum_congr rfl fun e _ => cellCount_discVector card_ringTets meridianDisc e]
    decide +kernel

/-- Another meridian disc of the solid torus, which meets a tetrahedron in a triangle and a square.
-/
theorem isUnknottednessCertificate_windingDisc :
    IsUnknottednessCertificate solidTorus ringCore (discVector solidTorus windingDisc) := by
  refine ⟨isMinimalVertexSolution_windingDisc, fun s k l hk hl h h' => ?_, ?_, ?_⟩
  · have hd : ∀ p ∈ windingDisc, ∀ q ∈ windingDisc, p.1 = q.1 → 4 ≤ p.2 → 4 ≤ q.2 →
        p.2 = q.2 := by decide +kernel
    exact hd (s.1, k) (by_contra fun hn => h (if_neg hn)) (s.1, l)
      (by_contra fun hn => h' (if_neg hn)) rfl hk hl
  · exact (eulerChar_discVector card_ringTets windingDisc).trans (by decide +kernel)
  · rw [Finset.sum_congr rfl fun e _ => cellCount_discVector card_ringTets windingDisc e]
    decide +kernel

/-- A minimal vertex solution with Euler characteristic `1` and an odd number of points on the
meridian is no certificate when squares of two types occur in one tetrahedron. -/
theorem not_isUnknottednessCertificate_crossingDisc :
    ¬IsUnknottednessCertificate solidTorus ringCore (discVector solidTorus crossingDisc) ∧
      IsMinimalVertexSolution (hakenCone solidTorus) (discVector solidTorus crossingDisc) ∧
      eulerChar solidTorus (discVector solidTorus crossingDisc) = 1 ∧
      Odd (∑ e ∈ ringCore, cellCount solidTorus (discVector solidTorus crossingDisc) e) := by
  refine ⟨fun h => ?_, isMinimalVertexSolution_crossingDisc, ?_, ?_⟩
  · have hs : ({0, 1, 5, 6} : Finset (Fin 7)) ∈ ringTets := by decide +kernel
    have h45 := h.2.1 ⟨_, (mem_facetComplex_card_four card_ringTets).2 hs⟩ 4 5 le_rfl (by decide)
      (by simp [discVector, crossingDisc]) (by simp [discVector, crossingDisc])
    exact absurd h45 (by decide)
  · exact (eulerChar_discVector card_ringTets crossingDisc).trans (by decide +kernel)
  · rw [Finset.sum_congr rfl fun e _ => cellCount_discVector card_ringTets crossingDisc e]
    decide +kernel

/-- The meridian disc is no certificate when the curve in the boundary bounds a disc in the solid
torus: the solid torus is then not the exterior of a knot in the 3-sphere. -/
theorem not_isUnknottednessCertificate_meridianDisc :
    ¬IsUnknottednessCertificate solidTorus {{0, 1}, {1, 2}, {0, 2}}
      (discVector solidTorus meridianDisc) := by
  rintro ⟨-, -, -, h⟩
  rw [Finset.sum_congr rfl fun e _ => cellCount_discVector card_ringTets meridianDisc e] at h
  exact absurd h (by decide +kernel)

/-- The link of a vertex in the boundary of a 4-simplex, which is a 3-sphere, is a sphere of four
triangles with Euler characteristic `2`. -/
theorem eulerChar_vertexLink :
    eulerChar (facetComplex (univ.powersetCard 4 : Finset (Finset (Fin 5)))) (discVector _
      [({0, 1, 2, 3}, 0), ({0, 1, 2, 4}, 0), ({0, 1, 3, 4}, 0), ({0, 2, 3, 4}, 0)]) = 2 :=
  (eulerChar_discVector (by decide +kernel) _).trans (by decide +kernel)

end Published3.NormalSurface
