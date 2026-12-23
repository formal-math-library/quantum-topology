import Canon.Lemmas.Links2.GluingFlag.SubdivisionSpace
import Canon.Lemmas.Links2.GluingFlag.SubdivisionVertices
import Canon.Models.DoubledTetrahedron
import Canon.Published2.GluingFlag.Subdivision

/-!
# Tests for the barycentric subdivision of a gluing of tetrahedra

The subdivision has 24 small tetrahedra in each large one, and they fill the same space: the vertex
`j` of a small tetrahedron is the barycentre of a simplex of dimension `j`.
-/

namespace Published2.GluingFlag.SubdivisionSanity

universe u

open Equiv

variable {τ : Type u} (g : TetrahedralGluing τ)

/-- A small tetrahedron meets its neighbours in the four triangles that have the same three vertices
in both. -/
theorem partner_vertexMap (F : Flag τ) (j : Fin 4) :
    (barycentricSubdivision g).partner (F, j) = (adjacent g j F, j) ∧
      (barycentricSubdivision g).vertexMap (F, j) = 1 := ⟨rfl, rfl⟩

/-- The subdivision is an ordered triangulation. -/
theorem isOrdered : (barycentricSubdivision g).IsOrdered := fun _ _ _ _ _ h => h

/-- The space of the subdivision is the space of the gluing, and the vertex `j` of a small
tetrahedron is the barycentre of the first `j + 1` vertices of its ordering. -/
theorem exists_homeomorph :
    ∃ h : (barycentricSubdivision g).space ≃ₜ g.space, ∀ (t : τ) (σ : Perm (Fin 4)) (j : Fin 4),
      ∃ b : stdSimplex ℝ (Fin 4),
        h ((barycentricSubdivision g).vertex (t, σ) j) = Quot.mk _ ⟨t, b⟩ ∧
        ∀ k, b.1 (σ k) = if k ≤ j then 1 / ((j : ℕ) + 1 : ℝ) else 0 := by
  refine ⟨subdivisionHomeo g, fun t σ j => ⟨_, rfl, fun k => ?_⟩⟩
  refine (pointOf_apply _ _ _).trans ?_
  fin_cases j <;> fin_cases k <;> simp [sortedPoint] <;> norm_num

/-- Small tetrahedra with the same vertex in the place `1` have the same edge, of which that vertex
is the barycentre. -/
theorem edge_eq_of_vertex_one {t t' : τ} {σ σ' : Perm (Fin 4)}
    (h : (barycentricSubdivision g).vertex (t, σ) 1 =
      (barycentricSubdivision g).vertex (t', σ') 1) :
    g.edge t (σ 0) (σ 1) (σ.injective.ne (by decide)) =
      g.edge t' (σ' 0) (σ' 1) (σ'.injective.ne (by decide)) :=
  edge_eq_iff.2 (eq_of_heq (Sigma.mk.inj (subdivision_vertex_eq_iff.1 h)).2)

/-- A gluing without ideal vertices has a subdivision without ideal vertices. -/
theorem not_truncated {G : TruncatedTetrahedralGluing} (h : ∀ t a, ¬ G.truncated t a)
    (F : (truncatedSubdivision G).ι) (k : Fin 4) : ¬ (truncatedSubdivision G).truncated F k :=
  fun h' => h _ _ h'.2

/-- Cutting off ideal vertices does not change the number of small tetrahedra. -/
theorem card_truncatedSubdivision (G : TruncatedTetrahedralGluing) :
    Nat.card (truncatedSubdivision G).ι = Nat.card G.ι * 24 := by
  change Nat.card (G.ι × Perm (Fin 4)) = _
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Perm (Fin 4)), Fintype.card_perm]
  rfl

/-- Every ideal vertex of a tetrahedron is an ideal vertex of six small tetrahedra, and they have no
other ideal vertices. -/
theorem card_truncated (G : TruncatedTetrahedralGluing) :
    Nat.card {p : (truncatedSubdivision G).ι × Fin 4 //
        (truncatedSubdivision G).truncated p.1 p.2} =
      Nat.card {p : G.ι × Fin 4 // G.truncated p.1 p.2} * 6 := by
  have h0 (p : Fin 4 × Perm (Fin 3)) : Perm.decomposeFin.symm p 0 = p.1 :=
    Perm.decomposeFin_symm_apply_zero p.1 p.2
  have h1 (σ : Perm (Fin 4)) : (Perm.decomposeFin σ).1 = σ 0 := by
    rw [← h0, Equiv.symm_apply_apply]
  rw [← show Nat.card (Perm (Fin 3)) = 6 by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm]; rfl, ← Nat.card_prod]
  exact Nat.card_congr
    { toFun p := (⟨(p.1.1.1, p.1.1.2 0), p.2.2⟩, (Perm.decomposeFin p.1.1.2).2)
      invFun q := ⟨((q.1.1.1, Perm.decomposeFin.symm (q.1.1.2, q.2)), 0), rfl, (h0 _).symm ▸ q.1.2⟩
      left_inv := by
        rintro ⟨⟨⟨t, σ⟩, k⟩, h⟩
        obtain rfl : k = 0 := h.1
        simp [← h1]
      right_inv := by
        rintro ⟨⟨⟨t, a⟩, h⟩, e⟩
        simp [h0] }

/-- The ideal vertices of the subdivision are the ideal vertices of the gluing. -/
theorem image_truncated (G : TruncatedTetrahedralGluing) :
    subdivisionHomeo G.toTetrahedralGluing ''
        {v | ∃ F k, (truncatedSubdivision G).truncated F k ∧
          (truncatedSubdivision G).toTetrahedralGluing.vertex F k = v} =
      {v | ∃ t a, G.truncated t a ∧ G.toTetrahedralGluing.vertex t a = v} := by
  ext v
  constructor
  · rintro ⟨_, ⟨F, _, ⟨rfl, h⟩, rfl⟩, rfl⟩
    exact ⟨F.1, F.2 0, h, (subdivisionHomeo_vertex_zero F).symm⟩
  · rintro ⟨t, a, h, rfl⟩
    have h0 : swap 0 a 0 = a := swap_apply_left 0 a
    refine ⟨_, ⟨(t, swap 0 a), 0, ⟨rfl, h0.symm ▸ h⟩, rfl⟩, ?_⟩
    exact (subdivisionHomeo_vertex_zero (t, swap 0 a)).trans (congrArg _ h0)

end Published2.GluingFlag.SubdivisionSanity
