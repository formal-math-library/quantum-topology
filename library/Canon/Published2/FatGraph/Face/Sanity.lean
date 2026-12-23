import Canon.AlgebraicTopology.TQFT.ChernSimons.Lattice.Classical.Sanity
import Canon.Combinatorics.RibbonGraph.BollobasRiordan.Sanity
import Canon.Published2.FatGraph.Face

/-!
# Tests for the faces and the Euler characteristic of a fat graph
-/

namespace Published2.FatGraph.FaceSanity

open Combinatorics.RibbonGraph.BollobasRiordanSanity LatticeChernSimonsSanity

variable {V L : Type*} (Γ : FatGraph V L)

/-- The faces are the plaquettes of the library. -/
theorem face_eq : Face Γ = Γ.Plaquette := rfl

/-- The Euler characteristic is that of the library. -/
theorem eulerChar_eq : eulerChar Γ = Γ.eulerChar := rfl

/-- Two links bound one face exactly when the boundary walk leads from one to the other. -/
theorem faceOf_eq_iff {i j : L} : faceOf Γ i = faceOf Γ j ↔ Γ.facePerm.SameCycle i j :=
  Sum.inl_injective.eq_iff.trans Quotient.eq

/-- The boundary of a face turns, at the end of a link, into the next link. -/
theorem faceOf_reverse_next (i : L) : faceOf Γ (Γ.reverse (Γ.next i)) = faceOf Γ i :=
  (faceOf_eq_iff Γ).2 (Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl _ _))

/-- If every vertex meets a link, then every face is bounded by a link. -/
theorem faceOf_surjective (h : ∀ x, ∃ i, Γ.target i = x) : Function.Surjective (faceOf Γ) := by
  rintro (p | ⟨x, hx⟩)
  · obtain ⟨i, rfl⟩ := Quotient.exists_rep p
    exact ⟨i, rfl⟩
  · obtain ⟨i, hi⟩ := h x
    exact absurd hi (hx i)

section RibbonGraph

/-! Let `G` be the ribbon graph with the same vertices and edges: its half-edges at a vertex are the
links that point to it, in the same cyclic order. -/

variable [Finite V] [Finite L] (G : Combinatorics.RibbonGraph V L)

/-- The faces are the boundary circles of the surface that has a disc for each vertex and a band for
each edge. -/
theorem card_face (hv : G.vert = Γ.target) (hf : G.flip = Γ.reverse) (hn : G.next = Γ.next) :
    Nat.card (Face Γ) = G.numBoundary Set.univ := by
  have h : G.next * G.flipOn Set.univ = Γ.next * Γ.facePerm * Γ.next⁻¹ := by
    ext i
    rw [Equiv.Perm.mul_apply, flipOn_univ, hf, hn]
    simp only [FatGraph.facePerm, Equiv.Perm.mul_apply, Equiv.trans_apply, Equiv.Perm.inv_def,
      Equiv.apply_symm_apply]
    rfl
  have e : {x // ∀ i, Γ.target i ≠ x} ≃ ↥(Set.range G.vert)ᶜ :=
    Equiv.subtypeEquivRight fun x => by simp [hv]
  have : Finite (Quotient (Equiv.Perm.SameCycle.setoid Γ.facePerm)) := Quotient.finite _
  rw [Combinatorics.RibbonGraph.numBoundary, ← Nat.card_coe_set_eq, ← Nat.card_congr e, h]
  refine (Nat.card_sum (α := Quotient (Equiv.Perm.SameCycle.setoid Γ.facePerm))).trans
    (congrArg (· + _) (Nat.card_congr (Quotient.congr Γ.next fun i j => ?_)))
  change _ ↔ (Γ.next * Γ.facePerm * Γ.next⁻¹).SameCycle _ _
  rw [Equiv.Perm.sameCycle_conj]
  simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply]
  exact Iff.rfl

/-- The Euler characteristic is twice the number of components minus twice the genus. -/
theorem eulerChar_eq_two_mul (hv : G.vert = Γ.target) (hf : G.flip = Γ.reverse)
    (hn : G.next = Γ.next) :
    eulerChar Γ = 2 * G.numComponentsOn Set.univ - 2 * G.genus := by
  have h := two_mul_genus G
  have h' := two_mul_card_edge G
  have hF : Nat.card Γ.Plaquette = G.numBoundary Set.univ := card_face Γ G hv hf hn
  rw [eulerChar, _root_.FatGraph.eulerChar, hF]
  omega

end RibbonGraph

/-- Values: a point and a loop on the sphere have the Euler characteristic `2`, and the graph with
two vertices and three edges on the torus has `0`. -/
theorem eulerChar_values : eulerChar point = 2 ∧ eulerChar loop = 2 ∧ eulerChar theta = 0 := by
  refine ⟨point_sphere.2.2.1, ?_, theta_eulerChar.1⟩
  have h : Nat.card loop.Plaquette = 2 := by
    rw [Nat.card_congr (plaquetteEquiv loop (by decide)), card_cycles]
    decide
  rw [eulerChar, _root_.FatGraph.eulerChar, h]
  simp

/-- The two sides of a loop on the sphere lie in different faces, and the two sides of an edge
between two vertices on the sphere in one. -/
theorem faceOf_loop_ne : faceOf loop true ≠ faceOf loop false ∧
    faceOf segment true = faceOf segment false := by
  rw [Ne, faceOf_eq_iff, faceOf_eq_iff]
  exact ⟨loop_two_plaquettes, segment_one_plaquette⟩

end Published2.FatGraph.FaceSanity
