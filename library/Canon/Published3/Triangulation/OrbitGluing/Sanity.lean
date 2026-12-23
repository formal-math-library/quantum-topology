/-
Tests for the gluing data of the quotient of an invariant triangulation.
-/
import Canon.Lemmas.Links3.Triangulation.SimplexQuotient
import Canon.Published3.Triangulation.OrbitGluing
import Mathlib.Data.Set.Card

/-!
# Tests for the gluing data of quotients

* Example: the boundary of the 4-simplex modulo a rotation of order five, a lens space glued from
  one tetrahedron. The group elements of the faces are determined by the numbering.
* The group acts freely on the tetrahedra, so it has no data for an action with a stabiliser.
* The tetrahedra on the two sides of a face have exactly the vertices of the face in common.
-/

namespace Published3.OrbitGluingTests

open SimplexQuotient

variable {Γ : Type} [Group Γ] {V : Type} [MulAction Γ V] {𝒯 : Set (Set V)} {ι : Type}

/-- The rotations of order five act on the boundary of the 4-simplex, and the quotient is glued from
the facet `{0, 1, 2, 3}`. -/
theorem exists_simplexQuotient :
    ∃ D : OrbitGluing (Multiplicative (ZMod 5)) facets Unit, D.vertex () = vertex :=
  ⟨{  toTetrahedralGluing := gluing
      vertex := fun _ => vertex
      range_mem := fun γ _ => ⟨_, range_smul_vertex γ⟩
      existsUnique_range_eq := existsUnique_range_eq
      element := fun f => element f.2
      element_partner := by decide
      element_smul := by decide
      element_smul_ne := by decide
      sign_vertexMap := by decide }, rfl⟩

/-- The element of a face is the rotation that carries the facet to its neighbour at this face. -/
theorem element_simplexQuotient (D : OrbitGluing (Multiplicative (ZMod 5)) facets Unit)
    (hD : D.vertex () = vertex) (a : Fin 4) : D.element ((), a) = element a := by
  have h1 (c : Fin 4) (hc : c ≠ a) : ¬vertex c = D.element ((), a) • (4 : ZMod 5) := by
    have h : vertex c ∈ Set.range fun b => D.element ((), a) • vertex b :=
      ⟨D.vertexMap ((), a) c, by simpa [← hD] using D.element_smul ((), a) c hc⟩
    rwa [range_smul_vertex] at h
  have h2 : vertex a = D.element ((), a) • (4 : ZMod 5) := by
    by_contra h
    obtain ⟨b, hb⟩ : vertex a ∈ Set.range fun b => D.element ((), a) • vertex b := by
      rwa [range_smul_vertex]
    obtain ⟨c, rfl⟩ := (D.vertexMap ((), a)).surjective b
    by_cases hc : c = a
    · subst hc
      refine D.element_smul_ne ((), c) ?_
      rw [← D.vertexMap_self]
      simpa [hD] using hb
    · refine hc ((D.vertex ()).injective ?_)
      rw [← D.element_smul ((), a) c hc, hD]
      exact hb
  have h3 : ∀ (a : Fin 4) (γ : Multiplicative (ZMod 5)), vertex a = γ • (4 : ZMod 5) →
      γ = element a := by
    decide
  exact h3 a _ h2

/-- The number of tetrahedra is the product of the order of the group and the number of
representatives. -/
theorem ncard_eq (D : OrbitGluing Γ 𝒯 ι) : 𝒯.ncard = Nat.card Γ * Nat.card ι := by
  rw [← Nat.card_prod, ← Nat.card_coe_set_eq]
  refine (Nat.card_congr (Equiv.ofBijective (fun p : Γ × ι =>
    (⟨Set.range fun a => p.1 • D.vertex p.2 a, D.range_mem p.1 p.2⟩ : 𝒯)) ⟨fun p q h => ?_,
      fun t => ?_⟩)).symm
  · exact (D.existsUnique_range_eq _ (D.range_mem q.1 q.2)).unique (congrArg Subtype.val h) rfl
  · obtain ⟨p, hp, -⟩ := D.existsUnique_range_eq t.1 t.2
    exact ⟨p, Subtype.ext hp⟩

/-- An element of the group that preserves a representative is the neutral one. -/
theorem eq_one_of_range_eq (D : OrbitGluing Γ 𝒯 ι) (i : ι) (γ : Γ)
    (h : Set.range (fun a => γ • D.vertex i a) = Set.range (D.vertex i)) : γ = 1 := by
  have h1 := (D.existsUnique_range_eq _ (D.range_mem γ i)).unique (y₁ := (γ, i)) (y₂ := (1, i)) rfl
    (by simpa using h.symm)
  exact congrArg Prod.fst h1

/-- All permutations of the vertices of the 4-simplex act on its facets too, but not freely, so they
have no such data. -/
theorem isEmpty_perm : IsEmpty (OrbitGluing (Equiv.Perm (ZMod 5)) facets Unit) := by
  refine ⟨fun D => ?_⟩
  have h0 := (D.vertex ()).injective.ne (show (0 : Fin 4) ≠ 1 by decide)
  have key (a : Fin 4) : ∃ b, D.vertex () b =
      Equiv.swap (D.vertex () 0) (D.vertex () 1) (D.vertex () a) := by
    by_cases ha0 : a = 0
    · exact ⟨1, by rw [ha0, Equiv.swap_apply_left]⟩
    · by_cases ha1 : a = 1
      · exact ⟨0, by rw [ha1, Equiv.swap_apply_right]⟩
      · exact ⟨a, (Equiv.swap_apply_of_ne_of_ne ((D.vertex ()).injective.ne ha0)
          ((D.vertex ()).injective.ne ha1)).symm⟩
  have h := eq_one_of_range_eq D () (Equiv.swap (D.vertex () 0) (D.vertex () 1))
    (Set.Subset.antisymm (Set.range_subset_iff.2 key) (Set.range_subset_iff.2 fun a =>
      let ⟨b, hb⟩ := key a
      ⟨b, by simp only [Equiv.Perm.smul_def, hb, Equiv.swap_apply_self]⟩))
  exact h0 (by simpa using congrArg (fun σ => σ (D.vertex () 1)) h)

/-- A representative and the translate on the other side of a face have exactly the three vertices
of the face in common. -/
theorem range_inter_range (D : OrbitGluing Γ 𝒯 ι) (f : ι × Fin 4) :
    Set.range (D.vertex f.1) ∩ Set.range (fun a => D.element f • D.vertex (D.partner f).1 a) =
      D.vertex f.1 '' {f.2}ᶜ := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨a, rfl⟩, b, hb⟩
    refine ⟨a, fun ha => ?_, rfl⟩
    obtain rfl : a = f.2 := ha
    obtain ⟨c, rfl⟩ := (D.vertexMap f).surjective b
    by_cases hc : c = f.2
    · refine D.element_smul_ne f ?_
      rw [← D.vertexMap_self, ← hc]
      exact hb.trans (congrArg _ hc.symm)
    · exact hc ((D.vertex f.1).injective ((D.element_smul f c hc).symm.trans hb))
  · rintro _ ⟨c, hc, rfl⟩
    exact ⟨⟨c, rfl⟩, _, D.element_smul f c hc⟩

end Published3.OrbitGluingTests
