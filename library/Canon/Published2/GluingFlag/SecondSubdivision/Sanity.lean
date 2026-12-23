import Canon.Lemmas.Links2.GluingFlag.SecondSingular
import Canon.Lemmas.Links2.GluingFlag.SimplexCells
import Canon.Lemmas.Links2.GluingFlag.SubdivisionSpace
import Canon.Models.DoubledTetrahedron
import Canon.Published2.EdgeDegree.Sanity
import Canon.Published2.GluingFlag.SecondSubdivision
import Canon.Published2.GluingFlag.SubdivisionVertices

/-!
# Tests for the second barycentric subdivision of a gluing of tetrahedra

* Subdividing twice replaces a tetrahedron by 576 tetrahedra and keeps the space.
* The simplices of a gluing are its vertices, edges, triangles and tetrahedra; two tetrahedra glued
  along their boundaries have 16 of them.
* The complex of chains has the vertices and the tetrahedra of the second subdivision, and it is a
  singular manifold.
-/

namespace Published2.GluingFlag.SecondSubdivisionSanity

universe u

open Equiv

variable {τ : Type u} (g : TetrahedralGluing τ)

/-- The second subdivision has 576 tetrahedra for every tetrahedron of the gluing. -/
theorem card_flag_flag : Nat.card (Flag (Flag τ)) = 576 * Nat.card τ := by
  rw [Nat.card_prod, Nat.card_prod, Nat.card_eq_fintype_card (α := Perm (Fin 4)), Fintype.card_perm]
  simp [Nat.factorial]
  ring

/-- The second subdivision has the same space as the gluing. -/
theorem nonempty_homeomorph : Nonempty ((secondSubdivision g).space ≃ₜ g.space) :=
  ⟨(subdivisionHomeo (barycentricSubdivision g)).trans (subdivisionHomeo g)⟩

/-- Two small tetrahedra that share a triangle other than the one opposite the last vertex lie in
one tetrahedron of the first subdivision. -/
theorem partner_fst (Φ : Flag (Flag τ)) {j : Fin 4} (h : j ≠ 3) :
    ((secondSubdivision g).partner (Φ, j)).1.1 = Φ.1 :=
  (congrArg Prod.fst (adjacent_of_ne (g := barycentricSubdivision g) h Φ) :)

/-- Tetrahedra of the second subdivision with the same vertex in the place `1` have the same edge of
the first subdivision, of which that vertex is the barycentre. -/
theorem edge_eq_of_vertex_one {F F' : Flag τ} {σ σ' : Perm (Fin 4)}
    (h : (secondSubdivision g).vertex (F, σ) 1 = (secondSubdivision g).vertex (F', σ') 1) :
    (barycentricSubdivision g).edge F (σ 0) (σ 1) (σ.injective.ne (by decide)) =
      (barycentricSubdivision g).edge F' (σ' 0) (σ' 1) (σ'.injective.ne (by decide)) :=
  edge_eq_iff.2 (eq_of_heq (Sigma.mk.inj (subdivision_vertex_eq_iff.1 h)).2)

/-- The simplices of a gluing are not empty. -/
theorem empty_notMem_simplices : ∅ ∉ simplices g := by
  rintro ⟨t, s, ⟨a, ha⟩, h⟩
  exact h.subset ⟨⟨Pi.single a 1, single_mem_stdSimplex ℝ a⟩, fun b hb =>
    Pi.single_eq_of_ne (fun e : b = a => hb (e ▸ ha)) 1, rfl⟩

/-- Every vertex of a gluing is one of its simplices. -/
theorem vertex_mem_simplices (t : τ) (a : Fin 4) : {g.vertex t a} ∈ simplices g :=
  ⟨t, {a}, Finset.singleton_nonempty a, EdgeDegree.Sanity.simplex_singleton t a⟩

open Canon.Models.DoubledTetrahedron in
/-- Two tetrahedra that are glued along their boundaries have sixteen simplices: four vertices, six
edges, four triangles and the two tetrahedra. -/
theorem card_simplices_doubleGluing : Nat.card (simplices doubleGluing) = 16 := by
  let D := {p : Fin 2 × Finset (Fin 4) // p.2.Nonempty ∧ (p.2 ≠ Finset.univ → p.1 = 0)}
  have hcard : Fintype.card D = 16 := by decide
  have key : ∀ {x y}, Relation.EqvGen (EdgeDegree.FaceGlued doubleGluing) x y →
      x.2 = y.2 ∧ (x.2 = Finset.univ → x.1 = y.1) := by
    intro x y h
    induction h with
    | rel x y h =>
      obtain ⟨a, ha, -, h2⟩ := h
      exact ⟨x.2.map_refl.symm.trans h2.symm, fun h => absurd (h ▸ Finset.mem_univ a) ha⟩
    | refl => exact ⟨rfl, fun _ => rfl⟩
    | symm x y _ ih => exact ⟨ih.1.symm, fun h => (ih.2 (ih.1.trans h)).symm⟩
    | trans x y z _ _ ih ih' =>
      exact ⟨ih.1.trans ih'.1, fun h => (ih.2 h).trans (ih'.2 (ih.1.symm.trans h))⟩
  refine (Nat.card_congr (Equiv.ofBijective (fun p : D => (⟨_, p.1.1, p.1.2, p.2.1, rfl⟩ :
    simplices doubleGluing)) ⟨?_, ?_⟩)).symm.trans (Nat.card_eq_fintype_card.trans hcard)
  · rintro ⟨⟨t, s⟩, hs, h⟩ ⟨⟨t', s'⟩, hs', h'⟩ hp
    obtain ⟨rfl, h3⟩ := key ((EdgeDegree.simplex_eq_simplex_iff hs hs').1 (congrArg Subtype.val hp))
    refine Subtype.ext (Prod.ext ?_ rfl)
    by_cases hu : s = Finset.univ
    · exact h3 hu
    · exact (h hu).trans (h' hu).symm
  · rintro ⟨_, t, s, hs, rfl⟩
    by_cases hu : s = Finset.univ
    · exact ⟨⟨(t, s), hs, fun h => absurd hu h⟩, rfl⟩
    · obtain ⟨a, ha⟩ : ∃ a, a ∉ s := by simpa [Finset.eq_univ_iff_forall] using hu
      have h01 : EdgeDegree.simplex doubleGluing 0 s = EdgeDegree.simplex doubleGluing 1 s :=
        EdgeDegree.simplex_eq_of_eqvGen (x := (0, s)) (y := (1, s))
          (.rel _ _ ⟨a, ha, rfl, s.map_refl.symm⟩)
      refine ⟨⟨(0, s), hs, fun _ => rfl⟩, Subtype.ext ?_⟩
      fin_cases t
      · rfl
      · exact h01

/-- The complex of chains is the second subdivision: its vertices correspond to the vertices of the
gluing `secondSubdivision g`, and its simplices are the nonempty sets of vertices of a tetrahedron.
-/
theorem exists_equiv_vertices :
    ∃ e : simplices (barycentricSubdivision g) ≃ (secondSubdivision g).idealVertices,
      ∀ c : Finset _, c ∈ (secondComplex g).faces ↔
        c.Nonempty ∧ ∃ Φ, ∀ x ∈ c, ∃ i, (secondSubdivision g).vertex Φ i = e x := by
  let e := (simplexEquiv (barycentricSubdivision g)).symm.trans
    (subdivisionVertexEquiv (barycentricSubdivision g))
  have he : ∀ Φ i, (e (secondVertex g Φ i)).1 = (secondSubdivision g).vertex Φ i := fun Φ i => by
    rw [show secondVertex g Φ i =
      simplexEquiv (barycentricSubdivision g) ⟨i, Cell.mk _ _ Φ⟩ from rfl]
    simp only [e, Equiv.trans_apply, Equiv.symm_apply_apply]
    rfl
  refine ⟨e, fun c => mem_secondComplex_iff.trans ⟨?_, ?_⟩⟩
  · rintro ⟨Φ, J, hJ, rfl⟩
    refine ⟨hJ.map, Φ, fun x hx => ?_⟩
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hx
    exact ⟨i, (he Φ i).symm⟩
  · rintro ⟨hc, Φ, hΦ⟩
    classical
    have h : ∀ x ∈ c, ∃ i, secondVertex g Φ i = x := fun x hx => (hΦ x hx).imp fun i hi =>
      e.injective (Subtype.ext ((he Φ i).trans hi))
    refine ⟨Φ, Finset.univ.filter fun i => secondVertex g Φ i ∈ c, ?_, Finset.ext fun x => ⟨?_, ?_⟩⟩
    · obtain ⟨x, hx⟩ := hc
      obtain ⟨i, rfl⟩ := h x hx
      exact ⟨i, by simpa using hx⟩
    · intro hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hx
      exact (Finset.mem_filter.1 hi).2
    · intro hx
      obtain ⟨i, rfl⟩ := h x hx
      exact Finset.mem_map_of_mem _ (by simpa using hx)

/-- The vertices of a simplex are ordered by inclusion, from the smallest simplex of the first
subdivision to the largest one. -/
theorem lt_iff {c c' : simplices (barycentricSubdivision g)} :
    (secondComplex g).lt c c' ↔ c.1 ⊂ c'.1 := Iff.rfl

open Classical in
/-- The second subdivision of a finite gluing is a singular manifold, whatever the gluing is. -/
theorem isSingularManifold [Finite τ] :
    (secondComplex g).toPreAbstractSimplicialComplex.IsSingularManifold :=
  isSingularManifold_secondComplex

end Published2.GluingFlag.SecondSubdivisionSanity
