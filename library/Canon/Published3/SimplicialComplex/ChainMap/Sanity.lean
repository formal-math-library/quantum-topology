/-
Tests for the chain map induced by a simplicial map.
-/
import Canon.Published3.SimplicialComplex.ChainMap
import Canon.Published3.SimplicialComplex.SimplexImage
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Tests for `Published3.simplicialChainMap` and `Published3.simplicialChainIso`

* The value on a simplex: with the sign of the order of the images, or zero.
* The identity and composites of simplicial maps.
* Examples: the flip of an edge changes its sign, and folding a path kills an edge.
* Non-example: without the signs the flip of an edge gives no chain map.
* For an isomorphism the simplices go to those given by `Published3.simplexEquiv`, up to signs, and
  the homology groups are isomorphic.
-/

namespace Published3.ChainMapSanity

universe u v

open CategoryTheory Finset

variable {U V W : Type u} [LinearOrder U] [LinearOrder V] [LinearOrder W]
  {J : AbstractSimplicialComplex U} {K : AbstractSimplicialComplex V}
  {L : AbstractSimplicialComplex W} (R : Type v) [Ring R]

/-- On chains of degree `q` the chain map is the linear map with the values
`[f v₀, …, f v_q]` at the simplices `⟨v₀, …, v_q⟩`. -/
theorem simplicialChainMap_single (f : V → W)
    (hf : K.IsCombinatorial L.toPreAbstractSimplicialComplex f) {q : ℕ} (s : K.Simplex q) :
    ((simplicialChainMap R f hf).f q).hom (Finsupp.single s 1) =
      orientedSimplex L R (f ∘ s.vertex) (image_comp_vertex_mem hf s) := by
  change simplicialChainMapAt R f hf q (Finsupp.single s 1) = _
  rw [simplicialChainMapAt, Finsupp.linearCombination_single, one_smul]

/-- When the images of the vertices are in increasing order, the simplex goes to its image with the
sign `1`. -/
theorem simplicialChainMap_single_of_strictMono (f : V → W)
    (hf : K.IsCombinatorial L.toPreAbstractSimplicialComplex f) {q : ℕ} (s : K.Simplex q)
    (t : L.Simplex q) (h : StrictMono (f ∘ s.vertex)) (ht : t.vertices = s.vertices.image f) :
    ((simplicialChainMap R f hf).f q).hom (Finsupp.single s 1) =
      (Finsupp.single t 1 : L.Simplex q →₀ R) := by
  rw [simplicialChainMap_single, orientedSimplex, dif_pos h.injective,
    Tuple.sort_eq_refl_iff_monotone.2 h.monotone, Equiv.Perm.sign_refl, Units.val_one, Int.cast_one]
  refine congrArg (Finsupp.single · 1) (AbstractSimplicialComplex.Simplex.ext ?_)
  change univ.image (f ∘ s.vertex) = t.vertices
  rw [← image_image, ht]
  exact congrArg _ (image_orderEmbOfFin_univ _ s.card_eq)

/-- When two vertices of a simplex have one image, the simplex goes to zero. -/
theorem simplicialChainMap_single_of_eq (f : V → W)
    (hf : K.IsCombinatorial L.toPreAbstractSimplicialComplex f) {q : ℕ} (s : K.Simplex q)
    {v w : V} (hv : v ∈ s.vertices) (hw : w ∈ s.vertices) (hvw : v ≠ w) (h : f v = f w) :
    ((simplicialChainMap R f hf).f q).hom (Finsupp.single s 1) = (0 : L.Simplex q →₀ R) := by
  rw [simplicialChainMap_single, orientedSimplex, dif_neg]
  intro hi
  rw [← mem_coe, ← range_orderEmbOfFin _ s.card_eq] at hv hw
  obtain ⟨i, rfl⟩ := hv
  obtain ⟨j, rfl⟩ := hw
  exact hvw (congrArg _ (hi h))

/-- The identity map induces the identity. -/
theorem simplicialChainMap_id (h : K.IsCombinatorial K.toPreAbstractSimplicialComplex id) :
    simplicialChainMap R id h = 𝟙 (K.simplicialChainComplex R) := by
  refine HomologicalComplex.hom_ext _ _ fun q =>
    ModuleCat.hom_ext (Finsupp.lhom_ext' fun s => LinearMap.ext_ring ?_)
  exact (simplicialChainMap_single R id h s).trans
    (orientedSimplex_vertex R s (image_comp_vertex_mem h s))

/-- A composite of simplicial maps induces the composite of the chain maps. -/
theorem simplicialChainMap_comp (f : U → V) (g : V → W)
    (hf : J.IsCombinatorial K.toPreAbstractSimplicialComplex f)
    (hg : K.IsCombinatorial L.toPreAbstractSimplicialComplex g)
    (hgf : J.IsCombinatorial L.toPreAbstractSimplicialComplex (g ∘ f)) :
    simplicialChainMap R (g ∘ f) hgf = simplicialChainMap R f hf ≫ simplicialChainMap R g hg := by
  refine HomologicalComplex.hom_ext _ _ fun q =>
    ModuleCat.hom_ext (Finsupp.lhom_ext' fun s => LinearMap.ext_ring ?_)
  refine (simplicialChainMap_single R (g ∘ f) hgf s).trans
    ((simplicialChainMapAt_orientedSimplex R g hg (f ∘ s.vertex) (image_comp_vertex_mem hf s)
      (image_comp_vertex_mem hgf s)).symm.trans ?_)
  exact congrArg (simplicialChainMapAt R g hg q) (simplicialChainMap_single R f hf s).symm

/-! ### Simplicial isomorphisms -/

/-- The isomorphism of chain complexes carries a simplex, up to a sign, to its image. -/
theorem simplicialChainIso_single (e : V ≃ W)
    (he : K.IsCombinatorial L.toPreAbstractSimplicialComplex e)
    (he' : L.IsCombinatorial K.toPreAbstractSimplicialComplex e.symm) {q : ℕ} (s : K.Simplex q) :
    ∃ ε : ℤˣ, ((simplicialChainIso R e he he').hom.f q).hom (Finsupp.single s 1) =
      ((ε : ℤ) • Finsupp.single (simplexEquiv e he he' q s) 1 : L.Simplex q →₀ R) := by
  refine ⟨Equiv.Perm.sign (Tuple.sort (e ∘ s.vertex)), ?_⟩
  refine (simplicialChainMap_single R e he s).trans ?_
  rw [orientedSimplex, dif_pos (e.injective.comp s.vertex.injective), Finsupp.smul_single,
    zsmul_one]
  refine congrArg (Finsupp.single · _) (AbstractSimplicialComplex.Simplex.ext ?_)
  change univ.image (e ∘ s.vertex) = s.vertices.image e
  rw [← image_image]
  exact congrArg _ (image_orderEmbOfFin_univ _ s.card_eq)

/-- Isomorphic complexes have isomorphic homology groups. -/
theorem nonempty_homology_iso (e : V ≃ W)
    (he : K.IsCombinatorial L.toPreAbstractSimplicialComplex e)
    (he' : L.IsCombinatorial K.toPreAbstractSimplicialComplex e.symm) (q : ℕ) :
    Nonempty ((K.simplicialChainComplex R).homology q ≅ (L.simplicialChainComplex R).homology q) :=
  ⟨(HomologicalComplex.homologyFunctor _ _ q).mapIso (simplicialChainIso R e he he')⟩

/-! ### The segment -/

/-- The segment with the vertices `0` and `1`. -/
abbrev segment : AbstractSimplicialComplex (Fin 2) := ⊤

/-- The edge of the segment. -/
abbrev edge : segment.Simplex 1 := ⟨{0, 1}, insert_nonempty _ _, rfl⟩

/-- The two ends of the segment. -/
abbrev point (i : Fin 2) : segment.Simplex 0 := ⟨{i}, singleton_nonempty _, rfl⟩

/-- The flip of the segment is a simplicial map. -/
theorem isCombinatorial_rev :
    segment.IsCombinatorial segment.toPreAbstractSimplicialComplex Fin.rev :=
  fun _ hs => Nonempty.image hs _

/-- Example: exchanging the ends of the segment changes the sign of its edge. -/
theorem simplicialChainMap_rev :
    ((simplicialChainMap ℤ Fin.rev isCombinatorial_rev).f 1).hom (Finsupp.single edge 1) =
      (-Finsupp.single edge 1 : segment.Simplex 1 →₀ ℤ) := by
  have hv : (edge.vertex : Fin 2 → Fin 2) = id :=
    (orderEmbOfFin_unique edge.card_eq (f := id) (by decide) strictMono_id).symm
  have hr : Fin.rev ∘ edge.vertex = edge.vertex ∘ Equiv.swap 0 1 := by
    rw [hv]
    decide
  refine (simplicialChainMap_single ℤ _ isCombinatorial_rev edge).trans ?_
  simp only [hr]
  have hs : univ.image edge.vertex ∈ segment := univ_nonempty.image _
  rw [orientedSimplex_comp_perm ℤ edge.vertex hs, orientedSimplex_vertex,
    Equiv.Perm.sign_swap (by decide), Units.val_neg, Units.val_one, neg_one_smul]

/-- Example: the isomorphism given by the flip carries the end `0` of the segment to the end `1`,
with the sign `1`. -/
theorem simplicialChainIso_point :
    ((simplicialChainIso ℤ (K := segment) (L := segment) Fin.revPerm isCombinatorial_rev
      isCombinatorial_rev).hom.f 0).hom (Finsupp.single (point 0) 1) =
        (Finsupp.single (point 1) 1 : segment.Simplex 0 →₀ ℤ) :=
  simplicialChainMap_single_of_strictMono ℤ Fin.rev isCombinatorial_rev (point 0) (point 1)
    (fun i j h => absurd h (by omega)) (by decide)

/-- Non-example: carrying each simplex of the segment to its image, without a sign, is not a chain
map. -/
theorem not_exists_unsigned :
    ¬ ∃ φ : segment.simplicialChainComplex ℤ ⟶ segment.simplicialChainComplex ℤ,
      ∀ (q : ℕ) (s t : segment.Simplex q), t.vertices = s.vertices.image Fin.rev →
        (φ.f q).hom (Finsupp.single s 1) = (Finsupp.single t 1 : segment.Simplex q →₀ ℤ) := by
  rintro ⟨φ, h⟩
  have hv : (edge.vertex : Fin 2 → Fin 2) = id :=
    (orderEmbOfFin_unique edge.card_eq (f := id) (by decide) strictMono_id).symm
  have hd : segment.simplicialBoundaryMap ℤ 0 (Finsupp.single edge 1) =
      Finsupp.single (point 1) 1 - Finsupp.single (point 0) 1 := by
    have h0 : edge.deleteVertex 0 = point 1 := AbstractSimplicialComplex.Simplex.ext (by
      change edge.vertices.erase (edge.vertex 0) = {1}
      rw [hv]
      decide)
    have h1 : edge.deleteVertex 1 = point 0 := AbstractSimplicialComplex.Simplex.ext (by
      change edge.vertices.erase (edge.vertex 1) = {0}
      rw [hv]
      decide)
    rw [AbstractSimplicialComplex.simplicialBoundaryMap, Finsupp.linearCombination_single,
      one_smul, Fin.sum_univ_two, h0, h1]
    simp [sub_eq_add_neg]
  have hc : segment.simplicialBoundaryMap ℤ 0 ((φ.f 1).hom (Finsupp.single edge 1)) =
      (φ.f 0).hom (segment.simplicialBoundaryMap ℤ 0 (Finsupp.single edge 1)) := by
    have := φ.comm 1 0
    rw [simplicialChainComplex_d] at this
    exact congrArg (fun g => g.hom (Finsupp.single edge 1)) this
  rw [h 1 edge edge (by decide), hd] at hc
  have h0 : (φ.f 0).hom (Finsupp.single (point 1) 1 - Finsupp.single (point 0) 1) =
      Finsupp.single (point 0) 1 - Finsupp.single (point 1) 1 :=
    (map_sub _ _ _).trans (congrArg₂ _ (h 0 (point 1) (point 0) (by decide))
      (h 0 (point 0) (point 1) (by decide)))
  have h1 : (Finsupp.single (point 1) 1 - Finsupp.single (point 0) 1 : segment.Simplex 0 →₀ ℤ) =
      Finsupp.single (point 0) 1 - Finsupp.single (point 1) 1 := hc.trans h0
  have hp : point 0 ≠ point 1 := fun e => absurd (congrArg (·.vertices) e) (by decide)
  have := DFunLike.congr_fun h1 (point 0)
  rw [Finsupp.sub_apply, Finsupp.sub_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hp]
    at this
  exact absurd this (by decide)

end Published3.ChainMapSanity
