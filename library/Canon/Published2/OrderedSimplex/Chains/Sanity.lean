/-
Tests for the simplicial chain complex of an ordered simplicial complex.
-/
import Canon.Lemmas.Links2.OrderedSimplexChains
import Canon.Published2.OrderedSimplex.Chains

/-!
# Tests for the simplicial chain complex of an ordered simplicial complex

* The boundary of a simplex is the alternating sum of its faces.
* For a complex with totally ordered vertices this is the library's simplicial chain complex.
* The three edges of a triangle can be ordered cyclically; the sum of their boundaries is zero.
-/

namespace Published2.OrderedSimplexChainsSanity

universe u v

open Published2.OrderedSimplex

section General

variable {V : Type u} (K : OrderedSimplicialComplex V) (R : Type v) [Ring R]

/-- The boundary of a simplex. -/
theorem d_single {n : ℕ} (σ : K.OrderedSimplex (n + 1)) :
    ((chainComplex K R).d (n + 1) n).hom (Finsupp.single σ (1 : R)) =
      ∑ i : Fin (n + 2), ((-1) ^ (i : ℕ) : ℤ) • Finsupp.single (face σ i) (1 : R) :=
  chainComplex_d_single K R σ

end General

section LinearOrder

variable {V : Type u} [LinearOrder V] (K : AbstractSimplicialComplex V) (R : Type v) [Ring R]

/-- **Totally ordered vertices.** If all the vertices of a complex are totally ordered, the chain
complex is the library's simplicial chain complex: an ordered simplex corresponds to its set of
vertices. -/
theorem exists_linearEquiv :
    ∃ e : ∀ n, ((chainComplex (Published2.OrderedComplex.ofLinearOrder
        K.toPreAbstractSimplicialComplex) R).X n) ≃ₗ[R] ((K.simplicialChainComplex R).X n),
      (∀ n x, e n (((chainComplex (Published2.OrderedComplex.ofLinearOrder
          K.toPreAbstractSimplicialComplex) R).d (n + 1) n).hom x) =
        ((K.simplicialChainComplex R).d (n + 1) n).hom (e (n + 1) x)) ∧
      ∀ n σ (s : K.Simplex n), s.vertices = vertices σ →
        e n (Finsupp.single σ (1 : R)) = Finsupp.single s (1 : R) := by
  let L := Published2.OrderedComplex.ofLinearOrder K.toPreAbstractSimplicialComplex
  let e (n : ℕ) : (L.OrderedSimplex n →₀ R) ≃ₗ[R] (K.Simplex n →₀ R) :=
    Finsupp.domLCongr (simplexEquiv K n)
  have he (n : ℕ) (σ : L.OrderedSimplex n) :
      e n (Finsupp.single σ 1) = Finsupp.single (simplexEquiv K n σ) 1 :=
    Finsupp.domLCongr_single _ _ _
  refine ⟨e, fun n x => ?_, fun n σ s hs => ?_⟩
  · let d : (L.OrderedSimplex (n + 1) →₀ R) →ₗ[R] (L.OrderedSimplex n →₀ R) :=
      ((chainComplex L R).d (n + 1) n).hom
    let d' : (K.Simplex (n + 1) →₀ R) →ₗ[R] (K.Simplex n →₀ R) :=
      ((K.simplicialChainComplex R).d (n + 1) n).hom
    have key : (e n).toLinearMap ∘ₗ d = d' ∘ₗ (e (n + 1)).toLinearMap := by
      refine Finsupp.lhom_ext' fun σ => LinearMap.ext_ring ?_
      have h1 : d (Finsupp.single σ 1) = _ := chainComplex_d_single L R σ
      have h2 : d' (Finsupp.single (simplexEquiv K (n + 1) σ) 1) =
          ∑ i : Fin (n + 2), ((-1) ^ (i : ℕ) : ℤ) •
            Finsupp.single ((simplexEquiv K (n + 1) σ).deleteVertex i) (1 : R) :=
        (congrArg (fun f => f.hom (Finsupp.single (simplexEquiv K (n + 1) σ) (1 : R)))
          (ChainComplex.of_d (fun n => ModuleCat.of R (K.Simplex n →₀ R))
            (fun n => ModuleCat.ofHom (K.simplicialBoundaryMap R n)) n)).trans
          ((Finsupp.linearCombination_single R 1 _).trans (one_smul R _))
      show e n (d (Finsupp.single σ 1)) = d' (e (n + 1) (Finsupp.single σ 1))
      rw [h1, he, h2, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_zsmul, he, simplexEquiv_face]
    exact LinearMap.congr_fun key x
  · exact (he n σ).trans (congrArg (Finsupp.single · 1)
      (AbstractSimplicialComplex.Simplex.ext hs.symm))

end LinearOrder

section Cyclic

/-- The boundary of a triangle with cyclically ordered edges. -/
private def triangle : OrderedSimplicialComplex (ZMod 3) where
  faces := {s | s.Nonempty ∧ s ≠ Finset.univ}
  isRelLowerSet_faces := fun s hs => ⟨hs.1, fun t hts ht => ⟨ht, fun h => hs.2 (by
    rw [h] at hts
    exact Finset.univ_subset_iff.1 hts)⟩⟩
  lt v w := w = v + 1
  exists_mem_of_lt {v w} _ := ⟨{v, w}, by revert v w; decide, by simp, by simp⟩
  irrefl := by decide
  trans s hs u hu v hv w hw huv hvw := by
    subst huv hvw
    refine absurd (Finset.eq_univ_iff_forall.2 fun x => ?_) hs.2
    have : x = u ∨ x = u + 1 ∨ x = u + 1 + 1 := by decide +revert
    rcases this with rfl | rfl | rfl <;> assumption
  total := (by decide : ∀ s : Finset (ZMod 3), s.Nonempty ∧ s ≠ Finset.univ →
    ∀ v ∈ s, ∀ w ∈ s, v ≠ w → w = v + 1 ∨ v = w + 1)

/-- The edge from `v` to `v + 1`. -/
private def edge (v : ZMod 3) : triangle.OrderedSimplex 1 :=
  ⟨![v, v + 1], fun i j h => by
    fin_cases i <;> fin_cases j <;> first | exact absurd h (by decide) | rfl,
    {v, v + 1}, ⟨by simp, by decide +revert⟩, fun i => by fin_cases i <;> simp⟩

/-- **A cyclic order.** The edges of the boundary of a triangle can be ordered cyclically, and then
their sum is a cycle.  No total order of the vertices gives these edges. -/
theorem exists_cyclic_cycle (R : Type v) [Ring R] :
    ∃ (K : OrderedSimplicialComplex (ZMod 3)) (e : ZMod 3 → K.OrderedSimplex 1),
      (∀ v, (e v).1 = ![v, v + 1]) ∧
        ((chainComplex K R).d 1 0).hom (∑ v, Finsupp.single (e v) (1 : R)) = 0 := by
  refine ⟨triangle, edge, fun _ => rfl, ?_⟩
  let vertex (v : ZMod 3) : triangle.OrderedSimplex 0 := face (edge v) 1
  have h0 (v : ZMod 3) : face (edge v) 0 = vertex (v + 1) :=
    Subtype.ext (funext fun i => by fin_cases i; rfl)
  have h1 (v : ZMod 3) :
      ∑ i : Fin 2, ((-1) ^ (i : ℕ) : ℤ) • Finsupp.single (face (edge v) i) (1 : R) =
        Finsupp.single (vertex (v + 1)) 1 - Finsupp.single (vertex v) 1 := by
    rw [Fin.sum_univ_two, h0, sub_eq_add_neg]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul]
    rfl
  have h2 : ∑ v : ZMod 3, (Finsupp.single (vertex (v + 1)) (1 : R) - Finsupp.single (vertex v) 1) =
      0 := by
    rw [Finset.sum_sub_distrib, sub_eq_zero]
    exact Equiv.sum_comp (Equiv.addRight (1 : ZMod 3)) fun v => Finsupp.single (vertex v) (1 : R)
  exact (map_sum ((chainComplex triangle R).d 1 0).hom _ _).trans ((Finset.sum_congr rfl fun v _ =>
    (chainComplex_d_single triangle R (edge v)).trans (h1 v)).trans h2)

end Cyclic

end Published2.OrderedSimplexChainsSanity
