/-
Tests for ordered chains of a simplicial complex.
-/
import Canon.Published2.OrderedChains
import Canon.Published2.SimplicialCup.Alternating

/-!
# Tests for ordered chains of a simplicial complex

* Examples: the lists of three vertices of a triangle; a list with a repetition.
* Value: the boundary of an ordered edge.
* Property: the simplicial chains are a direct summand of the ordered chains, through the increasing
  lists.
* Degenerate case: a complex without edges has ordered simplices of every dimension.
* Link: the value of a simplicial cochain on a list of vertices.
-/

namespace Published2.OrderedChains.Sanity

universe u v

open CategoryTheory Finset

variable {V : Type u} [LinearOrder V] (K : AbstractSimplicialComplex V) (R : Type v) [Ring R]

/-- Example.  A list with a repeated vertex is an ordered simplex. -/
theorem exists_vertex_eq_zero_zero_one :
    ∃ s : OrderedSimplex (⊤ : AbstractSimplicialComplex (Fin 2)) 2, s.vertex = ![0, 0, 1] :=
  ⟨⟨_, univ_nonempty.image _⟩, rfl⟩

/-- Value.  The boundary of the ordered edge `(v₀, v₁)` is `(v₁) - (v₀)`. -/
theorem d_edge (s : OrderedSimplex K 1) :
    (orderedChainComplex K R).d 1 0 (Finsupp.single s (1 : R)) =
      (Finsupp.single (s.deleteVertex 0) 1 - Finsupp.single (s.deleteVertex 1) 1 :
        OrderedSimplex K 0 →₀ R) := by
  rw [orderedChainComplex_d]
  refine (Finsupp.linearCombination_single (M := OrderedSimplex K 0 →₀ R) R 1 s).trans ?_
  simp [Fin.sum_univ_two, sub_eq_add_neg]

/-- Property.  The chain map sends an ordered simplex to the oriented simplex. -/
theorem toSimplicialChains_single {q : ℕ} (s : OrderedSimplex K q) :
    (toSimplicialChains K R).f q (Finsupp.single s (1 : R)) = orientedSimplex R s :=
  (Finsupp.linearCombination_single (M := K.Simplex q →₀ R) R 1 s).trans (one_smul R _)

/-- Example.  The list `(1, 0, 2)` of the vertices of a triangle goes to minus this triangle. -/
theorem orientedSimplex_one_zero_two
    (s : OrderedSimplex (⊤ : AbstractSimplicialComplex (Fin 3)) 2) (h : s.vertex = ![1, 0, 2]) :
    orientedSimplex ℤ s = -Finsupp.single ⟨univ, univ_nonempty, rfl⟩ 1 := by
  let t : (⊤ : AbstractSimplicialComplex (Fin 3)).Simplex 2 := ⟨univ, univ_nonempty, rfl⟩
  have ht : (t.vertex : Fin 3 → Fin 3) = id := funext fun i =>
    orderEmbOfFin_eq_of_strictMono t.card_eq (fun _ => mem_univ _) strictMono_id i
  rw [orientedSimplex_comp_perm ℤ (increasing t) s (Equiv.swap 0 1) (by
    change s.vertex = t.vertex ∘ _
    rw [h, ht]
    decide), orientedSimplex_increasing, Equiv.Perm.sign_swap (by decide)]
  simp [t]

/-- Degenerate case.  The list `(0, 0, 1)` goes to zero. -/
theorem orientedSimplex_zero_zero_one
    (s : OrderedSimplex (⊤ : AbstractSimplicialComplex (Fin 3)) 2) (h : s.vertex = ![0, 0, 1]) :
    orientedSimplex ℤ s = 0 :=
  dif_neg fun hi => absurd (@hi 0 1 (by rw [h]; rfl)) (by decide)

/-- Property.  The increasing lists of vertices give a chain map in the other direction, and the
simplicial chains are a direct summand of the ordered chains. -/
theorem exists_comp_toSimplicialChains :
    ∃ f : K.simplicialChainComplex R ⟶ orderedChainComplex K R,
      (∀ (q : ℕ) (t : K.Simplex q), f.f q (Finsupp.single t (1 : R)) =
        Finsupp.single (increasing t) (1 : R)) ∧ f ≫ toSimplicialChains K R = 𝟙 _ := by
  let f (q : ℕ) : (K.Simplex q →₀ R) →ₗ[R] (OrderedSimplex K q →₀ R) :=
    Finsupp.linearCombination R fun t => Finsupp.single (increasing t) (1 : R)
  have hf (q : ℕ) (t : K.Simplex q) :
      f q (Finsupp.single t (1 : R)) = Finsupp.single (increasing t) (1 : R) := by
    rw [Finsupp.linearCombination_single, one_smul]
  have h1 (q : ℕ) : boundaryMap K R q ∘ₗ f (q + 1) = f q ∘ₗ K.simplicialBoundaryMap R q := by
    refine Finsupp.lhom_ext' fun t => LinearMap.ext_ring ?_
    have e (m : Fin (q + 2)) : (increasing t).deleteVertex m = increasing (t.deleteVertex m) :=
      OrderedSimplex.ext (funext fun j => (t.vertex_deleteVertex_apply m j).symm)
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, hf, boundaryMap,
      AbstractSimplicialComplex.simplicialBoundaryMap, Finsupp.linearCombination_single, one_smul,
      map_sum, map_zsmul, e]
  have h2 (q : ℕ) : Finsupp.linearCombination R (orientedSimplex R) ∘ₗ f q =
      (LinearMap.id : (K.Simplex q →₀ R) →ₗ[R] (K.Simplex q →₀ R)) := by
    refine Finsupp.lhom_ext' fun t => LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, hf, Finsupp.linearCombination_single,
      one_smul, orientedSimplex_increasing, LinearMap.id_apply]
  refine ⟨ChainComplex.ofHom (fun q => ModuleCat.ofHom (f q)) fun q => ?_, hf,
    HomologicalComplex.hom_ext _ _ fun q => ModuleCat.hom_ext (h2 q)⟩
  rw [orderedChainComplex_d, simplicialChainComplex_d]
  exact congrArg ModuleCat.ofHom (h1 q)

/-- Degenerate case.  In a complex without edges the ordered simplices are the constant lists. -/
theorem exists_eq_of_bot {q : ℕ} (s : OrderedSimplex (⊥ : AbstractSimplicialComplex V) q) :
    ∃ v, s.vertex = fun _ => v := by
  obtain ⟨v, hv⟩ := s.mem
  exact ⟨v, funext fun i => mem_singleton.1 (hv ▸ mem_image_of_mem s.vertex (mem_univ i))⟩

/-- Link.  The value of a simplicial cochain on a list of vertices is its value on the oriented
simplex. -/
theorem alternate_eq {R : Type v} [CommRing R] {A : Type*} [AddCommGroup A] [Module R A] {q : ℕ}
    (φ : (K.simplicialChainComplex R).X q →ₗ[R] A) (s : OrderedSimplex K q) :
    SimplicialCup.alternate φ s.vertex = φ (orientedSimplex R s) := by
  by_cases h : Function.Injective s.vertex
  · rw [SimplicialCup.alternate, orientedSimplex, dif_pos ⟨h, s.mem⟩, dif_pos h]
    exact (map_zsmul φ _ _).symm
  · rw [SimplicialCup.alternate, orientedSimplex, dif_neg fun h' => h h'.1, dif_neg h]
    exact (map_zero φ).symm

end Published2.OrderedChains.Sanity
