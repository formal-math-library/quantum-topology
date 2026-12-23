import Canon.Other.Proofs.Lemmas.Manifold.SplitComplex
import Canon.Other.Proofs.Lemmas.StateSum.LocalReplacement

/-!
# The state sum of a split manifold

If no face of an oriented singular manifold meets two complementary sets of vertices, then its
simplicial invariants and its state sum are the products of those of the two parts.

## Main results

* `StateSum.stateSum_eq_mul_of_isSplitBy`: the state sum is multiplicative.
* `StateSum.stateSum_of_isEmpty`: it is one without vertices.
-/

open CategoryTheory MonoidalCategory Module Set

namespace Canon.StateSum

open OrderedSimplicialComplex

universe w v u t t' t'' i

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategory C] [IsFiniteSemisimpleSpherical k C]
  {V : Type t} [DecidableEq V] [Fintype V] {W : Type t'} [DecidableEq W] [Fintype W]
  {W' : Type t''} [DecidableEq W'] [Fintype W']
  (T : OrientedSingularManifold V) {e : W ↪ V} {e' : W' ↪ V} (he : T.IsSplitBy (range e))

theorem keepsEdges_part : KeepsEdges (T.part e he) T e := fun s => by
  have h : (![e (s.1 0), e (s.1 1)] : Fin 2 → V) = e ∘ s.1 := funext fun i => by
    fin_cases i <;> rfl
  unfold IsSimplexTuple
  rw [h]
  exact (mapSimplex e s).2

theorem mapEdge_part (s : (T.part e he).Simplex 1) :
    mapEdge (keepsEdges_part T he) s = mapSimplex e s :=
  Subtype.ext (funext fun i => by fin_cases i <;> rfl)

variable {T he}

/-- A contraction over all triangles does not see the states given. -/
theorem contract_univ_eq {l : T.Simplex 1 → C} (F : States T l → k) (S S' : States T l) :
    contract k T l Finset.univ F S = contract k T l Finset.univ F S' := by
  classical
  refine Finset.sum_congr rfl fun j _ => congrArg F (funext fun s => ?_)
  simp [Function.updateFinset]

variable (T he) in
/-- The contraction over the triangles of a part of the values of its tetrahedra is its simplicial
invariant. -/
theorem contract_part (l : T.Simplex 1 → C) (S : States T l) :
    contract k T l (Finset.univ.image (mapSimplex (K := T.toOrderedSimplicialComplex) e))
      (fun S => ∏ τ ∈ Finset.univ.image (mapSimplex (K := T.toOrderedSimplicialComplex) e),
        tetrahedronValue k T l (fun s => (S s).1) (fun s => (S s).2) τ) S =
      simplicialInvariant k (T.part e he) (pullLabel (keepsEdges_part T he) l) := by
  have h2 : ∀ s : (T.part e he).Simplex 2,
      (![e (s.1 0), e (s.1 1), e (s.1 2)] : Fin 3 → V) = (mapSimplex e s).1 := fun s =>
    funext fun i => by fin_cases i <;> rfl
  rw [simplicialInvariant_eq_contract, ← contract_univ_eq _ (pullStates (keepsEdges_part T he) l S),
    ← contract_map (K' := Finset.univ.image (mapSimplex (K := T.toOrderedSimplicialComplex) e))]
  · refine contract_congr (fun S => ?_) _
    rw [Finset.prod_image fun a _ b _ h => mapSimplex_injective e 3 h]
    exact Finset.prod_congr rfl fun τ _ => tetrahedronValue_map (he := keepsEdges_part T he) S τ
      (mapSimplex e τ) (funext fun i => by fin_cases i <;> rfl) rfl
  · intro s _
    unfold IsSimplexTuple
    rw [h2]
    exact (mapSimplex e s).2
  · intro t
    simp only [Finset.mem_image, Finset.mem_univ, true_and, h2]
    exact exists_congr fun s => ⟨fun h => h ▸ rfl, fun h => Subtype.ext h.symm⟩

variable (T he) in
/-- The simplicial invariant of a split manifold is the product of those of the parts. -/
theorem simplicialInvariant_eq_mul (hc : range e' = (range e)ᶜ) (l : T.Simplex 1 → C) :
    simplicialInvariant k T l =
      simplicialInvariant k (T.part e he) (pullLabel (keepsEdges_part T he) l) *
        simplicialInvariant k (T.part e' (hc ▸ he.compl))
          (pullLabel (keepsEdges_part T (hc ▸ he.compl)) l) := by
  classical
  have hb := fun n => mapSimplex_sum_bijective he hc n
  have hcompl : ∀ n, (Finset.univ.image (mapSimplex (K := T.toOrderedSimplicialComplex) e
      (n := n)))ᶜ = Finset.univ.image (mapSimplex (K := T.toOrderedSimplicialComplex) e') :=
    fun n => by
      ext s
      obtain ⟨x | x, rfl⟩ := (hb n).2 s
      · simp only [Sum.elim_inl, Finset.mem_compl, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun h => absurd ⟨x, rfl⟩ h,
          fun ⟨y, hy⟩ _ => Sum.inl_ne_inr ((hb n).1 (a₁ := .inl x) (a₂ := .inr y) hy.symm)⟩
      · simp only [Sum.elim_inr, Finset.mem_compl, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun _ => ⟨x, rfl⟩,
          fun _ ⟨y, hy⟩ => Sum.inl_ne_inr ((hb n).1 (a₁ := .inl y) (a₂ := .inr x) hy)⟩
  rw [simplicialInvariant_eq_contract_split
    (Finset.univ.image (mapSimplex (K := T.toOrderedSimplicialComplex) e))
    (Finset.univ.image (mapSimplex (K := T.toOrderedSimplicialComplex) e)) ?_]
  · simp only [hcompl, contract_part T (hc ▸ he.compl) l]
    refine Eq.trans ?_ (mul_comm _ _)
    rw [contract_congr fun S => mul_comm _ _, contract_mul fun _ _ _ => rfl, contract_part T he l]
  · intro τ hτ i
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hτ
    exact Finset.mem_image.2 ⟨x.face i, Finset.mem_univ _, mapSimplex_face e x i⟩

variable {ι : Type i} [Fintype ι] [DecidableEq ι] {J : ι → C}

open Classical in
variable (T he) in
/-- The state sum of a split manifold is the product of those of the parts. -/
theorem stateSum_eq_mul_of_isSplitBy (hJ : IsCompleteSimpleFamily k J)
    (hc : range e' = (range e)ᶜ) :
    stateSum k T J hJ =
      stateSum k (T.part e he) J hJ * stateSum k (T.part e' (hc ▸ he.compl)) J hJ := by
  have he' : T.IsSplitBy (range e') := hc ▸ he.compl
  let E := fun n => Equiv.ofBijective _ (mapSimplex_sum_bijective he hc n)
  let Ψ : (T.Simplex 1 → ι) ≃
      ((T.part e he).Simplex 1 → ι) × ((T.part e' he').Simplex 1 → ι) :=
    ((E 1).symm.arrowCongr (Equiv.refl ι)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  have hcard : Fintype.card (T.Simplex 0) =
      Fintype.card ((T.part e he).Simplex 0) + Fintype.card ((T.part e' he').Simplex 0) :=
    (Fintype.card_congr (E 0)).symm.trans Fintype.card_sum
  simp only [stateSum]
  rw [hcard, pow_add, mul_mul_mul_comm, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine congrArg _ (Fintype.sum_equiv Ψ _ _ fun j => ?_)
  have hl : pullLabel (keepsEdges_part T he) (fun s => J (j s)) = fun s => J ((Ψ j).1 s) :=
    funext fun s => congrArg (fun s => J (j s)) (mapEdge_part T he s)
  have hl' : pullLabel (keepsEdges_part T he') (fun s => J (j s)) = fun s => J ((Ψ j).2 s) :=
    funext fun s => congrArg (fun s => J (j s)) (mapEdge_part T he' s)
  rw [simplicialInvariant_eq_mul T he hc, hl, hl',
    ← Fintype.prod_equiv (E 1) (fun s => qdim k (J (j (E 1 s)))) _ fun s => rfl,
    Fintype.prod_sum_type, mul_mul_mul_comm]
  rfl

/-- Without vertices the state sum is one. -/
theorem stateSum_of_isEmpty [IsEmpty V] (T : OrientedSingularManifold V)
    (hJ : IsCompleteSimpleFamily k J) : stateSum k T J hJ = 1 := by
  have : ∀ n, IsEmpty (T.Simplex n) := fun n => ⟨fun s => isEmptyElim (s.1 0)⟩
  simp [stateSum, simplicialInvariant, pairingContraction]

end Canon.StateSum
