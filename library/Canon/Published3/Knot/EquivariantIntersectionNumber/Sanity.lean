/-
Tests for equivariant intersection numbers.
-/
import Canon.Lemmas.Links3.Knot.GreatCircleCrossing
import Canon.Published3.Knot.EquivariantIntersectionNumber

/-!
# Tests for `Published3.equivariantIntersectionNumber`

On the infinite cyclic covering of the complement of a great circle, an arc crosses a triangle of
height `m` once, in the translate by `t⁻ᵐ`, and the number is `T⁻ᵐ`.  The number is additive in both
chains; moving the 2-chain by the covering transformation divides it by `T`, so that it is linear in
the 1-chain and conjugate linear in the 2-chain over the Laurent polynomials.  The values of the
Blanchfield pairing are the quotients of these numbers.
-/

namespace Published3.EquivariantIntersectionNumberSanity

open AlgebraicTopology CategoryTheory Knot LaurentPolynomial Metric Opposite Simplicial
open scoped Manifold

/-- Example. On the covering of the complement of a great circle, the arc meets only the translate
by `t⁻ᵐ` of the triangle at height `m`, once and positively. -/
theorem equivariantIntersectionNumber_crossing (m : ℤ) :
    equivariantIntersectionNumber GreatCircleCrossing.isInfiniteCyclicCovering
      (Finsupp.single GreatCircleCrossing.arc 1)
      (Finsupp.single (GreatCircleCrossing.triangle m) 1) = T (-m) :=
  GreatCircleCrossing.intersectionPolynomial_eq m

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {E : Type}
  [TopologicalSpace E] {p : E → K.complement} {t : E ≃ₜ E}

/-- Use. The Blanchfield pairing of two classes is the equivariant intersection number of a cycle in
the first with a 2-chain that bounds `Δ` times a cycle in the second, divided by the conjugate of
`Δ`. -/
theorem isBlanchfieldValue_iff (h : IsLinkingNumberCovering K p t) (a b : t.DeckHomology h.1)
    (q : FractionRing ℤ[T;T⁻¹] ⧸
      LinearMap.range (Algebra.linearMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]))) :
    IsBlanchfieldValue h a b q ↔
      ∃ (α β : singularChain E 1) (Δ : ℤ[T;T⁻¹]) (c : singularChain E 2),
        singularChainBoundary E 1 α = 0 ∧
        cycleClass ℤ (singularChainComplexB ℤ E) 1
          ((singularChainLinearEquivFinsupp ℤ E 1).symm α) = a ∧
        singularChainBoundary E 1 β = 0 ∧
        cycleClass ℤ (singularChainComplexB ℤ E) 1
          ((singularChainLinearEquivFinsupp ℤ E 1).symm β) = b ∧
        (∀ σ ∈ α.support, ∀ ρ ∈ β.support,
          Disjoint (p '' Set.range (TopCat.toSSetObjEquiv (TopCat.of E) (op ⦋1⦌) σ))
            (p '' Set.range (TopCat.toSSetObjEquiv (TopCat.of E) (op ⦋1⦌) ρ))) ∧
        Δ ≠ 0 ∧ singularChainBoundary E 2 c = polynomialTranslate t Δ β ∧
        InGeneralPosition (fun e => ((p e : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
          EuclideanSpace ℝ (Fin 4))) t α c ∧
        q = pairingFraction (equivariantIntersectionNumber h.1 α c) Δ :=
  Iff.rfl

/-- The number of two chains is the sum of the numbers of their simplices, with multiplicities. -/
theorem equivariantIntersectionNumber_eq_sum (h : IsInfiniteCyclicCovering p t)
    (α : singularChain E 1) (c : singularChain E 2) :
    equivariantIntersectionNumber h α c = α.sum fun σ m => c.sum fun τ n =>
      C (m * n) * equivariantIntersectionNumber h (Finsupp.single σ 1) (Finsupp.single τ 1) := by
  rw [equivariantIntersectionNumber, intersectionPolynomial]
  refine Finsupp.sum_congr fun σ _ => Finsupp.sum_congr fun τ _ => ?_
  rw [equivariantIntersectionNumber, intersectionPolynomial, Finsupp.sum_single_index (by simp),
    Finsupp.sum_single_index (by simp), mul_finsum_mem]
  exact finsum_congr fun z => finsum_congr fun _ => by rw [← mul_assoc, ← map_mul, one_mul, one_mul]

/-- Property. The number is additive in the 1-chain and in the 2-chain. -/
theorem equivariantIntersectionNumber_add (h : IsInfiniteCyclicCovering p t)
    (α α' : singularChain E 1) (c c' : singularChain E 2) :
    equivariantIntersectionNumber h (α + α') c =
        equivariantIntersectionNumber h α c + equivariantIntersectionNumber h α' c ∧
      equivariantIntersectionNumber h α (c + c') =
        equivariantIntersectionNumber h α c + equivariantIntersectionNumber h α c' := by
  classical
  simp only [equivariantIntersectionNumber_eq_sum h (α + α'),
    equivariantIntersectionNumber_eq_sum h α, equivariantIntersectionNumber_eq_sum h α']
  constructor
  · refine Finsupp.sum_add_index' (fun σ => by simp) fun σ m m' => ?_
    rw [← Finsupp.sum_add]
    exact Finsupp.sum_congr fun τ _ => by rw [add_mul, map_add, add_mul]
  · rw [← Finsupp.sum_add]
    refine Finsupp.sum_congr fun σ _ => ?_
    exact Finsupp.sum_add_index' (fun τ => by simp) fun τ n n' => by rw [mul_add, map_add, add_mul]

/-- A covering transformation does not change the signs of the common points, which are read in the
sphere. -/
theorem crossingDet_translate {P : E → EuclideanSpace ℝ (Fin 4)} {g : E ≃ₜ E}
    (hP : ∀ e, P (g e) = P e) (σ : (TopCat.toSSet.obj (TopCat.of E)) _⦋1⦌)
    (τ : (TopCat.toSSet.obj (TopCat.of E)) _⦋2⦌) :
    crossingDet P σ ((TopCat.toSSet.map (TopCat.ofHom (g : C(E, E)))).app (op ⦋2⦌) τ) =
      crossingDet P σ τ := by
  have h :
      simplexInCoordinates P ((TopCat.toSSet.map (TopCat.ofHom (g : C(E, E)))).app (op ⦋2⦌) τ) =
        simplexInCoordinates P τ := by
    funext x
    rw [simplexInCoordinates, simplexInCoordinates]
    split_ifs
    · exact hP _
    · rfl
  funext x y
  rw [crossingDet, crossingDet, h]

/-- Property. Moving the 2-chain by `tᵏ` multiplies the number by `T⁻ᵏ`. -/
theorem equivariantIntersectionNumber_translate (h : IsInfiniteCyclicCovering p t)
    (α : singularChain E 1) (c : singularChain E 2) (k : ℤ) :
    equivariantIntersectionNumber h α (polynomialTranslate t (T k) c) =
      T (-k) * equivariantIntersectionNumber h α c := by
  have h1 : ∀ (σ : (TopCat.toSSet.obj (TopCat.of E)) _⦋1⦌)
      (τ : (TopCat.toSSet.obj (TopCat.of E)) _⦋2⦌),
      equivariantIntersectionNumber h (Finsupp.single σ 1) (Finsupp.single
        ((TopCat.toSSet.map (TopCat.ofHom ((t ^ k : E ≃ₜ E) : C(E, E)))).app (op ⦋2⦌) τ) 1) =
      T (-k) * equivariantIntersectionNumber h (Finsupp.single σ 1) (Finsupp.single τ 1) := by
    intro σ τ
    have hmem : ∀ z : ℤ × stdSimplex ℝ (Fin 2) × stdSimplex ℝ (Fin 3), z ∈ translateMeetings t σ
        ((TopCat.toSSet.map (TopCat.ofHom ((t ^ k : E ≃ₜ E) : C(E, E)))).app (op ⦋2⦌) τ) ↔
        (z.1 + k, z.2) ∈ translateMeetings t σ τ := fun z => by
      rw [translateMeetings, translateMeetings, Set.mem_ofPred_eq, Set.mem_ofPred_eq, zpow_add]
      rfl
    rw [equivariantIntersectionNumber, equivariantIntersectionNumber, intersectionPolynomial,
      intersectionPolynomial, Finsupp.sum_single_index (by simp),
      Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
      Finsupp.sum_single_index (by simp), mul_finsum_mem,
      crossingDet_translate fun e => congrArg (fun y : K.complement =>
        ((y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)))
        ((h.2.2.2.1 e _).2 ⟨k, rfl⟩).symm]
    refine finsum_mem_eq_of_bijOn (fun z => (z.1 + k, z.2)) ⟨fun z hz => (hmem z).1 hz,
      fun z _ z' _ hzz => ?_, fun z hz => ⟨(z.1 - k, z.2), (hmem _).2 ?_, by simp⟩⟩ fun z _ => ?_
    · have hzz' := Prod.ext_iff.1 hzz
      exact Prod.ext (add_right_cancel hzz'.1) hzz'.2
    · simpa using hz
    · rw [mul_left_comm, ← T_add, neg_add_cancel_comm_assoc]
  have h2 : polynomialTranslate t (T k) c = Finsupp.mapDomain
      ((TopCat.toSSet.map (TopCat.ofHom ((t ^ k : E ≃ₜ E) : C(E, E)))).app (op ⦋2⦌)) c := by
    simp only [polynomialTranslate, T, AddMonoidAlgebra.coeff_single]
    rw [Finsupp.sum_single_index (by simp), one_smul]
  rw [h2, equivariantIntersectionNumber_eq_sum, equivariantIntersectionNumber_eq_sum h α c,
    Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finsupp.sum_mapDomain_index (by simp) fun τ n n' => by rw [mul_add, map_add, add_mul],
    Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun τ _ => by rw [h1, mul_left_comm]

end Published3.EquivariantIntersectionNumberSanity
