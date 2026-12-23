import Canon.Other.Proofs.Lemmas.QuantumGroup.Theta.TropicalExchange
import Canon.Other.Proofs.Lemmas.Skein.BraceletTheta.Density.Flips

/-!
# Chains of seeds along chains of flips

A flip of a triangulation whose seeds are known mutates a seed that models it, and then the mutated
exponent of the edges is the point seen from the mutation by the tropical exchange. So a chain of
flips gives a chain of mutations, and every exponent comes near a point that some chain of mutations
of the seed of a triangulation makes non-negative at the mutable indices.

## Main results

* `Canon.IdealTriangulation.IsSeedModel.exists_isTropicalStep`
* `Canon.IdealTriangulation.IsSeedModel.exists_tropicalSteps`
* `Canon.IdealTriangulation.exists_tropicalSteps_smul_add_one_nonneg`
-/

noncomputable section

open scoped LaurentPolynomial

namespace Canon

open MarkedSurface

namespace IdealTriangulation

variable {S : MarkedSurface} {k : Type} [CommRing k] {v : kˣ} {D : Type*} [DivisionRing D]
  [Algebra k D] {ι : MullerAlgebra S k v →ₐ[k] D} {D₀ : Type*} [DivisionRing D₀]
  [Algebra ℤ[T;T⁻¹] D₀] {ι₀ : MullerAlgebra S ℤ[T;T⁻¹] halfVariable →ₐ[ℤ[T;T⁻¹]] D₀}
  {κ : Type*} [DecidableEq κ] [Fintype κ] {ex : Finset κ}
  {p q : Σ T : IdealTriangulation S, Fin T.numEdges → ℤ} {σ : Fin p.1.numEdges ≃ κ}
  {Q : QuantumSeed v D ex}

namespace IsSeedModel

/-- A flip that carries an exponent is a tropical step from a seed that models the triangulation to
one that models its flip. -/
theorem exists_isTropicalStep (hb : S.BoundaryMarked)
    (hseed : ∀ T : IdealTriangulation S,
      ∃ Q : QuantumSeed v D T.gluing.interiorEdges, T.IsTriangulationSeed ι Q)
    (hseed₀ : ∀ T : IdealTriangulation S,
      ∃ Q : QuantumSeed halfVariable D₀ T.gluing.interiorEdges, T.IsTriangulationSeed ι₀ Q)
    (hm : p.1.IsSeedModel ι σ Q) (h : IsExponentFlip p q) :
    ∃ (Q' : QuantumSeed v D ex) (τ : Fin q.1.numEdges ≃ κ), q.1.IsSeedModel ι τ Q' ∧
      QuantumSeed.IsTropicalStep (Q, p.2 ∘ σ.symm) (Q', q.2 ∘ τ.symm) := by
  obtain ⟨f₁, k₁, f₂, k₂, hn, X, Y, A, B, C, D', τ, σ₁, σ₂, hne, hside, hflip, hedge, hY, hE, hx⟩ :=
    h
  set i := p.1.side f₁ k₁ with hidef
  have hi : i ∈ p.1.gluing.interiorEdges := by
    have hsub : ({(f₁, k₁), (f₂, k₂)} : Set (Fin p.1.numFaces × Fin 3)) ⊆
        p.1.gluing.incidences i := by
      rintro s (rfl | rfl)
      exacts [rfl, hside.symm]
    have h2 := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_pair fun e => hne (congrArg Prod.fst e)] at h2
    rw [TriangleGluing.interiorEdges, Set.Finite.mem_toFinset]
    show (p.1.gluing.incidences i).ncard = 2
    have h3 : (p.1.gluing.incidences i).ncard = 1 ∨ (p.1.gluing.incidences i).ncard = 2 :=
      p.1.gluing.ncard_incidences i
    omega
  obtain ⟨Q₁, h₁⟩ := hseed p.1
  obtain ⟨Q₁', h₁'⟩ := hseed q.1
  obtain ⟨Q₀, h₀⟩ := hseed₀ p.1
  obtain ⟨Q₀', h₀'⟩ := hseed₀ q.1
  refine ⟨_, _, hm.mutate hflip hn hedge h₁ h₁' h₀ h₀' hY hi
    (hE.map_eq_exchangeSum hne hside h₀ h₁ ⟨_, hi⟩ rfl)
    (hE.map_eq_exchangeSum hne hside h₀ h₀ ⟨_, hi⟩ rfl),
    ⟨σ i, (hm.mem_iff i).2 hi⟩, QuantumSeed.isMutationAt_mutate _ _, funext fun l => ?_⟩
  obtain ⟨j, rfl⟩ := σ.surjective l
  have hcast : (finCongr hn.symm).symm j = Fin.cast hn j := rfl
  simp only [Function.comp_apply, Equiv.symm_trans_apply, Equiv.symm_apply_apply, hcast, hx,
    QuantumSeed.tropicalExchange, σ.injective.eq_iff]
  rcases eq_or_ne j i with rfl | hj
  · simp [TriangleGluing.flipExponent]
  · rw [if_neg hj, TriangleGluing.flipExponent_eq (p.1.not_transGen_nextCorner hb) hi hj,
      hm.exchangeMatrix_eq j ⟨i, hi⟩ ((hm.mem_iff i).2 hi)]
    simp only [max_comm (0 : ℤ), min_comm (0 : ℤ)]

/-- A chain of flips gives a chain of tropical steps. -/
theorem exists_tropicalSteps (hb : S.BoundaryMarked)
    (hseed : ∀ T : IdealTriangulation S,
      ∃ Q : QuantumSeed v D T.gluing.interiorEdges, T.IsTriangulationSeed ι Q)
    (hseed₀ : ∀ T : IdealTriangulation S,
      ∃ Q : QuantumSeed halfVariable D₀ T.gluing.interiorEdges, T.IsTriangulationSeed ι₀ Q)
    (hm : p.1.IsSeedModel ι σ Q) (h : Relation.ReflTransGen IsExponentFlip p q) :
    ∃ (Q' : QuantumSeed v D ex) (τ : Fin q.1.numEdges ≃ κ), q.1.IsSeedModel ι τ Q' ∧
      Relation.ReflTransGen QuantumSeed.IsTropicalStep (Q, p.2 ∘ σ.symm) (Q', q.2 ∘ τ.symm) := by
  induction h with
  | refl => exact ⟨Q, σ, hm, .refl⟩
  | tail _ hstep ih =>
    obtain ⟨Q', τ, hm', hQ'⟩ := ih
    obtain ⟨Q'', τ', hm'', hQ''⟩ := hm'.exists_isTropicalStep hb hseed hseed₀ hstep
    exact ⟨Q'', τ', hm'', hQ'.tail hQ''⟩

end IsSeedModel

/-- For every exponent `x` some multiples `K` make `K x + 1` non-negative at the mutable indices of
a seed that models a triangulation and is reached from that of `T` by mutations. -/
theorem exists_tropicalSteps_smul_add_one_nonneg (hb : S.BoundaryMarked)
    (hflips : HasExchangeFlips S)
    (hseed : ∀ T : IdealTriangulation S,
      ∃ Q : QuantumSeed v D T.gluing.interiorEdges, T.IsTriangulationSeed ι Q)
    (hseed₀ : ∀ T : IdealTriangulation S,
      ∃ Q : QuantumSeed halfVariable D₀ T.gluing.interiorEdges, T.IsTriangulationSeed ι₀ Q)
    {T : IdealTriangulation S} {Q : QuantumSeed v D T.gluing.interiorEdges}
    (hQ : T.IsTriangulationSeed ι Q) (x : Fin T.numEdges → ℤ) :
    ∃ K₀ : ℕ, 0 < K₀ ∧ ∀ K : ℕ, 0 < K → K₀ ∣ K →
      ∃ (T' : IdealTriangulation S) (τ : Fin T'.numEdges ≃ Fin T.numEdges)
        (Q' : QuantumSeed v D T.gluing.interiorEdges) (x' : Fin T.numEdges → ℤ),
        T'.IsSeedModel ι τ Q' ∧
        Relation.ReflTransGen QuantumSeed.IsTropicalStep
          (Q, fun a => (K : ℤ) * x a + 1) (Q', x') ∧
        ∀ j ∈ T.gluing.interiorEdges, 0 ≤ x' j := by
  obtain ⟨K₀, hK₀, h⟩ := exists_exponentFlips_smul_add_one_nonneg hb hflips T x
  refine ⟨K₀, hK₀, fun K hK hdvd => ?_⟩
  obtain ⟨q, hq, hnn⟩ := h K hK hdvd
  obtain ⟨Q', τ, hm, hsteps⟩ := hQ.isSeedModel.exists_tropicalSteps hb hseed hseed₀
    (p := ⟨T, fun a => (K : ℤ) * x a + 1⟩) hq
  refine ⟨q.1, τ, Q', q.2 ∘ τ.symm, hm, hsteps, fun j hj => hnn _ ?_⟩
  rwa [← hm.mem_iff, Equiv.apply_symm_apply]

end IdealTriangulation

end Canon

end
