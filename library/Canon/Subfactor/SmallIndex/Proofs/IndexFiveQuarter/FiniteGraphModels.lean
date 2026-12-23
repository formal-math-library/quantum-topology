/-
The models of index 3 + √5 with known finite graphs.
-/
import Canon.Lemmas.TopologicalTheories.Subfactor.SpokeModels.ForkedGraph
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.ModelClasses
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.ModelFamily
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.SpokeModels
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.ThirdQuotientModel
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.TwoDTwoModel

/-!
# The models with finite graphs

The third quotient, the 2D2 subfactor, their duals, and the spoke models at index `3 + √5` have
pairs of finite graphs of different sizes. At the base of either graph they have at most `3` closed
walks of length four and between `15` and `44` of length eight.

## Main definitions

* `FarTopology.Subfactor.HasGraphs`

## Main results

* `FarTopology.Subfactor.HasGraphs.of_dual`
* `FarTopology.Subfactor.exists_seven_graph_models`
-/

open VonNeumannAlgebra (jonesIndex)
open SmallIndexSubfactors
open Module

namespace FarTopology.Subfactor

open _root_.Subfactor

universe u v w

/-- Finite principal and dual principal graphs with the numbers of vertices `c`, and with at most
`3` closed walks of length four and between `15` and `44` of length eight at the base of either. -/
def HasGraphs {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (c : ℕ × ℕ) (N M : VonNeumannAlgebra H) : Prop :=
  ∃ (V W : Type) (_ : Finite V) (_ : Finite W) (Γ : PointedGraph V) (Δ : PointedGraph W),
    N.IsPrincipalGraph M Γ ∧ N.IsDualPrincipalGraph M Δ ∧ (Nat.card V, Nat.card W) = c ∧
      (Γ.walkCount 4 Γ.base ≤ 3 ∧ 15 ≤ Γ.walkCount 8 Γ.base ∧ Γ.walkCount 8 Γ.base ≤ 44) ∧
      (Δ.walkCount 4 Δ.base ≤ 3 ∧ 15 ≤ Δ.walkCount 8 Δ.base ∧ Δ.walkCount 8 Δ.base ≤ 44)

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {N M : VonNeumannAlgebra H} {P Q : VonNeumannAlgebra K} {c d : ℕ × ℕ}

/-- The boxes `A 0 2` and `A 0 4` of an inclusion with such graphs. -/
theorem HasGraphs.finrank_bounds (h : HasGraphs c N M) {𝔄 : Type w} [Ring 𝔄] [StarRing 𝔄]
    [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {G : CommutingSquareLattice 𝔄}
    (hG : IsStandardInvariant N M G) :
    finrank ℂ (G.alg 0 2) ≤ 3 ∧ 15 ≤ finrank ℂ (G.alg 0 4) ∧ finrank ℂ (G.alg 0 4) ≤ 44 := by
  obtain ⟨V, W, _, _, Γ, Δ, hΓ, -, -, hw, -⟩ := h
  rw [finrank_alg_eq_walkCount hG hΓ 2, finrank_alg_eq_walkCount hG hΓ 4]
  exact hw

/-- **The dual has the graphs exchanged.** -/
theorem HasGraphs.of_dual (h : HasGraphs c N M) (hext : IsExtremal N M)
    (hd : HaveDualStandardInvariants N M P Q) (hd' : HaveDualStandardInvariants P Q N M) :
    HasGraphs c.swap P Q := by
  obtain ⟨V, W, i, j, Γ, Δ, hΓ, hΔ, rfl, hw, hw'⟩ := h
  exact ⟨W, V, j, i, Δ, Γ, (isPrincipalGraph_of_haveDual hext hd Δ).2 hΔ,
    (isPrincipalGraph_of_haveDual (isExtremal_of_haveDual hd hext) hd' Γ).1 hΓ, rfl, hw', hw⟩

/-- Inclusions with the same standard invariant have graphs of the same sizes. -/
theorem HasGraphs.eq_of_haveIsomorphic (h : HasGraphs c N M) (h' : HasGraphs d P Q)
    (hm : IsModel N M) (hiso : HaveIsomorphicStandardInvariants N M P Q) : c = d := by
  obtain ⟨V, W, _, _, Γ, Δ, hΓ, hΔ, rfl, -, -⟩ := h
  obtain ⟨V', W', _, _, Γ', Δ', hΓ', hΔ', rfl, -, -⟩ := h'
  obtain ⟨R, S, hRS, hd, -⟩ := hm.exists_dual
  have hΔ'' := (isPrincipalGraph_of_haveDual hm.isExtremal hd Δ').2
    ((isDualPrincipalGraph_congr hm.2.2.1 hm.isExtremal hiso Δ').2 hΔ')
  have hS : HaveIsomorphicStandardInvariants R S R S :=
    haveIsomorphic_refl hRS.1 hRS.2.1 hRS.2.2.1.1 hRS.index_ne_top
  rw [card_eq_of_haveIsomorphic hm.isExtremal hiso hΓ hΓ',
    card_eq_of_haveIsomorphic hRS.isExtremal hS
      ((isPrincipalGraph_of_haveDual hm.isExtremal hd Δ).2 hΔ) hΔ'']

/-- Closed walks at a base with one neighbour `x`, by the walks of length four. -/
theorem walkCount_of_leaf {V : Type} [Fintype V] [DecidableEq V] (Γ : PointedGraph V) (x : V)
    (hx : ∀ v, Γ.adj v Γ.base = if v = x then 1 else 0) :
    Γ.walkCount 4 Γ.base = ∑ v, Γ.adj x v ^ 2 ∧
      Γ.walkCount 8 Γ.base = ∑ v, (∑ u, (∑ t, Γ.adj x t * Γ.adj t u) * Γ.adj u v) ^ 2 := by
  have step : ∀ n v, Γ.walkCount (n + 1) v = ∑ u, Γ.walkCount n u * Γ.adj v u := fun n v => by
    rw [PointedGraph.walkCount_succ, finsum_eq_sum_of_fintype]
  have h1 : ∀ v, Γ.walkCount 1 v = if v = x then 1 else 0 := fun v =>
    (Γ.walkCount_one v).trans (hx v)
  have h2 : ∀ v, Γ.walkCount 2 v = Γ.adj x v := fun v => by
    simp [step 1, h1, Γ.adj_comm v x]
  have h3 : ∀ v, Γ.walkCount 3 v = ∑ t, Γ.adj x t * Γ.adj t v := fun v => by
    rw [step 2]
    exact Finset.sum_congr rfl fun t _ => by rw [h2, Γ.adj_comm v t]
  have h4 : ∀ v, Γ.walkCount 4 v = ∑ u, (∑ t, Γ.adj x t * Γ.adj t u) * Γ.adj u v := fun v => by
    rw [step 3]
    exact Finset.sum_congr rfl fun u _ => by rw [h3, Γ.adj_comm v u]
  refine ⟨?_, ?_⟩
  · rw [show 4 = 2 * 2 from rfl, walkCount_two_mul]
    exact Finset.sum_congr rfl fun v _ => by rw [h2]
  · rw [show 8 = 2 * 4 from rfl, walkCount_two_mul]
    exact Finset.sum_congr rfl fun v _ => by rw [h4]

/-- The bounds on closed walks, read from the adjacencies. -/
theorem walkCount_le_of_leaf {V : Type} [Fintype V] [DecidableEq V] (Γ : PointedGraph V) (x : V)
    (hx : ∀ v, Γ.adj v Γ.base = if v = x then 1 else 0) (h4 : ∑ v, Γ.adj x v ^ 2 ≤ 3)
    (h8 : 15 ≤ ∑ v, (∑ u, (∑ t, Γ.adj x t * Γ.adj t u) * Γ.adj u v) ^ 2 ∧
      ∑ v, (∑ u, (∑ t, Γ.adj x t * Γ.adj t u) * Γ.adj u v) ^ 2 ≤ 44) :
    Γ.walkCount 4 Γ.base ≤ 3 ∧ 15 ≤ Γ.walkCount 8 Γ.base ∧ Γ.walkCount 8 Γ.base ≤ 44 := by
  rw [(walkCount_of_leaf Γ x hx).1, (walkCount_of_leaf Γ x hx).2]
  exact ⟨h4, h8⟩

/-- A family of one model with given graphs and its dual. -/
theorem exists_graph_pair
    (h : ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (N M : VonNeumannAlgebra H), IsModel N M ∧ HasGraphs c N M) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H), IsModel N M ∧ HasGraphs c.swap N M := by
  obtain ⟨H, _, _, _, N, M, hm, hg⟩ := h
  obtain ⟨P, Q, hPQ, hd, hd'⟩ := hm.exists_dual
  exact ⟨H, inferInstance, inferInstance, inferInstance, P, Q, hPQ,
    hg.of_dual hm.isExtremal hd hd'⟩

/-- The third quotient has graphs with eighteen and twelve vertices. -/
theorem hasGraphs_thirdQuotient :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H), IsModel N M ∧ HasGraphs (18, 12) N M := by
  obtain ⟨H, i₁, i₂, i₃, N, M, hN, hM, hirr, hidx, hT, hΓ, hΔ, -⟩ := exists_thirdQuotient.{u}
  exact ⟨H, i₁, i₂, i₃, N, M, ⟨hN, hM, hirr, hidx, hT⟩, Fin 18, Fin 12, inferInstance,
    inferInstance, _, _, hΓ, hΔ, by simp,
    walkCount_le_of_leaf _ 14 (by decide) (by decide +kernel) (by decide +kernel),
    walkCount_le_of_leaf _ 6 (by decide) (by decide +kernel) (by decide +kernel)⟩

/-- The 2D2 subfactor has graphs with ten and eight vertices. -/
theorem hasGraphs_twoDTwo :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H), IsModel N M ∧ HasGraphs (10, 8) N M := by
  obtain ⟨H, i₁, i₂, i₃, N, M, hN, hM, hirr, hidx, hT, hΓ, hΔ, -⟩ := exists_twoDTwo.{u}
  exact ⟨H, i₁, i₂, i₃, N, M, ⟨hN, hM, hirr, hidx, hT⟩, Fin 10, Fin 8, inferInstance,
    inferInstance, _, _, hΓ, hΔ, by simp,
    walkCount_le_of_leaf _ 6 (by decide) (by decide +kernel) (by decide +kernel),
    walkCount_le_of_leaf _ 4 (by decide) (by decide +kernel) (by decide +kernel)⟩

/-- The spoke model of the Klein group has two graphs with thirteen vertices. -/
theorem hasGraphs_kleinSpoke :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H), IsModel N M ∧ HasGraphs (13, 13) N M := by
  obtain ⟨H, i₁, i₂, i₃, N, M, hN, hM, hirr, hidx, hT, hΓ, hΔ⟩ := exists_kleinSpoke.{u}
  have hw := walkCount_le_of_leaf (spokeGraph (ZMod 2 × ZMod 2)) (some (0, 1)) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  exact ⟨H, i₁, i₂, i₃, N, M, ⟨hN, hM, hirr, hidx, hT⟩, _, _, inferInstance, inferInstance, _, _,
    hΓ, hΔ, by simp, hw, hw⟩

/-- The spoke model of the cyclic group has graphs with thirteen and eleven vertices. -/
theorem hasGraphs_cyclicSpoke :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H), IsModel N M ∧ HasGraphs (13, 11) N M := by
  obtain ⟨H, i₁, i₂, i₃, N, M, hN, hM, hirr, hidx, hT, hΓ, hΔ⟩ := exists_cyclicSpoke.{u}
  exact ⟨H, i₁, i₂, i₃, N, M, ⟨hN, hM, hirr, hidx, hT⟩, _, _, inferInstance, inferInstance, _, _,
    hΓ, hΔ, by simp,
    walkCount_le_of_leaf _ (some (0, 1)) (by decide +kernel) (by decide +kernel)
      (by decide +kernel),
    walkCount_le_of_leaf _ 1 (by decide) (by decide +kernel) (by decide +kernel)⟩

/-- **Seven models with finite graphs**: the third quotient, 2D2, their duals and the three spoke
models with arms of length three. -/
theorem exists_seven_graph_models :
    ∃ (H : Fin 7 → Type u) (_ : ∀ k, NormedAddCommGroup (H k))
      (_ : ∀ k, InnerProductSpace ℂ (H k)) (_ : ∀ k, CompleteSpace (H k))
      (N M : ∀ k, VonNeumannAlgebra (H k)),
      (∀ k, IsModel (N k) (M k) ∧ ∃ c : ℕ × ℕ, HasGraphs c (N k) (M k)) ∧
      ∀ k l, HaveIsomorphicStandardInvariants (N k) (M k) (N l) (M l) → k = l := by
  let c : Fin 7 → ℕ × ℕ :=
    ![(18, 12), (12, 18), (10, 8), (8, 10), (13, 13), (13, 11), (11, 13)]
  have hc : Function.Injective c := by decide
  have h : ∀ k, ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (N M : VonNeumannAlgebra H), IsModel N M ∧ HasGraphs (c k) N M := by
    intro k
    fin_cases k
    exacts [hasGraphs_thirdQuotient, exists_graph_pair hasGraphs_thirdQuotient, hasGraphs_twoDTwo,
      exists_graph_pair hasGraphs_twoDTwo, hasGraphs_kleinSpoke, hasGraphs_cyclicSpoke,
      exists_graph_pair hasGraphs_cyclicSpoke]
  choose H i₁ i₂ i₃ N M hm hg using h
  exact ⟨H, i₁, i₂, i₃, N, M, fun k => ⟨hm k, c k, hg k⟩,
    fun k l hiso => hc ((hg k).eq_of_haveIsomorphic (hg l) (hm k) hiso)⟩

end FarTopology.Subfactor
