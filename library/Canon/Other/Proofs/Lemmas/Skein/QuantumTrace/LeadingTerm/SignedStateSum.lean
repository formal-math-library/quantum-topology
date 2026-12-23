import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.LeadingTerm.ForcedState
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.LeadingTerm.TriangleValue

/-!
# The leading term of the trace of a tangle with signs

When a tangle is cut into vertical arcs at the corners of triangles, one above the other, the
states with non-zero value are those without bad arcs. If only one compatible state is without
bad arcs, the trace is a unit multiple of one monomial, over any commutative ring.

## Main results

* `Canon.IdealTriangulation.exists_eq_smul_monomial_of_signedStateSum`: the trace is a unit
  multiple of one monomial if one compatible state is without bad arcs.
-/

noncomputable section

open scoped TensorProduct Manifold

namespace Canon.IdealTriangulation

open Skein BasedQuantumTorus MulOpposite

variable {S : MarkedSurface} {R : Type*} [CommRing R] (T : IdealTriangulation S) (ω : Rˣ)
  (G : SurfaceGluing S) (Tp : ∀ k, IdealTriangulation (G.piece k))
  (π : ∀ k, Fin (Tp k).numEdges → Fin T.numEdges)
  (g : ∀ k, StatedSkeinAlgebra (G.piece k).puncturedOrientation ω⁻¹ →ₐ[R]
    ((Tp k).gluing.ChekhovFockAlgebra ω)ᵐᵒᵖ)

/-- The values of the triangles on the states of tangles made of vertical arcs at corners, one
above the other: zero at a bad arc, else unit monomials of the sums of signs. -/
theorem exists_coeff_value_eq_smul_monomial (hpiece : ∀ k, (G.piece k).IsIdealTriangle)
    (hcorner : ∀ k, (Tp k).HasCornerValues ω fun α =>
      unop (g k (StatedSkeinAlgebra.mk (G.piece k).puncturedOrientation ω⁻¹ α)))
    (β : ∀ k, Tangle (G.piece k).punctured) (hloop : ∀ k, (β k).numLoops = 0)
    (hinj : ∀ k i, Set.InjOn (fun t => ((β k).arc i t).proj.1) (Set.Icc 0 1))
    (hvert : ∀ k i, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ c > (0 : ℝ), ((β k).arc i t).vector = (0, c))
    (onEdge : ∀ k, (β k).End → Fin (Tp k).numEdges)
    (hedge : ∀ k p, (Tp k).EndOnEdge (β k) p (onEdge k p))
    (b : ∀ k, Fin (β k).numArcs → Bool)
    (hb : ∀ k i, ∃ f n, (Tp k).side f (n + 1) = onEdge k (i, b k i) ∧
      (Tp k).side f n = onEdge k (i, !b k i))
    (r : ∀ k, Fin (β k).numArcs → ℤ) (hr : ∀ k, Function.Injective (r k))
    (hsep : ∀ k i j, r k i < r k j → (β k).IsBelow i j)
    (k : Fin G.numPieces) (s : (β k).End → ℤˣ) :
    ∃ c : R, unop (g k (StatedSkeinAlgebra.mk (G.piece k).puncturedOrientation ω⁻¹ ⟨β k, s⟩)) =
        c • monomial ω (Tp k).gluing.skewAdjacency (signSum (onEdge k) s) ∧
      (c ≠ 0 → ∀ i, ¬(s (i, b k i) = -1 ∧ s (i, !b k i) = 1)) ∧
      ((∀ i, ¬(s (i, b k i) = -1 ∧ s (i, !b k i) = 1)) → IsUnit c) := by
  obtain ⟨z, hz⟩ := exists_value_eq_zpow_smul_monomial (hpiece k) (Tp k) ω (g k) (hcorner k)
    ⟨β k, s⟩ (hloop k) (hinj k) (hvert k) (onEdge k) (hedge k) (b k) (hb k) (r k) (hr k) (hsep k)
  refine ⟨_, hz, fun h i hi => h ?_, fun h => ?_⟩
  · exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) (if_pos hi))
  · rw [Fintype.prod_eq_one _ fun i => if_neg (h i), mul_one]
    exact Units.isUnit _

variable (hπ : ∀ i, ∃ k e, π k e = i)
include hπ

/-- The trace of a tangle cut into vertical arcs at corners of the triangles, one above the
other, is a unit multiple of the monomial of the one compatible state without bad arcs. -/
theorem exists_eq_smul_monomial_of_signedStateSum (hpiece : ∀ k, (G.piece k).IsIdealTriangle)
    (hcorner : ∀ k, (Tp k).HasCornerValues ω fun α =>
      unop (g k (StatedSkeinAlgebra.mk (G.piece k).puncturedOrientation ω⁻¹ α)))
    {x : T.gluing.ChekhovFockAlgebra ω} {α : StatedTangle S.punctured}
    (β : ∀ k, Tangle (G.piece k).punctured)
    (hsum : gluingMapPi ω T.gluing.skewAdjacency ω (fun k => (Tp k).gluing.skewAdjacency) π x =
      ∑ s ∈ G.compatibleStates α β, PiTensorProduct.tprod R fun k =>
        unop (g k (StatedSkeinAlgebra.mk (G.piece k).puncturedOrientation ω⁻¹ ⟨β k, s k⟩)))
    (hloop : ∀ k, (β k).numLoops = 0)
    (hinj : ∀ k i, Set.InjOn (fun t => ((β k).arc i t).proj.1) (Set.Icc 0 1))
    (hvert : ∀ k i, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ c > (0 : ℝ), ((β k).arc i t).vector = (0, c))
    (onEdge : ∀ k, (β k).End → Fin (Tp k).numEdges)
    (hedge : ∀ k p, (Tp k).EndOnEdge (β k) p (onEdge k p))
    (b : ∀ k, Fin (β k).numArcs → Bool)
    (hb : ∀ k i, ∃ f n, (Tp k).side f (n + 1) = onEdge k (i, b k i) ∧
      (Tp k).side f n = onEdge k (i, !b k i))
    (r : ∀ k, Fin (β k).numArcs → ℤ) (hr : ∀ k, Function.Injective (r k))
    (hsep : ∀ k i j, r k i < r k j → (β k).IsBelow i j)
    {s₀ : ∀ k, (β k).End → ℤˣ} (hs₀ : G.IsCompatibleState α β s₀)
    (hbad : SurfaceGluing.HasNoBadArc b s₀)
    (huniq : ∀ s, G.IsCompatibleState α β s → SurfaceGluing.HasNoBadArc b s → s = s₀)
    (m : Fin T.numEdges → ℤ) (hm : ∀ k e, m (π k e) = signSum (onEdge k) (s₀ k) e) :
    ∃ c : R, IsUnit c ∧ x = c • monomial ω T.gluing.skewAdjacency m := by
  classical
  choose c hc hzero hunit using exists_coeff_value_eq_smul_monomial ω G Tp g hpiece hcorner β
    hloop hinj hvert onEdge hedge b hb r hr hsep
  have hone : ∀ s ∈ G.compatibleStates α β, (∀ k, c k (s k) ≠ 0) → s = s₀ := fun s hs hne =>
    huniq s (Finset.mem_filter.1 hs).2 fun k => hzero k _ (hne k)
  obtain ⟨hrepr, -⟩ := repr_eq_prod_and_le_of_sum (u := ω) π hπ (G.compatibleStates α β) _ hsum
    (fun s k => c k (s k)) (fun s k => signSum (onEdge k) (s k)) (fun s _ k => hc k (s k)) m
    (fun s hs hne k e => by rw [hone s hs hne, hm k e]) (s₀ := s₀)
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, hs₀⟩) (fun k e => (hm k e).symm)
    fun s hs hne _ => hone s hs hne
  refine ⟨∏ k, c k (s₀ k), IsUnit.prod_iff.2 fun k _ => hunit k _ (hbad k),
    (basis ω T.gluing.skewAdjacency).repr.injective (Finsupp.ext fun a => ?_)⟩
  rw [map_smul, basis_repr_monomial, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.single_apply]
  split_ifs with h
  · rw [← h, hrepr]
  by_contra ha
  obtain ⟨s, hs, hne, hex⟩ := exists_of_repr_ne_zero_of_sum (u := ω) π hπ
    (G.compatibleStates α β) _ hsum (fun s k => c k (s k))
    (fun s k => signSum (onEdge k) (s k)) (fun s _ k => hc k (s k)) ha
  refine h (funext fun i => ?_)
  obtain ⟨k, e, rfl⟩ := hπ i
  rw [hm, ← hone s hs hne]
  exact congrFun (hex k) e

end Canon.IdealTriangulation
