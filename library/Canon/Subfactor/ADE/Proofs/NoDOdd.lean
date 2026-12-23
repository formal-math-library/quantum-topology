import Canon.Bridge.Proofs.Subfactor.FiniteDepth.Hyperfinite
import Canon.Lemmas.Graph.SmallNorm.Dynkin
import Canon.Lemmas.Subfactor.SubfactorFactor
import Canon.Subfactor.ADE.Proofs.ArmPhase
import Canon.Subfactor.ADE.Proofs.BaseLeaf
import Canon.Subfactor.ADE.Proofs.GraphIndex
import Canon.Subfactor.ADE.Statements

/-!
# No `D` with an odd index and no `E₇`: proof

The base of the principal graph is an end. In `E₇` the middle pointing is a short arm between two
longer ones, which is excluded. Otherwise some arm after the first has one edge, and the phase of
the new element at the branch gives `h ∣ (p + 1) (p + 2)` for the Coxeter number `h` and the
length `p` of the first arm. For `D_{k + 4}` with `h = 2 k + 6` this leaves only even `k`, and for
`E₇` with `h = 18` nothing.

## Main results

* `Subfactor.even_of_underlyingIsomorphic_dynkinTypeD`: `Dₙ` occurs only for even `n`.
* `Subfactor.not_underlyingIsomorphic_dynkinTypeE_seven`: `E₇` does not occur.
* `Subfactor.not_underlyingIsomorphic_dOdd_or_eSeven_proved`: the theorem.
-/

open scoped ENNReal Real

namespace Subfactor

open PointedGraph

universe u v

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {V : Type v} {Γ : PointedGraph V}

/-- A principal graph of type `Dₙ`, `n ≥ 4`, has `n` even. -/
theorem even_of_underlyingIsomorphic_dynkinTypeD (hΓ : VonNeumannAlgebra.IsPrincipalGraph N M Γ)
    {n : ℕ} (hn : 4 ≤ n) (hu : Γ.UnderlyingIsomorphic (dynkinTypeD n)) : Even n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  have h' : Γ.UnderlyingIsomorphic (threeArmTree (k + 1) 1 1) := by
    rw [show k + 1 = k + 4 - 3 by omega]
    exact hu
  have hlt := (ArmAngle.typeD k).jonesIndex_lt_four hΓ h'
  have hind : VonNeumannAlgebra.jonesIndex N M =
      ENNReal.ofReal ((2 * Real.cos (π / (2 * k + 6 : ℕ))) ^ 2) := by
    simpa [ArmAngle.typeD] using (ArmAngle.typeD k).jonesIndex_eq hΓ h'
  have hend : Γ.Isomorphic (threeArmTree 1 (k + 1) 1) → Even (k + 4) := fun h1 => by
    have h6 := Nat.le_of_dvd (by norm_num)
      (dvd_of_isomorphic_threeArmTree hΓ le_rfl (by omega) (by omega) hind h1)
    obtain rfl : k = 0 := by omega
    decide
  rcases isomorphic_threeArm_of_leaf h' (by omega) (walkCount_two_base_eq_one hΓ hlt) with
    h1 | h1 | ⟨-, h1⟩
  · have hdvd := dvd_of_isomorphic_threeArmTree hΓ (by omega) le_rfl (by omega) hind h1
    rw [show 2 * k + 6 = 2 * (k + 3) by omega] at hdvd
    obtain ⟨m, hm⟩ := Nat.dvd_of_mul_dvd_mul_right (Nat.succ_pos _)
      (show 2 * (k + 3) ∣ (k + 2) * (k + 3) from hdvd)
    exact ⟨m + 1, by omega⟩
  · exact hend h1
  · exact hend h1

/-- The diagram `E₇` is not a principal graph. -/
theorem not_underlyingIsomorphic_dynkinTypeE_seven
    (hΓ : VonNeumannAlgebra.IsPrincipalGraph N M Γ) :
    ¬ Γ.UnderlyingIsomorphic (dynkinTypeE 7) := fun hu => by
  have h' : Γ.UnderlyingIsomorphic (threeArmTree 3 2 1) := hu
  have hlt := ArmAngle.typeE7.jonesIndex_lt_four hΓ h'
  have hind : VonNeumannAlgebra.jonesIndex N M =
      ENNReal.ofReal ((2 * Real.cos (π / (18 : ℕ))) ^ 2) := by
    simpa [ArmAngle.typeE7] using ArmAngle.typeE7.jonesIndex_eq hΓ h'
  rcases isomorphic_threeArm_of_leaf h' (by omega) (walkCount_two_base_eq_one hΓ hlt) with
    h1 | h1 | ⟨-, h1⟩
  · have := dvd_of_isomorphic_threeArmTree hΓ (by omega) (by omega) (by omega) hind h1
    omega
  · have := dvd_of_isomorphic_threeArmTree hΓ (by omega) (by omega) (by omega) hind h1
    omega
  · exact not_isomorphic_threeArmTree_one hΓ hlt (by omega) le_rfl h1

/-- **No `D` with an odd index and no `E₇`.**

Route: `N` is of type II₁ by `VonNeumannAlgebra.IsIIOneFactor.of_jonesIndex_ne_top` and hyperfinite
by `Subfactor.isHyperfiniteB_of_jonesIndex_lt_four`, which uses no theorem of Connes. The list of
the Dynkin diagrams, which the page takes from Goodman, de la Harpe and Jones, is
`Subfactor.isDynkin_of_jonesIndex_lt_four`; that the base is an end is
`Subfactor.walkCount_two_base_eq_one`. The exclusions are the published ones: the rotation
multiplies the new element at the branch by a root of unity (`LambdaLattice.IsCapless.exists_phase`,
`Subfactor.Tower.pow_eq_one_of_side`), which the dimension one step further, as in Corollary 4.2.11,
determines (`LambdaLattice.IsCapless.pow_eq_phase`) from the Coxeter number
(`Subfactor.ArmAngle.jonesIndex_eq`); this gives a divisibility
(`Subfactor.dvd_of_isomorphic_threeArmTree`). Departure: every end may be the base, not only one
farthest from the branch; the short arm of `E₇` is excluded by
`Subfactor.not_isomorphic_threeArmTree_one`. The Gram matrix is the published one
(`LambdaLattice.IsCapless.tr_cupAt`), but its determinant is not computed: the recursion of a linear
relation between its columns takes its place (`LambdaLattice.IsCapless.row_eq_zero`). -/
theorem not_underlyingIsomorphic_dOdd_or_eSeven_proved {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (N R : VonNeumannAlgebra H)
    (hR : R.IsIIOneFactor) (hyp : R.IsHyperfiniteB) (hN : N.IsFactorB) (hNR : N ≤ R)
    (hind : VonNeumannAlgebra.jonesIndex N R < 4) :
    (N.IsIIOneFactor ∧ N.IsHyperfiniteB) ∧
      (∃ (V : Type) (Γ : PointedGraph V), VonNeumannAlgebra.IsPrincipalGraph N R Γ) ∧
      ∀ (V : Type v) (Γ : PointedGraph V), VonNeumannAlgebra.IsPrincipalGraph N R Γ →
        (Finite V ∧ Γ.IsConnected ∧ Γ.graphNorm < 2) ∧
          (∀ n, 5 ≤ n → Odd n → ¬ Γ.UnderlyingIsomorphic (dynkinTypeD n)) ∧
          ¬ Γ.UnderlyingIsomorphic (dynkinTypeE 7) ∧
          ((∃ n, 1 ≤ n ∧ Γ.UnderlyingIsomorphic (dynkinTypeA n)) ∨
            (∃ n, 2 ≤ n ∧ Γ.UnderlyingIsomorphic (dynkinTypeD (2 * n))) ∨
            Γ.UnderlyingIsomorphic (dynkinTypeE 6) ∨ Γ.UnderlyingIsomorphic (dynkinTypeE 8)) := by
  have hII := VonNeumannAlgebra.IsIIOneFactor.of_jonesIndex_ne_top hN hR hNR (ne_top_of_lt hind)
  refine ⟨⟨hII, isHyperfiniteB_of_jonesIndex_lt_four N R hII hR hyp hNR hind⟩,
    exists_isPrincipalGraph_of_jonesIndex_ne_top hII hR hNR (ne_top_of_lt hind), fun V Γ hΓ => ?_⟩
  have hshape := isDynkin_of_jonesIndex_lt_four hΓ hind
  have hE7 := not_underlyingIsomorphic_dynkinTypeE_seven hΓ
  refine ⟨⟨finite_of_isDynkin hshape, connected_support_of_isPrincipalGraph hΓ,
    hshape.graphNorm_lt Γ⟩, fun n hn hodd hu => Nat.not_even_iff_odd.2 hodd
      (even_of_underlyingIsomorphic_dynkinTypeD hΓ (by omega) hu), hE7, ?_⟩
  rcases hshape.underlyingIsomorphic with h | ⟨n, hn, h⟩ | h | h | h
  · exact .inl h
  · obtain ⟨m, rfl⟩ := even_of_underlyingIsomorphic_dynkinTypeD hΓ hn h
    exact .inr (.inl ⟨m, by omega, by rwa [two_mul]⟩)
  · exact .inr (.inr (.inl h))
  · exact absurd h hE7
  · exact .inr (.inr (.inr h))

end Subfactor
