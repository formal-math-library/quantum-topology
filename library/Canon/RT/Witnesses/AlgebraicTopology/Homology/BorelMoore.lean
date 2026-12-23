import Canon.AlgebraicTopology.Homology.BorelMoore
import Mathlib.LinearAlgebra.Pi

noncomputable section

namespace RT.Witnesses.AlgebraicTopology.Homology.BorelMoore

/-- The graded complex vector space `Hⁱ = ⊕_{p ≤ i} ℂ^{h(p, i-p)}` with Hodge numbers `h`. -/
abbrev HodgeGraded (h : ℕ → ℕ → ℕ) (i : ℕ) : Type :=
  (p : Fin (i + 1)) → (Fin (h p (i - p)) → ℂ)

/-- The Hodge decomposition of `Hⁱ = ⊕_{p ≤ i} ℂ^{h(p, i-p)}`: `H^{p,i-p}` is the `p`-th
coordinate block. -/
def hodgeDecompositionOfNumbers (h : ℕ → ℕ → ℕ) : HodgeDecomposition (HodgeGraded h) where
  summand i p := LinearMap.range (LinearMap.single ℂ (fun p : Fin (i + 1) =>
    Fin (h p (i - p)) → ℂ) p)
  isInternal i := by
    classical
    refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_
      (LinearMap.iSup_range_single ℂ _)
    refine iSupIndep_def.2 fun p => ?_
    have h1 := LinearMap.disjoint_single_single ℂ (fun p : Fin (i + 1) =>
      Fin (h p (i - p)) → ℂ) {p} {p}ᶜ disjoint_compl_right
    simpa only [Set.mem_singleton_iff, iSup_iSup_eq_left, Set.mem_compl_iff] using h1

/-- The Hodge numbers of a complex elliptic curve: `h^{p,q} = 1` for `p, q ≤ 1`, else `0`. -/
def ellipticCurveHodgeNumbers (p q : ℕ) : ℕ := if p ≤ 1 ∧ q ≤ 1 then 1 else 0

/-- The Hodge decomposition of `H*(E; ℂ)` for a complex elliptic curve `E = ℂ/Λ`:
`H⁰ = H^{0,0} = ℂ`, `H¹ = H^{1,0} ⊕ H^{0,1} = ℂ dz ⊕ ℂ dz̄`, `H² = H^{1,1} = ℂ dz ∧ dz̄`,
`Hⁱ = 0` for `i > 2`. -/
def ellipticCurveHodgeDecomposition :
    HodgeDecomposition (HodgeGraded ellipticCurveHodgeNumbers) :=
  hodgeDecompositionOfNumbers ellipticCurveHodgeNumbers

/-- The elliptic-curve model is not degenerate: `H^{1,0} ≠ 0` and `H^{0,1} ≠ 0`. -/
theorem ellipticCurveHodgeDecomposition_nontrivial :
    ellipticCurveHodgeDecomposition.hodgeSummand 1 0 ≠ ⊥ ∧
      ellipticCurveHodgeDecomposition.hodgeSummand 0 1 ≠ ⊥ := by
  classical
  constructor
  · intro hb
    have hm := LinearMap.mem_range_self (LinearMap.single ℂ (fun p : Fin 2 =>
      Fin (ellipticCurveHodgeNumbers p (1 - p)) → ℂ) 1) (fun _ => 1)
    have hb' : LinearMap.range (LinearMap.single ℂ (fun p : Fin 2 =>
      Fin (ellipticCurveHodgeNumbers p (1 - p)) → ℂ) 1) = ⊥ := hb
    rw [hb'] at hm
    have h0 := congrFun (congrFun ((Submodule.mem_bot ℂ).1 hm) 1) ⟨0, by decide⟩
    simp at h0
  · intro hb
    have hm := LinearMap.mem_range_self (LinearMap.single ℂ (fun p : Fin 2 =>
      Fin (ellipticCurveHodgeNumbers p (1 - p)) → ℂ) 0) (fun _ => 1)
    have hb' : LinearMap.range (LinearMap.single ℂ (fun p : Fin 2 =>
      Fin (ellipticCurveHodgeNumbers p (1 - p)) → ℂ) 0) = ⊥ := hb
    rw [hb'] at hm
    have h0 := congrFun (congrFun ((Submodule.mem_bot ℂ).1 hm) 0) ⟨0, by decide⟩
    simp at h0

end RT.Witnesses.AlgebraicTopology.Homology.BorelMoore
