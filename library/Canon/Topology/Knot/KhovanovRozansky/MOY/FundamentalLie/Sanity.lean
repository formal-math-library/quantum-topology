import Canon.Topology.Knot.KhovanovRozansky.MOY.FundamentalLie
import Canon.Lemmas.Algebra.Lie.ExteriorPowerDerivation
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Tests of the fundamental representations of `sl_n`

* the representation exists and is the only one with the derivation formula
  `X · (v₁ ∧ … ∧ vᵢ) = Σⱼ v₁ ∧ … ∧ X vⱼ ∧ … ∧ vᵢ`, so that nothing is chosen;
* on `Λ¹ V = V` it is the defining representation, `X · v = X v`;
* on `Λ⁰ V` and on `Λⁿ V` the action is zero, the latter because the matrices have trace zero;
* values: in `sl₃(ℚ)` the elementary matrix `E₀₁` sends `e₂ ∧ e₁` to `e₂ ∧ e₀`, which is not
  zero, and in `sl₃(ℂ)` the diagonal matrix with entries `1, -1, 0` multiplies `e₀ ∧ e₂` by `1`
  and `e₁ ∧ e₂` by `-1` and kills `e₀ ∧ e₁`;
* the representation is the first-order part of the exterior powers of the action of `SL_n`.
-/

universe u

namespace LieAlgebra.SpecialLinear.FundamentalRepSanity

open exteriorPower

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Property (the formula of the source). An element `X` of `sl_n` acts on `Λⁱ V` as a
derivation: `X · (v₁ ∧ … ∧ vᵢ) = Σⱼ v₁ ∧ … ∧ X vⱼ ∧ … ∧ vᵢ`. In particular a Lie algebra
homomorphism with this formula exists. -/
theorem fundamentalRep_ιMulti (k : Type u) [CommRing k] (n i : ℕ) (X : sl (Fin n) k)
    (v : Fin i → Fin n → k) :
    fundamentalRep k n i X (ιMulti k i v) =
      ∑ j, ιMulti k i (Function.update v j ((X : Matrix (Fin n) (Fin n) k).mulVec (v j))) :=
  (Exists.choose_spec (existsUnique_lieHom_forall_apply_ιMulti k n i)).1 X v

/-- Property (uniqueness). A family of endomorphisms of `Λⁱ V` indexed by `sl_n` that satisfies
the derivation formula on the pure wedges is the fundamental representation: nothing is left to
a choice. -/
theorem eq_fundamentalRep (k : Type u) [CommRing k] (n i : ℕ)
    (ρ : sl (Fin n) k → Module.End k (⋀[k]^i (Fin n → k)))
    (h : ∀ (X : sl (Fin n) k) (v : Fin i → Fin n → k), ρ X (ιMulti k i v) =
      ∑ j, ιMulti k i (Function.update v j ((X : Matrix (Fin n) (Fin n) k).mulVec (v j)))) :
    ρ = fundamentalRep k n i := by
  funext X
  refine exteriorPower.linearMap_ext (AlternatingMap.ext fun v => ?_)
  simp only [LinearMap.compAlternatingMap_apply]
  rw [h, fundamentalRep_ιMulti]

/-- Value. On `Λ¹ V ≅ V` the representation is the defining one, `v ↦ X v`. -/
theorem fundamentalRep_one (k : Type u) [CommRing k] (n : ℕ) (X : sl (Fin n) k)
    (x : ⋀[k]^1 (Fin n → k)) :
    oneEquiv k (Fin n → k) (fundamentalRep k n 1 X x) =
      (X : Matrix (Fin n) (Fin n) k).mulVec (oneEquiv k (Fin n → k) x) := by
  have h : (oneEquiv k (Fin n → k)).toLinearMap ∘ₗ fundamentalRep k n 1 X =
      Matrix.toLin' (X : Matrix (Fin n) (Fin n) k) ∘ₗ (oneEquiv k (Fin n → k)).toLinearMap := by
    ext v
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.coe_comp, LinearEquiv.coe_coe,
      Function.comp_apply]
    rw [fundamentalRep_ιMulti, Fin.sum_univ_one, oneEquiv_ιMulti, oneEquiv_ιMulti,
      Function.update_self, Matrix.toLin'_apply]
  exact (LinearMap.congr_fun h x).trans
    (Matrix.toLin'_apply (X : Matrix (Fin n) (Fin n) k) (oneEquiv k (Fin n → k) x))

/-- Value. On `Λ⁰ V`, the trivial representation, every element of `sl_n` acts by zero. -/
theorem fundamentalRep_zero (k : Type u) [CommRing k] (n : ℕ) (X : sl (Fin n) k) :
    fundamentalRep k n 0 X = 0 := by
  refine exteriorPower.linearMap_ext (AlternatingMap.ext fun v => ?_)
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.zero_apply]
  rw [fundamentalRep_ιMulti, Finset.univ_eq_empty, Finset.sum_empty]

/-- Value. On the top exterior power `Λⁿ V` every element `X` of `sl_n` acts by zero: it acts
by the trace of `X`, which vanishes. -/
theorem fundamentalRep_top (k : Type u) [CommRing k] (n : ℕ) (X : sl (Fin n) k) :
    fundamentalRep k n n X = 0 := by
  classical
  refine exteriorPower.linearMap_ext ?_
  refine Module.Basis.ext_alternating (Pi.basisFun k (Fin n)) fun σ hσ => ?_
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.zero_apply]
  rw [fundamentalRep_ιMulti]
  have hσ' : Function.Bijective σ := Finite.injective_iff_bijective.1 hσ
  have key : ∀ j : Fin n,
      ιMulti k n (Function.update (fun l => Pi.basisFun k (Fin n) (σ l)) j
        ((X : Matrix (Fin n) (Fin n) k).mulVec (Pi.basisFun k (Fin n) (σ j)))) =
      (X : Matrix (Fin n) (Fin n) k) (σ j) (σ j) •
        ιMulti k n (fun l => Pi.basisFun k (Fin n) (σ l)) := by
    intro j
    have hcol : (X : Matrix (Fin n) (Fin n) k).mulVec (Pi.basisFun k (Fin n) (σ j)) =
        ∑ m, (X : Matrix (Fin n) (Fin n) k) m (σ j) • Pi.basisFun k (Fin n) m := by
      funext r
      simp [Matrix.mulVec, dotProduct, Pi.basisFun_apply, Pi.single_apply]
    rw [hcol, AlternatingMap.map_update_sum, Finset.sum_eq_single (σ j)]
    · rw [AlternatingMap.map_update_smul, Function.update_eq_self]
    · intro m _ hm
      obtain ⟨l, rfl⟩ := hσ'.2 m
      have hlj : l ≠ j := fun h => hm (by rw [h])
      rw [AlternatingMap.map_update_smul,
        (ιMulti k n).map_eq_zero_of_eq _ (i := j) (j := l)
          (by rw [Function.update_self, Function.update_of_ne hlj]) hlj.symm, smul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have htr : ∑ j, (X : Matrix (Fin n) (Fin n) k) (σ j) (σ j) = 0 := by
    have hX := LinearMap.mem_ker.1 X.2
    rw [Matrix.traceLinearMap_apply] at hX
    exact ((Equiv.ofBijective σ hσ').sum_comp
      (fun m => (X : Matrix (Fin n) (Fin n) k) m m)).trans hX
  simp only [key]
  rw [← Finset.sum_smul, htr, zero_smul]

/-- Value. In `sl₃(ℚ)` the elementary matrix `E₀₁`, which sends `e₁` to `e₀` and kills `e₀` and
`e₂`, sends `e₂ ∧ e₁` to `e₂ ∧ e₀` in the second fundamental representation `Λ² V`. -/
theorem fundamentalRep_E_wedge :
    fundamentalRep ℚ 3 2
        ⟨!![0, 1, 0; 0, 0, 0; 0, 0, 0], LinearMap.mem_ker.2 (by
          rw [Matrix.traceLinearMap_apply, Matrix.trace_fin_three_of]; norm_num)⟩
        (ιMulti ℚ 2 ![Pi.single 2 1, Pi.single 1 1]) =
      ιMulti ℚ 2 ![Pi.single 2 1, Pi.single 0 1] := by
  rw [fundamentalRep_ιMulti, Fin.sum_univ_two]
  have h1 : (!![(0 : ℚ), 1, 0; 0, 0, 0; 0, 0, 0]).mulVec (Pi.single 1 1) = Pi.single 0 1 := by
    ext r
    fin_cases r <;>
      norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.single_apply]
  have h2 : (!![(0 : ℚ), 1, 0; 0, 0, 0; 0, 0, 0]).mulVec (Pi.single 2 1) = 0 := by
    ext r
    fin_cases r <;>
      norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.single_apply] <;> rfl
  have e0 : (![Pi.single 2 1, Pi.single 1 1] : Fin 2 → Fin 3 → ℚ) 0 = Pi.single 2 1 := rfl
  have e1 : (![Pi.single 2 1, Pi.single 1 1] : Fin 2 → Fin 3 → ℚ) 1 = Pi.single 1 1 := rfl
  have u1 : Function.update (![Pi.single 2 1, Pi.single 1 1] : Fin 2 → Fin 3 → ℚ) 1
      (Pi.single 0 1) = ![Pi.single 2 1, Pi.single 0 1] := by
    funext j
    fin_cases j <;> rfl
  rw [e0, e1, h1, h2, u1, AlternatingMap.map_update_zero, zero_add]

/-- Value. The vector `e₂ ∧ e₀` of `Λ² ℚ³` is not zero, so the second fundamental representation
of `sl₃(ℚ)` is not the zero representation. -/
theorem fundamentalRep_ne_zero : fundamentalRep ℚ 3 2 ≠ 0 := by
  intro h
  have h1 := fundamentalRep_E_wedge
  rw [h, LieHom.zero_apply, LinearMap.zero_apply] at h1
  have h2 := ιMulti_single_ne_zero ℚ (![2, 0] : Fin 2 → Fin 3) (by decide)
  refine h2 ?_
  rw [h1]
  congr 1
  funext j
  fin_cases j <;> rfl

/-- Value (weights, over the field of the source). In `sl₃(ℂ)` the diagonal matrix `H` with
entries `1, -1, 0` acts on `e₀ ∧ e₂` by the sum `1 + 0` of the two entries, on `e₁ ∧ e₂` by
`-1 + 0` and on `e₀ ∧ e₁` by `1 - 1 = 0`. -/
theorem fundamentalRep_H_wedge (a b : Fin 3) :
    fundamentalRep ℂ 3 2
        ⟨!![1, 0, 0; 0, -1, 0; 0, 0, 0], LinearMap.mem_ker.2 (by
          rw [Matrix.traceLinearMap_apply, Matrix.trace_fin_three_of]; norm_num)⟩
        (ιMulti ℂ 2 ![Pi.single a 1, Pi.single b 1]) =
      (![1, -1, 0] a + ![1, -1, 0] b : ℂ) • ιMulti ℂ 2 ![Pi.single a 1, Pi.single b 1] := by
  rw [fundamentalRep_ιMulti, Fin.sum_univ_two]
  have h : ∀ c : Fin 3, (!![(1 : ℂ), 0, 0; 0, -1, 0; 0, 0, 0]).mulVec (Pi.single c 1) =
      (![1, -1, 0] c : ℂ) • Pi.single c 1 := by
    intro c
    ext r
    fin_cases c <;> fin_cases r <;>
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have e0 : (![Pi.single a 1, Pi.single b 1] : Fin 2 → Fin 3 → ℂ) 0 = Pi.single a 1 := rfl
  have e1 : (![Pi.single a 1, Pi.single b 1] : Fin 2 → Fin 3 → ℂ) 1 = Pi.single b 1 := rfl
  have u0 : Function.update (![Pi.single a 1, Pi.single b 1] : Fin 2 → Fin 3 → ℂ) 0
      (Pi.single a 1) = ![Pi.single a 1, Pi.single b 1] := by
    funext j
    fin_cases j <;> rfl
  have u1 : Function.update (![Pi.single a 1, Pi.single b 1] : Fin 2 → Fin 3 → ℂ) 1
      (Pi.single b 1) = ![Pi.single a 1, Pi.single b 1] := by
    funext j
    fin_cases j <;> rfl
  rw [e0, e1, h, h, AlternatingMap.map_update_smul, AlternatingMap.map_update_smul, u0, u1,
    add_smul]

/-- Property (first-order part of the group action). If `ε² = 0` and `g = 1 + εX` lies in
`SL_n(k)` for an element `X` of `sl_n(k)`, then `g` acts on `Λⁱ V` through the exterior power
of its action on `V` as `1 + ε · (the action of X)`: the representation of `sl_n` on `Λⁱ V` is
the derivative at the identity of the `i`-th exterior power of the defining representation of
`SL_n`. -/
theorem groupRep_eq_one_add_smul_fundamentalRep (k : Type u) [CommRing k] (n i : ℕ)
    (ε : k) (hε : ε * ε = 0) (X : sl (Fin n) k) (g : Matrix.SpecialLinearGroup (Fin n) k)
    (hg : (g : Matrix (Fin n) (Fin n) k) = 1 + ε • (X : Matrix (Fin n) (Fin n) k)) :
    exteriorPower.map i (Matrix.toLin' (g : Matrix (Fin n) (Fin n) k)) =
      1 + ε • fundamentalRep k n i X := by
  classical
  refine exteriorPower.linearMap_ext (AlternatingMap.ext fun v => ?_)
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.add_apply, LinearMap.smul_apply,
    Module.End.one_apply]
  change exteriorPower.map i (Matrix.toLin' (g : Matrix (Fin n) (Fin n) k)) (ιMulti k i v) = _
  rw [exteriorPower.map_apply_ιMulti, hg, fundamentalRep_ιMulti]
  simp only [← Matrix.toLin'_apply]
  set w : Fin i → Fin n → k := fun j => Matrix.toLin' (X : Matrix (Fin n) (Fin n) k) (v j)
    with hw
  have hv : Matrix.toLin' (1 + ε • (X : Matrix (Fin n) (Fin n) k)) ∘ v =
      (fun j => ε • w j) + v := by
    funext j
    simp only [Function.comp_apply, Pi.add_apply, hw, Matrix.toLin'_apply, Matrix.add_mulVec,
      Matrix.one_mulVec, Matrix.smul_mulVec]
    exact add_comm _ _
  have hterm : ∀ s : Finset (Fin i),
      ιMulti k i (s.piecewise (fun j => ε • w j) v) =
        ε ^ s.card • ιMulti k i (s.piecewise w v) := by
    intro s
    have hp : s.piecewise (fun j => ε • w j) v =
        s.piecewise (fun j => (fun _ => ε) j • s.piecewise w v j) (s.piecewise w v) := by
      funext j
      by_cases hj : j ∈ s
      · simp only [Finset.piecewise_eq_of_mem _ _ _ hj]
      · simp only [Finset.piecewise_eq_of_notMem _ _ _ hj]
    have hm := (ιMulti k i).toMultilinearMap.map_piecewise_smul (fun _ => ε) (s.piecewise w v) s
    rw [Finset.prod_const] at hm
    rw [hp]
    exact hm
  have hsplit : ∀ s : Finset (Fin i),
      ε ^ s.card • ιMulti k i (s.piecewise w v) =
        (if s = ∅ then ιMulti k i (s.piecewise w v) else 0) +
          ε • ∑ j, (if s = {j} then ιMulti k i (s.piecewise w v) else 0) := by
    intro s
    rcases Nat.lt_or_ge s.card 2 with hc | hc
    · interval_cases h : s.card
      · have hs : s = ∅ := Finset.card_eq_zero.1 h
        subst hs
        simp
      · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 h
        simp [Finset.singleton_ne_empty, Finset.singleton_inj]
    · have h0 : ε ^ s.card = 0 := by
        obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hc
        rw [hm, pow_add, sq, hε, zero_mul]
      have hne : s ≠ ∅ := by
        rintro rfl
        simp at hc
      have hne1 : ∀ j, s ≠ {j} := by
        rintro j rfl
        simp at hc
      simp [h0, hne, hne1]
  rw [hv, AlternatingMap.map_add_univ]
  simp only [hterm, hsplit, Finset.sum_add_distrib, ← Finset.smul_sum]
  rw [Finset.sum_comm]
  simp [Finset.sum_ite_eq', Finset.piecewise_singleton, Finset.piecewise_empty, hw,
    Matrix.toLin'_apply]

/-- Property. The hypothesis of `groupRep_eq_one_add_smul_fundamentalRep` can always be met: for
every `X` in `sl_n(k)` and every `ε` with `ε² = 0` the matrix `1 + εX` has determinant
`1 + ε · tr X = 1`, so it lies in `SL_n(k)`, and it acts on `Λⁱ V` as
`1 + ε · (the action of X)`. -/
theorem exists_groupRep_eq_one_add_smul_fundamentalRep (k : Type u) [CommRing k]
    (n i : ℕ) (ε : k) (hε : ε * ε = 0) (X : sl (Fin n) k) :
    ∃ g : Matrix.SpecialLinearGroup (Fin n) k,
      (g : Matrix (Fin n) (Fin n) k) = 1 + ε • (X : Matrix (Fin n) (Fin n) k) ∧
      exteriorPower.map i (Matrix.toLin' (g : Matrix (Fin n) (Fin n) k)) =
        1 + ε • fundamentalRep k n i X := by
  have htr : Matrix.trace (X : Matrix (Fin n) (Fin n) k) = 0 := by
    have hX := LinearMap.mem_ker.1 X.2
    rwa [Matrix.traceLinearMap_apply] at hX
  have hdet : Matrix.det (1 + ε • (X : Matrix (Fin n) (Fin n) k)) = 1 := by
    rw [Matrix.det_one_add_smul, htr, zero_mul, add_zero, sq, hε, mul_zero, add_zero]
  exact ⟨⟨_, hdet⟩, rfl, groupRep_eq_one_add_smul_fundamentalRep k n i ε hε X ⟨_, hdet⟩ rfl⟩

end LieAlgebra.SpecialLinear.FundamentalRepSanity
