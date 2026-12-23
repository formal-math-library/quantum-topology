import Canon.RingTheory.NilHecke.Schubert.Calculus

noncomputable section

open Equiv MvPolynomial

namespace MvPolynomial.Schubert

variable (R : Type*) [CommRing R] [IsDomain R] (n : ℕ)

/-- `𝔖_1 = 1` from `HTop`, through the bridge. -/
theorem schubertPolynomial_one_of_top (hTop : HTop R n) :
    schubertPolynomial R (1 : Perm (Fin (n + 1))) = 1 := by
  rw [schubertPolynomial_eq_stair, inv_one, one_mul]
  exact hTop

/-- The transition rule at `u` with `ℓ(w) ≤ ℓ(u)`: only `w = u` survives, with value `1`. -/
theorem divDiffOfPerm_schubertPolynomial_of_le (hT : HTrans R n) (hTop : HTop R n)
    (hZ : HLenZero n) (u w : Perm (Fin (n + 1)))
    (h : Perm.coxeterLength n w ≤ Perm.coxeterLength n u) :
    divDiffOfPerm R u (schubertPolynomial R w) = if w = u then 1 else 0 := by
  rw [hT]
  by_cases hwu : w = u
  · subst hwu
    rw [mul_inv_cancel, coxeterLength_one, zero_add, if_pos rfl, if_pos rfl,
      schubertPolynomial_one_of_top R n hTop]
  · rw [if_neg hwu, if_neg]
    intro hc
    exact hwu (mul_inv_eq_one.mp (hZ _ (by omega)))

/-- Step C2 holds for every `n`: independence. -/
theorem stepLI : StepLI R n := by
  intro hT hTop hL hZ
  classical
  rw [HLI, Fintype.linearIndependent_iff]
  intro g hg
  by_contra hne
  obtain ⟨w1, hw1⟩ := not_forall.mp hne
  obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun w => g w ≠ 0)
    (Perm.coxeterLength n) ⟨w1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw1⟩⟩
  have hv' : g v ≠ 0 := (Finset.mem_filter.mp hv).2
  have key : ∀ w ∈ Finset.univ, divDiffOfPerm R v (g w • schubertPolynomial R w) =
      if w = v then (g w : MvPolynomial (Fin (n + 1)) R) else 0 := by
    intro w _
    rw [Subalgebra.smul_def, smul_eq_mul, hL]
    by_cases hgw : g w = 0
    · rw [hgw, ZeroMemClass.coe_zero, zero_mul, ite_self]
    · rw [divDiffOfPerm_schubertPolynomial_of_le R n hT hTop hZ v w
        (hmax w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgw⟩))]
      by_cases hwv : w = v
      · rw [if_pos hwv, if_pos hwv, mul_one]
      · rw [if_neg hwv, if_neg hwv, mul_zero]
  have h := congrArg (divDiffOfPerm R v) hg
  rw [map_zero, map_sum, Finset.sum_congr rfl key, Finset.sum_ite_eq' Finset.univ v,
    if_pos (Finset.mem_univ v)] at h
  exact hv' (Subtype.ext h)

/-- The descending expansion: if `∂_u f = 0` whenever `ℓ(u) ≥ k`, then `f` lies in the
`Λ`-span of the Schubert polynomials. -/
theorem mem_span_of_divDiffOfPerm_eq_zero (hT : HTrans R n) (hTop : HTop R n) (hL : HLin R n)
    (hK : HKer R n) (hM : HMul R n) (hG : HGen R n) (hO : HOne R n) (hZ : HLenZero n) (k : ℕ) :
    ∀ f : MvPolynomial (Fin (n + 1)) R,
      (∀ u : Perm (Fin (n + 1)), k ≤ Perm.coxeterLength n u → divDiffOfPerm R u f = 0) →
      f ∈ Submodule.span (symmetricSubalgebra (Fin (n + 1)) R)
        (Set.range (schubertPolynomial R (n := n))) := by
  induction k with
  | zero =>
    intro f hf
    have h := hf 1 (Nat.zero_le _)
    rw [show divDiffOfPerm R (1 : Perm (Fin (n + 1))) = 1 from hO, Module.End.one_apply] at h
    rw [h]
    exact Submodule.zero_mem _
  | succ k ih =>
    intro f hf
    have hsym : ∀ u : Perm (Fin (n + 1)), Perm.coxeterLength n u = k →
        divDiffOfPerm R u f ∈ symmetricSubalgebra (Fin (n + 1)) R := by
      intro u hu
      refine hK _ fun i => ?_
      rw [← hG i, ← Module.End.mul_apply, hM, coxeterLength_coxeterGen]
      split_ifs with hc
      · exact hf _ (by omega)
      · rfl
    have hg : f - ∑ u ∈ Finset.univ.filter fun u => Perm.coxeterLength n u = k,
        divDiffOfPerm R u f * schubertPolynomial R u ∈
          Submodule.span (symmetricSubalgebra (Fin (n + 1)) R)
            (Set.range (schubertPolynomial R (n := n))) := by
      refine ih _ fun u' hu' => ?_
      rw [map_sub, map_sum]
      have key : ∀ u ∈ Finset.univ.filter fun u => Perm.coxeterLength n u = k,
          divDiffOfPerm R u' (divDiffOfPerm R u f * schubertPolynomial R u) =
            if u = u' then divDiffOfPerm R u f else 0 := by
        intro u hu
        have hu2 := (Finset.mem_filter.mp hu).2
        have hl : divDiffOfPerm R u' (divDiffOfPerm R u f * schubertPolynomial R u) =
            divDiffOfPerm R u f * divDiffOfPerm R u' (schubertPolynomial R u) :=
          hL u' ⟨_, hsym u hu2⟩ _
        rw [hl, divDiffOfPerm_schubertPolynomial_of_le R n hT hTop hZ u' u (by omega)]
        by_cases huu : u = u'
        · rw [if_pos huu, if_pos huu, mul_one]
        · rw [if_neg huu, if_neg huu, mul_zero]
      rw [Finset.sum_congr rfl key, Finset.sum_ite_eq']
      by_cases hk : Perm.coxeterLength n u' = k
      · rw [if_pos (Finset.mem_filter.mpr ⟨Finset.mem_univ u', hk⟩ :
          u' ∈ Finset.univ.filter fun u => Perm.coxeterLength n u = k), sub_self]
      · rw [if_neg (fun h : u' ∈ Finset.univ.filter fun u => Perm.coxeterLength n u = k =>
          hk (Finset.mem_filter.mp h).2), sub_zero]
        exact hf u' (by omega)
    rw [← sub_add_cancel f (∑ u ∈ Finset.univ.filter fun u => Perm.coxeterLength n u = k,
      divDiffOfPerm R u f * schubertPolynomial R u)]
    refine Submodule.add_mem _ hg (Submodule.sum_mem _ fun u hu => ?_)
    have hu1 : schubertPolynomial R u ∈ Submodule.span (symmetricSubalgebra (Fin (n + 1)) R)
        (Set.range (schubertPolynomial R (n := n))) := Submodule.subset_span ⟨u, rfl⟩
    have h := Submodule.smul_mem _
      (⟨divDiffOfPerm R u f, hsym u (Finset.mem_filter.mp hu).2⟩ :
        symmetricSubalgebra (Fin (n + 1)) R) hu1
    rw [Subalgebra.smul_def, smul_eq_mul] at h
    exact h

/-- Step C3 holds for every `n`: spanning (`HGenMul`, `HLongest` are not used: `ℓ(sᵢ) = 1`
and `ℓ(u) ≤ ℓ(w₀)` are proved in `Calculus.lean`). -/
theorem stepSp : StepSp R n := by
  intro hT hTop hL hK hM hG hO _ _ hZ f _
  exact mem_span_of_divDiffOfPerm_eq_zero R n hT hTop hL hK hM hG hO hZ
    (Perm.coxeterLength n (Perm.longestElement n) + 1) f fun u hu =>
      absurd hu (by have := coxeterLength_le_longestElement n u; omega)

end MvPolynomial.Schubert
