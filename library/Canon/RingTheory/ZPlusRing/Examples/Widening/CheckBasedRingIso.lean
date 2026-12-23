import Canon.RingTheory.ZPlusRing.Examples

noncomputable section

namespace GroupRingExt

/-- Let `A` be a based ring whose basis is indexed by `Option G` through `e`, such that the basis
elements `b_g = b (e (some g))` multiply as the group `G` with `b_1 = 1`, and let `X = b (e none)`
with `n` the coefficient of `X` in `X²`. Then there is a ring isomorphism
`f : GroupRingExt G n ≃+* A` with `f (basis g) = b_g` and `f X = X`. In `A` one has `gX = Xg = X`
and `X² = ∑_{g ∈ G} g + nX`: the pairing `τ(bᵢ bⱼ) = δ_{i, j*}` forces `g* = g⁻¹`, `X* = X`,
and reads every coefficient off `τ`. That `X` is not invertible is not used.
See more: egno-tensor-categories, §9.18.3, unnumbered.
Catalogue: qt-def-near-group-category. -/
theorem exists_ringEquiv_of_basedRing {ι A : Type*} [Ring A] (R : BasedRing ι A)
    (G : Type*) [Group G] [Fintype G] (n : ℕ) (e : Option G ≃ ι)
    (h1 : R.basis (e (some 1)) = 1)
    (hG : ∀ g h : G, R.basis (e (some g)) * R.basis (e (some h)) = R.basis (e (some (g * h))))
    (hn : R.basis.repr (R.basis (e none) * R.basis (e none)) (e none) = n) :
    ∃ f : GroupRingExt G n ≃+* A, ∀ o, f (GroupRingExt.basis G n o) = R.basis (e o) := by
  classical
  have hτ1 : R.tau 1 = 1 := by
    have hmem : e (some 1) ∈ R.unitIndices := by
      show R.basis.repr 1 (e (some 1)) ≠ 0
      rw [← h1, Module.Basis.repr_self, Finsupp.single_eq_same]
      exact one_ne_zero
    rw [← h1]
    simp only [ZPlusRing.tau, Module.Basis.constr_basis]
    rw [Set.indicator_of_mem hmem]
    rfl
  have hcoef (a : A) (k : ι) : R.basis.repr a k = R.tau (a * R.basis (R.dual k)) := by
    have hl : (Finsupp.lapply k ∘ₗ R.basis.repr.toLinearMap : A →ₗ[ℤ] ℤ) =
        R.tau ∘ₗ LinearMap.mulRight ℤ (R.basis (R.dual k)) := by
      refine R.basis.ext fun i => ?_
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Module.Basis.repr_self,
        Finsupp.lapply_apply, LinearMap.mulRight_apply]
      by_cases hik : i = k
      · subst hik
        rw [Finsupp.single_eq_same, R.tau_mul_dual]
      · rw [R.tau_mul_of_ne i (R.dual k) (by rw [R.dual_involutive k]; exact hik)]
        simp [Ne.symm hik]
    exact LinearMap.congr_fun hl a
  have hinv (g : G) : R.basis (e (some g)) * R.basis (e (some g⁻¹)) = 1 := by
    rw [hG, mul_inv_cancel, h1]
  have hinv' (g : G) : R.basis (e (some g⁻¹)) * R.basis (e (some g)) = 1 := by
    rw [hG, inv_mul_cancel, h1]
  have hdualG (g : G) : R.dual (e (some g)) = e (some g⁻¹) := by
    by_contra hne
    have h0 := R.tau_mul_of_ne (e (some g)) (e (some g⁻¹)) fun h => hne (by
      rw [h]; exact R.dual_involutive _)
    rw [hinv, hτ1] at h0
    exact one_ne_zero h0
  have hdualX : R.dual (e none) = e none := by
    rcases hk : e.symm (R.dual (e none)) with _ | g
    · simpa using congrArg e hk
    · have h2 : R.dual (e none) = R.dual (e (some g⁻¹)) := by
        rw [hdualG, inv_inv, ← hk, Equiv.apply_symm_apply]
      have h3 := e.injective (R.dual_involutive.injective h2)
      simp at h3
  have hsc (a : A) (ha : ∀ h : G, R.tau (a * R.basis (e (some h))) = 0) :
      a = R.basis.repr a (e none) • R.basis (e none) := by
    refine R.basis.ext_elem fun k => ?_
    obtain ⟨o, rfl⟩ := e.surjective k
    cases o with
    | none =>
      rw [map_zsmul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
        smul_eq_mul, mul_one]
    | some h =>
      rw [hcoef, hdualG, ha, map_zsmul, Finsupp.smul_apply, Module.Basis.repr_self,
        Finsupp.single_apply, if_neg (by simp), smul_zero]
  have hone (c c' : ℤ) (hc : 0 ≤ c) (h : (c * c') • R.basis (e none) = R.basis (e none)) :
      c = 1 := by
    have h' := congrArg (fun a => R.basis.repr a (e none)) h
    simp only [map_zsmul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
      smul_eq_mul, mul_one] at h'
    rcases Int.isUnit_iff.mp (IsUnit.of_mul_eq_one _ h') with h'' | h'' <;> omega
  have hXg (g : G) : R.basis (e none) * R.basis (e (some g)) = R.basis (e none) := by
    have hc (g : G) := hsc (R.basis (e none) * R.basis (e (some g))) fun h => by
      rw [mul_assoc, hG]
      exact R.tau_mul_of_ne _ _ (by rw [hdualG]; simp)
    have h2 := hone (R.basis.repr (R.basis (e none) * R.basis (e (some g))) (e none))
      (R.basis.repr (R.basis (e none) * R.basis (e (some g⁻¹))) (e none))
      (R.isZPlusBasis _ _ _) (by
        rw [mul_smul, ← hc g⁻¹, ← smul_mul_assoc, ← hc g, mul_assoc, hinv, mul_one])
    rw [hc g, h2, one_smul]
  have hgX (g : G) : R.basis (e (some g)) * R.basis (e none) = R.basis (e none) := by
    have hc (g : G) := hsc (R.basis (e (some g)) * R.basis (e none)) fun h => by
      rw [mul_assoc, hXg]
      exact R.tau_mul_of_ne _ _ (by rw [hdualX]; simp)
    have h2 := hone (R.basis.repr (R.basis (e (some g)) * R.basis (e none)) (e none))
      (R.basis.repr (R.basis (e (some g⁻¹)) * R.basis (e none)) (e none))
      (R.isZPlusBasis _ _ _) (by
        rw [mul_smul, ← hc g⁻¹, ← mul_smul_comm, ← hc g, ← mul_assoc, hinv', one_mul])
    rw [hc g, h2, one_smul]
  have hXX : R.basis (e none) * R.basis (e none) =
      ∑ g, R.basis (e (some g)) + (n : ℤ) • R.basis (e none) := by
    refine R.basis.ext_elem fun k => ?_
    obtain ⟨o, rfl⟩ := e.surjective k
    cases o with
    | none =>
      rw [hn]
      simp only [map_add, map_sum, map_zsmul, Finsupp.add_apply, Finsupp.finsetSum_apply,
        Finsupp.smul_apply, Module.Basis.repr_self]
      simp
    | some h =>
      have ht := R.tau_mul_dual (e none)
      rw [hdualX] at ht
      rw [hcoef, hdualG, mul_assoc, hXg, ht]
      simp only [map_add, map_sum, map_zsmul, Finsupp.add_apply, Finsupp.finsetSum_apply,
        Finsupp.smul_apply, Module.Basis.repr_self]
      simp [Finsupp.single_apply]
  have hb (o : Option G) : GroupRingExt.basis G n o = o.elim (.mk 0 1) fun g => .mk (.single g 1) 0 :=
    (GroupRingExt.basis G n).repr.injective <| by
      ext o'; cases o <;> cases o' <;> simp [Finsupp.single_apply]
  have hNXX : GroupRingExt.basis G n none * GroupRingExt.basis G n none =
      ∑ g, GroupRingExt.basis G n (some g) + (n : ℤ) • GroupRingExt.basis G n none :=
    (GroupRingExt.basis G n).repr.injective <| by
      rw [map_add, map_sum, map_zsmul]
      ext o; cases o <;> simp [hb, Finsupp.single_apply]
  obtain ⟨φ, hφ⟩ : ∃ φ : GroupRingExt G n ≃ₗ[ℤ] A,
      ∀ o, φ (GroupRingExt.basis G n o) = R.basis (e o) :=
    ⟨(GroupRingExt.basis G n).equiv R.basis e, fun o => Module.Basis.equiv_apply _ _ _ _⟩
  have hkey (i j : Option G) : φ (GroupRingExt.basis G n i * GroupRingExt.basis G n j) =
      φ (GroupRingExt.basis G n i) * φ (GroupRingExt.basis G n j) := by
    rw [hφ, hφ]
    rcases i with _ | g <;> rcases j with _ | h
    · rw [hNXX, map_add, map_sum, map_zsmul, hXX]
      simp only [hφ]
    · rw [show GroupRingExt.basis G n none * GroupRingExt.basis G n (some h) =
          GroupRingExt.basis G n none by rw [hb, hb]; ext1 <;> simp, hφ, hXg]
    · rw [show GroupRingExt.basis G n (some g) * GroupRingExt.basis G n none =
          GroupRingExt.basis G n none by rw [hb, hb]; ext1 <;> simp, hφ, hgX]
    · rw [show GroupRingExt.basis G n (some g) * GroupRingExt.basis G n (some h) =
          GroupRingExt.basis G n (some (g * h)) by rw [hb, hb, hb]; ext1 <;> simp, hφ, hG]
  have key : (LinearMap.mul ℤ (GroupRingExt G n)).compr₂ φ.toLinearMap =
      (LinearMap.mul ℤ A).compl₁₂ φ.toLinearMap φ.toLinearMap :=
    LinearMap.ext_basis (GroupRingExt.basis G n) (GroupRingExt.basis G n) fun i j => by
      simpa using hkey i j
  refine ⟨{ φ.toAddEquiv with map_mul' := fun p q => ?_ }, hφ⟩
  show φ (p * q) = φ p * φ q
  simpa using LinearMap.congr_fun₂ key p q

end GroupRingExt
