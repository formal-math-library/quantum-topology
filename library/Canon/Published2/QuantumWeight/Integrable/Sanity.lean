/-
Tests for integrable modules over a quantum group.
-/
import Canon.Lemmas.Crystal.IntegrableUq
import Canon.Lemmas.Crystal.UqString
import Canon.Lemmas.QuantumGroup.Hopf
import Canon.Lemmas.QuantumGroup.QuantumWeyl.WeightModule
import Canon.Lemmas.QuantumGroup.SmallModules
import Canon.Lemmas.QuantumGroup.VermaLift
import Canon.Published2.QuantumWeight.Integrable
import Canon.QuantumGroup.WeightModule.Sanity
import Canon.StandardForms.CanonicalBasis

/-!
# Tests for integrable modules

The weight string along a simple root; the integrable modules over `ℚ(q)`, which the library has
already; finite-dimensional modules and the modules `V(λ)`; and Verma modules with a highest weight
that is not dominant, which are not integrable.
-/

namespace Published2.QuantumWeight.IntegrableSanity

open QuantumGroup

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} {k : Type*} [Field k]
  {q : kˣ} {R : LatticeDatum C Λ} {V : Type*} [AddCommGroup V] [Module k V]
  [Module (Uq k q R) V] [IsScalarTower k (Uq k q R) V]

/-- Property. Along the simple root `α_i`, which is the weight `R.pairing i`, a module is a weight
string of quantum `𝔰𝔩₂`: the operators `E_i` and `F_i` shift the weights by `±α_i`, and
`E_i F_i - F_i E_i` is the quantum integer `m` on the space of a weight `μ` with `⟨μ, α_i^∨⟩ = m`.
-/
theorem weight_string (hq : ∀ m : ℤ, m ≠ 0 → q ^ m ≠ 1) (i : I) {wt : Λ →+ ℤ} {v : V}
    (hv : v ∈ weightSpace q R V wt) {m : ℤ} (hm : wt (R.root i) = C.d i * m) :
    Uq.E k q R i • v ∈ weightSpace q R V (wt + R.pairing i) ∧
      Uq.F k q R i • v ∈ weightSpace q R V (wt - R.pairing i) ∧
      Uq.E k q R i • Uq.F k q R i • v - Uq.F k q R i • Uq.E k q R i • v =
        qInt (q ^ C.d i) m • v := by
  refine ⟨WeightModuleSanity.E_smul_mem_weightSpace_add hv i,
    WeightModuleSanity.F_smul_mem_weightSpace_sub hv i, ?_⟩
  refine (Uq.isQuantumSl2Triple q R V i).E_apply_F_apply_sub
    (Uq.zpow_ne_one_of_not_root hq i) m v ?_
  rw [Uq.toEnd_apply, hv (R.root i), hm, zpow_mul, zpow_natCast]

/-- Property. In an integrable module the highest weights are dominant: a vector killed by all `E_i`
has a weight `μ` for which every `⟨μ, α_i^∨⟩` is a natural number. -/
theorem isDominant (hq : ∀ m : ℤ, m ≠ 0 → q ^ m ≠ 1) (h : IsIntegrable q R V) {wt : Λ →+ ℤ}
    {v : V} (hv : IsHighestWeightVector q R V wt v) : R.IsDominant wt := by
  intro i
  obtain ⟨hv0, hv, hE⟩ := hv
  obtain ⟨m, hm⟩ := Uq.dvd_weight_root hq i (h.exists_E_pow_smul i) (h.exists_F_pow_smul i) hv hv0
  have hm0 : 0 ≤ m := by
    by_contra hneg
    refine hv0 ((Uq.isQuantumSl2Triple q R V i).eq_zero_of_E_apply_eq_zero_of_neg
      (Uq.zpow_ne_one_of_not_root hq i)
      (Uq.exists_toEnd_pow_apply_eq_zero (h.exists_F_pow_smul i)) (not_le.1 hneg) ?_ (hE i))
    rw [Uq.toEnd_apply, hv (R.root i), hm, zpow_mul, zpow_natCast]
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm0
  exact ⟨n, hm⟩

open StandardForms.CanonicalBasis in
/-- Comparison. Over `ℚ(q)` these are the integrable modules of the library. -/
theorem isIntegrable_iff {I Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} (R : LatticeDatum C Λ)
    (V : Type*) [AddCommGroup V] [Module (RatFunc ℚ) V] [Module (RationalQuantumGroup R) V]
    [IsScalarTower (RatFunc ℚ) (RationalQuantumGroup R) V] :
    QuantumWeight.IsIntegrable parameter R V ↔ StandardForms.CanonicalBasis.IsIntegrable R V :=
  ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2, h.3⟩⟩

/-- Example. A finite-dimensional module that is the sum of its weight spaces is integrable. -/
theorem isIntegrable_of_finiteDimensional (hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)
    [FiniteDimensional k V] (h : IsTypeOne q R V) : IsIntegrable q R V := by
  refine ⟨h, fun i v => ?_, fun i v => ?_⟩
  · obtain ⟨n, hn⟩ := (Uq.isQuantumSl2Triple q R V i).isNilpotent_E
      (Uq.pow_ne_one_of_not_root (C := C) hq i)
    exact ⟨n, by rw [← Uq.toEnd_apply, Uq.toEnd_pow, hn, LinearMap.zero_apply]⟩
  · obtain ⟨n, hn⟩ := (Uq.isQuantumSl2Triple q R V i).isNilpotent_F
      (Uq.pow_ne_one_of_not_root (C := C) hq i)
    exact ⟨n, by rw [← Uq.toEnd_apply, Uq.toEnd_pow, hn, LinearMap.zero_apply]⟩

/-- Non-example. A Verma module whose highest weight is not dominant is not integrable. -/
theorem not_isIntegrable_verma (hq : ∀ m : ℤ, m ≠ 0 → q ^ m ≠ 1) {wt : Λ →+ ℤ}
    (hwt : ¬ R.IsDominant wt) : ¬ IsIntegrable q R (VermaModuleB q R wt) := fun h =>
  hwt (isDominant hq h ⟨vermaVac_ne_zero q R wt, K_smul_vermaVac q R wt, E_smul_vermaVac q R wt⟩)

/-- Property. A module is integrable if it is so after the exchange of the `E_i` and `F_i`. -/
theorem isIntegrable_of_chevalley
    (h : IsIntegrable q R (RepModule ((Algebra.lsmul k k V).comp (Uq.chevalleyHom k q R)))) :
    IsIntegrable q R V := by
  have hsmul (u : Uq k q R) (v : V) :
      u • RepModule.of ((Algebra.lsmul k k V).comp (Uq.chevalleyHom k q R)) v =
        RepModule.of _ (Uq.chevalleyHom k q R u • v) := RepModule.smul_of _ u v
  refine ⟨?_, fun i v => ?_, fun i v => ?_⟩
  · have h1 := congrArg (Submodule.map (RepModule.of _).symm.toLinearMap) h.isTypeOne
    rw [Submodule.map_top, LinearEquiv.range, Submodule.map_span] at h1
    rw [IsTypeOne, eq_top_iff, ← h1]
    refine Submodule.span_mono ?_
    rintro _ ⟨v, ⟨wt, hwt, hv⟩, rfl⟩
    obtain ⟨v, rfl⟩ := (RepModule.of _).surjective v
    refine ⟨-wt, fun i => by simpa using hwt i, fun μ => ?_⟩
    have := hv (-μ)
    rw [hsmul, Uq.chevalleyHom_K, neg_neg, ← map_smul, (RepModule.of _).injective.eq_iff] at this
    simpa using this
  · obtain ⟨n, hn⟩ := h.exists_F_pow_smul i (RepModule.of _ v)
    rw [hsmul, map_pow, Uq.chevalleyHom_F, LinearEquiv.map_eq_zero_iff] at hn
    exact ⟨n, hn⟩
  · obtain ⟨n, hn⟩ := h.exists_E_pow_smul i (RepModule.of _ v)
    rw [hsmul, map_pow, Uq.chevalleyHom_E, LinearEquiv.map_eq_zero_iff] at hn
    exact ⟨n, hn⟩

/-- Non-example. The lowest weight modules that come from these Verma modules by the exchange of the
`E_i` and `F_i` are not integrable. -/
theorem not_isIntegrable_lowest (hq : ∀ m : ℤ, m ≠ 0 → q ^ m ≠ 1) {wt : Λ →+ ℤ}
    (hwt : ¬ R.IsDominant wt) : ¬ IsIntegrable q R
      (RepModule ((Algebra.lsmul k k (VermaModuleB q R wt)).comp (Uq.chevalleyHom k q R))) :=
  fun h => not_isIntegrable_verma hq hwt (isIntegrable_of_chevalley h)

/-- Non-example. A module on which some `K_μ` is `-1` is not integrable, although the `E_i` and
`F_i` may be zero on it. -/
theorem not_isIntegrable_sign (h2 : (2 : k) ≠ 0) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {s : Λ →+ ℤ}
    {μ : Λ} (hs : Odd (s μ)) : ¬ IsIntegrable q R (RepModule (Uq.scalarRep k (Uq.signHom q R s))) :=
  fun h => WeightModuleSanity.not_isTypeOne_sign q R k h2 hq hs h.isTypeOne

/-- Example. The highest weight module `V(λ)` of a dominant weight `λ`, for every Cartan datum, is
integrable. -/
theorem isIntegrable_integrableModule {I : Type*} [DecidableEq I] (C : CartanDatum I) (n : I → ℕ) :
    IsIntegrable (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (RootDatum.rootLattice C)
      (IntegrableModule.RootForm C n) :=
  ⟨IntegrableModule.RootForm.isTypeOne C n,
    IntegrableModule.RootForm.exists_E_pow_smul_eq_zero C n,
    IntegrableModule.RootForm.exists_F_pow_smul_eq_zero C n⟩

end Published2.QuantumWeight.IntegrableSanity
