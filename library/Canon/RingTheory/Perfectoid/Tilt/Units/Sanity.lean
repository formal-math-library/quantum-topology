import Canon.RingTheory.Perfectoid.Tilt.Units
import Mathlib.RingTheory.Perfectoid.Untilt

namespace PreTiltUnitsSanity

section Coordinates

variable {O : Type*} [CommRing O] (p : ℕ) [Fact p.Prime] [Fact (¬IsUnit (p : O))]
  [IsAdicComplete (Ideal.span {(p : O)}) O]

/-- The `0`-th coordinate `x⁽⁰⁾` is Mathlib's `PreTilt.untilt x = lim_m x̂_mᵖ^ᵐ`.
Catalogue: nt-not-componentwise-notation-x-x-n-x-n-and-ring-operations-via-the. -/
theorem untiltCoeff_zero (x : PreTilt O p) : PreTilt.untiltCoeff p 0 x = PreTilt.untilt x :=
  Perfection.coeff_zero_symm_quotientMulEquiv (p := p) (I := Ideal.span {(p : O)}) x

/-- The reduction of `x⁽ⁿ⁾` modulo `p` is the `n`-th coordinate `x_n ∈ O/pO` of `x`.
Catalogue: nt-not-componentwise-notation-x-x-n-x-n-and-ring-operations-via-the. -/
theorem mk_untiltCoeff (n : ℕ) (x : PreTilt O p) :
    Ideal.Quotient.mk (Ideal.span {(p : O)}) (PreTilt.untiltCoeff p n x) = PreTilt.coeff n x := by
  exact (Perfection.coeff_quotientMulEquiv (p := p) (I := Ideal.span {(p : O)})
    ((Perfection.quotientMulEquiv p (Ideal.span {(p : O)})).symm x) n).symm.trans
    (congrArg (Perfection.coeff (ModP O p) p n)
      ((Perfection.quotientMulEquiv p (Ideal.span {(p : O)})).apply_symm_apply x))

/-- The coordinates form a `p`-power compatible sequence: `(x⁽ⁿ⁺¹⁾)ᵖ = x⁽ⁿ⁾`.
Catalogue: nt-not-componentwise-notation-x-x-n-x-n-and-ring-operations-via-the. -/
theorem untiltCoeff_succ_pow (n : ℕ) (x : PreTilt O p) :
    PreTilt.untiltCoeff p (n + 1) x ^ p = PreTilt.untiltCoeff p n x :=
  (((Perfection.quotientMulEquiv p (Ideal.span {(p : O)})).symm x : Perfection O p) :
    {f : ℕ → O // ∀ n, f (n + 1) ^ p = f n}).2 n

end Coordinates

section PrincipalUnits

/-- A unit `u` is a principal unit exactly when `v(u − 1) > 0` (`U^+ = 1 + m_v`).
Catalogue: nt-not-principal-units-1-units. -/
theorem mem_principalUnits_iff {A : Type*} [CommRing A] (w : AddValuation A (WithTop ℝ))
    (u : Aˣ) : u ∈ w.principalUnits ↔ 0 < w ((u : A) - 1) := by
  change 0 < w ((u : A) - 1) ∧ (0 : WithTop ℝ) ≤ w ((u : A) - 1) ↔ _
  exact ⟨fun h => h.1, fun h => ⟨h, h.le⟩⟩

/-- Degenerate case: for the trivial valuation on a field (`v(x) = 0` for `x ≠ 0`), `U^+ = {1}`.
Catalogue: nt-not-principal-units-1-units. -/
theorem principalUnits_eq_bot_of_trivial {K : Type*} [Field K] (w : AddValuation K (WithTop ℝ))
    (hw : ∀ x : K, x ≠ 0 → w x = 0) : w.principalUnits = ⊥ := by
  ext u
  rw [mem_principalUnits_iff, Subgroup.mem_bot]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra hne
    have h1 : (u : K) - 1 ≠ 0 := fun h0 => hne (Units.ext (sub_eq_zero.mp h0))
    rw [hw _ h1] at h
    exact lt_irrefl 0 h
  · rw [h, Units.val_one, sub_self, AddValuation.map_zero]
    exact WithTop.coe_lt_top 0

/-- Degenerate level `r = +∞` over a field (where `v(a) = +∞` only at `a = 0`): the filtration
term is `{1}`.
Catalogue: nt-def-the-subgroup-u-r-1-x-r-v-x-1-1-and-its-pro-p-structure. -/
theorem unitsFiltration_top {K : Type*} [Field K] (w : AddValuation K (WithTop ℝ)) :
    w.unitsFiltration ⊤ = ⊥ := by
  ext u
  change 0 < w ((u : K) - 1) ∧ ⊤ ≤ w ((u : K) - 1) ↔ u ∈ (⊥ : Subgroup Kˣ)
  rw [Subgroup.mem_bot]
  refine ⟨fun h => Units.ext (sub_eq_zero.mp ((AddValuation.top_iff w).mp (top_le_iff.mp h.2))),
    fun h => ?_⟩
  rw [h, Units.val_one, sub_self, AddValuation.map_zero]
  exact ⟨WithTop.coe_lt_top 0, le_top⟩

variable {K : Type*} [Field K] (v : AddValuation K (WithTop ℝ)) {O : Type*} [CommRing O]
  [Algebra O K] (hv : v.expNeg.Integers O) (p : ℕ) [Fact p.Prime] [Fact (¬IsUnit (p : O))]

/-- `U_R^+` is closed under `p`-th roots: for `u ∈ U_R^+`, the unit `u^{1/p}` of the perfect
ring `R` lies in `U_R^+` (with `v_R(u^{1/p} − 1) = v_R(u − 1)/p`).
Catalogue: nt-not-principal-units-1-units. -/
theorem frobeniusEquiv_symm_mem_principalUnits (u : (PreTilt O p)ˣ)
    (hu : u ∈ (PreTilt.addVal v hv p).principalUnits) :
    Units.map (frobeniusEquiv (PreTilt O p) p).symm.toMonoidHom u ∈
      (PreTilt.addVal v hv p).principalUnits := by
  rw [mem_principalUnits_iff] at hu ⊢
  have hy : ((Units.map (frobeniusEquiv (PreTilt O p) p).symm.toMonoidHom u : (PreTilt O p)ˣ) :
      PreTilt O p) - 1 = (frobeniusEquiv (PreTilt O p) p).symm ((u : PreTilt O p) - 1) := by
    rw [Units.coe_map, map_sub, map_one]
    rfl
  have hpow : PreTilt.addVal v hv p ((u : PreTilt O p) - 1) =
      p • PreTilt.addVal v hv p
        ((frobeniusEquiv (PreTilt O p) p).symm ((u : PreTilt O p) - 1)) := by
    rw [← AddValuation.map_pow, frobeniusEquiv_symm_pow_p]
  rw [hy]
  by_contra h
  exact absurd (hpow ▸ hu) (not_lt.2 (nsmul_nonpos (not_lt.1 h) p))

omit [Fact p.Prime] in
include hv in
/-- `v(p) > 0` for a valuation `v` with ring of integers `O` in which `p` is not a
unit. -/
theorem zero_lt_valuation_p : 0 < v (p : K) := by
  have h1 : v.expNeg (algebraMap O K p) < 1 :=
    lt_of_le_of_ne (hv.map_le_one _) (mt hv.isUnit_iff_valuation_eq_one.2 Fact.out)
  rw [map_natCast, AddValuation.expNeg_apply] at h1
  split_ifs at h1 with h
  · rw [h]
    exact WithTop.coe_lt_top 0
  · have h2 : Real.exp (-(v (p : K)).untop h) < 1 := by
      rwa [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (Real.exp_pos _).le, NNReal.coe_one] at h1
    rw [Real.exp_lt_one_iff, neg_lt_zero] at h2
    rw [← WithTop.coe_untop _ h]
    exact WithTop.coe_lt_coe.2 h2

/-- A unit `u` of `R` lies in `U_R^1` exactly when `v_R(u − 1) ≥ v(p)` (`= 1` for the source's
normalisation), with no separate condition `v_R(u − 1) > 0`.
Catalogue: nt-def-the-subgroup-u-r-1-x-r-v-x-1-1-and-its-pro-p-structure. -/
theorem mem_principalUnitsOne_iff (u : (PreTilt O p)ˣ) :
    u ∈ PreTilt.principalUnitsOne v hv p ↔
      v (p : K) ≤ PreTilt.addVal v hv p ((u : PreTilt O p) - 1) := by
  change 0 < PreTilt.addVal v hv p ((u : PreTilt O p) - 1) ∧
    v (p : K) ≤ PreTilt.addVal v hv p ((u : PreTilt O p) - 1) ↔ _
  exact ⟨fun h => h.2, fun h => ⟨lt_of_lt_of_le (zero_lt_valuation_p v hv p) h, h⟩⟩

/-- For `u ∈ U_R^+` (and `v(p)` finite), `u^{pⁿ} ∈ U_R^1` for `n` large, since
`v_R(u^{pⁿ} − 1) = pⁿ v_R(u − 1)` in characteristic `p`.
Catalogue: nt-def-the-subgroup-u-r-1-x-r-v-x-1-1-and-its-pro-p-structure. -/
theorem exists_pow_mem_principalUnitsOne (hp : v (p : K) ≠ ⊤) (u : (PreTilt O p)ˣ)
    (hu : u ∈ (PreTilt.addVal v hv p).principalUnits) :
    ∃ n : ℕ, u ^ p ^ n ∈ PreTilt.principalUnitsOne v hv p := by
  rw [mem_principalUnits_iff] at hu
  have key (n : ℕ) : PreTilt.addVal v hv p (((u ^ p ^ n : (PreTilt O p)ˣ) : PreTilt O p) - 1) =
      (p ^ n) • PreTilt.addVal v hv p ((u : PreTilt O p) - 1) := by
    rw [Units.val_pow_eq_pow_val, ← AddValuation.map_pow, sub_pow_char_pow, one_pow]
  by_cases htop : PreTilt.addVal v hv p ((u : PreTilt O p) - 1) = ⊤
  · refine ⟨0, (mem_principalUnitsOne_iff v hv p _).2 ?_⟩
    rw [key, htop, pow_zero, one_nsmul]
    exact le_top
  set b := (PreTilt.addVal v hv p ((u : PreTilt O p) - 1)).untop htop
  have hb : 0 < b := by
    rw [← WithTop.coe_pos, WithTop.coe_untop]
    exact hu
  set c := (v (p : K)).untop hp
  obtain ⟨n, hn⟩ := exists_nat_gt (c / b)
  refine ⟨n, (mem_principalUnitsOne_iff v hv p _).2 ?_⟩
  rw [key, ← WithTop.coe_untop _ htop, ← WithTop.coe_untop _ hp, ← WithTop.coe_nsmul,
    WithTop.coe_le_coe, nsmul_eq_mul]
  have h1 : c < n * b := (div_lt_iff₀ hb).1 hn
  have h2 : (n : ℝ) ≤ ((p ^ n : ℕ) : ℝ) :=
    Nat.cast_le.2 (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
  exact h1.le.trans (mul_le_mul_of_nonneg_right h2 hb.le)

/-- Degenerate case: if `char K = p` then `v(p) = +∞` and `U_R^1 = {1}`.
Catalogue: nt-def-the-subgroup-u-r-1-x-r-v-x-1-1-and-its-pro-p-structure. -/
theorem principalUnitsOne_eq_bot_of_charP [CharP K p] :
    PreTilt.principalUnitsOne v hv p = ⊥ := by
  ext u
  change 0 < PreTilt.addVal v hv p ((u : PreTilt O p) - 1) ∧
    v (p : K) ≤ PreTilt.addVal v hv p ((u : PreTilt O p) - 1) ↔ u ∈ (⊥ : Subgroup (PreTilt O p)ˣ)
  rw [Subgroup.mem_bot, CharP.cast_eq_zero, AddValuation.map_zero]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h0 : PreTilt.addVal v hv p ((u : PreTilt O p) - 1) = ⊤ := top_le_iff.mp h.2
    simp only [PreTilt.addVal, AddValuation.of_apply] at h0
    by_cases hz : PreTilt.val K v.expNeg O hv p ((u : PreTilt O p) - 1) = 0
    · exact Units.ext (sub_eq_zero.mp ((PreTilt.map_eq_zero hv).1 hz))
    · rw [if_neg hz] at h0
      exact absurd h0 WithTop.coe_ne_top
  · rw [h, Units.val_one, sub_self, AddValuation.map_zero]
    exact ⟨WithTop.coe_lt_top 0, le_top⟩

end PrincipalUnits

section Galois

variable {O : Type*} [CommRing O] (p : ℕ) [Fact p.Prime] [Fact (¬IsUnit (p : O))]
  {G : Type*} [Monoid G] [MulSemiringAction G O]

/-- Degenerate case: the identity of `O` induces the identity of `R`, `PreTilt.map p id = id`.
Catalogue: nt-con-galois-action-on-the-tilt. -/
theorem map_id : PreTilt.map p (RingHom.id O) = RingHom.id (PreTilt O p) := by
  ext x
  refine Perfection.ext fun n => ?_
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (Perfection.coeff (ModP O p) p n x)
  have hI : Ideal.span {(p : O)} ≤ (Ideal.span {(p : O)}).comap (RingHom.id O) :=
    (Ideal.span_singleton_le_iff_mem _).2 (by
      rw [Ideal.mem_comap, map_natCast]; exact Ideal.mem_span_singleton_self _)
  change Ideal.quotientMap _ (RingHom.id O) hI (Perfection.coeff (ModP O p) p n x) = _
  rw [← ha, Ideal.quotientMap_mk, RingHom.id_apply, RingHom.id_apply, ha]

/-- The action is componentwise on `x = (x_n)`: if `x_n = a mod p` then `(g • x)_n = g • a mod p`.
Catalogue: nt-con-galois-action-on-the-tilt. -/
theorem coeff_smul (g : G) (x : PreTilt O p) (n : ℕ) (a : O)
    (ha : PreTilt.coeff n x = Ideal.Quotient.mk (Ideal.span {(p : O)}) a) :
    PreTilt.coeff n (g • x) = Ideal.Quotient.mk (Ideal.span {(p : O)}) (g • a) := by
  have hI : Ideal.span {(p : O)} ≤
      (Ideal.span {(p : O)}).comap (MulSemiringAction.toRingHom G O g) :=
    (Ideal.span_singleton_le_iff_mem _).2 (by
      rw [Ideal.mem_comap, map_natCast]; exact Ideal.mem_span_singleton_self _)
  change Ideal.quotientMap _ (MulSemiringAction.toRingHom G O g) hI (PreTilt.coeff n x) = _
  rw [ha, Ideal.quotientMap_mk, MulSemiringAction.toRingHom_apply]

/-- The action is componentwise on `x = (x⁽ⁿ⁾)` as well: `(g • x)⁽ⁿ⁾ = g • x⁽ⁿ⁾` for `O`
`p`-adically complete.
Catalogue: nt-con-galois-action-on-the-tilt. -/
theorem untiltCoeff_smul [IsAdicComplete (Ideal.span {(p : O)}) O] (g : G) (x : PreTilt O p)
    (n : ℕ) : PreTilt.untiltCoeff p n (g • x) = g • PreTilt.untiltCoeff p n x := by
  have h : (g • x : PreTilt O p) = Perfection.quotientMulEquiv p (Ideal.span {(p : O)})
      (Perfection.mapMonoidHom p (MulSemiringAction.toRingHom G O g : O →* O)
        ((Perfection.quotientMulEquiv p (Ideal.span {(p : O)})).symm x)) := by
    apply Perfection.ext
    intro m
    rw [Perfection.coeff_quotientMulEquiv]
    exact coeff_smul p g x m _ (mk_untiltCoeff p m x).symm
  change Perfection.coeffMonoidHom O p n
    ((Perfection.quotientMulEquiv p (Ideal.span {(p : O)})).symm (g • x)) = _
  rw [h, MulEquiv.symm_apply_apply]
  rfl

end Galois

end PreTiltUnitsSanity
