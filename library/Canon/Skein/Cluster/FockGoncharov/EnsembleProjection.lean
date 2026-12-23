import Canon.Skein.Cluster.FockGoncharov.ModularGroup


noncomputable section

open Module

namespace ClusterEnsemble.LatticeSeed

variable {I : Type} [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ]

def IntegralAll (s : LatticeSeed I Λ) : Prop := ∀ i j, ∃ n : ℤ, s.toSeed.ε i j = n

def pLattice (s : LatticeSeed I Λ) : Λ →ₗ[ℤ] s.quasidualLattice :=
  s.basis.constr ℤ fun i => ∑ j, ⌊s.toSeed.ε i j⌋ • s.quasidualBasis j

def pPoint (K : Type) [CommRing K] (s : LatticeSeed I Λ) (a : s.quasidualLattice →+ Additive Kˣ) :
    Λ →+ Additive Kˣ :=
  a.comp (pLattice s).toAddMonoidHom

def PCommutesStep : Prop :=
  ∀ (K : Type) [CommRing K] (s t : LatticeSeed I Λ) (e : s.ClusterStep t)
    (a : s.quasidualLattice →+ Additive Kˣ) (a' : t.quasidualLattice →+ Additive Kˣ),
    IntegralAll s → e.aMap K a = some a' → e.xMap K (pPoint K s a) = some (pPoint K t a')

def IntegralMutate : Prop :=
  ∀ (s : LatticeSeed I Λ) (k : I) (hk : k ∉ s.frozen), IntegralAll s → IntegralAll (s.mutate k hk)

variable (s : LatticeSeed I Λ)

omit [DecidableEq I] in
theorem toSeed_ε (i j : I) : s.toSeed.ε i j = s.form (s.basis i) (s.basis j) * s.d j := rfl

omit [DecidableEq I] in
theorem form_basis_self (i : I) : s.form (s.basis i) (s.basis i) = 0 := by
  have h := s.form_skew (s.basis i) (s.basis i)
  linarith

omit [DecidableEq I] in
theorem toSeed_ε_self (i : I) : s.toSeed.ε i i = 0 := by
  rw [toSeed_ε, form_basis_self, zero_mul]

theorem mutate_basis (k : I) (hk : k ∉ s.frozen) (i : I) :
    (s.mutate k hk).basis i = s.mutationAut k (s.basis i) :=
  Basis.map_apply _ _ _

theorem mutate_ε (k : I) (hk : k ∉ s.frozen) (i j : I) :
    (s.mutate k hk).toSeed.ε i j = if i = k ∨ j = k then -s.toSeed.ε i j else
      s.toSeed.ε i j + max (s.toSeed.ε i k) 0 * s.toSeed.ε k j +
        s.toSeed.ε i k * max (-s.toSeed.ε k j) 0 := by
  obtain ⟨nik, hik⟩ := s.integral i k fun h => hk h.2
  obtain ⟨njk, hjk⟩ := s.integral j k fun h => hk h.2
  have h0 := s.form_basis_self k
  have ei : s.toSeed.ε i k = nik := hik
  have ej : s.toSeed.ε j k = njk := hjk
  have hc : max (njk : ℚ) 0 * s.d j =
      max (-(s.form (s.basis k) (s.basis j) * s.d j)) 0 * s.d k := by
    rw [max_mul_of_nonneg _ _ (by exact_mod_cast (s.d_pos j).le),
      max_mul_of_nonneg _ _ (by exact_mod_cast (s.d_pos k).le), zero_mul, zero_mul, ← hjk,
      s.form_skew (s.basis j)]
    congr 1
    ring
  change s.form ((s.mutate k hk).basis i) ((s.mutate k hk).basis j) * s.d j = _
  rw [mutate_basis, mutate_basis, mutationAut_basis, mutationAut_basis, ei, ej, Int.floor_intCast,
    Int.floor_intCast]
  by_cases hi : i = k <;> by_cases hj : j = k
  · subst hi hj
    rw [if_pos rfl, if_pos rfl, if_pos (Or.inl rfl), toSeed_ε, h0]
    simp only [map_neg, LinearMap.neg_apply, h0, zero_mul, neg_zero]
  · rw [if_pos hi, if_neg hj, if_pos (Or.inl hi), toSeed_ε, hi]
    simp only [map_neg, map_add, map_zsmul, LinearMap.neg_apply, zsmul_eq_mul, h0]
    ring
  · rw [if_neg hi, if_pos hj, if_pos (Or.inr hj), toSeed_ε, hj]
    simp only [map_neg, map_add, map_zsmul, LinearMap.add_apply, LinearMap.smul_apply,
      zsmul_eq_mul, h0, mul_zero, add_zero, neg_mul]
  · rw [if_neg hi, if_neg hj, if_neg (not_or.2 ⟨hi, hj⟩), toSeed_ε, toSeed_ε]
    simp only [map_add, map_zsmul, LinearMap.add_apply, LinearMap.smul_apply, zsmul_eq_mul, h0]
    push_cast
    linear_combination s.form (s.basis i) (s.basis k) * hc +
      max (-(s.form (s.basis k) (s.basis j) * s.d j)) 0 * hik

theorem max_form_eq_formula12 (a b c : ℚ) :
    c + max a 0 * b + a * max (-b) 0 = if a * b ≤ 0 then c else c + |a| * b := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [max_eq_left ha, max_eq_right (neg_nonpos.2 hb), abs_of_nonneg ha]
    split_ifs <;> nlinarith
  · rw [max_eq_left ha, max_eq_left (neg_nonneg.2 hb), abs_of_nonneg ha]
    split_ifs <;> nlinarith
  · rw [max_eq_right ha, max_eq_right (neg_nonpos.2 hb), abs_of_nonpos ha]
    split_ifs <;> nlinarith
  · rw [max_eq_right ha, max_eq_left (neg_nonneg.2 hb), abs_of_nonpos ha]
    split_ifs <;> nlinarith

theorem mutate_ε_formula12 (k : I) (hk : k ∉ s.frozen) (i j : I) :
    (s.mutate k hk).toSeed.ε i j = if i = k ∨ j = k then -s.toSeed.ε i j else
      if s.toSeed.ε i k * s.toSeed.ε k j ≤ 0 then s.toSeed.ε i j else
        s.toSeed.ε i j + |s.toSeed.ε i k| * s.toSeed.ε k j := by
  rw [mutate_ε]
  by_cases h : i = k ∨ j = k
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, max_form_eq_formula12]

theorem prod_mutate_exponent {G : Type} [CommGroup G] (A : I → G) (n : I → I → ℤ) (k i : I)
    (hkk : n k k = 0) (v : G) :
    (if i = k then (∏ j, A j ^ n k j)⁻¹ else (∏ j, A j ^ n i j) *
      (if 0 < n i k then (∏ j, A j ^ n k j)⁻¹ * v else v) ^ (-n i k)) =
    ∏ j, (if j = k then (A k)⁻¹ * (v * ∏ l, A l ^ max (-n k l) 0) else A j) ^
      (if i = k ∨ j = k then -n i j else
        n i j + max (n i k) 0 * n k j + n i k * max (-n k j) 0) := by
  by_cases hi : i = k
  · subst hi
    rw [if_pos rfl, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [if_pos (Or.inl rfl)]
    by_cases hj : j = i
    · subst hj
      rw [hkk, neg_zero, zpow_zero, zpow_zero, inv_one]
    · rw [if_neg hj, zpow_neg]
  · rw [if_neg hi]
    set B := (A k)⁻¹ * (v * ∏ l, A l ^ max (-n k l) 0) with hB
    have hj (j : I) : (if j = k then B else A j) ^
        (if i = k ∨ j = k then -n i j else n i j + max (n i k) 0 * n k j +
          n i k * max (-n k j) 0) =
        A j ^ n i j * (A j ^ n k j) ^ max (n i k) 0 * (A j ^ max (-n k j) 0) ^ n i k *
          (if j = k then B ^ (-n i k) * A k ^ (-n i k) else 1) := by
      by_cases hjk : j = k
      · subst hjk
        rw [if_pos rfl, if_pos (Or.inr rfl), if_pos rfl, hkk]
        simp only [neg_zero, max_self, zpow_zero, one_zpow, mul_one]
        rw [mul_left_comm, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]
      · rw [if_neg hjk, if_neg (not_or.2 ⟨hi, hjk⟩), if_neg hjk, mul_one, zpow_add, zpow_add,
          mul_comm (max (n i k) 0), zpow_mul, mul_comm (n i k), zpow_mul]
    simp only [hj, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true,
      Finset.prod_zpow]
    rw [hB]
    rcases lt_or_ge 0 (n i k) with h | h
    · rw [if_pos h, max_eq_left h.le]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_zpow, ofMul_inv, ofMul_prod]
      module
    · rw [if_neg (not_lt.2 h), max_eq_right h]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_zpow, ofMul_inv, ofMul_prod]
      module

theorem pLattice_basis (i : I) :
    pLattice s (s.basis i) = ∑ j, ⌊s.toSeed.ε i j⌋ • s.quasidualBasis j :=
  s.basis.constr_basis ℤ _ i

theorem pPoint_basis (K : Type) [CommRing K] (a : s.quasidualLattice →+ Additive Kˣ) (i : I) :
    (pPoint K s a (s.basis i)).toMul = ∏ j, (a (s.quasidualBasis j)).toMul ^ ⌊s.toSeed.ε i j⌋ := by
  simp only [pPoint, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, pLattice_basis,
    map_sum, map_zsmul, toMul_sum, toMul_zsmul]

theorem floor_mutate_ε (hs : IntegralAll s) (k : I) (hk : k ∉ s.frozen) (i j : I) :
    ⌊(s.mutate k hk).toSeed.ε i j⌋ = if i = k ∨ j = k then -⌊s.toSeed.ε i j⌋ else
      ⌊s.toSeed.ε i j⌋ + max ⌊s.toSeed.ε i k⌋ 0 * ⌊s.toSeed.ε k j⌋ +
        ⌊s.toSeed.ε i k⌋ * max (-⌊s.toSeed.ε k j⌋) 0 := by
  choose n hn using hs
  rw [mutate_ε]
  simp only [hn, Int.floor_intCast]
  split_ifs
  · rw [← Int.cast_neg, Int.floor_intCast]
  · norm_cast

omit [DecidableEq I] in
theorem exchangeExponent_eq_floor (k : I) (hk : k ∉ s.frozen) (j : I) :
    s.toSeed.exchangeExponent k (Seed.integral_row hk) j = ⌊s.toSeed.ε k j⌋ := by
  have h := s.toSeed.exchangeExponent_cast k (Seed.integral_row hk) j
  rw [← h, Int.floor_intCast]

omit [DecidableEq I] in
theorem aPlus_eq {G : Type} [CommGroup G] (k : I) (hk : k ∉ s.frozen) (A : I → G) :
    s.toSeed.aPlus k (Seed.integral_row hk) A = ∏ j, A j ^ max ⌊s.toSeed.ε k j⌋ 0 := by
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← zpow_natCast, Int.toNat_eq_max, exchangeExponent_eq_floor _ k hk]

omit [DecidableEq I] in
theorem aMinus_eq {G : Type} [CommGroup G] (k : I) (hk : k ∉ s.frozen) (A : I → G) :
    s.toSeed.aMinus k (Seed.integral_row hk) A = ∏ j, A j ^ max (-⌊s.toSeed.ε k j⌋) 0 := by
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← zpow_natCast, Int.toNat_eq_max, exchangeExponent_eq_floor _ k hk]

theorem pCommutes_mutate (K : Type) [CommRing K] (k : I) (hk : k ∉ s.frozen)
    (hs : IntegralAll s) (a : s.quasidualLattice →+ Additive Kˣ)
    (a' : (s.mutate k hk).quasidualLattice →+ Additive Kˣ)
    (h : (ClusterStep.mutate k hk : s.ClusterStep _).aMap K a = some a') :
    (ClusterStep.mutate k hk : s.ClusterStep _).xMap K (pPoint K s a) =
      some (pPoint K (s.mutate k hk) a') := by
  simp only [ClusterStep.aMap] at h
  split_ifs at h with ha
  cases h
  set A : I → Kˣ := fun j => (a (s.quasidualBasis j)).toMul with hA
  have hP (i : I) : (pPoint K s a (s.basis i)).toMul = ∏ j, A j ^ ⌊s.toSeed.ε i j⌋ :=
    pPoint_basis s K a i
  have hXk : (pPoint K s a (s.basis k)).toMul * s.toSeed.aMinus k (Seed.integral_row hk) A =
      s.toSeed.aPlus k (Seed.integral_row hk) A := by
    rw [hP, aMinus_eq _ k hk, aPlus_eq _ k hk, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← zpow_add]
    congr 1
    omega
  have h1 : 1 + ((pPoint K s a (s.basis k)).toMul : K) =
      ((s.toSeed.aPlus k (Seed.integral_row hk) A : Kˣ) + (s.toSeed.aMinus k (Seed.integral_row hk) A : Kˣ) : K) *
        ((s.toSeed.aMinus k (Seed.integral_row hk) A)⁻¹ : Kˣ) := by
    rw [← hXk, add_mul, Units.mul_inv, Units.val_mul, mul_assoc, Units.mul_inv, mul_one, add_comm]
  have hx : IsUnit (1 + ((pPoint K s a (s.basis k)).toMul : K)) :=
    h1 ▸ ha.mul (Units.isUnit _)
  have hv : ha.unit = hx.unit * s.toSeed.aMinus k (Seed.integral_row hk) A := by
    apply Units.ext
    rw [IsUnit.unit_spec, Units.val_mul, IsUnit.unit_spec, h1, mul_assoc, Units.inv_mul, mul_one]
  simp only [ClusterStep.xMap]
  rw [dif_pos hx]
  congr 1
  refine AddMonoidHom.ext <| LinearMap.congr_fun
    (f := (s.xMutation k hk (pPoint K s a) hx).toIntLinearMap)
    (g := (pPoint K (s.mutate k hk) (s.aMutation k hk a ha)).toIntLinearMap)
    ((s.mutate k hk).basis.ext fun i => ?_)
  apply Additive.toMul.injective
  have ha' (j : I) : ((s.aMutation k hk a ha) ((s.mutate k hk).quasidualBasis j)).toMul =
      if j = k then (A k)⁻¹ * (hx.unit * s.toSeed.aMinus k (Seed.integral_row hk) A) else A j := by
    simp only [aMutation, LinearMap.toAddMonoidHom_coe, Basis.constr_basis, toMul_ofMul, hA]
    split_ifs
    · rw [← hv]
    · rfl
  simp only [AddMonoidHom.coe_toIntLinearMap, xMutation, LinearMap.toAddMonoidHom_coe,
    Basis.constr_basis, toMul_ofMul]
  rw [pPoint_basis (s.mutate k hk)]
  simp only [ha', floor_mutate_ε s hs, aMinus_eq s k hk]
  generalize hx.unit = u
  simp only [hP]
  exact prod_mutate_exponent A (fun i j => ⌊s.toSeed.ε i j⌋) k i
    (by rw [toSeed_ε_self, Int.floor_zero]) u

omit [DecidableEq I] in
variable {s} in
theorem iso_ε {t : LatticeSeed I Λ} (e : s.Iso t) (a b : I) :
    t.toSeed.ε (e.σ a) (e.σ b) = s.toSeed.ε a b := by
  rw [toSeed_ε, toSeed_ε, e.form_eq, e.d_eq]

variable {s} in
theorem pLattice_iso {t : LatticeSeed I Λ} (e : s.Iso t) :
    (pLattice s).comp (t.basis.equiv s.basis e.σ.symm).toLinearMap =
      (t.quasidualBasis.equiv s.quasidualBasis e.σ.symm).toLinearMap.comp (pLattice t) := by
  refine t.basis.ext fun b => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Basis.equiv_apply, pLattice_basis,
    map_sum, map_zsmul]
  conv_rhs => rw [← Equiv.sum_comp e.σ]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Equiv.symm_apply_apply, ← iso_ε e (e.σ.symm b) j, Equiv.apply_symm_apply]

variable {s} in
theorem pCommutes_iso (K : Type) [CommRing K] {t : LatticeSeed I Λ} (e : s.Iso t)
    (a : s.quasidualLattice →+ Additive Kˣ) (a' : t.quasidualLattice →+ Additive Kˣ)
    (h : (ClusterStep.iso e).aMap K a = some a') :
    (ClusterStep.iso e).xMap K (pPoint K s a) = some (pPoint K t a') := by
  simp only [ClusterStep.aMap, Option.some.injEq] at h
  subst h
  simp only [ClusterStep.xMap, Option.some.injEq]
  ext v
  simp only [pPoint, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe]
  have hv := LinearMap.congr_fun (pLattice_iso e) v
  simp only [LinearMap.comp_apply] at hv
  rw [hv]

theorem pCommutesStep : PCommutesStep (I := I) (Λ := Λ) := by
  intro K _ s t e a a' hs h
  cases e with
  | mutate k hk => exact pCommutes_mutate s K k hk hs a a' h
  | iso e => exact pCommutes_iso K e a a' h

theorem integralAll_mutate : IntegralMutate (I := I) (Λ := Λ) := by
  intro s k hk hs i j
  choose n hn using hs
  rw [mutate_ε]
  simp only [hn]
  split_ifs
  · exact ⟨-n i j, by push_cast; ring⟩
  · exact ⟨n i j + max (n i k) 0 * n k j + n i k * max (-n k j) 0, by push_cast; ring⟩

end ClusterEnsemble.LatticeSeed
