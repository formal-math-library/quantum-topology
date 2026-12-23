import Canon.Skein.Cluster.FockGoncharov.MutationIso
import Canon.Skein.Cluster.FockGoncharov.ClusterSpaces.Wellposed
import Canon.Skein.Cluster.FockGoncharov.Seed.Sanity
import Canon.Lemmas.Cluster.SeedClass
import Canon.Skein.Cluster.FockGoncharov.MutationIso.Widening.FurtherChecks

/-!
# Tests for the seed tori and the mutation maps between them

The seed `X`-torus and `A`-torus of a lattice seed, their cluster coordinates, and the positive
birational isomorphisms that a seed mutation and a seed isomorphism induce on them, are checked
against the formulas of Fock and Goncharov: `μ_k^* X'_k = X_k⁻¹`,
`μ_k^* X'_i = X_i (1 + X_k^{-sgn ε_ik})^{-ε_ik}`, `μ_k^* A'_i = A_i` and the exchange relation
`A_k · μ_k^* A'_k = ∏_{ε_kj > 0} A_j^{ε_kj} + ∏_{ε_kj < 0} A_j^{-ε_kj}`, and
`σ^* X'_{σ i} = X_i`, `σ^* A'_{σ i} = A_i` for a seed isomorphism `σ`.
-/

noncomputable section

open AlgebraicGeometry Module

namespace ClusterEnsemble.MutationIsoSanity

open LatticeSeed

variable {I : Type} [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ]

/-- The cluster `X`-coordinate of a seed at a lattice vector `v`, read as a rational function on
the seed `X`-torus. -/
def xCoord (s : LatticeSeed I Λ) (v : Λ) : (torusScheme ℚ s.xPositive.Λ).functionField :=
  ((s.xGeneric v).toMul : ((torusScheme ℚ s.xPositive.Λ).functionField)ˣ)

/-- The cluster `A`-coordinate of a seed at a vector `w` of its quasidual lattice, read as a
rational function on the seed `A`-torus. -/
def aCoord (s : LatticeSeed I Λ) (w : s.quasidualLattice) :
    (torusScheme ℚ s.aPositive.Λ).functionField :=
  ((s.aGeneric w).toMul : ((torusScheme ℚ s.aPositive.Λ).functionField)ˣ)

/-! ### The seeds of the examples -/

/-- The exchange matrix of `A₂`. -/
def a2Int : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; -1, 0]

/-- The exchange matrix of `B₂` with `d = (1, 2)`. -/
def b2Int : Matrix (Fin 2) (Fin 2) ℤ := !![0, 2; -1, 0]

/-- The seed `A₂`: nothing frozen, `ε₀₁ = 1 = -ε₁₀`, `d = (1, 1)`. -/
def a2 : Seed (Fin 2) where
  frozen := ∅
  ε := a2Int.map (↑)
  ε_int i j _ := ⟨a2Int i j, rfl⟩
  d := ![1, 1]
  d_pos := by decide
  gcd_d _ := by decide
  skew i j := by fin_cases i <;> fin_cases j <;> norm_num [a2Int]

/-- The seed `B₂`: nothing frozen, `ε₀₁ = 2`, `ε₁₀ = -1`, `d = (1, 2)`. -/
def b2 : Seed (Fin 2) where
  frozen := ∅
  ε := b2Int.map (↑)
  ε_int i j _ := ⟨b2Int i j, rfl⟩
  d := ![1, 2]
  d_pos := by decide
  gcd_d _ := by decide
  skew i j := by fin_cases i <;> fin_cases j <;> norm_num [b2Int]

/-- The lattice seed of `A₂`, on the lattice `ℤ²` with its standard basis. -/
abbrev A : LatticeSeed (Fin 2) (Fin 2 → ℤ) := a2.toLatticeSeed

/-- The lattice seed of `B₂`, on the lattice `ℤ²` with its standard basis. -/
abbrev B : LatticeSeed (Fin 2) (Fin 2 → ℤ) := b2.toLatticeSeed

/-- The index `1` of `A₂` is not frozen. -/
theorem hA : (1 : Fin 2) ∉ A.frozen := Set.notMem_empty 1

/-- The index `0` of `A₂` is not frozen. -/
theorem hA0 : (0 : Fin 2) ∉ A.frozen := Set.notMem_empty 0

/-- The index `1` of `B₂` is not frozen. -/
theorem hB : (1 : Fin 2) ∉ B.frozen := Set.notMem_empty 1

/-- The index `0` of `B₂` is not frozen. -/
theorem hB0 : (0 : Fin 2) ∉ B.frozen := Set.notMem_empty 0

/-- The form of the lattice seed of a seed on two indices, on the basis. -/
theorem form_basis (t : Seed (Fin 2)) (i j : Fin 2) :
    t.toLatticeSeed.form (t.toLatticeSeed.basis i) (t.toLatticeSeed.basis j) =
      t.ε i j / t.d j := by
  fin_cases i <;> fin_cases j <;> simp [Seed.toLatticeSeed]

/-- The exchange numbers of the lattice seed of a seed on two indices are those of the seed. -/
theorem toSeed_ε (t : Seed (Fin 2)) (i j : Fin 2) :
    t.toLatticeSeed.toSeed.ε i j = t.ε i j := by
  show t.toLatticeSeed.form _ _ * _ = _
  rw [form_basis]
  exact div_mul_cancel₀ _ (by exact_mod_cast (t.d_pos j).ne')

/-! ### The seed tori -/

omit [DecidableEq I] in
/-- The seed `X`-torus has dimension the number of basis vectors of the seed. -/
theorem finrank_xPositive (s : LatticeSeed I Λ) :
    Module.finrank ℤ s.xPositive.Λ = Fintype.card I :=
  Module.finrank_eq_card_basis s.basis

/-- The seed `A`-torus has dimension the number of basis vectors of the seed. -/
theorem finrank_aPositive (s : LatticeSeed I Λ) :
    Module.finrank ℤ s.aPositive.Λ = Fintype.card I :=
  Module.finrank_eq_card_basis s.quasidualBasis

omit [DecidableEq I] in
/-- The cluster `X`-coordinate at `v` is the character of `v` of the seed `X`-torus. -/
theorem xCoord_eq_character (s : LatticeSeed I Λ) (v : Λ) :
    xCoord s v = (s.xPositive.character v : (torusScheme ℚ s.xPositive.Λ).functionField) :=
  rfl

/-- The cluster `A`-coordinate at `w` is the character of `w` of the seed `A`-torus. -/
theorem aCoord_eq_character (s : LatticeSeed I Λ) (w : s.quasidualLattice) :
    aCoord s w = (s.aPositive.character w : (torusScheme ℚ s.aPositive.Λ).functionField) :=
  rfl

omit [DecidableEq I] in
/-- The cluster `X`-coordinates are multiplicative in the lattice vector. -/
theorem xCoord_add (s : LatticeSeed I Λ) (v w : Λ) :
    xCoord s (v + w) = xCoord s v * xCoord s w := by
  simp only [xCoord, map_add, toMul_add, Units.val_mul]

/-- The cluster `A`-coordinates are multiplicative in the lattice vector. -/
theorem aCoord_add (s : LatticeSeed I Λ) (v w : s.quasidualLattice) :
    aCoord s (v + w) = aCoord s v * aCoord s w := by
  simp only [aCoord, map_add, toMul_add, Units.val_mul]

omit [DecidableEq I] in
/-- Distinct lattice vectors give distinct cluster `X`-coordinates. -/
theorem xCoord_injective (s : LatticeSeed I Λ) : Function.Injective (xCoord s) := by
  intro v w h
  have h' := IsFractionRing.injective (AddMonoidAlgebra ℚ s.xPositive.Λ)
    (torusScheme ℚ s.xPositive.Λ).functionField h
  exact (AddMonoidAlgebra.single_left_inj (one_ne_zero (α := ℚ))).1 h'

/-- Distinct vectors of the quasidual lattice give distinct cluster `A`-coordinates. -/
theorem aCoord_injective (s : LatticeSeed I Λ) : Function.Injective (aCoord s) := by
  intro v w h
  have h' := IsFractionRing.injective (AddMonoidAlgebra ℚ s.aPositive.Λ)
    (torusScheme ℚ s.aPositive.Λ).functionField h
  exact (AddMonoidAlgebra.single_left_inj (one_ne_zero (α := ℚ))).1 h'

omit [DecidableEq I] in
/-- The cluster `X`-coordinate at a multiple of a vector is a power. -/
theorem xCoord_zsmul (s : LatticeSeed I Λ) (m : ℤ) (v : Λ) :
    xCoord s (m • v) = xCoord s v ^ m := by
  simp only [xCoord, map_zsmul, toMul_zsmul, Units.val_zpow_eq_zpow_val]

omit [DecidableEq I] in
/-- The cluster `X`-coordinate at the opposite vector is the inverse. -/
theorem xCoord_neg (s : LatticeSeed I Λ) (v : Λ) : xCoord s (-v) = (xCoord s v)⁻¹ := by
  simp only [xCoord, map_neg, toMul_neg, Units.val_inv_eq_inv_val]

omit [DecidableEq I] in
/-- No cluster `X`-coordinate vanishes. -/
theorem xCoord_ne_zero (s : LatticeSeed I Λ) (v : Λ) : xCoord s v ≠ 0 :=
  Units.ne_zero _

/-! ### The mutation of the `X`-torus -/

/-- `μ_k^* X'_k = X_k⁻¹`, for every seed and every direction `k` that is not frozen. -/
theorem xIso_mutate_pullback_self (s : LatticeSeed I Λ) (k : I) (hk : k ∉ s.frozen) :
    (ClusterStep.mutate k hk).xIso.pullback
        (xCoord (s.mutate k hk) ((s.mutate k hk).basis k)) = (xCoord s (s.basis k))⁻¹ := by
  refine (xMutationIso_pullback_single s k hk ((s.mutate k hk).basis k)).trans ?_
  rw [Basis.constr_basis, if_pos rfl, zpow_zero, mul_one, mutate_basis_apply, if_pos rfl]
  exact xCoord_neg s (s.basis k)

/-- `μ_k^* X'_i = X_i (1 + X_k^{-sgn ε_ik})^{-ε_ik}` for `i ≠ k`, for every seed and every
direction `k` that is not frozen; `n` is the integer `ε_ik`. -/
theorem xIso_mutate_pullback_of_ne (s : LatticeSeed I Λ) (k : I) (hk : k ∉ s.frozen) (i : I)
    (hi : i ≠ k) (n : ℤ) (hn : s.toSeed.ε i k = n) :
    (ClusterStep.mutate k hk).xIso.pullback
        (xCoord (s.mutate k hk) ((s.mutate k hk).basis i)) =
      xCoord s (s.basis i) * (1 + xCoord s (s.basis k) ^ (-(SignType.sign n : ℤ))) ^ (-n) := by
  refine (xMutationIso_pullback_single s k hk ((s.mutate k hk).basis i)).trans ?_
  have hfl : ⌊s.toSeed.ε i k⌋ = n := by rw [hn, Int.floor_intCast]
  rw [Basis.constr_basis, if_neg hi, mutate_basis_apply, if_neg hi, hfl]
  change xCoord s (s.basis i + max n 0 • s.basis k) * (1 + xCoord s (s.basis k)) ^ (-n) = _
  rw [xCoord_add, xCoord_zsmul, mul_assoc]
  congr 1
  have hX : xCoord s (s.basis k) ≠ 0 := xCoord_ne_zero s _
  rcases lt_trichotomy n 0 with h | h | h
  · rw [max_eq_right h.le, zpow_zero, one_mul, sign_neg h]
    simp
  · subst h
    simp
  · rw [max_eq_left h.le, sign_pos h]
    have h1 : (1 : (torusScheme ℚ s.xPositive.Λ).functionField) + xCoord s (s.basis k) ^ (-(1 : ℤ))
        = (1 + xCoord s (s.basis k)) * (xCoord s (s.basis k))⁻¹ := by
      field_simp
      ring
    simp only [SignType.coe_one]
    rw [h1, mul_zpow, inv_zpow', neg_neg, mul_comm]

/-- The degenerate case: if `ε_kj = 0` for every `j`, then `μ_k^* X'_i = X_i` for `i ≠ k`. -/
theorem xIso_mutate_pullback_of_degenerate (s : LatticeSeed I Λ) (k : I) (hk : k ∉ s.frozen)
    (h : ∀ j, s.toSeed.ε k j = 0) (i : I) (hi : i ≠ k) :
    (ClusterStep.mutate k hk).xIso.pullback
        (xCoord (s.mutate k hk) ((s.mutate k hk).basis i)) = xCoord s (s.basis i) := by
  have h0 : s.toSeed.ε i k = ((0 : ℤ) : ℚ) := by
    have hs := s.toSeed.skew i k
    rw [h i, zero_div, neg_zero, div_eq_zero_iff] at hs
    rcases hs with hs | hs
    · rw [hs, Int.cast_zero]
    · exact absurd (by exact_mod_cast hs) (s.toSeed.d_pos k).ne'
  rw [xIso_mutate_pullback_of_ne s k hk i hi 0 h0]
  simp

/-- A seed isomorphism `σ` pulls the coordinate `X'_{σ i}` back to `X_i`. -/
theorem xIso_iso_pullback {s t : LatticeSeed I Λ} (e : s.Iso t) (i : I) :
    (ClusterStep.iso e).xIso.pullback (xCoord t (t.basis (e.σ i))) = xCoord s (s.basis i) := by
  have h := latticeTorus.monomialPullback_algebraMap (Λ₁ := s.xPositive.Λ)
    (Λ₂ := t.xPositive.Λ) (t.basis.equiv s.basis e.σ.symm).toAddEquiv
    (AddMonoidAlgebra.single (t.basis (e.σ i)) (1 : ℚ))
  replace h := h.trans (congrArg (algebraMap (AddMonoidAlgebra ℚ s.xPositive.Λ)
    (torusScheme ℚ s.xPositive.Λ).functionField)
    (AddMonoidAlgebra.domCongr_single (R := ℚ) (A := ℚ) _ _ _))
  refine h.trans (congrArg (xCoord s) ?_)
  exact (Basis.equiv_apply (b := t.basis) (b' := s.basis) (e := e.σ.symm)
    (e.σ i)).trans (congrArg s.basis (e.σ.symm_apply_apply i))

/-! ### The mutation of the `A`-torus -/

/-- No cluster `A`-coordinate vanishes. -/
theorem aCoord_ne_zero (s : LatticeSeed I Λ) (w : s.quasidualLattice) : aCoord s w ≠ 0 :=
  Units.ne_zero _

/-- `μ_k^* A'_i = A_i` for `i ≠ k`, for every seed and every direction `k` that is not frozen. -/
theorem aIso_mutate_pullback_of_ne (s : LatticeSeed I Λ) (k : I) (hk : k ∉ s.frozen) (i : I)
    (hi : i ≠ k) :
    (ClusterStep.mutate k hk).aIso.pullback
        (aCoord (s.mutate k hk) ((s.mutate k hk).quasidualBasis i)) =
      aCoord s (s.quasidualBasis i) := by
  refine (aMutationIso_pullback_single s k hk ((s.mutate k hk).quasidualBasis i)).trans ?_
  rw [quasidualMutationEquiv_basis, if_neg hi, Basis.coord_apply, Basis.repr_self,
    Finsupp.single_apply, if_neg hi, neg_zero, zpow_zero, mul_one]
  rfl

/-- The exchange relation `A_k · μ_k^* A'_k = ∏_{ε_kj > 0} A_j^{ε_kj} + ∏_{ε_kj < 0} A_j^{-ε_kj}`,
for every seed and every direction `k` that is not frozen; `n j` is the integer `ε_kj`. -/
theorem aIso_mutate_exchange (s : LatticeSeed I Λ) (k : I) (hk : k ∉ s.frozen) (n : I → ℤ)
    (hn : ∀ j, s.toSeed.ε k j = n j) :
    aCoord s (s.quasidualBasis k) * (ClusterStep.mutate k hk).aIso.pullback
        (aCoord (s.mutate k hk) ((s.mutate k hk).quasidualBasis k)) =
      ∏ j ∈ Finset.univ.filter (fun j => 0 < n j), aCoord s (s.quasidualBasis j) ^ n j +
        ∏ j ∈ Finset.univ.filter (fun j => n j < 0), aCoord s (s.quasidualBasis j) ^ (-n j) := by
  have he (j : I) : s.toSeed.exchangeExponent k (Seed.integral_row hk) j = n j := by
    have h := s.toSeed.exchangeExponent_cast k (Seed.integral_row hk) j
    rw [hn j] at h
    exact_mod_cast h
  have key := aMutationIso_pullback_basis s k hk (aGeneric_isUnit s k hk) k
  have hA : aCoord s (s.quasidualBasis k) ≠ 0 := aCoord_ne_zero s _
  refine (congrArg (aCoord s (s.quasidualBasis k) * ·) key).trans ?_
  simp only [LatticeSeed.aMutation, LinearMap.toAddMonoidHom_coe, Basis.constr_basis, toMul_ofMul,
    if_true, Units.val_mul, IsUnit.unit_spec, Units.val_inv_eq_inv_val]
  change aCoord s (s.quasidualBasis k) * ((aCoord s (s.quasidualBasis k))⁻¹ * _) = _
  rw [← mul_assoc, mul_inv_cancel₀ hA, one_mul]
  congr 1
  · simp only [Seed.aPlus, Units.coe_prod, Units.val_pow_eq_pow_val, he]
    rw [Finset.prod_filter]
    refine Finset.prod_congr rfl fun j _ => ?_
    split_ifs with h
    · rw [← zpow_natCast, Int.toNat_of_nonneg h.le]
      rfl
    · rw [Int.toNat_of_nonpos (not_lt.1 h), pow_zero]
  · simp only [Seed.aMinus, Units.coe_prod, Units.val_pow_eq_pow_val, he]
    rw [Finset.prod_filter]
    refine Finset.prod_congr rfl fun j _ => ?_
    split_ifs with h
    · rw [← zpow_natCast, Int.toNat_of_nonneg (neg_nonneg.2 h.le)]
      rfl
    · rw [Int.toNat_of_nonpos (neg_nonpos.2 (not_lt.1 h)), pow_zero]

/-- The degenerate case: if `ε_kj = 0` for every `j`, both exchange monomials are empty products
and `A_k · μ_k^* A'_k = 2`. -/
theorem aIso_mutate_exchange_of_degenerate (s : LatticeSeed I Λ) (k : I) (hk : k ∉ s.frozen)
    (h : ∀ j, s.toSeed.ε k j = 0) :
    aCoord s (s.quasidualBasis k) * (ClusterStep.mutate k hk).aIso.pullback
        (aCoord (s.mutate k hk) ((s.mutate k hk).quasidualBasis k)) = 2 := by
  rw [aIso_mutate_exchange s k hk 0 fun j => by rw [h j, Pi.zero_apply, Int.cast_zero]]
  simp only [Pi.zero_apply, lt_self_iff_false, Finset.filter_false, Finset.prod_empty]
  exact one_add_one_eq_two

/-- A seed isomorphism `σ` pulls the coordinate `A'_{σ i}` back to `A_i`. -/
theorem aIso_iso_pullback {s t : LatticeSeed I Λ} (e : s.Iso t) (i : I) :
    (ClusterStep.iso e).aIso.pullback (aCoord t (t.quasidualBasis (e.σ i))) =
      aCoord s (s.quasidualBasis i) :=
  MutationIsoFurtherChecks.aIso_iso_basis e i

/-! ### The lattices of the seed tori -/

/-- The characters of the seed `A`-torus are the functionals `φ` on the lattice of the seed with
`φ(e_j) ∈ d_j⁻¹ ℤ` for every `j`. -/
theorem exists_aPositive_iff (s : LatticeSeed I Λ) (φ : Λ →ₗ[ℤ] ℚ) :
    (∃ a : s.aPositive.Λ, Subtype.val a = φ) ↔ ∀ j, ∃ n : ℤ, φ (s.basis j) = n / s.d j := by
  rw [← Sanity.mem_quasidualLattice_iff]
  exact ⟨fun ⟨a, h⟩ => h ▸ a.2, fun h => ⟨⟨φ, h⟩, rfl⟩⟩

/-- For `B₂` (`d = (1, 2)`) the seed `A`-torus has a character with the value `½` on `e₁`: its
character lattice is not the dual of the lattice of the seed, the character lattice of the dual
torus of the seed `X`-torus. -/
theorem exists_aPositive_b2 :
    ∃ a : B.aPositive.Λ, Subtype.val a (B.basis 1) = 1 / 2 :=
  ⟨B.quasidualBasis 1, Sanity.quasidualBasis_b2.1⟩

/-- The seed tori of `A₂` have dimension two. -/
theorem finrank_a2 :
    Module.finrank ℤ A.xPositive.Λ = 2 ∧ Module.finrank ℤ A.aPositive.Λ = 2 :=
  ⟨(finrank_xPositive A).trans (Fintype.card_fin 2),
    (finrank_aPositive A).trans (Fintype.card_fin 2)⟩

/-- The seed tori of the seed of rank one have dimension one. -/
theorem finrank_rankOne :
    Module.finrank ℤ rankOneSeed.toLatticeSeed.xPositive.Λ = 1 ∧
      Module.finrank ℤ rankOneSeed.toLatticeSeed.aPositive.Λ = 1 :=
  ⟨(finrank_xPositive _).trans (Fintype.card_fin 1),
    (finrank_aPositive _).trans (Fintype.card_fin 1)⟩

/-! ### Examples: `A₂`, `B₂` and the seed of rank one -/

/-- On `A₂` (`ε₀₁ = 1`) the mutation at `1` pulls `X'₀` back to `X₀ (1 + X₁⁻¹)⁻¹`. -/
theorem xIso_a2_pullback_zero :
    (ClusterStep.mutate 1 hA).xIso.pullback
        (xCoord (A.mutate 1 hA) ((A.mutate 1 hA).basis 0)) =
      xCoord A (A.basis 0) * (1 + (xCoord A (A.basis 1))⁻¹)⁻¹ := by
  rw [xIso_mutate_pullback_of_ne A 1 hA 0 (by decide) 1
    (by rw [toSeed_ε]; norm_num [a2, a2Int])]
  simp

/-- On `A₂` (`ε₁₀ = -1`) the mutation at `0` pulls `X'₁` back to `X₁ (1 + X₀)`. -/
theorem xIso_a2_pullback_one :
    (ClusterStep.mutate 0 hA0).xIso.pullback
        (xCoord (A.mutate 0 hA0) ((A.mutate 0 hA0).basis 1)) =
      xCoord A (A.basis 1) * (1 + xCoord A (A.basis 0)) := by
  rw [xIso_mutate_pullback_of_ne A 0 hA0 1 (by decide) (-1)
    (by rw [toSeed_ε]; norm_num [a2, a2Int])]
  simp

/-- On `B₂` (`ε₀₁ = 2`) the mutation at `1` pulls `X'₀` back to `X₀ (1 + X₁⁻¹)⁻²`. -/
theorem xIso_b2_pullback_zero :
    (ClusterStep.mutate 1 hB).xIso.pullback
        (xCoord (B.mutate 1 hB) ((B.mutate 1 hB).basis 0)) =
      xCoord B (B.basis 0) * ((1 + (xCoord B (B.basis 1))⁻¹) ^ 2)⁻¹ := by
  rw [xIso_mutate_pullback_of_ne B 1 hB 0 (by decide) 2
    (by rw [toSeed_ε]; norm_num [b2, b2Int])]
  simp [zpow_neg]

/-- The mutation of `A₂` at `1` does not pull `X'₀` back to `X₀`: it is not the map of tori that
the identity of the lattice induces. -/
theorem xIso_a2_pullback_zero_ne :
    (ClusterStep.mutate 1 hA).xIso.pullback
        (xCoord (A.mutate 1 hA) ((A.mutate 1 hA).basis 0)) ≠ xCoord A (A.basis 0) := by
  rw [xIso_a2_pullback_zero]
  intro h
  have h2 : (1 + (xCoord A (A.basis 1))⁻¹)⁻¹ = 1 :=
    mul_left_cancel₀ (xCoord_ne_zero A (A.basis 0)) (h.trans (mul_one _).symm)
  rw [inv_eq_one, add_eq_left] at h2
  exact inv_ne_zero (xCoord_ne_zero A (A.basis 1)) h2

/-- On `B₂` (`ε₁₀ = -1`, `ε₁₁ = 0`) the exchange relation at `1` is `A₁ · μ₁^* A'₁ = 1 + A₀`. -/
theorem aIso_b2_exchange_one :
    aCoord B (B.quasidualBasis 1) * (ClusterStep.mutate 1 hB).aIso.pullback
        (aCoord (B.mutate 1 hB) ((B.mutate 1 hB).quasidualBasis 1)) =
      1 + aCoord B (B.quasidualBasis 0) := by
  rw [aIso_mutate_exchange B 1 hB (b2Int 1) fun j => by rw [toSeed_ε]; rfl]
  have h1 : Finset.univ.filter (fun j : Fin 2 => 0 < b2Int 1 j) = ∅ := by decide
  have h2 : Finset.univ.filter (fun j : Fin 2 => b2Int 1 j < 0) = {0} := by decide
  rw [h1, h2, Finset.prod_empty, Finset.prod_singleton]
  norm_num [b2Int]

/-- On `B₂` (`ε₀₀ = 0`, `ε₀₁ = 2`) the exchange relation at `0` is `A₀ · μ₀^* A'₀ = A₁² + 1`. -/
theorem aIso_b2_exchange_zero :
    aCoord B (B.quasidualBasis 0) * (ClusterStep.mutate 0 hB0).aIso.pullback
        (aCoord (B.mutate 0 hB0) ((B.mutate 0 hB0).quasidualBasis 0)) =
      aCoord B (B.quasidualBasis 1) ^ 2 + 1 := by
  rw [aIso_mutate_exchange B 0 hB0 (b2Int 0) fun j => by rw [toSeed_ε]; rfl]
  have h1 : Finset.univ.filter (fun j : Fin 2 => 0 < b2Int 0 j) = {1} := by decide
  have h2 : Finset.univ.filter (fun j : Fin 2 => b2Int 0 j < 0) = ∅ := by decide
  rw [h1, h2, Finset.prod_empty, Finset.prod_singleton]
  norm_num [b2Int]

/-- The seed of rank one, where `ε = 0`: the mutation pulls `A'` back to `2 / A`. -/
theorem aIso_rankOne_pullback :
    (ClusterStep.mutate 0 zero_notMem_frozen_rankOneSeed).aIso.pullback
        (aCoord (rankOneSeed.toLatticeSeed.mutate 0 zero_notMem_frozen_rankOneSeed)
          ((rankOneSeed.toLatticeSeed.mutate 0 zero_notMem_frozen_rankOneSeed).quasidualBasis 0)) =
      2 / aCoord rankOneSeed.toLatticeSeed (rankOneSeed.toLatticeSeed.quasidualBasis 0) :=
  aMutationIso_rankOneSeed_pullback

/-- The mutation of the `A`-torus of the seed of rank one pulls `A'` back to no cluster
`A`-coordinate `A^w`: it is no map of tori. -/
theorem aIso_rankOne_pullback_ne (w : rankOneSeed.toLatticeSeed.quasidualLattice) :
    (ClusterStep.mutate 0 zero_notMem_frozen_rankOneSeed).aIso.pullback
        (aCoord (rankOneSeed.toLatticeSeed.mutate 0 zero_notMem_frozen_rankOneSeed)
          ((rankOneSeed.toLatticeSeed.mutate 0 zero_notMem_frozen_rankOneSeed).quasidualBasis 0)) ≠
      aCoord rankOneSeed.toLatticeSeed w := fun h =>
  two_div_character_ne _ _ _ (aMutationIso_rankOneSeed_pullback.symm.trans h)

/-! ### The mutations on points -/

/-- The pullback of the mutation of the `X`-torus is the mutation `xMutation` of points, taken at
the point of the cluster `X`-coordinates. -/
theorem xIso_mutate_pullback_eq_xMutation (s : LatticeSeed I Λ) (k : I) (hk : k ∉ s.frozen)
    (hx : IsUnit (1 + xCoord s (s.basis k))) (v : Λ) :
    (ClusterStep.mutate k hk).xIso.pullback (xCoord (s.mutate k hk) v) =
      ((s.xMutation k hk s.xGeneric hx v).toMul :
        ((torusScheme ℚ s.xPositive.Λ).functionField)ˣ) :=
  xMutationIso_pullback_eq_xMutation s k hk hx v

/-- The step of the `X`-tori, on points with values in the function field, sends the point of
the cluster `X`-coordinates of `s` to the point of the pullbacks of those of `t`. -/
theorem xMap_xGeneric {s t : LatticeSeed I Λ} (e : s.ClusterStep t) :
    ∃ y, e.xMap _ s.xGeneric = some y ∧
      ∀ v, ((y v).toMul : (torusScheme ℚ s.xPositive.Λ).functionField) =
        e.xIso.pullback (xCoord t v) :=
  ⟨_, ClusterStep.xMap_xGeneric e, fun _ => rfl⟩

/-- The step of the `A`-tori, on points with values in the function field, sends the point of
the cluster `A`-coordinates of `s` to the point of the pullbacks of those of `t`. -/
theorem aMap_aGeneric {s t : LatticeSeed I Λ} (e : s.ClusterStep t) :
    ∃ b, e.aMap _ s.aGeneric = some b ∧
      ∀ w, ((b w).toMul : (torusScheme ℚ s.aPositive.Λ).functionField) =
        e.aIso.pullback (aCoord t w) :=
  ⟨_, ClusterStep.aMap_aGeneric e, fun _ => rfl⟩

end ClusterEnsemble.MutationIsoSanity

end
