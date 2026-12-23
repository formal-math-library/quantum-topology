import Canon.Skein.Cluster.Ensemble.Mutation
import Canon.Skein.Cluster.FockGoncharov.Mutation

noncomputable section

open AlgebraicGeometry CategoryTheory Module

namespace ClusterEnsemble.MutationSanity

open LatticeSeed

/-- The exchange matrix of `A₂`. -/
def a2Int : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; -1, 0]

/-- The exchange matrix of `B₂` with `d = (1, 2)`. -/
def b2Int : Matrix (Fin 2) (Fin 2) ℤ := !![0, 2; -1, 0]

/-- The seed `A₂`. -/
def a2 : Seed (Fin 2) where
  frozen := ∅
  ε := a2Int.map (↑)
  ε_int i j _ := ⟨a2Int i j, rfl⟩
  d := ![1, 1]
  d_pos := by decide
  gcd_d _ := by decide
  skew i j := by fin_cases i <;> fin_cases j <;> norm_num [a2Int]

/-- The seed `B₂`, `d = (1, 2)`. -/
def b2 : Seed (Fin 2) where
  frozen := ∅
  ε := b2Int.map (↑)
  ε_int i j _ := ⟨b2Int i j, rfl⟩
  d := ![1, 2]
  d_pos := by decide
  gcd_d _ := by decide
  skew i j := by fin_cases i <;> fin_cases j <;> norm_num [b2Int]

/-- The lattice seed of `A₂`. -/
abbrev A : LatticeSeed (Fin 2) (Fin 2 → ℤ) := a2.toLatticeSeed

/-- The lattice seed of `B₂`. -/
abbrev B : LatticeSeed (Fin 2) (Fin 2 → ℤ) := b2.toLatticeSeed

section General

variable {I : Type*} [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ]
  {K : Type*} [CommRing K]

/-- Characterisation: `e'_k = −e_k` and `e'_i = e_i + [ε_ik]₊ e_k` (`i ≠ k`), for every seed.
Catalogue: qt-def-seed-mutation-2. -/
theorem mutate_basis (s : LatticeSeed I Λ) (k : I) (hk : k ∉ s.frozen) (i : I) :
    (s.mutate k hk).basis i =
    if i = k then -s.basis k else s.basis i + max ⌊s.toSeed.ε i k⌋ 0 • s.basis k :=
  s.basis.constr_basis ℤ _ i

omit [DecidableEq I] in
theorem ε_self (s : LatticeSeed I Λ) (k : I) : s.toSeed.ε k k = 0 := by
  have h := s.form_skew (s.basis k) (s.basis k)
  show s.form (s.basis k) (s.basis k) * s.d k = 0
  rw [show s.form (s.basis k) (s.basis k) = 0 by linarith, zero_mul]

omit [DecidableEq I] in
theorem exchangeExponent_eq_zero (s : LatticeSeed I Λ) (k : I) (hk : k ∉ s.frozen) (j : I)
    (h : s.toSeed.ε k j = 0) : s.toSeed.exchangeExponent k (Seed.integral_row hk) j = 0 := by
  have := s.toSeed.exchangeExponent_cast k (Seed.integral_row hk) j
  rw [h] at this
  exact_mod_cast this

/-- `A_k^-` does not depend on `A_k` (`ε_kk = 0`). -/
theorem aMinus_congr (s : LatticeSeed I Λ) (k : I) (hk : k ∉ s.frozen) (f g : I → Kˣ)
    (hfg : ∀ j, j ≠ k → f j = g j) : s.toSeed.aMinus k (Seed.integral_row hk) f = s.toSeed.aMinus k (Seed.integral_row hk) g := by
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hj : j = k
  · subst hj; simp [exchangeExponent_eq_zero s j hk j (ε_self s j)]
  · rw [hfg j hj]

theorem quasidualBasis_coe (s : LatticeSeed I Λ) (j : I) :
    (s.quasidualBasis j : Λ →ₗ[ℤ] ℚ) = s.quasidual j :=
  congrArg Subtype.val (Basis.span_apply _ j)

/-- `f'_i = f_i` for `i ≠ k`. -/
theorem mutate_quasidual_of_ne (s : LatticeSeed I Λ) (k : I) (hk : k ∉ s.frozen) (i : I)
    (hi : i ≠ k) : (s.mutate k hk).quasidual i = s.quasidual i := by
  refine (s.mutate k hk).basis.ext fun j => ?_
  have hd : (s.mutate k hk).d = s.d := rfl
  simp only [quasidual, hd, LinearMap.smul_apply, LinearMap.comp_apply, Basis.coord_apply,
    Basis.repr_self]
  rw [mutate_basis]
  split_ifs with hj
  · subst hj; simp [hi]
  · simp [Finsupp.single_apply, hi]

omit [DecidableEq I] in
/-- `[ε_lk]₊ / d_k = [−ε_kl]₊ / d_l`. -/
theorem exchange_arith (s : LatticeSeed I Λ) (k : I) (hk : k ∉ s.frozen) (l : I) :
    ((max ⌊s.toSeed.ε l k⌋ 0 : ℤ) : ℚ) / s.d k =
      (((-s.toSeed.exchangeExponent k (Seed.integral_row hk) l).toNat : ℕ) : ℚ) / s.d l := by
  have he := s.toSeed.exchangeExponent_cast k (Seed.integral_row hk) l
  obtain ⟨a, ha⟩ := s.toSeed.ε_int l k (fun h => hk h.2)
  have hsk := s.toSeed.skew l k
  have hdk := s.d_pos k
  have hdl := s.d_pos l
  set e := s.toSeed.exchangeExponent k (Seed.integral_row hk) l
  have hdk' : (s.toSeed.d k : ℚ) = s.d k := rfl
  have hdl' : (s.toSeed.d l : ℚ) = s.d l := rfl
  rw [ha, ← he, hdk', hdl'] at hsk
  have hq : (a : ℚ) * s.d l = -e * s.d k := by
    field_simp at hsk
    linarith
  have hz : a * s.d l = -e * s.d k := by exact_mod_cast hq
  rw [ha, Int.floor_intCast]
  rcases le_or_gt 0 a with h0 | h0
  · have he0 : 0 ≤ -e := by nlinarith
    rw [max_eq_left h0]
    have : (((-e).toNat : ℕ) : ℚ) = -e := by exact_mod_cast Int.toNat_of_nonneg he0
    rw [this]
    field_simp
    linarith
  · have he0 : -e ≤ 0 := by nlinarith
    rw [max_eq_right h0.le, Int.toNat_of_nonpos he0]
    simp

/-- `f'_k = −f_k + ∑_j [−ε_kj]₊ f_j`. -/
theorem mutate_quasidual_self (s : LatticeSeed I Λ) (k : I) (hk : k ∉ s.frozen) :
    (s.mutate k hk).quasidual k = -s.quasidual k +
      ∑ j, (-s.toSeed.exchangeExponent k (Seed.integral_row hk) j).toNat • s.quasidual j := by
  have hd : (s.mutate k hk).d = s.d := rfl
  refine (s.mutate k hk).basis.ext fun l => ?_
  simp only [quasidual, hd, LinearMap.smul_apply, LinearMap.comp_apply, Basis.coord_apply,
    Basis.repr_self, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.sum_apply]
  rw [mutate_basis]
  have h0 : s.toSeed.exchangeExponent k (Seed.integral_row hk) k = 0 := exchangeExponent_eq_zero s k hk k (ε_self s k)
  by_cases hl : l = k
  · subst hl
    simp [Finsupp.single_apply, h0]
  · have ha := exchange_arith s k hk l
    simp [Finsupp.single_apply, hl, Ne.symm hl]
    simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, h0, neg_zero, Int.toNat_zero, Nat.cast_zero, zero_mul]
    push_cast at ha
    rw [div_eq_inv_mul, div_eq_inv_mul] at ha
    linarith

/-- Characterisation: `μ'_k` is tautological, keeping the value of a point on every
`φ ∈ Λ°_{μ_k(i)} = Λ°_i`, for every seed.
Catalogue: qt-def-decomposition-of-the-mutation-map-via-tautological-isomorphi. -/
theorem aMutationPrime_apply (s : LatticeSeed I Λ) (k : I) (hk : k ∉ s.frozen)
    (a : s.quasidualLattice →+ Additive Kˣ) (φ : (s.mutate k hk).quasidualLattice)
    (hφ : (φ : Λ →ₗ[ℤ] ℚ) ∈ s.quasidualLattice) :
    s.aMutationPrime k hk a φ = a ⟨φ, hφ⟩ :=
  rfl

/-- `μ'_k⁻¹` keeps the value of a point on every `φ ∈ Λ°_i = Λ°_{μ_k(i)}`. -/
theorem aMutationPrime_symm_apply (s : LatticeSeed I Λ) (k : I) (hk : k ∉ s.frozen)
    (b : (s.mutate k hk).quasidualLattice →+ Additive Kˣ) (φ : s.quasidualLattice)
    (hφ : (φ : Λ →ₗ[ℤ] ℚ) ∈ (s.mutate k hk).quasidualLattice) :
    (s.aMutationPrime k hk).symm b φ = b ⟨φ, hφ⟩ :=
  rfl

/-- Characterisation: `μ_k^* X'_k = X_k⁻¹` and `μ_k^* X'_i = X_i X_k^{[ε_ik]₊} (1 + X_k)^{−ε_ik}`
(`i ≠ k`), for every seed.
Catalogue: qt-def-cluster-x-and-a-mutation. -/
theorem xMutation_mutate_basis (s : LatticeSeed I Λ) (k : I) (hk : k ∉ s.frozen)
    (x : Λ →+ Additive Kˣ) (hx : IsUnit (1 + ((x (s.basis k)).toMul : K))) (i : I) :
    (s.xMutation k hk x hx ((s.mutate k hk).basis i)).toMul = if i = k then
      (x (s.basis k)).toMul⁻¹ else (x (s.basis i)).toMul *
        (x (s.basis k)).toMul ^ max ⌊s.toSeed.ε i k⌋ 0 * hx.unit ^ (-⌊s.toSeed.ε i k⌋) := by
  simp only [xMutation, LinearMap.toAddMonoidHom_coe, Basis.constr_basis, toMul_ofMul]
  split_ifs with hi hn
  · rfl
  · rw [max_eq_left hn.le, mul_zpow, inv_zpow', neg_neg, mul_assoc]
  · rw [max_eq_right (not_lt.mp hn), zpow_zero, mul_one]

/-- On non-frozen indices the X-mutation is a map of the torus with only the non-frozen
coordinates: two points with the same non-frozen coordinates have images with the same non-frozen
coordinates, whatever their frozen coordinates are. -/
theorem xMutation_eq_of_eqOn_nonfrozen (s : LatticeSeed I Λ) (k : I) (hk : k ∉ s.frozen)
    (x y : Λ →+ Additive Kˣ) (hx : IsUnit (1 + ((x (s.basis k)).toMul : K)))
    (hy : IsUnit (1 + ((y (s.basis k)).toMul : K)))
    (h : ∀ j, j ∉ s.frozen → x (s.basis j) = y (s.basis j)) (i : I) (hi : i ∉ s.frozen) :
    s.xMutation k hk x hx ((s.mutate k hk).basis i) =
      s.xMutation k hk y hy ((s.mutate k hk).basis i) := by
  have hu : hx.unit = hy.unit := Units.ext (by
    rw [IsUnit.unit_spec, IsUnit.unit_spec, h k hk])
  apply Additive.toMul.injective
  rw [xMutation_mutate_basis, xMutation_mutate_basis, hu]
  simp only [h k hk, h i hi]

end General

theorem hA : (1 : Fin 2) ∉ A.frozen := Set.notMem_empty 1

theorem hA' : (1 : Fin 2) ∉ (A.mutate 1 hA).frozen := Set.notMem_empty 1

theorem hA0 : (0 : Fin 2) ∉ A.frozen := Set.notMem_empty 0

theorem hB : (1 : Fin 2) ∉ B.frozen := Set.notMem_empty 1

theorem form_basis (t : Seed (Fin 2)) (i j : Fin 2) :
    t.toLatticeSeed.form (t.toLatticeSeed.basis i) (t.toLatticeSeed.basis j) = t.ε i j / t.d j := by
  fin_cases i <;> fin_cases j <;> simp [Seed.toLatticeSeed]

@[simp] theorem toSeed_ε (t : Seed (Fin 2)) (i j : Fin 2) :
    t.toLatticeSeed.toSeed.ε i j = t.ε i j := by
  show t.toLatticeSeed.form _ _ * _ = _
  rw [form_basis]
  exact div_mul_cancel₀ _ (by exact_mod_cast (t.d_pos j).ne')

theorem bExp (i : Fin 2) : B.toSeed.exchangeExponent 1 (Seed.integral_row hB) i = b2Int 1 i := by
  have h := Seed.exchangeExponent_cast B.toSeed 1 (Seed.integral_row hB) i
  rw [toSeed_ε, show b2.ε 1 i = ((b2Int 1 i : ℤ) : ℚ) from rfl] at h
  exact_mod_cast h

/-- `X^* ∘ φ_a = (t ↦ t^{a(v)})` for a character `X_v` and cocharacter `φ_a`. -/
theorem cochar_char {Λ : Type} [AddCommGroup Λ] (a : Dual ℤ Λ) (v : Λ) :
    latticeTorus.cocharacter ℤ a ≫ latticeTorus.character ℤ v =
      torusScheme.powMap ℤ (a v) := by
  rw [latticeTorus.cocharacter, latticeTorus.character, torusScheme.powMap, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, ← AddMonoidAlgebra.mapDomainRingHom_comp]
  congr 3
  ext
  simp

theorem single_eq_basis {Λ : Type} [AddCommGroup Λ] (u : Λ) :
    (AddMonoidAlgebra.single u 1 : AddMonoidAlgebra ℚ Λ) = AddMonoidAlgebra.basis Λ ℚ u :=
  (AddMonoidAlgebra.basis_apply ℚ u).symm

/-- Characterisation: `μ_k` negates the `k`-th row, `ε'_ik = −ε_ik`; on `A₂`, `ε'_{01} = −1`.
Catalogue: qt-def-seed-mutation-2. -/
theorem mutate_a2_ε : (A.mutate 1 hA).toSeed.ε 0 1 = -1 := by
  show A.form ((A.mutate 1 hA).basis 0) ((A.mutate 1 hA).basis 1) * (a2.d 1 : ℚ) = -1
  simp only [mutate_basis, toSeed_ε]
  simp [Seed.toLatticeSeed, Fin.sum_univ_two, a2, a2Int]

/-- On `A₂` (`(e₁, e₂) = 1`), `μ₂²` sends `{e₁, e₂}` to `{e₁ + e₂, e₂} ≠ {e₁, e₂}`.
Catalogue: qt-def-seed-mutation-2. -/
theorem mutate_mutate_a2 : ((A.mutate 1 hA).mutate 1 hA').basis 0 = ![1, 1] ∧
    ((A.mutate 1 hA).mutate 1 hA').basis 1 = ![0, 1] := by
  rw [mutate_basis, mutate_basis, mutate_a2_ε]
  simp only [mutate_basis, toSeed_ε]
  constructor <;> ext i <;> fin_cases i <;>
    simp [Seed.toLatticeSeed, a2, a2Int, Int.floor_neg, Int.ceil_one]

/-- Characterisation: `[ε_ik]₊` uses `ε_ik = (e_i, e_k) d_k`; on `B₂` (`d = (1,2)`),
`e'_0 = e_0 + 2 e_1`.
Catalogue: qt-def-seed-mutation-2. -/
theorem mutate_b2 : (B.mutate 1 hB).basis 0 = ![1, 2] := by
  simp only [mutate_basis, toSeed_ε]
  ext i; fin_cases i <;> simp [Seed.toLatticeSeed, b2, b2Int]

/-- Characterisation: for a seed (e.g. one with `I₀ = ∅`) and the `ClusterAlgebra.FeedLattice` with
the same basis, `d` and form, the mutated basis is `FeedLattice.mutatedBasis` (FG quantum
dilogarithm (34)).
Catalogue: qt-def-seed-mutation-2. -/
theorem mutate_basis_eq_mutatedBasis {I : Type*} [Fintype I] [DecidableEq I] {Λ : Type}
    [AddCommGroup Λ] (s : LatticeSeed I Λ) (k : I) (hk : k ∉ s.frozen)
    (L : ClusterAlgebra.FeedLattice I Λ) (hb : L.basis = s.basis) (hd : L.d = s.d)
    (hf : L.form = s.form) :
    (s.mutate k hk).basis = L.mutatedBasis k := by
  refine Basis.eq_of_apply_eq fun i => ?_
  have hε : ⌊s.toSeed.ε i k⌋ = L.toFeed.ε i k := by
    show ⌊s.form (s.basis i) (s.basis k) * s.d k⌋ =
      ⌊(L.d k : ℚ) * L.form (L.basis i) (L.basis k)⌋
    rw [hb, hd, hf, mul_comm]
  simp only [mutate_basis, ClusterAlgebra.FeedLattice.mutatedBasis,
    ClusterAlgebra.FeedLattice.mutationAut, Basis.map_apply, LinearEquiv.coe_ofInvolutive,
    Basis.constr_basis, hε, hb]

/-- Characterisation: `A_i` pairs to `1` with the cocharacter `e_i∨ = δ(e_i)` dual to `f_i`; on
`B₂` with `d_1 = 2`, `A_1 ∘ φ_{e_1∨} = id` (not `t ↦ t²`).
Catalogue: qt-def-cluster-a-torus-of-a-seed. -/
theorem aCoordinate_b2_self :
    latticeTorus.cocharacter ℤ (B.delta (B.basis 1)) ≫ B.aCoordinate 1 =
      torusScheme.powMap ℤ 1 := by
  refine (cochar_char _ _).trans ?_
  simp [LatticeSeed.delta, Basis.equiv_apply]

/-- Characterisation: `A_1` pairs to `0` with `e_0∨`.
Catalogue: qt-def-cluster-a-torus-of-a-seed. -/
theorem aCoordinate_b2_off :
    latticeTorus.cocharacter ℤ (B.delta (B.basis 0)) ≫ B.aCoordinate 1 =
      torusScheme.powMap ℤ 0 := by
  refine (cochar_char _ _).trans ?_
  simp [LatticeSeed.delta, Basis.equiv_apply]

/-- Characterisation: `X_1 = X_{e_1}` pairs to `1` with the cocharacter `e_1*`, also when
`d_1 = 2` (on `B₂`).
Catalogue: qt-def-cluster-x-torus-of-a-seed-with-its-poisson-structure. -/
theorem xCoordinate_b2_self :
    latticeTorus.cocharacter ℤ (B.basis.coord 1) ≫ B.xCoordinate 1 =
      torusScheme.powMap ℤ 1 := by
  refine (cochar_char _ _).trans ?_
  simp

/-- Characterisation: `X_1` pairs to `0` with the cocharacter `e_0*` (off-diagonal), on `B₂`.
Catalogue: qt-def-cluster-x-torus-of-a-seed-with-its-poisson-structure. -/
theorem xCoordinate_b2_off :
    latticeTorus.cocharacter ℤ (B.basis.coord 0) ≫ B.xCoordinate 1 =
      torusScheme.powMap ℤ 0 := by
  refine (cochar_char _ _).trans ?_
  simp

/-- Characterisation: the coordinates `X_i` are dual to the cocharacters `e_j*` of the basis,
`X_i ∘ φ_{e_j*} = (t ↦ t^{δ_ij})`, for every seed: they are the characters of a basis of the
character lattice of the torus. -/
theorem xCoordinate_coord {I : Type*} [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ]
    (s : LatticeSeed I Λ) (i j : I) :
    latticeTorus.cocharacter ℤ (s.basis.coord j) ≫ s.xCoordinate i =
      torusScheme.powMap ℤ (if i = j then 1 else 0) := by
  refine (cochar_char _ _).trans ?_
  rw [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]

/-- Characterisation: the coordinates `A_i` are dual to the cocharacters `e_j∨ = δ(e_j)`,
`A_i ∘ φ_{e_j∨} = (t ↦ t^{δ_ij})`, for every seed. -/
theorem aCoordinate_delta {I : Type*} [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ]
    (s : LatticeSeed I Λ) (i j : I) :
    latticeTorus.cocharacter ℤ (s.delta (s.basis j)) ≫ s.aCoordinate i =
      torusScheme.powMap ℤ (if i = j then 1 else 0) := by
  refine (cochar_char _ _).trans ?_
  simp [LatticeSeed.delta, Basis.equiv_apply, Finsupp.single_apply]

/-- `{X_{e_0}, X_{e_1}} = (e_0, e_1) X_{e_0 + e_1} = X_{e_0 + e_1}` on `B₂`, where
`(e_0, e_1) = ε_01 / d_1 = 1` (the non-symmetric `[e_0, e_1] = 2` would give `2`).
Catalogue: qt-def-cluster-x-torus-of-a-seed-with-its-poisson-structure. -/
theorem poissonBracket_b2 :
    B.poissonBracket (.single (B.basis 0) 1) (.single (B.basis 1) 1) =
      .single (B.basis 0 + B.basis 1) 1 := by
  rw [single_eq_basis, single_eq_basis, poissonBracket, Basis.constr_basis, Basis.constr_basis,
    form_basis]
  simp [b2, b2Int]

/-- Characterisation: the bracket is skew, `{f, g} = −{g, f}`, for every seed.
Catalogue: qt-def-cluster-x-torus-of-a-seed-with-its-poisson-structure. -/
theorem poissonBracket_skew {I Λ : Type} [Fintype I] [AddCommGroup Λ] (s : LatticeSeed I Λ)
    (f g : AddMonoidAlgebra ℚ Λ) : s.poissonBracket f g = -s.poissonBracket g f := by
  have h : s.poissonBracket = -s.poissonBracket.flip :=
    (AddMonoidAlgebra.basis Λ ℚ).ext fun v => (AddMonoidAlgebra.basis Λ ℚ).ext fun w => by
      simp only [poissonBracket, LinearMap.neg_apply, LinearMap.flip_apply, Basis.constr_basis,
        s.form_skew v w, AddMonoidAlgebra.single_neg, add_comm v w]
  simpa using congrArg (fun β => β f g) h

/-- Characterisation: `{a X_v, b X_w} = a b (v, w) X_{v + w}` on the monomials, for every seed. -/
theorem poissonBracket_single {I Λ : Type} [Fintype I] [AddCommGroup Λ] (s : LatticeSeed I Λ)
    (v w : Λ) (a b : ℚ) :
    s.poissonBracket (.single v a) (.single w b) = .single (v + w) (a * b * s.form v w) := by
  have h (u : Λ) (c : ℚ) :
      (AddMonoidAlgebra.single u c : AddMonoidAlgebra ℚ Λ) = c • AddMonoidAlgebra.basis Λ ℚ u := by
    rw [AddMonoidAlgebra.basis_apply, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  rw [h v a, h w b]
  simp only [map_smul, LinearMap.smul_apply]
  rw [poissonBracket, Basis.constr_basis, Basis.constr_basis, smul_smul,
    AddMonoidAlgebra.smul_single, smul_eq_mul, mul_comm b a]

/-- The Leibniz rule on the monomials: `{X_u, X_v X_w} = {X_u, X_v} X_w + X_v {X_u, X_w}`, for
every seed. -/
theorem poissonBracket_leibniz {I Λ : Type} [Fintype I] [AddCommGroup Λ] (s : LatticeSeed I Λ)
    (u v w : Λ) :
    s.poissonBracket (.single u 1) (.single v 1 * .single w 1) =
      s.poissonBracket (.single u 1) (.single v 1) * .single w 1 +
        .single v 1 * s.poissonBracket (.single u 1) (.single w 1) := by
  rw [AddMonoidAlgebra.single_mul_single, poissonBracket_single, poissonBracket_single,
    poissonBracket_single, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
    add_assoc u v w, add_left_comm v u w, ← AddMonoidAlgebra.single_add, map_add]
  congr 1
  ring

/-- The Jacobi identity on the monomials, for every seed. -/
theorem poissonBracket_jacobi {I Λ : Type} [Fintype I] [AddCommGroup Λ] (s : LatticeSeed I Λ)
    (u v w : Λ) :
    s.poissonBracket (.single u 1) (s.poissonBracket (.single v 1) (.single w 1)) +
      s.poissonBracket (.single v 1) (s.poissonBracket (.single w 1) (.single u 1)) +
      s.poissonBracket (.single w 1) (s.poissonBracket (.single u 1) (.single v 1)) = 0 := by
  simp only [poissonBracket_single]
  rw [show v + (w + u) = u + (v + w) by abel, show w + (u + v) = u + (v + w) by abel,
    ← AddMonoidAlgebra.single_add, ← AddMonoidAlgebra.single_add]
  simp only [map_add]
  rw [s.form_skew u w, s.form_skew v u, s.form_skew w v]
  convert AddMonoidAlgebra.single_zero (u + (v + w)) using 2
  ring

/-- The Leibniz rule for all elements, for every seed: `{f, g h} = {f, g} h + g {f, h}`. -/
theorem poissonBracket_mul {I Λ : Type} [Fintype I] [AddCommGroup Λ] (s : LatticeSeed I Λ)
    (f g h : AddMonoidAlgebra ℚ Λ) :
    s.poissonBracket f (g * h) = s.poissonBracket f g * h + g * s.poissonBracket f h := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f₁ f₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂, add_mul, mul_add]; abel
  | single u a =>
    induction g using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add g₁ g₂ h₁ h₂ => simp only [map_add, add_mul, h₁, h₂]; abel
    | single v b =>
      induction h using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add k₁ k₂ h₁ h₂ => simp only [map_add, mul_add, h₁, h₂]; abel
      | single w c =>
        rw [AddMonoidAlgebra.single_mul_single, poissonBracket_single, poissonBracket_single,
          poissonBracket_single, AddMonoidAlgebra.single_mul_single,
          AddMonoidAlgebra.single_mul_single, add_assoc u v w, add_left_comm v u w,
          ← AddMonoidAlgebra.single_add, map_add]
        congr 1
        ring

/-- The Jacobi identity for all elements, for every seed. -/
theorem poissonBracket_jacobi_all {I Λ : Type} [Fintype I] [AddCommGroup Λ]
    (s : LatticeSeed I Λ) (f g h : AddMonoidAlgebra ℚ Λ) :
    s.poissonBracket f (s.poissonBracket g h) + s.poissonBracket g (s.poissonBracket h f) +
      s.poissonBracket h (s.poissonBracket f g) = 0 := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f₁ f₂ h₁ h₂ =>
    simp only [map_add, LinearMap.add_apply]
    linear_combination (norm := abel) h₁ + h₂
  | single u a =>
    induction g using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add g₁ g₂ h₁ h₂ =>
      simp only [map_add, LinearMap.add_apply]
      linear_combination (norm := abel) h₁ + h₂
    | single v b =>
      induction h using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add k₁ k₂ h₁ h₂ =>
        simp only [map_add, LinearMap.add_apply]
        linear_combination (norm := abel) h₁ + h₂
      | single w c =>
        simp only [poissonBracket_single]
        rw [show v + (w + u) = u + (v + w) by abel, show w + (u + v) = u + (v + w) by abel,
          ← AddMonoidAlgebra.single_add, ← AddMonoidAlgebra.single_add]
        simp only [map_add]
        rw [s.form_skew u w, s.form_skew v u, s.form_skew w v]
        convert AddMonoidAlgebra.single_zero (u + (v + w)) using 2
        ring

/-- `{X_0, X_1} = 2 ε̂_01 X_0 X_1 = 2 X_0 X_1` on `B₂` (`ε_01 = 2`, `d_1 = 2`).
Catalogue: qt-def-cluster-poisson-structure. -/
theorem clusterPoissonBracket_b2_01 :
    B.clusterPoissonBracket (.single (B.basis 0) 1) (.single (B.basis 1) 1) =
      .single (B.basis 0 + B.basis 1) 2 := by
  rw [single_eq_basis, single_eq_basis, clusterPoissonBracket, Basis.constr_basis,
    Basis.constr_basis]
  simp only [toSeed_ε]
  simp [Seed.toLatticeSeed, Fin.sum_univ_two, b2, b2Int]

/-- `{X_1, X_0} = 2 ε̂_10 X_1 X_0 = −2 X_0 X_1` on `B₂` (`ε_10 = −1`, `d_0 = 1`).
Catalogue: qt-def-cluster-poisson-structure. -/
theorem clusterPoissonBracket_b2_10 :
    B.clusterPoissonBracket (.single (B.basis 1) 1) (.single (B.basis 0) 1) =
      .single (B.basis 1 + B.basis 0) (-2) := by
  rw [single_eq_basis, single_eq_basis, clusterPoissonBracket, Basis.constr_basis,
    Basis.constr_basis]
  simp only [toSeed_ε]
  simp [Seed.toLatticeSeed, Fin.sum_univ_two, b2, b2Int]

/-- The unit `2 ∈ ℚˣ`. -/
def u2 : ℚˣ := Units.mk0 2 two_ne_zero

/-- The point `X_0 = 1`, `X_1 = 2` of `X_Λ(ℚ)` for `A₂`. -/
def xA : (Fin 2 → ℤ) →+ Additive ℚˣ :=
  (A.basis.constr ℤ ![Additive.ofMul 1, Additive.ofMul u2]).toAddMonoidHom

theorem hxA : IsUnit (1 + ((xA (A.basis 1)).toMul : ℚ)) := by
  rw [isUnit_iff_ne_zero]; simp [xA, u2]; norm_num

theorem hxA0 : IsUnit (1 + ((xA (A.basis 0)).toMul : ℚ)) := by
  rw [isUnit_iff_ne_zero]; simp [xA]

/-- The point `A_0 = A_1 = 2` of `A_Λ(ℚ)` for `B₂`. -/
def aB : B.quasidualLattice →+ Additive ℚˣ :=
  (B.quasidualBasis.constr ℤ ![Additive.ofMul u2, Additive.ofMul u2]).toAddMonoidHom

theorem haB : IsUnit (((B.toSeed.aPlus 1 (Seed.integral_row hB) fun j => (aB (B.quasidualBasis j)).toMul : ℚˣ) : ℚ) +
    ((B.toSeed.aMinus 1 (Seed.integral_row hB) fun j => (aB (B.quasidualBasis j)).toMul : ℚˣ) : ℚ)) := by
  rw [isUnit_iff_ne_zero]
  simp [Seed.aPlus, Seed.aMinus, Fin.prod_univ_two, bExp, b2Int, aB, u2]; norm_num

/-- `μ_1^* X'_0 = X_0 (1 + X_1⁻¹)⁻¹` (`ε_01 = 1 > 0`); at `X = (1, 2)` it is `2/3`.
Catalogue: qt-def-cluster-x-and-a-mutation. -/
theorem xMutation_a2_0 :
    (((A.xMutation 1 hA xA hxA) ((A.mutate 1 hA).basis 0)).toMul : ℚ) = 2 / 3 := by
  simp only [xMutation, LinearMap.toAddMonoidHom_coe, Basis.constr_basis]
  simp [a2, a2Int, xA, u2]; norm_num

/-- `μ_1^* X'_1 = X_1⁻¹`; at `X = (1, 2)` it is `1/2`.
Catalogue: qt-def-cluster-x-and-a-mutation. -/
theorem xMutation_a2_1 :
    (((A.xMutation 1 hA xA hxA) ((A.mutate 1 hA).basis 1)).toMul : ℚ) = 1 / 2 := by
  simp only [xMutation, LinearMap.toAddMonoidHom_coe, Basis.constr_basis]
  simp [xA, u2]

/-- The `ε_ik < 0` branch, `μ_0^* X'_1 = X_1 (1 + X_0)^{−ε_10} = X_1 (1 + X_0)` on `A₂`
(`ε_10 = −1`); at `X = (1, 2)` it is `4` (the `ε > 0` form `X_1 (1 + X_0⁻¹)` would also give `4`
here, so the exponent sign is what is tested: `(1 + X_0)^{ε_10}` would give `1`).
Catalogue: qt-def-cluster-x-and-a-mutation. -/
theorem xMutation_a2_neg :
    (((A.xMutation 0 hA0 xA hxA0) ((A.mutate 0 hA0).basis 1)).toMul : ℚ) = 4 := by
  simp only [xMutation, LinearMap.toAddMonoidHom_coe, Basis.constr_basis]
  norm_num [a2, a2Int, xA, u2, Int.floor_neg, Int.ceil_one]

/-- The point `X_0 = 1`, `X_1 = 2` of `X_Λ(ℚ)` for `B₂`. -/
def xB : (Fin 2 → ℤ) →+ Additive ℚˣ :=
  (B.basis.constr ℤ ![Additive.ofMul 1, Additive.ofMul u2]).toAddMonoidHom

theorem hxB : IsUnit (1 + ((xB (B.basis 1)).toMul : ℚ)) := by
  rw [isUnit_iff_ne_zero]; simp [xB, u2]; norm_num

/-- On a seed that is not skew-symmetric: `μ_1^* X'_0 = X_0 (1 + X_1⁻¹)^{−ε_01}` on `B₂`,
where `ε_01 = 2` and `ε_10 = −1`; at `X = (1, 2)` it is `(3/2)⁻² = 4/9` (the transposed exponent
`ε_10` would give `2/3` or `3/2`). -/
theorem xMutation_b2_0 :
    (((B.xMutation 1 hB xB hxB) ((B.mutate 1 hB).basis 0)).toMul : ℚ) = 4 / 9 := by
  simp only [xMutation, LinearMap.toAddMonoidHom_coe, Basis.constr_basis]
  simp [b2, b2Int, xB, u2]; norm_num

/-- `A_1 μ_1^* A'_1 = A_1⁺ + A_1⁻ = 1 + A_0` on `B₂` (`ε_10 = −1`); at `A = (2, 2)` it
is `3/2` (the transposed exchange `A_0² + 1` would give `5/2`).
Catalogue: qt-def-cluster-x-and-a-mutation. -/
theorem aMutation_b2 :
    (((B.aMutation 1 hB aB haB) ((B.mutate 1 hB).quasidualBasis 1)).toMul : ℚ) = 3 / 2 := by
  simp only [aMutation, LinearMap.toAddMonoidHom_coe, Basis.constr_basis]
  simp [Seed.aPlus, Seed.aMinus, Fin.prod_univ_two, bExp, b2Int, aB, u2]; norm_num

/-- Characterisation: `μ_k^* A'_i = A_i` for `i ≠ k`, for every seed.
Catalogue: qt-def-cluster-x-and-a-mutation. -/
theorem aMutation_of_ne {I : Type*} [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ]
    {K : Type*} [CommRing K] (s : LatticeSeed I Λ) (k : I) (hk : k ∉ s.frozen)
    (a : s.quasidualLattice →+ Additive Kˣ)
    (ha : IsUnit (((s.toSeed.aPlus k (Seed.integral_row hk) fun j => (a (s.quasidualBasis j)).toMul : Kˣ) : K) +
      ((s.toSeed.aMinus k (Seed.integral_row hk) fun j => (a (s.quasidualBasis j)).toMul : Kˣ) : K)))
    (i : I) (hi : i ≠ k) :
    s.aMutation k hk a ha ((s.mutate k hk).quasidualBasis i) = a (s.quasidualBasis i) := by
  simp [aMutation, hi]

/-- Test (the degenerate case of the definition): if `ε_kj = 0` for all `j`, then `A_k^± = 1` and
`A_k · μ_k^* A'_k = 2`, for every seed.
Catalogue: qt-def-cluster-x-and-a-mutation. -/
theorem aMutation_exchange_of_ε_eq_zero {I : Type*} [Fintype I] [DecidableEq I] {Λ : Type}
    [AddCommGroup Λ] {K : Type*} [CommRing K] (s : LatticeSeed I Λ) (k : I) (hk : k ∉ s.frozen)
    (h0 : ∀ j, s.toSeed.ε k j = 0) (a : s.quasidualLattice →+ Additive Kˣ)
    (ha : IsUnit (((s.toSeed.aPlus k (Seed.integral_row hk) fun j => (a (s.quasidualBasis j)).toMul : Kˣ) : K) +
      ((s.toSeed.aMinus k (Seed.integral_row hk) fun j => (a (s.quasidualBasis j)).toMul : Kˣ) : K))) :
    ((a (s.quasidualBasis k)).toMul : K) *
      ((s.aMutation k hk a ha ((s.mutate k hk).quasidualBasis k)).toMul : K) = 2 := by
  simp only [aMutation, LinearMap.toAddMonoidHom_coe, Basis.constr_basis, if_pos, toMul_ofMul,
    Units.val_mul, IsUnit.unit_spec, Units.mul_inv_cancel_left]
  simp [Seed.aPlus, Seed.aMinus, exchangeExponent_eq_zero s k hk _ (h0 _)]
  norm_num

/-- Characterisation (FG Prop. 2.3, X side): `μ♯_k^* X_i = X_i (1 + X_k)^{−ε_ik}` in the
coordinates of `i` alone, for every seed (so `X_k ↦ X_k`).
Catalogue: qt-def-decomposition-of-the-mutation-map-via-tautological-isomorphi. -/
theorem xMutationSharp_basis {I : Type*} [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ]
    {K : Type*} [CommRing K] (s : LatticeSeed I Λ) (k : I) (hk : k ∉ s.frozen)
    (x : Λ →+ Additive Kˣ) (hx : IsUnit (1 + ((x (s.basis k)).toMul : K))) (i : I) :
    (s.xMutationSharp k hk x hx (s.basis i)).toMul =
      (x (s.basis i)).toMul * hx.unit ^ (-⌊s.toSeed.ε i k⌋) := by
  rw [xMutationSharp]
  by_cases hi : i = k
  · subst hi
    have he : s.basis i = -(s.mutate i hk).basis i := by rw [mutate_basis, if_pos rfl, neg_neg]
    rw [show s.xMutation i hk x hx (s.basis i) = s.xMutation i hk x hx (-(s.mutate i hk).basis i)
      from congrArg _ he, map_neg, toMul_neg, xMutation_mutate_basis, if_pos rfl, ε_self]
    simp
  · have he : s.basis i = (s.mutate k hk).basis i +
        max ⌊s.toSeed.ε i k⌋ 0 • (s.mutate k hk).basis k := by
      rw [mutate_basis, mutate_basis, if_neg hi, if_pos rfl, smul_neg, add_neg_cancel_right]
    rw [show s.xMutation k hk x hx (s.basis i) = s.xMutation k hk x hx (_ + _) from congrArg _ he,
      map_add, map_zsmul, toMul_add, toMul_zsmul, xMutation_mutate_basis,
      xMutation_mutate_basis, if_neg hi, if_pos rfl, inv_zpow', mul_right_comm,
      mul_assoc ((x (s.basis i)).toMul), ← zpow_add, add_neg_cancel, zpow_zero, mul_one]

/-- Characterisation (FG Prop. 2.3, A side): `μ♯_k^* A_i = A_i` for `i ≠ k`, for every seed.
Catalogue: qt-def-decomposition-of-the-mutation-map-via-tautological-isomorphi. -/
theorem aMutationSharp_of_ne {I : Type*} [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ]
    {K : Type*} [CommRing K] (s : LatticeSeed I Λ) (k : I) (hk : k ∉ s.frozen)
    (a : s.quasidualLattice →+ Additive Kˣ)
    (ha : IsUnit (((s.toSeed.aPlus k (Seed.integral_row hk) fun j => (a (s.quasidualBasis j)).toMul : Kˣ) : K) +
      ((s.toSeed.aMinus k (Seed.integral_row hk) fun j => (a (s.quasidualBasis j)).toMul : Kˣ) : K)))
    (i : I) (hi : i ≠ k) :
    s.aMutationSharp k hk a ha (s.quasidualBasis i) = a (s.quasidualBasis i) := by
  have hx : ((s.quasidualBasis i : s.quasidualLattice) : Λ →ₗ[ℤ] ℚ) =
      (s.mutate k hk).quasidualBasis i := by
    rw [quasidualBasis_coe, quasidualBasis_coe, mutate_quasidual_of_ne s k hk i hi]
  have hm : ((s.quasidualBasis i : s.quasidualLattice) : Λ →ₗ[ℤ] ℚ) ∈
      (s.mutate k hk).quasidualLattice := by
    rw [hx]; exact Submodule.coe_mem _
  rw [aMutationSharp, aMutationPrime_symm_apply _ _ _ _ _ hm,
    show (⟨_, hm⟩ : (s.mutate k hk).quasidualLattice) = _ from Subtype.ext hx,
    aMutation_of_ne s k hk a ha i hi]

/-- Characterisation (the coordinate formula of the tautological `μ'_k`): `μ'_k^* A'_i = A_i`
(`i ≠ k`), for every seed, since `f'_i = f_i`.
Catalogue: qt-def-decomposition-of-the-mutation-map-via-tautological-isomorphi. -/
theorem aMutationPrime_of_ne {I : Type*} [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ]
    {K : Type*} [CommRing K] (s : LatticeSeed I Λ) (k : I) (hk : k ∉ s.frozen)
    (a : s.quasidualLattice →+ Additive Kˣ) (i : I) (hi : i ≠ k) :
    s.aMutationPrime k hk a ((s.mutate k hk).quasidualBasis i) = a (s.quasidualBasis i) := by
  have hx : (((s.mutate k hk).quasidualBasis i : (s.mutate k hk).quasidualLattice) :
      Λ →ₗ[ℤ] ℚ) = s.quasidualBasis i := by
    rw [quasidualBasis_coe, quasidualBasis_coe, mutate_quasidual_of_ne s k hk i hi]
  have hm : (((s.mutate k hk).quasidualBasis i : (s.mutate k hk).quasidualLattice) :
      Λ →ₗ[ℤ] ℚ) ∈ s.quasidualLattice := by
    rw [hx]; exact Submodule.coe_mem _
  rw [aMutationPrime_apply _ _ _ _ _ hm,
    show (⟨_, hm⟩ : s.quasidualLattice) = _ from Subtype.ext hx]

/-- Characterisation (the coordinate formula of the tautological `μ'_k`):
`μ'_k^* A'_k = A_k⁻ / A_k`, for every seed, since `f'_k = −f_k + ∑_j [−ε_kj]₊ f_j`.
Catalogue: qt-def-decomposition-of-the-mutation-map-via-tautological-isomorphi. -/
theorem aMutationPrime_self {I : Type*} [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ]
    {K : Type*} [CommRing K] (s : LatticeSeed I Λ) (k : I) (hk : k ∉ s.frozen)
    (a : s.quasidualLattice →+ Additive Kˣ) :
    (s.aMutationPrime k hk a ((s.mutate k hk).quasidualBasis k)).toMul =
      (a (s.quasidualBasis k)).toMul⁻¹ *
        s.toSeed.aMinus k (Seed.integral_row hk) fun j => (a (s.quasidualBasis j)).toMul := by
  have hx : (((s.mutate k hk).quasidualBasis k : Λ →ₗ[ℤ] ℚ)) =
      ((-s.quasidualBasis k + ∑ j, (-s.toSeed.exchangeExponent k (Seed.integral_row hk) j).toNat •
        s.quasidualBasis j : s.quasidualLattice) : Λ →ₗ[ℤ] ℚ) := by
    simp [quasidualBasis_coe, mutate_quasidual_self s k hk]
  have hm : (((s.mutate k hk).quasidualBasis k : Λ →ₗ[ℤ] ℚ)) ∈ s.quasidualLattice := by
    rw [hx]; exact Submodule.coe_mem _
  rw [aMutationPrime_apply _ _ _ _ _ hm, show (⟨_, hm⟩ : s.quasidualLattice) = _ from
    Subtype.ext hx]
  simp [Seed.aMinus]

/-- Characterisation: `μ_k = μ'_k ∘ μ♯_k` on `A`, for every seed.
Catalogue: qt-def-decomposition-of-the-mutation-map-via-tautological-isomorphi. -/
theorem aMutation_eq_prime_comp_sharp {I : Type*} [Fintype I] [DecidableEq I] {Λ : Type}
    [AddCommGroup Λ] {K : Type*} [CommRing K] (s : LatticeSeed I Λ) (k : I) (hk : k ∉ s.frozen)
    (a : s.quasidualLattice →+ Additive Kˣ)
    (ha : IsUnit (((s.toSeed.aPlus k (Seed.integral_row hk) fun j => (a (s.quasidualBasis j)).toMul : Kˣ) : K) +
      ((s.toSeed.aMinus k (Seed.integral_row hk) fun j => (a (s.quasidualBasis j)).toMul : Kˣ) : K))) :
    s.aMutationPrime k hk (s.aMutationSharp k hk a ha) = s.aMutation k hk a ha :=
  (s.aMutationPrime k hk).apply_symm_apply _

/-- Characterisation: `μ_k = μ'_k ∘ μ♯_k` on `X`, for every seed, `μ'_k` being the identity of
`X_Λ` (checked on the mutated basis, where `μ'_k` does not respect the cluster coordinates).
Catalogue: qt-def-decomposition-of-the-mutation-map-via-tautological-isomorphi. -/
theorem xMutation_eq_prime_comp_sharp {I : Type*} [Fintype I] [DecidableEq I] {Λ : Type}
    [AddCommGroup Λ] {K : Type*} [CommRing K] (s : LatticeSeed I Λ) (k : I) (hk : k ∉ s.frozen)
    (x : Λ →+ Additive Kˣ) (hx : IsUnit (1 + ((x (s.basis k)).toMul : K))) (i : I) :
    s.xMutationSharp k hk x hx ((s.mutate k hk).basis i) =
      s.xMutation k hk x hx ((s.mutate k hk).basis i) :=
  rfl

/-- Characterisation (FG Prop. 2.3, A side): `μ♯_k^* A_k = A_k A_k⁻ (A_k⁺ + A_k⁻)⁻¹
= A_k (1 + A_k⁺/A_k⁻)⁻¹`, for every seed.
Catalogue: qt-def-decomposition-of-the-mutation-map-via-tautological-isomorphi. -/
theorem aMutationSharp_self {I : Type*} [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ]
    {K : Type*} [CommRing K] (s : LatticeSeed I Λ) (k : I) (hk : k ∉ s.frozen)
    (a : s.quasidualLattice →+ Additive Kˣ)
    (ha : IsUnit (((s.toSeed.aPlus k (Seed.integral_row hk) fun j => (a (s.quasidualBasis j)).toMul : Kˣ) : K) +
      ((s.toSeed.aMinus k (Seed.integral_row hk) fun j => (a (s.quasidualBasis j)).toMul : Kˣ) : K))) :
    (s.aMutationSharp k hk a ha (s.quasidualBasis k)).toMul = (a (s.quasidualBasis k)).toMul *
      (s.toSeed.aMinus k (Seed.integral_row hk) fun j => (a (s.quasidualBasis j)).toMul) * ha.unit⁻¹ := by
  have h := congrArg (fun b => (b ((s.mutate k hk).quasidualBasis k)).toMul)
    (aMutation_eq_prime_comp_sharp s k hk a ha)
  simp only [aMutationPrime_self] at h
  rw [aMinus_congr s k hk _ (fun j => (a (s.quasidualBasis j)).toMul)
    (fun j hj => by rw [aMutationSharp_of_ne s k hk a ha j hj])] at h
  simp only [aMutation, LinearMap.toAddMonoidHom_coe, Basis.constr_basis, if_pos,
    toMul_ofMul] at h
  rw [← inv_inv (s.aMutationSharp k hk a ha (s.quasidualBasis k)).toMul,
    eq_mul_inv_of_mul_eq h]
  simp only [mul_inv_rev, inv_inv]
  ac_rfl

/-- Test (degenerate case): if `ε_kj = 0` for all `j`, then `μ♯_k^* A_k = A_k / 2`, for every
seed.
Catalogue: qt-def-decomposition-of-the-mutation-map-via-tautological-isomorphi. -/
theorem aMutationSharp_of_ε_eq_zero {I : Type*} [Fintype I] [DecidableEq I] {Λ : Type}
    [AddCommGroup Λ] {K : Type*} [CommRing K] (s : LatticeSeed I Λ) (k : I) (hk : k ∉ s.frozen)
    (h0 : ∀ j, s.toSeed.ε k j = 0) (a : s.quasidualLattice →+ Additive Kˣ)
    (ha : IsUnit (((s.toSeed.aPlus k (Seed.integral_row hk) fun j => (a (s.quasidualBasis j)).toMul : Kˣ) : K) +
      ((s.toSeed.aMinus k (Seed.integral_row hk) fun j => (a (s.quasidualBasis j)).toMul : Kˣ) : K))) :
    2 * ((s.aMutationSharp k hk a ha (s.quasidualBasis k)).toMul : K) =
      (a (s.quasidualBasis k)).toMul := by
  have h1 : (s.toSeed.aMinus k (Seed.integral_row hk) fun j => (a (s.quasidualBasis j)).toMul) = 1 := by
    simp [Seed.aMinus, exchangeExponent_eq_zero s k hk _ (h0 _)]
  have h2 : ((ha.unit : Kˣ) : K) = 2 := by
    rw [IsUnit.unit_spec, h1]
    simp [Seed.aPlus, exchangeExponent_eq_zero s k hk _ (h0 _)]
    norm_num
  rw [aMutationSharp_self, Units.val_mul, Units.val_mul]
  generalize ha.unit = u at h2 ⊢
  rw [h1, Units.val_one, mul_one, ← h2, mul_comm, mul_assoc, Units.inv_mul, mul_one]

/-- `μ♯_1^* X_0 = X_0 (1 + X_1)^{−ε_01} = X_0 (1 + X_1)⁻¹` on `A₂`; at `X = (1, 2)` it is
`1/3` (reading `μ_1` in the coordinates of `μ_1(i)`, `μ_1^* X'_0 = 2/3`, would be wrong).
Catalogue: qt-def-decomposition-of-the-mutation-map-via-tautological-isomorphi. -/
theorem xMutationSharp_a2 :
    (((A.xMutationSharp 1 hA xA hxA) (A.basis 0)).toMul : ℚ) = 1 / 3 := by
  rw [xMutationSharp_basis]
  simp [a2, a2Int, xA, u2]; norm_num

/-- `μ♯_1^* A_1 = A_1 A_1⁻ (A_1⁺ + A_1⁻)⁻¹ = A_1 A_0 (1 + A_0)⁻¹` on `B₂`; at `A = (2, 2)`
it is `4/3` (the coordinate-respecting reading `μ_1^* A'_1 = 3/2` would be wrong).
Catalogue: qt-def-decomposition-of-the-mutation-map-via-tautological-isomorphi. -/
theorem aMutationSharp_b2 :
    (((B.aMutationSharp 1 hB aB haB) (B.quasidualBasis 1)).toMul : ℚ) = 4 / 3 := by
  rw [aMutationSharp_self, Units.val_mul, Units.val_mul, Units.val_inv_eq_inv_val,
    IsUnit.unit_spec]
  simp [Seed.aPlus, Seed.aMinus, Fin.prod_univ_two, bExp, b2Int, aB, u2]; norm_num

/-- Characterisation: `μ_k = μ'_k ∘ μ♯_k` on `A` at `A'_1`, at `A = (2, 2)` on `B₂`.
Catalogue: qt-def-decomposition-of-the-mutation-map-via-tautological-isomorphi. -/
theorem aMutation_decomp_b2 :
    (((B.aMutationPrime 1 hB (B.aMutationSharp 1 hB aB haB))
      ((B.mutate 1 hB).quasidualBasis 1)).toMul : ℚ) = 3 / 2 := by
  rw [aMutation_eq_prime_comp_sharp, aMutation_b2]

/-- The tautological `μ'_1` reads `A'_1 ↦ A_1⁻ / A_1 = A_0 / A_1`; at `A = (2, 2)` it is `1`
(the coordinate-respecting `A'_1 ↦ A_1` would give `2`).
Catalogue: qt-def-decomposition-of-the-mutation-map-via-tautological-isomorphi. -/
theorem aMutationPrime_b2 :
    (((B.aMutationPrime 1 hB aB) ((B.mutate 1 hB).quasidualBasis 1)).toMul : ℚ) = 1 := by
  rw [aMutationPrime_self]
  simp [Seed.aMinus, Fin.prod_univ_two, bExp, b2Int, aB, u2]

/-- Characterisation: agreement with `ClusterAlgebra.Feed.mutateXSharp` (FG quantum dilogarithm
(41)) for a seed (e.g. one with `I₀ = ∅`) and a feed with the same `ε`, at a point with
coordinates in a field.
Catalogue: qt-def-decomposition-of-the-mutation-map-via-tautological-isomorphi. -/
theorem xMutationSharp_eq_feed {I : Type} [Fintype I] [DecidableEq I] {Λ : Type}
    [AddCommGroup Λ] {K : Type*} [Field K] (s : LatticeSeed I Λ) (k : I) (hk : k ∉ s.frozen)
    (f : ClusterAlgebra.Feed I) (hε : ∀ i j, (f.ε i j : ℚ) = s.toSeed.ε i j)
    (x : Λ →+ Additive Kˣ) (hx : IsUnit (1 + ((x (s.basis k)).toMul : K))) (i : I) :
    ((s.xMutationSharp k hk x hx (s.basis i)).toMul : K) =
      f.mutateXSharp k (fun j => ((x (s.basis j)).toMul : K)) i := by
  rw [xMutationSharp_basis, Units.val_mul, Units.val_zpow_eq_zpow_val, IsUnit.unit_spec, ← hε,
    Int.floor_intCast]
  rfl

/-- Characterisation: agreement with `ClusterAlgebra.Feed.mutateASharp` (FG quantum dilogarithm
(43)) for a seed (e.g. one with `I₀ = ∅`) and a feed with the same `ε`, at a point with
coordinates in a field.
Catalogue: qt-def-decomposition-of-the-mutation-map-via-tautological-isomorphi. -/
theorem aMutationSharp_eq_feed {I : Type} [Fintype I] [DecidableEq I] {Λ : Type}
    [AddCommGroup Λ] {K : Type*} [Field K] (s : LatticeSeed I Λ) (k : I) (hk : k ∉ s.frozen)
    (f : ClusterAlgebra.Feed I) (hε : ∀ i j, (f.ε i j : ℚ) = s.toSeed.ε i j)
    (a : s.quasidualLattice →+ Additive Kˣ)
    (ha : IsUnit (((s.toSeed.aPlus k (Seed.integral_row hk) fun j => (a (s.quasidualBasis j)).toMul : Kˣ) : K) +
      ((s.toSeed.aMinus k (Seed.integral_row hk) fun j => (a (s.quasidualBasis j)).toMul : Kˣ) : K))) (i : I) :
    ((s.aMutationSharp k hk a ha (s.quasidualBasis i)).toMul : K) =
      f.mutateASharp k (fun j => ((a (s.quasidualBasis j)).toMul : K)) i := by
  have he (j : I) : s.toSeed.exchangeExponent k (Seed.integral_row hk) j = f.ε k j := by
    have := s.toSeed.exchangeExponent_cast k (Seed.integral_row hk) j
    rw [← hε] at this
    exact_mod_cast this
  by_cases hi : i = k
  · subst hi
    have hP : (((s.toSeed.aPlus i (Seed.integral_row hk) fun j => (a (s.quasidualBasis j)).toMul : Kˣ)) : K) =
        f.monomialPlus i (fun j => ((a (s.quasidualBasis j)).toMul : K)) := by
      simp [Seed.aPlus, ClusterAlgebra.Feed.monomialPlus, he]
    have hM : (((s.toSeed.aMinus i (Seed.integral_row hk) fun j => (a (s.quasidualBasis j)).toMul : Kˣ)) : K) =
        f.monomialMinus i (fun j => ((a (s.quasidualBasis j)).toMul : K)) := by
      simp [Seed.aMinus, ClusterAlgebra.Feed.monomialMinus, he]
    have hM0 : f.monomialMinus i (fun j => ((a (s.quasidualBasis j)).toMul : K)) ≠ 0 := by
      rw [← hM]; exact Units.ne_zero _
    rw [aMutationSharp_self, ClusterAlgebra.Feed.mutateASharp, Function.update_self,
      Units.val_mul, Units.val_mul, Units.val_inv_eq_inv_val, IsUnit.unit_spec, hP, hM]
    rw [one_add_div hM0, inv_div, add_comm _ (f.monomialPlus _ _)]
    ring
  · rw [aMutationSharp_of_ne s k hk a ha i hi, ClusterAlgebra.Feed.mutateASharp,
      Function.update_of_ne hi]

/-- Test (the degenerate case): if `ε_kj = 0` for all `j`, then `μ_k^* X'_k = X_k⁻¹` and
`μ_k^* X'_i = X_i` (`i ≠ k`), for every seed, as (10.2) gives; (13).
Catalogue: qt-def-cluster-x-and-a-mutation. -/
theorem xMutation_mutate_basis_of_ε_eq_zero {I : Type*} [Fintype I] [DecidableEq I] {Λ : Type}
    [AddCommGroup Λ] {K : Type*} [CommRing K] (s : LatticeSeed I Λ) (k : I) (hk : k ∉ s.frozen)
    (h0 : ∀ j, s.toSeed.ε k j = 0) (x : Λ →+ Additive Kˣ)
    (hx : IsUnit (1 + ((x (s.basis k)).toMul : K))) (i : I) :
    (s.xMutation k hk x hx ((s.mutate k hk).basis i)).toMul =
      if i = k then (x (s.basis k)).toMul⁻¹ else (x (s.basis i)).toMul := by
  have hd : (s.toSeed.d k : ℚ) ≠ 0 := by exact_mod_cast (s.toSeed.d_pos k).ne'
  have hik : s.toSeed.ε i k = 0 := by
    have h := s.toSeed.skew i k
    rw [h0 i, zero_div, neg_zero, div_eq_zero_iff] at h
    exact h.resolve_right hd
  rw [xMutation_mutate_basis]
  simp only [hik, Int.floor_zero, max_self, neg_zero, zpow_zero, mul_one]

/-- Characterisation: the sublattice `Λ°` spanned by the quasidual basis is not changed by a
mutation of the basis, for every seed. -/
theorem quasidualLattice_mutate_eq {I : Type*} [Fintype I] [DecidableEq I] {Λ : Type}
    [AddCommGroup Λ] (s : LatticeSeed I Λ) (k : I) (hk : k ∉ s.frozen) :
    (s.mutate k hk).quasidualLattice = s.quasidualLattice :=
  s.quasidualLattice_mutate k hk

/-- Characterisation: in the coordinates of the seed `i` itself the mutation reads
`X_i ↦ X_i (1 + X_k)^{−ε_ik}`, for every seed; in particular `X_k ↦ X_k`, since `ε_kk = 0`. -/
theorem xMutation_basis {I : Type*} [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ]
    {K : Type*} [CommRing K] (s : LatticeSeed I Λ) (k : I) (hk : k ∉ s.frozen)
    (x : Λ →+ Additive Kˣ) (hx : IsUnit (1 + ((x (s.basis k)).toMul : K))) (i : I) :
    (s.xMutation k hk x hx (s.basis i)).toMul =
      (x (s.basis i)).toMul * hx.unit ^ (-⌊s.toSeed.ε i k⌋) :=
  xMutationSharp_basis s k hk x hx i

/-- Characterisation: the exchange relation `A_k · μ_k^* A'_k = A_k⁺ + A_k⁻`, for every seed. -/
theorem aMutation_exchange {I : Type*} [Fintype I] [DecidableEq I] {Λ : Type}
    [AddCommGroup Λ] {K : Type*} [CommRing K] (s : LatticeSeed I Λ) (k : I) (hk : k ∉ s.frozen)
    (a : s.quasidualLattice →+ Additive Kˣ)
    (ha : IsUnit (((s.toSeed.aPlus k (Seed.integral_row hk) fun j => (a (s.quasidualBasis j)).toMul : Kˣ) : K) +
      ((s.toSeed.aMinus k (Seed.integral_row hk) fun j => (a (s.quasidualBasis j)).toMul : Kˣ) : K))) :
    ((a (s.quasidualBasis k)).toMul : K) *
      ((s.aMutation k hk a ha ((s.mutate k hk).quasidualBasis k)).toMul : K) =
      ((s.toSeed.aPlus k (Seed.integral_row hk) fun j => (a (s.quasidualBasis j)).toMul : Kˣ) : K) +
        ((s.toSeed.aMinus k (Seed.integral_row hk) fun j => (a (s.quasidualBasis j)).toMul : Kˣ) : K) := by
  simp only [aMutation, LinearMap.toAddMonoidHom_coe, Basis.constr_basis, if_pos, toMul_ofMul,
    Units.val_mul, IsUnit.unit_spec, Units.mul_inv_cancel_left]

end ClusterEnsemble.MutationSanity
