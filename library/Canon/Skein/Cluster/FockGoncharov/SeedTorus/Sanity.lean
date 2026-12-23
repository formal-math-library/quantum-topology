import Canon.Skein.Cluster.FockGoncharov.SeedTorus
import Canon.Skein.Cluster.FockGoncharov.MutationIso.Sanity
import Canon.Skein.Cluster.FockGoncharov.Seed.Sanity

/-!
# Tests for the seed tori

The seed `X`-torus has dimension the number of basis vectors, frozen or not, and its cluster
coordinates `X_i` are the characters of the basis vectors `e_i`: every character is a monomial in
them in one way, its points are given by their values, and a mutation in direction `k` replaces
`X_k` by the character `X_k⁻¹`. The characters of the seed `A`-torus are the functionals with
values in `d_j⁻¹ ℤ` on the basis, and the cluster coordinate `A_i` is the character `d_i⁻¹ e_i^*`.
The mutation maps pull these coordinates back as the exchange formulas say.
-/

noncomputable section

open AlgebraicGeometry Module

namespace ClusterEnsemble.SeedTorusSanity

open LatticeSeed

variable {I : Type} [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ]

/-- The lattice seed of `B₂`. -/
abbrev B : LatticeSeed (Fin 2) (Fin 2 → ℤ) := Sanity.b2.toLatticeSeed

omit [DecidableEq I] in
/-- The seed `X`-torus has dimension the number of basis vectors of the seed. -/
theorem finrank_xPositive (s : LatticeSeed I Λ) :
    Module.finrank ℤ s.xPositive.Λ = Fintype.card I :=
  Module.finrank_eq_card_basis s.basis

/-- The seed `A`-torus has dimension the number of basis vectors of the seed. -/
theorem finrank_aPositive (s : LatticeSeed I Λ) :
    Module.finrank ℤ s.aPositive.Λ = Fintype.card I :=
  Module.finrank_eq_card_basis s.quasidualBasis

/-- The characters of the seed `A`-torus are the functionals `φ` on the lattice of the seed with
`φ(e_j) ∈ d_j⁻¹ ℤ` for every `j`. -/
theorem exists_aPositive_iff (s : LatticeSeed I Λ) (φ : Λ →ₗ[ℤ] ℚ) :
    (∃ a : s.aPositive.Λ, Subtype.val a = φ) ↔ ∀ j, ∃ n : ℤ, φ (s.basis j) = n / s.d j := by
  rw [← Sanity.mem_quasidualLattice_iff]
  exact ⟨fun ⟨a, h⟩ => h ▸ a.2, fun h => ⟨⟨φ, h⟩, rfl⟩⟩

/-- For every `i` the seed `A`-torus has a character with the value `d_i⁻¹` on `e_i`, the cluster
coordinate `A_i`. -/
theorem exists_aPositive_apply_basis (s : LatticeSeed I Λ) (i : I) :
    ∃ a : s.aPositive.Λ, Subtype.val a (s.basis i) = (s.d i : ℚ)⁻¹ :=
  ⟨s.quasidualBasis i, by rw [Sanity.quasidualBasis_apply, Sanity.quasidual_basis, if_pos rfl]⟩

/-- For `B₂` (`d = (1, 2)`) the seed `A`-torus has a character with the value `½` on `e₁`: its
character lattice is not the dual of the lattice of the seed, the character lattice of the dual
torus of the seed `X`-torus. -/
theorem exists_aPositive_b2 :
    ∃ a : B.aPositive.Λ, Subtype.val a (B.basis 1) = 1 / 2 :=
  ⟨B.quasidualBasis 1, Sanity.quasidualBasis_b2.1⟩

/-- The seed tori of `B₂` have dimension two. -/
theorem finrank_b2 :
    Module.finrank ℤ B.xPositive.Λ = 2 ∧ Module.finrank ℤ B.aPositive.Λ = 2 :=
  ⟨(finrank_xPositive B).trans (Fintype.card_fin 2),
    (finrank_aPositive B).trans (Fintype.card_fin 2)⟩


/-- The character of a lattice vector on the seed `X`-torus, as a rational function. -/
def xChar (s : LatticeSeed I Λ) (v : Λ) : (torusScheme ℚ s.xPositive.Λ).functionField :=
  (s.xPositive.character v).1

/-- The character of a vector of the quasidual lattice on the seed `A`-torus, as a rational
function. -/
def aChar (s : LatticeSeed I Λ) (w : s.quasidualLattice) :
    (torusScheme ℚ s.aPositive.Λ).functionField :=
  (s.aPositive.character w).1

omit [DecidableEq I] in
/-- The sum of two lattice vectors gives the product of the characters, and `0` gives `1`. -/
theorem xChar_add_and_zero (s : LatticeSeed I Λ) (v w : Λ) :
    xChar s (v + w) = xChar s v * xChar s w ∧ xChar s 0 = 1 := by
  constructor
  · show algebraMap (AddMonoidAlgebra ℚ s.xPositive.Λ) _ _ = _
    rw [← one_mul (1 : ℚ)]
    erw [← AddMonoidAlgebra.single_mul_single, map_mul]
    rfl
  · show algebraMap (AddMonoidAlgebra ℚ s.xPositive.Λ) _ _ = _
    erw [← AddMonoidAlgebra.one_def, map_one]

omit [DecidableEq I] in
/-- Distinct lattice vectors give distinct characters of the seed `X`-torus. -/
theorem xChar_injective (s : LatticeSeed I Λ) : Function.Injective (xChar s) := fun _ _ h =>
  (AddMonoidAlgebra.single_left_inj (one_ne_zero (α := ℚ))).1
    (IsFractionRing.injective (AddMonoidAlgebra ℚ s.xPositive.Λ)
      (torusScheme ℚ s.xPositive.Λ).functionField h)

omit [DecidableEq I] in
/-- The character of a multiple of a vector is a power. -/
theorem xChar_zsmul (s : LatticeSeed I Λ) (n : ℤ) (v : Λ) :
    xChar s (n • v) = xChar s v ^ n := by
  have h0 : ∀ w, xChar s w ≠ 0 := fun w h => by
    have e := (xChar_add_and_zero s w (-w)).1
    rw [add_neg_cancel, (xChar_add_and_zero s w w).2, h, zero_mul] at e
    exact one_ne_zero e
  induction n with
  | zero => rw [zero_smul, zpow_zero, (xChar_add_and_zero s v v).2]
  | succ n ih => rw [add_smul, one_smul, (xChar_add_and_zero s _ _).1, ih, zpow_add_one₀ (h0 v)]
  | pred n ih =>
    have e := (xChar_add_and_zero s ((-(n : ℤ) - 1) • v) v).1
    rw [show (-(n : ℤ) - 1) • v + v = (-(n : ℤ)) • v by rw [sub_smul, one_smul, sub_add_cancel],
      ih] at e
    rw [zpow_sub_one₀ (h0 v), e, mul_inv_cancel_right₀ (h0 v)]

omit [DecidableEq I] in
/-- The cluster coordinates `X_i = X^{e_i}` are coordinates of the seed `X`-torus: the character
of `v` is the monomial in them whose exponents are the coordinates of `v`, and no other. -/
theorem xChar_eq_prod_iff (s : LatticeSeed I Λ) (v : Λ) (n : I → ℤ) :
    xChar s v = ∏ i, xChar s (s.basis i) ^ n i ↔ ∀ i, s.basis.repr v i = n i := by
  classical
  have key : ∏ i, xChar s (s.basis i) ^ n i = xChar s (∑ i, n i • s.basis i) := by
    induction (Finset.univ : Finset I) using Finset.induction_on with
    | empty => rw [Finset.prod_empty, Finset.sum_empty, (xChar_add_and_zero s v v).2]
    | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, (xChar_add_and_zero s _ _).1,
        xChar_zsmul]
  rw [key, (xChar_injective s).eq_iff]
  refine ⟨fun h i => ?_, fun h => ?_⟩
  · rw [h]
    exact congrFun (s.basis.repr_sum_self n) i
  · conv_lhs => rw [← s.basis.sum_repr v]
    exact Finset.sum_congr rfl fun i _ => by rw [h i]

omit [DecidableEq I] in
/-- A point of the seed `X`-torus, `Hom(Λ, Kˣ)`, is given by arbitrary values of the coordinates
`X_i` in one way. -/
theorem existsUnique_xPoint (s : LatticeSeed I Λ) {K : Type*} [Field K] (x : I → Kˣ) :
    ∃! p : s.xPositive.Λ →+ Additive Kˣ, ∀ i, p (s.basis i) = Additive.ofMul (x i) :=
  ⟨(s.basis.constr ℤ fun i => Additive.ofMul (x i)).toAddMonoidHom,
    fun i => s.basis.constr_basis ℤ _ i,
    fun p hp => by
      have e : p.toIntLinearMap = s.basis.constr ℤ fun i => Additive.ofMul (x i) :=
        s.basis.ext fun i => (hp i).trans (s.basis.constr_basis ℤ _ i).symm
      exact AddMonoidHom.ext fun v => LinearMap.congr_fun e v⟩

/-- The seed mutated at `k` has the same lattice, and its coordinate `X'_k` is the character
`X_k⁻¹` of the seed `X`-torus. -/
theorem xChar_mutate_self (s : LatticeSeed I Λ) (k : I) (hk : k ∉ s.frozen) :
    xChar s ((s.mutate k hk).basis k) = (xChar s (s.basis k))⁻¹ := by
  rw [show (s.mutate k hk).basis k = s.mutationAut k (s.basis k) from Basis.map_apply _ _ _,
    mutationAut_basis, if_pos rfl, show -s.basis k = (-1 : ℤ) • s.basis k by simp, xChar_zsmul,
    zpow_neg_one]

omit [DecidableEq I] in
/-- In the degenerate case of a seed with no indices every character of the seed `X`-torus is
`1`: the torus is a point. -/
theorem xChar_eq_one_of_isEmpty [IsEmpty I] (s : LatticeSeed I Λ) (v : Λ) : xChar s v = 1 := by
  simpa using (xChar_eq_prod_iff s v 0).2 fun i => isEmptyElim i

/-- On `B₂` the character of `2 e₀ - e₁` is `X₀² X₁⁻¹`, which is none of `X₀`, `X₁` and `1`. -/
theorem xChar_b2 :
    xChar B ![2, -1] = xChar B (B.basis 0) ^ (2 : ℤ) * (xChar B (B.basis 1))⁻¹ ∧
      xChar B ![2, -1] ≠ xChar B (B.basis 0) ∧ xChar B ![2, -1] ≠ xChar B (B.basis 1) ∧
      xChar B ![2, -1] ≠ 1 := by
  have hb : ∀ i, B.basis i = Pi.single i 1 := fun i => Pi.basisFun_apply ℤ (Fin 2) i
  refine ⟨?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [← xChar_zsmul, ← zpow_neg_one, ← xChar_zsmul, ← (xChar_add_and_zero B _ _).1, hb, hb]
    congr 1
    ext i
    fin_cases i <;> simp
  · simpa [hb] using congrFun (xChar_injective B h) 1
  · simpa [hb] using congrFun (xChar_injective B h) 0
  · simpa using congrFun (xChar_injective B (h.trans (xChar_add_and_zero B 0 0).2.symm)) 1

/-- The cluster coordinate `A_i` is the character of `d_i⁻¹ e_i^*`: its value on `e_i` is
`1/d_i` and on the other basis vectors `0`. -/
theorem aPositive_coordinate_apply (s : LatticeSeed I Λ) (i j : I) :
    Subtype.val (show s.aPositive.Λ from s.quasidualBasis i) (s.basis j) =
      if j = i then (s.d i : ℚ)⁻¹ else 0 := by
  show (s.quasidualBasis i).1 (s.basis j) = _
  rw [show (s.quasidualBasis i).1 = s.quasidual i from
    congrArg Subtype.val (Basis.span_apply _ i)]
  simp [quasidual, Finsupp.single_apply]

/-- Distinct vectors of the quasidual lattice give distinct characters of the seed `A`-torus. -/
theorem aChar_injective (s : LatticeSeed I Λ) : Function.Injective (aChar s) := fun _ _ h =>
  (AddMonoidAlgebra.single_left_inj (one_ne_zero (α := ℚ))).1
    (IsFractionRing.injective (AddMonoidAlgebra ℚ s.aPositive.Λ)
      (torusScheme ℚ s.aPositive.Λ).functionField h)

/-- On `B₂` (`d = (1, 2)`) the scaling is `d_i⁻¹` and neither `1` nor `d_i`: twice the exponent
of `A₁` takes the value `1` on `e₁`, and no character takes the value `¼` there or `½` on
`e₀`. -/
theorem aPositive_b2_bounds :
    Subtype.val ((2 : ℤ) • (show B.aPositive.Λ from B.quasidualBasis 1)) (B.basis 1) = 1 ∧
      (¬ ∃ a : B.aPositive.Λ, Subtype.val a (B.basis 1) = 1 / 4) ∧
      ¬ ∃ a : B.aPositive.Λ, Subtype.val a (B.basis 0) = 1 / 2 := by
  refine ⟨?_, ?_, ?_⟩
  · show ((2 : ℤ) • (B.quasidualBasis 1).1) (B.basis 1) = 1
    rw [LinearMap.smul_apply, Sanity.quasidualBasis_b2.1]
    norm_num
  · rintro ⟨a, ha⟩
    obtain ⟨n, hn⟩ := (Sanity.mem_quasidualLattice_iff B a.1).1 a.2 1
    have h : (2 * n : ℤ) = 1 := by
      have e := hn.symm.trans ha
      norm_num [Seed.toLatticeSeed, Sanity.b2] at e
      exact_mod_cast (by linarith : (2 : ℚ) * n = 1)
    omega
  · rintro ⟨a, ha⟩
    obtain ⟨n, hn⟩ := (Sanity.mem_quasidualLattice_iff B a.1).1 a.2 0
    have h : (2 * n : ℤ) = 1 := by
      have e := hn.symm.trans ha
      norm_num [Seed.toLatticeSeed, Sanity.b2] at e
      exact_mod_cast (by linarith : (2 : ℚ) * n = 1)
    omega

/-! ### The mutation maps on the cluster coordinates -/

omit [DecidableEq I] in
/-- The cluster `X`-coordinates of different indices are different functions on the seed torus,
and none is constant: the characters of the basis vectors are distinct and are not `1`. -/
theorem character_basis_injective (s : LatticeSeed I Λ) :
    Function.Injective (fun i => s.xPositive.character (s.basis i)) ∧
      ∀ i, ((s.xPositive.character (s.basis i) : s.xPositive.positiveFunctions) :
        (torusScheme ℚ s.xPositive.Λ).functionField) ≠ 1 := by
  refine ⟨fun i j h => s.basis.injective (MutationIsoSanity.xCoord_injective s
    (congrArg Subtype.val h)), fun i h => ?_⟩
  have h1 : MutationIsoSanity.xCoord s 0 = 1 := by simp [MutationIsoSanity.xCoord]
  exact s.basis.ne_zero i (MutationIsoSanity.xCoord_injective s
    ((MutationIsoSanity.xCoord_eq_character s _).trans (h.trans h1.symm)))

/-- Under the mutation in a direction `k` the coordinate `X'_k` pulls back to `X_k⁻¹`. -/
theorem xMutation_character_self (s : LatticeSeed I Λ) (k : I) (hk : k ∉ s.frozen) :
    (s.xMutationIso k hk).pullback
        ((s.mutate k hk).xPositive.character ((s.mutate k hk).basis k)) =
      ((s.xPositive.character (s.basis k) : s.xPositive.positiveFunctions) :
        (torusScheme ℚ s.xPositive.Λ).functionField)⁻¹ :=
  MutationIsoSanity.xIso_mutate_pullback_self s k hk

/-- If `ε_kj = 0` for every `j`, the mutation in direction `k` pulls `X'_i` back to `X_i` for
`i ≠ k`. -/
theorem xMutation_character_of_degenerate (s : LatticeSeed I Λ) (k : I) (hk : k ∉ s.frozen)
    (h : ∀ j, s.toSeed.ε k j = 0) (i : I) (hi : i ≠ k) :
    (s.xMutationIso k hk).pullback
        ((s.mutate k hk).xPositive.character ((s.mutate k hk).basis i)) =
      (s.xPositive.character (s.basis i) : (torusScheme ℚ s.xPositive.Λ).functionField) :=
  MutationIsoSanity.xIso_mutate_pullback_of_degenerate s k hk h i hi

/-- Under the mutation in a direction `k` the coordinates `A'_i`, `i ≠ k`, pull back to `A_i`. -/
theorem aMutation_character_of_ne (s : LatticeSeed I Λ) (k : I) (hk : k ∉ s.frozen) (i : I)
    (hi : i ≠ k) :
    (s.aMutationIso k hk).pullback
        ((s.mutate k hk).aPositive.character ((s.mutate k hk).quasidualBasis i)) =
      (s.aPositive.character (s.quasidualBasis i) :
        (torusScheme ℚ s.aPositive.Λ).functionField) :=
  MutationIsoSanity.aIso_mutate_pullback_of_ne s k hk i hi

/-- If `ε_kj = 0` for every `j`, both products of the exchange relation are empty, so
`A_k · μ_k^* A'_k = 2`. -/
theorem aMutation_character_of_degenerate (s : LatticeSeed I Λ) (k : I) (hk : k ∉ s.frozen)
    (h : ∀ j, s.toSeed.ε k j = 0) :
    (s.aPositive.character (s.quasidualBasis k) : (torusScheme ℚ s.aPositive.Λ).functionField) *
        (s.aMutationIso k hk).pullback
          ((s.mutate k hk).aPositive.character ((s.mutate k hk).quasidualBasis k)) = 2 :=
  MutationIsoSanity.aIso_mutate_exchange_of_degenerate s k hk h

end ClusterEnsemble.SeedTorusSanity

end
