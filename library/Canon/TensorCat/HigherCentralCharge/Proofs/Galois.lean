import Canon.Lemmas.DeligneProduct.Solvable.Fusion
import Canon.Lemmas.TensorCat.Cyclotomic
import Canon.Lemmas.TensorCat.HigherCentralCharge.Signature
import Canon.Lemmas.TensorCat.HigherGaussSum
import Canon.Lemmas.TensorCat.ModularRep
import Canon.TensorCat.HigherCentralCharge.Statements

/-!
# Higher central charges from the first one and the signature: proof

The higher central charges of a pseudounitary modular category are given by the first one and
the signature of the global dimension.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory

-- the field of algebraic numbers gets the `CharZero` instance with which the statements are read
attribute [local instance 1100] SubsemiringClass.instCharZero

/-- The higher central charges of a pseudounitary modular category.

Route: as in the published proof (Ng, Rowell, Wang, Zhang, Higher central charges and Witt
groups, Theorem 4.1): the Galois action of Dong, Lin and Ng permutes the normalised S-matrix up
to signs and `σ²` permutes the normalised twists, `TensorCat.IsModular.exists_perm_sign_galois`;
applied to the label of `σ` this gives the two cited formulas, `θ_k = γ / σ² γ` (their
Proposition 4.7) and `τ_n = (D² / σ D²) θ_k^n σ τ₁` (Ng, Schopieray, Wang, Theorem 4.1), together
`TensorCat.IsModular.exists_galois_gaussSum`.  Dividing by absolute values gives the central
charges, `TensorCat.IsModular.exists_galois_centralCharge`, since `D²` is totally positive,
`TensorCat.isTotallyPositive_globalDim`, and the square of `|τ₁|`,
`TensorCat.IsModular.norm_map_gaussSum`.  The index for the S-matrix with a dual in its first entry
is the dual of that for the S-matrix without.  Departure: pseudounitarity only enters the statement
through the reading of the dimensions; the argument holds for every modular category. -/
theorem higherCentralCharge_eq_signature_mul_proved {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear ℂ C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
    [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)] (θ : 𝟭 C ≅ 𝟭 C)
    (hC : IsModular ℂ θ) (_hpu : IsPseudounitary C)
    (_hd : ∀ a : SimpleClass C, ribbonScalarDim ℂ θ a.out = (FPdim a.out : ℂ))
    (N : ℕ) (hN : N = orderOf (twistMatrix ℂ θ))
    (ζ : ℂ) (hζ : ζ = Complex.exp (2 * Real.pi * Complex.I / N)) :
    0 < N ∧
    (∀ a b : SimpleClass C, ribbonScalarDim ℂ θ a.out ∈ IntermediateField.adjoin ℚ {ζ} ∧
      dualSMatrix ℂ θ a b ∈ IntermediateField.adjoin ℚ {ζ} ∧
      twistScalar ℂ θ a.out ∈ IntermediateField.adjoin ℚ {ζ}) ∧
    premodularDim ℂ θ ∈ IntermediateField.adjoin ℚ {ζ} ∧
    higherGaussSum ℂ θ 1 ∈ IntermediateField.adjoin ℚ {ζ} ∧
    IsTotallyPositiveB (premodularDim ℂ θ) ∧
    globalDim ℂ C = premodularDim ℂ θ ∧
    ∃ (hd' : ∀ a : SimpleClass C, ribbonScalarDim ℂ θ a.out ∈ algebraicClosure ℚ ℂ)
      (hD : premodularDim ℂ θ ∈ algebraicClosure ℚ ℂ)
      (hτ : higherGaussSum ℂ θ 1 ∈ algebraicClosure ℚ ℂ)
      (hξ : higherCentralCharge θ 1 ∈ algebraicClosure ℚ ℂ)
      (hζ' : ζ ∈ algebraicClosure ℚ ℂ),
      ∀ σ : Gal(algebraicClosure ℚ ℂ/ℚ),
        ((σ ⟨_, hτ⟩ : algebraicClosure ℚ ℂ) : ℂ) /
            (Real.sqrt ((σ ⟨_, hD⟩ : algebraicClosure ℚ ℂ) : ℂ).re : ℝ) =
          ((dimensionSignature σ C : ℤ) : ℂ) *
            ((σ ⟨_, hξ⟩ : algebraicClosure ℚ ℂ) : ℂ) ∧
        IsOfFinOrder (((σ ⟨_, hτ⟩ : algebraicClosure ℚ ℂ) : ℂ) /
            (Real.sqrt ((σ ⟨_, hD⟩ : algebraicClosure ℚ ℂ) : ℂ).re : ℝ)) ∧
        (∃! k : SimpleClass C, ∀ i, ((σ ⟨_, hd' i⟩ : algebraicClosure ℚ ℂ) : ℂ) =
            dualSMatrix ℂ θ i k / ribbonScalarDim ℂ θ k.out) ∧
        ∀ (n m : ℤ) (k : SimpleClass C), IsCoprime n (N : ℤ) → m * n ≡ 1 [ZMOD (N : ℤ)] →
          ((σ ⟨ζ, hζ'⟩ : algebraicClosure ℚ ℂ) : ℂ) = ζ ^ m →
          (∀ i, ((σ ⟨_, hd' i⟩ : algebraicClosure ℚ ℂ) : ℂ) =
            dualSMatrix ℂ θ i k / ribbonScalarDim ℂ θ k.out) →
          higherGaussSum ℂ θ n ≠ 0 ∧
          higherGaussSum ℂ θ n =
            premodularDim ℂ θ / ((σ ⟨_, hD⟩ : algebraicClosure ℚ ℂ) : ℂ) *
              twistScalar ℂ θ k.out ^ n * ((σ ⟨_, hτ⟩ : algebraicClosure ℚ ℂ) : ℂ) ∧
          ∀ γ : ℂ, γ ^ 3 = higherCentralCharge θ 1 →
            ∃ hγ : γ ∈ algebraicClosure ℚ ℂ,
              twistScalar ℂ θ k.out = γ / ((σ (σ ⟨γ, hγ⟩) : algebraicClosure ℚ ℂ) : ℂ) ∧
              higherCentralCharge θ n =
                ((dimensionSignature σ C : ℤ) : ℂ) *
                  ((σ ⟨_, hξ⟩ : algebraicClosure ℚ ℂ) : ℂ) *
                  (γ ^ n / ((σ (σ ⟨γ, hγ⟩) : algebraicClosure ℚ ℂ) : ℂ) ^ n) ∧
              higherCentralCharge θ n =
                ((σ ⟨_, hτ⟩ : algebraicClosure ℚ ℂ) : ℂ) /
                  (Real.sqrt ((σ ⟨_, hD⟩ : algebraicClosure ℚ ℂ) : ℂ).re : ℝ) *
                  (γ ^ n / ((σ (σ ⟨γ, hγ⟩) : algebraicClosure ℚ ℂ) : ℂ) ^ n) := by
  have := hC.1.1
  have hR := hC.1.2
  have hT := hC.isOfFinOrder_diagonal_twistScalar ℂ
  have hN0 : 0 < N := hN ▸ hT.orderOf_pos
  have : NeZero N := ⟨hN0.ne'⟩
  have : NeZero (orderOf (twistMatrix ℂ θ)) := ⟨hT.orderOf_pos.ne'⟩
  have hprim : IsPrimitiveRoot ζ N := hζ ▸ Complex.isPrimitiveRoot_exp N hN0.ne'
  have hadj : IntermediateField.adjoin ℚ {x : ℂ | x ^
      orderOf (Matrix.diagonal fun a : SimpleClass C => twistScalar ℂ θ a.out) = 1} ≤
      IntermediateField.adjoin ℚ {ζ} := by
    rw [IntermediateField.adjoin_le_iff]
    intro x hx
    obtain ⟨j, -, rfl⟩ := hprim.eq_pow_of_pow_eq_one
      (ξ := x) (by rw [hN]; exact hx)
    exact pow_mem (IntermediateField.mem_adjoin_simple_self ℚ ζ) j
  have hle : IntermediateField.adjoin ℚ {ζ} ≤ algebraicClosure ℚ ℂ :=
    IntermediateField.adjoin_simple_le_iff.mpr (mem_algebraicClosure_iff.mpr
      ((hprim.isIntegral hN0).tower_top (A := ℚ)).isAlgebraic)
  have hdmem : ∀ a : SimpleClass C, ribbonScalarDim ℂ θ a.out ∈
      IntermediateField.adjoin ℚ {ζ} := fun a => hadj (hC.ribbonScalarDim_mem_adjoin ℂ a)
  have hθmem : ∀ a : SimpleClass C, twistScalar ℂ θ a.out ∈ IntermediateField.adjoin ℚ {ζ} :=
    fun a => hadj (IntermediateField.subset_adjoin ℚ _ (twistScalar_pow_orderOf_diagonal ℂ θ a))
  have hD1 : premodularDim ℂ θ ∈ IntermediateField.adjoin ℚ {ζ} := by
    rw [IsPremodular.premodularDim_eq_sum ℂ hC.1]
    exact sum_mem fun a _ => pow_mem (hdmem a) 2
  have hsum : ∀ n : ℤ, higherGaussSum ℂ θ n =
      ∑ a : SimpleClass C, twistScalar ℂ θ a.out ^ n * ribbonScalarDim ℂ θ a.out ^ 2 := fun n => by
    rw [higherGaussSum, if_pos hC.1, finsum_eq_sum_of_fintype]
  have hτ1 : higherGaussSum ℂ θ 1 ∈ IntermediateField.adjoin ℚ {ζ} := by
    rw [hsum]
    exact sum_mem fun a _ => mul_mem (zpow_mem (hθmem a) 1) (pow_mem (hdmem a) 2)
  have hg1 : higherGaussSum ℂ θ 1 = gaussSum ℂ θ 1 := by
    rw [hsum, IsPremodular.gaussSum_eq_sum ℂ hC.1]
    rfl
  have hξ1 : higherCentralCharge θ 1 = gaussSum ℂ θ 1 / (‖gaussSum ℂ θ 1‖ : ℂ) := by
    rw [higherCentralCharge, hg1]
  have hξfin : IsOfFinOrder (higherCentralCharge θ 1) :=
    hξ1 ▸ hC.isOfFinOrder_gaussSum_div_norm
  have hgd : globalDim ℂ C = premodularDim ℂ θ := hR.globalDim_eq_premodularDim ℂ
  have hξ : higherCentralCharge θ 1 ∈ algebraicClosure ℚ ℂ := by
    obtain ⟨m, hm, e⟩ := isOfFinOrder_iff_pow_eq_one.mp hξfin
    exact mem_algebraicClosure_iff.mpr (IsAlgebraic.of_pow hm (e ▸ isAlgebraic_one))
  refine ⟨hN0, fun a b => ⟨hdmem a, ?_, hθmem a⟩, hD1, hτ1,
    hgd ▸ isTotallyPositive_globalDim ℂ C, hgd, fun a => hle (hdmem a), hle hD1, hle hτ1, hξ,
    hle (IntermediateField.mem_adjoin_simple_self ℚ ζ), fun σ => ?_⟩
  · rw [dualSMatrix_apply_eq_sMatrix]
    exact hadj (hC.sMatrix_mem_adjoin ℂ _ b)
  obtain ⟨σ', hσ⟩ := Complex.exists_ringEquiv_extending σ
  simp only [← hσ]
  -- a cube root of the central charge, to apply the Galois formula
  obtain ⟨γ₀, hγ₀⟩ := IsAlgClosed.exists_pow_nat_eq (higherCentralCharge θ 1) three_pos
  -- the label for the S-matrix with a dual is the dual of the label without
  have hlabel : ∀ k : SimpleClass C,
      (∀ i, σ' (ribbonScalarDim ℂ θ i.out) =
        dualSMatrix ℂ θ i k / ribbonScalarDim ℂ θ k.out) ↔
      ∀ i, σ' (ribbonScalarDim ℂ θ i.out) = sMatrix ℂ θ i (SimpleClass.dual ℂ k) /
        sMatrix ℂ θ (SimpleClass.unit ℂ C) (SimpleClass.dual ℂ k) := by
    intro k
    refine forall_congr' fun i => ?_
    rw [hR.dualSMatrix_apply_eq_sMatrix_dual_right ℂ i k, sMatrix_unit_left,
      hR.ribbonScalarDim_dual_out ℂ k]
  obtain ⟨c, hc, hcu⟩ := hC.existsUnique_galois_label ℂ σ'
  have huniq : ∀ k : SimpleClass C, (∀ i, σ' (ribbonScalarDim ℂ θ i.out) =
      dualSMatrix ℂ θ i k / ribbonScalarDim ℂ θ k.out) → k = SimpleClass.dual ℂ c :=
    fun k hk => by rw [← hcu _ ((hlabel k).1 hk), SimpleClass.dual_dual]
  have hsig : σ' (higherGaussSum ℂ θ 1) / (Real.sqrt (σ' (premodularDim ℂ θ)).re : ℂ) =
      ((dimensionSignature σ C : ℤ) : ℂ) * σ' (higherCentralCharge θ 1) ∧
      IsOfFinOrder (σ' (higherGaussSum ℂ θ 1) /
        (Real.sqrt (σ' (premodularDim ℂ θ)).re : ℂ)) := by
    obtain ⟨s, hs0, hs⟩ :=
      exists_ne_zero_ringEquiv_sqrt_eq (isTotallyPositive_globalDim ℂ C) σ'
    have heq : σ' (higherGaussSum ℂ θ 1) / (Real.sqrt (σ' (premodularDim ℂ θ)).re : ℂ) =
        ((dimensionSignature σ C : ℤ) : ℂ) * σ' (higherCentralCharge θ 1) := by
      have hn : ‖gaussSum ℂ θ 1‖ = Real.sqrt (globalDim ℂ C).re := by
        refine Eq.trans ?_ (hC.norm_map_gaussSum (RingEquiv.refl ℂ))
        rw [RingEquiv.refl_apply, IsPremodular.gaussSum_eq_sum ℂ hC.1]
        exact congrArg _ (Finset.sum_congr rfl fun a _ => by simp [mul_comm])
      rw [hξ1, hg1, ← hgd, coe_dimensionSignature_eq hσ C, map_div₀ σ', mul_comm,
        ← mul_div_assoc, hn, hs, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hs0)]
    refine ⟨heq, heq ▸ ?_⟩
    refine IsOfFinOrder.mul ?_ (MonoidHom.isOfFinOrder σ'.toMonoidHom hξfin)
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨2, two_pos, by
      rw [← Int.cast_pow, ← Units.val_pow_eq_pow_val, Int.units_sq]; simp⟩
  refine ⟨hsig.1, hsig.2, ⟨SimpleClass.dual ℂ c, (hlabel _).2 ?_, huniq⟩,
    fun n m k _ hmn hσζ hk => ?_⟩
  · rwa [SimpleClass.dual_dual]
  · subst hN
    have hn := map_twistScalar_zpow ℂ σ' hprim hσζ hmn
    have key : ∀ γ : ℂ, γ ^ 3 = higherCentralCharge θ 1 →
        higherGaussSum ℂ θ n ≠ 0 ∧
        higherGaussSum ℂ θ n = premodularDim ℂ θ / σ' (premodularDim ℂ θ) *
          twistScalar ℂ θ k.out ^ n * σ' (higherGaussSum ℂ θ 1) ∧
        twistScalar ℂ θ k.out = γ / σ' (σ' γ) ∧
        higherCentralCharge θ n = σ' (higherGaussSum ℂ θ 1) /
          (Real.sqrt (σ' (premodularDim ℂ θ)).re : ℂ) * (γ ^ n / σ' (σ' γ) ^ n) := by
      intro γ hγ
      obtain ⟨c', hc', hτn, hne, hθc, hξn, -, -⟩ :=
        hC.exists_galois_centralCharge σ' hn (hξ1 ▸ hγ)
      obtain rfl : c' = c := hcu c' hc'
      have hθk : twistScalar ℂ θ k.out = twistScalar ℂ θ c'.out := by
        rw [huniq k hk, hR.twistScalar_dual_out ℂ c']
      rw [higherCentralCharge, hsum n, hg1, ← hgd, hθk]
      exact ⟨hne, hτn, hθc, hξn⟩
    refine ⟨(key γ₀ hγ₀).1, (key γ₀ hγ₀).2.1, fun γ hγ => ?_⟩
    obtain ⟨-, -, hθk, hξn⟩ := key γ hγ
    refine ⟨mem_algebraicClosure_iff.mpr (IsAlgebraic.of_pow three_pos (hγ ▸
      mem_algebraicClosure_iff.mp hξ)), hθk, ?_, hξn⟩
    rw [← hsig.1]
    exact hξn

end TensorCat
