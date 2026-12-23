import Canon.Other.Proofs.Lemmas.Algebra.LeadingTerm.Determinant
import Canon.Other.Proofs.Lemmas.QuantumGroup.Reductive.CentralTwist
import Canon.Other.Proofs.Lemmas.QuantumGroup.Reductive.ColourWeights
import Canon.Other.Proofs.Lemmas.QuantumGroup.Reductive.MeridianValue

/-!
# Meridians separate highest weights

For a finite set of highest weights some combination of meridians is zero on the highest weight
vectors of non-zero weight in the set and a non-zero scalar on those of weight zero. The loops are
coloured by the simple summands of these weights, shifted by central weights, which makes the
matrix of their values dominated by its diagonal.

## Main statements

* `Canon.RepQFd.IsColour.exists_meridian_value`
* `Canon.RepQFd.exists_meridian_separation`
-/

open scoped TensorProduct LaurentPolynomial
open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon.RepQFd

open WeightRepresentation

universe v w

variable {I : Type w} {D : CartanDatum I} {X : Type v} [AddCommGroup X] {R : RootDatum D X}
  {d : ℕ} {b : X →ₗ[ℤ] X →ₗ[ℤ] ℤ} [BraidedCategory (RepQFd R d)] [RibbonCategory (RepQFd R d)]

theorem coe_rootVariable_zpow (n : ℤ) :
    ((rootVariable ^ n : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = LaurentPolynomial.T n := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [zpow_add, zpow_one, Units.val_mul, ih, LaurentPolynomial.T_add, rootVariable,
      IsUnit.unit_spec]
  | pred n ih =>
    refine (Units.mul_left_inj rootVariable).1 ?_
    rw [← Units.val_mul, ← zpow_add_one, sub_add_cancel, ih, rootVariable, IsUnit.unit_spec,
      ← LaurentPolynomial.T_add, sub_add_cancel]

omit [RibbonCategory (RepQFd R d)] [BraidedCategory (RepQFd R d)] in
/-- On weights below a highest weight a pairing with a dominant weight can only drop. -/
theorem pairing_sub_rootHom_le (hb : R.IsBraidingForm d b) {η : I →₀ ℤ} (hη : 0 ≤ η) {l : X}
    (hl : R.IsDominant l) (μ : X) : b (μ - R.rootHom η) l ≤ b μ l := by
  rw [map_sub, LinearMap.sub_apply, sub_le_self_iff, hb.rootHom_left]
  refine mul_nonneg (Int.natCast_nonneg _) ?_
  rw [Finsupp.linearCombination_apply]
  exact Finsupp.sum_nonneg fun i _ => smul_nonneg (hη i) (mul_nonneg (Int.natCast_nonneg _) (hl i))

variable {W : RepQFd R d} {e : W ⟶ W} {r : ℤ[T;T⁻¹]} {μ : X} {w₀ : W.obj.space}

/-- The twist is, up to a denominator, a non-zero scalar on the vector of a colour. -/
theorem IsColour.exists_twist (hc : IsColour W e r μ w₀) :
    ∃ s t : ℤ[T;T⁻¹], s ≠ 0 ∧ t ≠ 0 ∧ s • twistLinearMap W w₀ = t • w₀ := by
  have hθ : twistLinearMap W w₀ ∈ W.obj.weightSpace μ :=
    (RibbonCategory.twist W).hom.hom.map_mem μ w₀ hc.mem
  have heθ : e.hom.toLinearMap (twistLinearMap W w₀) = r • twistLinearMap W w₀ := by
    have h := congrArg (fun f : W ⟶ W => f.hom.toLinearMap w₀)
      (RibbonCategory.twist_naturality e)
    change twistLinearMap W (e.hom.toLinearMap w₀) = e.hom.toLinearMap (twistLinearMap W w₀) at h
    rw [← h, hc.apply_vec, map_smul]
  obtain ⟨s, t, hs, hst⟩ := hc.line _ hθ
  rw [heθ, smul_smul] at hst
  refine ⟨s * r, t, mul_ne_zero hs hc.scalar_ne_zero, fun ht => ?_, hst⟩
  rw [ht, zero_smul] at hst
  have h0 := (smul_eq_zero.1 hst).resolve_left (mul_ne_zero hs hc.scalar_ne_zero)
  have h1 := congrArg (fun f : W ⟶ W => f.hom.toLinearMap w₀) (RibbonCategory.twist W).hom_inv_id
  change (RibbonCategory.twist W).inv.hom.toLinearMap (twistLinearMap W w₀) = w₀ at h1
  rw [h0, map_zero] at h1
  exact hc.ne_zero h1.symm

/-- The meridian of a colour of highest weight `μ` takes on highest weight vectors of dominant
weight `l` values proportional to polynomials with top term at the exponent `2 B(μ, l)`. -/
theorem IsColour.exists_meridian_value (hD : D.IsFiniteType) (hb : R.IsBraidingForm d b)
    (hbr : RepQFd.IsStandardBraiding (R := R) (d := d) b) (hc : IsColour W e r μ w₀) :
    ∃ (s κ : ℤ[T;T⁻¹]) (P : X → ℤ[T;T⁻¹]), s ≠ 0 ∧ κ ≠ 0 ∧
      (∀ l, R.IsDominant l →
        (∀ n, 2 * b μ l < n → (P l).coeff n = 0) ∧ (P l).coeff (2 * b μ l) = 1) ∧
      ∀ (V : RepQFd R d) (v : V.obj.space) (l : X), v ∈ V.obj.weightSpace l →
        (∀ i, V.obj.E i v = 0) →
          s • (meridian W e V).hom.toLinearMap v = (κ * P l) • v := by
  classical
  obtain ⟨f, M, hM, hf⟩ := R.exists_root_functional hD d
  obtain ⟨n, hn, hn', htr⟩ := hc.exists_weight_traces
  obtain ⟨s, t, hs, ht, hst⟩ := hc.exists_twist
  obtain ⟨S, hS⟩ := W.obj.exists_weights
  have hfpos : ∀ i, 0 < f (R.root i) := fun i => by
    rw [hf]
    have : (0 : ℤ) < D.d i := by exact_mod_cast D.d_pos i
    have : (0 : ℤ) < d := by exact_mod_cast hb.pos
    positivity
  set j : X → ℤ := fun ν => (f μ - f ν) / M with hj
  have hjstep : ∀ i ν, j (ν - R.root i) = j ν + 2 * (d * D.d i) := fun i ν => by
    simp only [hj, map_sub, hf]
    rw [show f μ - (f ν - M * (2 * (d * D.d i : ℤ))) = f μ - f ν + 2 * (d * D.d i) * M by ring,
      Int.add_mul_ediv_right _ _ hM.ne']
  refine ⟨s, t * ((rootVariable ^ (-b μ μ) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) * r,
    fun l => ∑ ν ∈ S, (LaurentPolynomial.C (n ν : ℤ)) * LaurentPolynomial.T (2 * b ν l - j ν), hs,
    mul_ne_zero (mul_ne_zero ht (Units.ne_zero _)) hc.scalar_ne_zero, fun l hl => ?_,
    fun V v l hv hE => ?_⟩
  · have hfη : ∀ η : I →₀ ℤ, f (R.rootHom η) = M * Finsupp.linearCombination ℤ
        (fun i => 2 * (d * D.d i : ℤ)) η := fun η => by
      induction η using Finsupp.induction_linear with
      | zero => simp
      | add a c ha hc => simp only [map_add, ha, hc, mul_add]
      | single i z => simp [RootDatum.rootHom_single, hf, Finsupp.linearCombination_single]; ring
    have hexp : ∀ ν, n ν ≠ 0 → ν ≠ μ → 2 * b ν l - j ν < 2 * b μ l := fun ν hν hne => by
      obtain ⟨η, hη, rfl⟩ := hn' ν hν
      have h₁ := pairing_sub_rootHom_le hb hη hl μ
      have hη0 : η ≠ 0 := fun h => hne (by rw [h, map_zero, sub_zero])
      have hsum : 0 < Finsupp.linearCombination ℤ (fun i => 2 * (d * D.d i : ℤ)) η := by
        rw [Finsupp.linearCombination_apply]
        obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.2 hη0
        refine Finset.sum_pos' (fun i _ => smul_nonneg (hη i) (by positivity)) ⟨i, hi, ?_⟩
        have h₂ : (0 : ℤ) < η i := lt_of_le_of_ne (hη i) (Ne.symm (Finsupp.mem_support_iff.1 hi))
        have : (0 : ℤ) < D.d i := by exact_mod_cast D.d_pos i
        have : (0 : ℤ) < d := by exact_mod_cast hb.pos
        simp only [smul_eq_mul]
        positivity
      simp only [hj, map_sub, LinearMap.sub_apply, sub_sub_cancel, hfη,
        Int.mul_ediv_cancel_left _ hM.ne'] at h₁ ⊢
      linarith
    have hcoeff : ∀ ν m, (LaurentPolynomial.C (n ν : ℤ) *
        LaurentPolynomial.T (2 * b ν l - j ν)).coeff m =
        if m = 2 * b ν l - j ν then (n ν : ℤ) else 0 := fun ν m => by
      rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
        Finsupp.single_apply]
      exact if_congr eq_comm rfl rfl
    have hjμ : j μ = 0 := by simp [hj]
    refine ⟨fun m hm => ?_, ?_⟩
    · rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun ν _ => ?_
      rw [hcoeff]
      refine ite_eq_right_iff.2 fun h => Nat.cast_eq_zero.2 <| by_contra fun hν => ?_
      rcases eq_or_ne ν μ with rfl | hne
      · omega
      · have := hexp ν hν hne; omega
    · rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single μ]
      · rw [hcoeff, if_pos (by rw [hjμ, sub_zero]), hn, Nat.cast_one]
      · intro ν _ hne
        rw [hcoeff]
        refine ite_eq_right_iff.2 fun h => Nat.cast_eq_zero.2 <| by_contra fun hν => ?_
        have := hexp ν hν hne
        omega
      · intro hμ
        refine absurd ?_ hc.ne_zero
        simpa [hS μ hμ] using hc.mem
  · rw [smul_meridian_of_highest hb hbr hfpos hjstep (by simp [hj]) hc.mem hc.E_eq_zero hst e
      hc.generated hv hE]
    refine congrArg (· • v) ?_
    have hpow : meridianPower b W j l = ∑ ν ∈ S,
        ((rootVariable ^ (2 * b ν l - j ν) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) • W.obj.weightProj ν := by
      refine W.obj.ext_weight fun ν x hx => ?_
      rw [meridianPower, W.obj.weightScalar_apply _ hx, LinearMap.sum_apply]
      by_cases hν : ν ∈ S
      · rw [Finset.sum_eq_single ν (fun l' _ h => by simp [W.obj.weightProj_ne h.symm hx])
          (fun h => (h hν).elim), LinearMap.smul_apply, W.obj.weightProj_self hx]
      · rw [hS ν hν, Submodule.mem_bot] at hx
        simp [hx]
    rw [hpow, Finset.sum_mul, map_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [smul_mul_assoc, map_smul, htr, smul_eq_mul, map_natCast]
    simp only [coe_rootVariable_zpow]
    ring

omit [BraidedCategory (RepQFd R d)] [RibbonCategory (RepQFd R d)] in
/-- Only the identity maximises the pairing of a finite set with a permutation of it under a
symmetric positive definite form `(x, y) ↦ b (x + c x) y`. -/
theorem sum_shifted_pairing_lt {c : X →ₗ[ℤ] X}
    (hsymm : ∀ x y, b (x + c x) y = b (y + c y) x) (hpos : ∀ x, x ≠ 0 → 0 < b (x + c x) x)
    {Λ : Finset X} (σ : Equiv.Perm Λ) (hσ : σ ≠ 1) :
    ∑ i, 2 * b ((σ i).1 + c (σ i).1) i.1 < ∑ i : Λ, 2 * b (i.1 + c i.1) i.1 := by
  obtain ⟨i, hi⟩ : ∃ i, σ i ≠ i := by
    by_contra! h
    exact hσ (Equiv.ext h)
  have key : (0 : ℤ) < ∑ i, (b ((σ i).1 - i.1 + c ((σ i).1 - i.1)) ((σ i).1 - i.1)) := by
    refine Finset.sum_pos' (fun j _ => ?_)
      ⟨i, Finset.mem_univ i, hpos _ (sub_ne_zero.2 fun h => hi (Subtype.ext h))⟩
    rcases eq_or_ne ((σ j).1 - j.1) 0 with h | h
    · simp [h]
    · exact (hpos _ h).le
  have hexp : ∀ i, b ((σ i).1 - i.1 + c ((σ i).1 - i.1)) ((σ i).1 - i.1) =
      b ((σ i).1 + c (σ i).1) (σ i).1 + b (i.1 + c i.1) i.1 -
        2 * b ((σ i).1 + c (σ i).1) i.1 := fun i => by
    have e := hsymm (σ i).1 i.1
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply] at e ⊢
    linarith
  rw [Finset.sum_congr rfl fun i _ => hexp i, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Equiv.sum_comp σ (fun i : Λ => b (i.1 + c i.1) i.1), ← Finset.mul_sum] at key
  simp only [← Finset.mul_sum]
  linarith

open Classical in
/-- For a finite set of weights of colours containing zero, a combination of meridians, of colours
shifted by central weights, is a non-zero scalar on highest weight vectors of weight zero and
vanishes on those of the other weights of the set. -/
theorem exists_meridian_separation (hD : D.IsFiniteType) (hb : R.IsBraidingForm d b)
    (hbr : RepQFd.IsStandardBraiding (R := R) (d := d) b) {c : X →ₗ[ℤ] X}
    (hc : ∀ i x, R.coroot i (c x) = 0) (hsymm : ∀ x y, b (x + c x) y = b (y + c y) x)
    (hpos : ∀ x, x ≠ 0 → 0 < b (x + c x) x) {Λ : Finset X} (h0 : 0 ∈ Λ)
    (hdom : ∀ μ ∈ Λ, R.IsDominant μ) (W : Λ → RepQFd R d) (e : ∀ μ, W μ ⟶ W μ)
    (r : Λ → ℤ[T;T⁻¹]) (w₀ : ∀ μ, (W μ).obj.space)
    (hcol : ∀ μ, IsColour (W μ) (e μ) (r μ) μ.1 (w₀ μ)) :
    ∃ (a : Λ → ℤ[T;T⁻¹]) (z : ℤ[T;T⁻¹]), z ≠ 0 ∧
      ∀ (V : RepQFd R d) (v : V.obj.space) (l : X), v ∈ V.obj.weightSpace l →
        (∀ i, V.obj.E i v = 0) → l ∈ Λ →
          ∑ μ : Λ, a μ • (meridian (W μ ⊗ centralLine d (fun i => hc i μ.1))
              (e μ ▷ centralLine d (fun i => hc i μ.1)) V).hom.toLinearMap v =
            if l = 0 then z • v else 0 := by
  classical
  choose s κ P hs hκ htop hval using fun μ : Λ =>
    ((hcol μ).tensor_centralLine (fun i => hc i μ.1)).exists_meridian_value hD hb hbr
  set M : Matrix Λ Λ ℤ[T;T⁻¹] := Matrix.of fun μ l => P μ l.1 with hM
  have hdet : M.det ≠ 0 := by
    refine det_ne_zero_of_dominant_exponents M (fun μ l => 2 * b (μ.1 + c μ.1) l.1)
      (fun μ l => (htop μ l.1 (hdom _ l.2)).1)
      (fun μ => ((htop μ μ.1 (hdom _ μ.2)).2).trans_ne one_ne_zero) fun σ hσ => ?_
    exact sum_shifted_pairing_lt hsymm hpos σ hσ
  refine ⟨fun μ => M.adjugate ⟨0, h0⟩ μ * s μ * ∏ μ' ∈ Finset.univ.erase μ, κ μ',
    M.det * ∏ μ, κ μ, mul_ne_zero hdet (Finset.prod_ne_zero_iff.2 fun μ _ => hκ μ),
    fun V v l hv hE hl => ?_⟩
  have hterm : ∀ μ : Λ, (M.adjugate ⟨0, h0⟩ μ * s μ * ∏ μ' ∈ Finset.univ.erase μ, κ μ') •
      (meridian (W μ ⊗ centralLine d (fun i => hc i μ.1))
        (e μ ▷ centralLine d (fun i => hc i μ.1)) V).hom.toLinearMap v =
      (M.adjugate ⟨0, h0⟩ μ * M μ ⟨l, hl⟩ * ∏ μ', κ μ') • v := fun μ => by
    have hm := hval μ V v l hv hE
    generalize (meridian (W μ ⊗ centralLine d (fun i => hc i μ.1))
        (e μ ▷ centralLine d (fun i => hc i μ.1)) V).hom.toLinearMap v = m at hm ⊢
    rw [mul_right_comm, mul_smul, hm, smul_smul, ← Finset.mul_prod_erase
      Finset.univ κ (Finset.mem_univ μ)]
    refine congrArg (· • v) ?_
    simp only [hM, Matrix.of_apply]
    ring
  rw [Finset.sum_congr rfl fun μ _ => hterm μ, ← Finset.sum_smul, ← Finset.sum_mul,
    ← Matrix.mul_apply, Matrix.adjugate_mul, Matrix.smul_apply, Matrix.one_apply]
  by_cases h : l = 0
  · rw [if_pos h, if_pos (Subtype.ext h.symm), smul_eq_mul, mul_one]
  · rw [if_neg h, if_neg (fun e => h (congrArg Subtype.val e).symm), smul_zero, zero_mul,
      zero_smul]

end Canon.RepQFd

end
