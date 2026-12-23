import Canon.Other.Proofs.Lemmas.Algebra.SignTwist
import Canon.Other.Proofs.Lemmas.QuantumGroup.LongestWord.Weights
import Canon.Other.Proofs.Lemmas.QuantumGroup.Parity.WeylBasis
import Canon.Other.Proofs.Lemmas.QuantumGroup.RMatrixBraiding

/-!
# The braiding under `v ↦ -v`

In a parity basis the braiding of a module is fixed by the twist of matrices by a map `σ` with
`σ ζ = -ζ` and the signs of the basis: both it and its twist commute with the `F i`, and they
agree on the tensor products whose first factor is singular, which generate.

## Main definitions

* `Canon.CartanDatum.paritySign`: the signs on a pair of weight vectors.

## Main statements

* `Canon.LusztigSpecialisation.IsParityBasis.signTwist_braiding`
-/

noncomputable section

open TensorProduct Finsupp Matrix

namespace Canon

namespace CartanDatum

variable {I : Type*} [Fintype I] (D : CartanDatum I) {ι : Type*}

/-- The sign of a pair of signed weight vectors. -/
def paritySign (deg : ι → I →₀ ℤ) (ε : ι → ℤˣ) (p : ι × ι) : ℤˣ :=
  (D.parityForm (deg p.1) (deg p.2)).negOnePow * ε p.1 * ε p.2

/-- Exchanging a pair changes the sign by that of the form. -/
lemma paritySign_swap_mul (deg : ι → I →₀ ℤ) (ε : ι → ℤˣ) (a b : ι) :
    D.paritySign deg ε (b, a) * D.paritySign deg ε (a, b) =
      (D.form (deg a) (deg b)).negOnePow := by
  rw [D.negOnePow_parityForm_flip, paritySign, paritySign]
  calc (D.parityForm (deg b) (deg a)).negOnePow * ε b * ε a *
        ((D.parityForm (deg a) (deg b)).negOnePow * ε a * ε b) =
      (D.parityForm (deg a) (deg b)).negOnePow * (D.parityForm (deg b) (deg a)).negOnePow *
        ((ε a * ε a) * (ε b * ε b)) := by ac_rfl
    _ = _ := by rw [Int.units_mul_self, Int.units_mul_self, mul_one, mul_one]

end CartanDatum

namespace LusztigSpecialisation

variable {I : Type} [Fintype I] {D : CartanDatum I} {k : Type} [Field k] [CharZero k] {ζ s : kˣ}
  (hζ : Function.Injective (evalLaurent ζ)) {σ : k →+* k}
  {V : Type*} [AddCommGroup V] [Module k V] [Module (LusztigSpecialisation D ζ) V]
  [IsScalarTower k (LusztigSpecialisation D ζ) V] [FiniteDimensional k V]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {b : Module.Basis ι k V} {deg : ι → I →₀ ℤ}
  {ε : ι → ℤˣ}

omit [CharZero k] in
/-- At root weights the scalar of the R-matrix is a power of `ζ`. -/
lemma zpow_gcd_mul_weightExponent_rootHom (hD : D.IsFiniteType)
    (hs : s ^ D.weightDenominator = ζ) (x y : I →₀ ℤ) :
    s ^ ((D.symmetriserGcd : ℤ) *
      D.weightExponent (D.weightLattice.rootHom x) (D.weightLattice.rootHom y)) =
        ζ ^ D.form x y := by
  rw [hD.gcd_mul_weightExponent_rootHom, CartanDatum.weightPairing_rootHom, D.form_comm, zpow_mul,
    zpow_natCast, hs]

omit [Fintype ι] [DecidableEq ι] in
include hζ in
/-- A coefficient of `F i` is zero unless the degree drops by the simple root. -/
lemma IsParityBasis.degree_F (h : IsParityBasis D hζ σ b deg ε) (hD : D.IsFiniteType)
    {i : I} {a a' : ι}
    (ha : b.repr (genericAction D hζ V (QuantumGroup.F i) (b a)) a' ≠ 0) :
    deg a' = deg a - single i 1 := by
  refine hD.rootHom_injective (eq_of_repr_ne_zero hζ b h.mem_weightSpace
    (fun j => (LusztigSpecialisation.mem_weightSpace.1 ?_).1 j) ha)
  have hT : IsTypeOne D ζ V := eq_top_iff.2 (b.span_eq.ge.trans (Submodule.span_le.2 ?_))
  · rw [sub_eq_add_neg, map_add]
    refine genericAction_mem_weightSpace hζ hT (fun l => ?_) (h.mem_weightSpace a)
    rw [QuantumGroup.K_mul_F, map_neg, Pi.neg_apply, CartanDatum.weightLattice_rootHom_apply,
      mul_neg]
    rw [← D.form_single_one_left, ← D.form_single_one_left, D.form_comm]
  · rintro _ ⟨x, rfl⟩
    exact Submodule.mem_iSup_of_mem _ (h.mem_weightSpace x)

include hζ in
/-- The braiding keeps the sum of the degrees. -/
lemma IsParityBasis.degree_braiding (h : IsParityBasis D hζ σ b deg ε) (hD : D.IsFiniteType)
    {word : List I} {R : V ⊗[k] V →ₗ[k] V ⊗[k] V} (hR : IsRMatrixAction D ζ s word V V R)
    {p p' : ι × ι}
    (hp : LinearMap.toMatrix (b.tensorProduct b) (b.tensorProduct b)
      ((TensorProduct.comm k V V).toLinearMap ∘ₗ R) p' p ≠ 0) :
    deg p'.1 + deg p'.2 = deg p.1 + deg p.2 := by
  set B := b.tensorProduct b
  set c := (TensorProduct.comm k V V).toLinearMap ∘ₗ R
  refine hD.rootHom_injective (funext fun j => ?_)
  have hK : ∀ q : ι × ι, squareK D hζ V (single j 1) (B q) =
      ((ζ ^ D.form (single j 1) (deg q.1 + deg q.2) : kˣ) : k) • B q := fun q => by
    simp only [B, Module.Basis.tensorProduct_apply', squareK, TensorProduct.map_tmul,
      genericAction_K_apply hζ (h.mem_weightSpace _), CartanDatum.weightPairing_rootHom,
      TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul, ← Units.val_mul, ← zpow_add,
      map_add]
    rw [add_comm]
  have hcoord : (B.coord p').comp (squareK D hζ V (single j 1)) =
      ((ζ ^ D.form (single j 1) (deg p'.1 + deg p'.2) : kˣ) : k) • B.coord p' :=
    B.ext fun q => by
      rcases eq_or_ne q p' with rfl | hq
      · simp [hK]
      · simp [hK, hq]
  have e := LinearMap.congr_fun ((hR.commute_square hζ hD).2 (single j 1)).eq (B p)
  have := LinearMap.congr_fun hcoord (c (B p))
  rw [LinearMap.comp_apply, ← Module.End.mul_apply (squareK D hζ V (single j 1)), ← e,
    Module.End.mul_apply, hK, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
    Module.Basis.coord_apply] at this
  rw [LinearMap.toMatrix_apply] at hp
  have := zpow_injective_of_evalLaurent hζ (Units.ext (mul_right_cancel₀ hp this))
  rw [D.form_single_one_left, D.form_single_one_left, ← CartanDatum.weightLattice_rootHom_apply,
    ← CartanDatum.weightLattice_rootHom_apply] at this
  exact (mul_left_cancel₀ (by exact_mod_cast (D.d_pos j).ne') this).symm

include hζ in
/-- In a parity basis the twist of matrices fixes the braiding. -/
theorem IsParityBasis.signTwist_braiding (h : IsParityBasis D hζ σ b deg ε) (hD : D.IsFiniteType)
    (hV : IsFGenerated D hζ V) (hσ : σ (ζ : k) = -(ζ : k)) {word : List I}
    {R : V ⊗[k] V →ₗ[k] V ⊗[k] V} (hR : IsRMatrixAction D ζ s word V V R) :
    signTwist_o σ (D.paritySign deg ε) (LinearMap.toMatrix (b.tensorProduct b) (b.tensorProduct b)
      ((TensorProduct.comm k V V).toLinearMap ∘ₗ R)) =
      LinearMap.toMatrix (b.tensorProduct b) (b.tensorProduct b)
        ((TensorProduct.comm k V V).toLinearMap ∘ₗ R) := by
  classical
  set B := b.tensorProduct b
  set c := (TensorProduct.comm k V V).toLinearMap ∘ₗ R with hc
  set C := LinearMap.toMatrix B B c with hC
  set C' := signTwist_o σ (D.paritySign deg ε) C with hC'
  have hdeg : ∀ p' p, C' p' p ≠ 0 → deg p'.1 + deg p'.2 = deg p.1 + deg p.2 := fun p' p hp =>
    h.degree_braiding hζ hD hR fun e => hp (by rw [hC', signTwist_apply, hC, e, map_zero, mul_zero])
  -- the twisted matrix commutes with the `F i`
  have hF : ∀ i, Commute C' (LinearMap.toMatrix B B (squareF D hζ V i)) := by
    intro i
    set A := LinearMap.toMatrix B B (squareF D hζ V i) with hA
    set S : Matrix (ι × ι) (ι × ι) k := Matrix.diagonal fun p =>
      (((D.parityForm (single i 1) (deg p.1 + deg p.2)).negOnePow : ℤˣ) : ℤ) with hS
    have hentry : ∀ p' p, A p' p =
        (if p'.2 = p.2 then b.repr (genericAction D hζ V (QuantumGroup.F i) (b p.1)) p'.1 else 0) +
          if p'.1 = p.1 then ((ζ ^ (-D.form (single i 1) (deg p.1)) : kˣ) : k) *
            b.repr (genericAction D hζ V (QuantumGroup.F i) (b p.2)) p'.2 else 0 := by
      rintro ⟨q, q'⟩ p
      rw [hA, LinearMap.toMatrix_apply]
      simp only [B, Module.Basis.tensorProduct_apply', squareF,
        LinearMap.add_apply, LinearMap.rTensor_tmul, TensorProduct.map_tmul, map_add,
        Finsupp.add_apply, Module.Basis.tensorProduct_repr_tmul_apply,
        genericAction_K_apply hζ (h.mem_weightSpace _), map_neg,
        CartanDatum.weightPairing_rootHom, ← TensorProduct.smul_tmul', map_smul, b.repr_self,
        Module.Basis.tensorProduct_repr_tmul_apply, Finsupp.smul_apply, smul_eq_mul,
        Finsupp.single_apply, eq_comm (a := p.1), eq_comm (a := p.2)]
      congr 1
      · split_ifs <;> simp
      · split_ifs <;> simp
    have hA' : signTwist_o σ (D.paritySign deg ε) A = A * S := by
      refine Matrix.ext fun p' p => ?_
      rw [signTwist_apply, hS, Matrix.mul_diagonal, hentry, map_add, mul_add, add_mul]
      congr 1
      · split_ifs with hp
        · rcases eq_or_ne (b.repr (genericAction D hζ V (QuantumGroup.F i) (b p.1)) p'.1) 0 with
            h0 | h0
          · simp [h0]
          rw [h.map_F, ← mul_assoc, ← Int.cast_mul, ← Units.val_mul, mul_comm (b.repr _ _)]
          congr 3
          simp only [CartanDatum.paritySign, h.degree_F hζ hD h0, hp, map_add, map_sub,
            LinearMap.sub_apply, Int.negOnePow_add, Int.negOnePow_sub]
          set u := (D.parityForm (deg p.1) (deg p.2)).negOnePow
          set v := (D.parityForm (single i 1) (deg p.2)).negOnePow
          set w := (D.parityForm (single i 1) (deg p.1)).negOnePow
          calc u * v * ε p'.1 * ε p.2 * (u * ε p.1 * ε p.2) * (w * ε p.1 * ε p'.1) =
              w * v * ((u * u) * (ε p'.1 * ε p'.1) * (ε p.1 * ε p.1) * (ε p.2 * ε p.2)) := by ac_rfl
            _ = _ := by simp only [Int.units_mul_self, mul_one]
        · simp
      · split_ifs with hp
        · rcases eq_or_ne (b.repr (genericAction D hζ V (QuantumGroup.F i) (b p.2)) p'.2) 0 with
            h0 | h0
          · simp [h0]
          rw [map_mul, h.map_F, map_zpow_neg_one hσ, Int.negOnePow_neg,
            D.negOnePow_parityForm_flip]
          have hu : (((D.paritySign deg ε p' * D.paritySign deg ε p : ℤˣ) : ℤ) : k) *
              ((((D.parityForm (single i 1) (deg p.1)).negOnePow *
                (D.parityForm (deg p.1) (single i 1)).negOnePow : ℤˣ) : ℤ) : k) *
              ((((D.parityForm (single i 1) (deg p.2)).negOnePow * ε p.2 * ε p'.2 : ℤˣ) : ℤ) : k) =
              (((D.parityForm (single i 1) (deg p.1 + deg p.2)).negOnePow : ℤˣ) : ℤ) := by
            rw [← Int.cast_mul, ← Units.val_mul, ← Int.cast_mul, ← Units.val_mul]
            congr 2
            simp only [CartanDatum.paritySign, h.degree_F hζ hD h0, hp, map_add, map_sub,
              Int.negOnePow_add, Int.negOnePow_sub]
            set u := (D.parityForm (deg p.1) (deg p.2)).negOnePow
            set v := (D.parityForm (deg p.1) (single i 1)).negOnePow
            set w := (D.parityForm (single i 1) (deg p.1)).negOnePow
            set z := (D.parityForm (single i 1) (deg p.2)).negOnePow
            calc u * v * ε p.1 * ε p'.2 * (u * ε p.1 * ε p.2) * (w * v) * (z * ε p.2 * ε p'.2) =
                w * z * ((u * u) * (v * v) * (ε p'.2 * ε p'.2) * (ε p.1 * ε p.1) *
                  (ε p.2 * ε p.2)) := by ac_rfl
              _ = _ := by simp only [Int.units_mul_self, mul_one]
          linear_combination ((ζ ^ (-D.form (single i 1) (deg p.1)) : kˣ) : k) *
            b.repr (genericAction D hζ V (QuantumGroup.F i) (b p.2)) p'.2 * hu
        · simp
    have hS' : S * S = 1 := by
      rw [hS, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      refine congrArg _ (funext fun p => ?_)
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
    have hCS : Commute C' S := by
      refine Matrix.ext fun p' p => ?_
      rw [hS, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]
      rcases eq_or_ne (C' p' p) 0 with h0 | h0
      · simp [h0]
      · rw [hdeg _ _ h0]
    have hCA : C * A = A * C := by
      rw [hC, hA, ← LinearMap.toMatrix_mul, ← LinearMap.toMatrix_mul,
        ((hR.commute_square hζ hD).1 i).eq]
    have e := congrArg (signTwist_o σ (D.paritySign deg ε)) hCA
    rw [map_mul, map_mul, ← hC', hA'] at e
    calc C' * A = C' * (A * S) * S := by rw [mul_assoc C', mul_assoc A, hS', mul_one]
      _ = A * S * C' * S := by rw [e]
      _ = A * C' := by rw [mul_assoc A, ← hCS.eq, mul_assoc A, mul_assoc C', hS', mul_one]
  -- compare on the products with a singular first factor
  have key : Matrix.toLin B B C' = c := by
    refine hV.ext hζ (fun i => genericAction D hζ V (QuantumGroup.F i))
      (fun i => squareF D hζ V i) (fun i => ?_)
      (fun i => ((hR.commute_square hζ hD).1 i).eq) fun μ v hv hE w => ?_
    · have e := congrArg (Matrix.toLin B B) (hF i).eq
      rwa [Matrix.toLin_mul B B B, Matrix.toLin_mul B B B, Matrix.toLin_toMatrix] at e
    have hv' := h.singular_mem μ v hv hE
    clear hv hE
    induction hv' using Submodule.span_induction generalizing w with
    | zero => simp
    | add x y _ _ hx hy => simp [add_tmul, hx, hy]
    | smul r x _ hx => simp [← smul_tmul', hx]
    | mem x hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      rw [← b.sum_repr w]
      simp only [tmul_sum, tmul_smul, map_sum, map_smul]
      refine Finset.sum_congr rfl fun a' _ => congrArg _ ?_
      have hcol : c (B (a, a')) = ((ζ ^ D.form (deg a) (deg a') : kˣ) : k) • B (a', a) := by
        simp only [B, hc, Module.Basis.tensorProduct_apply', LinearMap.comp_apply,
          hR.apply_of_highest hζ hD (h.mem_weightSpace a) ha (h.mem_weightSpace a'), map_smul,
          LinearEquiv.coe_coe, TensorProduct.comm_tmul,
          zpow_gcd_mul_weightExponent_rootHom hD hR.1]
      rw [← Module.Basis.tensorProduct_apply' b b (a, a'), Matrix.toLin_self]
      conv_rhs => rw [← B.sum_repr (c (B (a, a')))]
      refine Finset.sum_congr rfl fun q _ => congrArg (· • _) ?_
      rw [hC', signTwist_apply, hC, LinearMap.toMatrix_apply, hcol, map_smul, B.repr_self,
        Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
      split_ifs with hq
      · subst hq
        rw [mul_one, map_zpow_neg_one hσ, D.paritySign_swap_mul, ← mul_assoc, ← Int.cast_mul,
          ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one, one_mul]
      · simp
  rw [← LinearMap.toMatrix_toLin B B C', key]

end LusztigSpecialisation

end Canon

end
