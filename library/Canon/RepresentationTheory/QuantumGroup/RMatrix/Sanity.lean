import Canon.RepresentationTheory.QuantumGroup.RMatrix
import Canon.Lemmas.Braid.CoxeterBraidGroup
import Canon.RepresentationTheory.QuantumGroup.TuraevInvariant.Artin
import Canon.RepresentationTheory.QuantumGroup.YangBaxter.Sanity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

open TensorProduct PiTensorProduct QuantumGroup

namespace QuantumGroup.RMatrixSanity

/-- The unit `2 ∈ ℚˣ`, the value of `v` in the checks. -/
noncomputable def two : ℚˣ := Units.mk0 2 (by norm_num)

section Braid

variable {W : Type*} [AddCommGroup W] [Module ℚ W]

/-- The braiding `c = 2 · flip` of `W ⊗ W`, a solution of the Yang–Baxter equation. -/
noncomputable def twiceFlip : W ⊗[ℚ] W ≃ₗ[ℚ] W ⊗[ℚ] W :=
  (TensorProduct.comm ℚ W W).trans (LinearEquiv.smulOfUnit two)

theorem twiceFlip_tmul (x y : W) : twiceFlip (x ⊗ₜ[ℚ] y) = (2 : ℚ) • (y ⊗ₜ[ℚ] x) := by
  rw [twiceFlip, LinearEquiv.trans_apply, TensorProduct.comm_tmul]; rfl

theorem mulEquiv_tprod {a b : ℕ} (p : Fin a → W) (q : Fin b → W) :
    TensorPower.mulEquiv (tprod ℚ p ⊗ₜ[ℚ] tprod ℚ q) = tprod ℚ (Fin.append p q) :=
  TensorPower.tprod_mul_tprod ℚ p q

theorem tensorSquareEquiv_tmul (x y : W) :
    TensorPower.tensorSquareEquiv (x ⊗ₜ[ℚ] y) = tprod ℚ ![x, y] := by
  rw [TensorPower.tensorSquareEquiv, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    PiTensorProduct.subsingletonEquiv_symm_apply, PiTensorProduct.subsingletonEquiv_symm_apply,
    mulEquiv_tprod]
  congr 1; funext i; fin_cases i <;> rfl

theorem pairCongr_tprod (c : W ⊗[ℚ] W ≃ₗ[ℚ] W ⊗[ℚ] W) (a b : ℕ) (g : Fin (a + 2 + b) → W) :
    TensorPower.pairCongr c a b (tprod ℚ g) =
      TensorPower.mulEquiv (TensorPower.mulEquiv
        (tprod ℚ (fun i => g (Fin.castAdd b (Fin.castAdd 2 i))) ⊗ₜ[ℚ]
          TensorPower.tensorSquareEquiv (c (g (Fin.castAdd b (Fin.natAdd a 0)) ⊗ₜ[ℚ]
            g (Fin.castAdd b (Fin.natAdd a 1))))) ⊗ₜ[ℚ]
        tprod ℚ (fun j => g (Fin.natAdd (a + 2) j))) := by
  have hg : tprod ℚ g = TensorPower.mulEquiv (TensorPower.mulEquiv
      (tprod ℚ (fun i => g (Fin.castAdd b (Fin.castAdd 2 i))) ⊗ₜ[ℚ]
        TensorPower.tensorSquareEquiv (g (Fin.castAdd b (Fin.natAdd a 0)) ⊗ₜ[ℚ]
          g (Fin.castAdd b (Fin.natAdd a 1)))) ⊗ₜ[ℚ]
      tprod ℚ (fun j => g (Fin.natAdd (a + 2) j))) := by
    rw [tensorSquareEquiv_tmul, mulEquiv_tprod, mulEquiv_tprod]
    congr 1
    funext i
    induction i using Fin.addCases with
    | left j =>
      rw [Fin.append_left]
      induction j using Fin.addCases with
      | left k => rw [Fin.append_left]
      | right k => rw [Fin.append_right]; fin_cases k <;> rfl
    | right j => rw [Fin.append_right]
  rw [hg, TensorPower.pairCongr]
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, TensorProduct.congr_tmul,
    LinearEquiv.refl_apply]

/-- The first Artin generator of `B_3`. -/
def s0 : FreeGroup (Fin (3 - 1)) := FreeGroup.of ⟨0, by decide⟩

/-- The second Artin generator of `B_3`. -/
def s1 : FreeGroup (Fin (3 - 1)) := FreeGroup.of ⟨1, by decide⟩

/-- `τ(σ_1)(x ⊗ y ⊗ z) = c(x ⊗ y) ⊗ z = 2 · y ⊗ x ⊗ z`. -/
theorem tau_s0 (x y z : W) :
    braidWordHom twiceFlip 3 s0 (tprod ℚ ![x, y, z]) = (2 : ℚ) • tprod ℚ ![y, x, z] := by
  rw [s0, braidWordHom, FreeGroup.lift_apply_of, braidGeneratorAction,
    LinearEquiv.trans_apply, LinearEquiv.trans_apply, TensorPower.cast_tprod, pairCongr_tprod]
  simp only [twiceFlip_tmul, map_smul, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul',
    tensorSquareEquiv_tmul, mulEquiv_tprod, TensorPower.cast_tprod]
  congr 2; funext i; fin_cases i <;> rfl

/-- `τ(σ_2)(x ⊗ y ⊗ z) = x ⊗ c(y ⊗ z) = 2 · x ⊗ z ⊗ y`. -/
theorem tau_s1 (x y z : W) :
    braidWordHom twiceFlip 3 s1 (tprod ℚ ![x, y, z]) = (2 : ℚ) • tprod ℚ ![x, z, y] := by
  rw [s1, braidWordHom, FreeGroup.lift_apply_of, braidGeneratorAction,
    LinearEquiv.trans_apply, LinearEquiv.trans_apply, TensorPower.cast_tprod, pairCongr_tprod]
  simp only [twiceFlip_tmul, map_smul, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul',
    tensorSquareEquiv_tmul, mulEquiv_tprod, TensorPower.cast_tprod]
  congr 2; funext i; fin_cases i <;> rfl

/-- For `c = 2 · flip` on `W^{⊗3}`: `τ(σ_1)(x ⊗ y ⊗ z) = 2 · y ⊗ x ⊗ z` and
`τ(σ_2)(x ⊗ y ⊗ z) = 2 · x ⊗ z ⊗ y` — `c` acts on factors `i, i + 1`, so the value is not the
identity (nor the zero map, nor `c` placed on the wrong pair of factors).
Catalogue: qt-con-braid-group-representation-from-a-braiding-r-matrix-acting-o. -/
theorem braidGeneratorAction_twiceFlip (x y z : W) :
    braidGeneratorAction twiceFlip 3 ⟨0, by norm_num⟩ (tprod ℚ ![x, y, z]) =
        (2 : ℚ) • tprod ℚ ![y, x, z] ∧
      braidGeneratorAction twiceFlip 3 ⟨1, by norm_num⟩ (tprod ℚ ![x, y, z]) =
        (2 : ℚ) • tprod ℚ ![x, z, y] := by
  constructor <;>
  · rw [braidGeneratorAction, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
      TensorPower.cast_tprod, pairCongr_tprod]
    simp only [twiceFlip_tmul, map_smul, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul',
      tensorSquareEquiv_tmul, mulEquiv_tprod, TensorPower.cast_tprod]
    congr 2; funext i; fin_cases i <;> rfl

/-- Closed instance of `pairCongr` for `c = 2 · flip` on `W^{⊗3}`: `id^{⊗0} ⊗ c ⊗ id^{⊗1}`
sends `x ⊗ y ⊗ z` to `2 · y ⊗ x ⊗ z` and `id^{⊗1} ⊗ c ⊗ id^{⊗0}` sends it to `2 · x ⊗ z ⊗ y` —
not the identity, not the zero map, and not `c` on the wrong pair of factors.
Catalogue: qt-con-braid-group-representation-from-a-braiding-r-matrix-acting-o. -/
theorem pairCongr_twiceFlip (x y z : W) :
    TensorPower.pairCongr twiceFlip 0 1 (tprod ℚ ![x, y, z]) = (2 : ℚ) • tprod ℚ ![y, x, z] ∧
      TensorPower.pairCongr twiceFlip 1 0 (tprod ℚ ![x, y, z]) =
        (2 : ℚ) • tprod ℚ ![x, z, y] := by
  constructor <;>
  · rw [pairCongr_tprod]
    simp only [twiceFlip_tmul, map_smul, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul',
      tensorSquareEquiv_tmul, mulEquiv_tprod]
    congr 2; funext i; fin_cases i <;> rfl

/-- Closed instance of `tensorSquareEquiv` on the standard basis of `W = ℚ²`:
`e₀ ⊗ e₁ ↦ e₀ ⊗ e₁ ∈ W^{⊗2}` in that order (a swapped or zero value is excluded).
Catalogue: qt-con-braid-group-representation-from-a-braiding-r-matrix-acting-o. -/
theorem tensorSquareEquiv_single :
    TensorPower.tensorSquareEquiv
        ((Pi.single 0 1 : Fin 2 → ℚ) ⊗ₜ[ℚ] (Pi.single 1 1 : Fin 2 → ℚ)) =
      tprod ℚ ![(Pi.single 0 1 : Fin 2 → ℚ), Pi.single 1 1] :=
  tensorSquareEquiv_tmul _ _

/-- The braid relation `τ(σ_1)τ(σ_2)τ(σ_1) = τ(σ_2)τ(σ_1)τ(σ_2)` for the Yang–Baxter braiding
`c = 2 · flip`. -/
theorem tau_braid_relation :
    braidWordHom (twiceFlip (W := W)) 3 (s0 * s1 * s0) =
      braidWordHom twiceFlip 3 (s1 * s0 * s1) := by
  apply LinearEquiv.toLinearMap_injective
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro x
  have hx : x = ![x 0, x 1, x 2] := by funext i; fin_cases i <;> rfl
  simp only [LinearMap.compMultilinearMap_apply, LinearEquiv.coe_coe, map_mul,
    LinearEquiv.mul_apply]
  rw [hx]
  simp only [tau_s0, tau_s1, map_smul, smul_smul]

/-- The braid words of the Artin relations of `B_3` act trivially under `c = 2 · flip`. -/
theorem twiceFlip_braidRelations : ∀ r ∈ (CoxeterMatrix.A (3 - 1)).braidRelationsSet,
    braidWordHom (twiceFlip (W := W)) 3 r = 1 := by
  have h01 : CoxeterSystem.braidWord (CoxeterMatrix.A (3 - 1)) 0 1 = [1, 0, 1] := by decide
  have h10 : CoxeterSystem.braidWord (CoxeterMatrix.A (3 - 1)) 1 0 = [0, 1, 0] := by decide
  have h := tau_braid_relation (W := W)
  rw [s0, s1] at h
  rintro _ ⟨⟨i, i'⟩, rfl⟩
  rw [Function.uncurry_apply_pair, CoxeterMatrix.braidRelation, map_mul, map_inv,
    mul_inv_eq_one]
  fin_cases i <;> fin_cases i'
  · rfl
  · simpa [h01, h10, mul_assoc] using h.symm
  · simpa [h01, h10, mul_assoc] using h
  · rfl

/-- On `B_3`, `τ(σ_1)(x ⊗ y ⊗ z) = 2 · y ⊗ x ⊗ z` and `τ(σ_2)(x ⊗ y ⊗ z) = 2 · x ⊗ z ⊗ y` for
`c = 2 · flip`: the first generator acts on the first two tensor factors and the second on the
last two. The hypothesis is met by `twiceFlip_braidRelations`. -/
theorem braidGroupRepresentation_sigma
    (hc : ∀ r ∈ (CoxeterMatrix.A (3 - 1)).braidRelationsSet,
      braidWordHom (twiceFlip (W := W)) 3 r = 1) (x y z : W) :
    braidGroupRepresentation twiceFlip 3 hc (BraidGroup.sigma ⟨0, by decide⟩)
        (tprod ℚ ![x, y, z]) = (2 : ℚ) • tprod ℚ ![y, x, z] ∧
      braidGroupRepresentation twiceFlip 3 hc (BraidGroup.sigma ⟨1, by decide⟩)
        (tprod ℚ ![x, y, z]) = (2 : ℚ) • tprod ℚ ![x, z, y] :=
  ⟨tau_s0 x y z, tau_s1 x y z⟩

/-- For `c = 2 · flip`, the square of the first generator of `B_3` acts by the scalar `4`, not by
the identity: the representation does not factor through the symmetric group. -/
theorem braidGroupRepresentation_sigma_sq
    (hc : ∀ r ∈ (CoxeterMatrix.A (3 - 1)).braidRelationsSet,
      braidWordHom (twiceFlip (W := W)) 3 r = 1) (x y z : W) :
    braidGroupRepresentation twiceFlip 3 hc
        (BraidGroup.sigma ⟨0, by decide⟩ * BraidGroup.sigma ⟨0, by decide⟩)
        (tprod ℚ ![x, y, z]) = (4 : ℚ) • tprod ℚ ![x, y, z] := by
  rw [map_mul, LinearEquiv.mul_apply, (braidGroupRepresentation_sigma hc x y z).1, map_smul,
    (braidGroupRepresentation_sigma hc y x z).1, smul_smul]
  norm_num

private theorem mulEquiv_one_left {n : ℕ} (a : ⨂[ℚ]^n W) :
    TensorPower.mulEquiv (tprod ℚ (@Fin.elim0 W) ⊗ₜ[ℚ] a) =
      TensorPower.cast ℚ W (zero_add n).symm a := by
  apply (TensorPower.cast ℚ W (zero_add n)).injective
  simp only [TensorPower.cast_cast, TensorPower.cast_refl, LinearEquiv.refl_apply]
  exact TensorPower.one_mul a

private theorem mulEquiv_one_right {n : ℕ} (a : ⨂[ℚ]^n W) :
    TensorPower.mulEquiv (a ⊗ₜ[ℚ] tprod ℚ (@Fin.elim0 W)) =
      TensorPower.cast ℚ W (add_zero n).symm a := by
  apply (TensorPower.cast ℚ W (add_zero n)).injective
  simp only [TensorPower.cast_refl, LinearEquiv.refl_apply]
  have h := TensorPower.mul_one a
  simp only [TensorPower.cast_refl, LinearEquiv.refl_apply] at h
  exact h

private theorem conj_left {a n : ℕ} (ha : a = 0) (g : ⨂[ℚ]^n W ≃ₗ[ℚ] ⨂[ℚ]^n W)
    (w : ⨂[ℚ]^(a + n) W) :
    TensorPower.mulEquiv (TensorProduct.congr (LinearEquiv.refl ℚ (⨂[ℚ]^a W)) g
        (TensorPower.mulEquiv.symm w)) =
      TensorPower.cast ℚ W (by omega) (g (TensorPower.cast ℚ W (by omega) w)) := by
  subst ha
  have hw : TensorPower.mulEquiv.symm w =
      tprod ℚ (@Fin.elim0 W) ⊗ₜ[ℚ] TensorPower.cast ℚ W (zero_add n) w := by
    rw [LinearEquiv.symm_apply_eq, mulEquiv_one_left, TensorPower.cast_cast,
      TensorPower.cast_refl, LinearEquiv.refl_apply]
  rw [hw, TensorProduct.congr_tmul, LinearEquiv.refl_apply, mulEquiv_one_left]

private theorem conj_right {n b : ℕ} (hb : b = 0) (I : ⨂[ℚ]^n W ≃ₗ[ℚ] ⨂[ℚ]^n W)
    (w : ⨂[ℚ]^(n + b) W) :
    TensorPower.mulEquiv (TensorProduct.congr I (LinearEquiv.refl ℚ (⨂[ℚ]^b W))
        (TensorPower.mulEquiv.symm w)) =
      TensorPower.cast ℚ W (by omega) (I (TensorPower.cast ℚ W (by omega) w)) := by
  subst hb
  have hw : TensorPower.mulEquiv.symm w =
      TensorPower.cast ℚ W (add_zero n) w ⊗ₜ[ℚ] tprod ℚ (@Fin.elim0 W) := by
    rw [LinearEquiv.symm_apply_eq, mulEquiv_one_right, TensorPower.cast_cast,
      TensorPower.cast_refl, LinearEquiv.refl_apply]
  rw [hw, TensorProduct.congr_tmul, LinearEquiv.refl_apply, mulEquiv_one_right]

/-- Degenerate case `m = 2`: `τ(σ_1) = c` on `W^{⊗2} ≅ W ⊗ W`, for every braiding `c`. -/
theorem braidWordHom_two (c : W ⊗[ℚ] W ≃ₗ[ℚ] W ⊗[ℚ] W) :
    braidWordHom c 2 (FreeGroup.of ⟨0, by decide⟩) =
      TensorPower.tensorSquareEquiv.symm ≪≫ₗ c ≪≫ₗ TensorPower.tensorSquareEquiv := by
  ext w
  obtain ⟨z, rfl⟩ := TensorPower.tensorSquareEquiv.surjective w
  rw [braidWordHom, FreeGroup.lift_apply_of]
  simp only [braidGeneratorAction, TensorPower.pairCongr, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply]
  rw [conj_right (by norm_num)]
  simp only [LinearEquiv.trans_apply]
  rw [conj_left rfl]
  simp

/-- On two strands the hypothesis of `braidGroupRepresentation` holds for every linear
automorphism `c` of `W ⊗ W`: the presentation of `B_2` has no relator but the trivial one. -/
theorem braidWordHom_two_relations (c : W ⊗[ℚ] W ≃ₗ[ℚ] W ⊗[ℚ] W) :
    ∀ r ∈ (CoxeterMatrix.A (2 - 1)).braidRelationsSet, braidWordHom c 2 r = 1 := by
  rintro _ ⟨⟨i, i'⟩, rfl⟩
  rw [Function.uncurry_apply_pair, CoxeterMatrix.braidRelation, map_mul, map_inv,
    mul_inv_eq_one]
  fin_cases i
  fin_cases i'
  rfl

/-- On two strands every linear automorphism `c` of `W ⊗ W` gives a representation, since `B_2` is
free on one generator (`braidWordHom_two_relations`), and the generator acts by `c` itself, read
on `W^{⊗2}` through `W ⊗ W ≃ W^{⊗2}`. -/
theorem braidGroupRepresentation_two (c : W ⊗[ℚ] W ≃ₗ[ℚ] W ⊗[ℚ] W)
    (hc : ∀ r ∈ (CoxeterMatrix.A (2 - 1)).braidRelationsSet, braidWordHom c 2 r = 1) :
    braidGroupRepresentation c 2 hc (BraidGroup.sigma ⟨0, by decide⟩) =
      TensorPower.tensorSquareEquiv.symm ≪≫ₗ c ≪≫ₗ TensorPower.tensorSquareEquiv :=
  braidWordHom_two c

end Braid

section BraidGroupRepresentation

variable {F W : Type*} [Field F] [AddCommGroup W] [Module F W]

/-- The twisted flip `x ⊗ y ↦ f y ⊗ g x` of `W ⊗ W`, for linear automorphisms `f` and `g` of `W`. -/
noncomputable def twistedFlip (f g : W ≃ₗ[F] W) : W ⊗[F] W ≃ₗ[F] W ⊗[F] W :=
  (TensorProduct.comm F W W).trans (TensorProduct.congr f g)

theorem twistedFlip_tmul (f g : W ≃ₗ[F] W) (x y : W) :
    twistedFlip f g (x ⊗ₜ[F] y) = f y ⊗ₜ[F] g x := rfl

/-- The twisted flip of two commuting automorphisms satisfies the Yang–Baxter equation: both sides
send `x ⊗ y ⊗ z` to `f (f z) ⊗ f (g y) ⊗ g (g x)`. So it meets the hypothesis of
`braidGroupRepresentation` for every number of strands
(`braidGroupRepresentation_of_isYangBaxterOperator`). -/
theorem twistedFlip_isYangBaxterOperator (f g : W ≃ₗ[F] W) (hfg : ∀ x, f (g x) = g (f x)) :
    IsYangBaxterOperator (twistedFlip f g) := by
  unfold IsYangBaxterOperator
  refine TensorProduct.ext' fun x w => ?_
  induction w using TensorProduct.induction_on with
  | zero => simp only [TensorProduct.tmul_zero, map_zero]
  | add s t hs ht => simp only [TensorProduct.tmul_add, map_add, hs, ht]
  | tmul y z =>
    simp only [Module.End.mul_apply, LinearEquiv.conj_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, TensorProduct.assoc_symm_tmul, TensorProduct.assoc_tmul,
      LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, twistedFlip_tmul, hfg]

/-- The Artin generator `σ_i` of `B_m` goes to the operator `braidGeneratorAction c m i`, which is
`c` on the tensor factors `i` and `i + 1` and the identity on the others. -/
theorem braidGroupRepresentation_sigma_eq (c : W ⊗[F] W ≃ₗ[F] W ⊗[F] W) (m : ℕ)
    (hc : ∀ r ∈ (CoxeterMatrix.A (m - 1)).braidRelationsSet, braidWordHom c m r = 1)
    (i : Fin (m - 1)) :
    braidGroupRepresentation c m hc (BraidGroup.sigma i) = braidGeneratorAction c m i := rfl

/-- The generator `σ_i` of `B_m` acts by `c` on the tensor factors `i` and `i + 1` and by the
identity on the others, for every `m`: for the twisted flip `c (x ⊗ y) = f y ⊗ g x`, it sends a
pure tensor to the pure tensor with `f` of the entry `i + 1` in the place `i`, with `g` of the
entry `i` in the place `i + 1`, and with the other entries unchanged. The hypothesis is met for
every `m` when `f` and `g` commute (`twistedFlip_isYangBaxterOperator`). -/
theorem braidGroupRepresentation_sigma_tprod (f g : W ≃ₗ[F] W) (m : ℕ)
    (hc : ∀ r ∈ (CoxeterMatrix.A (m - 1)).braidRelationsSet,
      braidWordHom (twistedFlip f g) m r = 1) (i : Fin (m - 1)) (v : Fin m → W) :
    braidGroupRepresentation (twistedFlip f g) m hc (BraidGroup.sigma i) (tprod F v) =
      tprod F (Function.update
        (Function.update v ⟨i, by have := i.isLt; omega⟩ (f (v ⟨i + 1, by have := i.isLt; omega⟩)))
        ⟨i + 1, by have := i.isLt; omega⟩ (g (v ⟨i, by have := i.isLt; omega⟩))) := by
  change braidGeneratorAction (twistedFlip f g) m i (tprod F v) = _
  rw [TuraevBraid.braidGeneratorAction_tprod, twistedFlip_tmul, TuraevBraid.insertPair_tmul]
  rfl

/-- The linear automorphism `(a, b) ↦ (a, 2 b)` of `ℚ × ℚ`. -/
noncomputable def stretch : (ℚ × ℚ) ≃ₗ[ℚ] (ℚ × ℚ) :=
  LinearEquiv.prodCongr (LinearEquiv.refl ℚ ℚ) (LinearEquiv.smulOfUnit two)

/-- On two strands, for the braiding `c (x ⊗ y) = f y ⊗ x` of `ℚ² ⊗ ℚ²` with `f (a, b) = (a, 2 b)`:
the generator sends `e₁ ⊗ e₂` to `f e₂ ⊗ e₁ = 2 · e₂ ⊗ e₁`. The value tells `c` from its inverse
(`x ⊗ y ↦ y ⊗ f⁻¹ x`) and from `c` read on the two factors in the other order
(`x ⊗ y ↦ y ⊗ f x`), which both give `e₂ ⊗ e₁`. The hypothesis is met by
`braidWordHom_two_relations`. -/
theorem braidGroupRepresentation_two_twistedFlip
    (hc : ∀ r ∈ (CoxeterMatrix.A (2 - 1)).braidRelationsSet,
      braidWordHom (twistedFlip stretch (LinearEquiv.refl ℚ (ℚ × ℚ))) 2 r = 1) :
    braidGroupRepresentation (twistedFlip stretch (LinearEquiv.refl ℚ (ℚ × ℚ))) 2 hc
        (BraidGroup.sigma ⟨0, by decide⟩) (tprod ℚ ![((1, 0) : ℚ × ℚ), (0, 1)]) =
      tprod ℚ ![((0, 2) : ℚ × ℚ), (1, 0)] := by
  have h2 : (LinearEquiv.smulOfUnit two : ℚ ≃ₗ[ℚ] ℚ) 1 = 2 := by
    change ((two : ℚˣ) : ℚ) * 1 = 2
    rw [mul_one]
    rfl
  rw [braidGroupRepresentation_sigma_tprod]
  congr 1
  funext i
  fin_cases i <;> simp [stretch, h2]

/-- The representation is the only homomorphism from `B_m` with the prescribed values on the
Artin generators. -/
theorem braidGroupRepresentation_unique (c : W ⊗[F] W ≃ₗ[F] W ⊗[F] W) (m : ℕ)
    (hc : ∀ r ∈ (CoxeterMatrix.A (m - 1)).braidRelationsSet, braidWordHom c m r = 1)
    (τ : BraidGroup m →* (⨂[F]^m W ≃ₗ[F] ⨂[F]^m W))
    (hτ : ∀ i : Fin (m - 1), τ (BraidGroup.sigma i) = braidGeneratorAction c m i) :
    τ = braidGroupRepresentation c m hc :=
  PresentedGroup.ext fun i => hτ i

/-- A linear automorphism `c` of `W ⊗ W` that satisfies the Yang–Baxter equation meets the
hypothesis of `braidGroupRepresentation` for every number of strands, so that it defines a
representation of every braid group `B_m` on `W^{⊗m}`. -/
theorem braidGroupRepresentation_of_isYangBaxterOperator (c : W ⊗[F] W ≃ₗ[F] W ⊗[F] W)
    (h : IsYangBaxterOperator c) (m : ℕ) :
    ∃ hc : ∀ r ∈ (CoxeterMatrix.A (m - 1)).braidRelationsSet, braidWordHom c m r = 1,
      ∀ i : Fin (m - 1),
        braidGroupRepresentation c m hc (BraidGroup.sigma i) = braidGeneratorAction c m i :=
  ⟨TuraevBraid.yangBaxterArtin c h m, fun _ => rfl⟩

/-- Naturality: if a linear automorphism `e` of `W` is such that `e ⊗ e` commutes with `c`, then
`e^{⊗m}` commutes with the action of every braid. For the braiding of a module over a quantum
group this says that the braid group acts by module maps. -/
theorem braidGroupRepresentation_map_comm (c : W ⊗[F] W ≃ₗ[F] W ⊗[F] W) (e : W ≃ₗ[F] W)
    (he : Commute c.toLinearMap (TensorProduct.map e.toLinearMap e.toLinearMap)) (m : ℕ)
    (hc : ∀ r ∈ (CoxeterMatrix.A (m - 1)).braidRelationsSet, braidWordHom c m r = 1)
    (β : BraidGroup m) (v : ⨂[F]^m W) :
    braidGroupRepresentation c m hc β (PiTensorProduct.map (fun _ : Fin m => e.toLinearMap) v) =
      PiTensorProduct.map (fun _ : Fin m => e.toLinearMap)
        (braidGroupRepresentation c m hc β v) :=
  TuraevBraid.braidGroupRepresentation_commute c e he m hc β v

/-- For the `R`-matrix of an enhanced Yang–Baxter operator on a finite-dimensional space, the
representation is the Yang–Baxter representation `EnhancedYangBaxterOperator.braidRepresentation`
of the braid group in Artin's presentation, read through the isomorphism `BraidGroup.artinEquiv`
of the two presentations of the braid group. -/
theorem braidGroupRepresentation_eq_braidRepresentation {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (S : EnhancedYangBaxterOperator K V) (n : ℕ)
    (hc : ∀ r ∈ (CoxeterMatrix.A (n - 1)).braidRelationsSet, braidWordHom S.R n r = 1)
    (β : BraidGroup n) :
    braidGroupRepresentation S.R n hc β = S.braidRepresentation n (BraidGroup.artinEquiv n β) := by
  have h : braidGroupRepresentation S.R n hc =
      (S.braidRepresentation n).comp (BraidGroup.artinEquiv n).toMonoidHom := by
    refine PresentedGroup.ext fun i => ?_
    change braidWordHom S.R n (FreeGroup.of i) =
      S.braidRepresentation n (BraidGroup.artinEquiv n (BraidGroup.sigma i))
    rw [BraidGroup.artinEquiv_sigma, ← Braid.BraidGroup.mk_of,
      EnhancedYangBaxterSanity.braidRepresentation_mk_eq_braidWordHom]
  exact DFunLike.congr_fun h β

/-- The representation exists for every number of strands, with no hypothesis left, for the
twisted flip `c (x ⊗ y) = f y ⊗ g x` of two commuting linear automorphisms `f` and `g` of `W`:
`c` satisfies the Yang–Baxter equation (`twistedFlip_isYangBaxterOperator`), and the generator
`σ_i` of `B_m` sends a pure tensor to the pure tensor with `f` of the entry `i + 1` in the place
`i`, with `g` of the entry `i` in the place `i + 1`, and with the other entries unchanged. -/
theorem exists_braidGroupRepresentation_twistedFlip (f g : W ≃ₗ[F] W)
    (hfg : ∀ x, f (g x) = g (f x)) (m : ℕ) :
    ∃ hc : ∀ r ∈ (CoxeterMatrix.A (m - 1)).braidRelationsSet,
        braidWordHom (twistedFlip f g) m r = 1,
      ∀ (i : Fin (m - 1)) (v : Fin m → W),
        braidGroupRepresentation (twistedFlip f g) m hc (BraidGroup.sigma i) (tprod F v) =
          tprod F (Function.update
            (Function.update v ⟨i, by have := i.isLt; omega⟩
              (f (v ⟨i + 1, by have := i.isLt; omega⟩)))
            ⟨i + 1, by have := i.isLt; omega⟩ (g (v ⟨i, by have := i.isLt; omega⟩))) :=
  ⟨TuraevBraid.yangBaxterArtin _ (twistedFlip_isYangBaxterOperator f g hfg) m,
    fun i v => braidGroupRepresentation_sigma_tprod f g m _ i v⟩

/-- Example 2.5 of the source: on three strands the braid `σ_1 σ_2⁻¹ σ_1 σ_2⁻¹` goes to the
composite `(c ⊗ id)(id ⊗ c)⁻¹(c ⊗ id)(id ⊗ c)⁻¹`, in which the generators give the operators of
`c` on two neighbouring factors and their inverses give the inverse operators. -/
theorem braidGroupRepresentation_example (c : W ⊗[F] W ≃ₗ[F] W ⊗[F] W)
    (hc : ∀ r ∈ (CoxeterMatrix.A (3 - 1)).braidRelationsSet, braidWordHom c 3 r = 1) :
    braidGroupRepresentation c 3 hc
        (BraidGroup.sigma ⟨0, by decide⟩ * (BraidGroup.sigma ⟨1, by decide⟩)⁻¹ *
          BraidGroup.sigma ⟨0, by decide⟩ * (BraidGroup.sigma ⟨1, by decide⟩)⁻¹) =
      braidGeneratorAction c 3 ⟨0, by decide⟩ * (braidGeneratorAction c 3 ⟨1, by decide⟩)⁻¹ *
        braidGeneratorAction c 3 ⟨0, by decide⟩ * (braidGeneratorAction c 3 ⟨1, by decide⟩)⁻¹ := by
  simp only [map_mul, map_inv, braidGroupRepresentation_sigma_eq]

end BraidGroupRepresentation

section Example

variable {W : Type*} [AddCommGroup W] [Module ℚ W]

/-- For `c = 2 · flip`, the inverse of the second generator of `B_3` acts by `id ⊗ c⁻¹`: it sends
`x ⊗ y ⊗ z` to `2⁻¹ · x ⊗ z ⊗ y`. -/
theorem braidGroupRepresentation_sigma_inv
    (hc : ∀ r ∈ (CoxeterMatrix.A (3 - 1)).braidRelationsSet,
      braidWordHom (twiceFlip (W := W)) 3 r = 1) (x y z : W) :
    (braidGroupRepresentation twiceFlip 3 hc (BraidGroup.sigma ⟨1, by decide⟩))⁻¹
        (tprod ℚ ![x, y, z]) = (2⁻¹ : ℚ) • tprod ℚ ![x, z, y] := by
  have h' : braidGroupRepresentation twiceFlip 3 hc (BraidGroup.sigma ⟨1, by decide⟩)
      ((2⁻¹ : ℚ) • tprod ℚ ![x, z, y]) = tprod ℚ ![x, y, z] := by
    rw [map_smul, (braidGroupRepresentation_sigma hc x z y).2, smul_smul]
    norm_num
  rw [← h', ← LinearEquiv.mul_apply, inv_mul_cancel]
  rfl

/-- The value of Example 2.5 of the source for `c = 2 · flip`, whose braid relations on three
strands are proved in `twiceFlip_braidRelations`: the braid `σ_1 σ_2⁻¹ σ_1 σ_2⁻¹` sends
`x ⊗ y ⊗ z` to `y ⊗ z ⊗ x`. The scalars `2` and `2⁻¹` cancel; with `c` in the place of `c⁻¹` the
scalar would be `16`, and the composite in the opposite order gives `z ⊗ x ⊗ y`. -/
theorem braidGroupRepresentation_twiceFlip_example (x y z : W) :
    braidGroupRepresentation twiceFlip 3 twiceFlip_braidRelations
        (BraidGroup.sigma ⟨0, by decide⟩ * (BraidGroup.sigma ⟨1, by decide⟩)⁻¹ *
          BraidGroup.sigma ⟨0, by decide⟩ * (BraidGroup.sigma ⟨1, by decide⟩)⁻¹)
        (tprod ℚ ![x, y, z]) = tprod ℚ ![y, z, x] := by
  simp only [map_mul, map_inv, LinearEquiv.mul_apply]
  rw [braidGroupRepresentation_sigma_inv, map_smul,
    (braidGroupRepresentation_sigma _ x z y).1, smul_smul, map_smul,
    braidGroupRepresentation_sigma_inv, smul_smul, map_smul,
    (braidGroupRepresentation_sigma _ z y x).1, smul_smul]
  norm_num

end Example

end QuantumGroup.RMatrixSanity

