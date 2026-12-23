import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.Doublet
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.WeightAdditive
import Canon.Other.Proofs.Knot.Tangle.BraidTangle
import Canon.Other.Proofs.QuantumGroup.Unrolled.Ribbon
import Canon.Other.Proofs.QuantumGroup.Unrolled.Typical
import Canon.Other.Proofs.QuantumInvariant.Evaluation
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# The weights of the tensor powers of the two-dimensional module

The weights of the powers combine through the Chebyshev polynomial `C n` to those of the
one-dimensional modules with the weights `n` and `-n`.

## Main definitions

* `Canon.UnrolledWeightModule.doubletPower`

## Main results

* `Canon.UnrolledWeightModule.sum_coeff_mul_weightDim_doubletPower`
-/

noncomputable section

open CategoryTheory MonoidalCategory Module Polynomial
open scoped TensorProduct

namespace Canon.UnrolledWeightModule

open UnrolledQuantumGroup

variable (r : ℕ) [r.AtLeastTwo]

/-- The tensor product of `j` two-dimensional modules, as the object of `j` strands. -/
abbrev doubletPower (j : ℕ) : UnrolledWeightModule r :=
  endsObject id (BraidWord.upEnds fun _ : Fin j => doublet r)

variable {r}

/-- `H` acts on a product of vectors as a derivation. -/
theorem H_tmul {X Y : UnrolledWeightModule r} (x : X.obj) (y : Y.obj) :
    (X ⊗ Y).obj.action H (x ⊗ₜ[ℂ] y) = X.obj.action H x ⊗ₜ[ℂ] y + x ⊗ₜ[ℂ] Y.obj.action H y := by
  show FinDimModule.tensorAction _ _ H (x ⊗ₜ[ℂ] y) = _
  simp [FinDimModule.tensorAction, Module.endTensorEndAlgHom_apply]

/-- The coordinates of a vector of the two-dimensional module. -/
def doubletCoord : (doublet r).obj →ₗ[ℂ] Fin 2 → ℂ := LinearMap.id

theorem doubletCoord_H (f : (doublet r).obj) (i : Fin 2) :
    doubletCoord ((doublet r).obj.action H f) i = doubletWeight i * doubletCoord f i := by
  show (lift doubletE doubletF (hwDiag 2 doubletWeight) (hwDiag 2 fun i => qPow r (doubletWeight i))
    (hwDiag 2 fun i => qPow r (-doubletWeight i)) (doublet_rel r) H) (doubletCoord f) i = _
  rw [lift_H, hwDiag_apply]

/-- A weight of the product with the two-dimensional module is one more or one less. -/
theorem weightDim_doublet_tensor (Y : UnrolledWeightModule r) (μ : ℂ) :
    weightDim (doublet r ⊗ Y) μ = weightDim Y (μ - 1) + weightDim Y (μ + 1) := by
  let e : (doublet r ⊗ Y).obj ≃ₗ[ℂ] (Fin 2 → Y.obj) :=
    (TensorProduct.comm ℂ (Fin 2 → ℂ) Y.obj).trans (TensorProduct.piScalarRight ℂ ℂ Y.obj (Fin 2))
  have he : ∀ (f : (doublet r).obj) (y : Y.obj) i, e (f ⊗ₜ[ℂ] y) i = doubletCoord f i • y :=
    fun f y i => by
      show TensorProduct.piScalarRight ℂ ℂ Y.obj (Fin 2) (y ⊗ₜ[ℂ] doubletCoord f) i = _
      simp [TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul]
  have hH : ∀ t i, e ((doublet r ⊗ Y).obj.action H t) i =
      doubletWeight i • e t i + Y.obj.action H (e t i) := fun t i => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb =>
      exact ((congrArg (fun z => e z i) (map_add _ a b)).trans
        (congrFun (map_add e _ _) i)).trans ((congrArg₂ (· + ·) ha hb).trans
          (by rw [map_add e a b, Pi.add_apply, smul_add, map_add]; abel))
    | tmul f y =>
      refine ((congrArg (fun z => e z i) (H_tmul f y)).trans
        (congrFun (map_add e _ _) i)).trans ?_
      rw [Pi.add_apply, he, he, he, doubletCoord_H, mul_smul, map_smul]
  let W : Fin 2 → Submodule ℂ Y.obj := fun i => weightSpace Y.obj (μ - doubletWeight i)
  have hmap : (weightSpace (doublet r ⊗ Y).obj μ).map e.toLinearMap = Submodule.pi Set.univ W := by
    ext g
    obtain ⟨t, rfl⟩ := e.surjective g
    simp only [Submodule.mem_map, LinearEquiv.coe_coe, e.injective.eq_iff, exists_eq_right,
      Submodule.mem_pi, Set.mem_univ, true_imp_iff, W, mem_weightSpace, sub_smul,
      eq_sub_iff_add_eq']
    rw [← e.injective.eq_iff, funext_iff]
    refine forall_congr' fun i => ?_
    rw [hH, map_smul e, Pi.smul_apply]
  rw [weightDim, ← LinearEquiv.finrank_map_eq e, hmap]
  let q : Submodule.pi Set.univ W ≃ₗ[ℂ] (W 0 × W 1) :=
    { toFun := fun g => (⟨g.1 0, g.2 0 trivial⟩, ⟨g.1 1, g.2 1 trivial⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun p => ⟨![p.1.1, p.2.1], fun i _ => by
        fin_cases i
        · exact p.1.2
        · exact p.2.2⟩
      left_inv := fun g => Subtype.ext (funext fun i => by fin_cases i <;> rfl)
      right_inv := fun p => rfl }
  rw [q.finrank_eq, finrank_prod, show μ + 1 = μ - -1 by ring]
  rfl

/-- The one-dimensional module with weight `k r`. -/
theorem weightDim_lineModule (k : ℤ) (μ : ℂ) :
    weightDim (lineModule r k) μ = if μ = k * r then 1 else 0 := by
  classical
  have hH : ∀ x : (lineModule r k).obj,
      (lineModule r k).obj.action H x = ((k : ℂ) * r) • x := fun x => by
    show algebraMap ℂ (Module.End ℂ ℂ) (lineCharacter r k H) x = _
    exact (Module.algebraMap_end_apply (R := ℂ) (S := ℂ) (M := ℂ) _ _).trans
      (congrArg (· • (show ℂ from x)) (by simp [lineCharacter]))
  split_ifs with h
  · have e : weightSpace (lineModule r k).obj μ = ⊤ :=
      eq_top_iff.2 fun x _ => mem_weightSpace.2 (h ▸ hH x)
    rw [weightDim, e, finrank_top]
    exact finrank_self ℂ
  · refine Submodule.finrank_eq_zero.2 ((Submodule.eq_bot_iff _).2 fun x hx => ?_)
    have h1 : ((k : ℂ) * r - μ) • x = 0 := by
      rw [sub_smul, ← hH, mem_weightSpace.1 hx, sub_self]
    exact (smul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 (Ne.symm h))

/-- The unit has the weight zero alone. -/
theorem weightDim_doubletPower_zero (μ : ℂ) :
    weightDim (doubletPower r 0) μ = if μ = 0 then 1 else 0 := by
  classical
  have hH : ∀ x : (doubletPower r 0).obj, (doubletPower r 0).obj.action H x = (0 : ℂ) • x :=
    fun x => by
      show algebraMap ℂ (Module.End ℂ ℂ)
        (Coalgebra.counit (H : UnrolledQuantumGroup.Carrier r)) x = _
      simp
      rfl
  split_ifs with h
  · have e : weightSpace (doubletPower r 0).obj μ = ⊤ :=
      eq_top_iff.2 fun x _ => mem_weightSpace.2 (h ▸ hH x)
    rw [weightDim, e, finrank_top]
    exact finrank_self ℂ
  · refine Submodule.finrank_eq_zero.2 ((Submodule.eq_bot_iff _).2 fun x hx => ?_)
    have h1 : μ • x = 0 := by rw [← mem_weightSpace.1 hx, hH, zero_smul]
    exact (smul_eq_zero.1 h1).resolve_left h

theorem weightDim_doubletPower_succ (j : ℕ) (μ : ℂ) :
    weightDim (doubletPower r (j + 1)) μ =
      weightDim (doubletPower r j) (μ - 1) + weightDim (doubletPower r j) (μ + 1) :=
  weightDim_doublet_tensor (doubletPower r j) μ

/-- The sum of the two neighbours. -/
def neighbourSum : Module.End ℂ (ℂ → ℂ) where
  toFun f μ := f (μ - 1) + f (μ + 1)
  map_add' f g := funext fun μ => by simp only [Pi.add_apply]; ring
  map_smul' c f := funext fun μ => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- The indicator of a weight. -/
def weightIndicator (a μ : ℂ) : ℂ :=
  haveI := Classical.decEq ℂ
  if μ = a then 1 else 0

theorem neighbourSum_weightIndicator (a : ℂ) :
    neighbourSum (weightIndicator a) = weightIndicator (a + 1) + weightIndicator (a - 1) :=
  funext fun μ => by
    classical
    simp only [neighbourSum, LinearMap.coe_mk, AddHom.coe_mk, weightIndicator, Pi.add_apply,
      sub_eq_iff_eq_add, eq_sub_iff_add_eq]

theorem aeval_neighbourSum_chebyshev : ∀ n : ℕ,
    aeval neighbourSum (Chebyshev.C ℂ (n : ℤ)) (weightIndicator 0) =
      weightIndicator (n : ℂ) + weightIndicator (-(n : ℂ))
  | 0 => by
    rw [Nat.cast_zero, Chebyshev.C_zero, show (2 : ℂ[X]) = 1 + 1 by norm_num, map_add, map_one,
      LinearMap.add_apply, Module.End.one_apply]
    simp
  | 1 => by simp [neighbourSum_weightIndicator]
  | n + 2 => by
    rw [show ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 by push_cast; rfl, Chebyshev.C_add_two,
      show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by push_cast; rfl, map_sub, map_mul, aeval_X,
      LinearMap.sub_apply, Module.End.mul_apply, aeval_neighbourSum_chebyshev (n + 1),
      aeval_neighbourSum_chebyshev n, map_add, neighbourSum_weightIndicator,
      neighbourSum_weightIndicator]
    push_cast
    ring_nf

theorem weightDim_doubletPower (j : ℕ) :
    (fun μ => (weightDim (doubletPower r j) μ : ℂ)) = (neighbourSum ^ j) (weightIndicator 0) := by
  induction j with
  | zero =>
    classical
    funext μ
    rw [weightDim_doubletPower_zero, pow_zero, Module.End.one_apply, weightIndicator]
    split_ifs <;> simp
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply, ← ih]
    funext μ
    rw [weightDim_doubletPower_succ]
    push_cast
    rfl

/-- **The powers of the two-dimensional module threaded by `C r` weigh as the two lines.** -/
theorem sum_coeff_mul_weightDim_doubletPower (μ : ℂ) :
    ∑ j ∈ Finset.range ((Chebyshev.C ℂ (r : ℤ)).natDegree + 1),
        (Chebyshev.C ℂ (r : ℤ)).coeff j * weightDim (doubletPower r j) μ =
      weightDim (lineModule r 1) μ + weightDim (lineModule r (-1)) μ := by
  classical
  have h := congrFun (aeval_neighbourSum_chebyshev r) μ
  rw [aeval_eq_sum_range, LinearMap.sum_apply, Finset.sum_apply] at h
  simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, ← weightDim_doubletPower (r := r)]
    at h
  rw [h, weightDim_lineModule, weightDim_lineModule, Pi.add_apply, weightIndicator, weightIndicator]
  simp only [Int.cast_one, one_mul, Int.cast_neg, neg_mul]
  split_ifs <;> simp

end Canon.UnrolledWeightModule
