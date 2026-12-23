/-
Tests for the shift by two of a planar algebra.
-/
import Canon.Lemmas.PlanarAlgebra.TraceBasics
import Canon.PlanarAlgebra.PlanarHom.Sanity
import Canon.Published.PlanarAlgebra.Shift
import Canon.Published.PlanarAlgebra.Tensor.Sanity

/-!
# Tests for the shift by two of a planar algebra

The shift is determined by the tangles, and it commutes with the inclusions, which add a string on
the right. It moves the cup and the cap of the tangles `E i` by two strings. In the planar algebra
of tensors it is the tensor product with two identities on the left. If closed networks are scalars
and the closed loops are not zero, the shift is injective.
-/

namespace Published.PlanarAlgebra

namespace ShiftSanity

open PlanarAlgebraB

universe u v w

variable {L : ℕ → Type u} {K : Type w} {P : ℕ → Type v} [∀ k, Ring (P k)] {k : ℕ}

section CommRing

variable [CommRing K] [∀ k, Algebra K (P k)] {incl : ∀ k, P k →ₐ[K] P (k + 1)}
  (Φ : Presentation K L P incl)

/-- The shift is the only linear map that adds two strings on the left of every tangle. -/
theorem eq_shift {f : P k →ₗ[K] P (k + 2)}
    (h : ∀ T, f (Φ.toFun k (MonoidAlgebra.of K _ T)) =
      Φ.toFun (k + 2) (MonoidAlgebra.of K _ T.addStrandLeft.addStrandLeft)) :
    f = (shift Φ k).toLinearMap :=
  PlanarHomSanity.linearMap_ext Φ fun T => (h T).trans (shift_toFun Φ T).symm

/-- The shift commutes with the inclusions, which add strings on the right. -/
theorem shift_incl (x : P k) : shift Φ (k + 1) (incl k x) = incl (k + 2) (shift Φ k x) := by
  refine LinearMap.congr_fun (f := (shift Φ (k + 1)).toLinearMap ∘ₗ (incl k).toLinearMap)
    (g := (incl (k + 2)).toLinearMap ∘ₗ (shift Φ k).toLinearMap)
    (PlanarHomSanity.linearMap_ext Φ fun T => ?_) x
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, ← Φ.map_addStrand, shift_toFun]
  obtain ⟨w, hw, rfl⟩ := T.exists_ofWord
  rfl

/-- The shift moves the cup and the cap of each tangle `E i` by two strings. -/
theorem shift_jonesE {i : ℕ} (hi : 1 ≤ i) :
    shift Φ k (Φ.toFun k (MonoidAlgebra.of K _ (TangleB.jonesE k i))) =
      Φ.toFun (k + 2) (MonoidAlgebra.of K _ (TangleB.jonesE (k + 2) (i + 2))) := by
  rw [shift_toFun]
  congr 2
  unfold TangleB.jonesE
  by_cases h : i + 1 ≤ k
  · rw [dif_pos ⟨hi, h⟩, dif_pos ⟨by omega, by omega⟩]
    refine TangleB.ofWord_congr ?_ _ _
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
    simp +arith [Slice.cup, Slice.cap, Slice.shift]
  · rw [dif_neg (by omega), dif_neg (by omega)]
    rfl

/-- In the planar algebra of tensors the shift is the tensor product with two identities on the
left: the first two upper and lower indices agree. -/
theorem shift_tensorPlanarAlgebra (I : Type v) [Fintype I] [DecidableEq I] [Nonempty I]
    (B : Matrix (Fin k → I) (Fin k → I) K) (x y : Fin (k + 2) → I) :
    shift (tensorPlanarAlgebra K I) k B x y =
      if x 0 = y 0 ∧ x 1 = y 1 then B (fun i => x i.succ.succ) fun i => y i.succ.succ else 0 := by
  have h := congrArg (shift (tensorPlanarAlgebra K I) k)
    (TensorSanity.tensorPlanarAlgebra_box K I B)
  rw [shift_toFun, TensorSanity.tensorPlanarAlgebra_of] at h
  rw [← h, tangleTensor_addStrandLeft, tangleTensor_addStrandLeft,
    tangleTensor_box (L := TensorSanity.Tensors K I), ite_and]
  rfl

/-- The shift of a matrix unit with different indices has an entry `1` where only the last two of
the indices differ. -/
theorem shift_single :
    shift (tensorPlanarAlgebra ℤ (Fin 2)) 1 (Matrix.single ![0] ![1] 1) ![0, 0, 0] ![0, 0, 1] =
      1 := by
  rw [shift_tensorPlanarAlgebra]
  simp [Matrix.single, funext_iff]

end CommRing

section Field

variable [Field K] [∀ k, Algebra K (P k)] {incl : ∀ k, P k →ₐ[K] P (k + 1)}
  {Φ : Presentation K L P incl}

/-- The shift of a planar algebra is injective: the two strings can be closed to a loop. -/
theorem shift_injective (hΦ : Φ.IsPlanar) : Function.Injective (shift Φ k) := by
  obtain ⟨F, hF⟩ := Φ.exists_context (i := 0) (j := k + 2) (k := k) (U := [Slice.cap 0])
    (V := [Slice.cup 0]) (c := k + 2) ⟨Nat.zero_le k, rfl⟩ (Nat.zero_add _).le rfl
    ⟨Nat.le_add_left 2 k, rfl⟩
  have h : F ∘ₗ (shift Φ k).toLinearMap = Φ.loopParameter false • LinearMap.id := by
    refine PlanarHomSanity.linearMap_ext Φ fun T => ?_
    obtain ⟨w, hw, rfl⟩ := T.exists_ofWord
    have h2 : Valid false (k + 2) (w.map (Slice.shift 2)) (k + 2) := valid_shift_two hw
    have h3 : Valid false k (Slice.cap 0 :: Slice.cup 0 :: w) k :=
      ⟨Nat.zero_le k, Nat.le_add_left 2 k, hw⟩
    have h4 := IsotopicB.block_up_list (s' := false) [Slice.cup 0] (a' := 2) (b' := 0)
      ⟨Nat.le_refl 2, rfl⟩ w [Slice.cap 0] [] (by simpa [map_shift_zero] using h3)
    rw [map_shift_zero, List.append_nil, List.append_nil] at h4
    have h5 : shift Φ k (Φ.toFun k (MonoidAlgebra.of K _ (TangleB.ofWord w hw))) =
        Φ.wordValue (k + 2) (w.map (Slice.shift 2)) := by
      rw [shift_toFun, Φ.wordValue_of_valid h2]
      congr 2
      refine TangleB.ofWord_congr ?_ _ _
      simp +arith [Slice.shift]
    rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, h5, hF _ h2, map_shift_zero,
      List.append_assoc, ← Φ.wordValue_eq_of_isotopic h4]
    exact (Φ.wordValue_of_valid h3).trans
      (hΦ.toFun_ofWord_loop (u := []) (v := w) (i := 0) rfl hw (Nat.zero_le k) h3)
  intro x y hxy
  have hx := LinearMap.congr_fun h x
  have hy := LinearMap.congr_fun h y
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, hxy] at hx hy
  exact smul_right_injective _ (hΦ.loopParameter_ne_zero false) (hx.symm.trans hy)

end Field

end ShiftSanity

end Published.PlanarAlgebra
