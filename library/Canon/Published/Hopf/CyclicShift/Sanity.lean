import Canon.Published.Hopf.CyclicShift
import Canon.Lemmas.Hopf.Integral
import Canon.Lemmas.Hopf.Sweedler
import Canon.Lemmas.RefHopf.FirstFormula
import Canon.RingTheory.HopfAlgebra.FrobeniusSchur.Sanity
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.RepresentationTheory.Invariants

/-!
# Tests for the cyclic shift on the invariants of a tensor power

* The invariants of a representation of a group algebra are the vectors fixed by the group. The
  group `{1, -1}`, acting on the rational numbers by multiplication, has none but zero.
* The `m`-th power of the shift of the invariants of `V^{⊗m}` is the identity.
* For a semisimple Hopf algebra over an algebraically closed field of characteristic zero its trace
  is the `m`-th Frobenius–Schur indicator.  For the two-dimensional representation of the quaternion
  group and `m = 2` this is `-1`.
* For the ground field as a Hopf algebra all tensors are invariant; the first factor of a tensor
  with three factors goes to the last place.
* For Sweedler's Hopf algebra, whose antipode is not an involution, the flip of an invariant of the
  square of the regular representation need not be invariant.
-/

namespace Published.Hopf.CyclicShiftSanity

open Coalgebra HopfAlgebra PiTensorProduct RefAgreement.Hopf
open scoped TensorProduct

section General

variable {R A V : Type*} [CommSemiring R] [Semiring A] [HopfAlgebra R A]
  [AddCommMonoid V] [Module R V]

/-- The rotation of `m` places has an order that divides `m`. -/
theorem finRotate_pow (m : ℕ) : finRotate m ^ m = 1 := by
  match m with
  | 0 => exact Subsingleton.elim _ _
  | 1 => exact Subsingleton.elim _ _
  | n + 2 =>
    have h := (isCycle_finRotate (n := n)).orderOf
    rw [support_finRotate, Finset.card_univ, Fintype.card_fin] at h
    exact orderOf_dvd_iff_pow_eq_one.1 h.dvd

/-- The shift on a product tensor. -/
theorem cyclicShift_tprod {m : ℕ} (f : Fin m → V) :
    cyclicShift R V m (tprod R f) = tprod R fun i => f (finRotate m i) :=
  Hopf.cyclicShift_tprod f

/-- The `m`-th power of the shift of the invariants of `V^{⊗m}` is the identity. -/
theorem pow_eq_one (hA : Hopf.IsInvolutory R A) (ρ : A →ₐ[R] Module.End R V) (m : ℕ) :
    cyclicShiftOnInvariants hA ρ m ^ m = 1 := by
  have h : ∀ (k : ℕ) (f : Fin m → V), (cyclicShift R V m ^ k) (tprod R f) =
      tprod R fun i => f ((finRotate m ^ k) i) := by
    intro k
    induction k with
    | zero => intro f; simp
    | succ k ih =>
      intro f
      rw [pow_succ, Module.End.mul_apply, cyclicShift_tprod, ih]
      simp only [pow_succ', Equiv.Perm.mul_apply]
  have h1 : cyclicShift R V m ^ m = 1 := by
    ext f
    rw [LinearMap.compMultilinearMap_apply, LinearMap.compMultilinearMap_apply, h,
      Module.End.one_apply]
    exact congrArg _ (funext fun i => congrArg f (Equiv.congr_fun (finRotate_pow m) i))
  rw [cyclicShiftOnInvariants, Module.End.pow_restrict]
  ext x
  simp [h1]

end General

section Group

variable {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]

/-- The invariants of a representation of a group algebra are the vectors fixed by the group. -/
theorem invariants_asAlgebraHom (ρ : Representation k G V) :
    invariants ρ.asAlgebraHom = ρ.invariants := by
  ext v
  refine ⟨fun h g => ?_, fun h => ?_⟩
  · simpa using h (MonoidAlgebra.of k G g)
  · intro a
    induction a using MonoidAlgebra.induction_on with
    | of g => simpa using h g
    | add x y hx hy => rw [map_add, LinearMap.add_apply, hx, hy, map_add, add_smul]
    | smul c x hx => rw [map_smul, LinearMap.smul_apply, hx, map_smul, smul_assoc]

/-- The representation of the group `{1, -1}` on the rational numbers by multiplication. -/
def signRep : Representation ℚ ℤˣ ℚ where
  toFun u := ((u : ℤ) : ℚ) • 1
  map_one' := by simp
  map_mul' u w := by
    ext
    simp [mul_comm]

/-- **A representation without invariants.**  When the group `{1, -1}` acts on the rational numbers
by multiplication, no vector but zero is invariant. -/
theorem invariants_signRep : invariants signRep.asAlgebraHom = ⊥ := by
  rw [invariants_asAlgebraHom, eq_bot_iff]
  intro v hv
  have h : -v = v := by simpa [signRep] using hv (-1)
  rw [Submodule.mem_bot]
  linarith

end Group

section Indicator

/-- **The first formula for the Frobenius–Schur indicators.**  The `m`-th indicator of a
representation of a semisimple Hopf algebra is the trace of the shift on the invariants of the
`m`-th tensor power. -/
theorem trace_eq_frobeniusSchurIndicator {K H V : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    [Ring H] [HopfAlgebra K H] [IsSemisimpleRing H] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (hH : Hopf.IsInvolutory K H) (ρ : H →ₐ[K] Module.End K V) {m : ℕ}
    (hm : 1 ≤ m) :
    LinearMap.trace K _ (cyclicShiftOnInvariants hH ρ m) = Hopf.frobeniusSchurIndicator m ρ := by
  obtain ⟨_, e⟩ := Hopf.frobeniusSchurIndicator_eq_trace_restrict ρ hm
    (cyclicShift K V m) cyclicShift_tprod
    (invariants (Hopf.tensorPowerRep ρ m)) (fun _ => Iff.rfl)
  exact e.symm

/-- The hypothesis of the definition holds for every semisimple Hopf algebra over an algebraically
closed field of characteristic zero. -/
theorem isInvolutory_of_isSemisimpleRing {K H : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    [Ring H] [HopfAlgebra K H] [IsSemisimpleRing H] : Hopf.IsInvolutory K H :=
  have := Hopf.finiteDimensional_of_isSemisimpleRing K H
  Hopf.isInvolutory_of_isSemisimpleRing K H

/-- For the two-dimensional representation of the quaternion group the trace of the flip on the
invariants of the square is `-1`: the invariants are the multiples of one skew tensor. -/
theorem trace_quaternion (h : Hopf.IsInvolutory ℂ (MonoidAlgebra ℂ (QuaternionGroup 2))) :
    LinearMap.trace ℂ _ (cyclicShiftOnInvariants h
      Hopf.FrobeniusSchurSanity.quaternionRep.asAlgebraHom 2) = -1 := by
  have := Hopf.FrobeniusSchurSanity.neZero_card_examples.1
  rw [trace_eq_frobeniusSchurIndicator h _ one_le_two,
    Hopf.FrobeniusSchurSanity.indicator_quaternion]

end Indicator

section GroundField

/-- For the ground field as a Hopf algebra every tensor is invariant. -/
theorem invariants_ofId {R V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V] (m : ℕ) :
    invariants (Hopf.tensorPowerRep (Algebra.ofId R (Module.End R V)) m) = ⊤ :=
  eq_top_iff.2 fun x _ a => LinearMap.congr_fun
    ((Hopf.tensorPowerRep (Algebra.ofId R (Module.End R V)) m).commutes a) x

/-- The first factor goes to the last place: `e₀ ⊗ e₀ ⊗ e₁` goes to `e₀ ⊗ e₁ ⊗ e₀`. -/
theorem shift_three (h : Hopf.IsInvolutory ℚ ℚ)
    (x : invariants (Hopf.tensorPowerRep (Algebra.ofId ℚ (Module.End ℚ (Fin 2 → ℚ))) 3))
    (hx : (x : ⨂[ℚ]^3 (Fin 2 → ℚ)) = tprod ℚ ![Pi.single 0 1, Pi.single 0 1, Pi.single 1 1]) :
    (cyclicShiftOnInvariants h _ 3 x : ⨂[ℚ]^3 (Fin 2 → ℚ)) =
      tprod ℚ ![Pi.single 0 1, Pi.single 1 1, Pi.single 0 1] := by
  refine (congrArg (cyclicShift ℚ (Fin 2 → ℚ) 3) hx).trans
    ((cyclicShift_tprod _).trans (congrArg _ (funext fun i => ?_)))
  fin_cases i <;> rfl

end GroundField

section Sweedler

/-- An element of `A ⊗ A` acts on the square of the regular representation by multiplication. -/
theorem extTensorRep_lmul {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (t z : A ⊗[R] A) :
    Hopf.extTensorRep (Algebra.lmul R A) (Algebra.lmul R A) t z = t * z := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s u hs hu => simp only [map_add, LinearMap.add_apply, hs, hu, add_mul]
  | tmul a b =>
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add s u hs hu => simp only [map_add, hs, hu, mul_add]
    | tmul c d => simp

open Hopf.Sweedler in
/-- For Sweedler's Hopf algebra, whose antipode is not an involution, the flip does not map the
invariants of the square of the regular representation to themselves. -/
theorem exists_comm_not_mem_invariants :
    ∃ z ∈ invariants (Hopf.tensorRep (Algebra.lmul ℚ (Hopf.Sweedler ℚ))
        (Algebra.lmul ℚ (Hopf.Sweedler ℚ))),
      TensorProduct.comm ℚ (Hopf.Sweedler ℚ) (Hopf.Sweedler ℚ) z ∉
        invariants (Hopf.tensorRep (Algebra.lmul ℚ (Hopf.Sweedler ℚ))
          (Algebra.lmul ℚ (Hopf.Sweedler ℚ))) := by
  refine ⟨comul (x + gx), fun a => ?_, fun h => ?_⟩
  · rw [Hopf.tensorRep_eq_extTensorRep, extTensorRep_lmul, ← Bialgebra.comul_mul, ← map_smul]
    congr 1
    ext <;> simp
  · have h1 := congrArg (tensorCoeff coeffXLin coeffXLin) (h x)
    rw [Hopf.tensorRep_eq_extTensorRep, extTensorRep_lmul] at h1
    simp [mul_add, add_mul] at h1

end Sweedler

end Published.Hopf.CyclicShiftSanity
