/-
Tests for clock and shift operators.
-/
import Canon.Published3.LinearAlgebra.WeylSystem
import Canon.Published3.Quantum.QuditGate.Sanity
import Mathlib.Algebra.Group.Submonoid.Finite
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.GroupTheory.NoncommPiCoprod
import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Tactic

/-!
# Tests for clock and shift operators
-/

namespace Published3

namespace WeylSystemSanity

open Module Published3.Quantum

variable {ι V : Type*} [AddCommGroup V] [Module ℂ V] {ζ : ℂ} {m : ℕ} {X Z : ι → End ℂ V}

variable [NeZero m]

/-- Operators that all commute are no clocks and shifts. -/
theorem not_isClockShiftSystem_one [Nontrivial V] [Nonempty ι] (hm : 2 ≤ m) :
    ¬ IsClockShiftSystem ζ m (1 : ι → End ℂ V) 1 := by
  intro h
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have h1 := congrArg (· v) (h.clock_mul_shift i)
  simp only [Pi.one_apply, mul_one, End.one_apply, LinearMap.smul_apply] at h1
  have h2 : (1 - ζ) • v = 0 := by rw [sub_smul, one_smul, ← h1, sub_self]
  have h3 : ζ = 1 := (sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right hv)).symm
  exact h.isPrimitiveRoot.ne_one hm h3

private theorem pow_val_add (hζ : ζ ^ m = 1) (x y : ZMod m) :
    ζ ^ (x + y).val = ζ ^ x.val * ζ ^ y.val := by
  rw [ZMod.val_add, ← pow_eq_pow_mod _ hζ, pow_add]

private theorem shift_apply [Fintype ι] [DecidableEq ι] (ψ : AddChar (ZMod m) ℂ) (i : ι)
    (f : (ι → ZMod m) → ℂ) (a : ι → ZMod m) :
    Matrix.toLin' ((HZXSumGate.shift i).matrix ψ) f a = f (a - Pi.single i 1) := by
  have h : ∀ b, a = Function.update b i (b i + 1) ↔ a - Pi.single i 1 = b := fun b => by
    have : Function.update b i (b i + 1) = b + Pi.single i 1 := by
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    rw [this, sub_eq_iff_eq_add]
  rw [Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  simp [QuditGateSanity.shift_matrix_apply, h]

private theorem clock_apply [Fintype ι] [DecidableEq ι] (ψ : AddChar (ZMod m) ℂ) (i : ι)
    (f : (ι → ZMod m) → ℂ) (a : ι → ZMod m) :
    Matrix.toLin' ((HZXSumGate.clock i).matrix ψ) f a = ψ (a i) * f a := by
  have h : (HZXSumGate.clock i).matrix ψ = Matrix.diagonal fun a => ψ (a i) := by
    ext x y
    have h : x = y ↔ (∀ j, j ≠ i → x j = y j) ∧ x i = y i := by
      refine ⟨fun h => by simp [h], fun h => funext fun j => ?_⟩
      by_cases hj : j = i
      · exact hj ▸ h.2
      · exact h.1 j hj
    simp only [HZXSumGate.matrix, onQudit, clockMatrix, Matrix.of_apply, Matrix.diagonal_apply, h,
      ite_and]
  rw [h, Matrix.toLin'_apply, Matrix.mulVec_diagonal]

/-- The gates `X` and `Z` of a register of qudits satisfy Weyl's relations. -/
theorem isClockShiftSystem_gates [Fintype ι] [DecidableEq ι] {ψ : AddChar (ZMod m) ℂ}
    (hψ : IsPrimitiveRoot (ψ 1) m) :
    IsClockShiftSystem (ψ 1) m (fun i : ι => Matrix.toLin' ((HZXSumGate.shift i).matrix ψ))
      fun i => Matrix.toLin' ((HZXSumGate.clock i).matrix ψ) := by
  have hs : ∀ (i : ι) (k : ℕ) f a, (Matrix.toLin' ((HZXSumGate.shift i).matrix ψ) ^ k) f a =
      f (a - Pi.single i (k : ZMod m)) := by
    intro i k
    induction k with
    | zero => simp
    | succ k ih =>
      intro f a
      rw [pow_succ, End.mul_apply, ih, shift_apply, Nat.cast_succ, Pi.single_add, sub_sub]
  have hc : ∀ (i : ι) (k : ℕ) f a,
      (Matrix.toLin' ((HZXSumGate.clock i).matrix ψ) ^ k) f a = ψ (a i) ^ k * f a := by
    intro i k
    induction k with
    | zero => simp
    | succ k ih =>
      intro f a
      rw [pow_succ, End.mul_apply, ih, clock_apply, pow_succ, mul_assoc]
  refine ⟨hψ, fun i => ?_, fun i => ?_, fun i j => ?_, fun i j => ?_, fun i => ?_,
    fun i j hij => ?_⟩ <;> refine LinearMap.ext fun f => funext fun a => ?_
  · rw [hs, ZMod.natCast_self, Pi.single_zero, sub_zero, End.one_apply]
  · rw [hc, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
      AddChar.map_zero_eq_one, one_mul, End.one_apply]
  · simp only [End.mul_apply, shift_apply, sub_right_comm]
  · simp only [End.mul_apply, clock_apply, mul_left_comm]
  · simp only [End.mul_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, shift_apply,
      clock_apply, Pi.sub_apply, Pi.single_eq_same]
    rw [← mul_assoc, ← AddChar.map_add_eq_mul, add_sub_cancel]
  · simp only [End.mul_apply, shift_apply, clock_apply, Pi.sub_apply, Pi.single_eq_of_ne hij,
      sub_zero]

private theorem exists_shiftHom [Fintype ι] [DecidableEq ι] (h : IsClockShiftSystem ζ m X Z) :
    ∃ S : (ι → Multiplicative (ZMod m)) →* End ℂ V,
      ∀ i x, S (Pi.mulSingle i x) = X i ^ x.toAdd.val := by
  let φ : ι → Multiplicative (ZMod m) →* End ℂ V := fun i =>
    { toFun := fun x => X i ^ x.toAdd.val
      map_one' := by simp
      map_mul' := fun x y => by
        rw [toAdd_mul, ZMod.val_add, ← pow_eq_pow_mod _ (h.shift_pow i), pow_add] }
  have hφ : Pairwise fun i j => ∀ x y, Commute (φ i x) (φ j y) := fun i j _ x y =>
    (h.shift_comm i j).pow_pow _ _
  exact ⟨MonoidHom.noncommPiCoprod φ hφ, MonoidHom.noncommPiCoprod_mulSingle φ⟩

private theorem clock_mul_shiftHom [Fintype ι] [DecidableEq ι] (h : IsClockShiftSystem ζ m X Z)
    {S : (ι → Multiplicative (ZMod m)) →* End ℂ V}
    (hS : ∀ i x, S (Pi.mulSingle i x) = X i ^ x.toAdd.val) (i : ι)
    (x : ι → Multiplicative (ZMod m)) :
    Z i * S x = ζ ^ (x i).toAdd.val • (S x * Z i) := by
  have hζ := h.isPrimitiveRoot.pow_eq_one
  let H : Submonoid (ι → Multiplicative (ZMod m)) :=
    { carrier := {x | Z i * S x = ζ ^ (x i).toAdd.val • (S x * Z i)}
      one_mem' := by simp
      mul_mem' := fun {x y} hx hy => by
        simp only [Set.mem_ofPred_eq] at hx hy ⊢
        rw [map_mul, ← mul_assoc, hx, smul_mul_assoc, mul_assoc, hy, mul_smul_comm, smul_smul,
          Pi.mul_apply, toAdd_mul, pow_val_add hζ, mul_assoc] }
  refine Submonoid.pi_mem_of_mulSingle_mem (H := H) x fun j => ?_
  change Z i * S _ = ζ ^ ((Pi.mulSingle j (x j) : ι → Multiplicative (ZMod m)) i).toAdd.val •
    (S _ * Z i)
  rw [hS]
  by_cases hij : i = j
  · subst hij
    rw [Pi.mulSingle_eq_same]
    generalize (x i).toAdd.val = k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, h.clock_mul_shift, mul_smul_comm,
        smul_smul, pow_succ, mul_assoc]
  · rw [Pi.mulSingle_eq_of_ne hij]
    simpa using ((h.clock_shift_comm i j hij).pow_right _).eq

private theorem exists_joint [FiniteDimensional ℂ V] [Nontrivial V]
    (h : IsClockShiftSystem ζ m X Z) :
    ∃ v : V, v ≠ 0 ∧ ∃ c : ι → ZMod m, ∀ i, Z i v = ζ ^ (c i).val • v := by
  have hs : ∀ i, (Z i).IsFinitelySemisimple := fun i =>
    Module.End.isFinitelySemisimple_iff_isSemisimple.2
      (Module.End.isSemisimple_of_squarefree_aeval_eq_zero (p := Polynomial.X ^ m - 1)
        (Polynomial.X_pow_sub_one_separable_iff.2 (NeZero.ne _)).squarefree
        (by simp [h.clock_pow i]))
  have ht := Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute
    Z (fun i j _ => h.clock_comm i j) fun i => Module.End.iSup_maxGenEigenspace_eq_top (Z i)
  obtain ⟨χ, hχ⟩ : ∃ χ : ι → ℂ, ⨅ i, (Z i).maxGenEigenspace (χ i) ≠ ⊥ := by
    by_contra! hn
    simp only [hn, iSup_bot] at ht
    exact bot_ne_top ht
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hχ
  have hv : ∀ i, Z i v = χ i • v := fun i => by
    have := (Submodule.mem_iInf _).1 hv i
    rwa [(hs i).maxGenEigenspace_eq_eigenspace, Module.End.mem_eigenspace_iff] at this
  have hχ : ∀ i, ∃ c : ZMod m, ζ ^ c.val = χ i := fun i => by
    have hp : ∀ k : ℕ, (Z i ^ k) v = χ i ^ k • v := fun k => by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, hv, smul_smul, pow_succ]
    have h1 := hp m
    rw [h.clock_pow, Module.End.one_apply] at h1
    have h2 : χ i ^ m = 1 := by
      have : (χ i ^ m - 1) • v = 0 := by rw [sub_smul, one_smul, ← h1, sub_self]
      exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_right hv0)
    obtain ⟨j, hj, hj'⟩ := h.isPrimitiveRoot.eq_pow_of_pow_eq_one h2
    exact ⟨j, by rw [ZMod.val_natCast_of_lt hj, hj']⟩
  choose c hc using hχ
  exact ⟨v, hv0, c, fun i => by rw [hv, hc]⟩

/-- **The theorem of Stone and von Neumann.** A system of clocks and shifts on a space of dimension
`m ^ n`, for `n` degrees of freedom of `m` levels each, is the usual one in a basis indexed by the
levels. -/
theorem exists_basis [Fintype ι] [DecidableEq ι] (h : IsClockShiftSystem ζ m X Z)
    (hV : finrank ℂ V = m ^ Fintype.card ι) :
    ∃ b : Basis (ι → ZMod m) ℂ V, (∀ i a, X i (b a) = b (a + Pi.single i 1)) ∧
      ∀ i a, Z i (b a) = ζ ^ (a i).val • b a := by
  have hpos : 0 < finrank ℂ V := hV ▸ pow_pos (NeZero.pos m) _
  have := FiniteDimensional.of_finrank_pos hpos
  have := finrank_pos_iff.1 hpos
  have hζ := h.isPrimitiveRoot.pow_eq_one
  obtain ⟨S, hS⟩ := exists_shiftHom h
  obtain ⟨v, hv0, c, hv⟩ := exists_joint h
  let w : (ι → ZMod m) → V := fun a => S (fun i => .ofAdd (a i - c i)) v
  have hZ : ∀ i a, Z i (w a) = ζ ^ (a i).val • w a := fun i a => by
    have := congrArg (· v) (clock_mul_shiftHom h hS i fun i => .ofAdd (a i - c i))
    simp only [End.mul_apply, LinearMap.smul_apply, hv, map_smul, toAdd_ofAdd, smul_smul] at this
    rw [this, ← pow_val_add hζ, sub_add_cancel]
  have hX : ∀ i a, X i (w a) = w (a + Pi.single i 1) := fun i a => by
    have h1 : X i = S (Pi.mulSingle i (.ofAdd 1)) := by
      rw [hS, toAdd_ofAdd, ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod _ (h.shift_pow i), pow_one]
    change X i (S _ v) = S _ v
    rw [h1, ← End.mul_apply, ← map_mul]
    refine congrArg (fun x => S x v) (funext fun j => ?_)
    by_cases hj : j = i
    · subst hj
      rw [Pi.mul_apply, Pi.mulSingle_eq_same, ← ofAdd_add, Pi.add_apply, Pi.single_eq_same]
      ring_nf
    · simp [hj]
  have hw0 : ∀ a, w a ≠ 0 := fun a ha => hv0 (by
    have := congrArg (S (fun i => .ofAdd (c i - a i))) ha
    rw [map_zero, ← End.mul_apply, ← map_mul] at this
    rw [← this]
    refine (congrArg (· v) ((congrArg S (funext fun j => ?_)).trans (map_one S))).symm
    simp)
  have hw : LinearIndependent ℂ w := by
    have hi := (End.independent_iInf_maxGenEigenspace_of_forall_mapsTo Z fun i j φ =>
      End.mapsTo_maxGenEigenspace_of_comm (h.clock_comm j i) φ).comp
        (f := fun (a : ι → ZMod m) i => ζ ^ (a i).val) fun a b hab => funext fun i =>
          ZMod.val_injective m (h.isPrimitiveRoot.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
            (congrFun hab i))
    refine hi.linearIndependent _ (fun a => (Submodule.mem_iInf _).2 fun i => ?_) hw0
    exact End.mem_maxGenEigenspace _ _ _ |>.2 ⟨1, by simp [hZ]⟩
  refine ⟨basisOfLinearIndependentOfCardEqFinrank hw ?_, fun i a => ?_, fun i a => ?_⟩
  · rw [hV, Fintype.card_fun, ZMod.card]
  · simp [hX]
  · simp [hZ]

end WeylSystemSanity

end Published3
