import Canon.Other.Proofs.Lemmas.Braid.Closure.Switch
import Canon.Other.Proofs.Lemmas.FiniteType.Skein.SwitchWordSum
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RMatrixAtOne

/-!
# Invariants of switched braid words

For a braid word in which some letters are governed by switches, the alternating sum over the
switches of Turaev's numbers of the module operator vanishes at `s = 1` to the order of the number
of switches.
-/

noncomputable section

open TensorProduct

namespace Canon

namespace EnhancedYangBaxterOperator

variable {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V] [Module.Free k V]
  [Module.Finite k V] (e : EnhancedYangBaxterOperator k V) {n : ℕ}

/-- The operator of a letter, corrected for the exponent sum. -/
def letterOperator (l : Fin (n - 1) × Bool) : Module.End k (⨂[k] _ : Fin n, V) :=
  pairMap (((e.a ^ (if l.2 then (-1 : ℤ) else 1) : kˣ) : k) •
    (if l.2 then e.R.toLinearMap else e.R.symm.toLinearMap)) (left_ne_right l.1)

omit [Module.Free k V] [Module.Finite k V] in
lemma pairMap_smul (c : k) (T : Module.End k (V ⊗[k] V)) {i j : Fin n} (h : i ≠ j) :
    pairMap (c • T) h = c • pairMap T h :=
  PiTensorProduct.ext (MultilinearMap.ext fun v => by simp)

omit [Module.Free k V] [Module.Finite k V] in
lemma pairMap_sub (S T : Module.End k (V ⊗[k] V)) {i j : Fin n} (h : i ≠ j) :
    pairMap (S - T) h = pairMap S h - pairMap T h :=
  PiTensorProduct.ext (MultilinearMap.ext fun v => by simp)

/-- Turaev's number of a word is the trace of the product of the letters. -/
lemma invariant_ofWord (w : BraidWord n) :
    e.invariant (BraidGroup.ofWord w) = ((e.b ^ n)⁻¹ : kˣ) *
      LinearMap.trace k (⨂[k] _ : Fin n, V)
        ((w.map e.letterOperator).prod * PiTensorProduct.map fun _ => e.μ.toLinearMap) := by
  have h : ∀ w : BraidWord n, ((e.a ^ (-(BraidGroup.exponentSum (BraidGroup.ofWord w)).toAdd) :
      kˣ) : k) • (e.braidRep n (BraidGroup.ofWord w) : Module.End k (⨂[k] _ : Fin n, V)) =
        (w.map e.letterOperator).prod := fun w => by
    induction w with
    | nil => simp
    | cons l w ih =>
      obtain ⟨i, c⟩ := l
      rw [List.map_cons, List.prod_cons, ← ih, BraidGroup.ofWord_cons,
          map_mul BraidGroup.exponentSum,
        map_mul (e.braidRep n),
        toAdd_mul, neg_add, zpow_add, Units.val_mul, Units.val_mul, letterOperator, pairMap_smul,
        smul_mul_smul_comm]
      congr 2
      · cases c <;> simp
      · cases c
        · simp [braidRep]
          rfl
        · simp
  rw [invariant, ← h w, smul_mul_assoc, map_smul, smul_eq_mul, Units.val_mul]
  ring

end EnhancedYangBaxterOperator

namespace LusztigSpecialisation

open regularAtOne

variable {I : Type*} [Fintype I] {D : CartanDatum I} {L : ℕ} {V : Type*} [AddCommGroup V]
  [Module (RatFunc ℚ) V] [Module (LusztigSpecialisation D (qVar ^ L)) V]
  [IsScalarTower (RatFunc ℚ) (LusztigSpecialisation D (qVar ^ L)) V]
  [FiniteDimensional (RatFunc ℚ) V] [IsSimpleModule (LusztigSpecialisation D (qVar ^ L)) V]

/-- The alternating sum over the switches vanishes at one to the order of their number. -/
theorem sum_powerset_invariant_mem (hL : L ≠ 0) (hD : D.IsFiniteType)
    (hV : IsTypeOne D (qVar ^ L) V) {word : List I}
    {e : EnhancedYangBaxterOperator (RatFunc ℚ) V}
    (he : IsModuleOperator D (qVar ^ L) qVar V word e) {n : ℕ} {ι : Type*} [DecidableEq ι]
    (l : List (Fin (n - 1) × Option ι × Bool)) (S : Finset ι) :
    ∑ U ∈ S.powerset, (-1 : ℤ) ^ U.card • e.invariant (BraidGroup.ofWord (switchedWord l U)) ∈
      multiples S.card := by
  classical
  obtain ⟨d, b, hstable, hwt⟩ := exists_lattice hL hD hV
  have := IsSimpleModule.nontrivial (LusztigSpecialisation D (qVar ^ L)) V
  have : Nonempty (Fin d) := b.index_nonempty
  obtain ⟨hop, hμ⟩ := moduleOperator_atOne b hstable hwt he
  set B := Basis.piTensorProduct (fun _ : Fin n => b)
  set f : Fin (n - 1) × Option ι × Bool →
      Option ι × (Bool → Module.End (RatFunc ℚ) (⨂[RatFunc ℚ] _ : Fin n, V)) :=
    fun g => (g.2.1, fun t => e.letterOperator (g.1, t ^^ g.2.2)) with hf
  have hJ := FiniteType.sum_powerset_switchedProd_mem (operatorMultiples B B)
    (one_mem_operatorMultiples B) (fun i j x hx y hy => mul_mem_operatorMultiples B hx hy)
    (l.map f) (fun g hg t => ?_) (fun g hg => ?_) S ∅ (Finset.disjoint_empty_right S)
  · have hprod : ∀ U, ((switchedWord l U).map e.letterOperator).prod =
        FiniteType.switchedProd (l.map f) U := fun U => by
      simp [switchedWord, FiniteType.switchedProd, hf, Function.comp_def]
    have hb : e.b = 1 := he.2.2
    simp only [e.invariant_ofWord, hb, one_pow, inv_one, Units.val_one, one_mul, hprod,
      ← map_zsmul, ← map_sum, ← smul_mul_assoc, ← Finset.sum_mul]
    simp only [Finset.empty_union] at hJ
    exact trace_mem_multiples B (mul_mem_operatorMultiples B (j := 0) hJ
      (map_mem_operatorMultiples b hμ))
  · obtain ⟨g, -, rfl⟩ := List.mem_map.1 hg
    exact pairMap_mem_operatorMultiples b (hop _).1 _
  · obtain ⟨g, -, rfl⟩ := List.mem_map.1 hg
    simp only [hf, EnhancedYangBaxterOperator.letterOperator,
      ← EnhancedYangBaxterOperator.pairMap_sub]
    refine pairMap_mem_operatorMultiples b ?_ _
    rw [← sub_sub_sub_cancel_right _ _ (TensorProduct.comm (RatFunc ℚ) V V).toLinearMap]
    exact sub_mem (hop _).2 (hop _).2

end LusztigSpecialisation

end Canon

end
