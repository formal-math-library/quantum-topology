/-
The classical limit of the braid images of the generators.
-/
import Canon.Lemmas.FurtherTheory.ClassicalLimit.ClassicalForm
import Canon.Lemmas.QuantumGroup.RootVectorMap
import Canon.QuantumGroup.SymmetricPairClassical.Proofs.ClassicalBraid

/-!
# The classical limit of `T_w (E_j)`

The quantum factorials are units of the local ring at `q = 1`, so `T_w (E_j)` lies in `U_A`; the
specialisation sends it to `t_w (e_j)`.

* `QuantumGroup.Uq.braidImageE_mem_classicalForm`: `T_w (E_j)` lies in `U_A`.
* `QuantumGroup.Uq.IsQuotientSpecialisation.apply_braidImageE`: its image is `t_w (e_j)`.
* `QuantumGroup.exists_ringHom_ratFunc_complex`: `ℚ(q) → ℂ(q)`.
-/

noncomputable section

open Finsupp

namespace QuantumGroup

open FurtherTheory (classicalRing classicalEval)
open FurtherTheory.ClassicalLimit FurtherTheory.ClassicalLimit.Uq

/-- The embedding of `ℚ(q)` in `ℂ(q)`. -/
theorem exists_ringHom_ratFunc_complex :
    ∃ σ : RatFunc ℚ →+* RatFunc ℂ, σ RatFunc.X =
      (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero : RatFunc ℂ) := by
  refine ⟨RatFunc.liftRingHom ((algebraMap (Polynomial ℂ) (RatFunc ℂ)).comp
    (Polynomial.mapRingHom (algebraMap ℚ ℂ))) fun p hp => ?_, ?_⟩
  · rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
    exact RatFunc.algebraMap_ne_zero
      ((Polynomial.map_ne_zero_iff (algebraMap ℚ ℂ).injective).2 (nonZeroDivisors.ne_zero hp))
  · rw [← RatFunc.algebraMap_X, RatFunc.liftRingHom_algebraMap, RingHom.comp_apply,
      Polynomial.coe_mapRingHom, Polynomial.map_X, RatFunc.algebraMap_X, Units.val_mk0]

namespace Uq

variable {I : Type*} [DecidableEq I] (C : CartanDatum I)

/-- The root vector at the last letter, computed in `U_A`, and the units used for it. -/
theorem exists_classicalForm_braidImageE (w : List I) (j : I) :
    ∃ (v : classicalRingˣ) (e f g g' : I → classicalForm C),
      classicalEval (v : classicalRing) = 1 ∧
      (∀ i, (e i : Uq (RatFunc ℂ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)
        (RootDatum.rootLattice C)) = E _ _ _ i) ∧
      (∀ i, (f i : Uq (RatFunc ℂ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)
        (RootDatum.rootLattice C)) = F _ _ _ i) ∧
      (∀ i, (g i : Uq (RatFunc ℂ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)
        (RootDatum.rootLattice C)) = K _ _ _ (single i 1)) ∧
      (∀ i, (g' i : Uq (RatFunc ℂ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)
        (RootDatum.rootLattice C)) = K _ _ _ (single i (-1))) ∧
      (∀ (i : I) (n : ℕ), IsUnit (qFactorial (v ^ C.d i) n)) ∧
      (↑(rootVectorE v C e f g g' (w ++ [j]) ⟨w.length, by simp⟩ : classicalForm C) :
          Uq (RatFunc ℂ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) (RootDatum.rootLattice C)) =
        braidImageE (RatFunc ℂ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) C w j := by
  obtain ⟨x, hx, hx1⟩ := X_mem_classicalRing_one
  obtain ⟨y, hy, hy1⟩ := exists_inv_classicalRing x (by rw [hx1]; exact one_ne_zero)
  have hxy : x * y = 1 := Subtype.ext (by
    rw [MulMemClass.coe_mul, hy, hx, mul_inv_cancel₀ RatFunc.X_ne_zero]; rfl)
  let v : classicalRingˣ := ⟨x, y, hxy, by rw [mul_comm, hxy]⟩
  have hv : Units.map (algebraMap classicalRing (RatFunc ℂ)).toMonoidHom v =
      Units.mk0 RatFunc.X RatFunc.X_ne_zero := Units.ext hx
  have hfac : ∀ (i : I) (n : ℕ), IsUnit (qFactorial (v ^ C.d i) n) := by
    intro i n
    have h1 : Units.map classicalEval.toMonoidHom (v ^ C.d i) = 1 := by
      rw [map_pow, show Units.map classicalEval.toMonoidHom v = 1 from Units.ext hx1,
        one_pow]
    have h2 : classicalEval (qFactorial (v ^ C.d i) n) = (n.factorial : ℂ) :=
      (map_qFactorial (v ^ C.d i) classicalEval.toRingHom n).trans
        ((congrArg (fun u => qFactorial u n) h1).trans (qFactorial_one_unit n))
    obtain ⟨b, hb, -⟩ := exists_inv_classicalRing (qFactorial (v ^ C.d i) n)
      (by rw [h2]; exact Nat.cast_ne_zero.2 n.factorial_ne_zero)
    refine IsUnit.of_mul_eq_one b (Subtype.ext ?_)
    rw [MulMemClass.coe_mul, hb, mul_inv_cancel₀]
    · rfl
    · intro h0
      rw [show qFactorial (v ^ C.d i) n = 0 from Subtype.ext h0, map_zero] at h2
      exact (Nat.cast_ne_zero.2 n.factorial_ne_zero) h2.symm
  refine ⟨v, fun i => ⟨_, E_mem_classicalForm i⟩, fun i => ⟨_, F_mem_classicalForm i⟩,
    fun i => ⟨_, K_mem_classicalForm _⟩, fun i => ⟨_, K_mem_classicalForm _⟩, hx1,
    fun i => rfl, fun i => rfl, fun i => rfl, fun i => rfl, hfac, ?_⟩
  refine ((map_rootVectorE (classicalForm C).val v C _ _ _ _ _ _).trans ?_)
  refine (rootVectorE_baseChange (k' := RatFunc ℂ) v C hfac _ _ _ _ _ _).symm.trans ?_
  rw [hv]
  rfl

/-- `T_w (E_j)` lies in `U_A`. -/
theorem braidImageE_mem_classicalForm (w : List I) (j : I) :
    braidImageE (RatFunc ℂ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) C w j ∈ classicalForm C := by
  obtain ⟨v, e, f, g, g', -, -, -, -, -, -, h⟩ := exists_classicalForm_braidImageE C w j
  exact h ▸ SetLike.coe_mem _

variable {C} [Fintype I]

/-- The specialisation sends `K_i` and `K_i⁻¹` to `1`. -/
theorem _root_.FurtherTheory.ClassicalLimit.Uq.IsQuotientSpecialisation.apply_eq_one_of_coe_eq_K_single
    {sp : classicalForm C →+* C.Enveloping} (hsp : IsQuotientSpecialisation C sp) (i : I)
    {n : ℤ} (hn : n = 1 ∨ n = -1) {x : classicalForm C}
    (hx : (x : Uq (RatFunc ℂ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)
      (RootDatum.rootLattice C)) = K _ _ _ (single i n)) : sp x = 1 := by
  rw [← sub_eq_zero, ← map_one sp, ← map_sub]
  refine (hsp.2.2.2 _).2 ?_
  rcases hn with rfl | rfl
  · refine ⟨0, Pi.single i 1, ?_⟩
    rw [Finset.sum_eq_single i (fun b _ hb => by simp [Pi.single_eq_of_ne hb]) (by simp),
      Pi.single_eq_same, AddSubgroupClass.coe_sub, hx, OneMemClass.coe_one, mul_one,
      ZeroMemClass.coe_zero, smul_zero, zero_add]
  · refine ⟨0, Pi.single i (-⟨_, K_mem_classicalForm (single i (-1))⟩), ?_⟩
    rw [Finset.sum_eq_single i (fun b _ hb => by simp [Pi.single_eq_of_ne hb]) (by simp),
      Pi.single_eq_same, AddSubgroupClass.coe_sub, hx, OneMemClass.coe_one, NegMemClass.coe_neg,
      ZeroMemClass.coe_zero, smul_zero, zero_add, mul_neg, sub_mul, one_mul, K_mul_K,
      ← single_add, add_neg_cancel, single_zero, K_zero, neg_sub]

/-- **The specialisation sends `T_w (E_j)` to `t_w (e_j)`.** -/
theorem _root_.FurtherTheory.ClassicalLimit.Uq.IsQuotientSpecialisation.apply_braidImageE (hC : C.IsFiniteType)
    {sp : classicalForm C →+* C.Enveloping} (hsp : IsQuotientSpecialisation C sp) (w : List I)
    (j : I)
    (h : braidImageE (RatFunc ℂ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) C w j ∈
      classicalForm C) :
    sp ⟨_, h⟩ =
      CartanDatum.Enveloping.ι C (C.braidLieWord hC w (CartanMatrix.serreE C.cartan j)) := by
  obtain ⟨v, e, f, g, g', hv1, he, hf, hg, hg', hfac, hval⟩ :=
    exists_classicalForm_braidImageE C w j
  let : Algebra classicalRing ℂ := classicalEval.toRingHom.toAlgebra
  let : Algebra classicalRing C.Enveloping :=
    ((algebraMap ℂ C.Enveloping).comp classicalEval.toRingHom).toAlgebra'
      fun a x => Algebra.commutes (classicalEval a) x
  have : IsScalarTower classicalRing ℂ C.Enveloping :=
    IsScalarTower.of_algebraMap_eq fun a => rfl
  let ψ : classicalForm C →ₐ[classicalRing] C.Enveloping :=
    { sp with commutes' := fun a => hsp.2.1 a }
  have hunit : Units.map (algebraMap classicalRing ℂ).toMonoidHom v = 1 := Units.ext hv1
  have hψe : (fun i => ψ (e i)) = CartanDatum.Enveloping.e C :=
    funext fun i => ((hsp.2.2.1 i (e i)).1 (he i))
  have hψf : (fun i => ψ (f i)) = CartanDatum.Enveloping.f C :=
    funext fun i => ((hsp.2.2.1 i (f i)).2.1 (hf i))
  have hψg : (fun i => ψ (g i)) = fun _ => 1 :=
    funext fun i => hsp.apply_eq_one_of_coe_eq_K_single i (Or.inl rfl) (hg i)
  have hψg' : (fun i => ψ (g' i)) = fun _ => 1 :=
    funext fun i => hsp.apply_eq_one_of_coe_eq_K_single i (Or.inr rfl) (hg' i)
  rw [show (⟨_, h⟩ : classicalForm C) = rootVectorE v C e f g g' (w ++ [j]) ⟨w.length, by simp⟩
    from Subtype.ext hval.symm]
  change ψ (rootVectorE v C e f g g' (w ++ [j]) ⟨w.length, by simp⟩) = _
  rw [map_rootVectorE, hψe, hψf, hψg, hψg', ← rootVectorE_baseChange (k' := ℂ) v C hfac, hunit,
    rootVectorE, Classical.lift_foldr_braidSubst_eq_braidWord (C.braidAlgEquiv hC)
      (C.lift_braidSubst_eq_braidAlgEquiv hC), FreeAlgebra.lift_ι_apply, Sum.elim_inl,
    C.ι_braidLieWord, CartanDatum.Enveloping.e_eq]
  simp

end Uq

end QuantumGroup
