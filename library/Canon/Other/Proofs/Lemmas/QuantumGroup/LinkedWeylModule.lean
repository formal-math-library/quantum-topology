import Canon.Other.Proofs.Lemmas.QuantumGroup.Linkage
import Canon.Other.Proofs.Lemmas.QuantumGroup.LowestWeightModule
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylTopWeight
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Simple Weyl modules

A Weyl module of highest weight `n` is simple when no other dominant weight below `n` is linked to
it. If the Weyl module of the dominant image of `-n` is simple as well, the two are contragredient
to each other and the first is the indecomposable tilting module of highest weight `n`.

## Main statements

* `Canon.LusztigSpecialisation.isSimpleModule_weylModule_of_linked`
* `Canon.LusztigSpecialisation.isHighestWeightTilting_weylModule_of_isSimpleModule`
-/

noncomputable section

open Finsupp TensorProduct Module CategoryTheory

namespace Canon.LusztigSpecialisation

open lusztigForm

section Simple

variable {I : Type*} [Fintype I] {D : CartanDatum I} {k : Type*} [Field k] [CharZero k] {ζ s : kˣ}
  {word : List I}

/-- A Weyl module of highest weight `n` is simple if `n` is the only dominant weight below `n` in
its dot orbit under the affine Weyl group. -/
theorem isSimpleModule_weylModule_of_linked (hD : D.IsFiniteType) (n : I → ℕ)
    (hs : s ^ D.weightDenominator = ζ)
    (hmono : ∀ ν : I → ℕ, ∃ (R : WeylModule D ζ n ⊗[k] WeylModule D ζ ν →ₗ[k]
        WeylModule D ζ n ⊗[k] WeylModule D ζ ν)
      (R' : WeylModule D ζ ν ⊗[k] WeylModule D ζ n →ₗ[k]
        WeylModule D ζ ν ⊗[k] WeylModule D ζ n),
      IsRMatrixAction D ζ s word (WeylModule D ζ n) (WeylModule D ζ ν) R ∧
      IsRMatrixAction D ζ s word (WeylModule D ζ ν) (WeylModule D ζ n) R' ∧
      ∀ h, Commute ((TensorProduct.comm k _ _).toLinearMap ∘ₗ R' ∘ₗ
          (TensorProduct.comm k _ _).toLinearMap ∘ₗ R :
            Module.End k (WeylModule D ζ n ⊗[k] WeylModule D ζ ν))
        (tensorPairAction _ _ (Coalgebra.comul (R := k) (A := LusztigSpecialisation D ζ) h)))
    (hn : ∀ (μ : I → ℤ) (x : I →₀ ℤ), D.weightLattice.IsDominant μ → 0 ≤ x →
      (fun i => (n i : ℤ)) = μ + D.weightLattice.rootHom x →
      (∃ a ∈ D.affineWeylGroup (orderOf (ζ ^ D.symmetriserGcd)),
        a ((fun i => (n i : ℤ)) + D.weylVector) = μ + D.weylVector) →
      μ = fun i => (n i : ℤ)) :
    IsSimpleModule (LusztigSpecialisation D ζ) (WeylModule D ζ n) := by
  have := finiteDimensional_weylModule (ζ := ζ) (n := n) hD
  have : Nontrivial (WeylModule D ζ n) := nontrivial_of_ne _ _ (weylVector_ne_zero D ζ n)
  refine isSimpleModule_iff _ _ |>.2 { eq_bot_or_eq_top := fun N => or_iff_not_imp_left.2 fun
    hN => ?_ }
  have : FiniteDimensional k N :=
    Module.Finite.of_injective (N.subtype.restrictScalars k) N.injective_subtype
  have : Nontrivial N := Submodule.nontrivial_iff_ne_bot.2 hN
  obtain ⟨ν, hν⟩ := ((isTypeOne_weylModule D ζ n).submodule N).exists_weight_ne_bot
  obtain ⟨μ, hμ, -⟩ := exists_isMaximalWeight hD hν
  obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff _).1 hμ.1
  have huV : (u : WeylModule D ζ n) ∈ weightSpace D ζ (WeylModule D ζ n) μ :=
    (mem_weightSpace_submodule N).1 hu
  have hu0' : (u : WeylModule D ζ n) ≠ 0 := fun e => hu0 (Subtype.ext e)
  obtain ⟨-, -, hweights⟩ := isGreatestWeight_weylModule (k := k) (ζ := ζ) (n := n) hD
  obtain ⟨x, hx, hxe⟩ := hweights μ ((Submodule.ne_bot_iff _).2 ⟨u, huV, hu0'⟩)
  have hlink := exists_affineWeyl_of_subquotient hD n hs hmono ⊥ N huV u.2
    (fun e => hu0' ((Submodule.mem_bot _).1 e)) fun δ hδ hne z hz hzN => by
      rw [Submodule.mem_bot]
      have hzN' : (⟨z, hzN⟩ : N) ∈ weightSpace D ζ N (μ + D.weightLattice.rootHom δ) :=
        (mem_weightSpace_submodule N).2 hz
      rw [hμ.2 δ hδ hne, Submodule.mem_bot] at hzN'
      exact congrArg Subtype.val hzN'
  rw [hn μ x hμ.isDominant hx hxe hlink, weightSpace_weylModule_top ζ hD] at huV
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 huV
  have hc0 : c ≠ 0 := fun h => hu0' (by rw [← hc, h, zero_smul])
  refine eq_top_iff.2 fun y _ => ?_
  obtain ⟨a, rfl⟩ := WeylModule.mk_surjective y
  rw [WeylModule.mk_eq_smul]
  refine N.smul_mem a ((Submodule.smul_mem_iff (N.restrictScalars k) hc0).1 ?_)
  exact hc ▸ u.2

end Simple

section Tilting

universe u

variable {I : Type} [Fintype I] {D : CartanDatum I} {k : Type u} [Field k] [CharZero k] {ζ : kˣ}

omit [Fintype I] in
/-- The dual of a simple module is simple. -/
theorem isSimpleModule_rightDual {g : LusztigSpecialisation D ζ} (hg : IsPivotalElement k g)
    (X : FinDimModule k (LusztigSpecialisation D ζ))
    (hX : IsSimpleModule (LusztigSpecialisation D ζ) X) :
    IsSimpleModule (LusztigSpecialisation D ζ)
      (Xᘁ : FinDimModule k (LusztigSpecialisation D ζ)) := by
  obtain ⟨e, he⟩ := isContragredientOf_self_rightDual X hg
  have : Nontrivial X := IsSimpleModule.nontrivial (LusztigSpecialisation D ζ) X
  have hnt : Nontrivial (Xᘁ : FinDimModule k (LusztigSpecialisation D ζ)) :=
    inferInstanceAs (Nontrivial (Module.Dual k X))
  refine isSimpleModule_iff _ _ |>.2 { eq_bot_or_eq_top := fun P => ?_ }
  have := isSimpleModule_iff (LusztigSpecialisation D ζ) X |>.1 hX
  rcases eq_bot_or_eq_top (IsContragredientOf.annihilatorIn he P) with h | h
  · refine .inr (eq_top_iff.2 fun φ _ => ?_)
    by_contra hφ
    obtain ⟨f, hf, hfP⟩ := Submodule.exists_dual_map_eq_bot_of_notMem
      (p := P.restrictScalars k) hφ inferInstance
    have hmem : e.symm f ∈ IsContragredientOf.annihilatorIn he P :=
      (IsContragredientOf.mem_annihilatorIn he).2 fun v hv => by
        rw [e.apply_symm_apply]
        exact (Submodule.mem_bot k).1 (hfP ▸ Submodule.mem_map_of_mem hv)
    rw [h, Submodule.mem_bot, LinearEquiv.map_eq_zero_iff] at hmem
    exact hf (by rw [hmem]; rfl)
  · refine .inl ((Submodule.eq_bot_iff _).2 fun v hv => ?_)
    refine Module.eval_apply_injective k (LinearMap.ext fun f => ?_)
    have := (IsContragredientOf.mem_annihilatorIn he).1 (h ▸ Submodule.mem_top (x := e.symm f)) v hv
    rw [e.apply_symm_apply] at this
    simpa using this

/-- A simple Weyl module is the indecomposable tilting module of its highest weight, provided the
Weyl module of each dominant image of `-n` is simple. -/
theorem isHighestWeightTilting_weylModule_of_isSimpleModule (hD : D.IsFiniteType) (n : I → ℕ)
    (hn : IsSimpleModule (LusztigSpecialisation D ζ) (WeylModule D ζ n))
    (hdual : ∀ m : I → ℕ, (∃ w ∈ D.weightLattice.weylGroup,
      w (-fun i => (n i : ℤ)) = fun i => (m i : ℤ)) →
      IsSimpleModule (LusztigSpecialisation D ζ) (WeylModule D ζ m)) :
    IsHighestWeightTilting D ζ (WeylModule D ζ n) n := by
  have := finiteDimensional_weylModule (ζ := ζ) (n := n) hD
  have hg := isPivotalElement_pivotalElement (k := k) (ζ := ζ) hD
  have hfin : ∀ m, Module.Finite k (WeylModule D ζ m) := fun m => finiteDimensional_weylModule hD
  let X : FinDimModule k (LusztigSpecialisation D ζ) :=
    FinDimModule.of k (LusztigSpecialisation D ζ) (WeylModule D ζ n)
  let Y : FinDimModule k (LusztigSpecialisation D ζ) := Xᘁ
  obtain ⟨m, ⟨w, hw, hwm⟩, η, -, -, hspan, -⟩ := exists_lowest_weight (ζ := ζ) hD n
  obtain ⟨hD', htop, hweights⟩ := isGreatestWeight_weylModule (k := k) (ζ := ζ) (n := n) hD
  set l : I → ℤ := fun i => (n i : ℤ)
  obtain ⟨φ, hφ0, hφ⟩ : ∃ φ : Module.Dual k X, φ ≠ 0 ∧
      ∀ ρ ≠ l, ∀ x ∈ weightSpace D ζ X ρ, φ x = 0 := by
    obtain ⟨u, -, hzero, hfix⟩ := (isTypeOne_weylModule D ζ n).exists_projection l
    obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one k (weylVector_ne_zero D ζ n)
    refine ⟨f ∘ₗ Algebra.lsmul k k (WeylModule D ζ n) u, fun h => ?_,
      fun ρ hρ x hx => (congrArg f (hzero ρ hρ x hx)).trans (map_zero f)⟩
    have h' : f (u • weylVector D ζ n) = 0 := LinearMap.congr_fun h (weylVector D ζ n)
    rw [hfix (WeylModule D ζ n) _ (weylVector_mem_weightSpace (D := D) (ζ := ζ) (n := n)), hf] at h'
    exact one_ne_zero h'
  have hy : (show Y from φ) ∈ weightSpace D ζ Y (-l) :=
    mem_weightSpace_rightDual (X := X) (isTypeOne_weylModule D ζ n) hφ
  have hF : ∀ i r, r ≠ 0 → ofForm D ζ (dividedF D i r) • (show Y from φ) = 0 := by
    intro i r hr
    by_contra hne
    obtain ⟨d, hd⟩ := isContragredientOf_rightDual X
    obtain ⟨x, hx, he⟩ := hweights _ (weightSpace_neg_ne_bot hd (isTypeOne_weylModule D ζ n)
      ((Submodule.ne_bot_iff _).2 ⟨_, dividedF_smul_mem_weightSpace_sub i hy r, hne⟩))
    have e : D.weightLattice.rootHom (x + single i (r : ℤ)) = 0 := by
      rw [map_add, RootDatum.rootHom_single]
      funext j
      have := congrFun he j
      simp [CartanDatum.weightLattice] at this ⊢
      linear_combination -this
    have h0 := (add_eq_zero_iff_of_nonneg hx (single_nonneg.2 (Int.natCast_nonneg r))).1
      (hD.eq_zero_of_rootHom_eq_zero e)
    exact hr (by simpa using h0.2)
  obtain ⟨f, hf⟩ := exists_weylModuleHom_of_lowest (V := Y) hD hw hwm hspan hy hF
  have := hdual m ⟨w, hw, hwm⟩
  have := isSimpleModule_rightDual hg X hn
  have hf0 : f ≠ 0 := fun e => hφ0 (by
    rw [e, LinearMap.zero_apply] at hf; exact hf.symm)
  have hQ : IsContragredientOf k (LusztigSpecialisation D ζ) X (WeylModule D ζ m) :=
    (isContragredientOf_self_rightDual X hg).trans_linearEquiv
      (LinearEquiv.ofBijective f (LinearMap.bijective_of_ne_zero hf0))
  refine ⟨⟨hasWeylFiltration_weylModule n,
    (hasWeylFiltration_weylModule m).hasDualWeylFiltration hQ⟩, ?_, hD', htop, hweights⟩
  refine ⟨IsSimpleModule.nontrivial (LusztigSpecialisation D ζ) _, fun p q hpq => ?_⟩
  have := isSimpleModule_iff (LusztigSpecialisation D ζ) (WeylModule D ζ n) |>.1 hn
  rcases eq_bot_or_eq_top p with h | h
  · exact .inl h
  · exact .inr (by simpa [h] using hpq.disjoint)

end Tilting

end Canon.LusztigSpecialisation

end
