import Canon.Other.Proofs.Lemmas.QuantumGroup.Tilting.Dual
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeightNorm
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeightReflection
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylChain
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylLattice
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylModuleGlobal

/-!
# Extensions of Weyl modules by dual Weyl modules

At every parameter a highest weight vector of a finite-dimensional module receives a Weyl module.
In finite type an extension of a Weyl module by a dual Weyl module splits: unless the highest
weight vector lifts, the norms of weights let the extreme functional of the dual Weyl module lift.
So extensions of modules with Weyl filtrations by modules with dual Weyl filtrations split.

## Main statements

* `Canon.LusztigSpecialisation.exists_weylModuleHom_of_highest`
* `Canon.LusztigSpecialisation.exists_section_dualWeyl`
* `Canon.LusztigSpecialisation.exists_section`: the vanishing of `Ext¹`.
-/

noncomputable section

open Finsupp Module CategoryTheory

namespace Canon.LusztigSpecialisation

open lusztigForm

section Highest

variable {I : Type*} {D : CartanDatum I} {k : Type*} [Field k] [CharZero k] {ζ : kˣ}
  {V : Type*} [AddCommGroup V] [Module k V] [Module (LusztigSpecialisation D ζ) V]
  [IsScalarTower k (LusztigSpecialisation D ζ) V] [FiniteDimensional k V] {μ : I → ℤ} {v : V}

/-- The weight of a highest weight vector of a finite-dimensional module is dominant. -/
lemma isDominant_of_highest (hv : v ∈ weightSpace D ζ V μ) (hv0 : v ≠ 0)
    (hE : ∀ i r, r ≠ 0 → ofForm D ζ (dividedE D i r) • v = 0) :
    D.weightLattice.IsDominant μ := fun i =>
  (lineSystem D ζ V i μ).nonneg_of_highest (m := μ i) (v := v)
    (show v ∈ lineWeightSpace D ζ V i μ (μ i) by
      simpa using (lineWeightSpace_eq (D := D) (ζ := ζ) (V := V) i μ 0).ge (by simpa using hv))
    (hE i) hv0

/-- A highest weight vector of a finite-dimensional module is killed by `F_i^(r)` for `r` above
its weight. -/
lemma dividedF_smul_eq_zero_of_highest (hv : v ∈ weightSpace D ζ V μ)
    (hE : ∀ i r, r ≠ 0 → ofForm D ζ (dividedE D i r) • v = 0) (i : I) {r : ℕ} (hr : μ i < r) :
    ofForm D ζ (dividedF D i r) • v = 0 :=
  (lineSystem D ζ V i μ).f_eq_zero_of_highest (m := μ i) (v := v)
    (show v ∈ lineWeightSpace D ζ V i μ (μ i) by
      simpa using (lineWeightSpace_eq (D := D) (ζ := ζ) (V := V) i μ 0).ge (by simpa using hv))
    (hE i) hr

/-- A highest weight vector of a finite-dimensional module receives the highest weight vector of
the Weyl module of its weight. -/
theorem exists_weylModuleHom_of_highest {n : I → ℕ}
    (hv : v ∈ weightSpace D ζ V fun i => (n i : ℤ))
    (hE : ∀ i r, r ≠ 0 → ofForm D ζ (dividedE D i r) • v = 0) :
    ∃ f : WeylModule D ζ n →ₗ[LusztigSpecialisation D ζ] V, f (weylVector D ζ n) = v :=
  exists_weylModuleHom hv hE fun i _ hr =>
    dividedF_smul_eq_zero_of_highest hv hE i (by exact_mod_cast hr)

omit [IsScalarTower k (LusztigSpecialisation D ζ) V] [Module k V] [FiniteDimensional k V] in
/-- Maps out of a Weyl module agree when they agree on the highest weight vector. -/
lemma weylModule_hom_ext {n : I → ℕ} {f g : WeylModule D ζ n →ₗ[LusztigSpecialisation D ζ] V}
    (h : f (weylVector D ζ n) = g (weylVector D ζ n)) : f = g := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨a, rfl⟩ := WeylModule.mk_surjective x
  rw [WeylModule.mk_eq_smul, map_smul, map_smul, h]

omit [FiniteDimensional k V] in
/-- A vector has the weight of its image under an injective map. -/
lemma mem_weightSpace_of_map_mem {W : Type*} [AddCommGroup W] [Module k W]
    [Module (LusztigSpecialisation D ζ) W] [IsScalarTower k (LusztigSpecialisation D ζ) W]
    {f : V →ₗ[LusztigSpecialisation D ζ] W} (hf : Function.Injective f)
    (h : f v ∈ weightSpace D ζ W μ) : v ∈ weightSpace D ζ V μ :=
  mem_weightSpace.2
    ⟨fun i => hf (by rw [map_smul, LinearMap.map_smul_of_tower]; exact (mem_weightSpace.1 h).1 i),
      fun i t => hf (by
        rw [map_smul, LinearMap.map_smul_of_tower]; exact (mem_weightSpace.1 h).2 i t)⟩

omit [FiniteDimensional k V] in
/-- A quotient of a module of type 1 is of type 1. -/
lemma IsTypeOne.of_surjective {W : Type*} [AddCommGroup W] [Module k W]
    [Module (LusztigSpecialisation D ζ) W] [IsScalarTower k (LusztigSpecialisation D ζ) W]
    (hV : IsTypeOne D ζ V) {f : V →ₗ[LusztigSpecialisation D ζ] W} (hf : Function.Surjective f) :
    IsTypeOne D ζ W := by
  suffices key : ∀ w : W, w ∈ ⨆ ρ, weightSpace D ζ W ρ from eq_top_iff.2 fun w _ => key w
  intro w
  obtain ⟨x, rfl⟩ := hf w
  have hx : x ∈ ⨆ ρ, weightSpace D ζ V ρ := by
    rw [show ⨆ ρ, weightSpace D ζ V ρ = ⊤ from hV]; trivial
  induction hx using Submodule.iSup_induction' with
  | mem ρ x hx => exact Submodule.mem_iSup_of_mem ρ (map_mem_weightSpace f hx)
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb

end Highest

section Contragredient

variable {I : Type*} {D : CartanDatum I} {k : Type*} [Field k] [CharZero k] {ζ : kˣ}
  {Q W : Type*} [AddCommGroup Q] [Module k Q] [Module (LusztigSpecialisation D ζ) Q]
  [IsScalarTower k (LusztigSpecialisation D ζ) Q] [AddCommGroup W] [Module k W]
  [Module (LusztigSpecialisation D ζ) W] [IsScalarTower k (LusztigSpecialisation D ζ) W]
  {d : Q ≃ₗ[k] Module.Dual k W}
  (hd : ∀ (h : LusztigSpecialisation D ζ) (x : Q) (w : W),
    d (h • x) w = d x (HopfAlgebra.antipode k h • w))
include hd

/-- A vector of weight `μ` of a contragredient pairs to zero with the weights other than `-μ`. -/
lemma apply_eq_zero_of_weight_ne {μ ρ : I → ℤ} (h : ρ ≠ -μ) {x : Q}
    (hx : x ∈ weightSpace D ζ Q μ) {w : W} (hw : w ∈ weightSpace D ζ W ρ) : d x w = 0 := by
  by_contra hne
  refine h (funext fun i => ?_)
  have h1 := hd (ofForm D ζ (lusztigForm.K D (single i 1))) x w
  rw [(mem_weightSpace.1 hx).1 i, antipode_K_smul_of_mem hw, map_smul, LinearMap.smul_apply,
    map_smul, smul_eq_mul, smul_eq_mul] at h1
  have h2 : ∀ t, qChoose (ζ ^ D.d i) (μ i) t = qChoose (ζ ^ D.d i) (-ρ i) t := fun t => by
    have h3 := hd (ofForm D ζ (lusztigForm.kBinom D i 0 t)) x w
    rw [(mem_weightSpace.1 hx).2 i t, antipode_kBinom_smul_of_mem hw, map_smul,
      LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul] at h3
    exact mul_right_cancel₀ hne h3
  have := eq_of_qChoose_eq (ζ ^ D.d i) (Units.ext (mul_right_cancel₀ hne h1)) h2
  simp only [Pi.neg_apply]
  omega

/-- The weights of a contragredient of a module of type 1 are negatives of weights of it. -/
lemma weightSpace_neg_ne_bot (hW : IsTypeOne D ζ W) {μ : I → ℤ}
    (hμ : weightSpace D ζ Q μ ≠ ⊥) : weightSpace D ζ W (-μ) ≠ ⊥ := fun hbot => by
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 hμ
  refine hx0 (d.map_eq_zero_iff.1 (LinearMap.ext fun w => ?_))
  have hw : w ∈ ⨆ ρ, weightSpace D ζ W ρ := by
    rw [show ⨆ ρ, weightSpace D ζ W ρ = ⊤ from hW]; trivial
  induction hw using Submodule.iSup_induction' with
  | mem ρ w hw =>
    rcases eq_or_ne ρ (-μ) with rfl | h
    · rw [hbot, Submodule.mem_bot] at hw; simp [hw]
    · exact apply_eq_zero_of_weight_ne hd h hx hw
  | zero => simp
  | add a b _ _ ha hb => simp [ha, hb]

omit [IsScalarTower k (LusztigSpecialisation D ζ) Q]
  [IsScalarTower k (LusztigSpecialisation D ζ) W] in
/-- The annihilation of a vector of a contragredient tested on a generator. -/
lemma eq_zero_of_apply_generator (hS : Function.Surjective (HopfAlgebra.antipode k
    (A := LusztigSpecialisation D ζ))) {v : W}
    (hv : ∀ w, ∃ a : LusztigSpecialisation D ζ, w = a • v) {x : Q}
    (h : ∀ a : LusztigSpecialisation D ζ, d (a • x) v = 0) : x = 0 := by
  refine d.map_eq_zero_iff.1 (LinearMap.ext fun w => ?_)
  obtain ⟨b, rfl⟩ := hv w
  obtain ⟨a, rfl⟩ := hS b
  rw [← hd, LinearMap.zero_apply, h]

end Contragredient

/-- A pivotal element makes the antipode surjective. -/
lemma antipode_surjective_of_pivotal {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] {g : H}
    (hg : IsPivotalElement k g) : Function.Surjective (HopfAlgebra.antipode k (A := H)) :=
      fun b => by
  obtain ⟨u, rfl⟩ := hg.isGroupLikeElem.isUnit
  refine ⟨HopfAlgebra.antipode k (↑u⁻¹ * b * u), ?_⟩
  have := hg.mul_eq (↑u⁻¹ * b * (u : H))
  rw [← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul] at this
  exact (Units.mul_left_inj u).1 this.symm

section Norm

variable {I : Type*} [Fintype I] {D : CartanDatum I} {k : Type*} [Field k] [CharZero k] {ζ : kˣ}
  {n : I → ℕ}

/-- The weights of a Weyl module have norm at most that of its highest weight. -/
lemma weightForm_self_le_weylModule (hD : D.IsFiniteType) {μ : I → ℤ}
    (hμ : weightSpace D ζ (WeylModule D ζ n) μ ≠ ⊥) :
    D.weightForm μ μ ≤ D.weightForm (fun i => (n i : ℤ)) fun i => (n i : ℤ) := by
  have := finiteDimensional_weylModule (ζ := ζ) (n := n) hD
  refine hD.weightForm_self_le_of_below (fun i => Int.natCast_nonneg _)
    (P := fun μ => weightSpace D ζ (WeylModule D ζ n) μ ≠ ⊥) (fun μ i h => ?_)
    (fun μ h => (isGreatestWeight_weylModule (ζ := ζ) hD).2.2 μ h) hμ
  exact weightSpace_weylGroup_ne_bot (Subgroup.subset_closure ⟨i, rfl⟩) h

end Norm

section Splitting

universe u

variable {I : Type} {D : CartanDatum I} {k : Type u} [Field k] [CharZero k] {ζ : kˣ}

/-- An extension of a Weyl module by a dual Weyl module splits. -/
theorem exists_section_dualWeyl (hD : D.IsFiniteType) {E Q : Type u} [AddCommGroup E]
    [Module k E] [Module (LusztigSpecialisation D ζ) E]
    [IsScalarTower k (LusztigSpecialisation D ζ) E] [FiniteDimensional k E] [AddCommGroup Q]
    [Module k Q] [Module (LusztigSpecialisation D ζ) Q]
    [IsScalarTower k (LusztigSpecialisation D ζ) Q] (hE : IsTypeOne D ζ E) {n m : I → ℕ}
    (hQ : IsContragredientOf k (LusztigSpecialisation D ζ) Q (WeylModule D ζ m))
    {f : Q →ₗ[LusztigSpecialisation D ζ] E}
    {g : E →ₗ[LusztigSpecialisation D ζ] WeylModule D ζ n} (hf : Function.Injective f)
    (hg : Function.Surjective g) (hfg : Function.Exact f g) :
    ∃ s : WeylModule D ζ n →ₗ[LusztigSpecialisation D ζ] E, g ∘ₗ s = LinearMap.id := by
  cases @nonempty_fintype I hD.1
  have hfmem : ∀ {x ν}, f x ∈ weightSpace D ζ E ν → x ∈ weightSpace D ζ Q ν :=
    fun h => mem_weightSpace_of_map_mem hf h
  by_cases hA : ∀ (i : I) (r : ℕ), r ≠ 0 →
      weightSpace D ζ Q (fun j => (n j : ℤ) + r * D.a j i) = ⊥
  · -- the highest weight vector lifts
    obtain ⟨v, hv, hgv⟩ := hE.exists_preimage g hg (weylVector_mem_weightSpace (n := n))
    have hvE : ∀ i r, r ≠ 0 → ofForm D ζ (dividedE D i r) • v = 0 := fun i r hr => by
      obtain ⟨x, hx⟩ := (hfg (ofForm D ζ (dividedE D i r) • v)).1
        (by rw [map_smul, hgv, dividedE_smul_weylVector i hr])
      have hmem := hfmem (hx ▸ dividedE_smul_mem_weightSpace_add i hv r)
      rw [hA i r hr, Submodule.mem_bot] at hmem
      rw [← hx, hmem, map_zero]
    obtain ⟨s, hs⟩ := exists_weylModuleHom_of_highest hv hvE
    exact ⟨s, weylModule_hom_ext (by simp [hs, hgv])⟩
  -- the extreme functional lifts
  push Not at hA
  obtain ⟨i₀, r₀, hr₀, hne⟩ := hA
  obtain ⟨d, hd⟩ := hQ
  set l : I → ℤ := fun i => (n i : ℤ)
  set t : I → ℤ := fun i => (m i : ℤ)
  have hW := isTypeOne_weylModule D ζ m
  have hlt : D.weightForm l l < D.weightForm t t := by
    refine (hD.weightForm_self_lt_add_root (fun i => Int.natCast_nonneg _) i₀ hr₀).trans_le ?_
    rw [← CartanDatum.weightForm_neg_self]
    refine weightForm_self_le_weylModule (ζ := ζ) hD (weightSpace_neg_ne_bot hd hW ?_)
    exact hne
  have hgap : ∀ (i : I) (r : ℕ), r ≠ 0 →
      weightSpace D ζ E (-fun j => t j + r * D.a j i) = ⊥ := by
    intro i r hr
    by_contra hb
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 hb
    have hgrow := hD.weightForm_self_lt_add_root
      (fun i => (Int.natCast_nonneg (m i) : (0 : ℤ) ≤ t i)) i hr
    by_cases hgx : g x = 0
    · obtain ⟨y, rfl⟩ := (hfg x).1 hgx
      have := weightForm_self_le_weylModule (ζ := ζ) hD (weightSpace_neg_ne_bot hd hW
        ((Submodule.ne_bot_iff _).2 ⟨y, hfmem hx, fun h => hx0 (by rw [h, map_zero])⟩))
      rw [neg_neg] at this
      exact absurd (hgrow.trans_le this) (lt_irrefl _)
    · have := weightForm_self_le_weylModule (ζ := ζ) hD
        ((Submodule.ne_bot_iff _).2 ⟨g x, map_mem_weightSpace g hx, hgx⟩)
      rw [CartanDatum.weightForm_neg_self] at this
      exact absurd ((hlt.trans hgrow).trans_le this) (lt_irrefl _)
  obtain ⟨u, hu, huzero, hufix⟩ := hE.exists_projection (-t)
  obtain ⟨l', hl'⟩ := (f.restrictScalars k).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 hf)
  let φ : Module.Dual k E := (Module.Dual.eval k (WeylModule D ζ m) (weylVector D ζ m)) ∘ₗ
    d.toLinearMap ∘ₗ l' ∘ₗ Algebra.lsmul k k E u
  have hφ : ∀ y, φ (f y) = d y (weylVector D ζ m) := fun y => by
    have hlf : ∀ z, l' (f z) = z := fun z => LinearMap.congr_fun hl' z
    show d (l' (u • f y)) (weylVector D ζ m) = _
    rw [← map_smul, hlf]
    have hy : f y ∈ ⨆ ρ, weightSpace D ζ E ρ := by
      rw [show ⨆ ρ, weightSpace D ζ E ρ = ⊤ from hE]; trivial
    have hy' : f y ∈ LinearMap.range f := ⟨y, rfl⟩
    have hQ1 : IsTypeOne D ζ Q :=
      (hE.submodule (LinearMap.range f)).of_surjective
        (LinearEquiv.ofInjective f hf).symm.surjective
    have hyQ : y ∈ ⨆ ρ, weightSpace D ζ Q ρ := by
      rw [show ⨆ ρ, weightSpace D ζ Q ρ = ⊤ from hQ1]; trivial
    clear hy hy'
    induction hyQ using Submodule.iSup_induction' with
    | mem ρ y hy =>
      rcases eq_or_ne ρ (-t) with rfl | h
      · rw [hf (show f (u • y) = f y by rw [map_smul, hufix E _ (map_mem_weightSpace f hy)])]
      · rw [hf (show f (u • y) = f 0 by rw [map_smul, huzero ρ h _ (map_mem_weightSpace f hy),
          map_zero]), map_zero, LinearMap.zero_apply,
          apply_eq_zero_of_weight_ne hd ?_ hy weylVector_mem_weightSpace]
        intro e
        exact h (funext fun i => by
          have := congrFun e i; simp only [Pi.neg_apply, t] at this ⊢; omega)
    | zero => simp
    | add a b _ _ ha hb => simp [ha, hb]
  let X : FinDimModule k (LusztigSpecialisation D ζ) :=
    FinDimModule.of k (LusztigSpecialisation D ζ) E
  let P : FinDimModule k (LusztigSpecialisation D ζ) := Xᘁ
  have hvφ : (show P from φ) ∈ weightSpace D ζ P t := by
    have := mem_weightSpace_rightDual (X := X) hE (μ := -t) (φ := φ) fun ρ hρ (x : E) hx => by
      show d (l' (u • x)) (weylVector D ζ m) = 0
      rw [huzero ρ hρ x hx, map_zero, map_zero, LinearMap.zero_apply]
    rwa [neg_neg] at this
  have hEφ : ∀ i r, r ≠ 0 → ofForm D ζ (dividedE D i r) • (show P from φ) = 0 := fun i r hr => by
    by_contra hne0
    obtain ⟨e, he⟩ := isContragredientOf_rightDual X
    refine weightSpace_neg_ne_bot he hE ((Submodule.ne_bot_iff _).2
        ⟨_, dividedE_smul_mem_weightSpace_add i hvφ r, hne0⟩) ?_
    exact hgap i r hr
  obtain ⟨h, hh⟩ := exists_weylModuleHom_of_highest (V := P) hvφ hEφ
  obtain ⟨piv, hpiv⟩ : ∃ a : LusztigSpecialisation D ζ, IsPivotalElement k a :=
    ⟨_, isPivotalElement_pivotalElement hD⟩
  let B : WeylModule D ζ m →ₗ[k] Module.Dual k E := h.restrictScalars k
  have hB : ∀ (a : LusztigSpecialisation D ζ) w (x : E),
    B (a • w) x = B w (HopfAlgebra.antipode k a • x) := fun a w x => by
    show (show Module.Dual k E from h (a • w)) x = _
    rw [map_smul]
    rfl
  let p : E →ₗ[k] Q := d.symm.toLinearMap ∘ₗ B.flip ∘ₗ Algebra.lsmul k k E piv
  have hdp : ∀ x w, d (p x) w = B w (piv • x) := fun x w => by
    show d (d.symm _) w = _
    rw [LinearEquiv.apply_symm_apply]
    rfl
  have hp : ∀ (a : LusztigSpecialisation D ζ) x, p (a • x) = a • p x := fun a x => by
    refine d.injective (LinearMap.ext fun w => ?_)
    rw [hdp, hd, hdp, hB, ← mul_smul, ← mul_smul, hpiv.mul_eq]
  let p' : E →ₗ[LusztigSpecialisation D ζ] Q := { p with map_smul' := hp }
  have hinj : Function.Injective (p' ∘ₗ f) := by
    refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
    have hy' : piv • y = 0 := eq_zero_of_apply_generator hd (antipode_surjective_of_pivotal hpiv)
      (v := weylVector D ζ m) (fun w => by
        obtain ⟨a, rfl⟩ := WeylModule.mk_surjective w
        exact ⟨a, WeylModule.mk_eq_smul a⟩) fun b => by
        obtain ⟨w, rfl⟩ := hpiv.isGroupLikeElem.isUnit
        have h1 : p' (f ((↑w⁻¹ * b * (w : LusztigSpecialisation D ζ)) • y)) = 0 := by
          rw [map_smul, map_smul]
          exact (congrArg _ hy).trans (smul_zero _)
        have h2 := congrArg (fun q => d q (weylVector D ζ m)) h1
        simp only [map_zero, LinearMap.zero_apply] at h2
        change d (p _) (weylVector D ζ m) = 0 at h2
        rw [hdp, show B (weylVector D ζ m) = φ from hh, ← map_smul, hφ, ← mul_smul, ← mul_assoc,
          ← mul_assoc, Units.mul_inv, one_mul, mul_smul] at h2
        exact h2
    exact (hpiv.isGroupLikeElem.isUnit.smul_eq_zero).1 hy'
  have : FiniteDimensional k Q := Module.Finite.of_injective (f.restrictScalars k) hf
  have hsurj : Function.Surjective (p' ∘ₗ f) :=
    (LinearMap.injective_iff_surjective (f := (p' ∘ₗ f).restrictScalars k)).1 hinj
  have hk : Function.Bijective (g ∘ₗ (LinearMap.ker p').subtype) := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun w => ?_⟩
    · obtain ⟨y, hy⟩ := (hfg x).1 hx
      have : y = 0 := hinj (by rw [map_zero]; show p' (f y) = 0; rw [hy]; exact x.2)
      exact Subtype.ext (by rw [← hy, this, map_zero]; rfl)
    · obtain ⟨x, rfl⟩ := hg w
      obtain ⟨y, hy⟩ := hsurj (p' x)
      refine ⟨⟨x - f y, by rw [LinearMap.mem_ker, map_sub, ← hy, LinearMap.comp_apply, sub_self]⟩,
        ?_⟩
      show g (x - f y) = g x
      rw [map_sub, (hfg (f y)).2 ⟨y, rfl⟩, sub_zero]
  refine ⟨(LinearMap.ker p').subtype ∘ₗ (LinearEquiv.ofBijective _ hk).symm.toLinearMap,
    LinearMap.ext fun w => ?_⟩
  exact LinearEquiv.apply_symm_apply (LinearEquiv.ofBijective _ hk) w

/-- Isomorphic modules have dual Weyl filtrations together. -/
theorem HasDualWeylFiltration.of_linearEquiv {V W : Type u} [AddCommGroup V] [Module k V]
    [Module (LusztigSpecialisation D ζ) V] [IsScalarTower k (LusztigSpecialisation D ζ) V]
    [AddCommGroup W] [Module k W] [Module (LusztigSpecialisation D ζ) W]
    [IsScalarTower k (LusztigSpecialisation D ζ) W] (e : V ≃ₗ[LusztigSpecialisation D ζ] W)
    (h : HasDualWeylFiltration D ζ V) : HasDualWeylFiltration D ζ W := by
  obtain ⟨m, S, h0, hm, hS⟩ := h
  refine ⟨m, fun j => (S j).map e.toLinearMap, by simp [h0],
    by simp [hm, Submodule.map_top, LinearMap.range_eq_top.2 e.surjective],
    fun j => ⟨Submodule.map_mono (hS j).1, ?_⟩⟩
  obtain ⟨n, d, hd⟩ := (hS j).2
  let q := Submodule.quotientMapEquivOfInjective e.toLinearMap e.injective (S j.castSucc) (S j.succ)
  refine ⟨n, (q.restrictScalars k).trans d, fun a x w => ?_⟩
  show d (q (a • x)) w = _
  rw [map_smul, hd]
  rfl

variable (hD : D.IsFiniteType)
include hD

/-- An extension of a Weyl module by a module with a dual Weyl filtration splits. -/
theorem exists_section_weylModule {E : Type u} [AddCommGroup E] [Module k E]
    [Module (LusztigSpecialisation D ζ) E] [IsScalarTower k (LusztigSpecialisation D ζ) E]
    [FiniteDimensional k E] (hE : IsTypeOne D ζ E) {n : I → ℕ}
    {g : E →ₗ[LusztigSpecialisation D ζ] WeylModule D ζ n} (hg : Function.Surjective g)
    (hker : HasDualWeylFiltration D ζ (LinearMap.ker g)) :
    ∃ s : WeylModule D ζ n →ₗ[LusztigSpecialisation D ζ] E, g ∘ₗ s = LinearMap.id := by
  obtain ⟨m, S, h0, hm, hS⟩ := hker
  -- a chain of submodules of `E` from zero to the kernel
  suffices key : ∀ (c : ℕ) (E : Type u) [AddCommGroup E] [Module k E]
      [Module (LusztigSpecialisation D ζ) E] [IsScalarTower k (LusztigSpecialisation D ζ) E]
      [FiniteDimensional k E], IsTypeOne D ζ E →
      ∀ (g : E →ₗ[LusztigSpecialisation D ζ] WeylModule D ζ n), Function.Surjective g →
      ∀ T : Fin (c + 1) → Submodule (LusztigSpecialisation D ζ) E, T 0 = ⊥ →
        T (Fin.last c) = LinearMap.ker g →
        (∀ j : Fin c, T j.castSucc ≤ T j.succ ∧ ∃ m : I → ℕ,
          IsContragredientOf k (LusztigSpecialisation D ζ)
            (↥(T j.succ) ⧸ (T j.castSucc).submoduleOf (T j.succ)) (WeylModule D ζ m)) →
        ∃ s : WeylModule D ζ n →ₗ[LusztigSpecialisation D ζ] E, g ∘ₗ s = LinearMap.id by
    refine key m E hE g hg (fun j => (S j).map (LinearMap.ker g).subtype) (by simp [h0])
      (by simp [hm, Submodule.map_top]) fun j => ⟨Submodule.map_mono (hS j).1, ?_⟩
    obtain ⟨m', e, he⟩ := (hS j).2
    let q := Submodule.quotientMapEquivOfInjective (LinearMap.ker g).subtype
      (LinearMap.ker g).injective_subtype (S j.castSucc) (S j.succ)
    refine ⟨m', (q.restrictScalars k).trans e, fun h x w => ?_⟩
    show e (q (h • x)) w = _
    rw [map_smul, he]
    rfl
  intro c
  induction c with
  | zero =>
    intro E _ _ _ _ _ hE g hg T h0 hlast _
    have hinj : Function.Injective g := LinearMap.ker_eq_bot.1 (hlast.symm.trans h0)
    exact ⟨(LinearEquiv.ofBijective g ⟨hinj, hg⟩).symm.toLinearMap, LinearMap.ext fun w =>
      LinearEquiv.apply_symm_apply (LinearEquiv.ofBijective g ⟨hinj, hg⟩) w⟩
  | succ c ih =>
    intro E _ _ _ _ _ hE g hg T h0 hlast hT
    -- split off the top quotient
    set P := T (Fin.last c).castSucc with hP
    obtain ⟨hle, m', hm'⟩ := hT (Fin.last c)
    have hlast' : T (Fin.last c).succ = LinearMap.ker g := by rw [Fin.succ_last, hlast]
    rw [Fin.succ_last, hlast] at hle
    let f' : (↥(T (Fin.last c).succ) ⧸ P.submoduleOf (T (Fin.last c).succ))
        →ₗ[LusztigSpecialisation D ζ] E ⧸ P :=
      Submodule.mapQ _ _ (T (Fin.last c).succ).subtype fun x hx => hx
    let g' : (E ⧸ P) →ₗ[LusztigSpecialisation D ζ] WeylModule D ζ n := Submodule.liftQ P g hle
    have hf' : Function.Injective f' := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro x
      induction x using Submodule.Quotient.induction_on with | _ x => ?_
      intro hx
      exact (Submodule.mem_bot _).2 ((Submodule.Quotient.mk_eq_zero _).2
        ((Submodule.Quotient.mk_eq_zero P).1 (LinearMap.mem_ker.1 hx)))
    have hg' : Function.Surjective g' := fun w => by
      obtain ⟨x, rfl⟩ := hg w
      exact ⟨Submodule.Quotient.mk x, rfl⟩
    have hfg' : Function.Exact f' g' := by
      intro y
      induction y using Submodule.Quotient.induction_on with | _ y => ?_
      constructor
      · intro hy
        exact ⟨Submodule.Quotient.mk ⟨y, hlast'.ge hy⟩, rfl⟩
      · rintro ⟨x, hx⟩
        induction x using Submodule.Quotient.induction_on with | _ x => ?_
        rw [← hx]
        exact hlast'.le x.2
    have : FiniteDimensional k (E ⧸ P) :=
      Module.Finite.of_surjective (P.mkQ.restrictScalars k) P.mkQ_surjective
    obtain ⟨s, hs⟩ := exists_section_dualWeyl hD (hE.of_surjective P.mkQ_surjective) hm' hf' hg'
      hfg'
    -- the preimage of the image of the section
    set E' := (LinearMap.range s).comap P.mkQ with hE'
    have : FiniteDimensional k E' :=
      Module.Finite.of_injective (E'.subtype.restrictScalars k) E'.injective_subtype
    have hgE : Function.Surjective (g ∘ₗ E'.subtype) := fun w => by
      obtain ⟨x, hx⟩ := P.mkQ_surjective (s w)
      refine ⟨⟨x, by rw [hE', Submodule.mem_comap, hx]; exact ⟨w, rfl⟩⟩, ?_⟩
      have := LinearMap.congr_fun hs w
      rw [LinearMap.comp_apply, ← hx] at this
      exact this
    have hTle : ∀ j : Fin (c + 1), T j.castSucc ≤ P := by
      intro j
      induction j using Fin.reverseInduction with
      | last => exact le_rfl
      | cast j ihj => exact (hT j.castSucc).1.trans (by rwa [Fin.succ_castSucc])
    have hPE : P ≤ E' := fun x hx => by
      rw [hE', Submodule.mem_comap, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero P).2 hx]
      exact zero_mem _
    obtain ⟨s', hs'⟩ := ih E' (hE.submodule E') _ hgE
      (fun j => (T j.castSucc).comap E'.subtype) (by simp [h0]) (by
        refine le_antisymm (fun x hx => hle hx) fun x hx => ?_
        obtain ⟨w, hw⟩ : P.mkQ x.1 ∈ LinearMap.range s := x.2
        have h1 := LinearMap.congr_fun hs w
        rw [LinearMap.comp_apply, hw] at h1
        have hw2 : s (g' (P.mkQ x.1)) = P.mkQ x.1 := by rw [h1, LinearMap.id_apply, hw]
        rw [show g' (P.mkQ x.1) = g x.1 from rfl, show g x.1 = 0 from hx, map_zero] at hw2
        exact (Submodule.Quotient.mk_eq_zero P).1 hw2.symm)
      fun j => ⟨Submodule.comap_mono (by simpa using (hT j.castSucc).1), by
        obtain ⟨m', e, he⟩ := (hT j.castSucc).2
        rw [← Fin.succ_castSucc]
        have hj : T j.succ.castSucc ≤ E' := (hTle j.succ).trans hPE
        let q : (↥((T j.succ.castSucc).comap E'.subtype) ⧸
            ((T j.castSucc.castSucc).comap E'.subtype).submoduleOf
              ((T j.succ.castSucc).comap E'.subtype)) ≃ₗ[LusztigSpecialisation D ζ]
            (↥(T j.castSucc.succ) ⧸ (T j.castSucc.castSucc).submoduleOf (T j.castSucc.succ)) :=
          Submodule.Quotient.equiv _ _
            ((Submodule.comapSubtypeEquivOfLe hj).trans
              (LinearEquiv.ofEq _ _ (by rw [Fin.succ_castSucc]))) (by
              ext x
              constructor
              · rintro ⟨y, hy, rfl⟩; exact hy
              · intro hx
                exact ⟨(Submodule.comapSubtypeEquivOfLe hj).symm
                  ⟨x.1, by rw [← Fin.succ_castSucc]; exact x.2⟩, hx, Subtype.ext rfl⟩)
        exact ⟨m', (q.restrictScalars k).trans e, fun h x w => by
          show e (q (h • x)) w = _
          rw [map_smul, he]
          rfl⟩⟩
    exact ⟨E'.subtype ∘ₗ s', by rw [← LinearMap.comp_assoc, hs']⟩

/-- An extension of a module with a Weyl filtration by a module with a dual Weyl filtration
splits. -/
theorem exists_section {E A : Type u} [AddCommGroup E] [Module k E]
    [Module (LusztigSpecialisation D ζ) E] [IsScalarTower k (LusztigSpecialisation D ζ) E]
    [FiniteDimensional k E] [AddCommGroup A] [Module k A] [Module (LusztigSpecialisation D ζ) A]
    [IsScalarTower k (LusztigSpecialisation D ζ) A] (hE : IsTypeOne D ζ E)
    {g : E →ₗ[LusztigSpecialisation D ζ] A} (hg : Function.Surjective g)
    (hA : HasWeylFiltration D ζ A) (hker : HasDualWeylFiltration D ζ (LinearMap.ker g)) :
    ∃ s : A →ₗ[LusztigSpecialisation D ζ] E, g ∘ₗ s = LinearMap.id := by
  obtain ⟨m, S, h0, hm, hS⟩ := hA
  suffices key : ∀ j : Fin (m + 1),
      ∃ s : S j →ₗ[LusztigSpecialisation D ζ] E, g ∘ₗ s = (S j).subtype by
    obtain ⟨s, hs⟩ := key (Fin.last m)
    let e : A ≃ₗ[LusztigSpecialisation D ζ] S (Fin.last m) :=
      (Submodule.topEquiv.symm).trans (LinearEquiv.ofEq _ _ hm.symm)
    exact ⟨s ∘ₗ e.toLinearMap, LinearMap.ext fun a => LinearMap.congr_fun hs (e a)⟩
  intro j
  induction j using Fin.induction with
  | zero => exact ⟨0, LinearMap.ext fun x => by
      rw [show x = 0 from Subtype.ext ((Submodule.mem_bot _).1 (h0 ▸ x.2 : (x : A) ∈
        (⊥ : Submodule (LusztigSpecialisation D ζ) A)))]
      simp⟩
  | succ j ih =>
    obtain ⟨s, hs⟩ := ih
    obtain ⟨hle, n, ⟨e⟩⟩ := hS j
    -- the part of `E` over `S j.succ`, modulo the image of the section
    set G := (S j.succ).comap g with hG
    set P := (LinearMap.range s).comap G.subtype with hP
    have hsG : ∀ x, s x ∈ G := fun x => by
      rw [hG, Submodule.mem_comap, show g (s x) = (x : A) from LinearMap.congr_fun hs x]
      exact hle x.2
    let g₁ : G →ₗ[LusztigSpecialisation D ζ] S j.succ :=
      LinearMap.codRestrict _ (g ∘ₗ G.subtype) fun x => x.2
    have hg₁ : Function.Surjective g₁ := fun w => by
      obtain ⟨x, hx⟩ := hg w.1
      exact ⟨⟨x, by rw [hG, Submodule.mem_comap, hx]; exact w.2⟩, Subtype.ext hx⟩
    let g₂ : G →ₗ[LusztigSpecialisation D ζ] WeylModule D ζ n :=
      e.toLinearMap ∘ₗ ((S j.castSucc).submoduleOf (S j.succ)).mkQ ∘ₗ g₁
    have hg₂ : ∀ x : G, g₂ x = 0 ↔ g x.1 ∈ S j.castSucc := fun x => by
      show e _ = 0 ↔ _
      rw [LinearEquiv.map_eq_zero_iff]
      exact Submodule.Quotient.mk_eq_zero _
    have hPle : P ≤ LinearMap.ker g₂ := fun x hx => by
      obtain ⟨y, hy⟩ := hx
      rw [LinearMap.mem_ker, hg₂, show (x : E) = s y from hy.symm,
        show g (s y) = (y : A) from LinearMap.congr_fun hs y]
      exact y.2
    let g' : (G ⧸ P) →ₗ[LusztigSpecialisation D ζ] WeylModule D ζ n := Submodule.liftQ P g₂ hPle
    have hg' : Function.Surjective g' := fun w => by
      obtain ⟨y, hy⟩ := Submodule.mkQ_surjective _ (e.symm w)
      obtain ⟨x, hx⟩ := hg₁ y
      exact ⟨Submodule.Quotient.mk x, by
        show e (((S j.castSucc).submoduleOf (S j.succ)).mkQ (g₁ x)) = w
        rw [hx, hy, LinearEquiv.apply_symm_apply]⟩
    have : FiniteDimensional k G :=
      Module.Finite.of_injective (G.subtype.restrictScalars k) G.injective_subtype
    have : FiniteDimensional k (G ⧸ P) :=
      Module.Finite.of_surjective (P.mkQ.restrictScalars k) P.mkQ_surjective
    have hkerG : ∀ x : LinearMap.ker g, (x : E) ∈ G := fun x => by
      rw [hG, Submodule.mem_comap, LinearMap.mem_ker.1 x.2]; exact zero_mem _
    let ι : LinearMap.ker g →ₗ[LusztigSpecialisation D ζ] LinearMap.ker g' :=
      LinearMap.codRestrict _ (P.mkQ ∘ₗ LinearMap.codRestrict G (LinearMap.ker g).subtype hkerG)
        fun x => by
          show g₂ _ = 0
          rw [hg₂]
          show g (x : E) ∈ _
          rw [LinearMap.mem_ker.1 x.2]
          exact zero_mem _
    have hι : Function.Bijective ι := by
      refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun z => ?_⟩
      · obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero P).1 (congrArg Subtype.val hx)
        have hy0 : (y : A) = 0 := by
          rw [show (y : A) = g (s y) from (LinearMap.congr_fun hs y).symm]
          rw [hy]
          exact x.2
        refine Subtype.ext ?_
        show (x : E) = 0
        rw [show (x : E) = s y from hy.symm, show y = 0 from Subtype.ext hy0, map_zero]
      · obtain ⟨z, hz⟩ := z
        induction z using Submodule.Quotient.induction_on with | _ z => ?_
        have hzS : g z.1 ∈ S j.castSucc := (hg₂ z).1 hz
        refine ⟨⟨z.1 - s ⟨_, hzS⟩, ?_⟩, Subtype.ext ?_⟩
        · rw [LinearMap.mem_ker, map_sub,
            show g (s ⟨_, hzS⟩) = g z.1 from LinearMap.congr_fun hs ⟨_, hzS⟩, sub_self]
        · exact (Submodule.Quotient.eq P).2 ⟨-⟨_, hzS⟩, by
            show s (-⟨_, hzS⟩) = (z.1 - s ⟨_, hzS⟩) - z.1
            rw [map_neg]; abel⟩
    obtain ⟨t, ht⟩ := exists_section_weylModule hD
      ((hE.submodule G).of_surjective P.mkQ_surjective) hg'
      (HasDualWeylFiltration.of_linearEquiv (LinearEquiv.ofBijective ι hι) hker)
    -- the preimage of the image of the new section maps isomorphically to `S j.succ`
    set G' := (LinearMap.range t).comap P.mkQ with hG'
    have hb : Function.Bijective (g₁ ∘ₗ G'.subtype) := by
      refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun w => ?_⟩
      · obtain ⟨w, hw⟩ : P.mkQ x.1 ∈ LinearMap.range t := x.2
        have h1 := LinearMap.congr_fun ht w
        rw [LinearMap.comp_apply, hw] at h1
        have h2 : g' (P.mkQ x.1) = 0 := by
          show g₂ x.1 = 0
          rw [hg₂]
          show g (x.1 : E) ∈ _
          rw [show g (x.1 : E) = 0 from congrArg Subtype.val hx]
          exact zero_mem _
        have hw2 : t (g' (P.mkQ x.1)) = P.mkQ x.1 := by rw [h1, LinearMap.id_apply, hw]
        have hxP : x.1 ∈ P := by
          rw [h2, map_zero] at hw2
          exact (Submodule.Quotient.mk_eq_zero P).1 hw2.symm
        obtain ⟨y, hy⟩ := hxP
        have hy0 : (y : A) = 0 := by
          rw [show (y : A) = g (s y) from (LinearMap.congr_fun hs y).symm]
          rw [hy]
          exact congrArg Subtype.val hx
        refine Subtype.ext (Subtype.ext ?_)
        show (x.1 : E) = 0
        rw [show (x.1 : E) = s y from hy.symm, show y = 0 from Subtype.ext hy0, map_zero]
      · obtain ⟨x, hx⟩ := hg₁ w
        obtain ⟨z, hz⟩ := P.mkQ_surjective (t (g' (P.mkQ x)))
        have h1 : g' (P.mkQ z) = g' (P.mkQ x) := by
          rw [hz]; exact LinearMap.congr_fun ht _
        have h2 : g (x : E) - g (z : E) ∈ S j.castSucc := by
          have := (hg₂ (x - z)).1 (by
            show g' (P.mkQ (x - z)) = 0
            rw [map_sub, map_sub, h1, sub_self])
          simpa using this
        let c : G := ⟨s ⟨_, h2⟩, hsG _⟩
        refine ⟨⟨z + c, ?_⟩, Subtype.ext ?_⟩
        · rw [hG', Submodule.mem_comap, map_add, hz,
            show P.mkQ c = 0 from (Submodule.Quotient.mk_eq_zero P).2 ⟨⟨_, h2⟩, rfl⟩, add_zero]
          exact ⟨_, rfl⟩
        · show g ((z : E) + s ⟨_, h2⟩) = _
          rw [map_add, show g (s ⟨_, h2⟩) = g (x : E) - g (z : E) from LinearMap.congr_fun hs
            ⟨_, h2⟩,
            add_sub_cancel, ← hx]
          rfl
    refine ⟨G.subtype ∘ₗ G'.subtype ∘ₗ (LinearEquiv.ofBijective _ hb).symm.toLinearMap,
      LinearMap.ext fun w => ?_⟩
    exact congrArg Subtype.val (LinearEquiv.apply_symm_apply (LinearEquiv.ofBijective _ hb) w)

end Splitting

end Canon.LusztigSpecialisation
