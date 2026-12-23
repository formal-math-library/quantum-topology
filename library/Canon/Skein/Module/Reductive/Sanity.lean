import Canon.Skein.Module.Reductive

noncomputable section

namespace ReductiveSanity

open CategoryTheory QuantumGroup

/-- The Cartan matrix `(2)` of `sl₂`. -/
def sl2 : Matrix Unit Unit ℤ := Matrix.of fun _ _ => 2

/-- The Cartan matrix of `B₂`, `a₀₁ = -2`, `a₁₀ = -1` (columns are the roots). -/
def b2 : Matrix (Fin 2) (Fin 2) ℤ := !![2, -2; -1, 2]

/-- `(2)` with `d = 1` is a Cartan matrix of finite type with a symmetriser (`sl₂`). -/
theorem sl2_isCartanSymmetriser : IsCartanSymmetriser sl2 1 where
  diag _ := rfl
  offDiag i j h := absurd (Subsingleton.elim i j) h
  pos _ := Nat.one_pos
  symm _ _ := rfl
  finite := inferInstance
  posDef v hv := by
    have h0 : v () ≠ 0 := fun h => hv (Finsupp.ext fun u => h)
    simp only [Finsupp.sum_fintype, mul_zero, zero_mul, implies_true, Finset.univ_unique,
      Finset.sum_singleton, Pi.one_apply, Nat.cast_one, sl2, Matrix.of_apply, one_mul]
    nlinarith [mul_self_pos.2 h0]

/-- The parameter `q = 2`. -/
def qTwo : ℚˣ := Units.mk0 2 two_ne_zero

/-- The parameter `q = -1`. -/
def qNeg : ℚˣ := -1

/-- The character lattice `2ℤ ⊂ ℤ` of `PGL₂`: the kernel of `λ ↦ λ mod 2`. -/
def evenLattice : CharacterLattice sl2 where
  toAddSubgroup := ((Int.castAddHom (ZMod 2)).comp (Pi.evalAddMonoidHom (fun _ : Unit => ℤ) ())).ker
  root_mem _ := by
    rw [AddMonoidHom.mem_ker]
    simp only [AddMonoidHom.comp_apply, Pi.evalAddMonoidHom_apply, sl2, Matrix.of_apply,
      Int.coe_castAddHom]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 ⟨1, by norm_num⟩
  finiteIndex := inferInstance

/-- The one-dimensional representation `K_i ↦ c`, `K_i⁻¹ ↦ c`, `E_i, F_i ↦ 0` (`c² = 1`). -/
def charHom {k : Type*} [CommRing k] {I : Type} (A : Matrix I I ℤ) (d : I → ℕ) (q : kˣ) (c : k)
    (hc : c * c = 1) : UqAt A d q →ₐ[k] k :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k fun
    | .E _ => 0 | .F _ => 0 | .K _ => c | .Kinv _ => c, by
      rintro _ _ h
      cases h <;> simp only [map_mul, map_one, map_sub, map_smul, map_sum, map_pow,
        map_zero, FreeAlgebra.lift_ι_apply, hc, mul_zero, zero_mul, smul_eq_mul, zpow_neg,
        Units.val_pow_eq_pow_val, Units.inv_pow_eq_pow_inv, sub_self, serreSum, Int.ofNat_toNat,
        Finset.sum_const_zero]⟩

/-- `K_i` acts by `c` on the one-dimensional representation `k_c`. -/
theorem charHom_K {k : Type*} [CommRing k] {I : Type} (A : Matrix I I ℤ) (d : I → ℕ) (q : kˣ)
    (c : k) (hc : c * c = 1) (i : I) : charHom A d q c hc (UqAt.gen A d q (.K i)) = c := by
  rw [UqAt.gen, charHom, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

/-- The carrier `k` of the one-dimensional representation. -/
def CharModule {k : Type*} [CommRing k] {I : Type} (_A : Matrix I I ℤ) (_d : I → ℕ) (_q : kˣ)
    (c : k) (_hc : c * c = 1) : Type _ := k

instance {k : Type*} [CommRing k] {I : Type} (A : Matrix I I ℤ) (d : I → ℕ) (q : kˣ) (c : k)
    (hc : c * c = 1) : AddCommGroup (CharModule A d q c hc) := inferInstanceAs (AddCommGroup k)

instance {k : Type*} [CommRing k] {I : Type} (A : Matrix I I ℤ) (d : I → ℕ) (q : kˣ) (c : k)
    (hc : c * c = 1) : Module (UqAt A d q) (CharModule A d q c hc) :=
  Module.compHom k (charHom A d q c hc).toRingHom

theorem charModule_typeOne {k : Type*} [CommRing k] {I : Type} (A : Matrix I I ℤ) (d : I → ℕ)
    (q : kˣ) (X : CharacterLattice A) : IsTypeOneIn A d q X (CharModule A d q 1 (mul_one 1)) := by
  intro m
  refine AddSubmonoid.subset_closure ⟨0, zero_mem _, fun i => ?_⟩
  change charHom A d q 1 _ _ * (show k from m) = charHom A d q 1 _ _ * (show k from m)
  rw [charHom_K, AlgHom.commutes]
  simp only [Algebra.algebraMap_self, Pi.zero_apply, zpow_ofNat, pow_zero, Units.val_one,
    RingHom.id_apply]

/-- The trivial representation `K_i ↦ 1`, `E_i, F_i ↦ 0` is an object of `Rep_q(G)` for every
`G` (every character lattice `X`). -/
theorem trivial_isIntegrableRep {k : Type} [Field k] {I : Type} (A : Matrix I I ℤ) (d : I → ℕ)
    (hAd : IsCartanSymmetriser A d) (q : kˣ) (X : CharacterLattice A) :
    IsIntegrableRep A k d q hAd X (ModuleCat.of (UqAt A d q) (CharModule A d q 1 (mul_one 1))) := by
  refine ⟨fun m => ⟨⊤, Submodule.mem_top, ?_⟩, charModule_typeOne A d q X⟩
  refine Module.Finite.of_surjective (LinearMap.toSpanSingleton k _
    (⟨(1 : k), Submodule.mem_top⟩ : (⊤ : Submodule (UqAt A d q) (CharModule A d q 1 _))))
    fun n => ⟨(show k from n.1), Subtype.ext ?_⟩
  change charHom A d q 1 _ (algebraMap k (UqAt A d q) (show k from n.1)) * 1 = (show k from n.1)
  rw [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, mul_one]

/-- At `q = 2`, the one-dimensional module `K ↦ -1` (a type 2 module) is not of type 1. -/
theorem sign_not_isTypeOneIn :
    ¬ IsTypeOneIn sl2 1 qTwo (CharacterLattice.weightLattice sl2)
      (CharModule sl2 1 qTwo (-1) (by norm_num)) := by
  intro h
  have hS : {x : CharModule sl2 1 qTwo (-1) (by norm_num) | ∃ l ∈ (CharacterLattice.weightLattice
      sl2).toAddSubgroup, ∀ i, UqAt.gen sl2 1 qTwo (.K i) • x = algebraMap ℚ (UqAt sl2 1 qTwo)
        (((qTwo ^ (1 : Unit → ℕ) i) ^ l i : ℚˣ) : ℚ) • x} ⊆
      ((⊥ : AddSubmonoid (CharModule sl2 1 qTwo (-1) (by norm_num))) : Set _) := by
    rintro (x : ℚ) ⟨l, -, hl⟩
    have key := hl ()
    change charHom sl2 1 qTwo (-1) _ _ * x = charHom sl2 1 qTwo (-1) _ _ * x at key
    rw [charHom_K, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply] at key
    simp only [Units.val_zpow_eq_zpow_val, Pi.one_apply, pow_one, qTwo, Units.val_mk0] at key
    have hv : (0 : ℚ) < 2 ^ l () := zpow_pos (by norm_num) _
    have h0 : ((2 : ℚ) ^ l () + 1) * x = 0 := by linear_combination (-1 : ℚ) * key
    rcases mul_eq_zero.1 h0 with h1 | h1
    · linarith
    · exact (AddSubmonoid.mem_bot (M := CharModule sl2 1 qTwo (-1) (by norm_num))).2 h1
  have h1 := AddSubmonoid.closure_le.2 hS (h (show ℚ from 1))
  exact one_ne_zero (α := ℚ) (AddSubmonoid.mem_bot.1 h1)

/-- At `q = -1`, the module `K ↦ -1 = q¹` has weight `1`: it is an object of `Rep_q(SL₂)` but not
of `Rep_q(PGL₂)` (weights in `2ℤ`). -/
theorem sign_typeOne_sl2_not_pgl2 :
    IsTypeOneIn sl2 1 qNeg (CharacterLattice.weightLattice sl2)
        (CharModule sl2 1 qNeg (-1) (by norm_num)) ∧
      ¬ IsTypeOneIn sl2 1 qNeg evenLattice (CharModule sl2 1 qNeg (-1) (by norm_num)) := by
  refine ⟨fun (m : ℚ) => AddSubmonoid.subset_closure ⟨1, AddSubgroup.mem_top _, fun i => ?_⟩, ?_⟩
  · change charHom sl2 1 qNeg (-1) _ _ * m = charHom sl2 1 qNeg (-1) _ _ * m
    rw [charHom_K, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
    simp only [neg_mul, one_mul, qNeg, Pi.one_apply, pow_one, zpow_ofNat, Units.val_neg,
      Units.val_one]
  · intro h
    have hS : {x : CharModule sl2 1 qNeg (-1) (by norm_num) | ∃ l ∈ evenLattice.toAddSubgroup,
        ∀ i, UqAt.gen sl2 1 qNeg (.K i) • x = algebraMap ℚ (UqAt sl2 1 qNeg)
          (((qNeg ^ (1 : Unit → ℕ) i) ^ l i : ℚˣ) : ℚ) • x} ⊆
        ((⊥ : AddSubmonoid (CharModule sl2 1 qNeg (-1) (by norm_num))) : Set _) := by
      rintro (x : ℚ) ⟨l, hlX, hl⟩
      have key := hl ()
      change charHom sl2 1 qNeg (-1) _ _ * x = charHom sl2 1 qNeg (-1) _ _ * x at key
      rw [charHom_K, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply] at key
      have hlX' : (Int.castAddHom (ZMod 2)).comp (Pi.evalAddMonoidHom (fun _ : Unit => ℤ) ()) l =
          0 := hlX
      simp only [AddMonoidHom.comp_apply, Pi.evalAddMonoidHom_apply, Int.coe_castAddHom] at hlX'
      have hev : Even (l ()) :=
        even_iff_two_dvd.2 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 hlX')
      simp only [Pi.one_apply, pow_one, qNeg, Units.val_one, hev.neg_one_zpow] at key
      exact (AddSubmonoid.mem_bot (M := CharModule sl2 1 qNeg (-1) (by norm_num))).2
        (by linarith : x = 0)
    have h1 := AddSubmonoid.closure_le.2 hS (h (show ℚ from 1))
    exact one_ne_zero (α := ℚ) (AddSubmonoid.mem_bot.1 h1)

/-- The representation of `U_{-1}(sl₂)` on `ℚ[x]`: `E ↦ x·`, `F ↦ 0`, `K^{±1} ↦ 1`. -/
def raisingHom : UqAt sl2 1 qNeg →ₐ[ℚ] Module.End ℚ (Polynomial ℚ) :=
  RingQuot.liftAlgHom ℚ ⟨FreeAlgebra.lift ℚ fun
    | .E _ => LinearMap.mulLeft ℚ Polynomial.X | .F _ => 0 | .K _ => 1 | .Kinv _ => 1, by
      rintro _ _ h
      cases h <;> first
        | exact absurd (Subsingleton.elim _ _) ‹_ ≠ _›
        | simp only [map_mul, map_one, map_sub, map_zero, FreeAlgebra.lift_ι_apply, mul_one,
            one_mul, mul_zero, qNeg, Pi.one_apply, pow_one, sl2, Matrix.of_apply, zpow_ofNat,
            even_two, Even.neg_pow, one_pow, Units.val_one, Units.val_neg, one_smul, zero_smul,
            Int.reduceNeg, zpow_neg, inv_one, inv_neg, sub_self]⟩

/-- The carrier `ℚ[x]` of `raisingHom`. -/
def PolyModule : Type := Polynomial ℚ

instance : AddCommGroup PolyModule := inferInstanceAs (AddCommGroup (Polynomial ℚ))

instance : Module (UqAt sl2 1 qNeg) PolyModule :=
  Module.compHom (Polynomial ℚ) raisingHom.toRingHom

/-- `ℚ[x]` with `E = x·` is a type 1 `U_{-1}(sl₂)`-module (all of weight `0`) that is not locally
finite-dimensional, so not an object of `Rep_q(SL₂)`. -/
theorem poly_typeOne_not_isIntegrableRep :
    IsTypeOneIn sl2 1 qNeg (CharacterLattice.weightLattice sl2) PolyModule ∧
      ¬ IsIntegrableRep sl2 ℚ 1 qNeg sl2_isCartanSymmetriser (CharacterLattice.weightLattice sl2)
        (ModuleCat.of (UqAt sl2 1 qNeg) PolyModule) := by
  have hK (i : Unit) : raisingHom (UqAt.gen sl2 1 qNeg (.K i)) = 1 := by
    rw [UqAt.gen, raisingHom, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
  have hE : raisingHom (UqAt.gen sl2 1 qNeg (.E ())) = LinearMap.mulLeft ℚ Polynomial.X := by
    rw [UqAt.gen, raisingHom, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
  have hsmul (c : ℚ) (p : PolyModule) : algebraMap ℚ (UqAt sl2 1 qNeg) c • p =
      (show PolyModule from c • (show Polynomial ℚ from p)) := by
    change raisingHom (algebraMap ℚ _ c) (show Polynomial ℚ from p) = _
    rw [AlgHom.commutes, Module.algebraMap_end_apply]
  refine ⟨fun m => AddSubmonoid.subset_closure ⟨0, zero_mem _, fun i => ?_⟩, ?_⟩
  · simp only [Pi.zero_apply, zpow_zero, Units.val_one, map_one, one_smul]
    change raisingHom (UqAt.gen sl2 1 qNeg (.K i)) (show Polynomial ℚ from m) = m
    rw [hK]
    try rfl
  · rintro ⟨hlf, -⟩
    obtain ⟨N, h1, hN⟩ := hlf (show PolyModule from (1 : Polynomial ℚ))
    have hall (p : Polynomial ℚ) : (show PolyModule from p) ∈ N := by
      induction p using Polynomial.induction_on' with
      | add p q hp hq => exact N.add_mem hp hq
      | monomial n a =>
        have h2 := N.smul_mem
          (algebraMap ℚ (UqAt sl2 1 qNeg) a * UqAt.gen sl2 1 qNeg (.E ()) ^ n) h1
        convert h2 using 1
        change Polynomial.monomial n a = raisingHom
          (algebraMap ℚ _ a * UqAt.gen sl2 1 qNeg (.E ()) ^ n) (1 : Polynomial ℚ)
        rw [map_mul, map_pow, AlgHom.commutes, hE, LinearMap.pow_mulLeft, Module.End.mul_apply,
          LinearMap.mulLeft_apply, mul_one, Module.algebraMap_end_apply,
          Polynomial.smul_X_eq_monomial]
    let f : (ModuleCat.restrictScalars (algebraMap ℚ (UqAt sl2 1 qNeg))).obj
        (ModuleCat.of (UqAt sl2 1 qNeg) N) →ₗ[ℚ] Polynomial ℚ :=
      { toFun := fun n => (show Polynomial ℚ from (show N from n).1)
        map_add' := fun _ _ => rfl
        map_smul' := fun c n => hsmul c (show N from n).1 }
    exact Polynomial.not_finite (R := ℚ)
      (Module.Finite.of_surjective (hM := hN) f fun p =>
        ⟨(⟨show PolyModule from p, hall p⟩ : N), rfl⟩)

/-- `IsLocallyFiniteOver` is invariant under isomorphism of modules. -/
theorem isLocallyFinite_of_iso {R U : Type} [CommRing R] [Ring U] [Algebra R U]
    {M N : ModuleCat.{0} U} (e : M ≅ N) (h : IsLocallyFiniteOver R M) : IsLocallyFiniteOver R N := by
  intro n
  obtain ⟨P, hP, hfin⟩ := h (e.inv n)
  refine ⟨P.map e.hom.hom, ⟨e.inv n, hP, by simp only [Iso.inv_hom_id_apply]⟩, ?_⟩
  let f : (ModuleCat.restrictScalars (algebraMap R U)).obj (ModuleCat.of U P) →ₗ[R]
      (ModuleCat.restrictScalars (algebraMap R U)).obj (ModuleCat.of U (P.map e.hom.hom)) :=
    { toFun := fun p => (⟨e.hom.hom (show P from p).1, (show P from p).1, (show P from p).2, rfl⟩ :
        P.map e.hom.hom)
      map_add' := fun _ _ => Subtype.ext (map_add e.hom.hom _ _)
      map_smul' := fun c p =>
        Subtype.ext (map_smul e.hom.hom (algebraMap R U c) (show P from p).1) }
  exact Module.Finite.of_surjective (hM := hfin) f fun p => by
    obtain ⟨_, x, hx, rfl⟩ := (show P.map e.hom.hom from p)
    exact ⟨(⟨x, hx⟩ : P), rfl⟩

/-- `Rep_q(G)` is nonempty for every `G`: the trivial representation is one of its objects. -/
theorem integrableRep_nonempty {k : Type} [Field k] {I : Type} (A : Matrix I I ℤ) (d : I → ℕ)
    (hAd : IsCartanSymmetriser A d) (q : kˣ) (X : CharacterLattice A) :
    Nonempty (IntegrableRep A k d q hAd X) :=
  ⟨⟨ModuleCat.of (UqAt A d q) (CharModule A d q 1 (mul_one 1)),
    trivial_isIntegrableRep A d hAd q X⟩⟩

/-- `ℚ[x]` with `E = x·` is not isomorphic to any object of the category `Rep_q(SL₂)` at `q = -1`:
it is not in the essential image of the inclusion `Rep_q(SL₂) ⥤ U_q(sl₂)-Mod`. -/
theorem poly_not_mem_essImage_integrableRep :
    ¬ ((IsIntegrableRep sl2 ℚ 1 qNeg sl2_isCartanSymmetriser
        (CharacterLattice.weightLattice sl2)).ι :
        IntegrableRep sl2 ℚ 1 qNeg sl2_isCartanSymmetriser (CharacterLattice.weightLattice sl2) ⥤
          _).essImage
      (ModuleCat.of (UqAt sl2 1 qNeg) PolyModule) := by
  rintro ⟨Y, ⟨e⟩⟩
  exact poly_typeOne_not_isIntegrableRep.2
    ⟨isLocallyFinite_of_iso e Y.property.1, poly_typeOne_not_isIntegrableRep.1⟩

/-- At `X = ℤ^I` (simply connected `G`), type 1 with weights in `X` is type I in the sense of
`QuantumGroup.IsTypeI`. -/
theorem isTypeOneIn_weightLattice_iff {k : Type*} [Field k] {I : Type} (A : Matrix I I ℤ)
    (d : I → ℕ) (q : kˣ) (M : Type*) [AddCommGroup M] [Module (UqAt A d q) M] :
    IsTypeOneIn A d q (CharacterLattice.weightLattice A) M ↔ IsTypeI A d q M := by
  unfold IsTypeOneIn IsTypeI
  simp only [CharacterLattice.weightLattice, AddSubgroup.mem_top, true_and]

/-- The two-dimensional representation `V(1)` of `U_q(sl₂)` at `q = 2`, as matrices on the weight
basis `v₁, v₋₁`: `E = e₁₂`, `F = e₂₁`, `K = diag(q, q⁻¹)`, `K⁻¹ = diag(q⁻¹, q)`. -/
def vOneHom : UqAt sl2 1 qTwo →ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ :=
  RingQuot.liftAlgHom ℚ ⟨FreeAlgebra.lift ℚ fun
    | .E _ => !![0, 1; 0, 0] | .F _ => !![0, 0; 1, 0]
    | .K _ => !![2, 0; 0, 2⁻¹] | .Kinv _ => !![2⁻¹, 0; 0, 2], by
      rintro _ _ h
      cases h <;> first
        | exact absurd (Subsingleton.elim _ _) ‹_ ≠ _›
        | (simp only [map_mul, map_one, map_sub, map_smul, FreeAlgebra.lift_ι_apply,
            Matrix.mul_fin_two, Matrix.one_fin_two, Matrix.smul_of, Matrix.of_sub_of, sl2,
            Matrix.of_apply, qTwo, Pi.one_apply, pow_one, Units.val_mk0, Units.val_inv_eq_inv_val,
            Units.val_zpow_eq_zpow_val] <;>
           norm_num)⟩

/-- The carrier `ℚ²` of `V(1)`. -/
def VOne : Type := Fin 2 → ℚ

instance : AddCommGroup VOne := inferInstanceAs (AddCommGroup (Fin 2 → ℚ))

instance : Module (UqAt sl2 1 qTwo) VOne :=
  Module.compHom (Fin 2 → ℚ) (Matrix.toLinAlgEquiv'.toAlgHom.comp vOneHom).toRingHom

/-- At the generic parameter `q = 2`, `V(1)` (weights `±1`) is an object of `Rep_q(SL₂)`
(`X = ℤ`) but not of `Rep_q(PGL₂)` (`X = 2ℤ`). -/
theorem vOne_isIntegrableRep_sl2_not_pgl2 :
    IsIntegrableRep sl2 ℚ 1 qTwo sl2_isCartanSymmetriser (CharacterLattice.weightLattice sl2)
        (ModuleCat.of (UqAt sl2 1 qTwo) VOne) ∧
      ¬ IsIntegrableRep sl2 ℚ 1 qTwo sl2_isCartanSymmetriser evenLattice
        (ModuleCat.of (UqAt sl2 1 qTwo) VOne) := by
  have hK (i : Unit) (v : Fin 2 → ℚ) : UqAt.gen sl2 1 qTwo (.K i) • (show VOne from v) =
      (show VOne from ![2 * v 0, 2⁻¹ * v 1]) := by
    change Matrix.toLin' (vOneHom (UqAt.gen sl2 1 qTwo (.K i))) v = _
    rw [UqAt.gen, vOneHom, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply,
      Matrix.toLin'_apply]
    funext j
    fin_cases j <;> simp only [Matrix.mulVec, dotProduct, Fin.zero_eta, Fin.mk_one,
      Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.sum_univ_two, zero_mul, add_zero, zero_add]
  have hsmul (c : ℚ) (v : Fin 2 → ℚ) :
      algebraMap ℚ (UqAt sl2 1 qTwo) c • (show VOne from v) = (show VOne from c • v) := by
    change Matrix.toLin' (vOneHom (algebraMap ℚ _ c)) v = _
    rw [AlgHom.commutes, Matrix.toLin'_apply, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec,
      Matrix.one_mulVec]
  refine ⟨⟨fun m => ⟨⊤, Submodule.mem_top, ?_⟩, fun m => ?_⟩, ?_⟩
  · let f : (Fin 2 → ℚ) →ₗ[ℚ] (ModuleCat.restrictScalars (algebraMap ℚ (UqAt sl2 1 qTwo))).obj
        (ModuleCat.of (UqAt sl2 1 qTwo) (⊤ : Submodule (UqAt sl2 1 qTwo) VOne)) :=
      { toFun := fun v => (⟨show VOne from v, Submodule.mem_top⟩ :
          (⊤ : Submodule (UqAt sl2 1 qTwo) VOne))
        map_add' := fun _ _ => rfl
        map_smul' := fun c v => Subtype.ext (hsmul c v).symm }
    exact Module.Finite.of_surjective f fun n =>
      ⟨(show VOne from (show (⊤ : Submodule _ VOne) from n).1), rfl⟩
  · let v : Fin 2 → ℚ := m
    have hm : m = (show VOne from Pi.single 0 (v 0)) + (show VOne from Pi.single 1 (v 1)) := by
      change v = Pi.single 0 (v 0) + Pi.single 1 (v 1)
      funext j
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Pi.add_apply,
        Pi.single_eq_same, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true, Pi.single_eq_of_ne,
        add_zero, zero_add]
    rw [hm]
    refine add_mem (AddSubmonoid.subset_closure ⟨fun _ => 1, AddSubgroup.mem_top _, fun i => ?_⟩)
      (AddSubmonoid.subset_closure ⟨fun _ => -1, AddSubgroup.mem_top _, fun i => ?_⟩)
    · rw [hK, hsmul]
      funext j
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Pi.single_eq_same,
        ne_eq, one_ne_zero, not_false_eq_true, Pi.single_eq_of_ne, mul_zero, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, qTwo, Pi.one_apply, pow_one, zpow_ofNat,
        Units.val_mk0, Pi.smul_apply, smul_eq_mul]
    · rw [hK, hsmul]
      funext j
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Pi.single_eq_same,
        ne_eq, zero_ne_one, not_false_eq_true, Pi.single_eq_of_ne, mul_zero, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, qTwo, Pi.one_apply, pow_one, Int.reduceNeg,
        zpow_neg, zpow_ofNat, Units.val_inv_eq_inv_val, Units.val_mk0, Pi.smul_apply, smul_eq_mul]
  · rintro ⟨-, h⟩
    have hS : {x : VOne | ∃ l ∈ evenLattice.toAddSubgroup, ∀ i, UqAt.gen sl2 1 qTwo (.K i) • x =
        algebraMap ℚ (UqAt sl2 1 qTwo) (((qTwo ^ (1 : Unit → ℕ) i) ^ l i : ℚˣ) : ℚ) • x} ⊆
        ((⊥ : AddSubmonoid VOne) : Set VOne) := by
      rintro (x : Fin 2 → ℚ) ⟨l, hlX, hl⟩
      have key := hl ()
      rw [hK, hsmul] at key
      have hlX' : (Int.castAddHom (ZMod 2)).comp (Pi.evalAddMonoidHom (fun _ : Unit => ℤ) ()) l =
          0 := hlX
      simp only [AddMonoidHom.comp_apply, Pi.evalAddMonoidHom_apply, Int.coe_castAddHom] at hlX'
      have hev : Even (l ()) :=
        even_iff_two_dvd.2 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 hlX')
      have k0 := congrFun key 0
      have k1 := congrFun key 1
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        qTwo, Pi.one_apply, pow_one, Units.val_zpow_eq_zpow_val, Units.val_mk0, Pi.smul_apply,
        smul_eq_mul, mul_eq_mul_right_iff] at k0 k1
      have hx0 : x 0 = 0 := k0.resolve_left fun h2 => by
        have := zpow_right_injective₀ (a := (2 : ℚ)) (by norm_num) (by norm_num)
          (show (2 : ℚ) ^ (1 : ℤ) = 2 ^ l () by rw [zpow_one]; exact h2)
        rw [← this] at hev
        exact absurd hev (by decide)
      have hx1 : x 1 = 0 := k1.resolve_left fun h2 => by
        have := zpow_right_injective₀ (a := (2 : ℚ)) (by norm_num) (by norm_num)
          (show (2 : ℚ) ^ (-1 : ℤ) = 2 ^ l () by rw [zpow_neg_one]; exact h2)
        rw [← this] at hev
        exact absurd hev (by decide)
      refine (AddSubmonoid.mem_bot (M := VOne)).2 (funext fun j => ?_)
      fin_cases j
      exacts [hx0, hx1]
    have h1 := AddSubmonoid.closure_le.2 hS (h (show VOne from Pi.single 0 1))
    have h2 := congrFun (AddSubmonoid.mem_bot.1 h1) 0
    simp only [Fin.isValue, Pi.single_eq_same] at h2
    exact one_ne_zero h2

/-- The coefficient `[n]_q [1 - n]_q = (10 - 2 · 4ⁿ - 8 · 4⁻ⁿ) / 9` (at `q = 2`) of
`E v_n = [n]_q [1 - n]_q v_{n-1}` in the Verma module `M(0)`. -/
def vermaCoeff (n : ℕ) : ℚ := (10 - 2 * 4 ^ n - 8 * (4 ^ n)⁻¹) / 9

/-- The Verma module `M(0)` of `U_q(sl₂)` at `q = 2`, on the basis `v_n = F^n v_0` (`n ∈ ℕ`) of
`ℚ^{(ℕ)}`: `F v_n = v_{n+1}`, `K^{±1} v_n = q^{∓2n} v_n`, `E v_n = [n]_q [1 - n]_q v_{n-1}`. -/
def vermaHom : UqAt sl2 1 qTwo →ₐ[ℚ] Module.End ℚ (ℕ →₀ ℚ) :=
  RingQuot.liftAlgHom ℚ ⟨FreeAlgebra.lift ℚ fun
    | .E _ => Finsupp.lsum ℚ fun n => vermaCoeff n • Finsupp.lsingle (n - 1)
    | .F _ => Finsupp.lmapDomain ℚ ℚ (· + 1)
    | .K _ => Finsupp.lsum ℚ fun n => (4 : ℚ)⁻¹ ^ n • Finsupp.lsingle n
    | .Kinv _ => Finsupp.lsum ℚ fun n => (4 : ℚ) ^ n • Finsupp.lsingle n, by
      have h0 : vermaCoeff 0 = 0 := by norm_num [vermaCoeff]
      have hE (n : ℕ) (c : ℚ) : (Finsupp.lsum ℚ fun n =>
          vermaCoeff n • Finsupp.lsingle (R := ℚ) (M := ℚ) (n - 1)) (Finsupp.single n c) =
            Finsupp.single (n - 1) (vermaCoeff n * c) := by
        rw [Finsupp.lsum_single, LinearMap.smul_apply, Finsupp.lsingle_apply, Finsupp.smul_single,
          smul_eq_mul]
      have hF (n : ℕ) (c : ℚ) : Finsupp.lmapDomain ℚ ℚ (· + 1) (Finsupp.single n c) =
          Finsupp.single (n + 1) c := by
        rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
      have hK (a : ℚ) (n : ℕ) (c : ℚ) : (Finsupp.lsum ℚ fun n =>
          a ^ n • Finsupp.lsingle (R := ℚ) (M := ℚ) n) (Finsupp.single n c) =
            Finsupp.single n (a ^ n * c) := by
        rw [Finsupp.lsum_single, LinearMap.smul_apply, Finsupp.lsingle_apply, Finsupp.smul_single,
          smul_eq_mul]
      rintro _ _ h
      cases h <;> first
        | exact absurd (Subsingleton.elim _ _) ‹_ ≠ _›
        | (refine Finsupp.lhom_ext fun n c => ?_
           rcases n with _ | n <;>
           simp only [map_mul, map_one, map_sub, map_smul, FreeAlgebra.lift_ι_apply,
             Module.End.mul_apply, Module.End.one_apply, LinearMap.smul_apply, LinearMap.sub_apply,
             hE, hF, hK, h0, Finsupp.smul_single, smul_eq_mul, zero_mul, Finsupp.single_zero,
             sub_zero, Nat.add_sub_cancel, map_zero, smul_zero, qTwo, Pi.one_apply, pow_one, sl2,
             Matrix.of_apply, Units.val_mk0, Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val,
             zero_add, ← Finsupp.single_sub] <;>
           congr 1 <;> (try simp only [vermaCoeff, inv_pow]) <;> field_simp <;> ring)⟩

/-- The carrier `ℚ^{(ℕ)}` of the Verma module `M(0)`. -/
def VermaZero : Type := ℕ →₀ ℚ

instance : AddCommGroup VermaZero := inferInstanceAs (AddCommGroup (ℕ →₀ ℚ))

instance : Module (UqAt sl2 1 qTwo) VermaZero :=
  Module.compHom (ℕ →₀ ℚ) vermaHom.toRingHom

/-- At the generic parameter `q = 2`, the Verma module `M(0)` is of type 1 (weights `-2n`) but not
locally finite-dimensional (`F^n v_0 = v_n`), so it is not an object of `Rep_q(SL₂)`. -/
theorem verma_typeOne_not_isIntegrableRep :
    IsTypeOneIn sl2 1 qTwo (CharacterLattice.weightLattice sl2) VermaZero ∧
      ¬ IsIntegrableRep sl2 ℚ 1 qTwo sl2_isCartanSymmetriser (CharacterLattice.weightLattice sl2)
        (ModuleCat.of (UqAt sl2 1 qTwo) VermaZero) := by
  have hK (i : Unit) (n : ℕ) (c : ℚ) : UqAt.gen sl2 1 qTwo (.K i) •
      (show VermaZero from Finsupp.single n c) =
        (show VermaZero from Finsupp.single n ((4 : ℚ)⁻¹ ^ n * c)) := by
    change vermaHom (UqAt.gen sl2 1 qTwo (.K i)) (Finsupp.single n c) = _
    rw [UqAt.gen, vermaHom, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
    simp only [inv_pow, Finsupp.coe_lsum, LinearMap.coe_smul, Pi.smul_apply, Finsupp.lsingle_apply,
      Finsupp.single_zero, smul_zero, Finsupp.sum_single_index, Finsupp.smul_single, smul_eq_mul]
  have hF (n : ℕ) : vermaHom (UqAt.gen sl2 1 qTwo (.F ()) ^ n) (Finsupp.single 0 1) =
      Finsupp.single n 1 := by
    rw [map_pow]
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, ih, UqAt.gen, vermaHom,
        RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
      simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  have hsmul (c : ℚ) (v : ℕ →₀ ℚ) :
      algebraMap ℚ (UqAt sl2 1 qTwo) c • (show VermaZero from v) = (show VermaZero from c • v) := by
    change vermaHom (algebraMap ℚ _ c) v = _
    rw [AlgHom.commutes, Module.algebraMap_end_apply]
  refine ⟨fun (m : ℕ →₀ ℚ) => ?_, ?_⟩
  · induction m using Finsupp.induction_linear with
    | zero => exact zero_mem _
    | add f g hf hg => exact add_mem hf hg
    | single n c =>
      refine AddSubmonoid.subset_closure
        ⟨fun _ => -(2 * n : ℤ), AddSubgroup.mem_top _, fun i => ?_⟩
      rw [hK, hsmul]
      simp only [inv_pow, qTwo, Pi.one_apply, pow_one, zpow_neg, Units.val_inv_eq_inv_val,
        Units.val_zpow_eq_zpow_val, Units.val_mk0, Finsupp.smul_single, smul_eq_mul]
      rw [zpow_mul, zpow_natCast]
      norm_num
      rfl
  · rintro ⟨hlf, -⟩
    obtain ⟨N, h1, hN⟩ := hlf (show VermaZero from Finsupp.single 0 1)
    have hall (p : ℕ →₀ ℚ) : (show VermaZero from p) ∈ N := by
      induction p using Finsupp.induction_linear with
      | zero => exact N.zero_mem
      | add f g hf hg => exact N.add_mem hf hg
      | single n c =>
        have h2 := N.smul_mem
          (algebraMap ℚ (UqAt sl2 1 qTwo) c * UqAt.gen sl2 1 qTwo (.F ()) ^ n) h1
        convert h2 using 1
        change Finsupp.single n c = vermaHom
          (algebraMap ℚ _ c * UqAt.gen sl2 1 qTwo (.F ()) ^ n) (Finsupp.single 0 1)
        rw [map_mul, Module.End.mul_apply, hF, AlgHom.commutes, Module.algebraMap_end_apply,
          Finsupp.smul_single, smul_eq_mul, mul_one]
    let f : (ModuleCat.restrictScalars (algebraMap ℚ (UqAt sl2 1 qTwo))).obj
        (ModuleCat.of (UqAt sl2 1 qTwo) N) →ₗ[ℚ] ℕ →₀ ℚ :=
      { toFun := fun n => (show ℕ →₀ ℚ from (show N from n).1)
        map_add' := fun _ _ => rfl
        map_smul' := fun c n => hsmul c (show N from n).1 }
    have : Module.Finite ℚ (ℕ →₀ ℚ) := Module.Finite.of_surjective (hM := hN) f fun p =>
      ⟨(⟨show VermaZero from p, hall p⟩ : N), rfl⟩
    have := Module.Finite.finite_basis (Finsupp.basisSingleOne (R := ℚ) (ι := ℕ))
    exact not_finite ℕ

/-- The root lattice `{λ | λ₀ even}` of `B₂`, spanned by the columns `(2, -1)` and `(-2, 2)`, is
a character lattice (that of the adjoint group `SO₅`); it contains neither row `(-1, 2)`. -/
theorem so5_characterLattice :
    ∃ X : CharacterLattice b2, X.toAddSubgroup =
      ((Int.castAddHom (ZMod 2)).comp (Pi.evalAddMonoidHom (fun _ : Fin 2 => ℤ) 0)).ker := by
  refine ⟨CharacterLattice.mk
    ((Int.castAddHom (ZMod 2)).comp (Pi.evalAddMonoidHom (fun _ : Fin 2 => ℤ) 0)).ker
    (fun j => ?_) inferInstance, rfl⟩
  rw [AddMonoidHom.mem_ker]
  simp only [AddMonoidHom.comp_apply, Pi.evalAddMonoidHom_apply, Int.coe_castAddHom]
  fin_cases j
  · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 ⟨1, by
    simp only [b2, Int.reduceNeg, Fin.isValue, Fin.zero_eta, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_fin_one, Nat.cast_ofNat, mul_one]⟩
  · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 ⟨-1, by
    simp only [b2, Int.reduceNeg, Fin.isValue, Fin.mk_one, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val_zero, Nat.cast_ofNat, mul_neg,
      mul_one]⟩

/-- At `q = -1`, a nonzero `U_q(sl₂)`-module on which `K` acts by `-1 = q¹` (weight `1`) is not of
type 1 with weights in any character lattice `W ∌ 1` (such as `2ℤ`, for `PGL₂`). Catches a type 1
condition that forgets `λ ∈ X`.
Catalogue: qt-def-category-of-integrable-type-1-representations-of-a-quantum-g. -/
theorem neg_K_not_isTypeOneIn_of_one_not_mem :
    ∀ (W : CharacterLattice (Matrix.of fun _ _ : Unit => (2 : ℤ))),
      (fun _ => (1 : ℤ)) ∉ W.toAddSubgroup →
      ∀ (M : Type) [AddCommGroup M]
        [Module (UqAt (Matrix.of fun _ _ : Unit => (2 : ℤ)) 1 (-1 : ℚˣ)) M],
        (∀ m : M, UqAt.gen (Matrix.of fun _ _ : Unit => (2 : ℤ)) 1 (-1 : ℚˣ) (.K ()) • m = -m) →
        ∀ m : M, m ≠ 0 →
          ¬ IsTypeOneIn (Matrix.of fun _ _ : Unit => (2 : ℤ)) 1 (-1 : ℚˣ) W M := by
  intro W hW M _ _ hK m hm h
  refine hm (AddSubmonoid.mem_bot.1 (AddSubmonoid.closure_le.2 ?_ (h m)))
  rintro x ⟨l, hl, hx⟩
  obtain ⟨a, ha | ha⟩ := Int.even_or_odd' (l ())
  · have key := hx ()
    rw [hK] at key
    simp only [Pi.one_apply, pow_one, ha, zpow_mul, Units.val_one, even_two, Even.neg_one_zpow,
      one_zpow, map_one, one_smul] at key
    have h2 : algebraMap ℚ (UqAt (Matrix.of fun _ _ : Unit => (2 : ℤ)) 1 (-1 : ℚˣ)) 2 • x = 0 := by
      rw [map_ofNat, two_smul]
      nth_rw 1 [← key]
      exact neg_add_cancel x
    have h3 := congrArg (algebraMap ℚ (UqAt (Matrix.of fun _ _ : Unit => (2 : ℤ)) 1 (-1 : ℚˣ))
      2⁻¹ • ·) h2
    simp only [smul_zero, smul_smul, ← map_mul, inv_mul_cancel₀ (two_ne_zero (α := ℚ)), map_one,
      one_smul] at h3
    exact h3
  · refine absurd ?_ hW
    have hr := W.root_mem ()
    have : (fun _ => (1 : ℤ)) = l - a • (fun i => (Matrix.of fun _ _ : Unit => (2 : ℤ)) i ()) := by
      funext u
      simp only [Pi.sub_apply, Pi.smul_apply, Matrix.of_apply, smul_eq_mul, ha]
      ring
    rw [this]
    exact sub_mem hl (zsmul_mem hr a)

/-- At `q = 2`, a nonzero `U_q(sl₂)`-module on which `K` acts by `-1` (type 2) is of type 1 for no
character lattice. Catches a type 1 condition that admits signs `K ↦ ±q^{d λ}`.
Catalogue: qt-def-category-of-integrable-type-1-representations-of-a-quantum-g. -/
theorem neg_K_not_isTypeOneIn_two :
    ∀ (W : CharacterLattice (Matrix.of fun _ _ : Unit => (2 : ℤ))) (M : Type) [AddCommGroup M]
      [Module (UqAt (Matrix.of fun _ _ : Unit => (2 : ℤ)) 1 (Units.mk0 (2 : ℚ) two_ne_zero)) M],
      (∀ m : M, UqAt.gen (Matrix.of fun _ _ : Unit => (2 : ℤ)) 1 (Units.mk0 (2 : ℚ) two_ne_zero)
        (.K ()) • m = -m) →
      ∀ m : M, m ≠ 0 →
        ¬ IsTypeOneIn (Matrix.of fun _ _ : Unit => (2 : ℤ)) 1 (Units.mk0 (2 : ℚ) two_ne_zero) W
          M := by
  intro W M _ _ hK m hm h
  refine hm (AddSubmonoid.mem_bot.1 (AddSubmonoid.closure_le.2 ?_ (h m)))
  rintro x ⟨l, -, hx⟩
  have key := hx ()
  rw [hK] at key
  simp only [Pi.one_apply, pow_one, Units.val_zpow_eq_zpow_val, Units.val_mk0] at key
  have hc : (2 : ℚ) ^ l () + 1 ≠ 0 := (add_pos (zpow_pos (by norm_num) _) one_pos).ne'
  have h2 : algebraMap ℚ (UqAt (Matrix.of fun _ _ : Unit => (2 : ℤ)) 1
      (Units.mk0 (2 : ℚ) two_ne_zero)) ((2 : ℚ) ^ l () + 1) • x = 0 := by
    rw [map_add, map_one, add_smul, one_smul, ← key, neg_add_cancel]
  have h3 := congrArg (algebraMap ℚ (UqAt (Matrix.of fun _ _ : Unit => (2 : ℤ)) 1
    (Units.mk0 (2 : ℚ) two_ne_zero)) ((2 : ℚ) ^ l () + 1)⁻¹ • ·) h2
  simp only [smul_zero, smul_smul, ← map_mul, inv_mul_cancel₀ hc, map_one, one_smul] at h3
  exact h3

/-- At `q = -1`, `ℚ[x]` with `E = x·` (any `U_q(sl₂)`-action with that `E`) is not an object of
`Rep_q(G)` for any `G`: `1` generates all of `ℚ[x]`. Catches a `Rep_q(G)` without local finiteness. Catalogue: qt-def-category-of-integrable-type-1-representations-of-a-quantum-g. -/
theorem polynomial_not_isIntegrableRep :
    ∀ (W : CharacterLattice (Matrix.of fun _ _ : Unit => (2 : ℤ)))
      [Module (UqAt (Matrix.of fun _ _ : Unit => (2 : ℤ)) 1 (-1 : ℚˣ)) (Polynomial ℚ)],
      (∀ p : Polynomial ℚ, UqAt.gen (Matrix.of fun _ _ : Unit => (2 : ℤ)) 1 (-1 : ℚˣ) (.E ()) • p =
        Polynomial.X * p) →
      (∀ (c : ℚ) (p : Polynomial ℚ),
        algebraMap ℚ (UqAt (Matrix.of fun _ _ : Unit => (2 : ℤ)) 1 (-1 : ℚˣ)) c • p =
          Polynomial.C c * p) →
      ∀ hAd : IsCartanSymmetriser (Matrix.of fun _ _ : Unit => (2 : ℤ)) 1,
      ¬ IsIntegrableRep (Matrix.of fun _ _ : Unit => (2 : ℤ)) ℚ 1 (-1 : ℚˣ) hAd W
        (ModuleCat.of (UqAt (Matrix.of fun _ _ : Unit => (2 : ℤ)) 1 (-1 : ℚˣ)) (Polynomial ℚ)) := by
  rintro W _ hE hsmul _ ⟨hlf, -⟩
  obtain ⟨N, h1, hN⟩ := hlf (1 : Polynomial ℚ)
  have hall (p : Polynomial ℚ) : p ∈ N := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => exact N.add_mem hp hq
    | monomial n a =>
      have h2 := N.smul_mem (algebraMap ℚ _ a *
        UqAt.gen (Matrix.of fun _ _ : Unit => (2 : ℤ)) 1 (-1 : ℚˣ) (.E ()) ^ n) h1
      have hpow (n : ℕ) : UqAt.gen (Matrix.of fun _ _ : Unit => (2 : ℤ)) 1 (-1 : ℚˣ) (.E ()) ^ n •
          (1 : Polynomial ℚ) = Polynomial.X ^ n := by
        induction n with
        | zero => rw [pow_zero, one_smul, pow_zero]
        | succ n ih => rw [pow_succ', mul_smul, ih, hE, pow_succ']
      rwa [mul_smul, hpow, hsmul, ← Polynomial.monomial_zero_left, Polynomial.monomial_mul_X_pow,
        zero_add] at h2
  let f : (ModuleCat.restrictScalars (algebraMap ℚ (UqAt (Matrix.of fun _ _ : Unit => (2 : ℤ)) 1
      (-1 : ℚˣ)))).obj (ModuleCat.of (UqAt (Matrix.of fun _ _ : Unit => (2 : ℤ)) 1 (-1 : ℚˣ)) N)
        →ₗ[ℚ] Polynomial ℚ :=
    { toFun := fun n => (show N from n).1
      map_add' := fun _ _ => rfl
      map_smul' := fun c n => (hsmul c (show N from n).1).trans (Polynomial.C_mul' c _) }
  exact Polynomial.not_finite (R := ℚ)
    (Module.Finite.of_surjective (hM := hN) f fun p => ⟨(⟨p, hall p⟩ : N), rfl⟩)

/-- The lattice `{λ | λ₀ even}` is a character lattice of `B₂` (Cartan matrix `!![2, -2; -1, 2]`,
columns the roots): the root lattice of `SO₅`. It contains no row `(-1, 2)`, so it catches roots
read off the rows of the Cartan matrix.
Catalogue: qt-def-category-of-integrable-type-1-representations-of-a-quantum-g. -/
theorem b2_rootLattice_characterLattice :
    ∃ X : CharacterLattice (!![2, -2; -1, 2] : Matrix (Fin 2) (Fin 2) ℤ), X.toAddSubgroup =
      ((Int.castAddHom (ZMod 2)).comp (Pi.evalAddMonoidHom (fun _ : Fin 2 => ℤ) 0)).ker := by
  refine ⟨CharacterLattice.mk
    ((Int.castAddHom (ZMod 2)).comp (Pi.evalAddMonoidHom (fun _ : Fin 2 => ℤ) 0)).ker
    (fun j => ?_) inferInstance, rfl⟩
  rw [AddMonoidHom.mem_ker]
  fin_cases j <;> decide

/-- Over a finite field at `q = 1`, every element of an object of `Rep_q(SL₂)` lies in the image of
a morphism from a finite object: local finiteness, read through the category alone. Catches a
`Rep_q(G)` that is all `U_q(𝔤)`-modules.
Catalogue: qt-def-category-of-integrable-type-1-representations-of-a-quantum-g. -/
theorem integrableRep_finite_field_locallyFinite :
    ∀ (k : Type) [Field k] [Finite k] (W : CharacterLattice (Matrix.of fun _ _ : Unit => (2 : ℤ)))
      (hAd : IsCartanSymmetriser (Matrix.of fun _ _ : Unit => (2 : ℤ)) 1)
      (Y : IntegrableRep (Matrix.of fun _ _ : Unit => (2 : ℤ)) k 1 1 hAd W) (y : ToType Y),
      ∃ (Z : IntegrableRep (Matrix.of fun _ _ : Unit => (2 : ℤ)) k 1 1 hAd W) (f : Z ⟶ Y),
        Finite (ToType Z) ∧ y ∈ Set.range f := by
  intro k _ _ W hAd Y y
  obtain ⟨hlf, ht⟩ := Y.property
  obtain ⟨N, hyN, hfin⟩ := hlf y
  have hNfin : Finite N := Module.finite_of_finite k (M := (ModuleCat.restrictScalars
    (algebraMap k (UqAt (Matrix.of fun _ _ : Unit => (2 : ℤ)) 1 (1 : kˣ)))).obj
      (ModuleCat.of (UqAt (Matrix.of fun _ _ : Unit => (2 : ℤ)) 1 (1 : kˣ)) N))
  have hK (i : Unit) (m : Y.obj) :
      UqAt.gen (Matrix.of fun _ _ : Unit => (2 : ℤ)) 1 (1 : kˣ) (.K i) • m = m := by
    induction ht m using AddSubmonoid.closure_induction with
    | mem x hx =>
      obtain ⟨l, -, hl⟩ := hx
      rw [hl i]
      simp only [one_pow, one_zpow, Units.val_one, map_one, one_smul]
    | zero => exact smul_zero _
    | add x z _ _ hx hz => rw [smul_add, hx, hz]
  let Z : IntegrableRep (Matrix.of fun _ _ : Unit => (2 : ℤ)) k 1 1 hAd W :=
    ⟨ModuleCat.of _ N, fun n => ⟨⊤, Submodule.mem_top, @Module.Finite.of_finite _ _ _ _ _
      (Subtype.finite : Finite (⊤ : Submodule _ N))⟩,
      fun n => AddSubmonoid.subset_closure ⟨0, zero_mem _, fun i => Subtype.ext (by
        simp only [Pi.zero_apply, zpow_zero, Units.val_one, map_one, one_smul]
        exact hK i n.1)⟩⟩
  exact ⟨Z, ObjectProperty.homMk (ModuleCat.ofHom N.subtype), hNfin, ⟨⟨y, hyN⟩, rfl⟩⟩

/-- `B₂`, `!![2, -2; -1, 2]` (columns the roots) with `d = (1, 2)`, is a Cartan matrix of finite
type with a symmetriser: rank `2`, not simply laced (`d_0 a_01 = -2 = d_1 a_10`).
Catalogue: qt-def-category-of-integrable-type-1-representations-of-a-quantum-g. -/
theorem b2_isCartanSymmetriser :
    IsCartanSymmetriser (!![2, -2; -1, 2] : Matrix (Fin 2) (Fin 2) ℤ) ![1, 2] where
  diag i := by fin_cases i <;> rfl
  offDiag i j h := by fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | decide
  pos i := by fin_cases i <;> decide
  symm i j := by fin_cases i <;> fin_cases j <;> rfl
  finite := inferInstance
  posDef v hv := by
    have h0 : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h
      rw [not_or, not_not, not_not] at h
      exact hv (Finsupp.ext fun u => by fin_cases u <;> [exact h.1; exact h.2])
    simp only [Finsupp.sum_fintype, mul_zero, zero_mul, add_zero, implies_true,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.empty_val', Nat.cast_one,
      Nat.cast_ofNat]
    rcases h0 with h | h
    · nlinarith [mul_self_pos.2 h, sq_nonneg (v 0 - v 1), sq_nonneg (v 1)]
    · nlinarith [mul_self_pos.2 h, sq_nonneg (v 0 - v 1), sq_nonneg (v 0)]

/-- The matrix `(1)` with `d = 1` has every clause but the diagonal `a_ii = 2` (it is not a Cartan
matrix). Catalogue: qt-def-category-of-integrable-type-1-representations-of-a-quantum-g. -/
theorem not_isCartanSymmetriser_diag :
    ¬ IsCartanSymmetriser (Matrix.of fun _ _ : Unit => (1 : ℤ)) 1 := fun h => by
  have := h.diag ()
  revert this
  decide

/-- `!![2, 1; 1, 2]` with `d = (1, 1)` has every clause but `a_ij ≤ 0` off the diagonal.
Catalogue: qt-def-category-of-integrable-type-1-representations-of-a-quantum-g. -/
theorem not_isCartanSymmetriser_offDiag :
    ¬ IsCartanSymmetriser (!![2, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℤ) ![1, 1] := fun h => by
  have := h.offDiag 0 1 (by decide)
  revert this
  decide

/-- `!![2, -1; -2, 2]` (`B₂`) with `d = (1, 1)` has every clause but `d_i a_ij = d_j a_ji`:
`d_0 a_01 = -1 ≠ -2 = d_1 a_10`. No Killing form gives this `d`.
Catalogue: qt-def-category-of-integrable-type-1-representations-of-a-quantum-g. -/
theorem not_isCartanSymmetriser_symm :
    ¬ IsCartanSymmetriser (!![2, -1; -2, 2] : Matrix (Fin 2) (Fin 2) ℤ) ![1, 1] := fun h => by
  have := h.symm 0 1
  revert this
  decide

/-- The affine Cartan matrix `!![2, -2; -2, 2]` (`A₁⁽¹⁾`) with `d = (1, 1)` has every clause but
positive definiteness: the form vanishes at `v = (1, 1)`.
Catalogue: qt-def-category-of-integrable-type-1-representations-of-a-quantum-g. -/
theorem not_isCartanSymmetriser_posDef :
    ¬ IsCartanSymmetriser (!![2, -2; -2, 2] : Matrix (Fin 2) (Fin 2) ℤ) ![1, 1] := fun h => by
  have := h.posDef (Finsupp.single 0 1 + Finsupp.single 1 1) fun h' => by
    have := congrArg (fun f => f 0) h'
    simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.coe_zero, Pi.zero_apply,
      Finsupp.single_apply] at this
    revert this
    decide
  simp only [Finsupp.sum_fintype, mul_zero, zero_mul, add_zero, implies_true,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.empty_val', Nat.cast_one,
    Finsupp.add_apply, Finsupp.single_apply] at this
  revert this
  decide

/-- The diagonal matrix `2` on `ℕ` with `d = 1` has every clause but finiteness of the index set (an
infinite sum of copies of `sl₂`).
Catalogue: qt-def-category-of-integrable-type-1-representations-of-a-quantum-g. -/
theorem not_isCartanSymmetriser_finite :
    ¬ IsCartanSymmetriser (Matrix.of fun i j : ℕ => if i = j then (2 : ℤ) else 0) 1 :=
  fun h => @not_finite ℕ _ h.finite

/-- A symmetrisable Cartan matrix has its zeros symmetrically placed. -/
theorem isCartanSymmetriser_apply_eq_zero_iff {I : Type} {A : Matrix I I ℤ} {d : I → ℕ}
    (h : IsCartanSymmetriser A d) (i j : I) : A i j = 0 ↔ A j i = 0 := by
  have hi : (d i : ℤ) ≠ 0 := by exact_mod_cast (h.pos i).ne'
  have hj : (d j : ℤ) ≠ 0 := by exact_mod_cast (h.pos j).ne'
  constructor <;> intro h0
  · exact (mul_eq_zero.1
      (by rw [← h.symm i j, h0, mul_zero] : (d j : ℤ) * A j i = 0)).resolve_left hj
  · exact (mul_eq_zero.1
      (by rw [h.symm i j, h0, mul_zero] : (d i : ℤ) * A i j = 0)).resolve_left hi

/-- In finite type two simple roots are joined at most triply: `a_ij a_ji` is `0`, `1`, `2` or `3`
for `i ≠ j`.  The symmetrised form at `-a_ij e_i + 2 e_j` is `2 d_j (4 - a_ij a_ji)`. -/
theorem isCartanSymmetriser_mul_lt_four {I : Type} {A : Matrix I I ℤ} {d : I → ℕ}
    (h : IsCartanSymmetriser A d) {i j : I} (hij : i ≠ j) : A i j * A j i < 4 := by
  classical
  obtain ⟨a, ha⟩ : ∃ a, a = -A i j := ⟨_, rfl⟩
  have hne : Finsupp.single i a + Finsupp.single j 2 ≠ (0 : I →₀ ℤ) := fun h0 => by
    have := DFunLike.congr_fun h0 j
    simp [hij] at this
  have hpos := h.posDef _ hne
  simp [Finsupp.sum_add_index', Finsupp.sum_single_index, mul_add, add_mul,
    Finsupp.sum_add] at hpos
  rw [h.diag, h.diag, ha] at hpos
  have hd : (0 : ℤ) < d j := by exact_mod_cast h.pos j
  have key : 0 < (2 * (d j : ℤ)) * (4 - A i j * A j i) := by
    linear_combination hpos
  exact sub_pos.1 ((mul_pos_iff_of_pos_left (by positivity)).1 key)

/-- The clause `pos` of `IsCartanSymmetriser` follows from `diag` and `posDef`: at
`v = single i 1` the form is `2 * d i`, which is then positive. -/
theorem pos_of_diag_posDef {I : Type} (A : Matrix I I ℤ) (d : I → ℕ) (hdiag : ∀ i, A i i = 2)
    (hposDef : ∀ v : I →₀ ℤ, v ≠ 0 →
      0 < v.sum fun i a => v.sum fun j b => a * ((d i : ℤ) * A i j) * b)
    (i : I) : 0 < d i := by
  have h := hposDef (Finsupp.single i 1) (Finsupp.single_ne_zero.2 one_ne_zero)
  rw [Finsupp.sum_single_index (by rw [Finsupp.sum_single_index (by rw [mul_zero]), zero_mul,
    zero_mul]), Finsupp.sum_single_index (by rw [mul_zero]), hdiag, one_mul, mul_one] at h
  omega

/-- `U_q(sl₂)` at `q = 2` on `ℚ²` for any exponent `d`: `E = e₁₂`, `F = e₂₁`,
`K = diag(2^d, 2^{-d})`, `K⁻¹ = diag(2^{-d}, 2^d)`. -/
def vOneHomD (d : Unit → ℕ) :
    UqAt (Matrix.of fun _ _ : Unit => (2 : ℤ)) d (Units.mk0 (2 : ℚ) two_ne_zero) →ₐ[ℚ]
      Matrix (Fin 2) (Fin 2) ℚ :=
  RingQuot.liftAlgHom ℚ ⟨FreeAlgebra.lift ℚ fun
    | .E _ => !![0, 1; 0, 0] | .F _ => !![0, 0; 1, 0]
    | .K i => !![2 ^ d i, 0; 0, (2 ^ d i)⁻¹] | .Kinv i => !![(2 ^ d i)⁻¹, 0; 0, 2 ^ d i], by
      rintro _ _ h
      cases h <;> first
        | exact absurd (Subsingleton.elim _ _) ‹_ ≠ _›
        | (simp only [map_mul, map_one, map_sub, map_smul, FreeAlgebra.lift_ι_apply,
            Matrix.mul_fin_two, Matrix.one_fin_two, Matrix.smul_of, Matrix.of_sub_of,
            Matrix.of_apply, Units.val_mk0, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
            Units.val_zpow_eq_zpow_val] <;>
           ext a b <;> fin_cases a <;> fin_cases b <;>
             simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
               Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.empty_val', Pi.smul_apply,
               Pi.sub_apply, smul_eq_mul,
               Fin.zero_eta, Fin.mk_one, Fin.isValue, mul_zero, zero_mul, add_zero, zero_add,
               mul_one, one_mul, sub_zero, zero_sub, zpow_neg, zpow_two] <;>
             field_simp <;> ring)⟩

/-- The carrier `ℚ²` of `vOneHomD d`. -/
def VOneD (_d : Unit → ℕ) : Type := Fin 2 → ℚ

instance (d : Unit → ℕ) : AddCommGroup (VOneD d) := inferInstanceAs (AddCommGroup (Fin 2 → ℚ))

instance (d : Unit → ℕ) :
    Module (UqAt (Matrix.of fun _ _ : Unit => (2 : ℤ)) d (Units.mk0 (2 : ℚ) two_ne_zero))
      (VOneD d) :=
  Module.compHom (Fin 2 → ℚ) (Matrix.toLinAlgEquiv'.toAlgHom.comp (vOneHomD d)).toRingHom

/-- The probe: for every symmetriser `d` of the Cartan matrix `(2)` of `sl₂`, at `q = 2` there are
character lattices `X`, `Y` and a module that is an object of `Rep_q(G)` for `X` and not for `Y`
(`X = ℤ`, `Y = 2ℤ`, the module `V(1)` of weights `±1`). With `d` untied from `A`, `d = 0` makes
`K` act by `1` and every `X` give the same objects.
Catalogue: qt-def-category-of-integrable-type-1-representations-of-a-quantum-g. -/
theorem isIntegrableRep_lattice_matters :
    ∀ (d : Unit → ℕ) (hd : IsCartanSymmetriser (Matrix.of fun _ _ : Unit => (2 : ℤ)) d),
      ∃ (X Y : CharacterLattice (Matrix.of fun _ _ : Unit => (2 : ℤ)))
        (M : ModuleCat.{0}
          (UqAt (Matrix.of fun _ _ : Unit => (2 : ℤ)) d (Units.mk0 (2 : ℚ) two_ne_zero))),
        IsIntegrableRep (Matrix.of fun _ _ : Unit => (2 : ℤ)) ℚ d (Units.mk0 (2 : ℚ) two_ne_zero)
            hd X M ∧
          ¬ IsIntegrableRep (Matrix.of fun _ _ : Unit => (2 : ℤ)) ℚ d
            (Units.mk0 (2 : ℚ) two_ne_zero) hd Y M := by
  intro d hd
  have hK (v : Fin 2 → ℚ) : UqAt.gen (Matrix.of fun _ _ : Unit => (2 : ℤ)) d
      (Units.mk0 (2 : ℚ) two_ne_zero) (.K ()) • (show VOneD d from v) =
      (show VOneD d from ![2 ^ d () * v 0, (2 ^ d ())⁻¹ * v 1]) := by
    change Matrix.toLin' (vOneHomD d (UqAt.gen _ d _ (.K ()))) v = _
    rw [UqAt.gen, vOneHomD, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply,
      Matrix.toLin'_apply]
    funext j
    fin_cases j <;> simp only [Matrix.mulVec, dotProduct, Fin.zero_eta, Fin.mk_one,
      Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two, zero_mul, add_zero, zero_add]
  have hsmul (c : ℚ) (v : Fin 2 → ℚ) : algebraMap ℚ (UqAt (Matrix.of fun _ _ : Unit => (2 : ℤ)) d
      (Units.mk0 (2 : ℚ) two_ne_zero)) c • (show VOneD d from v) = (show VOneD d from c • v) := by
    change Matrix.toLin' (vOneHomD d (algebraMap ℚ _ c)) v = _
    rw [AlgHom.commutes, Matrix.toLin'_apply, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec,
      Matrix.one_mulVec]
  have hc : (1 : ℚ) < 2 ^ d () := one_lt_pow₀ (by norm_num) (hd.pos ()).ne'
  refine ⟨CharacterLattice.weightLattice _, evenLattice, ModuleCat.of _ (VOneD d),
    ⟨fun m => ⟨⊤, Submodule.mem_top, ?_⟩, fun m => ?_⟩, ?_⟩
  · let f : (Fin 2 → ℚ) →ₗ[ℚ] (ModuleCat.restrictScalars (algebraMap ℚ
        (UqAt (Matrix.of fun _ _ : Unit => (2 : ℤ)) d (Units.mk0 (2 : ℚ) two_ne_zero)))).obj
        (ModuleCat.of _ (⊤ : Submodule (UqAt (Matrix.of fun _ _ : Unit => (2 : ℤ)) d
          (Units.mk0 (2 : ℚ) two_ne_zero)) (VOneD d))) :=
      { toFun := fun v => (⟨show VOneD d from v, Submodule.mem_top⟩ : (⊤ : Submodule _ (VOneD d)))
        map_add' := fun _ _ => rfl
        map_smul' := fun c v => Subtype.ext (hsmul c v).symm }
    exact Module.Finite.of_surjective f fun n =>
      ⟨(show Fin 2 → ℚ from (show (⊤ : Submodule _ (VOneD d)) from n).1), rfl⟩
  · let v : Fin 2 → ℚ := m
    have hm : m =
        (show VOneD d from Pi.single 0 (v 0)) + (show VOneD d from Pi.single 1 (v 1)) := by
      change v = Pi.single 0 (v 0) + Pi.single 1 (v 1)
      funext j
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Pi.add_apply,
        Pi.single_eq_same, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true,
        Pi.single_eq_of_ne, add_zero, zero_add]
    rw [hm]
    refine add_mem (AddSubmonoid.subset_closure ⟨fun _ => 1, AddSubgroup.mem_top _, fun ⟨⟩ => ?_⟩)
      (AddSubmonoid.subset_closure ⟨fun _ => -1, AddSubgroup.mem_top _, fun ⟨⟩ => ?_⟩)
    · rw [hK, hsmul]
      funext j
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Pi.single_eq_same,
        ne_eq, one_ne_zero, not_false_eq_true, Pi.single_eq_of_ne, mul_zero, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Units.val_pow_eq_pow_val, Units.val_mk0, zpow_one, Pi.smul_apply, smul_eq_mul]
    · rw [hK, hsmul]
      funext j
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Pi.single_eq_same,
        ne_eq, zero_ne_one, not_false_eq_true, Pi.single_eq_of_ne, mul_zero, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Units.val_pow_eq_pow_val, Units.val_mk0, zpow_neg, zpow_one, Units.val_inv_eq_inv_val,
        Pi.smul_apply, smul_eq_mul]
  · rintro ⟨-, h⟩
    let S : AddSubmonoid (VOneD d) :=
      { carrier := {x | (x : Fin 2 → ℚ) 0 = 0}
        add_mem' := fun {a b} (ha : (a : Fin 2 → ℚ) 0 = 0) (hb : (b : Fin 2 → ℚ) 0 = 0) => by
          change (a : Fin 2 → ℚ) 0 + (b : Fin 2 → ℚ) 0 = 0
          rw [ha, hb, add_zero]
        zero_mem' := rfl }
    have hS : {x : VOneD d | ∃ l ∈ evenLattice.toAddSubgroup, ∀ i,
        UqAt.gen (Matrix.of fun _ _ : Unit => (2 : ℤ)) d (Units.mk0 (2 : ℚ) two_ne_zero) (.K i) •
            x =
          algebraMap ℚ (UqAt (Matrix.of fun _ _ : Unit => (2 : ℤ)) d
            (Units.mk0 (2 : ℚ) two_ne_zero))
            ((((Units.mk0 (2 : ℚ) two_ne_zero) ^ d i) ^ l i : ℚˣ) : ℚ) • x} ⊆ S := by
      rintro x ⟨l, hlX, hl⟩
      obtain ⟨v, rfl⟩ : ∃ v : Fin 2 → ℚ, (show VOneD d from v) = x := ⟨x, rfl⟩
      have key := congrFun (hl ()) 0
      rw [hK, hsmul] at key
      simp only [Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul, Units.val_zpow_eq_zpow_val,
        Units.val_pow_eq_pow_val, Units.val_mk0] at key
      have hlX' : (Int.castAddHom (ZMod 2)).comp (Pi.evalAddMonoidHom (fun _ : Unit => ℤ) ()) l =
          0 := hlX
      simp only [AddMonoidHom.comp_apply, Pi.evalAddMonoidHom_apply, Int.coe_castAddHom] at hlX'
      have hev : Even (l ()) :=
        even_iff_two_dvd.2 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 hlX')
      change v 0 = 0
      by_contra hx
      have h1 : (2 : ℚ) ^ d () = (2 ^ d ()) ^ l () := mul_right_cancel₀ hx key
      have h2 : (1 : ℤ) = l () := zpow_right_injective₀ (by positivity) hc.ne'
        (show ((2 : ℚ) ^ d ()) ^ (1 : ℤ) = (2 ^ d ()) ^ l () by rw [zpow_one]; exact h1)
      rw [← h2] at hev
      exact Int.not_even_one hev
    have h0 : (Pi.single 0 1 : Fin 2 → ℚ) 0 = 0 :=
      AddSubmonoid.closure_le.2 hS (h (show VOneD d from Pi.single 0 1))
    rw [Pi.single_eq_same] at h0
    exact one_ne_zero h0

end ReductiveSanity
