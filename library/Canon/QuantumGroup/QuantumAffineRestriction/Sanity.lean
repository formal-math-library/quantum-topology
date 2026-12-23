/-
Tests for the restriction to the finite quantum group and for multiplicities.
-/
import Canon.QuantumGroup.QuantumAffineRestriction
import Canon.QuantumGroup.QuantumAffineModule
import Canon.QuantumGroup.QuantumAffineRepGroup
import Canon.Lemmas.QuantumGroup.Hopf
import Canon.QuantumGroup.WeightModule
import Canon.Lemmas.QuantumGroup.QuantumAffine.Trivial
import Canon.Lemmas.Hopf.Representation
import Canon.Lemmas.QuantumGroup.RootLatticePresentation
import Canon.QuantumGroup.Verma.Sanity
import Canon.QuantumGroup.QuantumAffineModule.Sanity
import Canon.QuantumGroup.QuantumAffineQCharacter.Sanity
import Canon.Lemmas.QuantumGroup.HighestWeight.Multiplicity
import Canon.Lemmas.RingTheory.CompositionMultiplicity
import Canon.RepresentationTheory.FiniteGroup.SplittingField
import Canon.Lemmas.QuantumGroup.QuantumAffine.EvalRestriction
import Mathlib.GroupTheory.OrderOfElement

/-!
# Tests for restriction and multiplicity

* `ofFinite` on the generators; on the restriction of the evaluation module `E`, `F`, `K` act by
  the three standard matrices.
* The weight spaces of the restriction are those of the module, and the restriction of a tensor
  product is the tensor product of the restrictions for the coproduct of `U_q(𝔤)`.
* The q-character of a module gives the weight spaces of its restriction; the restriction of the
  evaluation module, a Kirillov–Reshetikhin module, does not depend on the parameter and is `L(1)`.
* The multiplicity is the count in every composition series, is additive along submodules and on
  direct sums, and is the number of summands and `dim Hom(L(λ), M)` for semisimple `M`; its values
  on `L(0)`, on its double, and on a module at `q = i` with `L(0)` as a quotient and not as a
  submodule, where it exceeds `dim Hom(L(0), M)`.
-/

namespace QuantumGroup

namespace QuantumAffineRestrictionSanity

open QuantumAffine

variable {I : Type} (C : CartanDatum I) (q : ℂˣ)

/-- Value. The images of the generators. -/
theorem ofFinite_generators (i : I) :
    ofFinite C q (Uq.E ℂ q (RootDatum.rootLattice C) i) = x C q 1 i 0 ∧
      ofFinite C q (Uq.F ℂ q (RootDatum.rootLattice C) i) = x C q (-1) i 0 ∧
      ofFinite C q (Uq.K ℂ q (RootDatum.rootLattice C) (Finsupp.single i 1)) = k C q 1 i := by
  refine ⟨Uq.lift_E .., Uq.lift_F .., (Uq.lift_K ..).trans ?_⟩
  rw [kMonomial_single, zpow_one]
  rfl

/-- Property. The weight spaces of the restriction are those of the module. -/
theorem weightSpace_restrict (V : Type) [AddCommGroup V] [Module ℂ V]
    [Module (QuantumAffine C q) V] [IsScalarTower ℂ (QuantumAffine C q) V] [Module.Finite ℂ V]
    (y : I → ℤ) (v : V) :
    RepModule.of (restrict C q V).ρ v ∈
        QuantumGroup.weightSpace q (RootDatum.rootLattice C) (RepModule (restrict C q V).ρ)
          (C.weight y) ↔
      v ∈ QuantumAffine.weightSpace C q V y := by
  have hact : ∀ (μ : I →₀ ℤ) (c : ℂ),
      Uq.K ℂ q (RootDatum.rootLattice C) μ • RepModule.of (restrict C q V).ρ v =
          c • RepModule.of (restrict C q V).ρ v ↔
        (kMonomial C q μ : QuantumAffine C q) • v = c • v := fun μ c => by
    change ofFinite C q (Uq.K ℂ q (RootDatum.rootLattice C) μ) • v = c • v ↔ _
    have : ofFinite C q (Uq.K ℂ q (RootDatum.rootLattice C) μ) = (kMonomial C q μ : QuantumAffine C q) :=
      Uq.lift_K ..
    rw [this]
  constructor
  · intro h i
    have h2 := (hact _ _).1 (h (Finsupp.single i 1))
    rw [kMonomial_single, zpow_one] at h2
    have e : C.weight y (Finsupp.single i 1) = (C.d i : ℤ) * y i := by simp [CartanDatum.weight]
    rw [e, zpow_mul, zpow_natCast] at h2
    exact h2
  · intro h μ
    refine (hact μ _).2 ?_
    induction μ using Finsupp.induction_linear with
    | zero => simp
    | add μ ν hμ hν =>
      rw [kMonomial_add, Units.val_mul, mul_smul, hν, smul_comm, hμ, smul_smul, ← Units.val_mul,
        ← zpow_add, map_add, add_comm]
    | single i n =>
      rw [kMonomial_single]
      have base : ((kUnit C q i : (QuantumAffine C q)ˣ) : QuantumAffine C q) • v =
          ((qPow C q i ^ y i : ℂˣ) : ℂ) • v := h i
      have e : C.weight y (Finsupp.single i n) = (C.d i : ℤ) * y i * n := by
        simp [CartanDatum.weight, mul_comm]
      rw [e, zpow_mul, zpow_mul, zpow_natCast]
      change _ = (((qPow C q i ^ y i) ^ n : ℂˣ) : ℂ) • v
      clear e
      induction n with
      | zero => simp
      | succ n ih =>
        rw [zpow_add_one, Units.val_mul, mul_smul, base, smul_comm, ih, smul_smul, ← Units.val_mul,
          mul_comm, ← zpow_add_one]
      | pred n ih =>
        have binv : ((kUnit C q i : (QuantumAffine C q)ˣ)⁻¹.val) • v =
            (((qPow C q i ^ y i)⁻¹ : ℂˣ) : ℂ) • v := by
          have e2 := congrArg (fun w => (((qPow C q i ^ y i)⁻¹ : ℂˣ) : ℂ) •
            ((kUnit C q i : (QuantumAffine C q)ˣ)⁻¹.val • w)) base
          simp only [← mul_smul, Units.inv_mul, one_smul] at e2
          rw [e2, smul_comm ((kUnit C q i : (QuantumAffine C q)ˣ)⁻¹.val), smul_smul,
            Units.inv_mul, one_smul]
        rw [zpow_sub_one, Units.val_mul, mul_smul, binv, smul_comm, ih, smul_smul, ← Units.val_mul,
          mul_comm, ← zpow_sub_one]

/-- Property. The restriction takes a tensor product to the tensor product of the restrictions for
the coproduct of `U_q(𝔤)`. -/
theorem restrict_isTensorProduct [Fintype I] [DecidableEq I] (V W T : TypeOneModule C q)
    (h : IsTensorProduct C q V W T) :
    ∃ e : TensorProduct ℂ V W ≃ₗ[ℂ] T, Hopf.IsRepHom
      (Hopf.tensorRep (restrict C q V).ρ (restrict C q W).ρ) (restrict C q T).ρ e.toLinearMap := by
  obtain ⟨_, _, _, φ, hφ⟩ := h
  let ρ (M : TypeOneModule C q) : Uq ℂ q (RootDatum.rootLattice C) →ₐ[ℂ] Module.End ℂ M :=
    (Algebra.lsmul ℂ ℂ M).comp (ofFinite C q)
  have hact : ∀ (M : TypeOneModule C q) z (m : M), ρ M z m = ofFinite C q z • m := fun _ _ _ => rfl
  have hneg : ∀ i, ofFinite C q
      (Uq.K ℂ q (RootDatum.rootLattice C) (-(RootDatum.rootLattice C).root i)) = k C q (-1) i :=
    fun i => by
      refine (Uq.lift_K ..).trans ?_
      rw [RootDatum.rootLattice, LatticeDatum.root_mk,
        show -Finsupp.single i (1 : ℤ) = Finsupp.single i (-1) by simp, kMonomial_single,
        zpow_neg_one]
      rfl
  have hpos : ∀ i, ofFinite C q
      (Uq.K ℂ q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i)) = k C q 1 i :=
    fun i => by
      rw [show (RootDatum.rootLattice C).root i = Finsupp.single i 1 by
        simp [RootDatum.rootLattice]]
      exact (ofFinite_generators C q i).2.2
  have hτ : ∀ z (a b : Uq ℂ q (RootDatum.rootLattice C)) a' b',
      Uq.comul ℂ q (RootDatum.rootLattice C) z = a ⊗ₜ b + a' ⊗ₜ b' → ∀ (v : V) (w : W),
      Hopf.tensorRep (ρ V) (ρ W) z (v ⊗ₜ w) =
        (ofFinite C q a • v) ⊗ₜ (ofFinite C q b • w) +
          (ofFinite C q a' • v) ⊗ₜ (ofFinite C q b' • w) := fun z a b a' b' hz v w => by
    rw [Hopf.tensorRep, AlgHom.comp_apply, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply,
      Uq.comul_apply, hz]
    simp only [map_add, Algebra.TensorProduct.map_tmul, LinearMap.add_apply]
    rfl
  have key : (φ.conjAlgEquiv ℂ).toAlgHom.comp (Hopf.tensorRep (ρ V) (ρ W)) = ρ T := by
    refine Uq.hom_ext_rootLattice (fun i => ?_) (fun i => ?_) fun i => ?_ <;>
    · refine LinearMap.ext fun u => ?_
      obtain ⟨t, rfl⟩ := φ.surjective u
      change φ (Hopf.tensorRep (ρ V) (ρ W) _ (φ.symm (φ t))) = _
      rw [φ.symm_apply_apply, hact]
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [map_add, ha, hb, smul_add]
      | tmul v w =>
        first
          | rw [hτ _ _ _ _ _ (Uq.comul_E (k := ℂ) (q := q) (R := RootDatum.rootLattice C) i),
              (ofFinite_generators C q i).1, hpos, map_one, one_smul]
            exact ((hφ v w).1 i).symm
          | rw [hτ _ _ _ _ _ (Uq.comul_F (k := ℂ) (q := q) (R := RootDatum.rootLattice C) i),
              (ofFinite_generators C q i).2.1, hneg, map_one, one_smul]
            exact ((hφ v w).2.1 i).symm
          | rw [hτ _ (Uq.K ℂ q (RootDatum.rootLattice C) (Finsupp.single i 1))
              (Uq.K ℂ q (RootDatum.rootLattice C) (Finsupp.single i 1)) 0 0 (by
              rw [Uq.comul_K (k := ℂ) (q := q) (R := RootDatum.rootLattice C) (Finsupp.single i 1)]
              simp), map_zero, zero_smul, TensorProduct.zero_tmul, add_zero,
              (ofFinite_generators C q i).2.2]
            exact ((hφ v w).2.2.1 1 i).symm
  have main : Hopf.IsRepHom (Hopf.tensorRep (ρ V) (ρ W)) (ρ T) φ.toLinearMap := fun a => by
    rw [← key]
    refine LinearMap.ext fun t => ?_
    change φ (Hopf.tensorRep (ρ V) (ρ W) a t) = φ (Hopf.tensorRep (ρ V) (ρ W) a (φ.symm (φ t)))
    rw [φ.symm_apply_apply]
  exact ⟨φ, main⟩

/-- Property. The dimensions of the weight spaces, and so the coefficients of the two characters,
agree. -/
theorem finrank_weightSpace_restrict (V : Type) [AddCommGroup V] [Module ℂ V]
    [Module (QuantumAffine C q) V] [IsScalarTower ℂ (QuantumAffine C q) V] [Module.Finite ℂ V]
    (y : I → ℤ) :
    Module.finrank ℂ (QuantumGroup.weightSpace q (RootDatum.rootLattice C)
        (RepModule (restrict C q V).ρ) (C.weight y)) =
      Module.finrank ℂ (QuantumAffine.weightSpace C q V y) := by
  let e : V ≃ₗ[ℂ] RepModule (restrict C q V).ρ := RepModule.of (restrict C q V).ρ
  have h : (QuantumAffine.weightSpace C q V y).map e.toLinearMap =
      QuantumGroup.weightSpace q (RootDatum.rootLattice C) (RepModule (restrict C q V).ρ)
        (C.weight y) := by
    ext u
    obtain ⟨v, rfl⟩ := e.surjective u
    refine Iff.trans ?_ (weightSpace_restrict C q V y v).symm
    exact ⟨fun ⟨w, hw, he⟩ => e.injective he ▸ hw, fun hv => ⟨v, hv, rfl⟩⟩
  rw [← h]
  exact LinearEquiv.finrank_map_eq _ _

/-- Example. On the restriction of the evaluation module `E` and `F` are the two shifts. -/
theorem restrict_eval (D : CartanDatum (Fin 1)) (a : ℂˣ)
    (hv : (qPow D q 0 : ℂ) - ((qPow D q 0)⁻¹ : ℂˣ) ≠ 0) (w : Fin 2 → ℂ) :
    (restrict D q (RepModule (evalEnd D q a hv))).ρ (Uq.E ℂ q (RootDatum.rootLattice D) 0)
        (RepModule.of (evalEnd D q a hv) w) = RepModule.of (evalEnd D q a hv) ![w 1, 0] ∧
      (restrict D q (RepModule (evalEnd D q a hv))).ρ (Uq.F ℂ q (RootDatum.rootLattice D) 0)
        (RepModule.of (evalEnd D q a hv) w) = RepModule.of (evalEnd D q a hv) ![0, w 0] := by
  constructor
  · change ofFinite D q (Uq.E ℂ q (RootDatum.rootLattice D) 0) • RepModule.of (evalEnd D q a hv) w = _
    rw [(ofFinite_generators D q 0).1, RepModule.smul_of]
    congr 1
    funext j
    fin_cases j <;> simp [evalEnd_apply, evalRep, x, freeX, evalGen, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]
  · change ofFinite D q (Uq.F ℂ q (RootDatum.rootLattice D) 0) • RepModule.of (evalEnd D q a hv) w = _
    rw [(ofFinite_generators D q 0).2.1, RepModule.smul_of]
    congr 1
    funext j
    fin_cases j <;> simp [evalEnd_apply, evalRep, x, freeX, evalGen, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]

/-- Property. The restriction of the evaluation module does not depend on the parameter. -/
theorem restrict_eval_indep (D : CartanDatum (Fin 1)) (a b : ℂˣ)
    (hv : (qPow D q 0 : ℂ) - ((qPow D q 0)⁻¹ : ℂˣ) ≠ 0)
    (z : Uq ℂ q (RootDatum.rootLattice D)) (w : Fin 2 → ℂ) :
    (RepModule.of (evalEnd D q a hv)).symm
        ((restrict D q (RepModule (evalEnd D q a hv))).ρ z (RepModule.of (evalEnd D q a hv) w)) =
      (RepModule.of (evalEnd D q b hv)).symm
        ((restrict D q (RepModule (evalEnd D q b hv))).ρ z (RepModule.of (evalEnd D q b hv) w)) := by
  show evalEnd D q a hv (ofFinite D q z) w = evalEnd D q b hv (ofFinite D q z) w
  exact LinearMap.congr_fun (AlgHom.congr_fun (evalEnd_comp_ofFinite_eq b) z) w

/-- Example. The evaluation module is the Kirillov–Reshetikhin module `W_{1, a/v}`, and its
restriction is `L(1)` in its weight spaces and its multiplicity: weights `1` and `-1`, each once. -/
theorem restrict_kirillovReshetikhin (D : CartanDatum (Fin 1)) (a : ℂˣ)
    (hv : (qPow D q 0 : ℂ) - ((qPow D q 0)⁻¹ : ℂˣ) ≠ 0)
    (hq : ∀ n : ℕ, n ≠ 0 → qPow D q 0 ^ n ≠ 1) (y : Fin 1 → ℤ) :
    IsKirillovReshetikhin D q (RepModule (evalEnd D q a hv)) 0 1 (a * (qPow D q 0)⁻¹) ∧
      Uq.multiplicity q (RootDatum.rootLattice D) (restrict D q (RepModule (evalEnd D q a hv)))
        (D.weight fun _ => 1) = 1 ∧
      Module.finrank ℂ (QuantumGroup.weightSpace q (RootDatum.rootLattice D)
          (RepModule (restrict D q (RepModule (evalEnd D q a hv))).ρ) (D.weight y)) =
        if y 0 = 1 ∨ y 0 = -1 then 1 else 0 :=
  ⟨QuantumAffineModuleSanity.eval_isKirillovReshetikhin D q a hv, multiplicity_restrict_evalEnd,
    (finrank_weightSpace_restrict D q _ y).trans
      (QuantumAffineModuleSanity.eval_finrank_weightSpace D q a hv hq y)⟩

/-- Property. The character of the restriction is the q-character with the points forgotten. -/
theorem qCharacter_forget_restrict [Fintype I] [DecidableEq I] (hC : C.IsFiniteType)
    (hq : ¬ IsOfFinOrder q) (V : Type) [AddCommGroup V] [Module ℂ V]
    [Module (QuantumAffine C q) V] [IsScalarTower ℂ (QuantumAffine C q) V] [Module.Finite ℂ V]
    (h1 : QuantumAffine.IsTypeOne C q V) (y : I → ℤ) :
    Finsupp.mapDomain (fun (m : I × ℂˣ →₀ ℤ) i => Finsupp.mapDomain Prod.fst m i)
        (qCharacter C q V).coeff y =
      Module.finrank ℂ (QuantumGroup.weightSpace q (RootDatum.rootLattice C)
        (RepModule (restrict C q V).ρ) (C.weight y)) := by
  have hq' : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1 := fun n hn h =>
    hq (isOfFinOrder_iff_pow_eq_one.2 ⟨n, Nat.pos_of_ne_zero hn, h⟩)
  rw [QuantumAffineQCharacterSanity.qCharacter_forget C q hC hq V h1,
    (isTypeOne_character_restrict hq' h1).2.2 y, finrank_weightSpace_restrict]

section multiplicity

/-- The one-dimensional module `L(0)`. -/
noncomputable abbrev unitModule : Hopf.FDRep ℂ (Uq ℂ q (RootDatum.rootLattice C)) :=
  haveI : Module.Finite ℂ (SimpleModule q (RootDatum.rootLattice C) (C.weight 0)) :=
    Module.finite_of_finrank_eq_succ (VermaSanity.finrank_simpleModule_zero (C := C) (q := q))
  ⟨SimpleModule q (RootDatum.rootLattice C) (C.weight 0), Algebra.lsmul ℂ ℂ _⟩

/-- `L(0)`, as a representation, is a simple module. -/
theorem isSimpleModule_unitModule :
    IsSimpleModule (Uq ℂ q (RootDatum.rootLattice C)) (RepModule (unitModule C q).ρ) :=
  have := SimpleModule.isSimpleModule q (RootDatum.rootLattice C) (C.weight 0)
  IsSimpleModule.congr (M := RepModule (unitModule C q).ρ)
    (N := SimpleModule q (RootDatum.rootLattice C) (C.weight 0))
    { toFun := id, invFun := id, left_inv := fun _ => rfl, right_inv := fun _ => rfl,
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

section general

variable {Λ : Type*} [AddCommGroup Λ] (R : LatticeDatum C Λ) (M N : Hopf.FDRep ℂ (Uq ℂ q R))
  (wt : Λ →+ ℤ)

/-- Property. Every composition series gives the multiplicity, so the choice of one is harmless. -/
theorem multiplicity_eq_chainCount
    (s : CompositionSeries (Submodule (Uq ℂ q R) (RepModule M.ρ)))
    (hb : s.head = ⊥) (ht : s.last = ⊤) :
    Uq.multiplicity q R M wt =
      CompositionMultiplicity.chainCount (SimpleModule q R wt) s :=
  CompositionMultiplicity.chainCount_eq _ s
    ((Uq.exists_compositionSeries q R M).choose_spec.1.trans hb.symm)
    ((Uq.exists_compositionSeries q R M).choose_spec.2.trans ht.symm)

/-- Property. The multiplicity is the composition factor multiplicity of modules. -/
theorem multiplicity_eq_compositionMultiplicity :
    Uq.multiplicity q R M wt =
      Module.compositionMultiplicity (Uq ℂ q R) (RepModule M.ρ) (SimpleModule q R wt) := by
  obtain ⟨s, hb, ht⟩ := Uq.exists_compositionSeries q R M
  have hex : ∃ F : Module.Filtration (Uq ℂ q R) (RepModule M.ρ), F.IsCompositionSeries :=
    ⟨⟨⟨s.length, s.toFun, fun i => (CovBy.lt (s.step i)).le⟩, hb, ht⟩, fun i =>
      (covBy_iff_quot_is_simple (CovBy.lt (s.step i)).le).1 (s.step i)⟩
  rw [Module.compositionMultiplicity, dif_pos hex]
  exact multiplicity_eq_chainCount C q R M wt
    ⟨hex.choose.toRelSeries.length, hex.choose.toRelSeries.toFun, fun i =>
      (covBy_iff_quot_is_simple (hex.choose.toRelSeries.step i)).2 (hex.choose_spec i)⟩
    hex.choose.head_eq_bot hex.choose.last_eq_top

/-- A representation's submodules and quotients have composition series. -/
theorem exists_compositionSeries_sub (P : Submodule (Uq ℂ q R) (RepModule M.ρ)) :
    (∃ s : CompositionSeries (Submodule (Uq ℂ q R) P), s.head = ⊥ ∧ s.last = ⊤) ∧
      ∃ t : CompositionSeries (Submodule (Uq ℂ q R) (RepModule M.ρ ⧸ P)),
        t.head = ⊥ ∧ t.last = ⊤ :=
  have : FiniteDimensional ℂ (RepModule M.ρ) := inferInstanceAs (FiniteDimensional ℂ M.V)
  have : IsNoetherian (Uq ℂ q R) (RepModule M.ρ) := isNoetherian_of_tower ℂ inferInstance
  have : IsArtinian (Uq ℂ q R) (RepModule M.ρ) := isArtinian_of_tower ℂ inferInstance
  ⟨exists_compositionSeries_of_isNoetherian_isArtinian _ _,
    exists_compositionSeries_of_isNoetherian_isArtinian _ _⟩

/-- Property. The multiplicity is additive: that of a module is the sum of those of a submodule
and of the quotient by it, at every `q`. -/
theorem multiplicity_eq_add_submodule (P : Submodule (Uq ℂ q R) (RepModule M.ρ))
    (s : CompositionSeries (Submodule (Uq ℂ q R) P)) (hsb : s.head = ⊥) (hst : s.last = ⊤)
    (t : CompositionSeries (Submodule (Uq ℂ q R) (RepModule M.ρ ⧸ P))) (htb : t.head = ⊥)
    (htt : t.last = ⊤) :
    Uq.multiplicity q R M wt =
      CompositionMultiplicity.chainCount (SimpleModule q R wt) s +
        CompositionMultiplicity.chainCount (SimpleModule q R wt) t :=
  CompositionMultiplicity.chainCount_add P _ (Uq.exists_compositionSeries q R M).choose_spec.1
    (Uq.exists_compositionSeries q R M).choose_spec.2 s hsb hst t htb htt

/-- Property. `[M ⊕ N : L(λ)] = [M : L(λ)] + [N : L(λ)]` for all representations, at every `q`. -/
theorem multiplicity_prod :
    Uq.multiplicity q R ⟨M.V × N.V, Hopf.prodRep M.ρ N.ρ⟩ wt =
      Uq.multiplicity q R M wt + Uq.multiplicity q R N wt := by
  let MN : Hopf.FDRep ℂ (Uq ℂ q R) := ⟨M.V × N.V, Hopf.prodRep M.ρ N.ρ⟩
  let e : RepModule MN.ρ ≃ₗ[Uq ℂ q R] RepModule M.ρ × RepModule N.ρ :=
    { toFun := id, invFun := id, left_inv := fun _ => rfl, right_inv := fun _ => rfl,
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  obtain ⟨u, hub, hut⟩ : ∃ u : CompositionSeries
      (Submodule (Uq ℂ q R) (RepModule M.ρ × RepModule N.ρ)), u.head = ⊥ ∧ u.last = ⊤ := by
    obtain ⟨s, hb, ht⟩ := Uq.exists_compositionSeries q R MN
    refine ⟨CompositionMultiplicity.mapSeries e.toLinearMap e.injective s, ?_, ?_⟩
    · show (s.head).map e.toLinearMap = ⊥
      rw [hb, Submodule.map_bot]
    · show (s.last).map e.toLinearMap = ⊤
      rw [ht, Submodule.map_top]
      exact LinearEquiv.range e
  exact (CompositionMultiplicity.chainCount_congr e _ u
      (Uq.exists_compositionSeries q R MN).choose_spec.1
      (Uq.exists_compositionSeries q R MN).choose_spec.2 hub hut).trans
    (CompositionMultiplicity.chainCount_prod u hub hut _
      (Uq.exists_compositionSeries q R M).choose_spec.1
      (Uq.exists_compositionSeries q R M).choose_spec.2 _
      (Uq.exists_compositionSeries q R N).choose_spec.1
      (Uq.exists_compositionSeries q R N).choose_spec.2)

/-- Property. If `M` is a sum of simple modules, its multiplicity is the number of summands
isomorphic to `L(λ)`. -/
theorem multiplicity_eq_card_summands {n : ℕ} {L : Fin n → Type*} [∀ j, AddCommGroup (L j)]
    [∀ j, Module (Uq ℂ q R) (L j)] [∀ j, IsSimpleModule (Uq ℂ q R) (L j)]
    (e : RepModule M.ρ ≃ₗ[Uq ℂ q R] Π j, L j) :
    Uq.multiplicity q R M wt = Nat.card {j // Nonempty (L j ≃ₗ[Uq ℂ q R] SimpleModule q R wt)} :=
  CompositionMultiplicity.chainCount_of_pi e _ (Uq.exists_compositionSeries q R M).choose_spec.1
    (Uq.exists_compositionSeries q R M).choose_spec.2

/-- Property. For semisimple `M`, the setting of the sources, the multiplicity is
`dim Hom(L(λ), M)`. -/
theorem multiplicity_eq_finrank_hom_of_semisimple
    [IsSemisimpleModule (Uq ℂ q R) (RepModule M.ρ)] :
    Uq.multiplicity q R M wt = Module.finrank ℂ (Uq.homFromSimple q R M wt) :=
  Uq.multiplicity_eq_finrank_hom q R M wt

end general

/-- Value. `[L(0) : L(0)] = 1`. -/
theorem multiplicity_unit :
    Uq.multiplicity q (RootDatum.rootLattice C) (unitModule C q) (C.weight 0) = 1 := by
  set M := SimpleModule q (RootDatum.rootLattice C) (C.weight 0)
  have h1 : Module.finrank ℂ M = 1 := VermaSanity.finrank_simpleModule_zero (C := C) (q := q)
  have : Module.Finite ℂ M := Module.finite_of_finrank_eq_succ h1
  obtain ⟨v, hv0, hv⟩ := finrank_eq_one_iff'.1 h1
  have htop : Uq.homFromSimple q (RootDatum.rootLattice C) (unitModule C q) (C.weight 0) = ⊤ := by
    refine Submodule.eq_top_iff'.2 fun f z => LinearMap.ext fun w => ?_
    obtain ⟨c, hc⟩ := hv (f v)
    have hf : ∀ u, f u = c • u := fun u => by
      obtain ⟨e, rfl⟩ := hv u
      rw [map_smul, ← hc, smul_comm]
    change f (Algebra.lsmul ℂ ℂ M z w) = Algebra.lsmul ℂ ℂ M z (f w)
    rw [hf, hf, map_smul]
  have := isSimpleModule_unitModule C q
  rw [Uq.multiplicity_eq_finrank_hom, htop, finrank_top]
  exact (Module.finrank_linearMap ℂ ℂ M M).trans (by rw [h1])

/-- Value. `[L(0) : L(y)] = 0` for `y ≠ 0`. -/
theorem multiplicity_unit_of_ne (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {y : I → ℤ} (hy : y ≠ 0) :
    Uq.multiplicity q (RootDatum.rootLattice C) (unitModule C q) (C.weight y) = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  have hbot : Uq.homFromSimple q (RootDatum.rootLattice C) (unitModule C q) (C.weight y) = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun f hf => ?_
    have comm : ∀ z w, f (z • w) = z • f w := fun z w => LinearMap.congr_fun (hf z) w
    set w₀ := simpleVac q (RootDatum.rootLattice C) (C.weight y)
    have hfix : ∀ u : SimpleModule q (RootDatum.rootLattice C) (C.weight 0),
        Uq.K ℂ q (RootDatum.rootLattice C) (Finsupp.single i 1) • u = u := fun u => by
      obtain ⟨v, hv0, hv⟩ := finrank_eq_one_iff'.1 (VermaSanity.finrank_simpleModule_zero (C := C) (q := q)
        (k := ℂ))
      obtain ⟨e, he⟩ := hv (simpleVac q (RootDatum.rootLattice C) (C.weight 0))
      have he0 : e ≠ 0 := fun h => simpleVac_ne_zero q _ _ (by rw [← he, h, zero_smul])
      obtain ⟨c, rfl⟩ := hv u
      have hv' : v = e⁻¹ • simpleVac q (RootDatum.rootLattice C) (C.weight 0) := by
        rw [← he, smul_smul, inv_mul_cancel₀ he0, one_smul]
      rw [hv', smul_smul, smul_comm (Uq.K ℂ q (RootDatum.rootLattice C) (Finsupp.single i 1)),
        K_smul_simpleVac]
      simp [CartanDatum.weight]
      exact congrArg ((c * e⁻¹) • ·) (one_smul ℂ _)
    have h1 := comm (Uq.K ℂ q (RootDatum.rootLattice C) (Finsupp.single i 1)) w₀
    rw [K_smul_simpleVac, map_smul, hfix] at h1
    have hne : ((q ^ C.weight y (Finsupp.single i 1) : ℂˣ) : ℂ) - 1 ≠ 0 := by
      intro h
      have h2 : q ^ C.weight y (Finsupp.single i 1) = 1 := Units.ext (sub_eq_zero.1 h)
      have h3 : C.weight y (Finsupp.single i 1) ≠ 0 := by
        simp only [CartanDatum.weight, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply,
          one_smul]
        exact mul_ne_zero (Int.natCast_ne_zero.2 (C.d_pos i).ne') hi
      rcases Int.natAbs_eq (C.weight y (Finsupp.single i 1)) with e | e <;> rw [e] at h2
      · exact hq _ (Int.natAbs_ne_zero.2 h3) (by rwa [zpow_natCast] at h2)
      · exact hq _ (Int.natAbs_ne_zero.2 h3) (by rwa [zpow_neg, zpow_natCast, inv_eq_one] at h2)
    have h0 : f w₀ = 0 := by
      have h4 : (((q ^ C.weight y (Finsupp.single i 1) : ℂˣ) : ℂ) - 1) • f w₀ = 0 := by
        rw [sub_smul, h1, one_smul, sub_self]
      exact (smul_eq_zero.1 h4).resolve_left hne
    ext u
    obtain ⟨z, rfl⟩ := Submodule.mem_span_singleton.1
      ((span_simpleVac q (RootDatum.rootLattice C) (C.weight y)).symm ▸ Submodule.mem_top (x := u))
    rw [comm, h0, smul_zero, LinearMap.zero_apply]
  have := isSimpleModule_unitModule C q
  rw [Uq.multiplicity_eq_finrank_hom, hbot, finrank_bot]

/-- Value. `[L(0) ⊕ L(0) : L(0)] = 2`. -/
theorem multiplicity_double :
    haveI : Module.Finite ℂ (SimpleModule q (RootDatum.rootLattice C) (C.weight 0)) :=
      Module.finite_of_finrank_eq_succ (VermaSanity.finrank_simpleModule_zero (C := C) (q := q))
    Uq.multiplicity q (RootDatum.rootLattice C)
      ⟨(unitModule C q).V × (unitModule C q).V,
        Hopf.prodRep (unitModule C q).ρ (unitModule C q).ρ⟩ (C.weight 0) = 2 := by
  exact (multiplicity_prod C q _ (unitModule C q) (unitModule C q) _).trans
    (by rw [multiplicity_unit C q])

/-- Value. The multiplicity counts: for every `q` some representation of `U_q(𝔰𝔩₂)` has `L(0)`
twice. -/
theorem exists_multiplicity_two :
    ∀ q : ℂˣ, ∃ M : Hopf.FDRep ℂ (Uq ℂ q (RootDatum.rootLattice (CartanDatum.typeA 1))),
      Uq.multiplicity q (RootDatum.rootLattice (CartanDatum.typeA 1)) M
        ((CartanDatum.typeA 1).weight 0) = 2 :=
  fun q => ⟨_, multiplicity_double (CartanDatum.typeA 1) q⟩

/-- Value. For `q` not a root of unity some nonzero representation of `U_q(𝔰𝔩₂)` contains no
`L(1)`. -/
theorem exists_multiplicity_zero :
    ∀ q : ℂˣ, (∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) →
      ∃ M : Hopf.FDRep ℂ (Uq ℂ q (RootDatum.rootLattice (CartanDatum.typeA 1))),
        0 < Module.finrank ℂ M.V ∧ Uq.multiplicity q (RootDatum.rootLattice (CartanDatum.typeA 1)) M
          ((CartanDatum.typeA 1).weight 1) = 0 := fun q hq =>
  ⟨unitModule (CartanDatum.typeA 1) q,
    (VermaSanity.finrank_simpleModule_zero (C := CartanDatum.typeA 1) (q := q)).symm ▸ Nat.one_pos,
    multiplicity_unit_of_ne (CartanDatum.typeA 1) q hq one_ne_zero⟩

/-- Non-example. At `q = i` a two-dimensional representation has `L(0)` as a quotient and not as a
submodule: its multiplicity is `1`, while there is no map `L(0) → M` but zero. So outside the
semisimple regime the multiplicity is not `dim Hom(L(λ), M)`. -/
theorem exists_multiplicity_socle :
    ∃ (M : Hopf.FDRep ℂ (Uq ℂ (Units.mk0 Complex.I Complex.I_ne_zero)
        (RootDatum.rootLattice (CartanDatum.typeA 1)))),
      (∀ f : SimpleModule (Units.mk0 Complex.I Complex.I_ne_zero)
          (RootDatum.rootLattice (CartanDatum.typeA 1)) ((CartanDatum.typeA 1).weight 0) →ₗ[ℂ] M.V,
        Hopf.IsRepHom (Algebra.lsmul ℂ ℂ (SimpleModule (Units.mk0 Complex.I Complex.I_ne_zero)
          (RootDatum.rootLattice (CartanDatum.typeA 1)) ((CartanDatum.typeA 1).weight 0))) M.ρ f →
          f = 0) ∧
      Uq.multiplicity (Units.mk0 Complex.I Complex.I_ne_zero)
        (RootDatum.rootLattice (CartanDatum.typeA 1)) M ((CartanDatum.typeA 1).weight 0) = 1 := by
  set C := CartanDatum.typeA 1 with hC
  set u : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero
  let κm : Matrix (Fin 2) (Fin 2) ℂ := !![-1, 0; 0, 1]
  have hκm : κm * κm = 1 := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [κm, Matrix.mul_apply, Fin.sum_univ_two]
  let κ : Fin 1 → (Matrix (Fin 2) (Fin 2) ℂ)ˣ := fun _ => ⟨κm, κm, hκm, hκm⟩
  have hd : ∀ i, C.d i = 1 := fun i => by fin_cases i; rfl
  have hc : ∀ i j, C.cartan i j = 2 := fun i j => by fin_cases i; fin_cases j; rfl
  let e : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ => !![0, 1; 0, 0]
  have hκe : ∀ i j, (κ i : Matrix (Fin 2) (Fin 2) ℂ) * e j * (((κ i)⁻¹ : _ˣ) : Matrix _ _ ℂ) =
      (((u ^ C.d i) ^ C.cartan i j : ℂˣ) : ℂ) • e j := fun i j => by
    rw [hd, hc]
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [κ, κm, e, u, Matrix.mul_apply, Fin.sum_univ_two]
  let Φ := Uq.liftRootLattice (q := u) (C := C) e (fun _ => 0) κ
    (fun i j => rfl) hκe (fun i j => by simp)
    (fun i => by simp [κ]) (fun i j _ => by simp)
    (fun i j h => absurd (Subsingleton.elim i j) h) (fun i j h => absurd (Subsingleton.elim i j) h)
  let ρ := Matrix.toLinAlgEquiv'.toAlgHom.comp Φ
  refine ⟨⟨Fin 2 → ℂ, ρ⟩, ?_, ?_⟩
  · intro f hf
    have comm : ∀ z w, f (z • w) = ρ z (f w) := fun z w => LinearMap.congr_fun (hf z) w
    set w₀ := simpleVac u (RootDatum.rootLattice C) (C.weight 0) with hw₀
    have hK := comm (Uq.K ℂ u (RootDatum.rootLattice C) (Finsupp.single 0 1)) w₀
    rw [K_smul_simpleVac, map_smul] at hK
    have hE := comm (Uq.E ℂ u (RootDatum.rootLattice C) 0) w₀
    rw [E_smul_simpleVac, map_zero] at hE
    have h0 : f w₀ = 0 := by
      funext j
      fin_cases j
      · have := congrFun hK 0
        have hwt : C.weight 0 (Finsupp.single (0 : Fin 1) 1) = 0 := by simp [CartanDatum.weight]
        rw [hwt] at this
        simp [ρ, Φ, κ, κm, Matrix.toLinAlgEquiv'_apply, Matrix.mulVec,
          dotProduct, Fin.sum_univ_two] at this
        exact CharZero.eq_neg_self_iff.1 this
      · have := congrFun hE 0
        simp [ρ, Φ, e, Matrix.toLinAlgEquiv'_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two] at this
        exact this.symm
    ext x
    obtain ⟨z, rfl⟩ := Submodule.mem_span_singleton.1
      ((span_simpleVac u (RootDatum.rootLattice C) (C.weight 0)).symm ▸ Submodule.mem_top (x := x))
    rw [comm, h0, map_zero, LinearMap.zero_apply]
  · let R := RootDatum.rootLattice C
    let L := SimpleModule u R (C.weight 0)
    set w₀ : L := simpleVac u R (C.weight 0)
    set k₁ : Fin 1 →₀ ℤ := Finsupp.single 0 1
    have hw0 : w₀ ≠ 0 := simpleVac_ne_zero u R _
    have hwK : ∀ μ, Uq.K ℂ u R μ • w₀ = w₀ := fun μ => by
      rw [K_smul_simpleVac, show C.weight 0 μ = 0 by rw [C.weight_zero]; rfl, zpow_zero,
        Units.val_one, one_smul]
    have hwF : ∀ i, Uq.F ℂ u R i • w₀ = 0 := fun i => by
      obtain ⟨v, hv0, hv⟩ := finrank_eq_one_iff'.1
        (VermaSanity.finrank_simpleModule_zero (C := C) (q := u) (k := ℂ))
      obtain ⟨a, ha⟩ := hv w₀
      obtain ⟨b, hb⟩ := hv (Uq.F ℂ u R i • w₀)
      have hneg : ((u ^ (-(R.pairing i k₁)) : ℂˣ) : ℂ) = -1 := by
        have hp : R.pairing i k₁ = 2 := by
          simp [R, k₁, RootDatum.rootLattice, LatticeDatum.pairing, LatticeDatum.mk, hd, hc]
        rw [hp]
        simp [u]
      have h1 := congrArg (fun z => z • w₀) (Uq.K_mul_F (k := ℂ) (q := u) (R := R) k₁ i)
      simp only [mul_smul, smul_assoc, hwK, hneg, ← hb] at h1
      have hKv : Uq.K ℂ u R k₁ • v = v := by
        have ha0 : a ≠ 0 := fun h => hw0 (by rw [← ha, h, zero_smul])
        have h2 := hwK k₁
        rw [← ha, smul_comm] at h2
        exact smul_right_injective L ha0 h2
      rw [smul_comm, hKv] at h1
      rw [← hb]
      rw [neg_one_smul] at h1
      have h2 : (2 : ℂ) • (b • v) = 0 := by rw [two_smul]; exact add_eq_zero_iff_eq_neg.2 h1
      exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
    have hκ : ∀ v : Fin 2 → ℂ, ρ (Uq.K ℂ u R k₁) v = ![-v 0, v 1] := fun v => by
      funext j
      fin_cases j <;> simp [ρ, Φ, k₁, R, κ, κm, Matrix.toLinAlgEquiv'_apply, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two]
    have hK : ∀ (n : ℤ) (v : Fin 2 → ℂ),
        ρ (Uq.K ℂ u R (Finsupp.single 0 n)) v 1 = v 1 := fun n => by
      induction n with
      | zero => intro v; simp [Uq.K_zero]
      | succ n ih =>
        intro v
        rw [Finsupp.single_add, ← Uq.K_mul_K, map_mul, Module.End.mul_apply, ih, hκ]
        rfl
      | pred n ih =>
        intro v
        have h1 := ih ![-v 0, v 1]
        rw [← sub_add_cancel (-(n : ℤ)) 1, Finsupp.single_add, ← Uq.K_mul_K, map_mul,
          Module.End.mul_apply, hκ] at h1
        have hv : (![v 0, v 1] : Fin 2 → ℂ) = v := by funext j; fin_cases j <;> rfl
        simpa [hv] using h1
    have hlin : ∀ (z : Uq ℂ u R) (v : Fin 2 → ℂ), ρ z v 1 • w₀ = z • (v 1 • w₀) := fun z => by
      refine Uq.induction_on (P := fun z => ∀ v : Fin 2 → ℂ, ρ z v 1 • w₀ = z • (v 1 • w₀)) z
        (fun r => ?_) (fun i => ?_) (fun i => ?_) (fun μ => ?_)
        (fun x y hx hy => ?_) fun x y hx hy => ?_ <;> intro v
      · rw [AlgHom.commutes, algebraMap_smul, Module.algebraMap_end_apply, Pi.smul_apply,
          smul_eq_mul, mul_smul]
      · rw [smul_comm (Uq.E ℂ u R i), E_smul_simpleVac, smul_zero]
        simp [ρ, Φ, e, Matrix.toLinAlgEquiv'_apply, dotProduct, Fin.sum_univ_two]
      · rw [smul_comm (Uq.F ℂ u R i), hwF, smul_zero]
        simp [ρ, Φ]
      · rw [smul_comm (Uq.K ℂ u R μ), hwK, Finsupp.unique_single μ]
        exact congrArg (· • w₀) (hK _ v)
      · rw [map_add, LinearMap.add_apply, Pi.add_apply, add_smul, hx, hy, add_smul]
      · rw [map_mul, Module.End.mul_apply, hx, hy, mul_smul]
    let h : RepModule ρ →ₗ[Uq ℂ u R] L :=
      { toFun := fun v => (show Fin 2 → ℂ from v) 1 • w₀
        map_add' := fun v v' => add_smul ((show Fin 2 → ℂ from v) 1) ((show Fin 2 → ℂ from v') 1) w₀
        map_smul' := fun z v => hlin z v }
    have hsurj : Function.Surjective h := fun x => by
      obtain ⟨v, hv0, hv⟩ := finrank_eq_one_iff'.1
        (VermaSanity.finrank_simpleModule_zero (C := C) (q := u) (k := ℂ))
      obtain ⟨a, ha⟩ := hv w₀
      obtain ⟨b, rfl⟩ := hv x
      have ha0 : a ≠ 0 := fun h => hw0 (by rw [← ha, h, zero_smul])
      refine ⟨RepModule.of ρ ![0, b / a], ?_⟩
      show ((b / a) : ℂ) • w₀ = _
      rw [← ha, smul_smul, div_mul_cancel₀ b ha0]
    have hP : ∀ x : LinearMap.ker h, ((RepModule.of ρ).symm x.1) 1 = 0 := fun x => by
      have h1 : ((RepModule.of ρ).symm x.1) 1 • w₀ = 0 := LinearMap.mem_ker.1 x.2
      exact (smul_eq_zero.1 h1).resolve_right hw0
    let x₀ : LinearMap.ker h := ⟨RepModule.of ρ ![1, 0], LinearMap.mem_ker.2 (zero_smul ℂ w₀)⟩
    have hall : ∀ x : LinearMap.ker h, x = ((RepModule.of ρ).symm x.1) 0 • x₀ := fun x =>
      Subtype.ext <| (RepModule.of ρ).symm.injective <| funext fun j => by
        fin_cases j
        · show _ = ((RepModule.of ρ).symm x.1) 0 * 1
          rw [mul_one]
          rfl
        · show ((RepModule.of ρ).symm x.1) 1 = ((RepModule.of ρ).symm x.1) 0 * 0
          rw [hP, mul_zero]
    have hx₀ : x₀ ≠ 0 := fun h0 =>
      one_ne_zero (congrFun (congrArg (fun x => (RepModule.of ρ).symm x.1) h0) 0)
    have : Nontrivial (LinearMap.ker h) := ⟨⟨x₀, 0, hx₀⟩⟩
    have : IsSimpleModule (Uq ℂ u R) (LinearMap.ker h) :=
      { eq_bot_or_eq_top := fun N => (eq_or_ne N ⊥).imp_right fun hN => by
          obtain ⟨x, hxN, hx0⟩ := N.exists_mem_ne_zero_of_ne_bot hN
          set a := ((RepModule.of ρ).symm x.1) 0
          have ha : a ≠ 0 := fun h0 => hx0 (by rw [hall x, show ((RepModule.of ρ).symm x.1) 0 = 0
            from h0, zero_smul])
          have h0N : x₀ ∈ N := by
            have := (N.restrictScalars ℂ).smul_mem a⁻¹ hxN
            rw [hall x, smul_smul, inv_mul_cancel₀ ha, one_smul] at this
            exact this
          refine eq_top_iff.2 fun y _ => ?_
          rw [hall y]
          exact (N.restrictScalars ℂ).smul_mem _ h0N }
    obtain ⟨⟨s, hsb, hst⟩, ⟨t, htb, htt⟩⟩ :=
      exists_compositionSeries_sub C u R ⟨Fin 2 → ℂ, ρ⟩ (LinearMap.ker h)
    have hker0 : CompositionMultiplicity.chainCount L s = 0 := by
      rw [CompositionMultiplicity.chainCount_of_pi
        (LinearEquiv.funUnique (Fin 1) (Uq ℂ u R) (LinearMap.ker h)).symm s hsb hst, Nat.card_eq_zero]
      refine Or.inl ⟨fun ⟨_, ⟨g⟩⟩ => ?_⟩
      have h1 : Uq.K ℂ u R k₁ • g.symm w₀ = g.symm w₀ := by rw [← map_smul, hwK]
      have h2 := congrFun (congrArg (fun x => (RepModule.of ρ).symm x.1) h1) 0
      change ρ (Uq.K ℂ u R k₁) ((RepModule.of ρ).symm (g.symm w₀).1) 0 = _ at h2
      rw [hκ] at h2
      have h3 : ((RepModule.of ρ).symm (g.symm w₀).1) 0 = 0 := CharZero.eq_neg_self_iff.1 h2.symm
      have h4 : g.symm w₀ = 0 := by rw [hall (g.symm w₀), h3, zero_smul]
      exact hw0 (g.symm.map_eq_zero_iff.1 h4)
    have hquot : CompositionMultiplicity.chainCount L t = 1 := by
      have hL : IsSimpleModule (Uq ℂ u R) L := SimpleModule.isSimpleModule u R _
      let f := h.quotKerEquivOfSurjective hsurj
      rw [CompositionMultiplicity.chainCount_of_pi (L := fun _ : Fin 1 => L)
        (f.trans (LinearEquiv.funUnique (Fin 1) (Uq ℂ u R) L).symm) t htb htt,
        Nat.card_eq_one_iff_unique]
      exact ⟨inferInstance, ⟨⟨0, ⟨LinearEquiv.refl _ _⟩⟩⟩⟩
    rw [multiplicity_eq_add_submodule C u R ⟨Fin 2 → ℂ, ρ⟩ _ (LinearMap.ker h) s hsb hst t htb htt]
    exact (congrArg₂ (· + ·) hker0 hquot).trans (zero_add 1)

end multiplicity

end QuantumAffineRestrictionSanity

end QuantumGroup
