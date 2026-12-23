import Canon.Lemmas.Ostrik.RigidAlgebra.Separable
import Canon.Lemmas.TensorCat.LocalModule.BosonFusion
import Canon.Lemmas.TensorCat.LocalModule.DoubleDual
import Canon.Lemmas.TensorCat.LocalModule.LineAlg
import Canon.Lemmas.TensorCat.RibbonScalarDim
import Canon.Lemmas.TensorCat.TwistCentralize
import Canon.Lemmas.TensorCat.UnitLocalModules
import Canon.Lemmas.TensorCat.VecG.Modularization
import Canon.Lemmas.TensorCat.VecG.Semion
import Canon.Published5.LocalModules.RibbonCategory
import Canon.TensorCat.RibbonEquivalence

/-!
# The ribbon category of local modules: tests

* `ribbonCategory_twist_val`, `ribbonCategory_braiding`: the twist and the braiding are those
  of `C`.
* `ribbonCategory_dual_X`, `ribbonCategory_dual_act`: the dual of `M` is `M^*` with the transposed
  action.
* `ribbonCategory_evaluation`, `eq_ribbonCategory_evaluation`: followed by any left inverse of the
  unit of `A`, the evaluation over `A` is that of `C`, and no other module map has this property.
* `isRibbon_ribbonCategory_twist`: the twist commutes with any other duals of local modules as well.
* `exists_obj_eq_iff`: its objects are the right modules whose twist is a module map.
* `act_comp_balancing`, `balancing_val`: the balancing `δ_M : M ⟶ M^**` is a module map for every
  right module `M`, and on the local modules it is the balancing of the ribbon category.
* `ribbonScalarDim_mul`: in a fusion category, the dimension of `M` over `A` is `d(M) / d(A)`.
* `isRibbonEquivalent_unit`: over the unit object it is `C`; in the semion category there is a
  local module with twist `i` (`exists_twist_eq_I`).
* `isRibbonEquivalent_chargeAlg`: for the algebra `𝟙 ⊕ e` of the toric code it is the category of
  vector spaces.
-/

namespace Published5.LocalModules

open CategoryTheory MonoidalCategory Limits MonObj TensorCat

universe w v u

section General

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
variable [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- The unit object is a rigid algebra of a ribbon category if its endomorphisms are the
scalars. -/
theorem isRigidAlgebra_unit (hθ : IsRibbon θ)
    (hU : Function.Bijective (algebraMap k (End (𝟙_ C)))) : IsRigidAlgebra k θ (𝟙_ C) := by
  have h1 := id_ne_zero_of_bijective_algebraMap hU
  refine ⟨hθ, inferInstance, ?_, ⟨𝟙 _, exactPairingUnit, Category.comp_id _, ?_⟩, ?_⟩
  · rw [finrank_eq_one_iff_of_nonzero' (𝟙 (𝟙_ C)) h1]
    exact fun f => exists_smul_id_eq hU f
  · change (ρ_ (𝟙_ C)).hom = (λ_ (𝟙_ C)).hom ≫ 𝟙 _
    rw [Category.comp_id, unitors_equal]
  · rw [hθ.1.ribbonScalarDim_unit k h1]
    exact one_ne_zero

omit [Preadditive C] in
/-- **The balancing `δ_M : M ⟶ M^**` is a module map** for every right module `M`, local or not. -/
theorem act_comp_balancing {A : C} [MonObj A] [IsCommMonObj A] (hθ : IsTwist θ)
    (hA : θ.hom.app A = 𝟙 A) (M : RightMod A) :
    M.act ≫ θ.hom.app M.X ≫ drinfeldMorphism M.X =
      (θ.hom.app M.X ≫ drinfeldMorphism M.X) ▷ A ≫ (RightMod.doubleDual M).act :=
  RightMod.act_comp_balancing hθ hA M

variable [MonoidalPreadditive C] [MonoidalLinear k C] [HasCoequalizers C]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

section Algebra

variable {A : C} [MonObj A] [IsCommMonObj A] (h : IsRigidAlgebra k θ A) (hA : θ.hom.app A = 𝟙 A)

/-- The twist of a local module is the twist of its underlying object. -/
theorem ribbonCategory_twist_val (M : (ribbonCategory h hA).Obj) :
    ((ribbonCategory h hA).twist.hom.app M).1 = θ.hom.app M.X :=
  rfl

/-- The braiding of the ribbon category is the one that `C` induces on the tensor product over
`A`. -/
theorem ribbonCategory_braiding (M N : (ribbonCategory h hA).Obj) :
    LocalMod.tensorπ M N ≫ (β_ M N).hom.1 = (β_ M.X N.X).hom ≫ LocalMod.tensorπ N M :=
  LocalMod.tensorπ_braiding M N

/-- The underlying object of the dual is the dual in `C` of the underlying object. -/
theorem ribbonCategory_dual_X (M : (ribbonCategory h hA).Obj) :
    (Mᘁ : (ribbonCategory h hA).Obj).X = (M.Xᘁ : C) :=
  rfl

/-- The algebra acts on the dual by the transpose of its left action on the module. -/
theorem ribbonCategory_dual_act (M : (ribbonCategory h hA).Obj) :
    (Mᘁ : (ribbonCategory h hA).Obj).act ▷ M.X ≫ ε_ M.X (M.Xᘁ : C) =
      (α_ _ A M.X).hom ≫ (M.Xᘁ : C) ◁ ((β_ A M.X).hom ≫ M.act) ≫ ε_ M.X (M.Xᘁ : C) := by
  let _ : ExactPairing ((LocalMod.toRightMod A).obj M).X (M.Xᘁ : C) :=
    inferInstanceAs (ExactPairing M.X (M.Xᘁ : C))
  exact RightMod.dualAct_evaluation ((LocalMod.toRightMod A).obj M) (M.Xᘁ : C)

/-- Every left inverse `e : A ⟶ 𝟙` of the unit of `A` turns the evaluation over `A` into the
evaluation of `C`. -/
theorem ribbonCategory_evaluation (M : (ribbonCategory h hA).Obj) {e : A ⟶ 𝟙_ C}
    (he : η[A] ≫ e = 𝟙 (𝟙_ C)) :
    LocalMod.tensorπ (Mᘁ : (ribbonCategory h hA).Obj) M ≫
      (ε_ M (Mᘁ : (ribbonCategory h hA).Obj)).1 ≫ (show A ⟶ 𝟙_ C from e) =
        ε_ M.X (M.Xᘁ : C) :=
  (LocalMod.exists_exactPairing h hA M).choose_spec e he

/-- No other module map `M^* ⊗_A M ⟶ A` has this property: the chosen duality is unique. -/
theorem eq_ribbonCategory_evaluation (M : (ribbonCategory h hA).Obj)
    (t : (Mᘁ : (ribbonCategory h hA).Obj) ⊗ M ⟶ 𝟙_ (ribbonCategory h hA).Obj) {e : A ⟶ 𝟙_ C}
    (he : η[A] ≫ e = 𝟙 (𝟙_ C))
    (ht : LocalMod.tensorπ (Mᘁ : (ribbonCategory h hA).Obj) M ≫ t.1 ≫ (show A ⟶ 𝟙_ C from e) =
      ε_ M.X (M.Xᘁ : C)) : t = ε_ M (Mᘁ : (ribbonCategory h hA).Obj) := by
  have h1 : ∀ (N L : LocalMod A) (a b : (N ⊗ L).X ⟶ 𝟙_ C),
      LocalMod.tensorπ N L ≫ a = LocalMod.tensorπ N L ≫ b → a = b :=
    fun _ _ _ _ hab => (cancel_epi _).1 hab
  have h2 := ht.trans (ribbonCategory_evaluation h hA M he).symm
  rw [LocalMod.eq_counit h he] at h2
  exact TensorCat.LocalMod.eq_of_comp_counit (LocalMod.eq_zero_of_comp_counit h)
    (h1 (LocalMod.dual h hA M) M _ _ h2)

/-- The twist is a ribbon structure for any other duals of local modules. -/
theorem isRibbon_ribbonCategory_twist [RightRigidCategory (LocalMod A)] :
    IsRibbon (show 𝟭 (LocalMod A) ≅ 𝟭 (LocalMod A) from (ribbonCategory h hA).twist) :=
  LocalMod.isRibbon_twistIso h hA

/-- **The objects of the ribbon category** are the right modules whose twist is a module map. -/
theorem exists_obj_eq_iff (M : RightMod A) :
    (∃ L : (ribbonCategory h hA).Obj, (LocalMod.toRightMod A).obj L = M) ↔
      M.act ≫ θ.hom.app M.X = θ.hom.app M.X ▷ A ≫ M.act := by
  have ht (t : M.X ⟶ M.X) : (β_ M.X A).hom ≫ (β_ A M.X).hom ≫ t ▷ A ≫ M.act =
      t ▷ A ≫ (β_ M.X A).hom ≫ (β_ A M.X).hom ≫ M.act := by
    rw [← BraidedCategory.braiding_naturality_right_assoc,
      ← BraidedCategory.braiding_naturality_left_assoc]
  have hM : M.act ≫ θ.hom.app M.X =
      θ.hom.app M.X ▷ A ≫ (β_ M.X A).hom ≫ (β_ A M.X).hom ≫ M.act := by
    refine (θ.hom.naturality M.act).trans (Eq.trans ?_ (ht (θ.hom.app M.X)))
    change θ.hom.app (M.X ⊗ A) ≫ M.act = _
    rw [h.1.1 M.X A, hA]
    simp only [Category.assoc]
    exact congrArg (fun t => (β_ M.X A).hom ≫ (β_ A M.X).hom ≫ t ≫ M.act) (tensorHom_id _ _)
  rw [hM, cancel_epi]
  exact ⟨fun ⟨L, hL⟩ => hL ▸ L.act_local, fun hL => ⟨⟨M.X, M.act, M.act_one, M.act_mul, hL⟩, rfl⟩⟩

/-- The balancing of the ribbon category is the one of `C`. -/
theorem balancing_val (M : (ribbonCategory h hA).Obj) :
    ((ribbonCategory h hA).twist.hom.app M ≫ drinfeldMorphism M).1 =
      θ.hom.app M.X ≫ drinfeldMorphism M.X :=
  congrArg (θ.hom.app M.X ≫ ·) (LocalMod.drinfeldMorphism_val h hA M)

/-- **The dimension over `A`**: in a fusion category, `d_A(M) d(A) = d(M)`. -/
theorem ribbonScalarDim_mul [IsFusion k C] (M : (ribbonCategory h hA).Obj) :
    ribbonScalarDim k (ribbonCategory h hA).twist M * ribbonScalarDim k θ A =
      ribbonScalarDim k θ M.X := by
  let _ := LocalMod.rightRigidCategory h hA
  exact TensorCat.LocalMod.ribbonScalarDim_twistIso_mul (h.isCondensable hA) h.1.1 hA
    (TensorCat.LocalMod.bijective_algebraMap_end_unit k h.2.2.1) M

end Algebra

/-- **Over the unit object** the ribbon category of local modules is `C`. -/
theorem isRibbonEquivalent_unit (h : IsRigidAlgebra k θ (𝟙_ C)) :
    IsRibbonEquivalent k θ (ribbonCategory h h.1.1.app_unit).twist := by
  let _ := LocalMod.rightRigidCategory h h.1.1.app_unit
  have h1 : (UnitLocalModules.functor C).Additive := ⟨fun {_ _ _ _} => Subtype.ext rfl⟩
  have h2 : (UnitLocalModules.functor C).Linear k := ⟨fun _ _ => Subtype.ext rfl⟩
  have h3 : IsRibbonEquivalent k θ (TensorCat.LocalMod.twistIso h.1.1 h.1.1.app_unit) :=
    ⟨h.1, LocalMod.isRibbon_twistIso h h.1.1.app_unit, UnitLocalModules.functor C, inferInstance,
      ⟨h1, h2, inferInstance, inferInstance, inferInstance⟩, inferInstance,
      fun _ => Subtype.ext rfl⟩
  exact h3

end General

open VecG groupCohomology groupCohomology.mulAbelianCocycles₃

attribute [local instance] VecG.hasCoequalizers VecG.preservesColimits_tensorLeft
  VecG.preservesColimits_tensorRight

/-! ### The semion -/

/-- The unit object of the semion category is a rigid algebra. -/
theorem isRigidAlgebra_semion :
    IsRigidAlgebra ℂ (VecG.twist semion) (𝟙_ (VecG ℂ (toCocycle semion))) :=
  isRigidAlgebra_unit (VecG.isRibbon_twist semion) VecG.unit_end

/-- Over the unit object of the semion category there is a local module with twist `i`. -/
theorem exists_twist_eq_I :
    ∃ S : (ribbonCategory isRigidAlgebra_semion (VecG.isTwist_twist semion).app_unit).Obj,
      𝟙 S ≠ 0 ∧ (ribbonCategory isRigidAlgebra_semion
        (VecG.isTwist_twist semion).app_unit).twist.hom.app S = Complex.I • 𝟙 S := by
  refine ⟨UnitLocalModules.ofObj (single ℂ (toCocycle semion) genTwo),
    fun h => id_single_ne_zero genTwo (congrArg Subtype.val h), Subtype.ext ?_⟩
  refine (twist_hom_app_single semion genTwo).trans ?_
  rw [semion_braid, if_pos ⟨rfl, rfl⟩]
  rfl

/-! ### The toric code -/

/-- The toric code: vector spaces graded by `ℤ/2 × ℤ/2`, with the braiding `(-1)^(a b')`. -/
abbrev ToricVec : Type 1 :=
  VecG ℂ (toCocycle (toricCocycle ℂ))

/-- The sum `𝟙 ⊕ e` of the unit object and the charge of the toric code. -/
abbrev chargeAlg : ToricVec :=
  lineAlg _ (Multiplicative.ofAdd (1, 0))

noncomputable instance : MonObj chargeAlg :=
  lineAlgMonObj (fun _ _ _ => rfl) _ (by decide)

instance : IsCommMonObj chargeAlg :=
  isCommMonObj_lineAlg (ζ := toricCocycle ℂ) (fun _ _ _ => rfl) _ (by decide)
    (by rw [toricCocycle_braid_self]; simp)

/-- The unit object and the charge have the twist `1`. -/
theorem twist_chargeAlg : (VecG.twist (toricCocycle ℂ)).hom.app chargeAlg = 𝟙 chargeAlg := by
  have h : ∀ i : Bool, (toricCocycle ℂ).1.2 (chargeAlg.deg i) (chargeAlg.deg i) = 1 := by
    intro i
    rw [toricCocycle_braid_self, if_neg (by cases i <;> decide)]
  apply VecG.hom_ext
  intro i j
  exact (if_congr Iff.rfl (congrArg Units.val (h i)) rfl).trans (mat_id_apply _ i j).symm

/-- The sum of the unit object and the charge is a rigid algebra. -/
theorem isRigidAlgebra_chargeAlg :
    IsRigidAlgebra ℂ (VecG.twist (toricCocycle ℂ)) chargeAlg :=
  have hc : IsCondensable ℂ chargeAlg :=
    isCondensable_lineAlg (ζ := toricCocycle ℂ) (fun _ _ _ => rfl) _ (by decide)
      (by rw [toricCocycle_braid_self]; simp) (by decide) two_ne_zero
  hc.isRigidAlgebra (VecG.isRibbon_twist _) twist_chargeAlg

/-- **Condensing the charge of the toric code** leaves the vector spaces, graded by the trivial
group. -/
theorem isRibbonEquivalent_chargeAlg :
    IsRibbonEquivalent ℂ (VecG.twist (1 : mulAbelianCocycles₃ PUnit.{1} ℂˣ))
      (ribbonCategory isRigidAlgebra_chargeAlg twist_chargeAlg).twist := by
  let ψ := AbelianCocycleHom.ofSubsingleton (1 : mulAbelianCocycles₃ PUnit.{1} ℂˣ) (toricCocycle ℂ)
  obtain ⟨h, hE⟩ : ∃ h : ∀ d, Centralize ((pushforward ψ.toCocycleHom).obj d) chargeAlg,
      (TensorCat.LocalMod.freeFunctor (pushforward ψ.toCocycleHom) h).IsEquivalence := by
    refine isEquivalence_freeFunctor_lineAlg ψ (fun _ _ _ => rfl) (by decide) rfl rfl
      (fun _ _ _ => Subsingleton.elim _ _) (fun g => g.toAdd.1 = 0) (fun g => ?_) (fun _ => rfl)
      (fun g hg hp => ?_) (fun _ => (toricCocycle ℂ).2.pairing_one_left _)
    · have h : ∀ y : ZMod 2, y + 1 = 0 ↔ ¬ y = 0 := by decide
      exact h g.toAdd.1
    · rw [toricCocycle_pairing, zsign_eq_one_iff ℂ two_ne_zero] at hp
      have hp' : g.toAdd.2 = 0 := by simpa using hp
      exact ⟨PUnit.unit, (Multiplicative.toAdd.injective (Prod.ext hg hp')).symm⟩
  let _ := LocalMod.rightRigidCategory isRigidAlgebra_chargeAlg twist_chargeAlg
  have h1 : IsRibbonEquivalent ℂ (VecG.twist (1 : mulAbelianCocycles₃ PUnit.{1} ℂˣ))
      (TensorCat.LocalMod.twistIso (VecG.isTwist_twist _) twist_chargeAlg) := by
    refine ⟨VecG.isRibbon_twist _, LocalMod.isRibbon_twistIso isRigidAlgebra_chargeAlg _,
      TensorCat.LocalMod.freeFunctor (pushforward ψ.toCocycleHom) h, inferInstance,
      IsTensorFunctor.of_isEquivalence _, hE, fun X => Subtype.ext ?_⟩
    refine (congrArg (· ▷ chargeAlg) (preservesTwist_pushforward ψ X)).trans ?_
    refine Eq.trans ?_ ((VecG.isTwist_twist _).app_tensor_of_centralize (h X)).symm
    rw [twist_chargeAlg]
    exact (tensorHom_id _ _).symm
  exact h1

end Published5.LocalModules
