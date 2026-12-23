/-
Tests for the pivotal structure on the modules over a commutative algebra.
-/
import Canon.Lemmas.DefectTQFT.Walls.ToricLabels
import Canon.Lemmas.TensorCat.TwistPivotalTrace
import Canon.Lemmas.TensorCat.WittGroup.CondensationFPdim
import Canon.Published.TensorCategory.ModulePivotal
import Canon.TensorCat.RightModule.Monoidal.Sanity
import Canon.TensorCat.TwistPivotal

/-!
# Tests for `Published.TensorCategory.modulePivotal`

* Characterisation: the isomorphism `M ≅ M**` is the only module map that carries the evaluation of
  `M*` to the twisted evaluation of `M`.
* Relation to the ambient category: when `C` has duals and a ribbon twist, the module map is the
  pivotal isomorphism of `C` (Kirillov and Ostrik, Theorem 1.17).
* Value: the dimension of the free module on an object `V` is the dimension of `V` in `C` (Kirillov
  and Ostrik, Theorem 1.18).
* Example: in the toric code there is an algebra of dimension `2` with trivial twist all of whose
  modules have duals. The free module on a line has dimension `1`, also for the fermion, whose twist
  is `-1`.
* Non-example: for an algebra with a non-trivial twist the twisted multiplication is not a module
  map.
-/

namespace Published.TensorCategory

namespace ModulePivotalSanity

open CategoryTheory MonoidalCategory BraidedCategory Limits MonObj TensorCat TensorCat.RightMod
open Published.Links.ModulePairing

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  {A : C} [MonObj A] [IsCommMonObj A]
  {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsTwist θ) (hA : θ.hom.app A = 𝟙 A)

/-- Property. The pivotal isomorphism of `M` is the only module map `a : M ⟶ M**` for which the
pairing of `a(m)` with an element `n` of `M*` is the pairing of `n` with `m`, after the twist of
`M*` and the braiding of `C`. -/
theorem eq_pivotalIso_iff [RightRigidCategory (RightMod A)] (M : RightMod A)
    (a : M ⟶ ((Mᘁ : RightMod A)ᘁ : RightMod A)) :
    a = ((modulePivotal θ hθ hA).pivotalIso M).hom ↔
      a.1 ▷ (Mᘁ : RightMod A).X ≫
          pairing (ε_ (Mᘁ : RightMod A) ((Mᘁ : RightMod A)ᘁ : RightMod A)) =
        M.X ◁ θ.hom.app (Mᘁ : RightMod A).X ≫ (β_ M.X (Mᘁ : RightMod A).X).hom ≫
          pairing (ε_ M (Mᘁ : RightMod A)) := by
  have h1 : ∀ b : M ⟶ ((Mᘁ : RightMod A)ᘁ : RightMod A),
      b.1 ▷ (Mᘁ : RightMod A).X ≫
          pairing (ε_ (Mᘁ : RightMod A) ((Mᘁ : RightMod A)ᘁ : RightMod A)) =
        pairing (b ▷ (Mᘁ : RightMod A) ≫ ε_ (Mᘁ : RightMod A) _) :=
    fun b => (pairing_whiskerRight_comp b _).symm
  have h2 := moduleDoubleDualIso_evaluation θ hθ hA M (Mᘁ : RightMod A) ((Mᘁ : RightMod A)ᘁ)
  have h3 := pairing_twistedModulePairing θ hθ hA (ε_ M (Mᘁ : RightMod A))
  constructor
  · rintro rfl
    exact (h1 _).trans ((congrArg pairing h2).trans h3)
  · intro h
    exact PivotalCategoryB.eq_of_whiskerRight_comp_evaluation_eq (B := (Mᘁ : RightMod A))
      (pairing_injective ((h1 a).symm.trans (h.trans (h3.symm.trans (congrArg pairing h2.symm)))))

/-- Property (Kirillov and Ostrik, Theorem 1.17). When `C` has duals and a ribbon twist, the module
map `M ≅ M**` is the pivotal isomorphism `δ` of `C`: for every `ε : A ⟶ 𝟙`, with the morphism
`r : M* ⟶ X*` to the dual in `C` of the underlying object `X` of `M` that corresponds to the pairing
`M* ⊗ X ⟶ A ⟶ 𝟙`, the pairing of `δ(m)` with `r(n)` in `C` is the pairing of the image of `m` in
`M**` with `n`, followed by `ε`. -/
theorem pivotalIso_eq_pivotalIso_ambient [RightRigidCategory C] [RightRigidCategory (RightMod A)]
    (hr : IsRibbon θ) (ε : A ⟶ 𝟙_ C) (M : RightMod A)
    (r : (Mᘁ : RightMod A).X ⟶ ((M.X)ᘁ : C))
    (h : r ▷ M.X ≫ ε_ M.X ((M.X)ᘁ : C) = pairing (ε_ M (Mᘁ : RightMod A)) ≫ ε) :
    ((modulePivotal θ hr.1 hA).pivotalIso M).hom.1 ▷ (Mᘁ : RightMod A).X ≫
        pairing (ε_ (Mᘁ : RightMod A) ((Mᘁ : RightMod A)ᘁ : RightMod A)) ≫ ε =
      (((twistPivotal θ hr.1).pivotalIso M.X).hom ⊗ₘ r) ≫
        ε_ ((M.X)ᘁ : C) (((M.X)ᘁ : C)ᘁ : C) := by
  have key : ∀ (t : M.X ⟶ M.X) (s : ((M.X)ᘁ : C) ⟶ ((M.X)ᘁ : C))
      (s' : (Mᘁ : RightMod A).X ⟶ (Mᘁ : RightMod A).X), s = (tᘁ) → s' ≫ r = r ≫ s →
      M.X ◁ s' ≫ (β_ M.X (Mᘁ : RightMod A).X).hom ≫ pairing (ε_ M (Mᘁ : RightMod A)) ≫ ε =
        ((t ≫ drinfeldMorphism M.X) ⊗ₘ r) ≫ ε_ ((M.X)ᘁ : C) (((M.X)ᘁ : C)ᘁ : C) := by
    intro t s s' hs hs'
    rw [← h, ← braiding_naturality_right_assoc, ← whiskerLeft_comp_assoc, hs',
      whiskerLeft_comp_assoc, braiding_naturality_right_assoc M.X s, hs,
      rightAdjointMate_comp_evaluation, tensorHom_def', comp_whiskerRight]
    simp only [Category.assoc]
    rw [drinfeldMorphism_whiskerRight_comp_evaluation, braiding_naturality_left_assoc]
  have h1 := (eq_pivotalIso_iff hr.1 hA M _).1 rfl
  refine Eq.trans ?_ (key (θ.hom.app M.X) (θ.hom.app ((M.X)ᘁ : C)) (θ.hom.app (Mᘁ : RightMod A).X)
    (hr.2 M.X).symm (θ.hom.naturality r).symm)
  rw [← Category.assoc, h1]
  simp only [Category.assoc]

/-- Non-example. The assumption that the twist of `A` is trivial is necessary: if the twist and the
braiding turn the multiplication `A ⊗_A A ⟶ A` into a module map, then `θ_A = id`. -/
theorem app_eq_id_of_twisted_mul (hθ : IsTwist θ)
    (g : 𝟙_ (RightMod A) ⊗ 𝟙_ (RightMod A) ⟶ 𝟙_ (RightMod A))
    (hg : pairing g = A ◁ θ.hom.app A ≫ (β_ A A).hom ≫ μ[A]) : θ.hom.app A = 𝟙 A := by
  have key : ∀ t : A ⟶ A, η[A] ≫ t = η[A] → (α_ A A A).hom ≫ A ◁ μ[A] ≫ A ◁ t ≫ μ[A] =
      (A ◁ t ≫ μ[A]) ▷ A ≫ μ[A] → t = 𝟙 A := by
    intro t ht h
    have h1 : (λ_ A).hom ▷ A ≫ μ[A] ≫ t = (λ_ A).hom ▷ A ≫ t ▷ A ≫ μ[A] := by
      calc
        _ = (η[A] ▷ A) ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] ≫ A ◁ t ≫ μ[A] := by
          rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, ← whisker_exchange_assoc,
            MonObj.one_mul]
          monoidal
        _ = _ := by
          rw [h, ← comp_whiskerRight_assoc, ← whisker_exchange_assoc, MonObj.one_mul,
            leftUnitor_naturality, comp_whiskerRight_assoc]
    have h2 : μ[A] ≫ t = t ▷ A ≫ μ[A] := (cancel_epi _).1 h1
    have h3 : (λ_ A).hom ≫ t = (λ_ A).hom ≫ 𝟙 A := by
      rw [← MonObj.one_mul, Category.assoc, h2, ← comp_whiskerRight_assoc, ht, Category.comp_id]
    exact (cancel_epi _).1 h3
  refine key (θ.hom.app A) ?_ ?_
  · have h := θ.hom.naturality η[A]
    rw [hθ.app_unit] at h
    exact h.trans (Category.id_comp _)
  · have h := pairing_linear g
    rw [hg, IsCommMonObj.mul_comm] at h
    exact h

omit [BraidedCategory C] [IsCommMonObj A] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- A generator of a free module, multiplied by the algebra. -/
theorem generator_act (V : C) :
    ((ρ_ V).inv ≫ V ◁ η[A]) ▷ A ≫ (free A V).act = 𝟙 (V ⊗ A) := by
  change ((ρ_ V).inv ≫ V ◁ η[A]) ▷ A ≫ (α_ V A A).hom ≫ V ◁ μ[A] = _
  rw [comp_whiskerRight, Category.assoc, associator_naturality_middle_assoc, ← whiskerLeft_comp,
    MonObj.one_mul]
  monoidal

/-- The coevaluation of a free module on `V` comes from a morphism `x : 𝟙 ⟶ V ⊗ D`, where `D` is the
dual, and the zigzag identity on the generators says that `x` followed by the evaluation on `D ⊗ V`
is the inclusion `V ⟶ V ⊗ A`. -/
theorem exists_copairing_free (V : C) (D : RightMod A) [ExactPairing (free A V) D] :
    ∃ x : 𝟙_ C ⟶ V ⊗ D.X,
      η[A] ≫ (η_ (free A V) D).1 = x ≫ ((ρ_ V).inv ≫ V ◁ η[A]) ▷ D.X ≫ tensorπ (free A V) D ∧
      x ▷ V ≫ (α_ V D.X V).hom ≫ V ◁ (D.X ◁ ((ρ_ V).inv ≫ V ◁ η[A]) ≫ pairing (ε_ (free A V) D)) =
        (λ_ V).hom ≫ (ρ_ V).inv ≫ V ◁ η[A] := by
  obtain ⟨i, hi⟩ := exists_tensorObj_free_iso (A := A) V D
  obtain ⟨u, hu⟩ : ∃ u : V ⟶ (free A V).X, u = (ρ_ V).inv ≫ V ◁ η[A] := ⟨_, rfl⟩
  have hact : u ▷ A ≫ (free A V).act = 𝟙 (free A V).X := by
    rw [hu]
    exact generator_act V
  have hi' : u ▷ D.X ≫ tensorπ (free A V) D = i.inv := by
    rw [← cancel_mono i.hom, Category.assoc, hi, Iso.inv_hom_id]
    have h1 : η[A] ▷ D.X ≫ (β_ A D.X).hom ≫ D.act = (λ_ D.X).hom := lact_one D
    rw [hu]
    calc
      _ = (ρ_ V).inv ▷ D.X ≫ (α_ V (𝟙_ C) D.X).hom ≫
          V ◁ (η[A] ▷ D.X ≫ (β_ A D.X).hom ≫ D.act) := by monoidal
      _ = _ := by
        rw [h1]
        monoidal
  have key : ∀ (c : A ⟶ (free A V ⊗ D).X) (x : 𝟙_ C ⟶ V ⊗ D.X),
      η[A] ≫ c = x ≫ u ▷ D.X ≫ tensorπ (free A V) D →
      (η[A] ⊗ₘ u) ≫ c ▷ (free A V).X ≫ tensorπ (free A V ⊗ D) (free A V) ≫
          (α_ (free A V) D (free A V)).hom.1 =
        x ▷ V ≫ (α_ V D.X V).hom ≫ u ▷ (D.X ⊗ V) ≫
          (free A V).X ◁ (D.X ◁ u ≫ tensorπ D (free A V)) ≫
            tensorπ (free A V) (D ⊗ free A V) := by
    intro c x hx
    rw [tensorHom_def', Category.assoc, ← comp_whiskerRight_assoc, hx, comp_whiskerRight_assoc,
      comp_whiskerRight_assoc, tensorπ_associator, whisker_exchange_assoc, whisker_exchange_assoc]
    simp only [tensor_whiskerLeft, Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_comp,
      associator_naturality_left_assoc]
  refine ⟨η[A] ≫ (η_ (free A V) D).1 ≫ i.hom, ?_, ?_⟩
  · have h2 : ∀ c : A ⟶ (free A V ⊗ D).X,
        η[A] ≫ c = (η[A] ≫ c ≫ i.hom) ≫ u ▷ D.X ≫ tensorπ (free A V) D := by
      intro c
      rw [hi', Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [← hu]
    exact h2 _
  · rw [← hu]
    have h3 : ∀ (c : A ⟶ (free A V ⊗ D).X) (e : (D ⊗ free A V).X ⟶ A)
        (z : (free A V ⊗ D ⊗ free A V).X ⟶ (free A V ⊗ 𝟙_ (TensorCat.RightMod A)).X)
        (l : (𝟙_ (TensorCat.RightMod A) ⊗ free A V).X ⟶ ((free A V ⊗ D) ⊗ free A V).X)
        (π₀ : A ⊗ (free A V).X ⟶ (𝟙_ (TensorCat.RightMod A) ⊗ free A V).X)
        (π₁ : (free A V).X ⊗ A ⟶ (free A V ⊗ 𝟙_ (TensorCat.RightMod A)).X),
        π₀ ≫ l = c ▷ (free A V).X ≫ tensorπ (free A V ⊗ D) (free A V) →
        tensorπ (free A V) (D ⊗ free A V) ≫ z = (free A V).X ◁ e ≫ π₁ →
        π₀ ≫ (λ_ (free A V)).hom.1 = (β_ A (free A V).X).hom ≫ (free A V).act →
        π₁ ≫ (ρ_ (free A V)).hom.1 = (free A V).act →
        l ≫ (α_ (free A V) D (free A V)).hom.1 ≫ z ≫ (ρ_ (free A V)).hom.1 =
          (λ_ (free A V)).hom.1 →
        (η[A] ≫ c ≫ i.hom) ▷ V ≫ (α_ V D.X V).hom ≫ V ◁ (D.X ◁ u ≫ tensorπ D (free A V) ≫ e) =
          (λ_ V).hom ≫ u := by
      intro c e z l π₀ π₁ hl hz h₀ h₁ h
      have h1 : η[A] ▷ (free A V).X ≫ (β_ A (free A V).X).hom ≫ (free A V).act =
          (λ_ (free A V).X).hom := lact_one (free A V)
      have hk := key c (η[A] ≫ c ≫ i.hom) (by
        rw [hi', Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id])
      have hR : (η[A] ⊗ₘ u) ≫ π₀ ≫ (λ_ (free A V)).hom.1 = (λ_ V).hom ≫ u := by
        rw [h₀, tensorHom_def', Category.assoc, h1, leftUnitor_naturality]
      rw [← hR, ← h, reassoc_of% hl, reassoc_of% hk, reassoc_of% hz, h₁]
      simp only [whiskerLeft_comp, Category.assoc]
      rw [← whisker_exchange_assoc, ← whisker_exchange_assoc, ← whisker_exchange_assoc, hact]
      have hid : ∀ g : V ⊗ (D ⊗ free A V).X ⟶ V ⊗ A, g ≫ 𝟙 (free A V).X = g :=
        fun g => Category.comp_id g
      rw [hid]
      rfl
    refine h3 _ (ε_ (free A V) D).1 (free A V ◁ ε_ (free A V) D).1 (η_ (free A V) D ▷ free A V).1
      (tensorπ (𝟙_ (TensorCat.RightMod A)) (free A V))
      (tensorπ (free A V) (𝟙_ (TensorCat.RightMod A)))
      (tensorπ_whiskerRight _ _) (tensorπ_whiskerLeft _ _) (tensorπ_leftUnitor (free A V))
      (tensorπ_rightUnitor (free A V)) ?_
    have h4 : η_ (free A V) D ▷ free A V ≫ (α_ (free A V) D (free A V)).hom ≫
        free A V ◁ ε_ (free A V) D ≫ (ρ_ (free A V)).hom = (λ_ (free A V)).hom := by
      rw [ExactPairing.evaluation_coevaluation_assoc, Iso.inv_hom_id, Category.comp_id]
    exact congrArg Subtype.val h4

omit [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- If `x : 𝟙 ⟶ V ⊗ D` and `q : D ⊗ V ⟶ B` satisfy a zigzag identity up to `b : 𝟙 ⟶ B`, then closing
`x` with `q` through the twist and the braiding gives the dimension of `V` times `b`. -/
theorem trace_eq_of_zigzag {V W D B : C} [ExactPairing V W] (x : 𝟙_ C ⟶ V ⊗ D) (q : D ⊗ V ⟶ B)
    (b : 𝟙_ C ⟶ B) (h : x ▷ V ≫ (α_ V D V).hom ≫ V ◁ q = (λ_ V).hom ≫ (ρ_ V).inv ≫ V ◁ b) :
    x ≫ V ◁ θ.hom.app D ≫ (β_ V D).hom ≫ q =
      (η_ V W ≫ V ◁ θ.hom.app W ≫ (β_ V W).hom ≫ ε_ V W) ≫ b := by
  obtain ⟨y, hy⟩ : ∃ y : W ⟶ D, η_ V W ≫ V ◁ y = x := by
    refine ⟨(ρ_ W).inv ≫ (tensorLeftHomEquiv (𝟙_ C) V W D).symm x, ?_⟩
    conv_rhs => rw [← (tensorLeftHomEquiv (𝟙_ C) V W D).apply_symm_apply x]
    change _ = (λ_ _).inv ≫ η_ V W ▷ _ ≫ (α_ _ _ _).hom ≫ V ◁ _
    monoidal
  have hq : y ▷ V ≫ q = ε_ V W ≫ b := by
    apply (tensorLeftHomEquiv V V W B).injective
    have h1 : η_ V W ▷ V ≫ (α_ V W V).hom ≫ V ◁ (y ▷ V ≫ q) =
        x ▷ V ≫ (α_ V D V).hom ≫ V ◁ q := by
      rw [← hy, comp_whiskerRight_assoc, associator_naturality_middle_assoc, whiskerLeft_comp]
    have h2 : η_ V W ▷ V ≫ (α_ V W V).hom ≫ V ◁ (ε_ V W ≫ b) =
        (λ_ V).hom ≫ (ρ_ V).inv ≫ V ◁ b := by
      rw [whiskerLeft_comp, ExactPairing.evaluation_coevaluation_assoc]
    exact congrArg ((λ_ V).inv ≫ ·) (h1.trans (h.trans h2.symm))
  have hn : ∀ (t : D ⟶ D) (s : W ⟶ W), y ≫ t = s ≫ y → x ≫ V ◁ t ≫ (β_ V D).hom ≫ q =
      (η_ V W ≫ V ◁ s ≫ (β_ V W).hom ≫ ε_ V W) ≫ b := by
    intro t s hts
    rw [← hy, Category.assoc, ← whiskerLeft_comp_assoc, hts, whiskerLeft_comp_assoc,
      braiding_naturality_right_assoc, hq]
    simp only [Category.assoc]
  exact hn _ _ (θ.hom.naturality y)

/-- Value. The dimension of the free module on an object `V` with dual `W` is the composite
`𝟙 ⟶ V ⊗ W ⟶ W ⊗ V ⟶ 𝟙` of the coevaluation, the twist of `W`, the braiding and the evaluation. -/
theorem rightTrace_free [RightRigidCategory (RightMod A)] (V W : C) [ExactPairing V W] :
    η[A] ≫ (@PivotalCategoryB.rightTrace _ _ _ _ (modulePivotal θ hθ hA) (free A V)
        (𝟙 (free A V))).1 =
      (η_ V W ≫ V ◁ θ.hom.app W ≫ (β_ V W).hom ≫ ε_ V W) ≫ η[A] := by
  obtain ⟨u, hu⟩ : ∃ u : V ⟶ (free A V).X, u = (ρ_ V).inv ≫ V ◁ η[A] := ⟨_, rfl⟩
  obtain ⟨x, hx, hz⟩ := exists_copairing_free V ((free A V)ᘁ : TensorCat.RightMod A)
  rw [← hu] at hx hz
  rw [← trace_eq_of_zigzag x _ η[A] (hz.trans (congrArg ((λ_ V).hom ≫ ·) hu))]
  have h1 : @PivotalCategoryB.rightTrace _ _ _ _ (modulePivotal θ hθ hA) (free A V)
      (𝟙 (free A V)) = η_ (free A V) ((free A V)ᘁ : TensorCat.RightMod A) ≫
        twistedModulePairing θ hθ hA (ε_ (free A V) ((free A V)ᘁ : TensorCat.RightMod A)) := by
    rw [← moduleDoubleDualIso_evaluation θ hθ hA (free A V) ((free A V)ᘁ : TensorCat.RightMod A)
      (((free A V)ᘁ : TensorCat.RightMod A)ᘁ : TensorCat.RightMod A)]
    exact congrArg (fun a => _ ≫ a ▷ _ ≫ _) (Category.id_comp _)
  have h2 : ∀ (c : A ⟶ (free A V ⊗ ((free A V)ᘁ : TensorCat.RightMod A)).X)
      (g : (free A V ⊗ ((free A V)ᘁ : TensorCat.RightMod A)).X ⟶ A),
      η[A] ≫ c = x ≫ u ▷ _ ≫ tensorπ (free A V) _ →
      η[A] ≫ c ≫ g = x ≫ u ▷ _ ≫ tensorπ (free A V) _ ≫ g := by
    intro c g h
    rw [← Category.assoc, h]
    simp only [Category.assoc]
  rw [h1]
  refine (h2 _ _ hx).trans ?_
  refine (congrArg (fun e => x ≫ u ▷ _ ≫ e) (pairing_twistedModulePairing θ hθ hA _)).trans ?_
  dsimp only [Functor.id_obj]
  rw [← whisker_exchange_assoc, braiding_naturality_left_assoc]
  rfl

/-- Value (Kirillov and Ostrik, Theorem 1.18). For a ribbon twist the dimension of the free module
on `V` is the dimension of `V` in `C`. -/
theorem dim_free [RightRigidCategory C] [RightRigidCategory (RightMod A)] (hr : IsRibbon θ)
    (V : C) :
    η[A] ≫ (@PivotalCategoryB.rightTrace _ _ _ _ (modulePivotal θ hr.1 hA) (free A V)
        (𝟙 (free A V))).1 =
      @PivotalCategoryB.rightTrace _ _ _ _ (twistPivotal θ hr.1) V (𝟙 V) ≫ η[A] := by
  rw [rightTrace_free hr.1 hA V (Vᘁ : C), rightTrace_twistPivotal,
    ribbonTrace_eq_braiding_comp_evaluation, Category.id_comp]
  have key : ∀ (t : V ⟶ V) (s : (Vᘁ : C) ⟶ (Vᘁ : C)), s = (tᘁ) →
      V ◁ s ≫ (β_ V (Vᘁ : C)).hom ≫ ε_ V (Vᘁ : C) =
        t ▷ (Vᘁ : C) ≫ (β_ V (Vᘁ : C)).hom ≫ ε_ V (Vᘁ : C) := by
    intro t s hs
    rw [braiding_naturality_right_assoc, hs, rightAdjointMate_comp_evaluation,
      braiding_naturality_left_assoc]
  exact congrArg (fun e => (η_ V (Vᘁ : C) ≫ e) ≫ η[A]) (key _ _ (hr.2 V).symm)

section Toric

open DefectTQFT.Walls TensorCat.VecG

attribute [local instance] VecG.isFusion

/-- Example. In the toric code with its twist there is a commutative algebra of dimension `2` with
trivial twist all of whose modules have duals. The dimension of the free module on `V` is the number
of lines in `V`; it is `1` also for the fermion, although the fermion has twist `-1`. -/
theorem exists_toric :
    ∃ (_ : HasCoequalizers ToricVec)
      (_ : ∀ X : ToricVec, PreservesColimitsOfSize.{0, 0} (tensorLeft X))
      (_ : ∀ X : ToricVec, PreservesColimitsOfSize.{0, 0} (tensorRight X))
      (A : ToricVec) (_ : MonObj A) (_ : IsCommMonObj A)
      (hA : (twist (toricCocycle ℂ)).hom.app A = 𝟙 A)
      (_ : RightRigidCategory (RightMod A)), FPdim A = 2 ∧
      ∀ V : ToricVec, η[A] ≫ (@PivotalCategoryB.rightTrace _ _ _ _
          (modulePivotal (twist (toricCocycle ℂ)) (isTwist_twist (toricCocycle ℂ)) hA)
          (free A V) (𝟙 (free A V))).1 = (Fintype.card V.ι : ℂ) • η[A] := by
  have : IsFusion ℂ ToricVec := VecG.isFusion
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := ToricVec)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := ToricVec)
  have := IsMultitensor.hasCoequalizers ℂ ToricVec
  have hl : ∀ X : ToricVec, PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
    IsMultitensor.preservesColimits_tensorLeft ℂ
  have hr : ∀ X : ToricVec, PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
    IsMultitensor.preservesColimits_tensorRight ℂ
  obtain ⟨A, _, hc, -, hA, hθA, h2, -⟩ :=
    exists_boson_frobenius (Multiplicative.ofAdd (1, 0)) (by decide) (by decide) (by decide)
  have : IsFusion ℂ (RightMod A) := isFusion_of_isCondensable ℂ A hA
  let _ : RigidCategory (RightMod A) := IsMultitensor.rigidCategory ℂ (RightMod A)
  refine ⟨inferInstance, hl, hr, A, inferInstance, hc, hθA, inferInstance, h2, fun V => ?_⟩
  have hd : ribbonTrace (twist (toricCocycle ℂ)) (𝟙 V) =
      (Fintype.card V.ι : ℂ) • 𝟙 (𝟙_ ToricVec) := ribbonDim_twist (toricCocycle ℂ) V
  rw [dim_free hθA (isRibbon_twist (toricCocycle ℂ)) V, rightTrace_twistPivotal, hd,
    Linear.smul_comp, Category.id_comp]

end Toric

end ModulePivotalSanity

end Published.TensorCategory
