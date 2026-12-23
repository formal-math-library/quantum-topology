import Canon.Lemmas.ComplementaryLemmas.HarishChandra.ScalarComplex
import Canon.Lemmas.ComplementaryLemmas.HarishChandra.SingleComplex
import Canon.Lemmas.ComplementaryLemmas.HarishChandra.TorusWeights
import Canon.Lemmas.ComplementaryLemmas.HarishChandraPair.Orthogonal
import Canon.RepresentationTheory.GeometricLanglands.CriticalLevel.TwistedHarishChandra
import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived

open CategoryTheory Limits MonoidalCategory TensorProduct CochainComplex.HomComplex

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TwistedHarishChandraSanity

section HarishChandra

open LieAlgebra HarishChandraPair

variable {k g K : Type*} [Field k] [LieRing g] [LieAlgebra k g] [Group K]
  {P : HarishChandraPair k g K} {one : LieAlgebra.center k g}

/-- Degenerate: for the trivial twist `1 = 0` every `(𝔤, K)′`-module is zero (`v = 1 · v = 0`).
Catches a `TwistedModule` without the standard-character condition.
Catalogue: rt-def-categories-m-c-d-twisted-harish-chandra-modules-complexes. -/
theorem twistedModule_subsingleton_of_one_eq_zero (M : TwistedModule.{0} P one)
    (h : (one : g) = 0) : Subsingleton M.carrier :=
  ⟨fun v w => by rw [← M.str.one_lie v, ← M.str.one_lie w, h, zero_lie, zero_lie]⟩

/-- The derivative of the trivial action of `K` is zero. -/
theorem eq_zero_of_actsByDerivative {V : Type*} [AddCommGroup V] [Module k V]
    {ρ : K → Module.End k V} {a : P.lieAlgebra → Module.End k V}
    (h : ComplementaryLemmas.ActsByDerivative P ρ a) (hρ : ∀ κ, ρ κ = 1) (ξ : P.lieAlgebra) :
    a ξ = 0 := by
  refine LinearMap.ext fun v => (Module.forall_dual_apply_eq_zero_iff k _).1 fun l => ?_
  obtain ⟨f, hf, hf'⟩ := h l v
  have e : f = algebraMap k _ (l v) := ComplementaryLemmas.RegularFunctions.Ring.ext fun x => by
    rw [hf, hρ, AlgHom.commutes]
    rfl
  have h1 : _ = l (a (P.lieEquiv (P.lieEquiv.symm ξ)) v) := hf' _
  rw [LieEquiv.apply_symm_apply, e, ComplementaryLemmas.RegularFunctions.toForm_algebraMap] at h1
  exact h1.symm

/-- If `K` acts trivially on a `(𝔤, K)′`-module, its Lie algebra acts by zero.
Catalogue: rt-def-categories-m-c-d-twisted-harish-chandra-modules-complexes. -/
theorem twistedModule_lie_eq_zero (M : TwistedModule.{0} P one) (h : ∀ κ, M.str.rep κ = 1) {x : g}
    (hx : x ∈ P.lieAlgebra) (v : M.carrier) : ⁅x, v⁆ = 0 :=
  LinearMap.congr_fun (eq_zero_of_actsByDerivative M.str.hasDerivative h ⟨x, hx⟩) v

/-- If `K` acts trivially on a Harish-Chandra complex, the two actions `r` and `l` of its Lie
algebra are opposite to each other.
Catalogue: rt-def-categories-m-c-d-twisted-harish-chandra-modules-complexes. -/
theorem twistedComplex_act_add_kAct (T : TwistedComplex.{0} P one) (h : ∀ κ, T.rep κ = 1)
    (ξ : P.lieAlgebra) : T.act ξ + T.kAct ξ = 0 :=
  HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext
    (eq_zero_of_actsByDerivative (T.hasDerivative n) (fun κ => by rw [h κ]; rfl) ξ)

/-- A morphism of `M(𝔤, K)′` commutes with `𝔤′` and with `K`: the category is not the category
of all linear maps. Catches `Hom` without the intertwining conditions.
Catalogue: rt-def-categories-m-c-d-twisted-harish-chandra-modules-complexes. -/
theorem twistedModule_hom_intertwines {M N : TwistedModule.{0} P one} (f : M ⟶ N) (x : g) (κ : K)
    (v : M.carrier) : f.1 ⁅x, v⁆ = ⁅x, f.1 v⁆ ∧ f.1 (M.str.rep κ v) = N.str.rep κ (f.1 v) :=
  ⟨f.2.1 x v, f.2.2 κ v⟩

/-- Degenerate: for the trivial twist `1 = 0` every Harish-Chandra complex is zero (`𝟙 = r(1) = 0`).
Catches a `TwistedComplex` on which `𝔾_m` does not act by the standard character.
Catalogue: rt-def-categories-m-c-d-twisted-harish-chandra-modules-complexes. -/
theorem twistedComplex_isZero_of_one_eq_zero (T : TwistedComplex.{0} P one) (h : (one : g) = 0) :
    IsZero T.complex := by
  rw [IsZero.iff_id_eq_zero]
  have := T.act_one
  rw [h, map_zero] at this
  exact this.symm

/-- A morphism of `C(kΩ × 𝔤, K)′` commutes with `𝔤′` and with the contractions: the category is
not the category of chain maps. Catches `Hom` without the intertwining conditions.
Catalogue: rt-def-categories-m-c-d-twisted-harish-chandra-modules-complexes. -/
theorem twistedComplex_hom_intertwines {T U : TwistedComplex.{0} P one} (f : T ⟶ U) (x : g)
    (ξ : P.lieAlgebra) (p : ℤ) :
    (T.act x : T.complex ⟶ T.complex) ≫ f.1 = f.1 ≫ U.act x ∧
      (T.contraction ξ).v p (p + -1) rfl ≫ f.1.f (p + -1) = f.1.f p ≫ (U.contraction ξ).v p _ rfl :=
  ⟨f.2.1 x, f.2.2.2.2 ξ p _ rfl⟩

/-- `l_ξ = [d, i_ξ]`: the `kΩ⁰`-action is null-homotopic (it is a coboundary in the Hom complex);
the `𝔤′`-action `r` need not be. Catches `[d, i_ξ] = r_ξ` in place of `l_ξ`.
Catalogue: rt-def-categories-m-c-d-twisted-harish-chandra-modules-complexes. -/
theorem kAct_isCoboundary (T : TwistedComplex.{0} P one) (ξ : P.lieAlgebra) :
    ∃ z : Cochain T.complex T.complex (-1), δ (-1) 0 z = Cochain.ofHom (T.kAct ξ) :=
  ⟨_, T.δ_contraction ξ⟩

/-- Any morphism between acyclic Harish-Chandra complexes is a quasi-isomorphism, so it is
inverted in `D(𝔤, K)′`. Catches `quasiIso` read as chain isomorphisms.
Catalogue: rt-def-categories-m-c-d-twisted-harish-chandra-modules-complexes. -/
theorem quasiIso_of_acyclic {T U : TwistedComplex.{0} P one} (f : T ⟶ U)
    (hT : ∀ n, IsZero (T.complex.homology n)) (hU : ∀ n, IsZero (U.complex.homology n)) :
    TwistedComplex.quasiIso P one f := by
  show QuasiIso f.1
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact isIso_of_source_target_iso_zero _ (hT n).isoZero (hU n).isoZero

/-- Morphisms of `M(𝔤, K)′` add pointwise: the `Preadditive` structure is that of the underlying
linear maps.
Catalogue: rt-def-categories-m-c-d-twisted-harish-chandra-modules-complexes. -/
theorem twistedModule_hom_add_apply {M N : TwistedModule.{0} P one} (f f' : M ⟶ N)
    (v : M.carrier) : (f + f').1 v = f.1 v + f'.1 v := rfl

/-- `H^n` of a Harish-Chandra complex is the `n`-th cohomology of the underlying complex, with
`x ∈ 𝔤′` acting by `H^n(r_x)`. Catches a cohomology functor in the wrong degree.
Catalogue: rt-def-categories-m-c-d-twisted-harish-chandra-modules-complexes. -/
theorem homologyFunctor_obj_lie (T : TwistedComplex.{0} P one) (n : ℤ) (x : g)
    (v : ((TwistedComplex.homologyFunctor P one n).obj T).carrier) :
    ((TwistedComplex.homologyFunctor P one n).obj T).carrier = T.complex.homology n ∧
      ⁅x, v⁆ = (HomologicalComplex.homologyMap (T.act x : T.complex ⟶ T.complex) n).hom v :=
  ⟨rfl, rfl⟩

/-- `l_ξ = [d, i_ξ]` acts by zero on the cohomology of a Harish-Chandra complex, which is why
`H^n` lands in `M(𝔤, K)′` without a `kΩ`-action.
Catalogue: rt-def-categories-m-c-d-twisted-harish-chandra-modules-complexes. -/
theorem homologyMap_kAct_eq_zero (T : TwistedComplex.{0} P one) (ξ : P.lieAlgebra) (n : ℤ) :
    HomologicalComplex.homologyMap (T.kAct ξ : T.complex ⟶ T.complex) n = 0 := by
  have ho : Homotopy (T.kAct ξ : T.complex ⟶ T.complex) 0 :=
    (Cochain.equivHomotopy _ _).symm
      ⟨T.contraction ξ, by rw [T.δ_contraction, Cochain.ofHom_zero, add_zero]⟩
  rw [ho.homologyMap_eq, HomologicalComplex.homologyMap_zero]

/-- `H^n` inverts quasi-isomorphisms, so it descends to `D(𝔤, K)′`: the image of a
quasi-isomorphism is an isomorphism of `M(𝔤, K)′` (its inverse intertwines `𝔤′` and `K`).
Catalogue: rt-def-categories-m-c-d-twisted-harish-chandra-modules-complexes. -/
theorem isIso_homologyFunctor_map {T U : TwistedComplex.{0} P one} (f : T ⟶ U)
    (hf : TwistedComplex.quasiIso P one f) (n : ℤ) :
    IsIso ((TwistedComplex.homologyFunctor P one n).map f) := by
  have hq : QuasiIso f.1 := hf
  have : IsIso (HomologicalComplex.homologyMap f.1 n) :=
    (quasiIsoAt_iff_isIso_homologyMap f.1 n).1 ((quasiIso_iff f.1).1 hq n)
  let φ := HomologicalComplex.homologyMap f.1 n
  have e₁ (w : U.complex.homology n) : φ.hom ((inv φ).hom w) = w := by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, IsIso.inv_hom_id]
    rfl
  have e₂ (v : T.complex.homology n) : (inv φ).hom (φ.hom v) = v := by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, IsIso.hom_inv_id]
    rfl
  have hφ := ((TwistedComplex.homologyFunctor P one n).map f).2
  let ψ : (TwistedComplex.homologyFunctor P one n).obj U ⟶
      (TwistedComplex.homologyFunctor P one n).obj T :=
    ⟨(inv φ).hom, fun x w =>
        (congrArg (fun u : ((TwistedComplex.homologyFunctor P one n).obj U).carrier =>
          (inv φ).hom (⁅x, u⁆ : ((TwistedComplex.homologyFunctor P one n).obj U).carrier))
            (e₁ w)).symm.trans
          ((congrArg (inv φ).hom (hφ.1 x ((inv φ).hom w))).symm.trans (e₂ _)),
      fun κ w =>
        (congrArg (fun u => (inv φ).hom (((TwistedComplex.homologyFunctor P one n).obj U).str.rep
          κ u)) (e₁ w)).symm.trans
          ((congrArg (inv φ).hom (hφ.2 κ ((inv φ).hom w))).symm.trans (e₂ _))⟩
  exact ⟨⟨ψ, Subtype.ext (LinearMap.ext e₂), Subtype.ext (LinearMap.ext e₁)⟩⟩

open ComplementaryLemmas in
/-- A `(𝔤, K)′`-module in degree zero is a Harish-Chandra complex on which `kΩ` acts by zero.
Catalogue: rt-def-categories-m-c-d-twisted-harish-chandra-modules-complexes. -/
noncomputable def ofModule (M : TwistedModule.{0} P one) : TwistedComplex.{0} P one where
  complex := singleComplex k M.carrier
  act := (singleEnd M.carrier).toLieHom.comp (LieModule.toEnd k g M.carrier)
  act_one := (congrArg (singleEnd M.carrier) (LinearMap.ext M.str.one_lie)).trans (map_one _)
  kAct := 0
  contraction := 0
  δ_contraction _ := (δ_zero _ _).trans (Cochain.ofHom_zero _ _).symm
  contraction_comm _ _ := (congrArg₂ _ (Cochain.zero_comp _ _) (Cochain.zero_comp _ _)).trans
    (add_zero _)
  kAct_contraction _ _ := (congrArg₂ _ (Cochain.zero_comp _ _) (Cochain.comp_zero _ _)).trans
    (sub_zero _)
  act_kAct _ _ := Commute.zero_right _
  act_contraction _ _ := (Cochain.zero_comp _ _).trans (Cochain.comp_zero _ _).symm
  rep := (singleEnd M.carrier).toRingHom.toMonoidHom.comp M.str.rep
  rep_act κ x := (map_mul (singleEnd M.carrier) _ _).symm.trans
    ((congrArg _ (LinearMap.ext (M.str.rep_lie κ x))).trans (map_mul (singleEnd M.carrier) _ _))
  rep_kAct _ _ := (mul_zero _).trans (zero_mul _).symm
  rep_contraction _ _ := (Cochain.zero_comp _ _).trans (Cochain.comp_zero _ _).symm
  locallyFinite n v := by
    obtain ⟨v', h⟩ := exists_invariant v
    obtain ⟨W, hv, hW, hK⟩ := M.str.locallyFinite v'
    obtain ⟨U, hv, hU, hK'⟩ := h W hv hW
    exact ⟨U, hv, hU, fun κ => hK' _ (hK κ)⟩
  hasDerivative n l v := by
    obtain ⟨l', v', h⟩ := exists_coefficient l v
    obtain ⟨f, hf, hf'⟩ := M.str.hasDerivative l' v'
    exact ⟨f, fun x => (hf x).trans (h _).symm, fun ξ => (hf' ξ).trans ((h _).symm.trans
      (congrArg (fun φ : singleComplex k M.carrier ⟶ _ => l ((φ.f n).hom v)) (add_zero _).symm))⟩

open ComplementaryLemmas in
/-- The cohomology in degree zero of the complex of a `(𝔤, K)′`-module is the module.
Catalogue: rt-def-categories-m-c-d-twisted-harish-chandra-modules-complexes. -/
theorem nonempty_homologyFunctor_ofModule (M : TwistedModule.{0} P one) :
    Nonempty ((TwistedComplex.homologyFunctor P one 0).obj (ofModule M) ≅ M) := by
  let H := (TwistedComplex.homologyFunctor P one 0).obj (ofModule M)
  let e : H.carrier ≃ₗ[k] M.carrier := singleHomologyEquiv k M.carrier
  have h₁ (x : g) (v : H.carrier) : e ⁅x, v⁆ = ⁅x, e v⁆ := singleHomologyEquiv_homologyMap _ v
  have h₂ (κ : K) (v : H.carrier) : e (H.str.rep κ v) = M.str.rep κ (e v) :=
    singleHomologyEquiv_homologyMap _ v
  exact ⟨⟨⟨e, h₁, h₂⟩, ⟨e.symm, fun x v => e.symm_apply_eq.2
      ((congrArg (⁅x, ·⁆) (e.apply_symm_apply v).symm).trans (h₁ x (e.symm v)).symm),
      fun κ v => e.symm_apply_eq.2
        ((congrArg (M.str.rep κ) (e.apply_symm_apply v).symm).trans (h₂ κ (e.symm v)).symm)⟩,
    Subtype.ext (LinearMap.ext e.symm_apply_apply), Subtype.ext (LinearMap.ext e.apply_symm_apply)⟩⟩

end HarishChandra

section GQuasiIso

variable {T A : Type*} [Category T] [Category A] [Preadditive A] [CategoryWithHomology A]

/-- Any morphism `f` with `D f` between `H_𝔤`-acyclic objects is a `𝔤`-quasi-isomorphism.
Catches `𝔤`-quasi-isomorphisms read as morphisms with `D f` invertible.
Catalogue: rt-con-g-quasi-isomorphisms-localized-category-d. -/
theorem gQuasiIso_of_acyclic [HasZeroObject A] (D : T ⥤ HomotopyCategory A (ComplexShape.up ℤ))
    {X Y : T}
    (f : X ⟶ Y) (hX : ∀ n, IsZero ((HomotopyCategory.homologyFunctor A _ n).obj (D.obj X)))
    (hY : ∀ n, IsZero ((HomotopyCategory.homologyFunctor A _ n).obj (D.obj Y))) :
    D.gQuasiIso f := by
  show HomotopyCategory.quasiIso A _ (D.map f)
  exact (HomotopyCategory.mem_quasiIso_iff _).2 fun n =>
    isIso_of_source_target_iso_zero _ (hX n).isoZero (hY n).isoZero

/-- Agreement: for `D = 𝟭` (`T` already a complex of modules) the `𝔤`-quasi-isomorphisms are the
quasi-isomorphisms of the homotopy category. Catches a `gQuasiIso` ignoring `H^n`.
Catalogue: rt-con-g-quasi-isomorphisms-localized-category-d. -/
theorem gQuasiIso_id :
    (𝟭 (HomotopyCategory A (ComplexShape.up ℤ))).gQuasiIso =
      HomotopyCategory.quasiIso A (ComplexShape.up ℤ) := rfl

end GQuasiIso

section Algebroid

variable {k g A V : Type*} [Field k] [LieRing g] [LieAlgebra k g] [CommRing A] [Algebra k A]
  [AddCommGroup V] [Module k V] [LieRingModule g V] [LieModule k g V]

/-- The formula on pure tensors: `(f ⊗ x)(h ⊗ v) = f α(x)(h) ⊗ v + f h ⊗ x · v` (anchor term and
fibre term). Catches an action without the anchor term or without the fibre action.
Catalogue: rt-con-lie-algebroid-action-sheaf-v-o-h-g. -/
theorem algebroidAction_tmul (α : g →ₗ⁅k⁆ Derivation k A A) (f h : A) (x : g) (v : V) :
    LieModule.algebroidAction k g A V α (f ⊗ₜ x) (h ⊗ₜ v) =
      (f * α x h) ⊗ₜ v + (f * h) ⊗ₜ ⁅x, v⁆ := by
  simp only [LieModule.algebroidAction, lift.tmul, LinearMap.add_apply, LinearMap.compr₂_apply,
    LinearMap.compl₁₂_apply, LinearMap.coe_comp, LinearMap.coe_mk, AddHom.coe_mk,
    LieHom.coe_toLinearMap, Function.comp_apply, LinearMap.coe_rTensorHom,
    LinearMap.coe_lTensorHom, LinearMap.rTensor_tmul, LinearMap.llcomp_apply,
    Derivation.coeFn_coe, LinearMap.mul_apply_apply, LinearMap.lTensor_tmul,
    LieModule.toEnd_apply_apply]

/-- On constant sections `1 ⊗ v`, `1 ⊗ x` acts through the `𝔤`-module `V` (the anchor kills
constants). Catches an action that drops the fibre action.
Catalogue: rt-con-lie-algebroid-action-sheaf-v-o-h-g. -/
theorem algebroidAction_const (α : g →ₗ⁅k⁆ Derivation k A A) (x : g) (v : V) :
    LieModule.algebroidAction k g A V α (1 ⊗ₜ x) (1 ⊗ₜ v) = 1 ⊗ₜ ⁅x, v⁆ := by
  rw [algebroidAction_tmul, Derivation.map_one_eq_zero, mul_zero, zero_tmul, zero_add, one_mul]

/-- Leibniz: `(f ⊗ x)(a h ⊗ v) = f α(x)(a) h ⊗ v + a · (f ⊗ x)(h ⊗ v)`, the anchor of `f ⊗ x`
being `f α(x)`. Catches a sign flip in the anchor term.
Catalogue: rt-con-lie-algebroid-action-sheaf-v-o-h-g. -/
theorem algebroidAction_leibniz (α : g →ₗ⁅k⁆ Derivation k A A) (f a h : A) (x : g) (v : V) :
    LieModule.algebroidAction k g A V α (f ⊗ₜ x) ((a * h) ⊗ₜ v) =
      (f * α x a * h) ⊗ₜ v + a • LieModule.algebroidAction k g A V α (f ⊗ₜ x) (h ⊗ₜ v) := by
  rw [algebroidAction_tmul, algebroidAction_tmul, Derivation.leibniz, smul_add,
    TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, ← add_assoc, ← TensorProduct.add_tmul]
  congr 2 <;> ring

end Algebroid

section Action

open MonoidalLeftAction

variable {S H : Type*} [Category S] [MonoidalCategory S] [Category H] [MonoidalCategory H]

/-- Restricting the regular Action of `H` on itself along `F` gives `c ∗ d = F(c) ⊗ d` (the
`P`-Module `H` for `P ⊂ H`). Catches a restriction that forgets `F`.
Catalogue: rt-con-twisted-harish-chandra-modules-their-p-module-structure. -/
theorem restrict_actionObj (F : S ⥤ H) [F.Monoidal] (c : S) (d : H) :
    letI := MonoidalLeftAction.restrictAlong (D := H) F
    MonoidalLeftActionStruct.actionObj c d = F.obj c ⊗ d := rfl

/-- Restriction acts on morphisms of `S` through `F`: `f ∗ d = F(f) ▷ d`.
Catalogue: rt-con-twisted-harish-chandra-modules-their-p-module-structure. -/
theorem restrict_actionHomLeft (F : S ⥤ H) [F.Monoidal] {c c' : S} (f : c ⟶ c') (d : H) :
    letI := MonoidalLeftAction.restrictAlong (D := H) F
    MonoidalLeftActionStruct.actionHomLeft f d = F.map f ▷ d := rfl

variable {Hc C : Type*} [Category Hc] [MonoidalCategory Hc] [Category C] [MonoidalLeftAction Hc C]

/-- Degenerate: with nothing inverted (identity localizations) the pre-Hecke Action is its own
derived Action.
Catalogue: rt-con-hecke-action-h-d-hc. -/
theorem nonempty_derivedAction_self :
    Nonempty (DerivedAction (H := Hc) (D := C) (𝟭 Hc) (𝟭 C) (MorphismProperty.isomorphisms Hc)
      (MorphismProperty.isomorphisms C)) := by
  let e : (𝟭 Hc).prod (𝟭 C) ⋙ Functor.uncurry.obj (curriedAction Hc C) ≅
      Functor.uncurry.obj (curriedAction Hc C) ⋙ 𝟭 C := NatIso.ofComponents (fun _ => Iso.refl _)
  refine ⟨⟨e.inv, Functor.isRightDerivedFunctor_of_inverts _ _ e, fun F₁ F₂ V => ?_, fun V => ?_⟩⟩
  · change (αₗ F₁ F₂ V).hom ≫ 𝟙 _ ≫ F₁ ⊴ₗ 𝟙 (F₂ ⊙ₗ V) = 𝟙 _ ≫ (𝟙 (F₁ ⊗ F₂)) ⊵ₗ V ≫ (αₗ F₁ F₂ V).hom
    simp only [actionHomRight_id, id_actionHomLeft, Category.comp_id, Category.id_comp]
  · change (λₗ V).hom = 𝟙 _ ≫ (𝟙 (𝟙_ Hc)) ⊵ₗ V ≫ (λₗ V).hom
    simp only [id_actionHomLeft, Category.id_comp]

/-- When nothing is inverted, the comparison map of a derived Action is an isomorphism: the derived
Action is the pre-Hecke Action. Catches a `DerivedAction` without the derived-functor property. Catalogue: rt-con-hecke-action-h-d-hc. -/
theorem isIso_comparison_of_isomorphisms (e : DerivedAction (H := Hc) (D := C) (𝟭 Hc) (𝟭 C)
    (MorphismProperty.isomorphisms Hc) (MorphismProperty.isomorphisms C)) :
    IsIso e.comparison := by
  have := e.isRightDerived
  refine Functor.isIso_of_isRightDerivedFunctor_of_inverts (L := (𝟭 Hc).prod (𝟭 C))
    (W := (MorphismProperty.isomorphisms Hc).prod (MorphismProperty.isomorphisms C)) _
    e.comparison ?_
  rintro ⟨c, d⟩ ⟨c', d'⟩ f ⟨h₁, h₂⟩
  have : IsIso f.1 := h₁
  have : IsIso f.2 := h₂
  have : IsIso f := ⟨⟨(inv f.1, inv f.2), Prod.ext (IsIso.hom_inv_id f.1) (IsIso.hom_inv_id f.2),
    Prod.ext (IsIso.inv_hom_id f.1) (IsIso.inv_hom_id f.2)⟩⟩
  infer_instance

end Action

section SignCocycle

open MonoidalLeftAction

/-- The sign `2`-cocycle of `ℤ/2` with values in `ℤˣ`, `ω(1, 1) = -1`, otherwise `1`; it is
not a coboundary (`ω(1, 1) = φ(1)⁻²` would force `-1 = 1` in `ℤˣ`). -/
def signCocycle (a b : ZMod 2) : ℤˣ := if a = 1 ∧ b = 1 then -1 else 1

/-- The cocycle identity of `signCocycle`. -/
theorem signCocycle_cocycle (a b c : ZMod 2) :
    signCocycle (a + b) c * signCocycle a b = signCocycle a (b + c) * signCocycle b c := by
  revert a b c; decide

/-- `Discrete (ℤ/2)` acting on the one-object category `ℤˣ`, trivially on objects and
morphisms, with associativity constraint the normalised `2`-cocycle `ω` (`Vec_{ℤ/2}^ω`-type). -/
abbrev cocycleAction (ω : ZMod 2 → ZMod 2 → ℤˣ)
    (hω : ∀ a b c, ω (a + b) c * ω a b = ω a (b + c) * ω b c)
    (h0 : ∀ a, ω 0 a = 1) (h0' : ∀ a, ω a 0 = 1) :
    MonoidalLeftAction (Discrete (ZMod 2)) (SingleObj ℤˣ) where
  actionObj _ d := d
  actionHomLeft _ d := 𝟙 d
  actionHomRight _ _ _ f := f
  actionHom _ g := g
  actionUnitIso d := Iso.refl d
  actionAssocIso a b d :=
    { hom := (ω a.as b.as : ℤˣ)
      inv := ((ω a.as b.as)⁻¹ : ℤˣ)
      hom_inv_id := inv_mul_cancel (ω a.as b.as)
      inv_hom_id := mul_inv_cancel (ω a.as b.as) }
  actionHom_def _ g := (Category.id_comp g).symm
  actionHomRight_id _ _ := rfl
  id_actionHomLeft _ _ := rfl
  actionHom_comp _ _ _ _ := rfl
  actionAssocIso_hom_naturality {c₁ c₂ c₃ c₄} _ _ f g h := by
    obtain ⟨c₁⟩ := c₁; obtain ⟨c₂⟩ := c₂; obtain ⟨c₃⟩ := c₃; obtain ⟨c₄⟩ := c₄
    obtain rfl : c₁ = c₂ := Discrete.eq_of_hom f
    obtain rfl : c₃ = c₄ := Discrete.eq_of_hom g
    exact mul_comm (ω c₁ c₃) (h : ℤˣ)
  actionUnitIso_hom_naturality f :=
    (mul_one (show ℤˣ from f)).trans (one_mul (show ℤˣ from f)).symm
  whiskerLeft_actionHomLeft c {c' c''} f d := by
    obtain ⟨c'⟩ := c'; obtain ⟨c''⟩ := c''
    obtain rfl : c' = c'' := Discrete.eq_of_hom f
    change (1 : ℤˣ) = (ω c.as c')⁻¹ * 1 * ω c.as c'
    rw [mul_one, inv_mul_cancel]
  whiskerRight_actionHomLeft {c c'} c'' f d := by
    obtain ⟨c⟩ := c; obtain ⟨c'⟩ := c'
    obtain rfl : c = c' := Discrete.eq_of_hom f
    change (1 : ℤˣ) = (ω c c''.as)⁻¹ * 1 * ω c c''.as
    rw [mul_one, inv_mul_cancel]
  associator_actionHom c₁ c₂ c₃ d := by
    change ω c₂.as c₃.as * ω c₁.as (c₂.as + c₃.as) * 1 = ω c₁.as c₂.as * ω (c₁.as + c₂.as) c₃.as
    rw [mul_one, mul_comm (ω c₁.as c₂.as), hω, mul_comm]
  leftUnitor_actionHom c d := by
    change (1 : ℤˣ) = 1 * ω 0 c.as
    rw [h0, mul_one]
  rightUnitor_actionHom c d := by
    change (1 : ℤˣ) = 1 * ω c.as 0
    rw [h0', mul_one]

/-- `ℤˣ` as a one-object category, with the untwisted Action of `ℤ/2` (the pre-Hecke
side). -/
def SignC : Type := SingleObj ℤˣ

instance : Category SignC := inferInstanceAs (Category (SingleObj ℤˣ))

instance : MonoidalLeftAction (Discrete (ZMod 2)) SignC :=
  cocycleAction (fun _ _ => 1) (fun _ _ _ => rfl) (fun _ => rfl) (fun _ => rfl)

/-- `ℤˣ` as a one-object category, with the same tensor bifunctor but the associator
twisted by `signCocycle`. -/
def SignD : Type := SingleObj ℤˣ

instance : Category SignD := inferInstanceAs (Category (SingleObj ℤˣ))

instance : MonoidalLeftAction (Discrete (ZMod 2)) SignD :=
  cocycleAction signCocycle signCocycle_cocycle (fun a => by revert a; decide)
    (fun a => by revert a; decide)

/-- The identity `SignC ⥤ SignD`, a localization at the isomorphisms. -/
def signL : SignC ⥤ SignD := 𝟭 (SingleObj ℤˣ)

instance : signL.IsLocalization (MorphismProperty.isomorphisms SignC) :=
  inferInstanceAs ((𝟭 (SingleObj ℤˣ)).IsLocalization (MorphismProperty.isomorphisms _))

/-- A twisted associator is excluded: the Action of `ℤ/2` on `ℤˣ` with the same bifunctor as the
untwisted one but associator twisted by the sign cocycle (not a coboundary) is not a derived Action
of the untwisted one along identity localizations (compatibility with the associators forces
`c(1)² = -c(0) = -1` in `ℤˣ`). Catches a `DerivedAction` without `comparison_assoc`.
Catalogue: rt-con-hecke-action-h-d-hc. -/
theorem isEmpty_derivedAction_signTwist :
    IsEmpty (DerivedAction (𝟭 (Discrete (ZMod 2))) signL
      (MorphismProperty.isomorphisms _) (MorphismProperty.isomorphisms SignC)) := by
  refine ⟨fun e => ?_⟩
  have ha := e.comparison_assoc ⟨1⟩ ⟨1⟩ (SingleObj.star ℤˣ)
  have hu := e.comparison_unit (SingleObj.star ℤˣ)
  let c (a : ZMod 2) : ℤˣ := e.comparison.app (⟨a⟩, SingleObj.star ℤˣ)
  change c 1 * c 1 * 1 = signCocycle 1 1 * 1 * c (1 + 1) at ha
  change (1 : ℤˣ) = 1 * 1 * c 0 at hu
  rw [show (1 + 1 : ZMod 2) = 0 from rfl] at ha
  simp only [mul_one, one_mul] at ha hu
  rw [← hu, mul_one, Int.units_mul_self] at ha
  exact absurd ha (by decide)

end SignCocycle

section Torsor

variable {k A P H : Type*} [CommRing k] [CommRing A] [Algebra k A] [CommRing P] [Algebra k P]
  [Algebra A P] [IsScalarTower k A P] [CommRing H] [HopfAlgebra k H]
  {V W U : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] [AddCommGroup U]
  [Module k U]

/-- `V ↦ V_F` preserves identities. Catches a `twistMap` that is not `1 ⊗ f`.
Catalogue: rt-con-tensor-functor-hecke-action-associated-aut-z-o-equivariant-l. -/
theorem twistMap_id (F : AlgebraicGeometry.DerOTorsor k A P H) (δ : V →ₗ[k] H ⊗[k] V)
    (x : F.twist δ) :
    F.twistMap LinearMap.id (by rw [LinearMap.lTensor_id]; rfl) x = x := by
  have key (y : P ⊗[k] V) : AlgebraTensorModule.lTensor A P LinearMap.id y = y := by
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul p v => simp only [AlgebraTensorModule.lTensor_tmul, LinearMap.id_apply]
    | add y z hy hz => simp only [map_add, hy, hz]
  exact Subtype.ext (key x.1)

/-- `V ↦ V_F` preserves composition.
Catalogue: rt-con-tensor-functor-hecke-action-associated-aut-z-o-equivariant-l. -/
theorem twistMap_comp (F : AlgebraicGeometry.DerOTorsor k A P H) {δV : V →ₗ[k] H ⊗[k] V}
    {δW : W →ₗ[k] H ⊗[k] W} {δU : U →ₗ[k] H ⊗[k] U} (f : V →ₗ[k] W) (f' : W →ₗ[k] U)
    (hf : δW ∘ₗ f = f.lTensor H ∘ₗ δV) (hf' : δU ∘ₗ f' = f'.lTensor H ∘ₗ δW) (x : F.twist δV) :
    F.twistMap (f' ∘ₗ f) (LinearMap.ext fun v => by
      have h1 := LinearMap.congr_fun hf v
      have h2 := LinearMap.congr_fun hf' (f v)
      simp only [LinearMap.comp_apply] at h1 h2 ⊢
      rw [h2, h1, LinearMap.lTensor_comp, LinearMap.comp_apply]) x =
      F.twistMap f' hf' (F.twistMap f hf x) := by
  have key (y : P ⊗[k] V) : AlgebraTensorModule.lTensor A P (f' ∘ₗ f) y =
      AlgebraTensorModule.lTensor A P f' (AlgebraTensorModule.lTensor A P f y) := by
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul p v => simp only [AlgebraTensorModule.lTensor_tmul, LinearMap.comp_apply]
    | add y z hy hz => simp only [map_add, hy, hz]
  exact Subtype.ext (key x.1)

/-- The tensor-product coaction on pure tensors: `δ(v ⊗ w) = h h' ⊗ (v' ⊗ w')`. Catches a
coaction on `V ⊗ W` that forgets one factor's coaction.
Catalogue: rt-con-tensor-functor-hecke-action-associated-aut-z-o-equivariant-l. -/
theorem tensorCoaction_tmul (δV : V →ₗ[k] H ⊗[k] V) (δW : W →ₗ[k] H ⊗[k] W) (v : V) (w : W)
    (h h' : H) (v' : V) (w' : W) (hv : δV v = h ⊗ₜ v') (hw : δW w = h' ⊗ₜ w') :
    AlgebraicGeometry.tensorCoaction H δV δW (v ⊗ₜ w) = (h * h') ⊗ₜ (v' ⊗ₜ w') := by
  simp only [AlgebraicGeometry.tensorCoaction, LinearMap.coe_comp, Function.comp_apply,
    TensorProduct.map_tmul, hv, hw, LinearEquiv.coe_coe, TensorProduct.tensorTensorTensorComm_tmul,
    LinearMap.rTensor_tmul, LinearMap.mul'_apply]

/-- The tensor structure `V_F ⊗_A W_F → (V ⊗ W)_F` multiplies in `P`:
`(p ⊗ v) ⊗ (q ⊗ w) ↦ pq ⊗ (v ⊗ w)`. Catches a zero tensor structure.
Catalogue: rt-con-tensor-functor-hecke-action-associated-aut-z-o-equivariant-l. -/
theorem twistTensor_tmul (F : AlgebraicGeometry.DerOTorsor k A P H) {δV : V →ₗ[k] H ⊗[k] V}
    {δW : W →ₗ[k] H ⊗[k] W} (x : F.twist δV) (y : F.twist δW) (p q : P) (v : V) (w : W)
    (hx : (x : P ⊗[k] V) = p ⊗ₜ v) (hy : (y : P ⊗[k] W) = q ⊗ₜ w) :
    (F.twistTensor δV δW (x ⊗ₜ y) : P ⊗[k] (V ⊗[k] W)) = (p * q) ⊗ₜ (v ⊗ₜ w) := by
  simp only [AlgebraicGeometry.DerOTorsor.twistTensor, LinearMap.codRestrict_apply,
    LinearMap.coe_comp, Function.comp_apply, TensorProduct.map_tmul, Submodule.coe_subtype, hx, hy,
    LinearEquiv.coe_coe, AlgebraTensorModule.tensorTensorTensorComm_tmul,
    AlgebraTensorModule.rTensor_tmul, LinearMap.mul'_apply]

/-- The unit `A → k_F` is `a ↦ a ⊗ 1`: the invariants `A ⊂ P` of the torsor. Catches a zero unit
map.
Catalogue: rt-con-tensor-functor-hecke-action-associated-aut-z-o-equivariant-l. -/
theorem twistUnit_apply (F : AlgebraicGeometry.DerOTorsor k A P H) (a : A) :
    (F.twistUnit a : P ⊗[k] k) = algebraMap A P a ⊗ₜ 1 := by
  simp only [AlgebraicGeometry.DerOTorsor.twistUnit, LinearMap.toSpanSingleton_apply,
    Submodule.coe_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one]

end Torsor

section Models

open Matrix

/-- The identity matrix, central in `𝔤𝔩₂(ℂ)`: the element `1` of the twisted pair. -/
def gl2One : LieAlgebra.center ℂ (Matrix (Fin 2) (Fin 2) ℂ) :=
  ⟨1, (LieModule.mem_maxTrivSubmodule _ _ _ _).2 fun y ↦ by
    rw [Ring.lie_def, mul_one, one_mul, sub_self]⟩

/-- `O(2) ⊂ GL₂(ℝ) ⊂ GL₂(ℂ)`, as in `LieAlgebra.HarishChandraPair.gl2O2`. -/
noncomputable def o2ToMatrix :
    Matrix.orthogonalGroup (Fin 2) ℝ →* Matrix (Fin 2) (Fin 2) ℂ :=
  (Complex.ofRealHom.mapMatrix : Matrix (Fin 2) (Fin 2) ℝ →+* _).toMonoidHom.comp
    (Submonoid.subtype _)

/-- The standard representation `ℂ²` of Frenkel's pair `(𝔤𝔩₂, O(2))` as an object of `M(𝔤, K)′`:
`𝔤𝔩₂` acts by matrices (the central identity matrix by the identity), `O(2)` by matrices.
See more: Beilinson–Drinfeld, Quantization of Hitchin, §7.8.1 (pdf p. 271).
Catalogue: rt-def-categories-m-c-d-twisted-harish-chandra-modules-complexes. -/
noncomputable def stdTwistedModule :
    LieAlgebra.HarishChandraPair.TwistedModule.{0} LieAlgebra.HarishChandraPair.gl2O2 gl2One where
  carrier := Fin 2 → ℂ
  str :=
    { rep := (Matrix.toLinAlgEquiv' : Matrix (Fin 2) (Fin 2) ℂ ≃ₐ[ℂ] _).toMonoidHom.comp
        o2ToMatrix
      locallyFinite := fun _ ↦ ⟨⊤, Submodule.mem_top, inferInstance, fun _ ↦ le_top⟩
      hasDerivative := (ComplementaryLemmas.RegularFunctions.isAlgebraic_mulVec
        (ComplementaryLemmas.RegularFunctions.orthogonalEntries_map ℂ (Fin 2)) _ fun _ _ ↦ rfl).2
      rep_lie := fun κ x v ↦ by
        have hc : o2ToMatrix κ⁻¹ * o2ToMatrix κ = 1 := by
          rw [← map_mul, inv_mul_cancel, map_one]
        change o2ToMatrix κ *ᵥ (x *ᵥ v) =
          (o2ToMatrix κ * (x * o2ToMatrix κ⁻¹)) *ᵥ (o2ToMatrix κ *ᵥ v)
        rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc x, hc,
          Matrix.mul_one]
      one_lie := fun v ↦ by
        change (1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v = v
        exact one_mulVec v }

/-- The model is not the zero module: `ℂ²` is nontrivial. -/
theorem stdTwistedModule_nontrivial : Nontrivial stdTwistedModule.carrier :=
  inferInstanceAs (Nontrivial (Fin 2 → ℂ))

open ComplementaryLemmas ComplementaryLemmas.ScalarComplex LieAlgebra.HarishChandraPair

/-- The character of `Lie 𝔾_m` by which it acts through `l` on the complex below. -/
noncomputable def torusCharacter : (trivialExtension (torusPair ℂ)).lieAlgebra →ₗ⁅ℂ⁆ ℂ :=
  (LieHom.fst ℂ ℂ ℂ).comp (LieSubalgebra.incl _)

/-- A Harish-Chandra complex for `K = 𝔾_m` and `𝔤′ = Lie 𝔾_m × ℂ`: the complex with `ℂ` in all
degrees whose differentials are in turn the identity and zero. `K` acts by its standard character,
its Lie algebra by zero through `r` and by scalars through `l`.
Catalogue: rt-def-categories-m-c-d-twisted-harish-chandra-modules-complexes. -/
noncomputable def torusComplex :
    TwistedComplex.{0} (trivialExtension (torusPair ℂ)) (centralOne ℂ ℂ) where
  complex := alternating (ModuleCat.of ℂ ℂ)
  act := characterAct (LieHom.snd ℂ ℂ ℂ) _
  act_one := (scalars _).map_one
  kAct := characterAct torusCharacter _
  contraction := characterContraction torusCharacter _
  δ_contraction := δ_characterContraction torusCharacter _
  contraction_comm := characterContraction_comm torusCharacter _
  kAct_contraction ξ η :=
    (sub_eq_zero.2 (comp_scalars_eq _ _)).trans (characterContraction_lie torusCharacter _ ξ η).symm
  act_kAct _ _ := scalars_mul_scalars _ _
  act_contraction _ _ := comp_scalars_eq _ _
  rep := (scalars _).toRingHom.toMonoidHom.comp (Units.coeHom ℂ)
  rep_act _ _ := scalars_mul_scalars _ _
  rep_kAct _ _ := scalars_mul_scalars _ _
  rep_contraction _ _ := comp_scalars_eq _ _
  locallyFinite _ _ := ⟨⊤, Submodule.mem_top,
    inferInstanceAs (Module.Finite ℂ (⊤ : Submodule ℂ ℂ)), fun _ ↦ le_top⟩
  hasDerivative n l v := by
    refine ⟨l v • (RegularFunctions.unitsCoordinate ℂ : (RegularFunctions.units ℂ).Ring),
      fun x => (map_smul _ _ _).trans ?_, fun ξ => (map_smul _ _ _).trans ?_⟩
    · change l v * (x : ℂ) = l (((scalars (alternating (ModuleCat.of ℂ ℂ)) x : _ ⟶ _).f n).hom v)
      rw [scalars_f]
      exact (mul_comm _ _).trans (map_smul l (x : ℂ) v).symm
    · change l v * RegularFunctions.unitsLieEquiv ℂ ξ =
        l (((scalars (alternating (ModuleCat.of ℂ ℂ)) 0 + scalars (alternating (ModuleCat.of ℂ ℂ))
          (RegularFunctions.unitsLieEquiv ℂ ξ) : _ ⟶ _).f n).hom v)
      rw [map_zero, zero_add, scalars_f]
      exact (mul_comm _ _).trans (map_smul l (RegularFunctions.unitsLieEquiv ℂ ξ) v).symm

/-- If `𝔾_m` acts trivially on a Harish-Chandra complex, the two actions of its Lie algebra are
opposite to each other. Catches a `TwistedComplex` on which the derivative of `K` is `r` alone.
Catalogue: rt-def-categories-m-c-d-twisted-harish-chandra-modules-complexes. -/
theorem torus_act_add_kAct
    (T : TwistedComplex.{0} (trivialExtension (torusPair ℂ)) (centralOne ℂ ℂ))
    (h : ∀ κ, T.rep κ = 1) (ξ : (trivialExtension (torusPair ℂ)).lieAlgebra) :
    T.act ξ + T.kAct ξ = 0 :=
  twistedComplex_act_add_kAct T h ξ

/-- The Lie algebra of `𝔾_m` acts on a `(𝔤, 𝔾_m)′`-module with integral eigenvalues, as it is the
derivative of an algebraic action. Catches a `TwistedModule` without the condition on the derivative.
Catalogue: rt-def-categories-m-c-d-twisted-harish-chandra-modules-complexes. -/
theorem torus_exists_int
    (M : TwistedModule.{0} (trivialExtension (torusPair ℂ)) (centralOne ℂ ℂ)) (v : M.carrier)
    (hv : v ≠ 0) (c : ℂ) (hc : ⁅((1, 0) : ℂ × ℂ), v⁆ = c • v) : ∃ n : ℤ, c = n := by
  refine RegularFunctions.exists_int_eigenvalue M.str.hasDerivative
    ((RegularFunctions.unitsLieEquiv ℂ).apply_symm_apply 1) hv ?_
  change ⁅((RegularFunctions.unitsLieEquiv ℂ ((RegularFunctions.unitsLieEquiv ℂ).symm 1), 0) :
    ℂ × ℂ), v⁆ = c • v
  rw [LieEquiv.apply_symm_apply, hc]

end Models

end TwistedHarishChandraSanity
