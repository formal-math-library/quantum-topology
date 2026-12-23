/-
Tests for braided G-crossed extensions with a given lift.
-/
import Canon.Lemmas.FurtherTheory.CrossedTwist.Example
import Canon.Lemmas.FurtherTheory.CrossedTwist.Nondegenerate
import Canon.Lemmas.FurtherTheory.CrossedTwist.UnitCompatibility
import Canon.Lemmas.FurtherTheory.TensorCat.TwistCocycle
import Canon.Lemmas.GroupCohomology.SignClasses
import Canon.Lemmas.FurtherNotions.CrossedRigidity
import Canon.Lemmas.FurtherNotions.SemionDefects.Lift
import Canon.Lemmas.FurtherNotions.TwistedDouble
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.ObstructionLift
import Canon.Lemmas.TensorCat.Picard.ExtensionDimension
import Canon.Lemmas.TensorCat.Picard.ExtensionInvariants
import Canon.Lemmas.TensorCat.Picard.BicharacterGauge
import Canon.Lemmas.TensorCat.Picard.InversionExample
import Canon.Lemmas.TensorCat.Picard.InversionExtension
import Canon.Lemmas.TensorCat.Picard.LiftDistinguishes
import Canon.Lemmas.TensorCat.Picard.LiftedExtensionEquivalence
import Canon.Lemmas.TensorCat.Picard.LiftedExtensionReframe
import Canon.Lemmas.TensorCat.Picard.OrderThreeSymmetry
import Canon.Lemmas.TensorCat.Picard.TwistedHexagons
import Canon.TensorCat.Picard.LiftedExtension
import Canon.TensorCat.Picard.LiftRealisation.Sanity
import Canon.Lemmas.TensorCat.VecFusion
import Canon.TensorCat.GCrossed.Sanity
import Canon.Lemmas.TensorCat.Gauging.EquivariantBraiding
import Canon.TensorCat.Gauging.CrossedFunctor
import Canon.TensorCat.Gauging.TrivialComponent.Sanity
import Canon.TensorCat.TC.Vect

/-!
# Tests for `LiftedExtension`

* Vector spaces extend themselves over the trivial group, with the trivial lift.
* The objects `T_g(b)` of an extension with lift `L` are the `L_g(b)`; if `T_g` fixes the objects
  of `C`, so does `L_g`. Every degree has a non-zero object.
* Only fusion categories and finite groups have extensions.
* Over the trivial group an extension has one identification of its lift with `L`, and so has an
  extension of vector spaces by any group.
* Equivalence is an equivalence relation, refines equivalence of extensions and is the twist by
  zero; twists add, and do not change when an end is replaced by an equivalent extension.
* The extension of vector spaces by themselves is its own twist by no scalar but `1`.
* For every finite group the trivial lift into a non-degenerate category has an extension; every
  class twists it, to inequivalent extensions for different classes.
* An extension of the lines of `ℤ/3` by `ℤ/2` is not its own twist by a non-zero class.
* Lifts of inversion and of a symmetry of order three have extensions, in which `T_g` is `L_g`
  and not the identity or `L` at `g⁻¹`; an extension that fixes the lines has no lift moving one.
* Twisting by a coboundary gives an equivalent extension, an extension is its twist by every
  coboundary, and a different extension can be equivalent. The scalars of a twist by a coboundary
  are ratios of its values; for a cocycle they make the translations coherent for the multiplied
  associativity constraint and correct their composition isomorphisms.
* Two extensions with a lift that differ only in the identification of the lift need not be
  equivalent: on the semion category, by the sign of the degree.
* With those scalars both hexagons commute after the twist; for the standard cocycle of `ℤ/n`
  they are its carries.
* The lines of a finite abelian group braided by any two bicharacters are equivalent extensions of
  vector spaces; equivalent extensions have equivalent categories.
* An extension has `|G|` times the dimension of `C`.
* A function of three degrees by which some extension is twisted is a 3-cocycle.
* The twist by `(-1)^(a b c)` separates two extensions of vector spaces by `ℤ/2`.
* For `C` with trivial Müger centre and `G` finite, the equivariantization of an extension has
  trivial Müger centre.
* The twist `cocycleTwist` multiplies the associativity constraint by the cocycle and the
  translations by their scalars, and keeps the braiding; twisted equivalences are equivalences out
  of it, and respect the translation by `1`. The carry cocycles of `ℤ/n` give `n` inequivalent
  twists of every extension; vector spaces have two such extensions by `ℤ/2`; twists depend on the
  class and on its sign.
* On fusion vertices and on compositions of symmetries the twist has the scalars of its source, and
  no others are possible with the same crossed braiding.
* Spins: a twist by a carry cocycle multiplies them by powers of the roots of its value. The lines
  of `ℤ/n` give the twisted doubles, for `n = 2` the toric code and the double semion; the semion
  category has extensions by `ℤ/2` whose defects fuse to the semion, with spins `±exp (πi / 8)`, and
  `±i exp (πi / 8)` after the twist.
-/

noncomputable section

namespace TensorCat.LiftedExtensionSanity

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v u t

section General

variable {k : Type w} [Field k] {C : FinTensorCat.{w, v, u} k} [BraidedCategory C.carrier]
  {G : Type t} [Group G] {L : MonoidalFunctor (Discrete G) (BraidedAutGroupoid k C.carrier)}

/-- The translations of the objects of `C` are those of the lift. -/
theorem translate_iso (E : LiftedExtension L) (g : G) (b : C.carrier) :
    Nonempty ((E.extension.total.crossed.action.F g).obj (E.incl.obj b) ≅
      E.incl.obj ((autFunctor L g).obj b)) :=
  ⟨((E.extension.total.crossed.grading.component 1).ι).mapIso ((E.liftIso g).app b)⟩

/-- If a translation of an extension fixes an object of `C` then so does the lift. -/
theorem lift_fixes (E : LiftedExtension L) (g : G) (b : C.carrier)
    (h : Nonempty ((E.extension.total.crossed.action.F g).obj (E.incl.obj b) ≅ E.incl.obj b)) :
    Nonempty ((autFunctor L g).obj b ≅ b) := by
  obtain ⟨e⟩ := h
  obtain ⟨e'⟩ := translate_iso E g b
  have := E.extension.isEquivalence
  exact ⟨E.incl.preimageIso (e'.symm ≪≫ e)⟩

/-- **The source's categories and groups.** A category with an extension is a fusion category, and
the group is finite. -/
theorem isFusion_and_finite (E : LiftedExtension L) : IsFusion k C.carrier ∧ Finite G :=
  ⟨E.extension.isFusion, E.extension.finite⟩

/-- A category that is not semisimple has no extension. -/
theorem isEmpty_of_not_isSemisimple (h : ¬ IsSemisimple C.carrier) : IsEmpty (LiftedExtension L) :=
  ⟨fun E => h (isFusion_and_finite E).1.toIsSemisimple⟩

/-- Every extension is equivalent to itself. -/
theorem isEquivalent_refl (E : LiftedExtension L) : E.IsEquivalent E := by
  refine ⟨BraidedGCrossed.Hom.id _, inferInstanceAs (𝟭 _).IsEquivalence,
    Functor.rightUnitor _, inferInstanceAs (NatTrans.IsMonoidal (Functor.rightUnitor _).hom),
    fun g b => ?_⟩
  change ((E.liftIso g).hom.app b).hom ≫ 𝟙 _ =
    (𝟙 _ ≫ 𝟙 _) ≫ (E.extension.total.crossed.action.F g).map (𝟙 _) ≫
      ((E.liftIso g).hom.app b).hom
  simp
  exact (Category.id_comp _).symm

/-- Equivalence is symmetric. -/
theorem isEquivalent_symm {E E' : LiftedExtension L} (h : E.IsEquivalent E') :
    E'.IsEquivalent E :=
  h.symm

/-- Equivalence is transitive. -/
theorem isEquivalent_trans {E E' E'' : LiftedExtension L} (h : E.IsEquivalent E')
    (h' : E'.IsEquivalent E'') : E.IsEquivalent E'' :=
  h.trans h'

/-- The categories of equivalent extensions are equivalent, by an equivalence that preserves
degrees and commutes with the inclusions of `C`. -/
theorem exists_equivalence {E E' : LiftedExtension L} (h : E.IsEquivalent E') :
    ∃ e : E.extension.total.carrier ≌ E'.extension.total.carrier,
      (∀ g X, E.extension.total.crossed.grading.component g X →
        E'.extension.total.crossed.grading.component g (e.functor.obj X)) ∧
      Nonempty (E.incl ⋙ e.functor ≅ E'.incl) := by
  obtain ⟨F, hF, θ, -, -⟩ := h
  exact ⟨F.functor.asEquivalence, F.map_component, ⟨θ⟩⟩

/-- An equivalence of extensions with lift is an equivalence of extensions. -/
theorem extension_isEquivalent {E E' : LiftedExtension L} (h : E.IsEquivalent E') :
    E.extension.IsEquivalent E'.extension := by
  obtain ⟨F, hF, θ, hθ, -⟩ := h
  exact ⟨F, hF, θ, hθ⟩

/-- An equivalence is a twisted equivalence with trivial twist. -/
theorem nonempty_twistEquiv_one [IsAlgClosed k] {E E' : LiftedExtension L}
    (h : E.IsEquivalent E') : Nonempty (LiftedExtension.TwistEquiv (fun _ _ _ => 1) E E') :=
  h.nonempty_twistEquiv

end General

/-- Over the trivial group the identification of the trivial lift is determined by the
extension. -/
theorem eq_of_extension_eq {k : Type w} [Field k] {C : FinTensorCat.{w, v, u} k}
    [BraidedCategory C.carrier]
    {E E' : LiftedExtension
      (MonoidalFunctor.trivial (Discrete PUnit.{1}) (BraidedAutGroupoid k C.carrier))}
    (h : E.extension = E'.extension) : E = E' := by
  obtain ⟨X, e, _, hγ⟩ := E
  obtain ⟨X', e', _, hγ'⟩ := E'
  obtain rfl : X = X' := h
  have htens : ∀ b : C.carrier,
      autTensorator (MonoidalFunctor.trivial (Discrete PUnit.{1})
        (BraidedAutGroupoid k C.carrier)) (rfl : PUnit.unit * PUnit.unit = PUnit.unit) b = 𝟙 b :=
    fun b => (Category.comp_id _).trans rfl
  have hee' : e = e' := funext fun g => Iso.ext (NatTrans.ext (funext fun b => by
    obtain rfl : g = PUnit.unit := rfl
    refine ObjectProperty.hom_ext _ ((X.total.crossed.action.F PUnit.unit).map_injective ?_)
    have h₁ := hγ PUnit.unit PUnit.unit b
    have h₂ := hγ' PUnit.unit PUnit.unit b
    rw [htens] at h₁ h₂
    change _ ≫ ((e PUnit.unit).hom.app b).hom =
      _ ≫ ((e PUnit.unit).hom.app b).hom ≫ (X.emb.map (𝟙 b)).hom at h₁
    change _ ≫ ((e' PUnit.unit).hom.app b).hom =
      _ ≫ ((e' PUnit.unit).hom.app b).hom ≫ (X.emb.map (𝟙 b)).hom at h₂
    rw [CategoryTheory.Functor.map_id] at h₁ h₂
    have i₁ : IsIso ((e PUnit.unit).hom.app b).hom :=
      ((X.total.crossed.grading.component 1).ι.mapIso ((e PUnit.unit).app b)).isIso_hom
    have i₂ : IsIso ((e' PUnit.unit).hom.app b).hom :=
      ((X.total.crossed.grading.component 1).ι.mapIso ((e' PUnit.unit).app b)).isIso_hom
    have k₁ := h₁.trans (congrArg _ (Category.comp_id _))
    have k₂ := h₂.trans (congrArg _ (Category.comp_id _))
    exact ((@cancel_mono _ _ _ _ _ _ (@IsIso.mono_of_iso _ _ _ _ _ i₁) _ _).1 k₁).symm.trans
      ((@cancel_mono _ _ _ _ _ _ (@IsIso.mono_of_iso _ _ _ _ _ i₂) _ _).1 k₂)))
  subst hee'
  rfl

/-- **No freedom over vector spaces.** When every object of `C` is a direct sum of copies of the
unit, an extension by any group has at most one identification of its lift with `L`. -/
theorem eq_of_extension_eq_of_sums_of_unit {k : Type w} [Field k] {C : FinTensorCat.{w, v, u} k}
    [BraidedCategory C.carrier] {G : Type t} [Group G]
    {L : MonoidalFunctor (Discrete G) (BraidedAutGroupoid k C.carrier)}
    (hC : ∀ b : C.carrier, ∃ (n : ℕ) (i : Fin n → (𝟙_ C.carrier ⟶ b))
      (p : Fin n → (b ⟶ 𝟙_ C.carrier)), ∑ j, p j ≫ i j = 𝟙 b)
    {E E' : LiftedExtension L} (h : E.extension = E'.extension) : E = E' := by
  obtain ⟨X, e, he, hγ⟩ := E
  obtain ⟨X', e', he', hγ'⟩ := E'
  obtain rfl : X = X' := h
  obtain rfl : e = e' := funext fun g => Iso.ext (NatTrans.ext (funext fun b => by
    let F := X.emb ⋙ X.total.crossed.translateComponent g
    have h₁ : (e g).hom.app (𝟙_ C.carrier) = (e' g).hom.app (𝟙_ C.carrier) := by
      rw [← cancel_epi (ε F)]
      exact (he g).unit.trans (he' g).unit.symm
    have hX := X.isTensorFunctor.1
    have hF : F.Additive := ⟨fun {Y Z f f'} => ObjectProperty.hom_ext _ (by
      change (X.total.crossed.action.F g).map (X.emb.map (f + f')).hom = _
      rw [X.emb.map_add]
      exact X.total.crossed.map_add g _ _)⟩
    obtain ⟨n, i, p, hb⟩ := hC b
    have key : ∀ d : F ≅ autFunctor L g ⋙ X.emb, d.hom.app b =
        ∑ j, F.map (p j) ≫ d.hom.app (𝟙_ C.carrier) ≫ (autFunctor L g ⋙ X.emb).map (i j) :=
      fun d => by
        rw [← Category.id_comp (d.hom.app b), ← F.map_id, ← hb, F.map_sum, Preadditive.sum_comp]
        exact Finset.sum_congr rfl fun j _ => by rw [F.map_comp, Category.assoc, d.hom.naturality]
    exact (key (e g)).trans (Eq.trans (by rw [h₁]) (key (e' g)).symm)))
  rfl

section Twist

variable {k : Type w} [Field k] {C : FinTensorCat.{w, v, u} k} [BraidedCategory C.carrier]
  {G : Type (max w t)} [Group G]
  {L : MonoidalFunctor (Discrete G) (BraidedAutGroupoid k C.carrier)}

/-- An equivalent extension is the twist by zero. -/
theorem isTwist_zero [IsAlgClosed k] {E E' : LiftedExtension L} (h : E.IsEquivalent E') :
    LiftedExtension.IsTwist.{w, v, u, t} (0 : groupCohomology (trivialUnitsModule k G) 3) E E' :=
  ⟨0, map_zero _, ⟨trivialUnitsModule.isMulCocycle₃B_cocycleValue _,
      fun g h => by rw [trivialUnitsModule.cocycleValue_zero]⟩,
    FurtherTheory.CrossedTwist.nonempty_twistEquiv_iff.1 (by
      rw [trivialUnitsModule.cocycleValue_zero]
      exact nonempty_twistEquiv_one h)⟩

/-- The coefficients carry the trivial action and are the non-zero scalars. -/
theorem trivialUnitsModule_ρ (g : G) (x : ULift.{t} (Additive kˣ)) :
    (trivialUnitsModule k G).ρ g x = x :=
  rfl

end Twist

section Example

/-- The symmetry of vector spaces. -/
@[implicit_reducible]
def vectBraided : BraidedCategory (FinTensorCat.vect ℂ).carrier :=
  inferInstanceAs (BraidedCategory (FGModuleCat.{0} ℂ))

attribute [local instance] vectBraided

/-- Vector spaces, all in degree `1`, for the trivial group. -/
abbrev vectTotal : BraidedGCrossedFusion.{0, 0, 0, 1} ℂ PUnit.{1} where
  carrier := FGModuleCat.{0} ℂ
  isFusion := fgModuleCat_isFusion
  crossed := BraidedGCrossed.concentrated ℂ PUnit.{1} (FGModuleCat.{0} ℂ)

/-- The identification of vector spaces with that component. -/
def vectEmb : (FinTensorCat.vect ℂ).carrier ⥤
    (vectTotal.crossed.grading.component 1).FullSubcategory :=
  (vectTotal.crossed.grading.component 1).lift (𝟭 (FGModuleCat.{0} ℂ)) fun _ => Or.inl rfl

instance vectEmbMonoidal : vectEmb.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := (vectTotal.crossed.grading.component 1).isoMk (Iso.refl _)
      μIso := fun _ _ => (vectTotal.crossed.grading.component 1).isoMk (Iso.refl _)
      μIso_hom_natural_left := fun f X => ObjectProperty.hom_ext _
        ((Category.comp_id _).trans (Category.id_comp _).symm)
      μIso_hom_natural_right := fun X f => ObjectProperty.hom_ext _
        ((Category.comp_id _).trans (Category.id_comp _).symm)
      associativity := fun X Y Z => ObjectProperty.hom_ext _ (by
        change 𝟙 (X ⊗ Y) ▷ Z ≫ 𝟙 _ ≫ (α_ X Y Z).hom = (α_ X Y Z).hom ≫ X ◁ 𝟙 (Y ⊗ Z) ≫ 𝟙 _
        simp)
      left_unitality := fun X => ObjectProperty.hom_ext _ (by
        change (λ_ X).hom = 𝟙 _ ▷ X ≫ 𝟙 _ ≫ (λ_ X).hom
        simp)
      right_unitality := fun X => ObjectProperty.hom_ext _ (by
        change (ρ_ X).hom = X ◁ 𝟙 _ ≫ 𝟙 _ ≫ (ρ_ X).hom
        simp) }

/-- Vector spaces extend themselves. -/
def vectExtension : BraidedGCrossedExtension ℂ PUnit.{1} (FinTensorCat.vect ℂ).carrier where
  total := vectTotal
  isFaithful g := ⟨𝟙_ (FGModuleCat.{0} ℂ), Or.inl rfl, fun hz => one_ne_zero
    ((fgModuleCat_isFusion (k := ℂ)).unit_end.1 (a₁ := 1) (a₂ := 0) (hz.eq_of_src _ _))⟩
  emb := vectEmb
  isTensorFunctor := by
    have hE : vectEmb.IsEquivalence :=
      { faithful := ⟨fun h => congrArg (fun f => f.hom) h⟩
        full := ⟨fun f => ⟨f.hom, rfl⟩⟩
        essSurj := ⟨fun Y => ⟨Y.obj, ⟨Iso.refl _⟩⟩⟩ }
    exact ⟨{ map_add := rfl }, { map_smul := fun _ _ => rfl }, inferInstance, inferInstance,
      inferInstance⟩
  isEquivalence :=
    { faithful := ⟨fun h => congrArg (fun f => f.hom) h⟩
      full := ⟨fun f => ⟨f.hom, rfl⟩⟩
      essSurj := ⟨fun Y => ⟨Y.obj, ⟨Iso.refl _⟩⟩⟩ }
  map_braiding X Y := ObjectProperty.hom_ext _ (by
    let X' : FGModuleCat.{0} ℂ := X
    let Y' : FGModuleCat.{0} ℂ := Y
    change 𝟙 _ ≫ (β_ X' Y').hom = _ ≫ 𝟙 _
    simp only [Category.id_comp]
    refine Eq.trans ?_ (Category.comp_id _).symm
    refine Eq.symm ?_
    exact BraidedGCrossed.trivialComponentBraided_ofBraided
      vectTotal.crossed.grading _ (vectEmb.obj X) (vectEmb.obj Y))

/-- The extension of vector spaces by themselves has the trivial lift. -/
def vectLifted :
    LiftedExtension (LiftRealisationSanity.trivialLift ℂ (FinTensorCat.vect ℂ) PUnit.{1}) where
  extension := vectExtension
  liftIso g := NatIso.ofComponents
    (fun b => (vectTotal.crossed.grading.component 1).isoMk (Iso.refl _))
    (fun f => ObjectProperty.hom_ext _ ((Category.comp_id _).trans (Category.id_comp _).symm))
  liftIso_monoidal g :=
    { unit := ObjectProperty.hom_ext _ (by rfl)
      tensor := fun X Y => ObjectProperty.hom_ext _ (by
        let X' : FGModuleCat.{0} ℂ := X
        let Y' : FGModuleCat.{0} ℂ := Y
        change (𝟙 (X' ⊗ Y') ≫ 𝟙 _) ≫ 𝟙 _ = (𝟙 X' ⊗ₘ 𝟙 Y') ≫ 𝟙 _ ≫ 𝟙 _
        simp) }
  liftIso_γ g h b := by
    rw [LiftRealisationSanity.autTensorator_trivial]
    simp
    rfl

/-- If multiplication `u : P ⊗ P ≅ P` on an object isomorphic to the unit is associative up to
the scalar `c`, then `c = 1`. -/
theorem scalar_eq_one {k : Type w} [Field k] {A : Type u} [Category.{v} A] [Preadditive A]
    [Linear k A] [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]
    (hend : Function.Bijective (algebraMap k (End (𝟙_ A)))) {P : A} (e : P ≅ 𝟙_ A)
    (u : P ⊗ P ≅ P) (c : k) (h : c • (u.hom ▷ P) = (α_ P P P).hom ≫ P ◁ u.hom) : c = 1 := by
  obtain ⟨s, hs⟩ := hend.2 ((λ_ (𝟙_ A)).inv ≫ (e.inv ⊗ₘ e.inv) ≫ u.hom ≫ e.hom)
  have hs' : (e.inv ⊗ₘ e.inv) ≫ u.hom ≫ e.hom = s • (λ_ (𝟙_ A)).hom := by
    rw [← cancel_epi (λ_ (𝟙_ A)).inv, ← hs, Algebra.algebraMap_eq_smul_one, End.one_def]
    simp
  have h' := congrArg (fun f => ((e.inv ⊗ₘ e.inv) ⊗ₘ e.inv) ≫ f ≫ (e.hom ⊗ₘ e.hom)) h
  have l : ((e.inv ⊗ₘ e.inv) ⊗ₘ e.inv) ≫ u.hom ▷ P ≫ (e.hom ⊗ₘ e.hom) =
      ((e.inv ⊗ₘ e.inv) ≫ u.hom ≫ e.hom) ▷ 𝟙_ A := by
    rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      Category.id_comp, e.inv_hom_id]
  have r : ((e.inv ⊗ₘ e.inv) ⊗ₘ e.inv) ≫ ((α_ P P P).hom ≫ P ◁ u.hom) ≫ (e.hom ⊗ₘ e.hom) =
      (α_ (𝟙_ A) (𝟙_ A) (𝟙_ A)).hom ≫ 𝟙_ A ◁ ((e.inv ⊗ₘ e.inv) ≫ u.hom ≫ e.hom) := by
    rw [Category.assoc, associator_naturality_assoc]
    rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      Category.id_comp, e.inv_hom_id]
  simp only [Linear.smul_comp, Linear.comp_smul, l, r, hs', MonoidalLinear.smul_whiskerRight,
    MonoidalLinear.whiskerLeft_smul, smul_smul] at h'
  have t : (α_ (𝟙_ A) (𝟙_ A) (𝟙_ A)).hom ≫ 𝟙_ A ◁ (λ_ (𝟙_ A)).hom =
      (λ_ (𝟙_ A)).hom ▷ 𝟙_ A := by
    rw [MonoidalCategory.triangle, unitors_equal]
  rw [t] at h'
  have h'' := congrArg (fun f => (ρ_ (𝟙_ A ⊗ 𝟙_ A)).inv ≫ f ≫ (ρ_ (𝟙_ A)).hom) h'
  simp only [Linear.smul_comp, Linear.comp_smul] at h''
  have h3 : algebraMap k (End (𝟙_ A)) (c * s) = algebraMap k (End (𝟙_ A)) s := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, End.one_def,
      ← cancel_epi (λ_ (𝟙_ A)).hom, Linear.comp_smul, Linear.comp_smul, Category.comp_id]
    simpa using h''
  have hs0 : s ≠ 0 := fun h0 => by
    rw [h0, zero_smul] at hs'
    have : IsIso ((e.inv ⊗ₘ e.inv) ≫ u.hom ≫ e.hom) := inferInstance
    rw [hs'] at this
    have h1 : 𝟙 (𝟙_ A) = 0 := by
      rw [← cancel_epi (0 : 𝟙_ A ⊗ 𝟙_ A ⟶ 𝟙_ A)]
      simp
    exact one_ne_zero (hend.1 (a₁ := 1) (a₂ := 0) (by rw [map_one, map_zero, End.one_def, h1]))
  exact mul_right_cancel₀ hs0 ((hend.1 h3).trans (one_mul s).symm)

/-- The extension of vector spaces by themselves is its own twist by no scalar but `1`. -/
theorem twistEquiv_vect_eq_one (c : ℂˣ)
    (h : Nonempty (LiftedExtension.TwistEquiv (fun _ _ _ => c) vectLifted vectLifted)) : c = 1 := by
  obtain ⟨T⟩ := h
  let F : FGModuleCat.{0} ℂ ⥤ FGModuleCat.{0} ℂ := T.functor
  let I : FGModuleCat.{0} ℂ := 𝟙_ (FGModuleCat.{0} ℂ)
  let t : ∀ X Y : FGModuleCat.{0} ℂ, F.obj X ⊗ F.obj Y ≅ F.obj (X ⊗ Y) := T.tensorIso
  have := T.isLinearEquivalence.1.1
  have := T.isLinearEquivalence.1.2
  have hFl : ∀ {X Y : FGModuleCat.{0} ℂ} (f : X ⟶ Y) (a : ℂ), F.map (a • f) = a • F.map f :=
    fun f a => CategoryTheory.Functor.map_smul (F := T.functor) a f
  have hassoc : (t I I).hom ▷ F.obj I ≫ (t (I ⊗ I) I).hom ≫ F.map ((c : ℂ) • (α_ I I I).hom) =
      (α_ (F.obj I) (F.obj I) (F.obj I)).hom ≫ F.obj I ◁ (t I I).hom ≫ (t I (I ⊗ I)).hom :=
    T.tensorIso_assoc (g := 1) (h := 1) (l := 1) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
  have n₁ : (t (I ⊗ I) I).hom ≫ F.map ((λ_ I).hom ▷ I) =
      F.map (λ_ I).hom ▷ F.obj I ≫ (t I I).hom := by
    have : (F.map (λ_ I).hom ⊗ₘ F.map (𝟙 I)) ≫ (t I I).hom =
        (t (I ⊗ I) I).hom ≫ F.map ((λ_ I).hom ⊗ₘ 𝟙 I) := T.tensorIso_naturality _ _
    rw [CategoryTheory.Functor.map_id, tensorHom_id, tensorHom_id] at this
    exact this.symm
  have n₂ : (t I (I ⊗ I)).hom ≫ F.map (I ◁ (λ_ I).hom) =
      F.obj I ◁ F.map (λ_ I).hom ≫ (t I I).hom := by
    have : (F.map (𝟙 I) ⊗ₘ F.map (λ_ I).hom) ≫ (t I I).hom =
        (t I (I ⊗ I)).hom ≫ F.map (𝟙 I ⊗ₘ (λ_ I).hom) := T.tensorIso_naturality _ _
    rw [CategoryTheory.Functor.map_id, id_tensorHom, id_tensorHom] at this
    exact this.symm
  have key : (c : ℂ) • ((t I I ≪≫ F.mapIso (λ_ I)).hom ▷ F.obj I) =
      (α_ _ _ _).hom ≫ F.obj I ◁ (t I I ≪≫ F.mapIso (λ_ I)).hom := by
    have e := congrArg (· ≫ F.map (I ◁ (λ_ I).hom)) hassoc
    have t' : (α_ I I I).hom ≫ I ◁ (λ_ I).hom = (λ_ I).hom ▷ I := by
      rw [MonoidalCategory.triangle, unitors_equal]
    simp only [Category.assoc, n₂, ← Functor.map_comp, Linear.smul_comp, t', hFl,
      Linear.comp_smul, n₁] at e
    rw [← cancel_mono (t I I).hom, Linear.smul_comp]
    simpa [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp] using e
  exact Units.ext (scalar_eq_one (fgModuleCat_isFusion (k := ℂ)).unit_end
    (T.inclIso.app (𝟙_ (FinTensorCat.vect ℂ).carrier)) (t I I ≪≫ F.mapIso (λ_ I)) (c : ℂ) key)

end Example

section FiniteGroup

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : FinTensorCat.{w, w, w + 1} k}
  [BraidedCategory C.carrier] [IsFusion k C.carrier] (hC : HasTrivialMugerCenter C.carrier)
  (G : Type (max w t)) [Group G] [Finite G]

include hC in
/-- **Real example.**  Every finite group has an extension with the trivial lift. -/
theorem nonempty_trivialLift :
    Nonempty (LiftedExtension (LiftRealisationSanity.trivialLift k C G)) := by
  obtain ⟨x, hx, hE⟩ := exists_fourthObstruction_liftedExtension_iff.{w, t}
    (LiftRealisationSanity.trivialLift k C G) hC
  exact hE.2 ((hx 0).1
    (LiftRealisationSanity.isFourthObstruction_trivial k C G ⟨inferInstance, hC⟩)).symm

variable {G} {L : MonoidalFunctor (Discrete G) (BraidedAutGroupoid k C.carrier)}

include hC in
/-- A lift has an extension exactly when its fourth obstruction vanishes. -/
theorem nonempty_iff_obstruction_eq_zero
    {x : groupCohomology (trivialUnitsModule.{w, t} k G) 4} (hx : IsFourthObstruction L x) :
    Nonempty (LiftedExtension L) ↔ x = 0 := by
  obtain ⟨y, hy, hE⟩ := exists_fourthObstruction_liftedExtension_iff.{w, t} L hC
  exact (hy x).1 hx ▸ hE

omit [CharZero k] [IsFusion k C.carrier] [Finite G] in
/-- Every class twists an extension to some extension with the same lift. -/
theorem exists_twist (x : groupCohomology (trivialUnitsModule.{w, t} k G) 3)
    (E : LiftedExtension L) : ∃ E', LiftedExtension.IsTwist.{w, w, w + 1, t} x E E' :=
  FurtherTheory.CrossedTwist.exists_isTwist x E

omit [CharZero k] [IsFusion k C.carrier] [Finite G] in
/-- Twists add. -/
theorem isTwist_add {x y : groupCohomology (trivialUnitsModule.{w, t} k G) 3}
    {E E' E'' : LiftedExtension L} (h : LiftedExtension.IsTwist.{w, w, w + 1, t} x E E')
    (h' : LiftedExtension.IsTwist.{w, w, w + 1, t} y E' E'') :
    LiftedExtension.IsTwist.{w, w, w + 1, t} (x + y) E E'' :=
  FurtherTheory.CrossedTwist.isTwist_add h h'

omit [CharZero k] [IsFusion k C.carrier] [Finite G] in
/-- A twist is one up to equivalence on either side. -/
theorem isTwist_congr {x : groupCohomology (trivialUnitsModule.{w, t} k G) 3}
    {E₁ E₂ E₁' E₂' : LiftedExtension L} (h₁ : E₁.IsEquivalent E₁') (h₂ : E₂.IsEquivalent E₂')
    (h : LiftedExtension.IsTwist.{w, w, w + 1, t} x E₁ E₂) :
    LiftedExtension.IsTwist.{w, w, w + 1, t} x E₁' E₂' := by
  simpa using FurtherTheory.CrossedTwist.isTwist_add
    (FurtherTheory.CrossedTwist.isTwist_add (isTwist_zero h₁.symm) h) (isTwist_zero h₂)

omit [CharZero k] [IsFusion k C.carrier] [Finite G] in
/-- Scaling the tensor structure of the identity by `ψ` makes an extension its own twist by the
coboundary of `ψ`, with the scalars of the translations that this forces. -/
theorem nonempty_twistEquiv_self_coboundary (E : LiftedExtension L) {ω : G → G → G → kˣ}
    (hω : IsUnitalCocycle ω) (ψ : G → G → kˣ) (hl : ∀ g, ψ 1 g = 1) (hr : ∀ g, ψ g 1 = 1)
    (h : ∀ g h l, ω g h l * (ψ g h * ψ (g * h) l) = ψ h l * ψ g (h * l)) :
    Nonempty (LiftedExtension.TwistEquiv ω E E) :=
  FurtherTheory.CrossedTwist.exists_twistEquiv_coboundary E hω ψ hl hr h

include hC in
/-- A twist of an extension that is equivalent to it is the twist by zero. -/
theorem twist_eq_zero_of_isEquivalent (x : groupCohomology (trivialUnitsModule.{w, t} k G) 3)
    {E E' : LiftedExtension L} (h : LiftedExtension.IsTwist.{w, w, w + 1, t} x E E')
    (h' : E.IsEquivalent E') : x = 0 := by
  obtain ⟨T, hT⟩ := FurtherTheory.CrossedTwist.exists_addTorsor_isTwist hC ⟨E⟩
  have h₁ := (hT x E E').2 h
  have h₂ := (hT 0 E E').2 (isTwist_zero h')
  exact vadd_right_cancel _ (h₁.trans h₂.symm)

end FiniteGroup

/-- **A twist that moves an extension.**  An extension of the lines of `ℤ/3` by `ℤ/2` with the
trivial lift is not its twist by a non-zero class. -/
theorem exists_not_isTwist :
    ∃ (C : FinTensorCat.{0, 0, 1} ℂ) (_ : BraidedCategory C.carrier) (G : Type) (_ : Group G)
      (L : MonoidalFunctor (Discrete G) (BraidedAutGroupoid ℂ C.carrier))
      (E : LiftedExtension L) (x : groupCohomology (trivialUnitsModule.{0, 0} ℂ G) 3),
      ¬ LiftedExtension.IsTwist.{0, 0, 1, 0} x E E := by
  let _ := InversionExample.linesBraided
  have _ := InversionExample.lines_isFusion
  have hC := InversionExample.lines_hasTrivialMugerCenter
  obtain ⟨x, hx⟩ := exists_class_three_ne_zero
  obtain ⟨E⟩ := nonempty_trivialLift.{0, 0} hC SignGroup
  exact ⟨InversionExample.lines, inferInstance, SignGroup, inferInstance, _, E, x,
    fun h => hx (twist_eq_zero_of_isEquivalent.{0, 0} hC x h (isEquivalent_refl E))⟩

section Scalars

open BraidedGCrossed

variable {k : Type w} [Field k] {G : Type t} [Group G]

/-- A constant multiplies both structures of the translations by itself, and `1` is the only one by
which an extension can be twisted. -/
theorem translationScalars_const (c : kˣ) :
    (∀ g h l : G, translationTensorScalar (fun _ _ _ => c) g h l = c ∧
      translationCompScalar (fun _ _ _ => c) g h l = c) ∧
    ∀ [IsAlgClosed k] {C : FinTensorCat.{w, v, u} k} [BraidedCategory C.carrier]
      {L : MonoidalFunctor (Discrete G) (BraidedAutGroupoid k C.carrier)}
      {E E' : LiftedExtension L}, LiftedExtension.TwistEquiv (fun _ _ _ => c) E E' → c = 1 :=
  ⟨by simp [translationTensorScalar, translationCompScalar], fun T => by
    simpa using T.isMulCocycle₃B 1 1 1 1⟩

/-- For the coboundary of `ψ` the scalar of the tensor structures is the coboundary, along
conjugation by `g`, of `h ↦ ψ(g, h) / ψ(ghg⁻¹, g)`, times `ψ(h, l) / ψ(ghg⁻¹, glg⁻¹)`. -/
theorem translationTensorScalar_coboundary (ψ : G → G → kˣ) (g h l : G) :
    translationTensorScalar
        (fun a b c => ψ b c * ψ a (b * c) / (ψ (a * b) c * ψ a b)) g h l =
      ψ h l / ψ (g * h * g⁻¹) (g * l * g⁻¹) *
        (ψ g (h * l) / ψ (g * (h * l) * g⁻¹) g) *
          (ψ (g * h * g⁻¹) g / ψ g h * (ψ (g * l * g⁻¹) g / ψ g l)) := by
  simp only [translationTensorScalar, inv_mul_cancel_right,
    show g * h * g⁻¹ * (g * l * g⁻¹) = g * (h * l) * g⁻¹ by group]
  refine Additive.ofMul.injective ?_
  simp only [ofMul_mul, ofMul_inv, ofMul_div]
  abel

/-- The alternating sum of a three-cochain that vanishes on cocycles. -/
private def defect (ω : G → G → G → kˣ) (p q r s : G) : Additive kˣ :=
  Additive.ofMul (ω (p * q) r s) + Additive.ofMul (ω p q (r * s)) -
    (Additive.ofMul (ω p q r) + Additive.ofMul (ω p (q * r) s) + Additive.ofMul (ω q r s))

private theorem defect_eq_zero {ω : G → G → G → kˣ}
    (hω : ∀ a b c d, ω (a * b) c d * ω a b (c * d) = ω a b c * ω a (b * c) d * ω b c d)
    (p q r s : G) : defect ω p q r s = 0 :=
  sub_eq_zero.2 (congrArg Additive.ofMul (hω p q r s))

private theorem conj_mul_conj (g a b : G) :
    g * a * g⁻¹ * (g * b * g⁻¹) = g * (a * b) * g⁻¹ := by group

/-- Twisted associativity of the translations: for a cocycle, the scalars of the tensor structures
turn it into its conjugate. -/
theorem translationTensorScalar_cocycle {ω : G → G → G → kˣ}
    (hω : ∀ a b c d, ω (a * b) c d * ω a b (c * d) = ω a b c * ω a (b * c) d * ω b c d)
    (g h l m : G) :
    translationTensorScalar ω g h l * translationTensorScalar ω g (h * l) m * ω h l m =
      ω (g * h * g⁻¹) (g * l * g⁻¹) (g * m * g⁻¹) *
        (translationTensorScalar ω g l m * translationTensorScalar ω g h (l * m)) := by
  let a := g * h * g⁻¹
  let b := g * l * g⁻¹
  let c := g * m * g⁻¹
  refine Additive.ofMul.injective (sub_eq_zero.1 ?_)
  calc _ = -defect ω g h l m + defect ω a g l m - defect ω a b g m + defect ω a b c g := by
        simp only [translationTensorScalar, defect, a, b, c, ofMul_mul, ofMul_inv,
          inv_mul_cancel_right, conj_mul_conj]
        abel
    _ = 0 := by simp [defect_eq_zero hω]

/-- The scalars of the composition isomorphisms correct the tensor structures of two translations
to that of their product. -/
theorem translationCompScalar_cocycle {ω : G → G → G → kˣ}
    (hω : ∀ a b c d, ω (a * b) c d * ω a b (c * d) = ω a b c * ω a (b * c) d * ω b c d)
    (g h a b : G) :
    translationTensorScalar ω g (h * a * h⁻¹) (h * b * h⁻¹) * translationTensorScalar ω h a b *
        (translationCompScalar ω g h a * translationCompScalar ω g h b) =
      translationTensorScalar ω (g * h) a b * translationCompScalar ω g h (a * b) := by
  let u := h * a * h⁻¹
  let v := h * b * h⁻¹
  let U := g * u * g⁻¹
  let V := g * v * g⁻¹
  have e : ∀ x : G, g * h * x * (g * h)⁻¹ = g * (h * x * h⁻¹) * g⁻¹ := fun x => by group
  refine Additive.ofMul.injective (sub_eq_zero.1 ?_)
  calc _ = -defect ω g h a b + defect ω g u h b - defect ω g u v h - defect ω U g h b +
        defect ω U g v h - defect ω U V g h := by
        simp only [translationTensorScalar, translationCompScalar, defect, u, v, U, V, ofMul_mul,
          ofMul_inv, inv_mul_cancel_right, conj_mul_conj, e]
        abel
    _ = 0 := by simp [defect_eq_zero hω]

/-- The scalars of the composition isomorphisms are associative. -/
theorem translationCompScalar_assoc {ω : G → G → G → kˣ}
    (hω : ∀ a b c d, ω (a * b) c d * ω a b (c * d) = ω a b c * ω a (b * c) d * ω b c d)
    (g h l x : G) :
    translationCompScalar ω g h (l * x * l⁻¹) * translationCompScalar ω (g * h) l x =
      translationCompScalar ω h l x * translationCompScalar ω g (h * l) x := by
  let p := l * x * l⁻¹
  let q := h * p * h⁻¹
  let P := g * q * g⁻¹
  have e : ∀ y : G, g * h * y * (g * h)⁻¹ = g * (h * y * h⁻¹) * g⁻¹ := fun y => by group
  have e' : h * l * x * (h * l)⁻¹ = h * (l * x * l⁻¹) * h⁻¹ := by group
  refine Additive.ofMul.injective (sub_eq_zero.1 ?_)
  calc _ = -defect ω P g h l + defect ω g q h l - defect ω g h p l + defect ω g h l x := by
        simp only [translationCompScalar, defect, p, q, P, ofMul_mul, ofMul_inv,
          inv_mul_cancel_right, e, e']
        abel
    _ = 0 := by simp [defect_eq_zero hω]

/-- **The direction of the scalars.** In an extension, the tensor structures of a translation
times `translationTensorScalar ω` are coherent for the associativity constraint times `ω`. -/
theorem translation_twisted_coherent {C : FinTensorCat.{w, v, u} k} [BraidedCategory C.carrier]
    {L : MonoidalFunctor (Discrete G) (BraidedAutGroupoid k C.carrier)} (E : LiftedExtension L)
    {ω : G → G → G → kˣ}
    (hω : ∀ a b c d, ω (a * b) c d * ω a b (c * d) = ω a b c * ω a (b * c) d * ω b c d)
    (g h l m : G) (X Y Z : E.extension.total.carrier) :
    let T := E.extension.total.crossed.action.F g
    ((translationTensorScalar ω g h l : k) • μ T X Y) ▷ T.obj Z ≫
        ((translationTensorScalar ω g (h * l) m : k) • μ T (X ⊗ Y) Z) ≫
          T.map ((ω h l m : k) • (α_ X Y Z).hom) =
      ((ω (g * h * g⁻¹) (g * l * g⁻¹) (g * m * g⁻¹) : k) •
          (α_ (T.obj X) (T.obj Y) (T.obj Z)).hom) ≫
        T.obj X ◁ ((translationTensorScalar ω g l m : k) • μ T Y Z) ≫
          ((translationTensorScalar ω g h (l * m) : k) • μ T X (Y ⊗ Z)) := by
  intro T
  have := E.extension.total.isFusion
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := E.extension.total.carrier)
  have := IsMultitensor.monoidalLinear (k := k) (C := E.extension.total.carrier)
  have hT : T.map ((ω h l m : k) • (α_ X Y Z).hom) = (ω h l m : k) • T.map (α_ X Y Z).hom :=
    E.extension.total.crossed.map_smul g _ _
  simp only [hT, MonoidalLinear.smul_whiskerRight,
    MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, smul_smul]
  rw [Functor.LaxMonoidal.associativity T X Y Z]
  congr 1
  have e := congrArg Units.val (translationTensorScalar_cocycle hω g h l m)
  simp only [Units.val_mul] at e
  linear_combination e

/-- For the coboundary of `ψ` the scalar of the compositions is the coboundary, along the action,
of the gauge `(g, l) ↦ ψ(g, l) / ψ(glg⁻¹, g)`. -/
theorem translationCompScalar_coboundary (ψ : G → G → kˣ) (g h l : G) :
    translationCompScalar
        (fun a b c => ψ b c * ψ a (b * c) / (ψ (a * b) c * ψ a b)) g h l =
      ψ h l / ψ (h * l * h⁻¹) h *
        (ψ g (h * l * h⁻¹) / ψ (g * (h * l * h⁻¹) * g⁻¹) g) /
          (ψ (g * h) l / ψ (g * (h * l * h⁻¹) * g⁻¹) (g * h)) := by
  simp only [translationCompScalar, inv_mul_cancel_right]
  refine Additive.ofMul.injective ?_
  simp only [ofMul_mul, ofMul_inv, ofMul_div]
  abel

/-- **Value.** For the cocycle `ω(a, b, c) = ξ ^ (n a ⌊(b + c) / n⌋)` of `ℤ/n` both scalars are
the carries: the translation by `c` at degrees `a`, `b` and the composition of those by `a` and
`b` at degree `c` are changed by `ω(c, a, b)`. -/
theorem translationScalars_cyclic {n : ℕ} [NeZero n] (ξ : kˣ)
    (a b c : Multiplicative (ZMod n)) :
    translationTensorScalar (groupCohomology.cyclicAssoc ξ) c a b =
        ξ ^ (n * (c.toAdd.val * ((a.toAdd.val + b.toAdd.val) / n))) ∧
      translationCompScalar (groupCohomology.cyclicAssoc ξ) a b c =
        ξ ^ (n * (c.toAdd.val * ((a.toAdd.val + b.toAdd.val) / n))) := by
  have hconj : ∀ x y : Multiplicative (ZMod n), x * y * x⁻¹ = y := mul_inv_cancel_comm
  have hs : ∀ x y z : Multiplicative (ZMod n),
      groupCohomology.cyclicAssoc ξ x y z = groupCohomology.cyclicAssoc ξ x z y := fun x y z => by
    rw [groupCohomology.cyclicAssoc, groupCohomology.cyclicAssoc, Nat.add_comm]
  constructor
  · simp only [translationTensorScalar, hconj, hs a c b, mul_inv_cancel_right]
    rfl
  · simp only [translationCompScalar, hconj, hs a c b, mul_inv_cancel_comm]
    rfl

end Scalars

section Hexagons

open BraidedGCrossed

variable {k : Type w} [Field k] {G : Type t} [Group G] {D : Type u} [Category.{v} D]
  [Preadditive D] [Linear k D] [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D]

/-- **The direction of the tensor scalar.** With the braiding kept, the associativity constraint
multiplied by `ω` and the tensor structure of the translation multiplied by
`translationTensorScalar ω`, the first hexagon commutes. -/
theorem hexagon_forward_twisted (S : BraidedGCrossed k G D) (ω : G → G → G → kˣ) {g h l : G}
    {X Y Z : D} (hX : S.grading.component g X) :
    ((ω g h l : k) • (α_ X Y Z).hom) ≫ (S.braiding g X hX (Y ⊗ Z)).hom ≫
        ((((translationTensorScalar ω g h l)⁻¹ : kˣ) : k) • δ (S.action.F g) Y Z ▷ X) ≫
          ((ω (g * h * g⁻¹) (g * l * g⁻¹) g : k) •
            (α_ ((S.action.F g).obj Y) ((S.action.F g).obj Z) X).hom) =
      (S.braiding g X hX Y).hom ▷ Z ≫
        ((ω (g * h * g⁻¹) g l : k) • (α_ ((S.action.F g).obj Y) X Z).hom) ≫
          (S.action.F g).obj Y ◁ (S.braiding g X hX Z).hom :=
  S.hexagon_forward_twisted ω hX

/-- **The direction of the composition scalar.** With the inverse of the composition of the
translations multiplied by `translationCompScalar ω` the second hexagon commutes. -/
theorem hexagon_reverse_twisted (S : BraidedGCrossed k G D) (ω : G → G → G → kˣ) {g h l : G}
    {X Y Z : D} (hX : S.grading.component g X) (hY : S.grading.component h Y) :
    ((((ω g h l)⁻¹ : kˣ) : k) • (α_ X Y Z).inv) ≫
        (S.braiding (g * h) (X ⊗ Y) (S.grading.tensor_mem hX hY) Z).hom ≫
        ((translationCompScalar ω g h l : k) • (S.action.γ g h).inv.app Z) ▷ (X ⊗ Y) ≫
        ((((ω (g * (h * l * h⁻¹) * g⁻¹) g h)⁻¹ : kˣ) : k) •
          (α_ ((S.action.F g).obj ((S.action.F h).obj Z)) X Y).inv) =
      X ◁ (S.braiding h Y hY Z).hom ≫
        ((((ω g (h * l * h⁻¹) h)⁻¹ : kˣ) : k) • (α_ X ((S.action.F h).obj Z) Y).inv) ≫
        (S.braiding g X hX ((S.action.F h).obj Z)).hom ▷ Y :=
  S.hexagon_reverse_twisted ω hX hY

end Hexagons

section Lifts

open InversionExample

attribute [local instance] InversionExample.linesBraided InversionExample.lines_isFusion
  InversionExample.lines_isSemisimple

/-- **An extension whose lift is not trivial.** -/
theorem exists_nontrivial_lift :
    ∃ (L : MonoidalFunctor (Discrete Two) (BraidedAutGroupoid ℂ lines.carrier))
      (E : LiftedExtension L),
      IsEmpty ((E.extension.total.crossed.action.F Two.gen).obj
        (E.incl.obj (VecG.single ℂ lineCocycle (Multiplicative.ofAdd 1))) ≅
          E.incl.obj (VecG.single ℂ lineCocycle (Multiplicative.ofAdd 1))) :=
  exists_liftedExtension_inversion

/-- An extension whose translations fix the lines does not carry a lift that moves one. -/
theorem fixing_extension_fails
    (L : MonoidalFunctor (Discrete Two) (BraidedAutGroupoid ℂ lines.carrier))
    (hL : IsEmpty ((autFunctor L Two.gen).obj
      (VecG.single ℂ lineCocycle (Multiplicative.ofAdd 1)) ≅
        VecG.single ℂ lineCocycle (Multiplicative.ofAdd 1)))
    (X : BraidedGCrossedExtension ℂ Two lines.carrier)
    (hX : ∀ b : lines.carrier, Nonempty ((X.total.crossed.action.F Two.gen).obj
      (X.emb.obj b).obj ≅ (X.emb.obj b).obj)) :
    IsEmpty { E : LiftedExtension L // E.extension = X } :=
  isEmpty_liftedExtension_of_fixes L hL X hX

end Lifts

section Direction

open OrderThreeExample

attribute [local instance] OrderThreeExample.linesBraided OrderThreeExample.lines_isFusion
  OrderThreeExample.lines_isSemisimple

/-- **The direction of the lift.** For a lift of a symmetry of order three some extension has
`T_g` different from the lift at `g⁻¹`. -/
theorem exists_translate_ne_inv :
    ∃ (L : MonoidalFunctor (Discrete Three) (BraidedAutGroupoid ℂ lines.carrier))
      (E : LiftedExtension L),
      IsEmpty ((E.extension.total.crossed.action.F Three.gen).obj
        (E.incl.obj (VecG.single ℂ lineCocycle (Multiplicative.ofAdd (1, 0)))) ≅
          E.incl.obj ((autFunctor L Three.gen⁻¹).obj
            (VecG.single ℂ lineCocycle (Multiplicative.ofAdd (1, 0))))) :=
  OrderThreeExample.exists_translate_ne_inv

end Direction

section Properties

variable {k : Type w} [Field k] [IsAlgClosed k] {C : FinTensorCat.{w, w, w + 1} k}
  [BraidedCategory C.carrier] {G : Type t} [Group G]
  {L : MonoidalFunctor (Discrete G) (BraidedAutGroupoid k C.carrier)}
  {E E' : LiftedExtension L} {ω : G → G → G → kˣ}

/-- Twisting by a coboundary gives an equivalent extension. -/
theorem isEquivalent_of_coboundary (ψ : G → G → kˣ) (hl : ∀ g, ψ 1 g = 1) (hr : ∀ g, ψ g 1 = 1)
    (hψ : ∀ g h l, ω g h l * (ψ h l * ψ g (h * l)) = ψ g h * ψ (g * h) l)
    (T : LiftedExtension.TwistEquiv ω E E') : E.IsEquivalent E' :=
  FurtherTheory.CrossedTwist.isEquivalent_of_twistEquiv_coboundary ψ hl hr hψ T

omit [IsAlgClosed k] in
/-- A different extension can be equivalent. -/
theorem exists_isEquivalent_ne (E : LiftedExtension L) {X Y : C.carrier} (hXY : X ≠ Y)
    (f : X ⟶ Y) (hf : f ≠ 0) {c : kˣ} (hc : c ≠ 1) :
    ∃ E' : LiftedExtension L, E' ≠ E ∧ E.IsEquivalent E' :=
  E.exists_isEquivalent_ne hXY f hf hc

end Properties

/-- **The identification of the lift counts.**  Two extensions with a lift can share their
extension, differ in the identification of the lift and be inequivalent. -/
theorem exists_not_isEquivalent_of_extension_eq :
    ∃ (C : FinTensorCat.{0, 0, 1} ℂ) (_ : BraidedCategory C.carrier) (G : Type) (_ : Group G)
      (L : MonoidalFunctor (Discrete G) (BraidedAutGroupoid ℂ C.carrier))
      (E E' : LiftedExtension L), E.extension = E'.extension ∧ ¬ E.IsEquivalent E' :=
  SemionLift.exists_not_isEquivalent_of_extension_eq

section Gauge

attribute [local instance] VecG.pointBraided

/-- **Bicharacters are gauge redundancy.** The lines of a finite abelian group with the braidings
of two bicharacters, graded by the group with trivial action, are equivalent extensions of vector
spaces with the trivial lift. -/
theorem bicharacterExtension_isEquivalent {A : Type} [CommGroup A] [Finite A]
    (c d : A →* A →* ℂˣ) :
    (VecG.bicharacterExtension c).IsEquivalent (VecG.bicharacterExtension d) :=
  VecG.bicharacterExtension_isEquivalent c d

end Gauge

/-- An extension with a lift has `|G|` times the dimension of `C`. -/
theorem card_mul_FPdimCat {k : Type w} [Field k] [IsAlgClosed k] {C : FinTensorCat.{w, v, u} k}
    [BraidedCategory C.carrier] [IsFusion k C.carrier] {G : Type} [Group G]
    {L : MonoidalFunctor (Discrete G) (BraidedAutGroupoid k C.carrier)} (E : LiftedExtension L) :
    (Nat.card G : ℝ) * FPdimCat k C.carrier = FPdimCat k E.extension.total.carrier :=
  E.extension.card_mul_FPdimCat

section CocycleForced

/-- **Only cocycles twist.** A twisted equivalence by a function of three degrees makes the
function a 3-cocycle, so twisted equivalences are equivalences from extensions twisted by
cocycles. -/
theorem isMulCocycle₃B_of_twistEquiv {k : Type w} [Field k] [IsAlgClosed k]
    {C : FinTensorCat.{w, v, u} k} [BraidedCategory C.carrier] {G : Type t} [Group G]
    {L : MonoidalFunctor (Discrete G) (BraidedAutGroupoid k C.carrier)}
    {E E' : LiftedExtension L} {ω : G → G → G → kˣ} (T : LiftedExtension.TwistEquiv ω E E') :
    groupCohomology.IsMulCocycle₃B ω :=
  T.isMulCocycle₃B

end CocycleForced

section TwoSymmetryProtected

open groupCohomology trivialUnitsModule

attribute [local instance] VecG.pointBraided

/-- The standard cocycle `(a, b, c) ↦ (-1)^(a b c)` of `ℤ/2`. -/
abbrev signThree (g h l : SignGroup) : ℂˣ :=
  zmodTwoSign (g.toAdd * h.toAdd * l.toAdd)

/-- **Two different extensions of vector spaces by `ℤ/2`.**  The lines of `ℤ/2` and their twist by
`(-1)^(a b c)` have the same, trivial, lift and are not equivalent; the twist changes both
structures of the translation of the line of degree one by the sign. -/
theorem exists_sign_twist_not_isEquivalent :
    (∃ E' : LiftedExtension
        (MonoidalFunctor.trivial (Discrete SignGroup) (BraidedAutGroupoid ℂ VecG.pointCat.carrier)),
      Nonempty (LiftedExtension.TwistEquiv signThree (VecG.bicharacterExtension 1) E') ∧
        ¬ (VecG.bicharacterExtension (1 : SignGroup →* SignGroup →* ℂˣ)).IsEquivalent E') ∧
    (let g : SignGroup := Multiplicative.ofAdd 1
     BraidedGCrossed.translationTensorScalar signThree g g g = -1 ∧
       BraidedGCrossed.translationCompScalar signThree g g g = -1) := by
  classical
  have : IsFusion ℂ VecG.pointCat.carrier := VecG.isFusion
  have hC : HasTrivialMugerCenter VecG.pointCat.carrier :=
    VecG.hasTrivialMugerCenter fun _ _ => Subsingleton.elim _ _
  have hω : IsMulCocycle₃B signThree := fun a b c d => by
    simp only [signThree, ← zmodTwoSign_add, toAdd_mul]
    congr 1
    generalize a.toAdd = a, b.toAdd = b, c.toAdd = c, d.toAdd = d
    revert a b c d
    decide
  have hu : IsUnitalCocycle signThree :=
    ⟨hω, fun g h => by simp [signThree, zmodTwoSign], fun g h => by simp [signThree, zmodTwoSign],
      fun g h => by simp [signThree, zmodTwoSign]⟩
  have hg : zmodTwoSign (1 * 1 * 1) = (-1 : ℂˣ) := (congrArg zmodTwoSign (by decide)).trans
    zmodTwoSign_one
  refine ⟨?_, ?_⟩
  · let E₀ := VecG.bicharacterExtension (1 : SignGroup →* SignGroup →* ℂˣ)
    obtain ⟨E', hE'⟩ := E₀.exists_twistEquiv_of_unital hu
    obtain ⟨z, hz⟩ := exists_cocycleValue_eq.{0, 0} hω
    refine ⟨E', hE', fun h => ?_⟩
    have hx : π (trivialUnitsModule.{0, 0} ℂ SignGroup) 3 z = 0 :=
      twist_eq_zero_of_isEquivalent.{0, 0} hC _
        ((FurtherTheory.CrossedTwist.isTwist_iff _ _ _).2 ⟨z, rfl, hz ▸ hu, hz ▸ hE'⟩) h
    obtain ⟨ψ, hψ⟩ := (π_eq_iff 0 z).1 ((map_zero _).trans hx.symm)
    let e : SignGroup := 1
    let g : SignGroup := Multiplicative.ofAdd 1
    have h₁ := hψ g g g
    have h₂ := hψ g e g
    rw [cocycleValue_zero, hz, one_mul] at h₁ h₂
    have e₁ : g * g = e := by decide
    have v₂ : signThree g e g = 1 := if_pos (by decide)
    rw [show signThree g g g = -1 from hg, e₁] at h₁
    rw [v₂, mul_one g, one_mul g] at h₂
    refine absurd (congrArg Units.val (show (-1 : ℂˣ) = 1 from ?_)) (by norm_num)
    calc (-1 : ℂˣ) = ψ g g * ψ e g * (ψ g g * ψ g e)⁻¹ * 1 := by rw [mul_one]; exact h₁
      _ = ψ g g * ψ e g * (ψ g g * ψ g e)⁻¹ *
          (ψ g e * ψ g g * (ψ e g * ψ g g)⁻¹) := by rw [← h₂]
      _ = 1 := by
        apply Additive.ofMul.injective
        simp only [ofMul_mul, ofMul_inv, ofMul_one]
        abel
  · simp [BraidedGCrossed.translationTensorScalar, BraidedGCrossed.translationCompScalar,
      signThree, zmodTwoSign_one]

end TwoSymmetryProtected

section Twisted

open FurtherTheory.CrossedTwist BraidedGCrossed groupCohomology

variable {k : Type w} [Field k] {C : FinTensorCat.{w, v, u} k} [BraidedCategory C.carrier]
  {G : Type t} [Group G] {L : MonoidalFunctor (Discrete G) (BraidedAutGroupoid k C.carrier)}
  (E : LiftedExtension L) {ω : G → G → G → kˣ} (hω : IsNormalizedMulCocycle₃ ω)
  {g h l : G} {X Y Z : E.extension.total.carrier}

/-- The twist multiplies the associativity constraint by the cocycle. -/
theorem cocycleTwist_associator (hX : E.extension.total.crossed.grading.component g X)
    (hY : E.extension.total.crossed.grading.component h Y)
    (hZ : E.extension.total.crossed.grading.component l Z) :
    @Eq ((X ⊗ Y) ⊗ Z ⟶ X ⊗ (Y ⊗ Z))
      (MonoidalCategoryStruct.associator (C := (E.cocycleTwist ω hω).extension.total.carrier)
        X Y Z).hom
      ((ω g h l : k) • (α_ X Y Z).hom) :=
  associator_cocycleTwist E hω hX hY hZ

/-- The twist of an extension, whatever its lift, multiplies the associativity constraint by the
cocycle. -/
theorem extension_cocycleTwist_associator (F : BraidedGCrossedExtension k G C.carrier)
    (hω : IsNormalizedMulCocycle₃ ω) {X Y Z : F.total.carrier}
    (hX : F.total.crossed.grading.component g X) (hY : F.total.crossed.grading.component h Y)
    (hZ : F.total.crossed.grading.component l Z) :
    @Eq ((X ⊗ Y) ⊗ Z ⟶ X ⊗ (Y ⊗ Z))
      (MonoidalCategoryStruct.associator (C := (F.cocycleTwist ω hω).total.carrier) X Y Z).hom
      ((ω g h l : k) • (α_ X Y Z).hom) := by
  classical
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := F.total.carrier)
  have := IsMultitensor.monoidalLinear (k := k) (C := F.total.carrier)
  exact Grading.twistAssociator_hom_of_mem F.total.crossed.grading ω hX hY hZ

/-- The twist of an extension with a lift has the twisted extension beneath it. -/
theorem cocycleTwist_extension :
    (E.cocycleTwist ω hω).extension = E.extension.cocycleTwist ω hω :=
  rfl

/-- The twist keeps the crossed braiding. -/
theorem cocycleTwist_braiding (hX : E.extension.total.crossed.grading.component g X) :
    ((E.cocycleTwist ω hω).extension.total.crossed.braiding g X hX Y).hom =
      (E.extension.total.crossed.braiding g X hX Y).hom :=
  braiding_cocycleTwist E hω hX

/-- The twist multiplies the tensor structures of the translations by their scalar. -/
theorem cocycleTwist_tensor (a : G) (hY : E.extension.total.crossed.grading.component h Y)
    (hZ : E.extension.total.crossed.grading.component l Z) :
    μ ((E.cocycleTwist ω hω).extension.total.crossed.action.F a) Y Z =
      (translationTensorScalar ω a h l : k) • μ (E.extension.total.crossed.action.F a) Y Z :=
  tensor_cocycleTwist E hω a hY hZ

/-- The twist multiplies the compositions of the translations by the inverse of their scalar. -/
theorem cocycleTwist_composition (a b : G)
    (hZ : E.extension.total.crossed.grading.component l Z) :
    ((E.cocycleTwist ω hω).extension.total.crossed.action.γ a b).hom.app Z =
      (((translationCompScalar ω a b l)⁻¹ : kˣ) : k) •
        (E.extension.total.crossed.action.γ a b).hom.app Z :=
  composition_cocycleTwist E hω a b hZ

/-- **Unit compatibility.** An equivalence out of the twist carries the identification of the
translation by `1` with the identity, which the twist shares with `E`, to the one of its target. -/
theorem equivalence_cocycleTwist_unit {E' : LiftedExtension L}
    (F : BraidedGCrossed.Hom (E.cocycleTwist ω hω).extension.total.crossed
      E'.extension.total.crossed) :
    F.functor.map (E.extension.total.crossed.action.unitIso.hom.app X) =
      (F.η 1).hom.app X ≫
        E'.extension.total.crossed.action.unitIso.hom.app (F.functor.obj X) :=
  (congrArg F.functor.map (unitIso_cocycleTwist E hω X)).symm.trans (map_unitIso F X)

include hω in
/-- **A twisted equivalence is an equivalence out of the twisted extension.** -/
theorem twistEquiv_iff_isEquivalent_cocycleTwist [IsAlgClosed k] {E' : LiftedExtension L} :
    Nonempty (LiftedExtension.TwistEquiv ω E E') ↔ (E.cocycleTwist ω hω).IsEquivalent E' :=
  nonempty_twistEquiv_iff

end Twisted

section Formulas

open groupCohomology FurtherTheory.CrossedTwist FurtherNotions

variable {k : Type w} [Field k] {C : FinTensorCat.{w, v, u} k} [BraidedCategory C.carrier]
  {G : Type t} [Group G] (E : BraidedGCrossedExtension k G C.carrier) {ω : G → G → G → kˣ}
  (hω : IsNormalizedMulCocycle₃ ω) (g h : G) {a b : G} {X Y : E.total.carrier}

/-- **The action on fusion vertices.** The map `T_g (X ⊗ Y) ⟶ T_g X ⊗ T_g Y` of the twist, for
objects that `g` moves to the degrees `a` and `b`. -/
theorem cocycleTwist_vertex (hX : E.total.crossed.grading.component (g⁻¹ * a * g) X)
    (hY : E.total.crossed.grading.component (g⁻¹ * b * g) Y) :
    δ ((E.cocycleTwist ω hω).total.crossed.action.F g) X Y =
      ((ω a g (g⁻¹ * b * g) / (ω a b g * ω g (g⁻¹ * a * g) (g⁻¹ * b * g)) : kˣ) : k) •
        δ (E.total.crossed.action.F g) X Y := by
  classical
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := E.total.carrier)
  have := IsMultitensor.monoidalLinear (k := k) (C := E.total.carrier)
  refine (tensorIso_inv_of_mem E.total.crossed g hX hY).trans ?_
  congr 2
  simp [tensorScalar, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]

/-- **The composition of the symmetries** on an object that `g * h` moves to the degree `a`. -/
theorem cocycleTwist_symmetry (hX : E.total.crossed.grading.component ((g * h)⁻¹ * a * (g * h)) X) :
    ((E.cocycleTwist ω hω).total.crossed.action.γ g h).hom.app X =
      ((ω g (g⁻¹ * a * g) h / (ω g h ((g * h)⁻¹ * a * (g * h)) * ω a g h) : kˣ) : k) •
        (E.total.crossed.action.γ g h).hom.app X := by
  classical
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := E.total.carrier)
  have := IsMultitensor.monoidalLinear (k := k) (C := E.total.carrier)
  refine (compositionIso_hom_of_mem E.total.crossed g h hX).trans ?_
  congr 2
  simp [compScalar, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]

variable {hω} in
/-- On the category twisted by `ω`, isomorphisms of the translations of the twist with those of a
crossed structure `B` carry the crossed braiding of `E` to that of `B`. -/
def CarriesBraiding {B : BraidedGCrossed k G (E.cocycleTwist ω hω).total.carrier}
    (θ : ∀ g, (E.cocycleTwist ω hω).total.crossed.action.F g ≅ B.action.F g) : Prop :=
  ∀ g X (hX : E.total.crossed.grading.component g X), ∃ hX' : B.grading.component g X, ∀ Y,
    (E.total.crossed.braiding g X hX Y).hom ≫ (θ g).hom.app Y ▷ X = (B.braiding g X hX' Y).hom

section Forced

variable [IsAlgClosed k] {B : BraidedGCrossed k G (E.cocycleTwist ω hω).total.carrier}
  (θ : ∀ g, (E.cocycleTwist ω hω).total.crossed.action.F g ≅ B.action.F g)

/-- **The scalars on fusion vertices are forced.** If a crossed structure on the category twisted by
`ω` has the crossed braiding of `E`, its translations have the tensor structures of the twist. -/
theorem cocycleTwist_forced_vertex (hθ : CarriesBraiding E θ) (g : G) :
    NatTrans.IsMonoidal (θ g).hom := by
  have hf : B.grading.IsFaithful := fun g => by
    obtain ⟨X, hX, hX0⟩ := E.isFaithful g
    exact ⟨X, (hθ g X hX).1, hX0⟩
  have := (E.cocycleTwist ω hω).total.isFusion
  exact CrossedRigidity.isMonoidal hf (fun g X hX => (hθ g X hX).1) θ
    (fun g X hX => (hθ g X hX).2) g

/-- **The scalars on compositions are forced**: its translations compose as those of the twist. -/
theorem cocycleTwist_forced_symmetry (hθ : CarriesBraiding E θ) (g h : G) (Y : E.total.carrier) :
    (θ g).hom.app (((E.cocycleTwist ω hω).total.crossed.action.F h).obj Y) ≫
        (B.action.F g).map ((θ h).hom.app Y) ≫ (B.action.γ g h).hom.app Y =
      ((E.cocycleTwist ω hω).total.crossed.action.γ g h).hom.app Y ≫ (θ (g * h)).hom.app Y := by
  have hf : B.grading.IsFaithful := fun g => by
    obtain ⟨X, hX, hX0⟩ := E.isFaithful g
    exact ⟨X, (hθ g X hX).1, hX0⟩
  have := (E.cocycleTwist ω hω).total.isFusion
  exact CrossedRigidity.composition hf (fun g X hX => (hθ g X hX).1) θ
    (fun g X hX => (hθ g X hX).2) g h Y

end Forced

end Formulas

/-- **What the equivalence of a twist respects.** `E'` is the twist of `E` by the class `x` exactly
when, for a normalised cocycle `ω` in `x`, an equivalence from `E` with the associativity constraint
`ω α` is monoidal for it, obeys the unit laws, keeps degrees and crossed braiding, and has monoidal
isomorphisms with the translations that are compatible with their twisted compositions. -/
theorem isTwist_iff_exists_twistEquiv {k : Type w} [Field k] [IsAlgClosed k]
    {C : FinTensorCat.{w, w, w + 1} k} [BraidedCategory C.carrier] {G : Type (max w t)} [Group G]
    {L : MonoidalFunctor (Discrete G) (BraidedAutGroupoid k C.carrier)}
    (x : groupCohomology (trivialUnitsModule.{w, t} k G) 3) (E E' : LiftedExtension L) :
    LiftedExtension.IsTwist.{w, w, w + 1, t} x E E' ↔
      ∃ z, groupCohomology.π (trivialUnitsModule.{w, t} k G) 3 z = x ∧
        groupCohomology.IsNormalizedMulCocycle₃ (trivialUnitsModule.cocycleValue z) ∧
          Nonempty (LiftedExtension.TwistEquiv (trivialUnitsModule.cocycleValue z) E E') :=
  exists_congr fun _ => and_congr_right fun _ =>
    ⟨fun ⟨hz, h⟩ => ⟨hz, (twistEquiv_iff_isEquivalent_cocycleTwist E hz).2 h⟩,
      fun ⟨hz, h⟩ => ⟨hz, (twistEquiv_iff_isEquivalent_cocycleTwist E hz).1 h⟩⟩

section Cyclic

open FurtherTheory.CrossedTwist groupCohomology

/-- **Value.** The twists of an extension by the carry cocycles of the `n`th roots of unity are
equivalent only for equal roots. -/
theorem cocycleTwist_carry_iff {C : FinTensorCat.{0, 0, 1} ℂ} [BraidedCategory C.carrier]
    [IsFusion ℂ C.carrier] (hC : HasTrivialMugerCenter C.carrier) {n : ℕ} [NeZero n]
    {L : MonoidalFunctor (Discrete (Multiplicative (ZMod n))) (BraidedAutGroupoid ℂ C.carrier)}
    (E : LiftedExtension L) {ζ ξ : ℂˣ} (hζ : ζ ^ n = 1) (hξ : ξ ^ n = 1) :
    (E.cocycleTwist _ (isNormalizedMulCocycle₃_carryCocycle₃ hζ)).IsEquivalent
        (E.cocycleTwist _ (isNormalizedMulCocycle₃_carryCocycle₃ hξ)) ↔ ζ = ξ :=
  cocycleTwist_carry_isEquivalent_iff hC E hζ hξ

attribute [local instance] VecG.pointBraided

/-- **Two extensions of vector spaces by `ℤ/2`.** The lines of `ℤ/2` and their twist by the carry
cocycle of `-1` are inequivalent, and twisting again leads back. -/
theorem two_extensions_vect_zmod_two :
    let E := VecG.bicharacterExtension (A := Multiplicative (ZMod 2)) 1
    let hω := isNormalizedMulCocycle₃_carryCocycle₃ (n := 2) (neg_one_sq : (-1 : ℂˣ) ^ 2 = 1)
    ¬ E.IsEquivalent (E.cocycleTwist _ hω) ∧
      ((E.cocycleTwist _ hω).cocycleTwist _ hω).IsEquivalent E :=
  exists_two_pointExtensions

/-- **Twists depend on the class.** -/
theorem exists_isTwist_not_isTwist :
    ∃ (C : FinTensorCat.{0, 0, 1} ℂ) (_ : BraidedCategory C.carrier) (G : Type) (_ : Group G)
      (L : MonoidalFunctor (Discrete G) (BraidedAutGroupoid ℂ C.carrier))
      (E E' : LiftedExtension L) (x y : groupCohomology (trivialUnitsModule.{0, 0} ℂ G) 3),
      LiftedExtension.IsTwist.{0, 0, 1, 0} x E E' ∧
        ¬ LiftedExtension.IsTwist.{0, 0, 1, 0} y E E' :=
  exists_isTwist_and_not_isTwist

/-- **The direction of a twist.** -/
theorem exists_isTwist_directed :
    ∃ (C : FinTensorCat.{0, 0, 1} ℂ) (_ : BraidedCategory C.carrier) (G : Type) (_ : Group G)
      (L : MonoidalFunctor (Discrete G) (BraidedAutGroupoid ℂ C.carrier))
      (E : LiftedExtension L) (ω : G → G → G → ℂˣ) (hω : IsNormalizedMulCocycle₃ ω)
      (z : cocycles (trivialUnitsModule.{0, 0} ℂ G) 3),
      trivialUnitsModule.cocycleValue z = ω ∧
      LiftedExtension.IsTwist.{0, 0, 1, 0} (π (trivialUnitsModule.{0, 0} ℂ G) 3 z) E
          (E.cocycleTwist ω hω) ∧
        ¬ LiftedExtension.IsTwist.{0, 0, 1, 0} (π (trivialUnitsModule.{0, 0} ℂ G) 3 z)
          (E.cocycleTwist ω hω) E :=
  exists_directed_twist

/-- **The twist multiplies by the cocycle, not by its inverse.** -/
theorem exists_associator_ne_inv :
    ∃ (C : FinTensorCat.{0, 0, 1} ℂ) (_ : BraidedCategory C.carrier) (G : Type) (_ : Group G)
      (L : MonoidalFunctor (Discrete G) (BraidedAutGroupoid ℂ C.carrier))
      (E : LiftedExtension L) (ω : G → G → G → ℂˣ) (hω : IsNormalizedMulCocycle₃ ω) (g h l : G)
      (X Y Z : E.extension.total.carrier),
      E.extension.total.crossed.grading.component g X ∧
      E.extension.total.crossed.grading.component h Y ∧
      E.extension.total.crossed.grading.component l Z ∧
      @Eq ((X ⊗ Y) ⊗ Z ⟶ X ⊗ (Y ⊗ Z))
        (MonoidalCategoryStruct.associator (C := (E.cocycleTwist ω hω).extension.total.carrier)
          X Y Z).hom
        ((ω g h l : ℂ) • (α_ X Y Z).hom) ∧
      (ω g h l : ℂ) • (α_ X Y Z).hom ≠ (((ω g h l)⁻¹ : ℂˣ) : ℂ) • (α_ X Y Z).hom :=
  exists_associator_ne

end Cyclic

section Spins

open groupCohomology FurtherNotions

/-- **Spins after a twist.** Let a simple object of degree `a` of an extension by `ℤ/n` have an
equivariant structure whose braiding with itself is the scalar `θ₀`. After the twist by the carry
cocycle of `ζ` its equivariant structures have the self-braidings `t ^ a * θ₀` with
`t ^ n = ζ ^ (-a)`. -/
theorem exists_spin_cocycleTwist_iff {k : Type w} [Field k] [IsAlgClosed k]
    {C : FinTensorCat.{w, v, u} k} [BraidedCategory C.carrier] {n : ℕ} [NeZero n]
    (E : BraidedGCrossedExtension k (Multiplicative (ZMod n)) C.carrier) {ζ : kˣ} (hζ : ζ ^ n = 1)
    {a : ZMod n} (Y₀ : Equivariant E.total.crossed.action)
    (hY₀ : E.total.crossed.grading.component (Multiplicative.ofAdd a) Y₀.obj) [Simple Y₀.obj]
    {θ₀ : k} (h₀ : letI := E.total.crossed.equivariantBraidedCategory
      (β_ Y₀ Y₀).hom.1 = θ₀ • 𝟙 (Y₀.obj ⊗ Y₀.obj)) (θ : k) :
    let E' := E.cocycleTwist _ (isNormalizedMulCocycle₃_carryCocycle₃ hζ)
    letI := E'.total.crossed.equivariantBraidedCategory
    (∃ Y : Equivariant E'.total.crossed.action, Nonempty (@Iso E.total.carrier _ Y₀.obj Y.obj) ∧
        (β_ Y Y).hom.1 = θ • 𝟙 (Y.obj ⊗ Y.obj)) ↔
      ∃ t : kˣ, t ^ n * ζ ^ a.val = 1 ∧ θ = ((t ^ a.val : kˣ) : k) * θ₀ :=
  TwistedDouble.exists_selfBraiding_twist_iff E hζ Y₀ hY₀ h₀ θ

/-- The same for an extension with a lift. -/
theorem exists_spin_lifted_cocycleTwist_iff {k : Type w} [Field k] [IsAlgClosed k]
    {C : FinTensorCat.{w, v, u} k} [BraidedCategory C.carrier] {n : ℕ} [NeZero n]
    {L : MonoidalFunctor (Discrete (Multiplicative (ZMod n))) (BraidedAutGroupoid k C.carrier)}
    (E : LiftedExtension L) {ζ : kˣ} (hζ : ζ ^ n = 1) {a : ZMod n}
    (Y₀ : Equivariant E.extension.total.crossed.action)
    (hY₀ : E.extension.total.crossed.grading.component (Multiplicative.ofAdd a) Y₀.obj)
    [Simple Y₀.obj] {θ₀ : k} (h₀ : letI := E.extension.total.crossed.equivariantBraidedCategory
      (β_ Y₀ Y₀).hom.1 = θ₀ • 𝟙 (Y₀.obj ⊗ Y₀.obj)) (θ : k) :
    let E' := (E.cocycleTwist _ (isNormalizedMulCocycle₃_carryCocycle₃ hζ)).extension
    letI := E'.total.crossed.equivariantBraidedCategory
    (∃ Y : Equivariant E'.total.crossed.action,
        Nonempty (@Iso E.extension.total.carrier _ Y₀.obj Y.obj) ∧
        (β_ Y Y).hom.1 = θ • 𝟙 (Y.obj ⊗ Y.obj)) ↔
      ∃ t : kˣ, t ^ n * ζ ^ a.val = 1 ∧ θ = ((t ^ a.val : kˣ) : k) * θ₀ :=
  TwistedDouble.exists_selfBraiding_twist_iff E.extension hζ Y₀ hY₀ h₀ θ

attribute [local instance] VecG.pointBraided

open Complex in
/-- **The spins of the twisted double of `ℤ/n`.** The lines of `ℤ/n` extend vector spaces. After the
twist by the carry cocycle of `exp (2πi p / n)` the equivariant structures on the line of degree `a`
have the self-braidings `exp (-2πi p a² / n²) exp (2πi m a / n)`. -/
theorem exists_spin_twistedDouble_iff {n : ℕ} [NeZero n] {ζ : ℂˣ} (hζ : ζ ^ n = 1) {p : ℤ}
    (hp : (ζ : ℂ) = exp (2 * Real.pi * I * p / n)) (a : ZMod n) (θ : ℂ) :
    let E := (VecG.bicharacterExtension (A := Multiplicative (ZMod n)) 1).cocycleTwist _
      (isNormalizedMulCocycle₃_carryCocycle₃ hζ)
    letI := E.extension.total.crossed.equivariantBraidedCategory
    (∃ Y : Equivariant E.extension.total.crossed.action,
        Nonempty (@Iso (VecG ℂ _) _ (VecG.single ℂ _ (Multiplicative.ofAdd a)) Y.obj) ∧
        (β_ Y Y).hom.1 = θ • 𝟙 (Y.obj ⊗ Y.obj)) ↔
      ∃ m : ℕ, θ = exp (-(2 * Real.pi * I * p * a.val ^ 2 / n ^ 2)) *
        exp (2 * Real.pi * I * m * a.val / n) :=
  (TwistedDouble.exists_selfBraiding_lines_iff hζ a θ).trans
    (TwistedDouble.exists_root_iff_exp hp a.val θ)

/-- The multiples of `c` by the square roots of `ζ = ζ⁻¹` are the square roots of `ζ * c ^ 2`. -/
theorem exists_sqrt_iff {ζ : ℂˣ} (hζ : ζ ^ 2 = 1) (c : ℂˣ) (θ : ℂ) :
    (∃ t : ℂˣ, t ^ 2 * ζ = 1 ∧ θ = t * c) ↔ θ ^ 2 = ζ * c ^ 2 := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    have h : t ^ 2 = ζ := by rw [eq_inv_of_mul_eq_one_left ht, ← eq_inv_of_mul_eq_one_left
      ((pow_two ζ).symm.trans hζ)]
    rw [mul_pow, ← h, Units.val_pow_eq_pow_val]
  · intro h
    have h0 : θ ≠ 0 := fun h0 => mul_ne_zero ζ.ne_zero (pow_ne_zero 2 c.ne_zero)
      (h.symm.trans (by rw [h0, zero_pow two_ne_zero]))
    refine ⟨Units.mk0 θ h0 * c⁻¹, Units.ext ?_, by simp⟩
    have hζ' : (ζ : ℂ) ^ 2 = 1 := by rw [← Units.val_pow_eq_pow_val, hζ, Units.val_one]
    have hc : (c : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 c.ne_zero
    rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_mul, Units.val_mk0, mul_pow, h,
      Units.val_inv_eq_inv_val, inv_pow, mul_inv_cancel_right₀ hc, ← pow_two, hζ', Units.val_one]

/-- **Toric code and double semion.** For the lines of `ℤ/2` and their twist by the sign, the
equivariant structures on the line of degree `1` have the self-braidings `±1` and `±i`. -/
theorem exists_spin_doubleSemion_iff {ζ : ℂˣ} (hζ : ζ ^ 2 = 1) (θ : ℂ) :
    let E := (VecG.bicharacterExtension (A := Multiplicative (ZMod 2)) 1).cocycleTwist _
      (isNormalizedMulCocycle₃_carryCocycle₃ hζ)
    letI := E.extension.total.crossed.equivariantBraidedCategory
    (∃ Y : Equivariant E.extension.total.crossed.action,
        Nonempty (@Iso (VecG ℂ _) _ (VecG.single ℂ _ (Multiplicative.ofAdd 1)) Y.obj) ∧
        (β_ Y Y).hom.1 = θ • 𝟙 (Y.obj ⊗ Y.obj)) ↔ θ ^ 2 = ζ := by
  refine (TwistedDouble.exists_selfBraiding_lines_iff hζ 1 θ).trans ?_
  have h := exists_sqrt_iff hζ 1 θ
  simpa [show (1 : ZMod 2).val = 1 from rfl] using h

attribute [local instance] SemionLift.semionCatBraided

/-- **Semions with defects that fuse to the semion.** The lines of `ℤ/4`, graded by `ℤ/2`, with the
cocycle `exp (-2πi a (b + c - [b + c]) / 16)` and the crossed braiding `exp (2πi a b / 16)` extend
the semion category. The defect of degree `1` has the spins `±exp (πi / 8)`, and `±i exp (πi / 8)`
after the twist by the sign. -/
theorem exists_spin_semionDefect_iff {ζ : ℂˣ} (hζ : ζ ^ 2 = 1) (θ : ℂ) :
    let E := SemionDefects.lifted.cocycleTwist _ (isNormalizedMulCocycle₃_carryCocycle₃ hζ)
    letI := E.extension.total.crossed.equivariantBraidedCategory
    (∃ Y : Equivariant E.extension.total.crossed.action,
        Nonempty (@Iso (VecG ℂ SemionDefects.cocycleFour) _
          (VecG.single ℂ _ (Multiplicative.ofAdd 1)) Y.obj) ∧
        (β_ Y Y).hom.1 = θ • 𝟙 (Y.obj ⊗ Y.obj)) ↔
      θ ^ 2 = ζ * Complex.exp (Real.pi * Complex.I / 4) := by
  refine (SemionDefects.exists_selfBraiding_defect_iff hζ θ).trans
    ((exists_sqrt_iff hζ _ θ).trans ?_)
  have h := SemionDefects.e_coe 1
  rw [Int.cast_one] at h
  rw [h, ← Complex.exp_nat_mul]
  refine Eq.congr rfl (congrArg (fun x => (ζ : ℂ) * Complex.exp x) ?_)
  push_cast
  ring

end Spins

/-- **The source's notion is met.** When `C` has trivial Müger centre and `G` is finite, an
extension with a lift has an equivariantization with trivial Müger centre, so a non-degenerate
`G`-braiding. -/
theorem equivariantization_hasTrivialMugerCenter {k : Type w} [Field k] [IsAlgClosed k]
    [CharZero k] {C : FinTensorCat.{w, v, u} k} [BraidedCategory C.carrier]
    (hC : HasTrivialMugerCenter C.carrier) {G : Type t} [Group G] [Finite G]
    {L : MonoidalFunctor (Discrete G) (BraidedAutGroupoid k C.carrier)} (E : LiftedExtension L) :
    ∃ b : BraidedCategory (Equivariant E.extension.total.crossed.action),
      E.extension.total.crossed.IsEquivariantBraiding b ∧
        (letI := b; HasTrivialMugerCenter (Equivariant E.extension.total.crossed.action)) := by
  have := E.extension.total.isFusion
  let b := E.extension.total.crossed.equivariantBraidedCategory
  have hb : E.extension.total.crossed.IsEquivariantBraiding b := fun X Y g W hW j =>
    E.extension.total.crossed.whiskerRight_comp_equivariantBraiding X Y hW j
  exact ⟨b, hb, FurtherTheory.CrossedTwist.hasTrivialMugerCenter_equivariant E.extension hC b hb⟩

end TensorCat.LiftedExtensionSanity

/-!
## What a twist is

The equivalence of a twist obeys the laws of a functor of braided `G`-crossed categories out of the
twisted category. Any normalised cocycle of the class may be taken, the class zero gives the
equivalent extensions, and over a non-degenerate fusion category two extensions with one lift differ
by exactly one class. An extension beneath the twist can carry the lift in another way; it is then
not the twist.
-/

namespace Supplements.LiftedExtensionTwist

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open TensorCat TensorCat.BraidedGCrossed TensorCat.trivialUnitsModule groupCohomology
open FurtherTheory.CrossedTwist

universe w v u t

section Units

variable {k : Type w} [Field k] {C : FinTensorCat.{w, v, u} k} [BraidedCategory C.carrier]
  {G : Type t} [Group G] {L : MonoidalFunctor (Discrete G) (BraidedAutGroupoid k C.carrier)}
  (E : LiftedExtension L) {ω : G → G → G → kˣ} (hω : IsNormalizedMulCocycle₃ ω)
  (X : E.extension.total.carrier)

/-- The twist keeps the left unit constraint. -/
theorem cocycleTwist_leftUnitor :
    @Eq (𝟙_ E.extension.total.carrier ⊗ X ⟶ X)
      (MonoidalCategoryStruct.leftUnitor (C := (E.cocycleTwist ω hω).extension.total.carrier)
        X).hom
      (λ_ X).hom := by
  classical
  refine (congrArg ((λ_ X).hom ≫ ·) (TensorCat.Twist.scale_eq_id _ _
    (Grading.sum_degrees_proj E.extension.total.crossed.grading) _ (fun a => ?_) X)).trans
      (Category.comp_id _)
  rw [hω.map_one_fst 1 a, inv_one, Units.val_one]

/-- The twist keeps the right unit constraint. -/
theorem cocycleTwist_rightUnitor :
    @Eq (X ⊗ 𝟙_ E.extension.total.carrier ⟶ X)
      (MonoidalCategoryStruct.rightUnitor (C := (E.cocycleTwist ω hω).extension.total.carrier)
        X).hom
      (ρ_ X).hom := by
  classical
  refine (congrArg ((ρ_ X).hom ≫ ·) (TensorCat.Twist.scale_eq_id _ _
    (Grading.sum_degrees_proj E.extension.total.crossed.grading) _ (fun a => ?_) X)).trans
      (Category.comp_id _)
  rw [hω.2 a 1, Units.val_one]

end Units

section Laws

variable {k : Type w} [Field k] {C : FinTensorCat.{w, v, u} k} [BraidedCategory C.carrier]

/-- An equivalence `F` of the categories of two extensions, with isomorphisms `J`, `e` for tensor
products and the unit object and `η` for the translations. -/
structure Comparison {G : Type t} [Group G]
    {L : MonoidalFunctor (Discrete G) (BraidedAutGroupoid k C.carrier)} (E E' : LiftedExtension L)
    where
  /-- The functor. -/
  F : E.extension.total.carrier ⥤ E'.extension.total.carrier
  /-- It is an equivalence. -/
  isEquivalence : F.IsEquivalence
  /-- The isomorphisms for tensor products. -/
  J (X Y : E.extension.total.carrier) : F.obj X ⊗ F.obj Y ≅ F.obj (X ⊗ Y)
  /-- The isomorphism for the unit object. -/
  e : 𝟙_ E'.extension.total.carrier ≅ F.obj (𝟙_ E.extension.total.carrier)
  /-- The isomorphisms for the translations. -/
  η (g : G) : E.extension.total.crossed.action.F g ⋙ F ≅ F ⋙ E'.extension.total.crossed.action.F g

namespace Comparison

variable {G : Type t} [Group G] {L : MonoidalFunctor (Discrete G) (BraidedAutGroupoid k C.carrier)}
  {E E' : LiftedExtension L} (Φ : Comparison E E') (ω : G → G → G → kˣ)

/-- `F` is monoidal for the associativity constraint of `E` multiplied by `ω`, with its units. -/
def IsMonoidal : Prop :=
  (∀ a b c X Y Z, E.extension.total.crossed.grading.component a X →
    E.extension.total.crossed.grading.component b Y →
      E.extension.total.crossed.grading.component c Z →
        (Φ.J X Y).hom ▷ Φ.F.obj Z ≫ (Φ.J (X ⊗ Y) Z).hom ≫ Φ.F.map ((ω a b c : k) • (α_ X Y Z).hom) =
          (α_ _ _ _).hom ≫ Φ.F.obj X ◁ (Φ.J Y Z).hom ≫ (Φ.J X (Y ⊗ Z)).hom) ∧
    ∀ X, Φ.e.hom ▷ Φ.F.obj X ≫ (Φ.J (𝟙_ _) X).hom ≫ Φ.F.map (λ_ X).hom = (λ_ (Φ.F.obj X)).hom ∧
      Φ.F.obj X ◁ Φ.e.hom ≫ (Φ.J X (𝟙_ _)).hom ≫ Φ.F.map (ρ_ X).hom = (ρ_ (Φ.F.obj X)).hom

/-- The isomorphisms `η` are monoidal for the tensor structures of the translations that the twist
by `ω` gives. -/
def EtaIsMonoidal : Prop :=
  ∀ g a b X Y, E.extension.total.crossed.grading.component a X →
    E.extension.total.crossed.grading.component b Y →
      (Φ.J _ _).hom ≫ Φ.F.map ((translationTensorScalar ω g a b : k) •
          μ (E.extension.total.crossed.action.F g) X Y) ≫ (Φ.η g).hom.app (X ⊗ Y) =
        ((Φ.η g).hom.app X ⊗ₘ (Φ.η g).hom.app Y) ≫
          μ (E'.extension.total.crossed.action.F g) _ _ ≫
            (E'.extension.total.crossed.action.F g).map (Φ.J X Y).hom

/-- The isomorphisms `η` are compatible with the compositions `γ` of the translations, those of `E`
multiplied as the twist by `ω` does. -/
def EtaComposes : Prop :=
  ∀ g h a X, E.extension.total.crossed.grading.component a X →
    (Φ.η g).hom.app ((E.extension.total.crossed.action.F h).obj X) ≫
        (E'.extension.total.crossed.action.F g).map ((Φ.η h).hom.app X) ≫
          (E'.extension.total.crossed.action.γ g h).hom.app (Φ.F.obj X) =
      Φ.F.map ((((translationCompScalar ω g h a)⁻¹ : kˣ) : k) •
        (E.extension.total.crossed.action.γ g h).hom.app X) ≫ (Φ.η (g * h)).hom.app X

/-- `η 1` is compatible with the identifications of the translation by `1` with the identity. -/
def EtaIsUnital : Prop :=
  ∀ X, Φ.F.map (E.extension.total.crossed.action.unitIso.hom.app X) =
    (Φ.η 1).hom.app X ≫ E'.extension.total.crossed.action.unitIso.hom.app (Φ.F.obj X)

/-- `F` keeps degrees and carries the crossed braiding to the crossed braiding. -/
def IsBraided : Prop :=
  ∀ g X (hX : E.extension.total.crossed.grading.component g X),
    ∃ hX' : E'.extension.total.crossed.grading.component g (Φ.F.obj X), ∀ Y,
      Φ.F.map (E.extension.total.crossed.braiding g X hX Y).hom ≫ (Φ.J _ _).inv ≫
          (Φ.η g).hom.app Y ▷ Φ.F.obj X =
        (Φ.J X Y).inv ≫
          (E'.extension.total.crossed.braiding g (Φ.F.obj X) hX' (Φ.F.obj Y)).hom

end Comparison

/-- **What the equivalence of a twist respects, law by law.** When `E'` is the twist of `E` by `x`,
some normalised cocycle `ω` in `x` has an equivalence that is monoidal for the associativity
constraint `ω α` and carries the braiding to the braiding, and whose isomorphisms `η` with the
translations are monoidal, compatible with the twisted compositions and unital. -/
theorem isTwist_laws {G : Type (max w t)} [Group G]
    {L : MonoidalFunctor (Discrete G) (BraidedAutGroupoid k C.carrier)}
    {x : groupCohomology (trivialUnitsModule.{w, t} k G) 3} {E E' : LiftedExtension L}
    (hx : LiftedExtension.IsTwist.{w, v, u, t} x E E') :
    ∃ z, π (trivialUnitsModule.{w, t} k G) 3 z = x ∧ IsNormalizedMulCocycle₃ (cocycleValue z) ∧
      ∃ Φ : Comparison E E', Φ.IsMonoidal (cocycleValue z) ∧ Φ.EtaIsMonoidal (cocycleValue z) ∧
        Φ.EtaComposes (cocycleValue z) ∧ Φ.EtaIsUnital ∧ Φ.IsBraided := by
  obtain ⟨z, hz, hω, F, hF, -⟩ := hx
  refine ⟨z, hz, hω, ⟨F.functor, hF, fun X Y => Functor.Monoidal.μIso F.functor X Y,
    Functor.Monoidal.εIso F.functor, F.η⟩, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro a b c X Y Z hX hY hZ
    exact (congrArg (fun f => μ F.functor X Y ▷ F.functor.obj Z ≫ μ F.functor (X ⊗ Y) Z ≫
      F.functor.map f) (associator_cocycleTwist E hω hX hY hZ)).symm.trans
        (associativity F.functor X Y Z)
  · exact fun X => ⟨(congrArg (fun f => ε F.functor ▷ F.functor.obj X ≫ μ F.functor _ X ≫
        F.functor.map f) (cocycleTwist_leftUnitor E hω X)).symm.trans
          (Functor.LaxMonoidal.left_unitality F.functor X).symm,
      (congrArg (fun f => F.functor.obj X ◁ ε F.functor ≫ μ F.functor X _ ≫
        F.functor.map f) (cocycleTwist_rightUnitor E hω X)).symm.trans
          (Functor.LaxMonoidal.right_unitality F.functor X).symm⟩
  · intro g a b X Y hX hY
    exact (congrArg (fun f => μ F.functor _ _ ≫ F.functor.map f ≫ (F.η g).hom.app (X ⊗ Y))
      (tensor_cocycleTwist E hω g hX hY)).symm.trans
        ((Category.assoc _ _ _).symm.trans ((F.η_monoidal g).tensor X Y))
  · intro g h a X hX
    exact (F.η_γ g h X).trans (congrArg (fun f => F.functor.map f ≫ (F.η (g * h)).hom.app X)
      (composition_cocycleTwist E hω g h hX))
  · exact fun X => (congrArg F.functor.map (unitIso_cocycleTwist E hω X)).symm.trans
      (map_unitIso F X)
  · exact fun g X hX => ⟨F.map_component g X hX, fun Y => F.map_braiding g X hX Y⟩

end Laws

section Classes

variable {k : Type w} [Field k] [IsAlgClosed k] {C : FinTensorCat.{w, w, w + 1} k}
  [BraidedCategory C.carrier] {G : Type (max w t)} [Group G]
  {L : MonoidalFunctor (Discrete G) (BraidedAutGroupoid k C.carrier)}

/-- The twists by the class zero are the equivalent extensions. -/
theorem isTwist_zero_iff_isEquivalent (E E' : LiftedExtension L) :
    LiftedExtension.IsTwist.{w, w, w + 1, t}
      (0 : groupCohomology (trivialUnitsModule.{w, t} k G) 3) E E' ↔ E.IsEquivalent E' :=
  isTwist_zero_iff E E'

/-- **Any cocycle of the class will do.** `E'` is the twist of `E` by `x` exactly when it is
equivalent to `E^ω` for every normalised cocycle `ω` in `x`. -/
theorem isTwist_iff_forall (x : groupCohomology (trivialUnitsModule.{w, t} k G) 3)
    (E E' : LiftedExtension L) :
    LiftedExtension.IsTwist.{w, w, w + 1, t} x E E' ↔
      ∀ z (hω : IsNormalizedMulCocycle₃ (cocycleValue z)),
        π (trivialUnitsModule.{w, t} k G) 3 z = x →
          (E.cocycleTwist (cocycleValue z) hω).IsEquivalent E' := by
  refine ⟨fun h z hω hz => ?_, fun h => ?_⟩
  · have h₁ := isTwist_twist E hω z rfl
    rw [hz] at h₁
    obtain ⟨E'', h₂⟩ := exists_isTwist.{w, t} (-x) (E.cocycleTwist (cocycleValue z) hω)
    have h₃ := isTwist_add h₁ h₂
    rw [add_neg_cancel, isTwist_zero_iff] at h₃
    have h₄ := isTwist_add h₂ (isTwist_add ((isTwist_zero_iff E'' E).2 h₃.symm) h)
    rw [zero_add, neg_add_cancel, isTwist_zero_iff] at h₄
    exact h₄
  · obtain ⟨z, rfl, hz⟩ := exists_unital_π_eq x
    have hω : IsNormalizedMulCocycle₃ (cocycleValue z) :=
      ⟨isMulCocycle₃B_cocycleValue z, fun g l => (hz g l).2.1⟩
    exact ⟨z, rfl, hω, h z hω rfl⟩

/-- **Two extensions with one lift differ by exactly one class**, when `C` is a non-degenerate
fusion category and `G` is finite. -/
theorem existsUnique_isTwist [CharZero k] [Finite G] [IsFusion k C.carrier]
    (hC : HasTrivialMugerCenter C.carrier) (E E' : LiftedExtension L) :
    ∃! x : groupCohomology (trivialUnitsModule.{w, t} k G) 3,
      LiftedExtension.IsTwist.{w, w, w + 1, t} x E E' := by
  obtain ⟨T, hT⟩ := exists_addTorsor_isTwist hC ⟨E⟩
  refine ⟨T.vsub (Quot.mk _ E') (Quot.mk _ E), (hT _ E E').1 (T.vsub_vadd' _ _), fun x hx => ?_⟩
  exact vadd_right_cancel _ (((hT x E E').2 hx).trans (T.vsub_vadd' _ _).symm)

end Classes

/-- **The lift counts for a twist.** An extension with a lift can have the twist of `E` by a cocycle
beneath it and not be the twist of `E` by its class. -/
theorem exists_extension_eq_not_isTwist :
    ∃ (C : FinTensorCat.{0, 0, 1} ℂ) (_ : BraidedCategory C.carrier) (G : Type) (_ : Group G)
      (L : MonoidalFunctor (Discrete G) (BraidedAutGroupoid ℂ C.carrier))
      (E E' : LiftedExtension L) (z : cocycles (trivialUnitsModule.{0, 0} ℂ G) 3)
      (hω : IsNormalizedMulCocycle₃ (cocycleValue z)),
      (E.cocycleTwist (cocycleValue z) hω).extension = E'.extension ∧
        ¬ LiftedExtension.IsTwist.{0, 0, 1, 0} (π (trivialUnitsModule.{0, 0} ℂ G) 3 z) E E' := by
  obtain ⟨C, i, G, j, L, E, E', e, h⟩ := SemionLift.exists_not_isEquivalent_of_extension_eq
  have hω : IsNormalizedMulCocycle₃
      (cocycleValue (0 : cocycles (trivialUnitsModule.{0, 0} ℂ G) 3)) :=
    ⟨isMulCocycle₃B_cocycleValue _, fun g h => by rw [cocycleValue_zero]⟩
  refine ⟨C, i, G, j, L, E, E'.cocycleTwist _ hω, 0, hω,
    congrArg (fun X => BraidedGCrossedExtension.cocycleTwist X _ hω) e, fun h' => h ?_⟩
  have h'' := isTwist_twist.{0, 0} E' hω 0 rfl
  rw [map_zero, isTwist_zero_iff] at h' h''
  exact h'.trans h''.symm

end Supplements.LiftedExtensionTwist

end
