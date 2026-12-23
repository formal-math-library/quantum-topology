import Canon.TensorCat.ModuleEquivalent
import Canon.TensorCat.RightModule.LeftAction
import Canon.Lemmas.TensorCat.ActionWitnesses
import Canon.Lemmas.TensorCat.AnticommutingAction
import Canon.Lemmas.TensorCat.ConjugateVec
import Canon.Lemmas.TensorCat.EndScalar
import Canon.Lemmas.TensorCat.LineatorComp
import Canon.Lemmas.TensorCat.ModuleEquivalenceInverse
import Canon.Lemmas.TensorCat.NonadditiveEquivalence
import Canon.Lemmas.TensorCat.SignTwistedAction
import Canon.Lemmas.TensorCat.VecFusion
import Canon.Lemmas.TensorCat.ZeroBimodule

/-!
# Tests for equivalences of module categories

* equivalence is reflexive, symmetric and transitive;
* the right modules over the unit algebra are equivalent to the category acting on itself;
* the vector spaces with the regular and with the trivial action are the same category and are
  not equivalent;
* the zero module category is not equivalent to the vector spaces;
* an equivalence need not be a bijection on objects: two copies of every object of a monoidal
  category give a module category equivalent to it;
* linearity counts: the complex vector spaces with the usual and with the conjugate scalars are
  not equivalent;
* coherence counts: two actions of the group of order two on a rational line that differ by a
  cocycle that is no coboundary are not equivalent;
* invertibility counts: two operators of a rational line that commute, and two that anticommute, give
  module categories that are not equivalent, though the identity is lax and oplax linear;
* additivity counts: the polynomials in one and in two variables over the field with two elements have
  the same products, and as categories with one object and the trivial action they are not equivalent.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction

universe w v u

namespace TensorCat

namespace ModuleEquivalentSanity

section General

variable (k : Type w) [Semiring k] (C : Type u) [Category.{v} C] [MonoidalCategory C]
  (M : Type u) [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  (N : Type u) [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
  (P : Type u) [Category.{v} P] [Preadditive P] [Linear k P] [MonoidalLeftAction C P]

/-- A module category is equivalent to itself, and equivalence is transitive. -/
theorem refl_trans :
    IsModuleEquivalent k C M M ∧
      (IsModuleEquivalent k C M N → IsModuleEquivalent k C N P → IsModuleEquivalent k C M P) := by
  refine ⟨⟨𝟭 M, leftLinearId, inferInstance, inferInstance, inferInstance⟩, ?_⟩
  rintro ⟨F, hF, hFa, hFl, hFe⟩ ⟨G, hG, hGa, hGl, hGe⟩
  exact ⟨F ⋙ G, leftLinearComp F G, inferInstance, inferInstance, inferInstance⟩

/-- Equivalence is symmetric: a quasi-inverse is a linear module functor. -/
theorem symm (h : IsModuleEquivalent k C M N) : IsModuleEquivalent k C N M := by
  obtain ⟨F, hF, hFa, hFl, hFe⟩ := h
  let _ : F.asEquivalence.functor.LeftLinear C := hF
  have : F.asEquivalence.functor.Additive := hFa
  have : F.asEquivalence.functor.Linear k := hFl
  exact ⟨F.asEquivalence.inverse, inverseLeftLinear F.asEquivalence,
    Equivalence.inverse_additive _, Equivalence.inverseLinear k _, inferInstance⟩

end General

section UnitAlgebra

variable (k : Type w) [Semiring k] (C : Type u) [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [MonoidalPreadditive C] [Linear k C] [MonoidalLinear k C]

/-- Two different categories: the right modules over the unit algebra, with the action by tensoring
on the left, are equivalent to `C` acting on itself, by forgetting the action. The unit algebra
acts on every object in one way only, by the right unitor. -/
theorem isModuleEquivalent_rightMod_unit :
    IsModuleEquivalent k C (RightMod (𝟙_ C)) C := by
  let F : RightMod (𝟙_ C) ⥤ C := RightMod.forget (𝟙_ C)
  have hact (M : RightMod (𝟙_ C)) : M.act = (ρ_ M.X).hom := by simpa using M.act_one
  let M (X : C) : RightMod (𝟙_ C) :=
    { X := X
      act := (ρ_ X).hom
      act_one := by simp
      act_mul := by simp [unitors_equal] }
  let _ : F.LeftLinear C :=
    { μₗ := fun c N => 𝟙 (c ⊗ N.X)
      δₗ := fun c N => 𝟙 (c ⊗ N.X)
      μₗ_naturality_left := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
      μₗ_naturality_right := fun _ _ _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
      μₗ_associativity := fun c c' N => by
        change 𝟙 _ ≫ (α_ c c' N.X).hom = (α_ c c' N.X).hom ≫ c ◁ 𝟙 _ ≫ 𝟙 _
        simp
      μₗ_unitality := fun _ => (Category.id_comp _).symm
      δₗ_naturality_left := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
      δₗ_naturality_right := fun _ _ _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
      δₗ_associativity := fun c c' N => by
        change 𝟙 _ ≫ (α_ c c' N.X).hom = (α_ c c' N.X).hom ≫ (𝟙 _ : _ ⟶ c ⊗ c' ⊗ N.X) ≫ c ◁ 𝟙 _
        simp
      δₗ_unitality_inv := fun _ => (Category.comp_id _).symm
      μₗ_comp_δₗ := fun _ _ => Category.id_comp _
      δₗ_comp_μₗ := fun _ _ => Category.id_comp _ }
  have : F.Full := ⟨fun {N P} f => ⟨⟨f, by rw [hact, hact]; exact (rightUnitor_naturality f).symm⟩, rfl⟩⟩
  have : F.EssSurj := ⟨fun X => ⟨M X, ⟨Iso.refl X⟩⟩⟩
  exact ⟨F, inferInstance, inferInstanceAs (RightMod.forget (𝟙_ C)).Additive,
    inferInstanceAs ((RightMod.forget (𝟙_ C)).Linear k),
    { faithful := inferInstanceAs (RightMod.forget (𝟙_ C)).Faithful }⟩

end UnitAlgebra

section Twice

variable (D : Type u) [Category.{v} D] [MonoidalCategory D]

/-- Two isomorphic copies of every object of `D`. -/
abbrev Twice : Type u := InducedCategory D (Prod.fst : D × Bool → D)

/-- The tensor product acts on each copy. -/
@[simps!]
local instance twiceAction : MonoidalLeftAction D (Twice D) where
  actionObj c p := (c ⊗ p.1, p.2)
  actionHom f g := InducedCategory.homMk (f ⊗ₘ g.hom)
  actionHomLeft f p := InducedCategory.homMk (f ▷ p.1)
  actionHomRight c _ _ g := InducedCategory.homMk (c ◁ g.hom)
  actionAssocIso c c' p := InducedCategory.isoMk (α_ c c' p.1)
  actionUnitIso p := InducedCategory.isoMk (λ_ p.1)
  actionHom_def _ _ := InducedCategory.hom_ext (tensorHom_def _ _)
  actionHom_comp _ _ _ _ := InducedCategory.hom_ext (by simp [tensorHom_comp_tensorHom])
  actionAssocIso_hom_naturality _ _ _ := InducedCategory.hom_ext (by simp)
  actionUnitIso_hom_naturality _ := InducedCategory.hom_ext (by simp)
  whiskerLeft_actionHomLeft _ _ _ _ _ := InducedCategory.hom_ext (by simp)
  whiskerRight_actionHomLeft _ _ _ := InducedCategory.hom_ext (by simp)
  associator_actionHom _ _ _ _ := InducedCategory.hom_ext (by simp)
  leftUnitor_actionHom _ _ := InducedCategory.hom_ext (by simp)
  rightUnitor_actionHom _ _ := InducedCategory.hom_ext (by simp)

/-- Forgetting which copy is a module functor. -/
@[implicit_reducible]
def twiceForget : (inducedFunctor (Prod.fst : D × Bool → D)).LeftLinear D where
  μₗ c p := 𝟙 (c ⊗ p.1)
  δₗ c p := 𝟙 (c ⊗ p.1)
  μₗ_comp_δₗ _ _ := Category.id_comp _
  δₗ_comp_μₗ _ _ := Category.id_comp _

/-- Two copies of every object give an equivalent module category, though forgetting the copy
is no bijection on objects. -/
theorem isModuleEquivalent_twice [Preadditive D] [Linear ℚ D] [Nonempty D] :
    IsModuleEquivalent ℚ D (Twice D) D ∧
      ¬ Function.Injective (inducedFunctor (Prod.fst : D × Bool → D)).obj := by
  have : (inducedFunctor (Prod.fst : D × Bool → D)).EssSurj :=
    ⟨fun d => ⟨(d, false), ⟨Iso.refl _⟩⟩⟩
  exact ⟨⟨inducedFunctor _, twiceForget D, ⟨rfl⟩, ⟨fun _ _ => rfl⟩,
      { }⟩,
    fun h => nomatch @h (Classical.arbitrary D, false) (Classical.arbitrary D, true) rfl⟩

end Twice

/-- The regular action and the trivial action on the vector spaces are not equivalent. -/
theorem not_isModuleEquivalent_trivial :
    ¬ IsModuleEquivalent ℚ (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ)
      (TrivialAct (FGModuleCat.{0} ℚ)) := by
  rintro ⟨F, _, _, _, _⟩
  let u : FGModuleCat.{0} ℚ := 𝟙_ _
  open ZeroObject in
  have hz : IsZero ((0 : FGModuleCat.{0} ℚ) ⊗ u) :=
    Functor.map_isZero (tensorRight u) (isZero_zero _)
  open ZeroObject in
  have h : IsZero (F.obj u) :=
    (F.map_isZero hz).of_iso (Functor.LeftLinear.μₗIso F (0 : FGModuleCat.{0} ℚ) u)
  have h' : IsZero u := by
    rw [IsZero.iff_id_eq_zero]
    exact F.map_injective (h.eq_of_src _ _)
  exact id_ne_zero_of_bijective_algebraMap (fgModuleCat_isFusion (k := ℚ)).unit_end
    (h'.eq_of_src _ _)

/-- The zero module category is not equivalent to the vector spaces, in either direction. -/
theorem not_isModuleEquivalent_zero :
    ¬ IsModuleEquivalent ℚ (FGModuleCat.{0} ℚ) (TrivialAct ZeroCat.{0, 0}) (FGModuleCat.{0} ℚ) ∧
      ¬ IsModuleEquivalent ℚ (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ) (TrivialAct ZeroCat.{0, 0}) := by
  let u : FGModuleCat.{0} ℚ := 𝟙_ _
  constructor
  · rintro ⟨F, _, _, _, _⟩
    refine id_ne_zero_of_bijective_algebraMap (fgModuleCat_isFusion (k := ℚ)).unit_end ?_
    have h : IsZero (F.objPreimage u) :=
      (IsZero.iff_id_eq_zero _).2 ((ZeroCat.subsingleton_hom _ _).elim _ _)
    exact ((F.map_isZero h).of_iso (F.objObjPreimageIso u).symm).eq_of_src _ _
  · rintro ⟨F, _, _, _, _⟩
    exact id_ne_zero_of_bijective_algebraMap (fgModuleCat_isFusion (k := ℚ)).unit_end
      (F.map_injective ((ZeroCat.subsingleton_hom _ _).elim _ _))

/-- Linearity counts: the complex vector spaces with the usual and with the conjugate scalars
have the same underlying category and action and are not equivalent. -/
theorem not_isModuleEquivalent_conjugateVec :
    ¬ IsModuleEquivalent ℂ (FGModuleCat.{0} ℂ) (FGModuleCat.{0} ℂ) ConjugateVec := by
  rintro ⟨F, hF, hadd, hlin, heq⟩
  let u : FGModuleCat.{0} ℂ := 𝟙_ (FGModuleCat.{0} ℂ)
  let n : FGModuleCat.{0} ℂ := (F.obj u).toVec
  let p : FGModuleCat.{0} ℂ := (F.obj (u ⊗ u)).toVec
  let μ : u ⊗ n ⟶ p := Functor.LaxLeftLinear.μₗ F u u
  have h : (Complex.I • 𝟙 u) ▷ n ≫ μ = μ ≫ F.map ((Complex.I • 𝟙 u) ▷ u) :=
    Functor.LaxLeftLinear.μₗ_naturality_left F (Complex.I • 𝟙 u) u
  have hmap : F.map ((Complex.I • 𝟙 u) ▷ u) = Complex.I • 𝟙 (F.obj (u ⊗ u)) := by
    rw [MonoidalLinear.smul_whiskerRight, id_whiskerRight]
    exact (F.map_smul Complex.I (𝟙 (u ⊗ u))).trans (congrArg _ (F.map_id _))
  have hmap' : (F.map ((Complex.I • 𝟙 u) ▷ u) : p ⟶ p) = starRingEnd ℂ Complex.I • 𝟙 p := hmap
  have h' : (Complex.I • 𝟙 u) ▷ n ≫ μ = μ ≫ (starRingEnd ℂ Complex.I • 𝟙 p) :=
    h.trans (congrArg (μ ≫ ·) hmap')
  rw [MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, Category.comp_id] at h'
  have hne : Complex.I - starRingEnd ℂ Complex.I ≠ 0 := by
    intro h0
    have h1 := congrArg Complex.im h0
    simp at h1
  have h1 : (Complex.I - starRingEnd ℂ Complex.I) • μ = 0 := by rw [sub_smul, h', sub_self]
  have h2 : μ = 0 := (smul_eq_zero.1 h1).resolve_left hne
  have h3 : F.map (𝟙 (u ⊗ u)) = F.map 0 := by
    rw [F.map_id, F.map_zero]
    exact (Functor.LeftLinear.μₗIso F u u).inv_hom_id.symm.trans
      ((congrArg (_ ≫ ·) h2).trans comp_zero)
  refine id_ne_zero_of_bijective_algebraMap (fgModuleCat_isFusion (k := ℂ)).unit_end ?_
  rw [← (λ_ u).inv_hom_id, ← Category.id_comp (λ_ u).hom]
  exact (congrArg (fun f => (λ_ u).inv ≫ f ≫ (λ_ u).hom) (F.map_injective h3)).trans (by simp)

open SignTwistedAction in
/-- Coherence counts: the action of the group of order two on a rational line and its twist by the
sign cocycle agree on objects and morphisms and are not equivalent, as `-1` is no square. -/
theorem not_isModuleEquivalent_signTwisted :
    ¬ IsModuleEquivalent ℚ GroupTwo (Line false) (Line true) := by
  rintro ⟨F, hF, -, -, -⟩
  let d : Line false := ⟨⟩
  let μ : GroupTwo → ℚ := fun c => Functor.LaxLeftLinear.μₗ F c d
  have hid : F.map (𝟙 d) = (1 : ℚ) := F.map_id d
  have hunit : (1 : ℚ) = μ (𝟙_ GroupTwo) * F.map (𝟙 d) :=
    Functor.LaxLeftLinear.μₗ_unitality (C := GroupTwo) F d
  have hassoc : μ (gen ⊗ gen) * F.map (signIso false gen.as gen.as d).hom =
      sign true gen.as gen.as * (μ gen * μ gen) :=
    Functor.LaxLeftLinear.μₗ_associativity F gen gen d
  have h1 : (signIso false gen.as gen.as d).hom = 𝟙 d := by
    show sign false gen.as gen.as = (1 : ℚ)
    simp [sign]
  have hg : gen ⊗ gen = 𝟙_ GroupTwo := rfl
  have hs : sign true gen.as gen.as = -1 := if_pos ⟨rfl, by decide, by decide⟩
  rw [hid, mul_one] at hunit
  rw [h1, hid, mul_one, hg, ← hunit, hs] at hassoc
  nlinarith [mul_self_nonneg (μ gen)]

/-- Invertibility counts: two operators of a rational line that commute and two that anticommute are
not equivalent, though the identity functor is lax linear and oplax linear. -/
theorem not_isModuleEquivalent_anticommuting :
    ¬ IsModuleEquivalent ℚ Anticommuting.Exponents (SignTwistedAction.Line false)
      (SignTwistedAction.Line true) := by
  rintro ⟨F, hF, -, -, -⟩
  exact (Anticommuting.isEmpty_leftLinear F).false hF

open Polynomial in
attribute [local instance] linearSingleObj in
/-- Additivity counts: over the field with two elements the polynomials in one and in two variables
have the same products, so that a functor between these linear categories with one object can respect
composition and scalars and be an equivalence, but none is additive. -/
theorem not_isModuleEquivalent_polynomial :
    letI := trivialLeftAction (Discrete PUnit.{1}) (SingleObj (ZMod 2)[X])
    letI := trivialLeftAction (Discrete PUnit.{1}) (SingleObj (ZMod 2)[X][X])
    ¬ IsModuleEquivalent (ZMod 2) (Discrete PUnit.{1}) (SingleObj (ZMod 2)[X])
      (SingleObj (ZMod 2)[X][X]) := by
  rintro ⟨F, -, hF, -, hF'⟩
  exact not_exists_additive_equivalence_polynomial ⟨F, hF, hF'⟩

end ModuleEquivalentSanity

end TensorCat

end
