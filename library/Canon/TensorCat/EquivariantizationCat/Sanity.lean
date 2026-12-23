/-
Tests for the equivariantization of a category with a group action, as a category.
-/
import Canon.CategoryTheory.Monoidal.Fusion.Equivariantization.Sanity
import Canon.Lemmas.CategoryTheory.CategoryActionBiproduct
import Canon.Lemmas.TensorCat.CategoryActionLink
import Canon.Lemmas.TensorCat.EquivariantObjectLink
import Canon.TensorCat.CategoryGroupAction.Examples
import Canon.TensorCat.EquivariantizationCat
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.Action.Basic

/-!
# Tests for the equivariantization as a category

For an action `T` of a group `G` on a category `C`, the tests below concern the category
`TensorCat.equivariantizationCat T` of equivariant objects and its forgetful functor
`TensorCat.equivariantizationCatForget T` to `C`.

* Link: the category is equivalent, by a functor that is the identity on objects and commutes
  with the forgetful functors, to the category of the equivariant objects
  `TensorCat.EquivariantObject T`; for the action given by a monoidal functor to the
  autoequivalences it is equivalent, over the forgetful functors, to the category
  `S.Equivariantization` of the equivariant objects of that monoidal functor.
* General properties: the forgetful functor is faithful and reflects isomorphisms; the
  structure isomorphisms form a natural isomorphism from the forgetful functor followed by
  the action of an element to the forgetful functor; when `C` is Karoubian, so is the
  equivariantization: idempotents split and two objects have a direct sum.
* Linear structure: when `C` is `k`-linear and the group acts by `k`-linear functors, the
  morphisms of the equivariantization between two objects form a `k`-submodule of the
  morphisms of `C`.
* The trivial group: the forgetful functor is an equivalence.
* The trivial action of a group `G`: the equivariantization is the category
  `Action C G` of the objects of `C` with an action of `G`.
* The trivial action of the permutations of `Bool` on sets: the morphisms from `Bool` with
  the permutation action to `Bool` with the identity action are the two constant maps, there
  is no morphism in the other direction, and the forgetful functor is not full.
* The trivial action of the group `ℤˣ` of signs on the rational vector spaces: the only
  morphism from the trivial to the sign representation is zero, every linear endomorphism of
  the line is an endomorphism of the sign representation, and the two are not isomorphic.
* Translations of a non-trivial group on its own discrete category: the equivariantization
  is empty.
-/

namespace TensorCat.EquivariantizationCatSanity

open CategoryTheory

open CategoryTheory.CategoryAction (Equivariantization)

open CategoryTheory.CategoryAction.EquivariantizationSanity (Equivariantization.forget)

universe w' w v u

section General

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] (T : CategoryGroupAction G C)

/-- The functor to the category of the equivariant objects
`TensorCat.EquivariantObject T`, the identity on objects. -/
def toEquivariantObject : equivariantizationCat T ⥤ EquivariantObject T where
  obj X := X
  map f := ⟨f.1, f.2⟩

/-- The functor in the other direction, the identity on objects. -/
def ofEquivariantObject : EquivariantObject T ⥤ equivariantizationCat T where
  obj X := X
  map f := ⟨f.hom, f.comm⟩

/-- The two functors form an equivalence of categories. -/
def equivalence : equivariantizationCat T ≌ EquivariantObject T where
  functor := toEquivariantObject T
  inverse := ofEquivariantObject T
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp X :=
    (Category.comp_id _).trans ((toEquivariantObject T).map_id X)

/-- The category is the category of the equivariant objects `TensorCat.EquivariantObject T`:
the two are equivalent by a functor that is the identity on objects and commutes with the
forgetful functors. -/
theorem exists_equivalence_comp_forget :
    ∃ e : equivariantizationCat T ≌ EquivariantObject T,
      e.functor ⋙ EquivariantObject.forget T = equivariantizationCatForget T ∧
        ∀ X : equivariantizationCat T, e.functor.obj X = X :=
  ⟨equivalence T, rfl, fun _ => rfl⟩

/-- For the action given by a monoidal functor `S` from the group to the autoequivalences,
the category is the category `S.Equivariantization` of the equivariant objects of `S`: the two
are equivalent by a functor that commutes with the forgetful functors, that of
`S.Equivariantization` being the helper of its own tests. -/
theorem exists_equivalence_categoryAction_comp_forget (S : CategoryAction G C) :
    ∃ e : equivariantizationCat (CategoryGroupAction.ofCategoryAction S) ≌ S.Equivariantization,
      e.functor ⋙ Equivariantization.forget S =
        equivariantizationCatForget (CategoryGroupAction.ofCategoryAction S) :=
  ⟨(equivalence _).trans (EquivariantObject.equivalenceOfCategoryAction S).symm, rfl⟩

/-- Every action is given by a monoidal functor to the autoequivalences, so that a statement
about the equivariantizations of all such monoidal functors holds for all actions. -/
theorem exists_ofCategoryAction_eq : ∃ S : CategoryAction G C,
    CategoryGroupAction.ofCategoryAction S = T :=
  ⟨T.toCategoryAction, T.ofCategoryAction_toCategoryAction⟩

/-- The forgetful functor is faithful: a morphism of the equivariantization is determined by
its underlying morphism of `C`. -/
theorem forget_faithful : (equivariantizationCatForget T).Faithful where
  map_injective h := Subtype.ext h

/-- The forgetful functor reflects isomorphisms: a morphism of the equivariantization whose
underlying morphism is an isomorphism of `C` is an isomorphism. -/
theorem isIso_of_isIso_forget_map {X Y : equivariantizationCat T} (f : X ⟶ Y)
    [IsIso ((equivariantizationCatForget T).map f)] : IsIso f := by
  have hf : IsIso f.1 := ‹IsIso ((equivariantizationCatForget T).map f)›
  refine ⟨⟨⟨inv f.1, fun g => ?_⟩, Subtype.ext (IsIso.hom_inv_id f.1),
    Subtype.ext (IsIso.inv_hom_id f.1)⟩⟩
  rw [← cancel_mono f.1, Category.assoc, IsIso.inv_hom_id, Category.comp_id, Category.assoc,
    f.2 g, ← Functor.map_comp_assoc, IsIso.inv_hom_id, CategoryTheory.Functor.map_id,
    Category.id_comp]

/-- The forgetful functor is invariant under the action: for every `g` the structure
isomorphisms `u_g : F_g X ≅ X` of the equivariant objects form a natural isomorphism from the
forgetful functor followed by `F_g` to the forgetful functor. -/
theorem exists_forget_comp_F_iso (g : G) :
    ∃ e : equivariantizationCatForget T ⋙ T.F g ≅ equivariantizationCatForget T,
      ∀ X : equivariantizationCat T, e.hom.app X = (EquivariantObject.u X g).hom :=
  ⟨NatIso.ofComponents (fun X => EquivariantObject.u X g) (fun f => (f.2 g).symm),
    fun _ => rfl⟩

end General

section Karoubian

open Limits

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] (T : CategoryGroupAction G C)

/-- When `C` is idempotent complete, so is the equivariantization: the image in `C` of an
idempotent endomorphism of an equivariant object carries an equivariant structure. -/
theorem isIdempotentComplete_equivariantizationCat [IsIdempotentComplete C] :
    IsIdempotentComplete (equivariantizationCat T) := by
  obtain ⟨S, rfl⟩ := exists_ofCategoryAction_eq T
  have h : IsIdempotentComplete S.Equivariantization :=
    CategoryAction.EquivariantizationSanity.isIdempotentComplete_equivariantization S
  exact Idempotents.Equivalence.isIdempotentComplete
    ((equivalence (CategoryGroupAction.ofCategoryAction S)).trans
      (EquivariantObject.equivalenceOfCategoryAction S).symm).symm h

/-- When `C` is additive and the group acts by additive functors, two objects of the
equivariantization have a direct sum: an object `Z` with inclusions `i₁`, `i₂` and
projections `p₁`, `p₂` that are morphisms of the equivariantization, such that
`p₁ ∘ i₁ = 1`, `p₂ ∘ i₂ = 1` and, in `C`, `i₁ ∘ p₁ + i₂ ∘ p₂ = 1`. -/
theorem exists_directSum [Preadditive C] [∀ g, (T.F g).Additive] [HasFiniteBiproducts C]
    (X Y : equivariantizationCat T) :
    ∃ (Z : equivariantizationCat T) (i₁ : X ⟶ Z) (i₂ : Y ⟶ Z) (p₁ : Z ⟶ X) (p₂ : Z ⟶ Y),
      i₁ ≫ p₁ = 𝟙 X ∧ i₂ ≫ p₂ = 𝟙 Y ∧
        (equivariantizationCatForget T).map p₁ ≫ (equivariantizationCatForget T).map i₁ +
            (equivariantizationCatForget T).map p₂ ≫ (equivariantizationCatForget T).map i₂ =
          𝟙 ((equivariantizationCatForget T).obj Z) := by
  obtain ⟨S, rfl⟩ := exists_ofCategoryAction_eq T
  have hS : ∀ g, (S.act g).Additive := fun g =>
    ‹∀ g, ((CategoryGroupAction.ofCategoryAction S).F g).Additive› g
  have : HasFiniteBiproducts S.Equivariantization := Equivariantization.hasFiniteBiproducts
  have : HasBinaryBiproducts S.Equivariantization := hasBinaryBiproducts_of_finite_biproducts _
  let e := (equivalence (CategoryGroupAction.ofCategoryAction S)).trans
    (EquivariantObject.equivalenceOfCategoryAction S).symm
  let X' : S.Equivariantization := e.functor.obj X
  let Y' : S.Equivariantization := e.functor.obj Y
  let back {A B : S.Equivariantization} (f : A ⟶ B) :
      (e.inverse.obj A : equivariantizationCat (CategoryGroupAction.ofCategoryAction S)) ⟶
        e.inverse.obj B := e.inverse.map f
  refine ⟨e.inverse.obj (X' ⊞ Y'), back (biprod.inl : X' ⟶ X' ⊞ Y'),
    back (biprod.inr : Y' ⟶ X' ⊞ Y'), back (biprod.fst : X' ⊞ Y' ⟶ X'),
    back (biprod.snd : X' ⊞ Y' ⟶ Y'), ?_, ?_, ?_⟩
  · exact Subtype.ext
      (congrArg CategoryAction.EquivariantObject.Hom.hom (biprod.inl_fst (X := X') (Y := Y')))
  · exact Subtype.ext
      (congrArg CategoryAction.EquivariantObject.Hom.hom (biprod.inr_snd (X := X') (Y := Y')))
  · exact congrArg CategoryAction.EquivariantObject.Hom.hom (biprod.total (X := X') (Y := Y'))

end Karoubian

section Linear

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] (T : CategoryGroupAction G C)

/-- When `C` is `k`-linear and the group acts by `k`-linear functors, the morphisms of the
equivariantization between two objects form a `k`-submodule of the morphisms of `C` between
the underlying objects: they contain zero and are closed under sums and scalar multiples. -/
theorem exists_submodule_forget_map (k : Type w') [Semiring k] [Preadditive C] [Linear k C]
    [∀ g, (T.F g).Additive] [∀ g, (T.F g).Linear k] (X Y : equivariantizationCat T) :
    ∃ S : Submodule k ((equivariantizationCatForget T).obj X ⟶
        (equivariantizationCatForget T).obj Y),
      ∀ φ, φ ∈ S ↔ ∃ f : X ⟶ Y, (equivariantizationCatForget T).map f = φ := by
  refine ⟨{ carrier := Set.range (equivariantizationCatForget T).map
            add_mem' := ?_, zero_mem' := ?_, smul_mem' := ?_ }, fun φ => Iff.rfl⟩
  · rintro _ _ ⟨f, rfl⟩ ⟨f', rfl⟩
    exact ⟨⟨f.1 + f'.1, fun g => by
      rw [Preadditive.comp_add, f.2, f'.2, Functor.map_add, Preadditive.add_comp]⟩, rfl⟩
  · exact ⟨⟨0, fun g => by rw [Limits.comp_zero, Functor.map_zero, Limits.zero_comp]⟩, rfl⟩
  · rintro r _ ⟨f, rfl⟩
    exact ⟨⟨r • f.1, fun g => by
      rw [Linear.comp_smul, f.2, Functor.map_smul, Linear.smul_comp]⟩, rfl⟩

end Linear

section TrivialGroup

variable {G : Type w} [Group G] [Subsingleton G] {C : Type u} [Category.{v} C]
  (T : CategoryGroupAction G C)

/-- For the trivial group the forgetful functor from the equivariantization to `C` is an
equivalence of categories. -/
theorem forget_isEquivalence_of_subsingleton :
    (equivariantizationCatForget T).IsEquivalence := by
  obtain ⟨S, rfl⟩ := exists_ofCategoryAction_eq T
  have h1 : ((equivalence (CategoryGroupAction.ofCategoryAction S)).trans
      (EquivariantObject.equivalenceOfCategoryAction S).symm).functor.IsEquivalence :=
    Equivalence.isEquivalence_functor _
  have h2 : (Equivariantization.forget S).IsEquivalence :=
    CategoryAction.EquivariantizationSanity.forget_isEquivalence_of_subsingleton S
  exact (inferInstance : (((equivalence (CategoryGroupAction.ofCategoryAction S)).trans
    (EquivariantObject.equivalenceOfCategoryAction S).symm).functor ⋙
      Equivariantization.forget S).IsEquivalence)

end TrivialGroup

section TrivialAction

variable (G : Type w) [Group G] (C : Type u) [Category.{v} C]

/-- For the trivial action the structure isomorphisms of an equivariant object are
multiplicative. -/
theorem trivial_u_mul (X : EquivariantObject (CategoryGroupAction.trivial G C)) (g h : G) :
    (X.u (g * h)).hom = (X.u h).hom ≫ (X.u g).hom :=
  (Category.id_comp _).symm.trans (X.comm g h)

/-- For the trivial action, an equivariant object is an object of `C` with an action
of the group, and a morphism of the equivariantization is a morphism commuting with the
actions. -/
def toAction : equivariantizationCat (CategoryGroupAction.trivial G C) ⥤ Action C G where
  obj := fun X : EquivariantObject (CategoryGroupAction.trivial G C) =>
    { V := X.obj
      ρ :=
        { toFun := fun g => (X.u g).hom
          map_one' := (cancel_epi (X.u 1).hom).1
            (((trivial_u_mul G C X 1 1).symm.trans (by rw [mul_one])).trans
              (Category.comp_id _).symm)
          map_mul' := fun g h => trivial_u_mul G C X g h } }
  map f := { hom := f.1, comm := fun g => f.2 g }

/-- For the trivial action of a group `G` on a category `C`, the equivariantization is the
category of the objects of `C` with an action of `G`: the functor that reads the structure
isomorphisms of an equivariant object as an action is an equivalence of categories, and it
commutes with the forgetful functors. -/
theorem toAction_isEquivalence_and_comp_forget :
    (toAction G C).IsEquivalence ∧
      toAction G C ⋙ Action.forget C G =
        equivariantizationCatForget (CategoryGroupAction.trivial G C) := by
  refine ⟨{ faithful := ⟨fun h => Subtype.ext (congrArg Action.Hom.hom h)⟩
            full := ⟨fun h => ⟨⟨h.hom, fun g => h.comm g⟩, rfl⟩⟩
            essSurj := ⟨fun A => ⟨(⟨A.V, fun g => A.ρAut g, fun g h => ?_⟩ :
              EquivariantObject (CategoryGroupAction.trivial G C)), ⟨Iso.refl _⟩⟩⟩ }, rfl⟩
  exact (Category.id_comp _).trans (A.ρ.map_mul g h)

end TrivialAction

section TrivialTypes

/-- The set `Bool` with every permutation acting by itself, as an object of the
equivariantization of the trivial action of the group of permutations of `Bool` on sets. -/
def permBool : equivariantizationCat (CategoryGroupAction.trivial (Equiv.Perm Bool) Type) :=
  ({ obj := Bool, u := fun g => g.toIso, comm := fun _ _ => rfl } :
    EquivariantObject (CategoryGroupAction.trivial (Equiv.Perm Bool) Type))

/-- The set `Bool` with every permutation acting by the identity. -/
def plainBool : equivariantizationCat (CategoryGroupAction.trivial (Equiv.Perm Bool) Type) :=
  ({ obj := Bool, u := fun _ => Iso.refl Bool, comm := fun _ _ => rfl } :
    EquivariantObject (CategoryGroupAction.trivial (Equiv.Perm Bool) Type))

/-- There is no morphism of the equivariantization from `Bool` with the identity action to
`Bool` with the permutation action: its underlying map would take values in the points fixed
by the transposition. -/
theorem isEmpty_hom_plainBool_permBool : IsEmpty (plainBool ⟶ permBool) := by
  refine ⟨fun f => ?_⟩
  have h := congrArg (fun φ : Bool ⟶ Bool => φ true) (f.2 (Equiv.swap true false))
  have h2 : f.1 true = Equiv.swap true false (f.1 true) := h
  have key : ∀ b : Bool, b ≠ Equiv.swap true false b := by decide
  exact key _ h2

/-- The morphisms of the equivariantization from `Bool` with the permutation action to
`Bool` with the identity action are the maps that are constant on the orbit, that is, the
two constant maps. -/
theorem exists_hom_permBool_plainBool_iff (φ : Bool → Bool) :
    (∃ f : permBool ⟶ plainBool, ∀ b : Bool,
        (equivariantizationCatForget (CategoryGroupAction.trivial (Equiv.Perm Bool) Type)).map
          f b = φ b) ↔ φ true = φ false := by
  constructor
  · rintro ⟨f, hf⟩
    have h := congrArg (fun ψ : Bool ⟶ Bool => ψ true) (f.2 (Equiv.swap true false))
    have h2 : f.1 (Equiv.swap true false true) = f.1 true := h
    rw [Equiv.swap_apply_left] at h2
    exact (hf true).symm.trans (h2.symm.trans (hf false))
  · intro h
    refine ⟨⟨TypeCat.ofHom fun _ => φ true, fun g => rfl⟩, fun b => ?_⟩
    cases b
    · exact h
    · rfl

/-- The forgetful functor is not full in general: the identity map of `Bool` is a morphism of
`C` between the underlying objects of two objects of the equivariantization, but there is no
morphism between these. -/
theorem not_full_forget_trivial :
    ¬ (equivariantizationCatForget
      (CategoryGroupAction.trivial (Equiv.Perm Bool) Type)).Full := fun _ =>
  isEmpty_hom_plainBool_permBool.false
    ((equivariantizationCatForget (CategoryGroupAction.trivial (Equiv.Perm Bool) Type)).preimage
      (X := plainBool) (Y := permBool) (𝟙 Bool))

end TrivialTypes

section Representations

/-- Multiplication by the sign `g` on the rational line, as an isomorphism of
rational vector spaces. -/
def signIso (g : ℤˣ) : ModuleCat.of ℚ ℚ ≅ ModuleCat.of ℚ ℚ :=
  (LinearEquiv.smulOfUnit (Units.map (Int.castRingHom ℚ : ℤ →* ℚ) g)).toModuleIso

/-- The rational line with the trivial action of the group `ℤˣ` of signs, as an object of the
equivariantization of the trivial action of `ℤˣ` on the rational vector spaces: the trivial
representation. -/
def trivRat : equivariantizationCat (CategoryGroupAction.trivial ℤˣ (ModuleCat.{0} ℚ)) :=
  ({ obj := ModuleCat.of ℚ ℚ, u := fun _ => Iso.refl _, comm := fun _ _ => rfl } :
    EquivariantObject (CategoryGroupAction.trivial ℤˣ (ModuleCat.{0} ℚ)))

/-- The rational line on which the sign `g` acts by multiplication by `g`: the sign
representation. -/
def signRat : equivariantizationCat (CategoryGroupAction.trivial ℤˣ (ModuleCat.{0} ℚ)) :=
  ({ obj := ModuleCat.of ℚ ℚ
     u := signIso
     comm := fun g h => (Category.id_comp _).trans (by
       ext
       change (((g * h : ℤˣ) : ℤ) : ℚ) * 1 = ((g : ℤ) : ℚ) * (((h : ℤ) : ℚ) * 1)
       push_cast
       ring) } :
    EquivariantObject (CategoryGroupAction.trivial ℤˣ (ModuleCat.{0} ℚ)))

/-- The only morphism of the equivariantization from the trivial to the sign representation
is zero. -/
theorem forget_map_trivRat_signRat (f : trivRat ⟶ signRat) :
    (equivariantizationCatForget (CategoryGroupAction.trivial ℤˣ (ModuleCat.{0} ℚ))).map f =
      0 := by
  obtain ⟨φ, hφ⟩ : ∃ φ : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ, φ = f.1 := ⟨f.1, rfl⟩
  have h : φ = φ ≫ (signIso (-1)).hom := hφ ▸ (Category.id_comp _).symm.trans (f.2 (-1))
  have h1 : (φ.hom (1 : ℚ) : ℚ) = (((-1 : ℤˣ) : ℤ) : ℚ) * (φ.hom (1 : ℚ) : ℚ) :=
    congrArg (fun ψ : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ => ψ.hom (1 : ℚ)) h
  change f.1 = 0
  rw [← hφ]
  ext
  change (φ.hom (1 : ℚ) : ℚ) = 0
  push_cast at h1
  linarith

/-- Every linear endomorphism of the rational line is an endomorphism of the sign
representation in the equivariantization. -/
theorem exists_hom_signRat_signRat (φ : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ) :
    ∃ f : signRat ⟶ signRat,
      (equivariantizationCatForget (CategoryGroupAction.trivial ℤˣ (ModuleCat.{0} ℚ))).map f =
        φ := by
  have h : ∀ g : ℤˣ, (signIso g).hom ≫ φ = φ ≫ (signIso g).hom := fun g => by
    ext
    change φ.hom (((g : ℤ) : ℚ) * (1 : ℚ)) = ((g : ℤ) : ℚ) * φ.hom (1 : ℚ)
    rw [← smul_eq_mul (b := (1 : ℚ)), map_smul, smul_eq_mul]
  exact ⟨⟨φ, h⟩, rfl⟩

/-- The trivial and the sign representation are not isomorphic in the equivariantization,
although their underlying vector spaces are equal. -/
theorem isEmpty_iso_trivRat_signRat : IsEmpty (trivRat ≅ signRat) := by
  refine ⟨fun e => ?_⟩
  have h : (equivariantizationCatForget (CategoryGroupAction.trivial ℤˣ (ModuleCat.{0} ℚ))).map
      (e.hom ≫ e.inv) = 𝟙 (ModuleCat.of ℚ ℚ) := by
    rw [e.hom_inv_id]
    rfl
  rw [Functor.map_comp, forget_map_trivRat_signRat, Limits.zero_comp] at h
  have h1 : (0 : ℚ) = 1 :=
    congrArg (fun ψ : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ => ψ.hom (1 : ℚ)) h
  exact zero_ne_one h1

end Representations

section Translation

/-- The equivariantization of the action of a non-trivial group on its own discrete category
by left translations is the empty category: an equivariant object would be a point fixed by
every translation. -/
theorem isEmpty_equivariantizationCat_translation (G : Type w) [Group G] [Nontrivial G] :
    IsEmpty (equivariantizationCat (CategoryGroupAction.ofMulAction G G)) := by
  refine ⟨fun X : EquivariantObject (CategoryGroupAction.ofMulAction G G) => ?_⟩
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have h : g • X.obj.as = X.obj.as := Discrete.eq_of_hom (X.u g).hom
  exact hg (mul_eq_right.1 h)

end Translation

end TensorCat.EquivariantizationCatSanity
