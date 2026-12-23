/-
Tests for the notion of `Canon.TensorCat.RibbonEquivalence`.
-/
import Canon.TensorCat.RibbonEquivalence
import Canon.Lemmas.TensorCat.Equivalence.Modular
import Canon.Lemmas.TensorCat.FusionCoeffValues
import Canon.Lemmas.TensorCat.PointedThree
import Canon.Lemmas.TensorCat.SignRep

/-!
# Tests for ribbon equivalence

Ribbon equivalence is tested on the pointed categories `TensorCat.Pointed b` of bicharacters,
where braidings and twists are explicit scalars:

* the toric code is ribbon equivalent to the toric code with the electric and the magnetic
  charge exchanged, two categories with different braidings; more generally an isomorphism of
  groups that matches the bicharacters and the twists gives a ribbon equivalence;
* both automorphisms of a ribbon equivalence are ribbon structures, so they are the identity on
  the unit object; the inverse of the twist of `ℤ/3` over the field with seven elements is not a twist
  for the same braiding, and is not ribbon equivalent to anything, not even to itself;
* a twist of `ℤ/3` that differs on an object and its dual is not ribbon equivalent to itself;
* ribbon equivalent pointed categories have the same twists up to a bijection of the groups;
  so the toric code is not ribbon equivalent to the three-fermion theory, which has the same
  fusion rules;
* the super lines carry two ribbon structures that are not ribbon equivalent, although the
  braided category is the same;
* the lines with the super braiding and with the trivial braiding are not ribbon equivalent,
  although they are equivalent as monoidal categories with trivial twists;
* the category of `ℤ/3` over the field with seven elements is ribbon equivalent to itself by
  the equivalence that exchanges the two nontrivial objects;
* the rational representations of the group of signs are not ribbon equivalent to the
  rational vector spaces, although forgetting the action is a braided tensor functor that
  preserves the twists.

The relation is reflexive on ribbon structures, symmetric and transitive, refines braided equivalence, and
preserves what is built from the braiding and the twist: ribbon and modular structures, the
rank, the S-matrix and the T-matrix.
-/

namespace TensorCat.RibbonEquivalenceSanity

open CategoryTheory MonoidalCategory

universe w v u u₁ u₂ u₃

/-! ### Examples on pointed categories -/

section Examples

/-- Example. An isomorphism `φ` of groups that carries the bicharacter `b` to `b'` and the
scalars `t` to `t'` gives a ribbon equivalence of the pointed categories with these
automorphisms, when `t` satisfies the twist condition `t (x + y) = b(x, y) b(y, x) t x t y` and
`t (-x) = t x`. -/
theorem isRibbonEquivalent_autOfUnits_of_addEquiv {G H : Type u} {k : Type v} [AddCommGroup G]
    [AddCommGroup H] [Field k] (b : Bicharacter G k) (b' : Bicharacter H k) (φ : G ≃+ H)
    (hb : ∀ x y, b'.toFun (φ x) (φ y) = b.toFun x y) (t : G → kˣ) (t' : H → kˣ)
    (ht : ∀ x, t' (φ x) = t x)
    (htw : ∀ x y : G, t (x + y) = b.toFun x y * b.toFun y x * (t x * t y))
    (hneg : ∀ x : G, t (-x) = t x) :
    IsRibbonEquivalent k (Pointed.autOfUnits (b := b) t) (Pointed.autOfUnits (b := b') t') := by
  let _ := Pointed.mapAddEquivBraided b b' φ hb
  exact IsRibbonEquivalent.of_preservesTwist (Pointed.mapAddEquiv b b' φ)
    (IsTensorFunctor.of_isEquivalence _) ((Pointed.isRibbon_autOfUnits_iff t).2 ⟨(Pointed.isTwist_autOfUnits_iff t).2 htw, hneg⟩)
    (Pointed.mapAddEquiv_map_autOfUnits b b' φ t t' ht)

/-- Example. The toric code, with the twist of its quadratic form, is ribbon equivalent to
the toric code with the electric and the magnetic charge exchanged. -/
theorem isRibbonEquivalent_toric_exchanged (k : Type v) [Field k] :
    IsRibbonEquivalent k (Pointed.quadraticTwist (Pointed.toricBicharacter k))
      (Pointed.quadraticTwist (Pointed.exchangedToricBicharacter k)) :=
  isRibbonEquivalent_autOfUnits_of_addEquiv (Pointed.toricBicharacter k)
    (Pointed.exchangedToricBicharacter k) AddEquiv.prodComm
    (Pointed.exchangedToricBicharacter_prodComm k) (Pointed.toricBicharacter k).quadratic
    (Pointed.exchangedToricBicharacter k).quadratic
    (fun x => Pointed.exchangedToricBicharacter_prodComm k x x)
    ((Pointed.isTwist_autOfUnits_iff _).1
      (Pointed.isRibbon_quadraticTwist (Pointed.toricBicharacter k)).1)
    ((Pointed.isRibbon_autOfUnits_iff _).1
      (Pointed.isRibbon_quadraticTwist (Pointed.toricBicharacter k))).2

/-- Property. Ribbon equivalent pointed categories have the same twists, up to a bijection
of the groups. -/
theorem exists_equiv_of_isRibbonEquivalent_autOfUnits {G H : Type u} {k : Type v}
    [AddCommGroup G] [AddCommGroup H] [Field k] {b : Bicharacter G k} {b' : Bicharacter H k}
    {t : G → kˣ} {t' : H → kˣ}
    (h : IsRibbonEquivalent k (Pointed.autOfUnits (b := b) t)
      (Pointed.autOfUnits (b := b') t')) :
    ∃ σ : G ≃ H, ∀ x, t' (σ x) = t x := by
  obtain ⟨φ, -, hT, -, -⟩ := h.exists_simpleClass_equiv
  refine ⟨(Pointed.simpleClassEquiv (b := b)).symm.trans
    (φ.trans (Pointed.simpleClassEquiv (b := b'))), fun x => Units.ext ?_⟩
  have h1 := hT ((Pointed.simpleClassEquiv (b := b)).symm x)
  rw [Pointed.twistScalar_autOfUnits, Pointed.twistScalar_autOfUnits, Pointed.deg_out,
    Pointed.deg_out, Equiv.apply_symm_apply] at h1
  exact h1

/-- Non-example. The toric code and the three-fermion theory, with the twists of their
quadratic forms, are not ribbon equivalent: the first has three simple objects of twist
`1`, the second only one. -/
theorem not_isRibbonEquivalent_toric_threeFermion :
    ¬ IsRibbonEquivalent ℚ (Pointed.quadraticTwist (Pointed.toricBicharacter ℚ))
      (Pointed.quadraticTwist (Pointed.threeFermionBicharacter ℚ)) := by
  intro h
  obtain ⟨σ, hσ⟩ := exists_equiv_of_isRibbonEquivalent_autOfUnits h
  have key : ∀ y : ZMod 2 × ZMod 2,
      ((Pointed.threeFermionBicharacter ℚ).quadratic y : ℚ) = 1 → y = 0 := by
    intro y hy
    rw [Pointed.threeFermionBicharacter, Bicharacter.ofSign_quadratic] at hy
    revert hy
    have hc : ∀ y : ZMod 2 × ZMod 2,
        y = 0 ∨ Pointed.threeFermionSign y y = -1 := by decide
    rcases hc y with h0 | h1
    · exact fun _ => h0
    · rw [h1]
      norm_num
  have h0 : σ (0, 0) = 0 := key _ (by
    rw [hσ, Pointed.toricBicharacter, Bicharacter.ofSign_quadratic]
    have : Pointed.toricSign (0, 0) (0, 0) = 1 := by decide
    rw [this]
    norm_num)
  have h1 : σ (0, 1) = 0 := key _ (by
    rw [hσ, Pointed.toricBicharacter, Bicharacter.ofSign_quadratic]
    have : Pointed.toricSign (0, 1) (0, 1) = 1 := by decide
    rw [this]
    norm_num)
  have h2 : ((0, 0) : ZMod 2 × ZMod 2) = (0, 1) := σ.injective (h0.trans h1.symm)
  revert h2
  decide

/-- Non-example. The super lines carry the ribbon structures with twists `(1, -1)` and
`(1, 1)`; they are not ribbon equivalent, although the braided category is the same. -/
theorem not_isRibbonEquivalent_super_twists :
    ¬ IsRibbonEquivalent ℚ (Pointed.quadraticTwist (Pointed.superBicharacter ℚ))
      (Pointed.autOfUnits (b := Pointed.superBicharacter ℚ) 1) := by
  rintro ⟨-, -, F, hB, hF, hE, hθ⟩
  have := hF.additive
  have := hF.linear
  have h1 := congrArg Pointed.scalar (hθ ⟨1⟩)
  rw [Pointed.scalar_map_of_linear] at h1
  change (((Pointed.superBicharacter ℚ).quadratic 1 : ℚˣ) : ℚ) = ((1 : ℚˣ) : ℚ) at h1
  have h2 : Pointed.superSign 1 1 = -1 := by decide
  have h3 : (((Pointed.superBicharacter ℚ).quadratic 1 : ℚˣ) : ℚ) =
      ((Pointed.superSign 1 1 : ℤ) : ℚ) := Bicharacter.ofSign_quadratic ℚ _ _ _ 1
  rw [h3, h2] at h1
  norm_num at h1

/-- Property. Both automorphisms of the previous test are ribbon structures on the super
lines. -/
theorem isRibbon_super_twists :
    IsRibbon (Pointed.quadraticTwist (Pointed.superBicharacter ℚ)) ∧
      IsRibbon (Pointed.autOfUnits (b := Pointed.superBicharacter ℚ) 1) := by
  refine ⟨Pointed.isRibbon_quadraticTwist _, ?_⟩
  rw [Pointed.isRibbon_autOfUnits_iff, Pointed.isTwist_autOfUnits_iff]
  refine ⟨fun x y => ?_, fun x => rfl⟩
  have h : ∀ x y : ZMod 2, Pointed.superSign x y * Pointed.superSign y x = 1 := by decide
  have h' := congrArg (Units.map (Int.castRingHom ℚ : ℤ →* ℚ)) (h x y)
  rw [map_mul, map_one] at h'
  change (1 : ℚˣ) = (Pointed.superBicharacter ℚ).toFun x y *
    (Pointed.superBicharacter ℚ).toFun y x * (1 * 1)
  rw [mul_one, mul_one]
  exact h'.symm

/-- Non-example. The lines with the super braiding and the lines with the trivial braiding,
both with trivial twists, are not ribbon equivalent: no equivalence between them is braided,
although relabelling is a monoidal equivalence that preserves the twists. -/
theorem not_isRibbonEquivalent_parity_trivial :
    ¬ IsRibbonEquivalent ℚ (Pointed.autOfUnits (b := Pointed.parityBicharacter ℚ) 1)
      (Pointed.autOfUnits (b := Pointed.trivialBicharacter ℚ (ZMod 2)) 1) := by
  rintro ⟨-, -, F, hB, hF, hE, -⟩
  have := hF.faithful
  exact Pointed.no_faithful_braided_parity_trivial ℚ (by norm_num) F

/-- Property. Both automorphisms of the previous test are ribbon structures: the failure is due
to the braidings alone. -/
theorem isRibbon_parity_trivial :
    IsRibbon (Pointed.autOfUnits (b := Pointed.parityBicharacter ℚ) 1) ∧
      IsRibbon (Pointed.autOfUnits (b := Pointed.trivialBicharacter ℚ (ZMod 2)) 1) := by
  refine ⟨(Pointed.isRibbon_autOfUnits_iff _).2
      ⟨(Pointed.isTwist_autOfUnits_iff _).2 fun x y => ?_, fun x => rfl⟩,
    (Pointed.isRibbon_autOfUnits_iff _).2
      ⟨(Pointed.isTwist_autOfUnits_iff _).2 fun x y => ?_, fun x => rfl⟩⟩
  · have h : ∀ x y : ZMod 2, Pointed.paritySign x y * Pointed.paritySign y x = 1 := by decide
    have h' := congrArg (Units.map (Int.castRingHom ℚ : ℤ →* ℚ)) (h x y)
    rw [map_mul, map_one] at h'
    change (1 : ℚˣ) = (Pointed.parityBicharacter ℚ).toFun x y *
      (Pointed.parityBicharacter ℚ).toFun y x * (1 * 1)
    rw [mul_one, mul_one]
    exact h'.symm
  · change (1 : ℚˣ) = 1 * 1 * (1 * 1)
    simp

section Seven

attribute [local instance] Pointed.fact_prime_seven

/-- Non-example. On the category of `ℤ/3` over the field with seven elements, the inverse of
the twist `(1, 2, 2)` is not a twist for the same braiding. -/
theorem not_isTwist_twistThree_symm : ¬ IsTwist Pointed.twistThree.symm := by
  intro h
  have h1 := congrArg Pointed.scalar (h ⟨1⟩ ⟨1⟩)
  revert h1
  simp only [Pointed.twistThree, Pointed.autOfUnits, Iso.symm_hom]
  decide

/-- Non-example. The category of `ℤ/3` over the field with seven elements, with the inverse
`(1, 4, 4)` of its twist, is not ribbon equivalent to itself: the inverse twist is not a
twist for the same braiding, and ribbon equivalence relates ribbon categories only. -/
theorem not_isRibbonEquivalent_twistThree_symm :
    ¬ IsRibbonEquivalent (ZMod 7) Pointed.twistThree.symm Pointed.twistThree.symm :=
  fun h => not_isTwist_twistThree_symm h.1.1

/-- The balancing scalars `θ_x = b(x, x) b(x, 1)` on `ℤ/3`, that is `(1, 4, 1)`: the twist
multiplied by a character. -/
def balancedThree : 𝟭 (Pointed Pointed.bicharThree) ≅ 𝟭 (Pointed Pointed.bicharThree) :=
  Pointed.autOfUnits fun x => Pointed.bicharThree.toFun x x * Pointed.bicharThree.toFun x 1

/-- Property. The scalars `(1, 4, 1)` satisfy the balancing axiom and differ on `1` and on its
dual `2`, so they are a twist and no ribbon structure. -/
theorem isTwist_balancedThree_not_isRibbon : IsTwist balancedThree ∧ ¬ IsRibbon balancedThree := by
  rw [balancedThree, Pointed.isRibbon_autOfUnits_iff, Pointed.isTwist_autOfUnits_iff]
  decide

/-- Non-example. A balanced category that is not ribbon is not ribbon equivalent to itself. -/
theorem not_isRibbonEquivalent_balancedThree :
    ¬ IsRibbonEquivalent (ZMod 7) balancedThree balancedThree :=
  fun h => isTwist_balancedThree_not_isRibbon.2 h.1

/-- Example. The category of `ℤ/3` over the field with seven elements is ribbon equivalent
to itself by the equivalence that sends every object to its dual: the twist of an object
and of its dual agree. -/
theorem isRibbonEquivalent_twistThree_neg :
    IsRibbonEquivalent (ZMod 7) Pointed.twistThree Pointed.twistThree := by
  have hb : ∀ x y : ZMod 3, Pointed.bicharThree.toFun (AddEquiv.neg (ZMod 3) x)
      (AddEquiv.neg (ZMod 3) y) = Pointed.bicharThree.toFun x y := by decide
  exact isRibbonEquivalent_autOfUnits_of_addEquiv Pointed.bicharThree Pointed.bicharThree
    (AddEquiv.neg (ZMod 3)) hb _ _ (fun x => hb x x) (by decide) (by decide)

end Seven

/-- Non-example. The finite-dimensional rational representations of the group of signs are
not ribbon equivalent to the finite-dimensional rational vector spaces, both with the
identity twist: forgetting the action is a braided tensor functor that preserves the twists,
but the representations have two classes of simple objects, the trivial line and the sign
line. -/
theorem not_isRibbonEquivalent_fdRep_forget :
    ¬ IsRibbonEquivalent ℚ (Iso.refl (𝟭 (FDRep ℚ ℤˣ))) (Iso.refl (𝟭 (FGModuleCat ℚ))) := by
  intro h
  have h1 : rank (FDRep ℚ ℤˣ) = 1 := h.rank_eq.trans (rank_fgModuleCat ℚ)
  let χ : ℤˣ →* ℚ := (Int.castRingHom ℚ : ℤ →* ℚ).comp (Units.coeHom ℤ)
  have s1 : Simple (characterLine (1 : ℤˣ →* ℚ)) :=
    fdRep_simple_of_simple_forget _
      (fgModuleCat_simple_of_finrank_eq_one (finrank_characterLine (1 : ℤˣ →* ℚ)))
  have s2 : Simple (characterLine χ) :=
    fdRep_simple_of_simple_forget _ (fgModuleCat_simple_of_finrank_eq_one (finrank_characterLine χ))
  have hsub : Subsingleton (SimpleClass (FDRep ℚ ℤˣ)) := (Nat.card_eq_one_iff_unique.1 h1).1
  have heq : SimpleClass.mk (characterLine (1 : ℤˣ →* ℚ)) = SimpleClass.mk (characterLine χ) :=
    Subsingleton.elim _ _
  obtain ⟨e⟩ := (SimpleClass.mk_eq_mk_iff _ _).1 heq
  have h2 := DFunLike.congr_fun (eq_of_characterLine_iso e) (-1)
  have h3 : χ (-1) = -1 := by simp [χ]
  rw [h3, MonoidHom.one_apply] at h2
  norm_num at h2

/-- Property. Both identity automorphisms of the previous test are ribbon structures, the two
categories being symmetric. -/
theorem isRibbon_refl_fdRep_fgModuleCat :
    IsRibbon (Iso.refl (𝟭 (FDRep ℚ ℤˣ))) ∧ IsRibbon (Iso.refl (𝟭 (FGModuleCat ℚ))) :=
  ⟨⟨fun X Y => by simp, fun X => rightAdjointMate_id⟩,
    ⟨fun X Y => by simp, fun X => rightAdjointMate_id⟩⟩

end Examples

/-! ### Properties -/

section Relation

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] [RightRigidCategory D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E] [RightRigidCategory E]
  {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D} {θ'' : 𝟭 E ≅ 𝟭 E}

/-- Property. Ribbon equivalence is reflexive on ribbon structures. -/
theorem isRibbonEquivalent_refl (hθ : IsRibbon θ) : IsRibbonEquivalent k θ θ :=
  IsRibbonEquivalent.refl k hθ

/-- Property. An automorphism is ribbon equivalent to itself exactly when it is a ribbon
structure. -/
theorem isRibbonEquivalent_self_iff : IsRibbonEquivalent k θ θ ↔ IsRibbon θ :=
  ⟨fun h => h.1, fun h => IsRibbonEquivalent.refl k h⟩

/-- Property. Both automorphisms of a ribbon equivalence are ribbon structures. -/
theorem isRibbon_of_isRibbonEquivalent (h : IsRibbonEquivalent k θ θ') :
    IsRibbon θ ∧ IsRibbon θ' :=
  ⟨h.1, h.2.1⟩

/-- Property. Both automorphisms of a ribbon equivalence are the identity on the unit
object. -/
theorem app_unit_of_isRibbonEquivalent (h : IsRibbonEquivalent k θ θ') :
    θ.hom.app (𝟙_ C) = 𝟙 (𝟙_ C) ∧ θ'.hom.app (𝟙_ D) = 𝟙 (𝟙_ D) :=
  ⟨h.1.1.app_unit, h.2.1.1.app_unit⟩

/-- Property. A braided tensor functor that is an equivalence and carries a ribbon structure
`θ` to an automorphism `θ'` gives a ribbon equivalence: that `θ'` is a ribbon structure
follows. -/
theorem isRibbonEquivalent_of_preservesTwist (F : C ⥤ D) [F.Braided]
    (hF : IsTensorFunctor k F) [F.IsEquivalence] (hθ : IsRibbon θ)
    (h : ∀ X : C, F.map (θ.hom.app X) = θ'.hom.app (F.obj X)) : IsRibbonEquivalent k θ θ' :=
  IsRibbonEquivalent.of_preservesTwist F hF hθ h

/-- Property. Ribbon equivalence is symmetric: the inverse of a braided equivalence that
preserves the twists is braided and preserves the twists. -/
theorem isRibbonEquivalent_symm (h : IsRibbonEquivalent k θ θ') : IsRibbonEquivalent k θ' θ :=
  h.symm

/-- Property. Ribbon equivalence is transitive. -/
theorem isRibbonEquivalent_trans (h₁ : IsRibbonEquivalent k θ θ')
    (h₂ : IsRibbonEquivalent k θ' θ'') : IsRibbonEquivalent k θ θ'' :=
  h₁.trans h₂

/-- Property. Ribbon equivalence of two ribbon structures is given by a braided tensor functor that is
an equivalence and preserves the twists in the sense of `TensorCat.PreservesTwist`. -/
theorem isRibbonEquivalent_iff_preservesTwist :
    IsRibbonEquivalent k θ θ' ↔
      IsRibbon θ ∧ IsRibbon θ' ∧
        ∃ (F : C ⥤ D) (_ : F.Braided), IsTensorFunctor k F ∧ F.IsEquivalence ∧
          PreservesTwist F θ θ' :=
  isRibbonEquivalent_iff

/-- Property. Ribbon equivalence in terms of equivalences of categories: both automorphisms
are ribbon structures and some equivalence has a braided monoidal linear functor that preserves them. -/
theorem isRibbonEquivalent_iff_equivalence :
    IsRibbonEquivalent k θ θ' ↔
      IsRibbon θ ∧ IsRibbon θ' ∧
        ∃ (e : C ≌ D) (_ : e.functor.Braided), e.functor.Additive ∧ e.functor.Linear k ∧
          ∀ X : C, e.functor.map (θ.hom.app X) = θ'.hom.app (e.functor.obj X) :=
  isRibbonEquivalent_iff_exists_equivalence

/-- Property. Ribbon equivalent categories are braided equivalent. -/
theorem isBraidedEquivalent_of_isRibbonEquivalent (h : IsRibbonEquivalent k θ θ') :
    IsBraidedEquivalent k C D :=
  h.isBraidedEquivalent

/-- Property. For the identity automorphisms, when they are ribbon structures (the
braidings are symmetric), ribbon equivalence is braided equivalence. -/
theorem isRibbonEquivalent_refl_iff_isBraidedEquivalent (hC : IsRibbon (Iso.refl (𝟭 C)))
    (hD : IsRibbon (Iso.refl (𝟭 D))) :
    IsRibbonEquivalent k (Iso.refl (𝟭 C)) (Iso.refl (𝟭 D)) ↔ IsBraidedEquivalent k C D := by
  refine ⟨fun h => h.isBraidedEquivalent, ?_⟩
  rintro ⟨F, hB, hF, hE⟩
  exact ⟨hC, hD, F, hB, hF, hE, fun X => F.map_id X⟩

/-- Property. Ribbon equivalent categories have the same number of classes of simple
objects. -/
theorem rank_eq_of_isRibbonEquivalent (h : IsRibbonEquivalent k θ θ') : rank C = rank D :=
  h.rank_eq

/-- Property. The relation says that some braided tensor functor is an equivalence and a ribbon
functor from `θ` to `θ'`. -/
theorem isRibbonEquivalent_iff_isRibbonFunctor :
    IsRibbonEquivalent k θ θ' ↔
      ∃ (F : C ⥤ D) (_ : F.Braided), IsTensorFunctor k F ∧ F.IsEquivalence ∧
        IsRibbonFunctor F θ θ' := by
  constructor
  · rintro ⟨hθ, hθ', F, hB, hF, hE, hP⟩
    exact ⟨F, hB, hF, hE, hθ, hθ', hP⟩
  · rintro ⟨F, hB, hF, hE, hθ, hθ', hP⟩
    exact ⟨hθ, hθ', F, hB, hF, hE, hP⟩

/-- Property. Along a ribbon equivalence both categories are modular or neither is. -/
theorem isModular_iff_of_isRibbonEquivalent (h : IsRibbonEquivalent k θ θ') :
    IsModular k θ ↔ IsModular k θ' :=
  h.isModular_iff

/-- Property. Ribbon equivalent categories have the same S-matrix and the same T-matrix, up
to a bijection of the classes of simple objects. -/
theorem exists_equiv_sMatrix_tMatrix_of_isRibbonEquivalent [DecidableEq (SimpleClass C)]
    [DecidableEq (SimpleClass D)] (h : IsRibbonEquivalent k θ θ') :
    ∃ φ : SimpleClass C ≃ SimpleClass D,
      (∀ a b : SimpleClass C, sMatrix k θ' (φ a) (φ b) = sMatrix k θ a b) ∧
      ∀ a b : SimpleClass C, tMatrix k θ' (φ a) (φ b) = tMatrix k θ a b :=
  h.exists_simpleClass_equiv_matrices

end Relation

end TensorCat.RibbonEquivalenceSanity
