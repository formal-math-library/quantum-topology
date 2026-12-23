/-
Tests for the Picard 2-group of a braided fusion category and its nerve.
-/
import Canon.Lemmas.FurtherTheory.TensorCat.Picard.BimoduleInverse
import Canon.Lemmas.FurtherTheory.TensorCat.Picard.GroupoidComparison
import Canon.Lemmas.Published5.SuperPicard
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.TwoGroupNerve
import Canon.Published5.PicardTwoGroup
import Canon.TensorCat.Picard.Sanity

/-!
# Tests for the Picard 2-group of a braided fusion category

Let `C` be a braided fusion category, degenerate or not.

* The objects are the module categories whose bimodule category is invertible. The components of
  every braided crossed extension of `C` are objects, `C ⊕ C` is none.
* Some morphism joins two objects when their bimodule categories are equivalent; the zero functor is
  no morphism. The 2-group is presented by the Picard categorical group.
* The nerve is a connected Kan complex with the homotopy groups of `BPic(C)`. Every invertible
  module category is the edge of a loop, and a simplex of dimension three is not given by its faces.
* The base vertex has edge `C`, the tensor product as product, balanced by the inverse braiding, and
  the associator, which is the only one possible. Every vertex is joined to it.
* For non-degenerate `C` these are `picardClass`, `picardSSet` and `picardVertex`.
* The super vector spaces are degenerate: the odd part of an Ising category is an object of order
  two, and some bimodule equivalences and products of bimodule categories are not allowed.
* Over the lines of `ℤ/3` the balancing of the base vertex distinguishes the braiding from its
  reverse.
-/

noncomputable section

namespace Published5.PicardTwoGroupSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat
  TensorCat.SemisimpleModuleCat FurtherTheory Simplicial

open scoped Topology

universe w t

section Objects

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : FinTensorCat.{w, w, w + 1} k}
  [BraidedCategory C.carrier] [IsFusion k C.carrier]

/-- The objects are the module categories whose bimodule category is invertible. -/
theorem exists_obj_iff (M : SemisimpleModuleCat k C) :
    (∃ X : (picardTwoGroup k C).Obj, (picardTwoGroup k C).toBimod X = M.toBimod) ↔
      M.toBimod.IsInvertible := by
  rw [← PicardClosure.isInvertible_iff_isInvertible_toBimod]
  refine ⟨fun ⟨⟨N, hN⟩, h⟩ => ?_, fun h => ⟨⟨M, h⟩, rfl⟩⟩
  obtain ⟨_⟩ := N
  obtain ⟨_⟩ := M
  cases h
  exact hN

/-- The sum `C ⊕ C` is no object. -/
theorem not_exists_obj_eq_square :
    ¬ ∃ X : (picardTwoGroup k C).Obj,
      (picardTwoGroup k C).toBimod X = (self C).square.toBimod := fun h =>
  PicardClosure.not_isInvertible_square (self C)
    (PicardClosure.isInvertible_iff_isInvertible_toBimod.2 ((exists_obj_iff _).1 h))

/-- **The components of a braided crossed extension of `C`** are objects. -/
theorem exists_obj_component {G : Type t} [Group G] (E : BraidedGCrossedExtension k G C.carrier)
    (g : G) : ∃ X : (picardTwoGroup k C).Obj, X.1 = E.gradedExtension.componentModule g :=
  ⟨⟨_, PicardClosure.isInvertible_reverse_iff_of_fusion.1
    (E.centralStructure.isInvertible_componentModule g)⟩, rfl⟩

/-- Some morphism joins two objects exactly when their bimodule categories are equivalent. -/
theorem exists_isHom_iff (X Y : (picardTwoGroup k C).Obj) :
    (∃ F : (picardTwoGroup k C).toBimod X ⟶ (picardTwoGroup k C).toBimod Y,
      (picardTwoGroup k C).IsHom F) ↔
      ((picardTwoGroup k C).toBimod X).IsEquivalent ((picardTwoGroup k C).toBimod Y) :=
  ⟨fun ⟨F, hF⟩ => ⟨F, hF.2⟩, isEquivalent_of_toBimod⟩

/-- The zero functor of `C` is a module functor, but no morphism. -/
theorem exists_isModuleFunctor_not_isHom :
    ∃ F : (picardTwoGroup k C).toBimod (picardTwoGroup k C).unit ⟶
        (picardTwoGroup k C).toBimod (picardTwoGroup k C).unit,
      IsModuleFunctor F ∧ ¬ (picardTwoGroup k C).IsHom F := by
  have : Simple (𝟙_ C.carrier) := simple_unit_of_isSemisimple k
  let M := (self C).toBimod
  refine ⟨(FinBimodCat.toZero M ≫ FinBimodCat.ofZero M : M ⟶ M), fun m x => ?_, fun h => ?_⟩
  · refine IsZero.eq_of_src ?_ _ _
    exact FinBimodCat.isZero_zeroObject M
  · let F := (FinBimodCat.toZero M ≫ FinBimodCat.ofZero M : M ⟶ M).toFunctor
    let e := @Functor.asEquivalence _ _ _ _ F h.2
    let z := FinBimodCat.zeroObject M
    exact Simple.not_isZero (𝟙_ C.carrier) ((FinBimodCat.isZero_zeroObject M).of_iso
      (show (𝟙_ C.carrier : M.carrier) ≅ z from
        e.unitIso.app (𝟙_ C.carrier : M.carrier) ≪≫ (e.unitIso.app z).symm))

/-- The monoidal categories that it presents are those monoidally equivalent to the Picard
categorical group. -/
theorem nonempty_presentation_iff {P : Type*} [Category P] [MonoidalCategory P] :
    Nonempty ((picardTwoGroup k C).GroupPresentation P) ↔
      ∃ e : P ≌ PicardGroupoid k C, Nonempty e.functor.Monoidal :=
  FurtherTheory.nonempty_presentation_iff

/-- For a non-degenerate category it is `picardClass`. -/
theorem eq_picardClass (hC : HasTrivialMugerCenter C.carrier) :
    picardTwoGroup k C = picardClass k C hC :=
  rfl

end Objects

section Nerve

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : FinTensorCat.{w, w, w + 1} k}
  [BraidedCategory C.carrier] [IsFusion k C.carrier]

/-- For a non-degenerate category the nerve and its base vertex are `picardSSet` and
`picardVertex`. -/
theorem exists_eq_picardVertex (hC : HasTrivialMugerCenter C.carrier) :
    ∃ h : picardNerve C = picardSSet C hC, h ▸ picardPoint C = picardVertex C hC :=
  ⟨rfl, rfl⟩

attribute [local instance] PicardClasses.group in
/-- The nerve is a connected Kan complex. Its homotopy groups are the Picard group, the group of
invertible objects of `C`, the units of the field, and trivial groups. -/
theorem homotopy_picardNerve :
    SSet.KanComplex (picardNerve C) ∧ PathConnectedSpace (SSet.toTop.obj (picardNerve C)) ∧
      Nonempty (π_ 1 (SSet.toTop.obj (picardNerve C)) (SSet.realizationPoint (picardPoint C)) ≃*
        PicardClasses k C) ∧
      Nonempty (π_ 2 (SSet.toTop.obj (picardNerve C)) (SSet.realizationPoint (picardPoint C)) ≃*
        (Skeleton C.carrier)ˣ) ∧
      Nonempty (π_ 3 (SSet.toTop.obj (picardNerve C)) (SSet.realizationPoint (picardPoint C)) ≃*
        kˣ) ∧
      ∀ n, 4 ≤ n → Subsingleton
        (π_ n (SSet.toTop.obj (picardNerve C)) (SSet.realizationPoint (picardPoint C))) :=
  ⟨kanComplex_picardNerve C, pathConnectedSpace_picardNerve C,
    nonempty_pi_one_picardNerve_mulEquiv C, nonempty_pi_two_picardNerve_mulEquiv C,
    nonempty_pi_three_picardNerve_mulEquiv C, fun _ => subsingleton_pi_picardNerve_of_four_le C⟩

/-- Every invertible module category is the edge of a loop at the base vertex. -/
theorem exists_loop {M : SemisimpleModuleCat k C} (hM : M.IsInvertible) :
    ∃ x : (picardNerve C) _⦋1⦌, (picardNerve C).δ 0 x = picardPoint C ∧
      (picardNerve C).δ 1 x = picardPoint C ∧ (x.edge 0 1 (Fin.zero_le _)).1 = M := by
  have : Simple (𝟙_ C.carrier) := simple_unit_of_isSemisimple k
  obtain ⟨z, h₀, h₁, hz⟩ := BimodClass.exists_simplex_edge
    (picardGroupoidPresentation (C := C)) (picardPoint C) (picardPoint C) ⟨M, hM⟩
  refine ⟨z, Eq.trans ?_ h₁, Eq.trans ?_ h₀, congrArg Subtype.val hz⟩
  · exact congrArg (fun f => z.pullback (picardTwoGroup k C) f)
      (OrderHom.ext _ _ (funext fun a => by fin_cases a; rfl))
  · exact congrArg (fun f => z.pullback (picardTwoGroup k C) f)
      (OrderHom.ext _ _ (funext fun a => by fin_cases a; rfl))

/-- A simplex of dimension three is not given by its faces: the nerve keeps the associativity
isomorphism. -/
theorem exists_ne_three_simplex_same_faces :
    ∃ x y : (picardNerve C) _⦋3⦌,
      (∀ r : Fin 4, (picardNerve C).δ r x = (picardNerve C).δ r y) ∧ x ≠ y := by
  by_contra h
  have : SSet.KanComplex (picardNerve C) := kanComplex_picardNerve C
  have hv : Subsingleton (HomotopyGroup.Pi 3 (SSet.toTop.obj (picardNerve C))
      (SSet.realizationPoint (picardPoint C))) :=
    SSet.subsingleton_pi_of_forall_sphere (n := 2) fun s hs =>
      Classical.byContradiction fun hne =>
        h ⟨s, SSet.constSimplex (picardPoint C) 3,
          fun r => (hs r).trans (SSet.δ_constSimplex (picardPoint C) r).symm, hne⟩
  obtain ⟨e⟩ := nonempty_pi_three_picardNerve_mulEquiv C
  have := e.symm.injective (Subsingleton.elim (e.symm 1) (e.symm (-1)))
  exact absurd (congrArg Units.val this) (by norm_num)

/-- The edge of the base vertex is `C` and its product is the tensor product. -/
theorem picardPoint_edge_triangle {i j l : Fin 1} (p : i ≤ j) (q : j ≤ l) (m n : C.carrier) :
    ((picardPoint C).edge i j p).1 = self C ∧
      (((picardPoint C).triangle p q).functor.functor.obj m).obj n = m ⊗ n :=
  ⟨rfl, rfl⟩

/-- The balancing `(b ⊗ m) ⊗ n ≅ m ⊗ (b ⊗ n)` of the product of the base vertex is the inverse
braiding followed by the associator, and its associativity isomorphism is the associator. -/
theorem picardPoint_balancing_tetrahedron {i j l o : Fin 1} (p : i ≤ j) (q : j ≤ l) (r : l ≤ o)
    (m b n : C.carrier) :
    (((picardPoint C).triangle p q).functor.balancing m b n).hom =
        (β_ m b).inv ▷ n ≫ (α_ m b n).hom ∧
      (((picardPoint C).tetrahedron p q r).iso m b n).hom = (α_ m b n).hom :=
  ⟨rfl, rfl⟩

/-- Every vertex is joined to the base vertex. -/
theorem exists_edge_to_picardPoint (v : (picardNerve C) _⦋0⦌) :
    ∃ e, (picardNerve C).δ 1 e = picardPoint C ∧ (picardNerve C).δ 0 e = v := by
  have : Simple (𝟙_ C.carrier) := simple_unit_of_isSemisimple k
  exact BimodClass.exists_δ_eq (picardGroupoidPresentation (C := C)) _ v

/-- An associativity isomorphism of `C ⊠_C C = C`, as morphisms of `C`. -/
abbrev assocApp (a : BimodClass.AssocIso (selfComposite (self C)) (selfComposite (self C))
      (selfComposite (self C)) (selfComposite (self C)))
    (m n x : C.carrier) : (m ⊗ n) ⊗ x ⟶ m ⊗ n ⊗ x :=
  (a.iso m n x).hom

omit [CharZero k] in
/-- The associator is the only associativity isomorphism of the product `C ⊠_C C = C` that satisfies
the pentagon. -/
theorem assocApp_eq_associator
    (a : BimodClass.AssocIso (selfComposite (self C)) (selfComposite (self C))
      (selfComposite (self C)) (selfComposite (self C)))
    (h : ∀ m n x y : C.carrier,
      assocApp a (m ⊗ n) x y ≫ assocApp a m n (x ⊗ y) =
        assocApp a m n x ▷ y ≫ assocApp a m (n ⊗ x) y ≫ m ◁ assocApp a n x y)
    (m n x : C.carrier) : assocApp a m n x = (α_ m n x).hom := by
  have : Simple (𝟙_ C.carrier) := simple_unit_of_isSemisimple k
  obtain ⟨β, hβ⟩ := BimodClass.AssocIso.exists_eq_smul
    (PicardClosure.isInvertible_toBimod_of_fusion isInvertible_self) (selfAssocIso C) a
  have e : ∀ p q r : C.carrier, assocApp a p q r = (β : k) • (α_ p q r).hom :=
    fun p q r => hβ p q r
  let I := 𝟙_ C.carrier
  have hR : ∀ {p q : C.carrier} (f : p ⟶ q), ((β : k) • f) ▷ I = (β : k) • (f ▷ I) := fun f => by
    have := (C.tensor_bilinear.2 I).1
    have := (C.tensor_bilinear.2 I).2.1
    exact ((curriedTensor C.carrier).flip.obj I).map_smul (β : k) f
  have hL : ∀ {p q : C.carrier} (f : p ⟶ q), I ◁ ((β : k) • f) = (β : k) • (I ◁ f) := fun f => by
    have := (C.tensor_bilinear.1 I).1
    have := (C.tensor_bilinear.1 I).2.1
    exact ((curriedTensor C.carrier).obj I).map_smul (β : k) f
  have hp := h I I I I
  simp only [e, hR, hL, Linear.smul_comp, Linear.comp_smul, smul_smul] at hp
  rw [← MonoidalCategory.pentagon] at hp
  have hne : ((α_ I I I).hom ▷ I ≫ (α_ I (I ⊗ I) I).hom ≫ I ◁ (α_ I I I).hom) ≠ 0 := by
    intro h0
    have hz : IsZero (((I ⊗ I) ⊗ I) ⊗ I) := (IsZero.iff_id_eq_zero _).2 (by
      rw [← (whiskerRightIso (α_ I I I) I ≪≫ α_ I (I ⊗ I) I ≪≫
        whiskerLeftIso I (α_ I I I)).hom_inv_id]
      simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
      rw [h0, zero_comp])
    exact Simple.not_isZero I (hz.of_iso ((ρ_ _ ≪≫ ρ_ _ ≪≫ ρ_ _).symm))
  have hb := smul_left_injective k hne hp
  have hb' : (β : k) = 1 := by
    have h3 : (β : k) * (β : k) * ((β : k) - 1) = 0 := by linear_combination -hb
    simpa [sub_eq_zero] using h3
  rw [e, hb', one_smul]

/-- A vertex with edge `C` and the tensor product as product is the base vertex. -/
theorem eq_picardPoint (v : (picardNerve C) _⦋0⦌) (he : v.edge = (picardPoint C).edge)
    (hc : HEq (@BimodClass.Simplex.triangle _ _ _ _ _ _ v)
      (@BimodClass.Simplex.triangle _ _ _ _ _ _ (picardPoint C))) :
    v = picardPoint C := by
  obtain ⟨e, c, hcc, t, hu, hp⟩ := v
  subst he
  obtain rfl := eq_of_heq hc
  suffices H : @t = fun {_ _ _ _} _ _ _ => selfAssocIso C by
    subst H; rfl
  funext i j l m p q r
  obtain rfl := Subsingleton.elim (α := Fin 1) i 0
  obtain rfl := Subsingleton.elim (α := Fin 1) j 0
  obtain rfl := Subsingleton.elim (α := Fin 1) l 0
  obtain rfl := Subsingleton.elim (α := Fin 1) m 0
  exact BimodClass.AssocIso.ext_of_hom fun a b x => assocApp_eq_associator (t p q r)
    (fun a b x d => hp p q r (le_refl (0 : Fin 1)) a b x d) a b x

end Nerve

section Super

open SuperPicard

/-- **Real example.** The super vector spaces are degenerate, and their Picard 2-group has an object
that is not the unit: the odd part of an Ising category, whose square is the unit. -/
theorem exists_obj_superSpaces : ¬ HasTrivialMugerCenter superSpaces.carrier ∧
    ∃ X : (picardTwoGroup ℂ superSpaces).Obj,
      (∃ c : FinBimodCat.Composite ((picardTwoGroup ℂ superSpaces).toBimod X)
          ((picardTwoGroup ℂ superSpaces).toBimod X)
          ((picardTwoGroup ℂ superSpaces).toBimod (picardTwoGroup ℂ superSpaces).unit),
        (picardTwoGroup ℂ superSpaces).IsComposite c) ∧
      ¬ ((picardTwoGroup ℂ superSpaces).toBimod X).IsEquivalent
        ((picardTwoGroup ℂ superSpaces).toBimod (picardTwoGroup ℂ superSpaces).unit) := by
  obtain ⟨ξ, hξ⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : ℂ) (n := 8) (by norm_num)
  obtain ⟨c⟩ := nonempty_product_oddModule hξ
  exact ⟨not_hasTrivialMugerCenter, ⟨oddModule hξ, isInvertible_oddModule hξ⟩, ⟨c.1, c.2⟩,
    fun h => not_isEquivalent_oddModule_self hξ (isEquivalent_of_toBimod h)⟩

/-- Over the super vector spaces some equivalence of `C` as a bimodule category is no morphism. -/
theorem exists_equivalence_not_isHom :
    ∃ F : (picardTwoGroup ℂ superSpaces).toBimod (picardTwoGroup ℂ superSpaces).unit ⟶
        (picardTwoGroup ℂ superSpaces).toBimod (picardTwoGroup ℂ superSpaces).unit,
      F.toFunctor.IsEquivalence ∧ ¬ (picardTwoGroup ℂ superSpaces).IsHom F :=
  ⟨SemisimpleModuleCatSanity.twistedSelf parityIso SVec.parity_tensor SVec.parity_unit,
    inferInstanceAs (𝟭 superSpaces.carrier).IsEquivalence,
    fun h => SemisimpleModuleCatSanity.not_isModuleFunctor_twistedSelf _ _ _ _
      parityIso_fermion_ne h.1⟩

/-- Over the super vector spaces some presentation of `C ⊠_C C = C` by bimodule categories is no
product of the Picard 2-group. -/
theorem exists_not_isComposite :
    ∃ c : FinBimodCat.Composite
        ((picardTwoGroup ℂ superSpaces).toBimod (picardTwoGroup ℂ superSpaces).unit)
        ((picardTwoGroup ℂ superSpaces).toBimod (picardTwoGroup ℂ superSpaces).unit)
        ((picardTwoGroup ℂ superSpaces).toBimod (picardTwoGroup ℂ superSpaces).unit),
      ¬ (picardTwoGroup ℂ superSpaces).IsComposite c :=
  ⟨SemisimpleModuleCatSanity.twistedSelfComposite parityIso SVec.parity_tensor SVec.parity_unit,
    fun h => SemisimpleModuleCatSanity.not_product_twistedSelfComposite _ _ _ _
      parityIso_fermion_ne ⟨_, h⟩ rfl⟩

/-- Over the super vector spaces two loops at the base vertex of the nerve have different edges. -/
theorem exists_loops_superSpaces :
    ∃ x y : (picardNerve superSpaces) _⦋1⦌,
      ((picardNerve superSpaces).δ 0 x = picardPoint superSpaces ∧
        (picardNerve superSpaces).δ 1 x = picardPoint superSpaces) ∧
      ((picardNerve superSpaces).δ 0 y = picardPoint superSpaces ∧
        (picardNerve superSpaces).δ 1 y = picardPoint superSpaces) ∧
      ¬ (x.edge 0 1 (Fin.zero_le _)).1.IsEquivalent (y.edge 0 1 (Fin.zero_le _)).1 := by
  obtain ⟨-, X, -, hX⟩ := exists_obj_superSpaces
  obtain ⟨x, hx₀, hx₁, hx⟩ := exists_loop X.2
  obtain ⟨y, hy₀, hy₁, hy⟩ := exists_loop (isInvertible_self (C := superSpaces))
  refine ⟨x, y, ⟨hx₀, hx₁⟩, ⟨hy₀, hy₁⟩, ?_⟩
  rw [hx, hy]
  exact fun ⟨F, hF⟩ => hX ⟨F, hF.2⟩

end Super

section Lines

open InversionExample

attribute [local instance] linesBraided lines_isFusion lines_isSemisimple

/-- The line of degree one. -/
abbrev line : lines.carrier :=
  PicardSanity.lineOf 1

/-- Over the lines of `ℤ/3` with the braiding `ω^(ab)` the balancing of the base vertex moves the
line of degree one past itself by `ω⁻¹`. -/
theorem picardPoint_balancing_line {i j l : Fin 1} (p : i ≤ j) (q : j ≤ l) :
    (((picardPoint lines).triangle p q).functor.balancing line line line).hom =
      ((root⁻¹ : ℂˣ) : ℂ) • (α_ line line line).hom :=
  PicardSanity.vertex_balancing_line p q

end Lines

end Published5.PicardTwoGroupSanity

end
