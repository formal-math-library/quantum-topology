/-
Tests for the group of braided autoequivalences.
-/
import Canon.TensorCat.Picard.AutoequivalenceGroup
import Canon.Lemmas.FurtherTheory.FourthInvariant.PlaneLines
import Canon.Lemmas.FurtherTheory.OrthogonalGroup.CentreLines
import Canon.Lemmas.FurtherTheory.OrthogonalGroup.Isometry
import Canon.Lemmas.TensorCat.Picard.InversionLift
import Canon.Lemmas.TensorCat.VecG.SuperModels
import Canon.TensorCat.Picard.BraidedAutGroup.Sanity

/-!
# Tests for the group of braided autoequivalences

* Two braided autoequivalences have one class exactly when a monoidal natural isomorphism joins
  them, and every element is the class of one.
* The unit is the class of the identity, the product that of the composite, and the inverse that
  of a quasi-inverse; the group is that of the invertible classes of braided endofunctors.
* Inversion of the lines of `ℤ/3` gives an element of order two.
* For the lines of `(ℤ/3)²` the exchange of the coordinates and a change of sign do not commute,
  and their product changes the sign first.
* The centre of the vector spaces graded by a finite commutative group `A` has the orthogonal group
  `O(A ⊕ A*)`.
* The toric code has two elements, and the three-fermion theory, which is the same fusion category
  with another braiding, has six.
* Lines labelled by two elements over the field with two scalars have the trivial group, and over
  the field with three the group has an element whose functor is naturally isomorphic to the
  identity.
-/

noncomputable section

namespace FurtherTheory.AutoequivalenceGroupSanity

open CategoryTheory MonoidalCategory TensorCat

universe v u w

section General

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [Preadditive C] [Linear k C]

/-- The class of a braided autoequivalence. -/
def cls (F : BraidedAutGroupoid k C) : BraidedAutGroup k C := toSkeleton F

/-- Every element is a class. -/
theorem exists_cls_eq (x : BraidedAutGroup k C) : ∃ F : BraidedAutGroupoid k C, cls F = x :=
  _root_.Quotient.exists_rep x

/-- Classes are equal exactly when a monoidal natural isomorphism joins the functors. -/
theorem cls_eq_iff (F G : BraidedAutGroupoid k C) :
    cls F = cls G ↔
      ∃ e : F.of.obj.toFunctor ≅ G.of.obj.toFunctor, NatTrans.IsMonoidal e.hom :=
  toSkeleton_eq_toSkeleton_iff.trans
    ⟨fun ⟨e⟩ => ⟨asIso (BraidedEquivalenceGroupoid.natTrans e.hom),
      inferInstanceAs (NatTrans.IsMonoidal (BraidedEquivalenceGroupoid.natTrans e.hom))⟩,
      fun ⟨e, he⟩ => ⟨BraidedEquivalenceGroupoid.isoMk e he⟩⟩

/-- The product is the class of the composite that applies the right factor first. -/
theorem exists_mul_eq_cls (F G : BraidedAutGroupoid k C) :
    ∃ H : BraidedAutGroupoid k C, cls F * cls G = cls H ∧
      H.of.obj.toFunctor = G.of.obj.toFunctor ⋙ F.of.obj.toFunctor :=
  ⟨F ⊗ G, (Skeleton.toSkeleton_tensorObj F G).symm, rfl⟩

/-- The unit is the class of the identity. -/
theorem exists_one_eq_cls :
    ∃ H : BraidedAutGroupoid k C, 1 = cls H ∧ H.of.obj.toFunctor = 𝟭 C :=
  ⟨𝟙_ _, Skeleton.one_eq, rfl⟩

/-- The inverse is the class of a quasi-inverse. -/
theorem exists_inv_eq_cls (F : BraidedAutGroupoid k C) :
    ∃ G : BraidedAutGroupoid k C, (cls F)⁻¹ = cls G ∧
      Nonempty (F.of.obj.toFunctor ⋙ G.of.obj.toFunctor ≅ 𝟭 C) ∧
        Nonempty (G.of.obj.toFunctor ⋙ F.of.obj.toFunctor ≅ 𝟭 C) := by
  obtain ⟨G, ⟨e⟩, ⟨e'⟩⟩ := CategoryTheory.BraidedAutGroupSanity.exists_inverse F
  refine ⟨G, inv_eq_of_mul_eq_one_right ((Skeleton.toSkeleton_tensorObj F G).symm.trans
    ((congr_toSkeleton_of_iso e).trans Skeleton.one_eq.symm)),
    ⟨asIso (BraidedEquivalenceGroupoid.natTrans e'.hom)⟩,
    ⟨asIso (BraidedEquivalenceGroupoid.natTrans e.hom)⟩⟩

open LaxMonoidalFunctor in
/-- The group is that of the invertible classes of linear braided monoidal endofunctors. -/
theorem exists_mulEquiv_linearBraidedTensorAut :
    ∃ φ : BraidedAutGroup k C ≃* LinearBraidedTensorAut k C, ∀ F : BraidedAutGroupoid k C,
      ∃ h, (φ (cls F)).val = toSkeleton
        (⟨F.of.obj, h⟩ : (isStrong C ⊓ isLinear k C ⊓ isBraidedEndo C).FullSubcategory) := by
  let E := isStrong C ⊓ isLinear k C ⊓ isBraidedEndo C
  let J (F : BraidedAutGroupoid k C) : E.FullSubcategory :=
    ⟨F.of.obj, ⟨F.of.property.1, F.of.property.2.1⟩, F.of.property.2.2.2⟩
  have hJ (F G : BraidedAutGroupoid k C) : Nonempty (F ≅ G) ↔ Nonempty (J F ≅ J G) :=
    ⟨fun ⟨e⟩ => ⟨E.isoMk ((ObjectProperty.ι _).mapIso e.hom.iso)⟩,
      fun ⟨e⟩ => ⟨Core.isoMk (ObjectProperty.isoMk _ (E.ι.mapIso e))⟩⟩
  let ψ : BraidedAutGroup k C →* Skeleton E.FullSubcategory :=
    { toFun := Quotient.lift (fun F => toSkeleton (J F)) fun F G h =>
        toSkeleton_eq_toSkeleton_iff.2 ((hJ F G).1 h)
      map_one' := (congrArg _ (Skeleton.one_eq (C := BraidedAutGroupoid k C))).trans
        (Skeleton.one_eq (C := E.FullSubcategory)).symm
      map_mul' := by
        rintro ⟨F⟩ ⟨G⟩
        exact (congrArg _ (Skeleton.toSkeleton_tensorObj F G).symm).trans
          (Skeleton.toSkeleton_tensorObj (J F) (J G)) }
  refine ⟨MulEquiv.ofBijective ψ.toHomUnits ⟨?_, fun x => ?_⟩, fun F => ⟨_, rfl⟩⟩
  · rintro ⟨F⟩ ⟨G⟩ h
    exact toSkeleton_eq_toSkeleton_iff.2 ((hJ F G).2
      (toSkeleton_eq_toSkeleton_iff.1 (congrArg Units.val h)))
  · let R := (fromSkeleton E.FullSubcategory).obj x.val
    let R' := (fromSkeleton E.FullSubcategory).obj x⁻¹.val
    have key {A B : E.FullSubcategory} (e : A ≅ B) : A.obj.toFunctor ≅ B.obj.toFunctor :=
      let e' := E.ι.mapIso e
      ⟨e'.hom.hom, e'.inv.hom, congrArg (fun t => t.hom) e'.hom_inv_id,
        congrArg (fun t => t.hom) e'.inv_hom_id⟩
    obtain ⟨e⟩ := toSkeleton_eq_toSkeleton_iff.1 x.val_inv
    obtain ⟨e'⟩ := toSkeleton_eq_toSkeleton_iff.1 x.inv_val
    have hR : R.obj.toFunctor.IsEquivalence :=
      (CategoryTheory.Equivalence.mk R.obj.toFunctor R'.obj.toFunctor (key e').symm
        (key e)).isEquivalence_functor
    exact ⟨cls ⟨⟨R.obj, R.property.1.1, R.property.1.2, hR, R.property.2⟩⟩,
      Units.ext (toSkeleton_fromSkeleton_obj x.val)⟩

end General

section ThreeLines

open InversionExample

attribute [local instance] linesBraided

/-- **Real example.**  Inversion of the lines of `ℤ/3` has order two. -/
theorem orderOf_inversion : orderOf (cls inversionAut) = 2 := by
  exact orderOf_eq_prime ((pow_two _).trans inversionAut_mul_self)
    fun h => inversionAut_ne_one (h.trans Skeleton.one_eq)

end ThreeLines

section Plane

open FourthInvariant.PlaneLines

attribute [local instance] linesBraided

/-- The group is not commutative: the exchange of the coordinates and the change of sign do not
commute. -/
theorem exists_mul_ne_mul : ∃ x y : BraidedAutGroup ℂ lines.carrier, x * y ≠ y * x :=
  ⟨cls exchange.aut, cls sign.aut, fun h => isEmpty_exchange_sign_iso.elim
    (_root_.Quotient.exact ((Skeleton.toSkeleton_tensorObj _ _).trans
      (h.trans (Skeleton.toSkeleton_tensorObj _ _).symm))).some⟩

/-- Their product changes the sign first: it sends the line of degree `(1, 0)` to that of degree
`(0, -1)`. -/
theorem obj_line_of_cls_eq (F : BraidedAutGroupoid ℂ lines.carrier)
    (h : cls F = cls exchange.aut * cls sign.aut) :
    Nonempty (F.of.obj.toFunctor.obj (VecG.single ℂ lineCocycle (Multiplicative.ofAdd (1, 0))) ≅
      VecG.single ℂ lineCocycle (Multiplicative.ofAdd (0, -1))) := by
  obtain ⟨e⟩ := _root_.Quotient.exact (h.trans (Skeleton.toSkeleton_tensorObj _ _).symm)
  have j := (asIso (BraidedEquivalenceGroupoid.natTrans e.hom)).app
    (VecG.single ℂ lineCocycle (Multiplicative.ofAdd (1, 0)))
  have hd : exchange.hom (sign.hom (Multiplicative.ofAdd (1, 0))) =
      Multiplicative.ofAdd (0, -1) := by decide
  exact hd ▸ ⟨j⟩

end Plane

section Modular

open groupCohomology

/-- **Real example.**  The group of the centre of the vector spaces graded by a finite commutative
group `A` is the orthogonal group `O(A ⊕ A*)`: a braided autoequivalence permutes the lines, which
are given by an element and a character, by an automorphism that preserves the value of the
character at the element, and every such automorphism arises from exactly one class. -/
theorem exists_hom_centre {k : Type w} [Field k] [IsAlgClosed k] {A : Type u} [CommGroup A]
    [Finite A] (hA : (Nat.card A : k) ≠ 0) :
    ∃ φ : BraidedAutGroup k (DrinfeldCenter (VecG k (1 : mulCocycles₃ A kˣ))) →*
        MulAut (A × (A →* kˣ)),
      Function.Injective φ ∧ (∀ σ, σ ∈ φ.range ↔ ∀ p, (σ p).2 (σ p).1 = p.2 p.1) ∧
        ∀ F p, Nonempty (F.of.obj.toFunctor.obj (VecG.centerLine p) ≅
          VecG.centerLine (φ (cls F) p)) := by
  have := Fintype.ofFinite A
  have : IsFusion k (DrinfeldCenter (VecG k (1 : mulCocycles₃ A kˣ))) :=
    VecG.isFusion_drinfeldCenter (Nat.card_eq_fintype_card (α := A) ▸ hA)
  have hx := isGroupOfSimples_centerLine hA
  exact exists_injective_hom_mulAut (q := fun p : A × (A →* kˣ) => p.2 p.1) hx
    braiding_centerLine_self

/-- **Real example.**  The group of the toric code has two elements. -/
theorem natCard_toricCode :
    Nat.card (BraidedAutGroup ℂ (VecG ℂ (mulAbelianCocycles₃.toCocycle (VecG.toricCocycle ℂ)))) =
      2 := by
  rw [natCard_braidedAutGroup (VecG.isGroupOfSimples_single ℂ _) (VecG.braiding_single_self _)]
  refine (Nat.card_congr (Equiv.subtypeEquivRight fun σ => ?_)).trans ((Nat.card_eq_fintype_card
    (α := {σ : MulAut (Multiplicative (ZMod 2 × ZMod 2)) // σ (.ofAdd (1, 1)) = .ofAdd (1, 1)})
      ).trans (by decide))
  have h (g) : (VecG.toricCocycle ℂ).1.2 g g = if g = .ofAdd (1, 1) then -1 else 1 :=
    VecG.toricCocycle_braid_self g
  simp only [h]
  refine ⟨fun hσ => ?_, fun hσ g => ?_⟩
  · by_contra h'
    have := hσ (.ofAdd (1, 1))
    rw [if_neg h', if_pos rfl] at this
    exact VecG.units_neg_one_ne_one two_ne_zero this.symm
  · exact if_congr (by rw [← σ.injective.eq_iff (a := g), hσ]) rfl rfl

/-- The group of the three-fermion theory, the fusion category of the toric code with another
braiding, has six elements. -/
theorem natCard_threeFermion :
    Nat.card (BraidedAutGroup ℂ
      (VecG ℂ (mulAbelianCocycles₃.toCocycle (VecG.threeFermionCocycle ℂ)))) = 6 := by
  rw [natCard_braidedAutGroup (VecG.isGroupOfSimples_single ℂ _) (VecG.braiding_single_self _)]
  refine (Nat.card_congr (Equiv.subtypeUnivEquiv fun σ g => ?_)).trans
    ((Nat.card_eq_fintype_card (α := MulAut (Multiplicative (ZMod 2 × ZMod 2)))).trans (by decide))
  rw [VecG.threeFermionCocycle_braid_self, VecG.threeFermionCocycle_braid_self]
  simp

end Modular

section TwoLines

attribute [local instance] CategoryTheory.BraidedAutGroupSanity.linesBraided

/-- The lines labelled by two elements over the field with two scalars have the trivial group. -/
theorem subsingleton_twoLines :
    Subsingleton (BraidedAutGroup (ZMod 2) (PointedSkel (ZMod 2) ℤˣ)) := by
  have := CategoryTheory.BraidedAutGroupSanity.subsingleton_twoLines
  refine ⟨fun x y => ?_⟩
  obtain ⟨F, rfl⟩ := exists_cls_eq x
  obtain ⟨G, rfl⟩ := exists_cls_eq y
  rw [Subsingleton.elim F G]

end TwoLines

section SignedLines

open Functor.LaxMonoidal

instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- The braiding of scalar `1` of the lines of `ℤˣ` over three scalars. -/
@[instance_reducible]
def twoLinesBraided : BraidedCategory (PointedSkel (ZMod 3) ℤˣ) :=
  PointedSkel.braidedOfBichar (fun _ _ => 1) (fun _ _ _ => (mul_one 1).symm)
    (fun _ _ _ => (mul_one 1).symm)

attribute [local instance] twoLinesBraided

/-- The sign of a pair, `-1` at `(-1, -1)` only. -/
def pairSign (a b : ℤˣ) : (ZMod 3)ˣ := if a = -1 ∧ b = -1 then -1 else 1

/-- The identity functor of the two lines. -/
def signed : PointedSkel (ZMod 3) ℤˣ ⥤ PointedSkel (ZMod 3) ℤˣ :=
  PointedSkel.mapFunctor (ZMod 3) id

/-- The tensor structure with the signs of pairs. -/
instance : signed.LaxMonoidal where
  ε := 𝟙 _
  μ X Y := (PointedSkel.scalarIso (X := signed.obj X ⊗ signed.obj Y) (Y := signed.obj (X ⊗ Y)) rfl
    (pairSign X.as Y.as)).hom
  μ_natural_left {X Y} f Z := PointedSkel.hom_ext (by
    show f.1 * (pairSign Y.as Z.as : (ZMod 3)ˣ) = (pairSign X.as Z.as : (ZMod 3)ˣ) * f.1
    by_cases h : X.as = Y.as
    · rw [h, mul_comm]
    · rw [PointedSkel.val_eq_zero f h, zero_mul, mul_zero])
  μ_natural_right {X Y} Z f := PointedSkel.hom_ext (by
    show f.1 * (pairSign Z.as Y.as : (ZMod 3)ˣ) = (pairSign Z.as X.as : (ZMod 3)ˣ) * f.1
    by_cases h : X.as = Y.as
    · rw [h, mul_comm]
    · rw [PointedSkel.val_eq_zero f h, zero_mul, mul_zero])
  associativity X Y Z := PointedSkel.hom_ext (by
    show ((pairSign X.as Y.as : (ZMod 3)ˣ) : ZMod 3) *
        (((pairSign (X.as * Y.as) Z.as : (ZMod 3)ˣ) : ZMod 3) * 1) =
      1 * (((pairSign Y.as Z.as : (ZMod 3)ˣ) : ZMod 3) *
        (pairSign X.as (Y.as * Z.as) : (ZMod 3)ˣ))
    have : ∀ a b c : ℤˣ, ((pairSign a b : (ZMod 3)ˣ) : ZMod 3) *
        (((pairSign (a * b) c : (ZMod 3)ˣ) : ZMod 3) * 1) =
      1 * (((pairSign b c : (ZMod 3)ˣ) : ZMod 3) * (pairSign a (b * c) : (ZMod 3)ˣ)) := by decide
    exact this _ _ _)
  left_unitality X := PointedSkel.hom_ext (by
    show (1 : ZMod 3) = 1 * (((pairSign 1 X.as : (ZMod 3)ˣ) : ZMod 3) * 1)
    have : ∀ a : ℤˣ, (1 : ZMod 3) = 1 * (((pairSign 1 a : (ZMod 3)ˣ) : ZMod 3) * 1) := by decide
    exact this _)
  right_unitality X := PointedSkel.hom_ext (by
    show (1 : ZMod 3) = 1 * (((pairSign X.as 1 : (ZMod 3)ˣ) : ZMod 3) * 1)
    have : ∀ a : ℤˣ, (1 : ZMod 3) = 1 * (((pairSign a 1 : (ZMod 3)ˣ) : ZMod 3) * 1) := by decide
    exact this _)

/-- It is a braided autoequivalence. -/
def signedAut : BraidedAutGroupoid (ZMod 3) (PointedSkel (ZMod 3) ℤˣ) :=
  ⟨⟨LaxMonoidalFunctor.of signed, ⟨inferInstanceAs (IsIso (𝟙 _)),
      fun X Y => inferInstanceAs (IsIso (PointedSkel.scalarIso
        (X := signed.obj X ⊗ signed.obj Y) (Y := signed.obj (X ⊗ Y)) rfl
          (pairSign X.as Y.as)).hom)⟩,
    ⟨inferInstanceAs (PointedSkel.mapFunctor (ZMod 3) id).Additive,
      inferInstanceAs ((PointedSkel.mapFunctor (ZMod 3) id).Linear (ZMod 3))⟩,
    PointedSkel.mapFunctor_isEquivalence id Function.bijective_id,
    fun X Y => PointedSkel.hom_ext (by
      show ((pairSign X.as Y.as : (ZMod 3)ˣ) : ZMod 3) * 1 =
        1 * ((pairSign Y.as X.as : (ZMod 3)ˣ) : ZMod 3)
      have : ∀ a b : ℤˣ, ((pairSign a b : (ZMod 3)ˣ) : ZMod 3) * 1 =
        1 * ((pairSign b a : (ZMod 3)ˣ) : ZMod 3) := by decide
      exact this _ _)⟩⟩

/-- Its functor is naturally isomorphic to the identity, but not by a monoidal isomorphism. -/
theorem exists_natIso_cls_ne_one :
    ∃ F : BraidedAutGroupoid (ZMod 3) (PointedSkel (ZMod 3) ℤˣ),
      Nonempty (F.of.obj.toFunctor ≅ 𝟭 _) ∧ cls F ≠ 1 := by
  refine ⟨signedAut, ⟨PointedSkel.natIsoOfScalars (fun _ => rfl) (fun _ => 1) fun f => ?_⟩,
    fun h => ?_⟩
  · exact (mul_one _).trans (one_mul _).symm
  · obtain ⟨e⟩ := _root_.Quotient.exact (h.trans Skeleton.one_eq)
    let η := BraidedEquivalenceGroupoid.natTrans e.hom
    have hη : NatTrans.IsMonoidal η := inferInstance
    let L : PointedSkel (ZMod 3) ℤˣ := ⟨-1⟩
    have h₁ : (1 : ZMod 3) * (η.app (𝟙_ _)).1 = 1 := congrArg Subtype.val hη.unit
    have h₂ : ((pairSign (-1) (-1) : (ZMod 3)ˣ) : ZMod 3) * (η.app (L ⊗ L)).1 =
        (η.app L).1 * (η.app L).1 * 1 := congrArg Subtype.val (hη.tensor L L)
    have h₃ : (η.app (L ⊗ L)).1 = 1 := by
      rw [show L ⊗ L = 𝟙_ _ from congrArg PointedSkel.mk (by decide)]
      exact (one_mul _).symm.trans h₁
    rw [h₃] at h₂
    generalize (η.app L).1 = a at h₂
    revert a
    decide

/-- So the group of these lines is not trivial. -/
theorem nontrivial_signedLines :
    Nontrivial (BraidedAutGroup (ZMod 3) (PointedSkel (ZMod 3) ℤˣ)) := by
  obtain ⟨F, -, hF⟩ := exists_natIso_cls_ne_one
  exact ⟨cls F, 1, hF⟩

end SignedLines

end FurtherTheory.AutoequivalenceGroupSanity

end
