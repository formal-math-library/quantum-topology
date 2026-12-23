import Canon.Published2.NondegeneratePairing
import Canon.CobordismLow.DimensionOne
import Canon.Lemmas.CobordismLow.DimensionOne.HoDiagram
import Canon.Lemmas.CobordismLow.DimensionOne.OrderedMonoid
import Canon.Lemmas.HigherCat.ComponentCategory
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.Links2.UniversalPairing

/-!
# Tests of nondegenerate pairings

* Every morphism `x ⊗ y ⟶ 𝟙` of the homotopy category is the morphism of a pairing.
* A pairing `(x, y, e)` is nondegenerate exactly when `x` has a dual and `e` is universal.
* The objects `x` of the nondegenerate pairings are the dualizable ones, and `x` determines the
  nondegenerate pairing up to exactly one isomorphism of `y`.
* Being nondegenerate does not depend on the structure and the comparisons chosen for the homotopy
  category.
* In an ordered commutative monoid the pairings are the pairs of elements with product at most `1`,
  and the nondegenerate ones those with product `1`.  Among the integers some pairing is degenerate.
-/

namespace Published2.NondegeneratePairing.Tests

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat NUpleSimplicialSpace

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 1}

/-- A morphism carried along an isomorphism of its source and one of its target, and back. -/
private theorem carry {C : Type*} [Category* C] {a a' b b' : C} (i : a ≅ a') (j : b ≅ b')
    (f : a ⟶ b) : i.hom ≫ (i.inv ≫ f ≫ j.hom) ≫ j.inv = f := by
  simp

section Structure

variable [MonoidalCategory (hoCat (A.obj (1 : ℕ)))] [SymmetricCategory (hoCat (A.obj (1 : ℕ)))]
  (c : InducedComparisons A) (v : (pairingSpace A) _⦋0⦌)

/-- A pairing `(x, y, e)` is nondegenerate exactly when `x` has a dual and `e : x ⊗ y ⟶ 𝟙` is
universal: every morphism `x ⊗ z ⟶ 𝟙` factors through `e` by exactly one morphism `z ⟶ y`. -/
theorem isNondegenerate_iff_isUniversal :
    IsNondegenerate c v ↔ Nonempty (HasLeftDual (hoCat.mk ((object A 0).app (op ⦋0⦌) v))) ∧
      Nonempty (CostructuredArrow.mk (S := tensorLeft (hoCat.mk ((object A 0).app (op ⦋0⦌) v)))
        (Y := hoCat.mk ((object A 1).app (op ⦋0⦌) v)) (pairing c v)).IsUniversal :=
  exists_evaluation_eq_iff _

/-- The nondegenerate pairings are the points of the space of nondegenerate pairings. -/
theorem mem_nondegeneratePairings_iff :
    v ∈ (nondegeneratePairings c).obj (op ⦋0⦌) ↔ IsNondegenerate c v :=
  InfinityCat.vertex_mem_fullSubcomplex_iff v

/-- Every morphism `x ⊗ y ⟶ 𝟙` is the morphism of a pairing, up to isomorphisms of `x` and `y`. -/
theorem exists_pairing_eq {x y : hoCat (A.obj (1 : ℕ))} (e : x ⊗ y ⟶ 𝟙_ (hoCat (A.obj (1 : ℕ)))) :
    ∃ (v : (pairingSpace A) _⦋0⦌) (i : x ≅ hoCat.mk ((object A 0).app (op ⦋0⦌) v))
      (j : y ≅ hoCat.mk ((object A 1).app (op ⦋0⦌) v)), (i.hom ⊗ₘ j.hom) ≫ pairing c v = e := by
  have := Bridge.isEquivalence_segalPair c.isSymmetricMonoidal
  let P := (hoCat.map (A.map (SegalGamma.segalMorphism 2 0))).prod'
    (hoCat.map (A.map (SegalGamma.segalMorphism 2 1)))
  obtain ⟨t, ht⟩ := hoCat.mk_bijective.2 (P.objPreimage (x, y))
  let i : P.obj (hoCat.mk t) ≅ (x, y) := eqToIso (congrArg P.obj ht) ≪≫ P.objObjPreimageIso (x, y)
  let i₀ : (hoCat.map (A.map (SegalGamma.segalMorphism 2 0))).obj (hoCat.mk t) ≅ x :=
    (CategoryTheory.Prod.fst _ _).mapIso i
  let i₁ : (hoCat.map (A.map (SegalGamma.segalMorphism 2 1))).obj (hoCat.mk t) ≅ y :=
    (CategoryTheory.Prod.snd _ _).mapIso i
  obtain ⟨t₀⟩ : Nonempty (A.obj (0 : ℕ)).Obj :=
    ⟨objMap (A.map (SegalGamma.ofFun (m' := 0) ![0, 0])) t⟩
  let f : hoCat.mk (objMap (A.map (SegalGamma.ofFun ![1, 1])) t) ⟶
      hoCat.mk (objMap (A.map (SegalGamma.unitHom (1 : ℕ))) t₀) :=
    (c.tensorIso.app (hoCat.mk t)).inv ≫ ((i₀ ⊗ᵢ i₁).hom ≫ e) ≫ (c.unitIso.app (hoCat.mk t₀)).hom
  obtain ⟨a, ha⟩ := hoCat.exists_homMk_eq
    (isSegalSpace_zeroSlice_of_isNFoldSegal (c.isSymmetricMonoidal.1 (1 : ℕ))) f
  obtain ⟨v, h, hv, hw⟩ := hoPullback.exists_toFibre_eq
    (g := (A.map (SegalGamma.ofFun ![1, 1])).app (op (zeroIndex 1)) ≫
        (A.obj (1 : ℕ)).map (toZero _).op ⊗ₘ
      (A.map (SegalGamma.unitHom (1 : ℕ))).app (op (zeroIndex 1)) ≫
        (A.obj (1 : ℕ)).map (toZero _).op)
    (t, t₀) rfl a
  obtain rfl := congrArg Prod.fst hv
  obtain rfl := congrArg Prod.snd hv
  refine ⟨v, i₀.symm, i₁.symm, (i₀ ⊗ᵢ i₁).inv_comp_eq.2 ?_⟩
  exact (congrArg (fun k => (c.tensorIso.app _).hom ≫ k ≫ (c.unitIso.app _).inv)
    ((congrArg hoCat.homMk hw).trans ha)).trans (carry _ _ _)

/-- The objects `x` of the nondegenerate pairings `(x, y, e)` are, up to isomorphism, the objects
that have a dual. -/
theorem exists_isNondegenerate_iff (x : hoCat (A.obj (1 : ℕ))) :
    (∃ v, IsNondegenerate c v ∧ Nonempty (x ≅ hoCat.mk ((object A 0).app (op ⦋0⦌) v))) ↔
      Nonempty (HasLeftDual x) := by
  constructor
  · rintro ⟨v, ⟨p, -⟩, ⟨i⟩⟩
    exact ⟨@HasLeftDual.mk _ _ _ _ _ (@exactPairingCongrRight _ _ _ _ _ _ p i)⟩
  · rintro ⟨d⟩
    obtain ⟨v, i, j, h⟩ := exists_pairing_eq c (ε_ d.leftDual x)
    exact ⟨v, (exists_evaluation_eq_congr i j h).1 ⟨d.exact, rfl⟩, ⟨i⟩⟩

/-- There is a nondegenerate pairing: the unit is its own dual. -/
theorem exists_isNondegenerate : ∃ v, IsNondegenerate c v := by
  obtain ⟨v, hv, -⟩ := (exists_isNondegenerate_iff c (𝟙_ _)).2 ⟨hasLeftDualUnit⟩
  exact ⟨v, hv⟩

/-- The objects `x` of two nondegenerate pairings determine the pairings: an isomorphism of the
first objects goes with exactly one isomorphism of the second objects that respects the pairings. -/
theorem existsUnique_iso {v w : (pairingSpace A) _⦋0⦌} (hv : IsNondegenerate c v)
    (hw : IsNondegenerate c w)
    (i : hoCat.mk ((object A 0).app (op ⦋0⦌) v) ≅ hoCat.mk ((object A 0).app (op ⦋0⦌) w)) :
    ∃! j : hoCat.mk ((object A 1).app (op ⦋0⦌) v) ≅ hoCat.mk ((object A 1).app (op ⦋0⦌) w),
      (i.hom ⊗ₘ j.hom) ≫ pairing c w = pairing c v := by
  obtain ⟨p, hp⟩ := hv
  obtain ⟨q, hq⟩ := hw
  rw [← hp, ← hq]
  exact existsUnique_iso_evaluation i

end Structure

/-- An object has a left dual for one of two symmetric monoidal structures that are read off `A`
when it has one for the other. -/
private theorem nonempty_hasLeftDual_of_comparisons
    {m m' : MonoidalCategory (hoCat (A.obj (1 : ℕ)))} {s : @SymmetricCategory _ _ m}
    {s' : @SymmetricCategory _ _ m'} (c : @InducedComparisons 0 A m s)
    (c' : @InducedComparisons 0 A m' s') (x : (A.obj (1 : ℕ)).Obj)
    (h : Nonempty (@HasLeftDual _ _ m (hoCat.mk x))) :
    Nonempty (@HasLeftDual _ _ m' (hoCat.mk x)) := by
  obtain ⟨d⟩ := h
  obtain ⟨b⟩ := @InducedComparisons.nonempty_braided_map A A m s ⟨c⟩
    (@InducedComparisons.isSymmetricMonoidal 0 A m s c) m' s' ⟨c'⟩ (𝟙 A)
  exact ⟨@HasLeftDual.mk _ _ m' (hoCat.mk x) _ (@Functor.Monoidal.mapExactPairing _ _ m _ _ m'
    (hoCat.map ((𝟙 A : A ⟶ A).app (1 : ℕ))) b.toMonoidal d.leftDual (hoCat.mk x) d.exact)⟩

/-- Being nondegenerate does not depend on the symmetric monoidal structure of the homotopy
category, of which there is one up to isomorphism, nor on the comparisons. -/
theorem isNondegenerate_iff_of_comparisons {m m' : MonoidalCategory (hoCat (A.obj (1 : ℕ)))}
    {s : @SymmetricCategory _ _ m} {s' : @SymmetricCategory _ _ m'}
    (c : @InducedComparisons 0 A m s) (c' : @InducedComparisons 0 A m' s')
    (v : (pairingSpace A) _⦋0⦌) :
    @IsNondegenerate A m s c v ↔ @IsNondegenerate A m' s' c' v := by
  have key : ∀ {m m' : MonoidalCategory (hoCat (A.obj (1 : ℕ)))}
      {s : @SymmetricCategory _ _ m} {s' : @SymmetricCategory _ _ m'}
      (c : @InducedComparisons 0 A m s) (c' : @InducedComparisons 0 A m' s'),
      @IsNondegenerate A m s c v → @IsNondegenerate A m' s' c' v := by
    intro m m' s s' c c' h
    have h := (@isNondegenerate_iff_isUniversal A m s c v).1 h
    refine (@isNondegenerate_iff_isUniversal A m' s' c' v).2
      ⟨nonempty_hasLeftDual_of_comparisons c c' _ h.1, ?_⟩
    have := Bridge.isEquivalence_segalPair (@InducedComparisons.isSymmetricMonoidal 0 A m s c)
    let t : (A.obj (2 : ℕ)).Obj := ((hoPullback.snd _ _).app (op ⦋0⦌) v).1
    let t₀ : (A.obj (0 : ℕ)).Obj := ((hoPullback.snd _ _).app (op ⦋0⦌) v).2
    let e : hoCat.mk (objMap (A.map (SegalGamma.ofFun ![1, 1])) t) ⟶
      hoCat.mk (objMap (A.map (SegalGamma.unitHom (1 : ℕ))) t₀) :=
        hoCat.homMk (hoPullback.toFibre v rfl)
    refine (@nonempty_isUniversal_tensorLeft_iff _ _ m' _ _ _
      (@pairing A m' s' c' v)).2 ?_
    have h₁ := (@nonempty_isUniversal_tensorLeft_iff _ _ m _ _ _ (@pairing A m s c v)).1 h.2
    exact CostructuredArrow.nonempty_isUniversal_of_equivalence
      (P := (hoCat.map (A.map (SegalGamma.segalMorphism 2 0))).prod'
        (hoCat.map (A.map (SegalGamma.segalMorphism 2 1))))
      (G := @tensor _ _ m) (G' := @tensor _ _ m')
      (M := hoCat.map (A.map (SegalGamma.ofFun ![1, 1]))) (t := hoCat.mk t)
      (@InducedComparisons.tensorIso 0 A m s c) (@InducedComparisons.tensorIso 0 A m' s' c')
      ((@InducedComparisons.unitIso 0 A m s c).app (hoCat.mk t₀))
      ((@InducedComparisons.unitIso 0 A m' s' c').app (hoCat.mk t₀)) e h₁
  exact ⟨key c c', key c' c⟩

section Dualizable

variable [MonoidalCategory (hoCat (A.obj (1 : ℕ)))] [SymmetricCategory (hoCat (A.obj (1 : ℕ)))]
  (c : InducedComparisons A)

/-- The objects `x` of the nondegenerate pairings `(x, y, e)` are, up to isomorphism, the dualizable
objects. -/
theorem exists_isNondegenerate_iff_isDualizable (x : (A.obj (1 : ℕ)).Obj) :
    (∃ v, IsNondegenerate c v ∧
      Nonempty (hoCat.mk x ≅ hoCat.mk ((object A 0).app (op ⦋0⦌) v))) ↔
      CobordismLow.IsDualizable c.isSymmetricMonoidal x := by
  obtain ⟨c'⟩ := hoSymmMonoidal_nonempty_comparisons c.isSymmetricMonoidal
  refine (exists_isNondegenerate_iff c _).trans ⟨fun h => ?_, fun h => ?_⟩
  · exact (@CobordismLow.nonempty_hasRightDual_iff_hasLeftDual _ _ (hoSymmMonoidal _).1
      (hoSymmMonoidal _).2.toBraidedCategory _).2 (nonempty_hasLeftDual_of_comparisons c c' x h)
  · exact nonempty_hasLeftDual_of_comparisons c' c x
      ((@CobordismLow.nonempty_hasRightDual_iff_hasLeftDual _ _ (hoSymmMonoidal _).1
        (hoSymmMonoidal _).2.toBraidedCategory _).1 h)

end Dualizable

section Ordered

open CobordismLow

variable {M : Type u} [CommMonoid M] [Preorder M] [MulLeftMono M]
  [MonoidalCategory (hoCat ((orderedGamma M).obj (1 : ℕ)))]
  [SymmetricCategory (hoCat ((orderedGamma M).obj (1 : ℕ)))]
  (c : InducedComparisons (orderedGamma M))

include c in
/-- In the homotopy category of a preordered commutative monoid there is a morphism from the unit to
a tensor product exactly when the product is at least `1`. -/
private theorem nonempty_unit_hom_tensor_iff (x y : ((orderedGamma M).obj (1 : ℕ)).Obj) :
    Nonempty (𝟙_ (hoCat ((orderedGamma M).obj (1 : ℕ))) ⟶ hoCat.mk x ⊗ hoCat.mk y) ↔
      1 ≤ orderedGamma.element x * orderedGamma.element y := by
  obtain ⟨u⟩ := nonempty_unit_iso_orderedGamma ⟨c⟩
  obtain ⟨i⟩ := nonempty_tensor_iso_orderedGamma ⟨c⟩ (orderedGamma.element x)
    (orderedGamma.element y)
  rw [orderedGamma.object_element, orderedGamma.object_element] at i
  rw [(u.homCongr i).nonempty_congr, nonempty_hom_orderedGamma_iff, orderedGamma.element_object,
    orderedGamma.element_object]

include c in
/-- In the homotopy category of a preordered commutative monoid there is a morphism from a tensor
product to the unit exactly when the product is at most `1`. -/
private theorem nonempty_tensor_hom_unit_iff (x y : ((orderedGamma M).obj (1 : ℕ)).Obj) :
    Nonempty (hoCat.mk x ⊗ hoCat.mk y ⟶ 𝟙_ (hoCat ((orderedGamma M).obj (1 : ℕ)))) ↔
      orderedGamma.element x * orderedGamma.element y ≤ 1 := by
  obtain ⟨u⟩ := nonempty_unit_iso_orderedGamma ⟨c⟩
  obtain ⟨i⟩ := nonempty_tensor_iso_orderedGamma ⟨c⟩ (orderedGamma.element x)
    (orderedGamma.element y)
  rw [orderedGamma.object_element, orderedGamma.object_element] at i
  rw [(i.homCongr u).nonempty_congr, nonempty_hom_orderedGamma_iff, orderedGamma.element_object,
    orderedGamma.element_object]

include c in
/-- In a preordered commutative monoid `M`, a symmetric monoidal category whose morphisms are the
inequalities, the pairings are the pairs of elements with product at most `1`. -/
theorem exists_pairing_orderedGamma_iff (x y : ((orderedGamma M).obj (1 : ℕ)).Obj) :
    (∃ v : (pairingSpace (orderedGamma M)) _⦋0⦌,
      Nonempty (hoCat.mk x ≅ hoCat.mk ((object _ 0).app (op ⦋0⦌) v)) ∧
      Nonempty (hoCat.mk y ≅ hoCat.mk ((object _ 1).app (op ⦋0⦌) v))) ↔
      orderedGamma.element x * orderedGamma.element y ≤ 1 := by
  rw [← nonempty_tensor_hom_unit_iff c]
  refine ⟨fun ⟨v, ⟨i⟩, ⟨j⟩⟩ => ⟨(i.hom ⊗ₘ j.hom) ≫ pairing c v⟩, fun ⟨e⟩ => ?_⟩
  obtain ⟨v, i, j, -⟩ := exists_pairing_eq c e
  exact ⟨v, ⟨i⟩, ⟨j⟩⟩

/-- In a preordered commutative monoid the pairing of two elements with product at most `1` is
nondegenerate exactly when the product is also at least `1`. -/
theorem isNondegenerate_orderedGamma_iff (v : (pairingSpace (orderedGamma M)) _⦋0⦌) :
    IsNondegenerate c v ↔
      1 ≤ orderedGamma.element ((object _ 0).app (op ⦋0⦌) v) *
        orderedGamma.element ((object _ 1).app (op ⦋0⦌) v) := by
  rw [mul_comm]
  refine (Iff.trans ?_ (nonempty_unit_hom_tensor_iff c ((object _ 1).app (op ⦋0⦌) v)
    ((object _ 0).app (op ⦋0⦌) v)))
  refine ⟨fun ⟨p, _⟩ => ⟨p.coevaluation'⟩,
    fun ⟨η⟩ => ⟨?_, (subsingleton_hom_orderedGamma _ _).elim _ _⟩⟩
  exact { coevaluation' := η
          evaluation' := pairing c v
          coevaluation_evaluation' := (subsingleton_hom_orderedGamma _ _).elim _ _
          evaluation_coevaluation' := (subsingleton_hom_orderedGamma _ _).elim _ _ }

/-- Among the integers under addition, all of which are dualizable, the pairing `-1 + 0 ≤ 0` is
degenerate. -/
theorem exists_not_isNondegenerate_int
    [MonoidalCategory (hoCat ((orderedGamma (Multiplicative ℤ)).obj (1 : ℕ)))]
    [SymmetricCategory (hoCat ((orderedGamma (Multiplicative ℤ)).obj (1 : ℕ)))]
    (c : InducedComparisons (orderedGamma (Multiplicative ℤ))) : ∃ v, ¬ IsNondegenerate c v := by
  obtain ⟨v, ⟨i⟩, ⟨j⟩⟩ := (exists_pairing_orderedGamma_iff c
    (orderedGamma.object (.ofAdd (-1))) (orderedGamma.object 1)).2 (by decide)
  refine ⟨v, fun h => absurd (((isNondegenerate_orderedGamma_iff c v).1 h).trans
    (mul_le_mul' (le_of_hom_orderedGamma i.inv) (le_of_hom_orderedGamma j.inv))) (by decide)⟩

end Ordered

end Published2.NondegeneratePairing.Tests
