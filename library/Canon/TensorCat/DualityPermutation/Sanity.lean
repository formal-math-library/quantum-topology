/-
Tests for the duality permutation of a finite tensor category.
-/
import Canon.TensorCat.DualityPermutation
import Canon.TensorCat.FiniteTensorCategory.Sanity
import Canon.Lemmas.CategoryTheory.TensorInverse
import Canon.Lemmas.TensorCat.DualProjective
import Canon.Lemmas.TensorCat.DualityCover
import Canon.Lemmas.TensorCat.Pointed
import Canon.Lemmas.TensorCat.SimpleClassDual
import Canon.Lemmas.TensorCat.SimplesModels

/-!
# Tests for `TensorCat.dualityPermutation`

* The choice is harmless: in a linear abelian monoidal category with finite-dimensional
  morphism spaces, `D(a) = b` as soon as some projective cover of the objects of `b` is a dual
  of some projective cover of the objects of `a` (`dualityPermutation_eq`); conversely, when
  there is such a class, every projective cover `P_{D(a)}` is a dual of every projective cover
  `P_a`, which is the relation `P_a* ≅ P_{D(a)}` of the source
  (`nonempty_exactPairing_dualityPermutation`). When the objects of `a` have no projective
  cover, `D(a) = a` (`dualityPermutation_eq_self`).
* Finite tensor categories: there is always such a class, so that the default is not taken
  (`exists_cover_dualityPermutation`); `D` is a permutation of the classes
  (`dualityPermutation_bijective_of_isFiniteTensorCategory`), and `D(D(a))` is the class of
  the double dual of the objects of `a` (`dualityPermutation_dualityPermutation_eq_mk`). The
  duals of the simple subobjects of a projective cover of the objects of `a` are in the class
  `D(a)`: the socle of `P_0` is `*X_ρ` (`dualityPermutation_eq_mk_of_ne_zero`).
* Semisimple categories: in a multifusion category every simple object is its own projective
  cover, and `D` is the passage to the dual class (`dualityPermutation_eq_dual`,
  `dualityPermutation_mk`); so `D` is an involution and a permutation
  (`dualityPermutation_dualityPermutation`, `dualityPermutation_bijective`), and in a fusion
  category the distinguished index is the class of the unit object
  (`dualityPermutation_unit`).
* Values: for the representations of the group of units of a finite field, `D` takes the line
  on which the units act by multiplication to the line on which they act by their inverses
  (`dualityPermutation_unitsLine`); over the field with seven elements this is another class,
  so `D` is not the identity (`dualityPermutation_unitsLine_ne`,
  `dualityPermutation_ne_id`), and it is not the class of the unit object
  (`dualityPermutation_unitsLine_ne_unit`). For the group of order two in characteristic two,
  where the projective cover of the trivial representation is the regular representation,
  this cover is its own dual and `D` fixes the class of the unit object
  (`exists_cover_swapPlane_dualityPermutation`, `dualityPermutation_unit_fdRep_cyclicTwo`).
-/

namespace TensorCat

namespace DualityPermutationSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

section General

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C]

/-- The choice in `dualityPermutation` is harmless: in a linear abelian monoidal category with
finite-dimensional morphism spaces, `D(a) = b` whenever `p : P ⟶ X` is a projective cover of
the representative `X` of `a`, `q : Q ⟶ Y` is a projective cover of the representative `Y` of
`b`, and `Q` is a dual of `P`. -/
theorem dualityPermutation_eq (hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y))
    {a b : SimpleClass C} {P Q : C} (p : P ⟶ a.out) (q : Q ⟶ b.out) [ExactPairing P Q]
    [Projective P] [Epi p] (hp : ∀ (Z : C) (z : Z ⟶ P), Epi (z ≫ p) → Epi z)
    [Projective Q] [Epi q] (hq : ∀ (Z : C) (z : Z ⟶ Q), Epi (z ≫ q) → Epi z) :
    dualityPermutation a = b :=
  dite_choose_eq_of_covers k hfin (fun P Q => Nonempty (ExactPairing P Q))
    nonempty_iso_of_exactPairing p q ⟨inferInstance⟩ ⟨inferInstance, inferInstance, hp⟩
    ⟨inferInstance, inferInstance, hq⟩

/-- The relation `P_a* ≅ P_{D(a)}` of the source: if some projective cover of the objects
of some class is a dual of some projective cover of the objects of `a`, then every projective
cover `Q` of the representative of `D(a)` is a dual of every projective cover `P` of the
representative of `a`. -/
theorem nonempty_exactPairing_dualityPermutation (hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y))
    {a b : SimpleClass C} {P₀ Q₀ : C} (p₀ : P₀ ⟶ a.out) (q₀ : Q₀ ⟶ b.out) [ExactPairing P₀ Q₀]
    [Projective P₀] [Epi p₀] (hp₀ : ∀ (Z : C) (z : Z ⟶ P₀), Epi (z ≫ p₀) → Epi z)
    [Projective Q₀] [Epi q₀] (hq₀ : ∀ (Z : C) (z : Z ⟶ Q₀), Epi (z ≫ q₀) → Epi z)
    {P Q : C} (p : P ⟶ a.out) (q : Q ⟶ (dualityPermutation a).out)
    [Projective P] [Epi p] (hp : ∀ (Z : C) (z : Z ⟶ P), Epi (z ≫ p) → Epi z)
    [Projective Q] [Epi q] (hq : ∀ (Z : C) (z : Z ⟶ Q), Epi (z ≫ q) → Epi z) :
    Nonempty (ExactPairing P Q) := by
  have hD : dualityPermutation a = b := dualityPermutation_eq k hfin p₀ q₀ hp₀ hq₀
  obtain ⟨i⟩ := nonempty_iso_of_projectiveCover_of_iso k hfin (Iso.refl a.out) p p₀ hp hp₀
  obtain ⟨j⟩ := nonempty_iso_of_projectiveCover_of_iso k hfin
    (eqToIso (congrArg SimpleClass.out hD)) q q₀ hq hq₀
  exact ⟨exactPairingCongr i j⟩

end General

section Default

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [MonoidalCategory C]

/-- The default: a class whose objects have no projective cover is sent to itself. -/
theorem dualityPermutation_eq_self (a : SimpleClass C)
    (h : ¬ ∃ (P : C) (p : P ⟶ a.out), Projective P ∧ Epi p ∧
      ∀ (Z : C) (z : Z ⟶ P), Epi (z ≫ p) → Epi z) :
    dualityPermutation a = a :=
  dif_neg fun ⟨_, P, _, p, _, _, hp, _⟩ => h ⟨P, p, hp⟩

end Default

section FiniteTensor

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- In a finite tensor category the default is never taken, and `D(a)` is the class of the
source: for every class `a` there are a projective cover `P` of the representative of `a` and
a projective cover `Q` of the representative of `D(a)` such that `Q` is a dual of `P`. The
dual of a projective cover of a simple object is projective and indecomposable, hence a
projective cover of a simple object. -/
theorem exists_cover_dualityPermutation (h : IsFiniteTensorCategory k C) (a : SimpleClass C) :
    ∃ (P Q : C) (p : P ⟶ a.out) (q : Q ⟶ (dualityPermutation a).out),
      Nonempty (ExactPairing P Q) ∧
      (Projective P ∧ Epi p ∧ ∀ (Z : C) (z : Z ⟶ P), Epi (z ≫ p) → Epi z) ∧
      (Projective Q ∧ Epi q ∧ ∀ (Z : C) (z : Z ⟶ Q), Epi (z ≫ q) → Epi z) := by
  obtain ⟨hmt, hfa⟩ := h
  have hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y) := IsLocallyFinite.finite_hom (k := k)
  have hlen : ∀ X : C, HasFiniteLength X := IsLocallyFinite.hasFiniteLength (k := k)
  obtain ⟨ab, hab⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst hab
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  obtain ⟨rig⟩ := IsMultitensor.rigid (k := k) (C := C)
  have := IsFiniteAbelian.enoughProjectives (k := k) (C := C)
  obtain ⟨P, p, hP, hpe, hp⟩ := exists_projectiveCover k hfin (X := a.out)
    ⟨Projective.over a.out, Projective.π a.out, inferInstance, inferInstance⟩
  obtain ⟨T, hT, q, hQ, hqe, hq⟩ := exists_cover_rightDual k hfin hlen p hp
  obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso T
  have hq' : ∀ (Z : C) (z : Z ⟶ (Pᘁ : C)), Epi (z ≫ q ≫ e.inv) → Epi z := fun Z z hz =>
    hq Z z (by
      have h1 : z ≫ q = (z ≫ q ≫ e.inv) ≫ e.hom := by simp
      rw [h1]
      infer_instance)
  have hD : dualityPermutation a = SimpleClass.mk T :=
    dualityPermutation_eq k hfin p (q ≫ e.inv) hp hq'
  rw [hD]
  exact ⟨P, (Pᘁ : C), p, q ≫ e.inv, ⟨inferInstance⟩, ⟨hP, hpe, hp⟩, hQ, inferInstance, hq'⟩

/-- In a finite tensor category the duality permutation is a permutation of the classes of
simple objects. It is injective because an object with a given dual is determined up to
isomorphism, and a projective cover has only one simple quotient; there are finitely many
classes. -/
theorem dualityPermutation_bijective_of_isFiniteTensorCategory
    (h : IsFiniteTensorCategory k C) :
    Function.Bijective (dualityPermutation : SimpleClass C → SimpleClass C) := by
  have hinj : Function.Injective (dualityPermutation : SimpleClass C → SimpleClass C) := by
    intro a a' haa'
    obtain ⟨P, Q, p, q, ⟨pair⟩, ⟨hP, hpe, hp⟩, ⟨hQ, hqe, hq⟩⟩ :=
      exists_cover_dualityPermutation k h a
    obtain ⟨P', Q', p', q', ⟨pair'⟩, ⟨hP', hpe', hp'⟩, ⟨hQ', hqe', hq'⟩⟩ :=
      exists_cover_dualityPermutation k h a'
    obtain ⟨hmt, hfa⟩ := h
    have hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y) := IsLocallyFinite.finite_hom (k := k)
    obtain ⟨ab, hab⟩ := IsLocallyFinite.abelian (k := k) (C := C)
    subst hab
    obtain ⟨j⟩ := nonempty_iso_of_projectiveCover_of_iso k hfin
      (eqToIso (congrArg SimpleClass.out haa')) q q' hq hq'
    have i : P ≅ P' := leftDualIso pair (exactPairingCongrRight (X := P') (Y' := Q') j)
    have : Epi (i.hom ≫ p') := epi_comp _ _
    obtain ⟨e⟩ := nonempty_iso_of_essential_epi_of_epi p hp (i.hom ≫ p')
    exact (SimpleClass.eq_of_nonempty_out_iso ⟨e⟩).symm
  have := h.2
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  exact Finite.injective_iff_bijective.mp hinj

/-- The relation `D(D(i)) = i**` of the source: in a finite tensor category, applying the
duality permutation twice to the class of a simple object gives the class of its double dual
`X'`, the dual of a dual `X` of the representative of the class. The double dual of the
covering map is a morphism, not zero, from the double dual of the projective cover onto `X'`,
so that `X'` is its simple quotient. -/
theorem dualityPermutation_dualityPermutation_eq_mk (h : IsFiniteTensorCategory k C)
    (a : SimpleClass C) (X X' : C) [ExactPairing a.out X] [ExactPairing X X'] [Simple X'] :
    dualityPermutation (dualityPermutation a) = SimpleClass.mk X' := by
  obtain ⟨P, Q, p, q, ⟨pair⟩, ⟨hP, hpe, hp⟩, ⟨hQ, hqe, hq⟩⟩ :=
    exists_cover_dualityPermutation k h a
  obtain ⟨P₂, Q₂, p₂, q₂, ⟨pair₂⟩, ⟨hP₂, hpe₂, hp₂⟩, ⟨hQ₂, hqe₂, hq₂⟩⟩ :=
    exists_cover_dualityPermutation k h (dualityPermutation a)
  obtain ⟨hmt, hfa⟩ := h
  have hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y) := IsLocallyFinite.finite_hom (k := k)
  obtain ⟨ab, hab⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst hab
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  obtain ⟨j⟩ := nonempty_iso_of_projectiveCover_of_iso k hfin
    (Iso.refl (dualityPermutation a).out) q p₂ hq hp₂
  have pairQ : ExactPairing Q Q₂ := exactPairingCongrLeft (X' := P₂) j
  have hp0 : p ≠ 0 := fun h0 =>
    Simple.not_isZero a.out (IsZero.of_epi_eq_zero p h0)
  have hm : Pivotal.rightMate X X' Q Q₂ (Pivotal.rightMate P Q a.out X p) ≠ 0 := fun h0 =>
    hp0 (eq_zero_of_rightMate_eq_zero P Q a.out X p
      (eq_zero_of_rightMate_eq_zero X X' Q Q₂ _ h0))
  have := epi_of_nonzero_to_simple hm
  obtain ⟨e⟩ := nonempty_iso_of_essential_epi_of_epi q₂ hq₂
    (Pivotal.rightMate X X' Q Q₂ (Pivotal.rightMate P Q a.out X p))
  rw [← SimpleClass.mk_out (dualityPermutation (dualityPermutation a))]
  exact (SimpleClass.mk_eq_mk_iff _ _).2 ⟨e.symm⟩

/-- The socle of a projective cover: in a finite tensor category, if a simple object `S` has
a morphism that is not zero, hence a monomorphism, to a projective cover `P` of the
representative of the class `a`, then every dual `S'` of `S` is in the class `D(a)`. For the
class `0` of the unit object this is the description of the distinguished index `ρ = D(0)` of
the source: the simple subobjects of `P_0` are the objects `*X_ρ`, those whose dual is `X_ρ`.
The dual of the morphism `S ⟶ P` is a morphism, not zero, from the dual of `P` onto `S'`. -/
theorem dualityPermutation_eq_mk_of_ne_zero (h : IsFiniteTensorCategory k C)
    (a : SimpleClass C) {P S S' : C} (p : P ⟶ a.out) [Projective P] [Epi p]
    (hp : ∀ (Z : C) (z : Z ⟶ P), Epi (z ≫ p) → Epi z) [Simple S'] [ExactPairing S S']
    (i : S ⟶ P) (hi : i ≠ 0) : dualityPermutation a = SimpleClass.mk S' := by
  obtain ⟨P₁, Q₁, p₁, q₁, ⟨pair⟩, ⟨hP₁, hpe₁, hp₁⟩, ⟨hQ₁, hqe₁, hq₁⟩⟩ :=
    exists_cover_dualityPermutation k h a
  obtain ⟨hmt, hfa⟩ := h
  have hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y) := IsLocallyFinite.finite_hom (k := k)
  obtain ⟨ab, hab⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst hab
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  obtain ⟨j⟩ := nonempty_iso_of_projectiveCover_of_iso k hfin (Iso.refl a.out) p p₁ hp hp₁
  have hij : i ≫ j.hom ≠ 0 := fun h0 => hi (by
    rw [← cancel_mono j.hom, h0, zero_comp])
  have hm : Pivotal.rightMate S S' P₁ Q₁ (i ≫ j.hom) ≠ 0 := fun h0 =>
    hij (eq_zero_of_rightMate_eq_zero S S' P₁ Q₁ _ h0)
  have := epi_of_nonzero_to_simple hm
  obtain ⟨e⟩ := nonempty_iso_of_essential_epi_of_epi q₁ hq₁
    (Pivotal.rightMate S S' P₁ Q₁ (i ≫ j.hom))
  rw [← SimpleClass.mk_out (dualityPermutation a)]
  exact (SimpleClass.mk_eq_mk_iff _ _).2 ⟨e.symm⟩

end FiniteTensor

section Multifusion

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsMultifusion k C]

/-- In a multifusion category every simple object is its own projective cover, so the duality
permutation is the passage to the dual class: `D(a) = a*`. -/
theorem dualityPermutation_eq_dual (a : SimpleClass C) :
    dualityPermutation a = SimpleClass.dual k a := by
  have hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y) := IsLocallyFinite.finite_hom (k := k)
  have hss : ∀ X : C, IsSemisimpleObject X := IsSemisimple.isSemisimpleObject
  obtain ⟨ab, hab⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst hab
  obtain ⟨e⟩ := SimpleClass.nonempty_exactPairing_out_dual k a
  have := CategoryTheory.Semisimple.projective_of_isSemisimple hss a.out
  have := CategoryTheory.Semisimple.projective_of_isSemisimple hss (SimpleClass.dual k a).out
  exact dualityPermutation_eq k hfin (𝟙 a.out) (𝟙 (SimpleClass.dual k a).out)
    (essential_id a.out) (essential_id (SimpleClass.dual k a).out)

include k in
/-- In a multifusion category the duality permutation takes the class of a simple object `X`
to the class of any dual `Y` of `X`. -/
theorem dualityPermutation_mk (X Y : C) [Simple X] [Simple Y] [ExactPairing X Y] :
    dualityPermutation (SimpleClass.mk X) = SimpleClass.mk Y := by
  rw [dualityPermutation_eq_dual k, SimpleClass.dual_mk k X Y]

include k in
/-- In a multifusion category `D(D(a)) = a`: the class `a**` of the source is `a`. -/
theorem dualityPermutation_dualityPermutation (a : SimpleClass C) :
    dualityPermutation (dualityPermutation a) = a := by
  rw [dualityPermutation_eq_dual k, dualityPermutation_eq_dual k, SimpleClass.dual_dual]

include k in
/-- In a multifusion category the duality permutation is a permutation of the classes of
simple objects. -/
theorem dualityPermutation_bijective :
    Function.Bijective (dualityPermutation : SimpleClass C → SimpleClass C) :=
  Function.Involutive.bijective (dualityPermutation_dualityPermutation k)

end Multifusion

section Fusion

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsFusion k C]

/-- In a fusion category the distinguished index `ρ = D(0)` is the class `0` of the unit
object. -/
theorem dualityPermutation_unit :
    dualityPermutation (SimpleClass.unit k C) = SimpleClass.unit k C := by
  rw [dualityPermutation_eq_dual k, SimpleClass.dual_unit]

end Fusion

/-! ### Representations of the units of a finite field -/

section Units

attribute [local instance] Pointed.fact_prime_seven fdRep_units_isFusion unitsLine_simple
  unitsInvLine_simple

/-- Value. For the representations of the group of units of a finite field, the duality
permutation takes the line on which the units act by multiplication to the line on which they
act by their inverses. -/
theorem dualityPermutation_unitsLine (K : Type u) [Field K] [Finite K] :
    dualityPermutation (SimpleClass.mk (unitsLine K)) = SimpleClass.mk (unitsInvLine K) := by
  obtain ⟨e₁⟩ := unitsLine_tensor_unitsInvLine K
  obtain ⟨e₂⟩ := unitsInvLine_tensor_unitsLine K
  obtain ⟨p, -, -⟩ := ExactPairing.exists_of_tensorIso e₁.symm e₂
  exact @dualityPermutation_mk K _ _ _ _ _ _ _ (unitsLine K) (unitsInvLine K) _ _ p

/-- Non-example. Over the field with seven elements, where the unit `3` is not its own
inverse, the duality permutation does not fix the class of the line on which the units act by
multiplication. -/
theorem dualityPermutation_unitsLine_ne :
    dualityPermutation (SimpleClass.mk (unitsLine (ZMod 7))) ≠
      SimpleClass.mk (unitsLine (ZMod 7)) := by
  rw [dualityPermutation_unitsLine]
  intro h
  obtain ⟨e⟩ := (SimpleClass.mk_eq_mk_iff _ _).1 h
  exact (unitsLine_not_iso_unitsInvLine (ZMod 7) (Units.mk0 3 (by decide))
    (fun h3 => absurd (congrArg Units.val h3) (by decide))).false e.symm

/-- Non-example. The duality permutation of the representations of the units of the field
with seven elements is not the identity. -/
theorem dualityPermutation_ne_id :
    (dualityPermutation : SimpleClass (FDRep (ZMod 7) (ZMod 7)ˣ) → _) ≠ id := fun h =>
  dualityPermutation_unitsLine_ne (congrFun h _)

/-- Non-example. Over the field with seven elements the duality permutation does not take the
class of the line on which the units act by multiplication to the class of the unit object:
the units do not act trivially on the dual line. -/
theorem dualityPermutation_unitsLine_ne_unit :
    dualityPermutation (SimpleClass.mk (unitsLine (ZMod 7))) ≠
      SimpleClass.unit (ZMod 7) (FDRep (ZMod 7) (ZMod 7)ˣ) := by
  rw [dualityPermutation_unitsLine]
  intro h
  have := IsFusion.simple_unit (ZMod 7) (FDRep (ZMod 7) (ZMod 7)ˣ)
  obtain ⟨e⟩ := (SimpleClass.mk_eq_mk_iff (unitsInvLine (ZMod 7))
    (𝟙_ (FDRep (ZMod 7) (ZMod 7)ˣ))).1 h
  obtain ⟨e₁⟩ := characterLine_one_iso (K := ZMod 7) (G := (ZMod 7)ˣ)
  have h3 : (((Units.mk0 (3 : ZMod 7) (by decide))⁻¹ : (ZMod 7)ˣ) : ZMod 7) = 1 :=
    DFunLike.congr_fun (eq_of_characterLine_iso (e ≪≫ e₁.symm))
      (Units.mk0 (3 : ZMod 7) (by decide))
  have h4 : Units.mk0 (3 : ZMod 7) (by decide) = 1 := inv_eq_one.mp (Units.ext h3)
  exact absurd (congrArg Units.val h4) (by decide)

end Units

/-! ### The group of order two in characteristic two -/

section CyclicTwo

attribute [local instance] fdRep_simple_unit

variable (k : Type u) [Field k] [CharP k 2]

/-- Value, in a finite tensor category that is not semisimple. Over a field of characteristic
two the trivial representation of the group of order two is not projective; its projective
cover is the regular representation `P`, of dimension two. Here `P` is a projective cover of
the representative of the class `0` of the unit object and of the representative of `D(0)`,
and `P` is its own dual: `P_0* ≅ P_{D(0)}`. -/
theorem exists_cover_swapPlane_dualityPermutation :
    ∃ (p : swapPlane k ⟶ (SimpleClass.mk (𝟙_ (FDRep k (Multiplicative (ZMod 2))))).out)
      (q : swapPlane k ⟶ (dualityPermutation
        (SimpleClass.mk (𝟙_ (FDRep k (Multiplicative (ZMod 2)))))).out),
      Nonempty (ExactPairing (swapPlane k) (swapPlane k)) ∧
      (Projective (swapPlane k) ∧ Epi p ∧
        ∀ (Z : FDRep k (Multiplicative (ZMod 2))) (z : Z ⟶ swapPlane k), Epi (z ≫ p) → Epi z) ∧
      (Projective (swapPlane k) ∧ Epi q ∧
        ∀ (Z : FDRep k (Multiplicative (ZMod 2))) (z : Z ⟶ swapPlane k),
          Epi (z ≫ q) → Epi z) := by
  have h := (FiniteTensorCategorySanity.fdRep_cyclicTwo k).1
  obtain ⟨P, Q, p, q, ⟨pair⟩, ⟨hP, hpe, hp⟩, ⟨hQ, hqe, hq⟩⟩ :=
    exists_cover_dualityPermutation k h (SimpleClass.mk (𝟙_ (FDRep k (Multiplicative (ZMod 2)))))
  have := h.1
  have hfin : ∀ X Y : FDRep k (Multiplicative (ZMod 2)), Module.Finite k (X ⟶ Y) :=
    IsLocallyFinite.finite_hom (k := k)
  have := swapPlane_projective (k := k)
  have := swapAugmentation_epi k
  have hc : ∀ {S : FDRep k (Multiplicative (ZMod 2))}
      (e : S ≅ 𝟙_ (FDRep k (Multiplicative (ZMod 2))))
      (Z : FDRep k (Multiplicative (ZMod 2))) (z : Z ⟶ swapPlane k),
      Epi (z ≫ swapAugmentation k ≫ e.inv) → Epi z := fun e Z z hz =>
    swapAugmentation_essential k Z z (by
      have h1 : z ≫ swapAugmentation k = (z ≫ swapAugmentation k ≫ e.inv) ≫ e.hom := by simp
      rw [h1]
      infer_instance)
  obtain ⟨e₁⟩ := fdRep_cyclicTwo_simple_iso_unit
    (SimpleClass.mk (𝟙_ (FDRep k (Multiplicative (ZMod 2))))).out
  obtain ⟨e₂⟩ := fdRep_cyclicTwo_simple_iso_unit
    (dualityPermutation (SimpleClass.mk (𝟙_ (FDRep k (Multiplicative (ZMod 2)))))).out
  obtain ⟨i⟩ := nonempty_iso_of_projectiveCover_of_iso k hfin (Iso.refl _)
    (swapAugmentation k ≫ e₁.inv) p (hc e₁) hp
  obtain ⟨j⟩ := nonempty_iso_of_projectiveCover_of_iso k hfin (Iso.refl _)
    (swapAugmentation k ≫ e₂.inv) q (hc e₂) hq
  exact ⟨swapAugmentation k ≫ e₁.inv, swapAugmentation k ≫ e₂.inv, ⟨exactPairingCongr i j⟩,
    ⟨inferInstance, inferInstance, hc e₁⟩, ⟨inferInstance, inferInstance, hc e₂⟩⟩

/-- Value. Over a field of characteristic two the duality permutation of the representations
of the group of order two fixes the class of the unit object, the only class: the
distinguished index is that of the unit object. -/
theorem dualityPermutation_unit_fdRep_cyclicTwo :
    dualityPermutation (SimpleClass.mk (𝟙_ (FDRep k (Multiplicative (ZMod 2))))) =
      SimpleClass.mk (𝟙_ (FDRep k (Multiplicative (ZMod 2)))) := by
  obtain ⟨e⟩ := fdRep_cyclicTwo_simple_iso_unit
    (dualityPermutation (SimpleClass.mk (𝟙_ (FDRep k (Multiplicative (ZMod 2)))))).out
  rw [← SimpleClass.mk_out (dualityPermutation _)]
  exact (SimpleClass.mk_eq_mk_iff _ _).2 ⟨e⟩

end CyclicTwo

end DualityPermutationSanity

end TensorCat
