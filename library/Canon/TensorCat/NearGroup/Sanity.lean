/-
Tests for near-group categories.
-/
import Canon.TensorCat.NearGroup
import Canon.TensorCat.Functor
import Canon.TensorCat.Grothendieck
import Canon.TensorCat.Simples
import Canon.RingTheory.ZPlusRing
import Canon.TambaraYamagami.FusionRing
import Canon.Lemmas.FSymbol.GrothendieckRing
import Canon.Lemmas.FSymbol.Invertible
import Canon.Lemmas.FSymbol.Multiplicity
import Canon.Lemmas.FusionMat.FibonacciComplex
import Canon.Lemmas.FusionMat.InvertibleLabels
import Canon.Lemmas.TambaraYamagami.Bicharacter
import Canon.Lemmas.TambaraYamagami.FusionRing
import Canon.Lemmas.TambaraYamagami.Structure
import Canon.Lemmas.TensorCat.Equivalence.Tensor
import Canon.Lemmas.TensorCat.InvertibleIso
import Canon.Lemmas.TensorCat.InvertibleSimple
import Canon.Lemmas.TensorCat.PointedEquivalence
import Canon.Lemmas.TensorCat.SimpleClass
import Canon.Lemmas.TensorCat.SimpleDual
import Canon.Lemmas.TensorCat.Vec
import Canon.Lemmas.TensorCat.VecFusion
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Tests for near-group categories

* The definition in the words of the source: among the isomorphism classes of simple objects
  exactly one is not invertible (`isNearGroup_iff_existsUnique_simpleClass`).
* First properties: a near-group category is not pointed; its simple objects that are not
  invertible are all isomorphic; such an object `X` is isomorphic to its duals and absorbs the
  invertible objects, `g ⊗ X ≅ X ≅ X ⊗ g`; every invertible object occurs exactly once in
  `X ⊗ X`; tensor equivalent categories are near-group categories together.
* The Grothendieck ring: if the simple object `X` that is not invertible does not occur in
  `X ⊗ X` (`n = 0`), the Grothendieck ring of a near-group category over an algebraically
  closed field is the Tambara–Yamagami fusion ring of its group `G` of invertible objects
  (`IsNearGroup.exists_isBasedRingIso`).
* Examples: the Tambara–Yamagami category of a finite abelian group `A` is a near-group
  category exactly when `A` has at least two elements; its group `G` is `A`, its multiplicity
  `n` is `0`, and its Grothendieck ring is the Tambara–Yamagami fusion ring of `A`. The Ising
  categories over the complex numbers are near-group categories. The Fibonacci categories are
  near-group categories with trivial `G` and `n = 1`.
* Non-examples: the category of vector spaces (no simple object fails to be invertible), the
  Tambara–Yamagami category of the trivial group, and `SU(2)₄`, in which the simple objects
  of spins `1/2` and `1` are not isomorphic and neither is invertible.
-/

namespace CategoryTheory

namespace NearGroupSanity

open MonoidalCategory TensorCat

universe w v u x

section General

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- **The definition in the words of the source.** A fusion category is a near-group category
exactly when, among the isomorphism classes of its simple objects, exactly one class is not
invertible. Invertibility of a class is tested on its chosen representative. -/
theorem isNearGroup_iff_existsUnique_simpleClass :
    IsNearGroup k C ↔ IsFusion k C ∧ ∃! x : SimpleClass C, ¬ IsInvertible x.out := by
  constructor
  · rintro ⟨hF, X, hX, hXn, hall⟩
    obtain ⟨i⟩ := SimpleClass.nonempty_out_mk_iso X
    refine ⟨hF, SimpleClass.mk X, fun h => hXn (h.of_iso i), fun y hy => ?_⟩
    obtain ⟨j⟩ := (hall y.out inferInstance).resolve_left hy
    exact SimpleClass.eq_of_nonempty_out_iso ⟨j ≪≫ i.symm⟩
  · rintro ⟨hF, x, hx, huniq⟩
    refine ⟨hF, x.out, inferInstance, hx, fun Y hY => ?_⟩
    by_cases hYi : IsInvertible Y
    · exact Or.inl hYi
    · obtain ⟨i⟩ := SimpleClass.nonempty_out_mk_iso Y
      have h1 : SimpleClass.mk Y = x := huniq _ fun h => hYi (h.of_iso i)
      exact Or.inr ⟨i.symm ≪≫ eqToIso (congrArg SimpleClass.out h1)⟩

/-- A near-group category is not pointed: one of its simple objects is not invertible. -/
theorem IsNearGroup.not_isPointed (h : IsNearGroup k C) : ¬ IsPointed C := by
  obtain ⟨-, X, hX, hXn, -⟩ := h
  exact fun hp => hXn (hp X hX)

/-- In a near-group category any two simple objects that are not invertible are
isomorphic. -/
theorem IsNearGroup.nonempty_iso (h : IsNearGroup k C) {Y Z : C} [Simple Y] [Simple Z]
    (hY : ¬ IsInvertible Y) (hZ : ¬ IsInvertible Z) : Nonempty (Y ≅ Z) := by
  obtain ⟨-, X, -, -, hall⟩ := h
  obtain ⟨i⟩ := (hall Y inferInstance).resolve_left hY
  obtain ⟨j⟩ := (hall Z inferInstance).resolve_left hZ
  exact ⟨i ≪≫ j.symm⟩

/-- **Self-duality.** In a near-group category the simple object `X` that is not invertible
is isomorphic to each of its right duals: a dual of `X` is again simple and not invertible. -/
theorem IsNearGroup.nonempty_rightDual_iso (h : IsNearGroup k C) {X Y : C} [ExactPairing X Y]
    [Simple X] (hX : ¬ IsInvertible X) : Nonempty (Y ≅ X) := by
  have := h.1
  have : Simple Y := IsMultitensor.simple_of_exactPairing k X Y
  exact IsNearGroup.nonempty_iso h (fun hY => hX hY.of_rightDual) hX

/-- **Absorption.** In a near-group category over an algebraically closed field the simple
object `X` that is not invertible absorbs every invertible object `g`:
`g ⊗ X ≅ X` and `X ⊗ g ≅ X`. -/
theorem IsNearGroup.nonempty_tensor_iso (h : IsNearGroup k C) {g X : C}
    (hg : IsInvertible g) [Simple X] (hX : ¬ IsInvertible X) :
    Nonempty (g ⊗ X ≅ X) ∧ Nonempty (X ⊗ g ≅ X) := by
  have := h.1
  obtain ⟨g', ⟨e₁⟩, ⟨e₂⟩⟩ := (exists_exactPairing_isIso_iff g).1 hg
  have hg' : IsInvertible g' := IsInvertible.of_tensorIso e₂ e₁
  have : Simple (g ⊗ X) := hg.simple_tensor_left k X
  have : Simple (X ⊗ g) := hg.simple_tensor_right k X
  constructor
  · refine IsNearGroup.nonempty_iso h (fun hgX => hX ((hg'.tensor hgX).of_iso ?_)) hX
    exact (α_ g' g X).symm ≪≫ whiskerRightIso e₂ X ≪≫ λ_ X
  · refine IsNearGroup.nonempty_iso h (fun hXg => hX ((hXg.tensor hg').of_iso ?_)) hX
    exact α_ X g g' ≪≫ whiskerLeftIso X e₁ ≪≫ ρ_ X

/-- **The fusion rule of `X ⊗ X`.** In a near-group category over an algebraically closed
field every invertible object `g` occurs exactly once in `X ⊗ X`, where `X` is the simple
object that is not invertible: morphisms `g ⟶ X ⊗ X` correspond to morphisms `X* ⊗ g ⟶ X`,
and `X* ⊗ g ≅ X`. So `X ⊗ X` is the sum of the invertible simple objects, once each, and of
`n` copies of `X`. -/
theorem IsNearGroup.fusionCoeff_eq_one (h : IsNearGroup k C) {g X : C}
    (hg : IsInvertible g) [Simple X] (hX : ¬ IsInvertible X) : fusionCoeff k X X g = 1 := by
  have := h.1
  obtain ⟨i⟩ := (IsNearGroup.nonempty_tensor_iso h hg hX).2
  obtain ⟨_⟩ := IsMultitensor.rigid (k := k) (C := C)
  obtain ⟨j⟩ := IsNearGroup.nonempty_rightDual_iso h (X := X) (Y := Xᘁ) hX
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have := fun Y Z : C => IsLocallyFinite.finite_hom (k := k) Y Z
  have := IsLocallyFinite.hasKernels k C
  rw [fusionCoeff, ← (Semisimple.tensorLeftHomLinearEquiv (k := k) g X Xᘁ X).finrank_eq,
    (Linear.homCongr k (whiskerRightIso j g ≪≫ i) (Iso.refl X)).finrank_eq]
  exact finrank_endomorphism_simple_eq_one k X

end General

section Equivalence

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D]
  [MonoidalCategory D]

/-- A category tensor equivalent to a near-group category is a near-group category. -/
theorem IsNearGroup.of_isTensorEquivalent (h : IsTensorEquivalent k C D)
    (hD : IsNearGroup k D) : IsNearGroup k C := by
  obtain ⟨hF, X, hX, hXn, hall⟩ := hD
  have hFC : IsFusion k C := h.symm.isFusion
  obtain ⟨F, _, -, _⟩ := h
  let i : F.obj (F.objPreimage X) ≅ X := F.objObjPreimageIso X
  have hsim : Simple (F.objPreimage X) :=
    (simple_obj_iff F _).1 (Simple.of_iso i)
  refine ⟨hFC, F.objPreimage X, hsim, fun hinv => hXn ((hinv.map F).of_iso i), fun Y hY => ?_⟩
  rcases hall (F.obj Y) (simple_obj F Y) with hFY | ⟨⟨j⟩⟩
  · exact Or.inl (isInvertible_of_isInvertible_map F hFY)
  · exact Or.inr ⟨F.preimageIso (j ≪≫ i.symm)⟩

/-- Tensor equivalent categories are near-group categories together. -/
theorem isNearGroup_iff_of_isTensorEquivalent (h : IsTensorEquivalent k C D) :
    IsNearGroup k C ↔ IsNearGroup k D :=
  ⟨IsNearGroup.of_isTensorEquivalent h.symm, IsNearGroup.of_isTensorEquivalent h⟩

end Equivalence

section Realization

open FSymbol

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {S : Type x} [Fintype S] {N : S → S → S → Prop}

/-- A fusion category generated by a realisation of fusion rules in which exactly one of the
objects is not invertible is a near-group category. -/
theorem isNearGroup_of_realization [hF : IsFusion k C] (R : Realization k C N)
    (hg : R.Generates) (m : S) (hm : ¬ IsInvertible (R.X m))
    (h : ∀ s, s ≠ m → IsInvertible (R.X s)) : IsNearGroup k C := by
  refine ⟨hF, R.X m, R.simple hg m, hm, fun Y hY => ?_⟩
  obtain ⟨s, ⟨i⟩⟩ := R.exists_iso_of_simple hg Y
  by_cases hs : s = m
  · subst hs
    exact Or.inr ⟨i.symm⟩
  · exact Or.inl ((h s hs).of_iso i)

/-- A category generated by a realisation of fusion rules in which two different objects are
not invertible is not a near-group category. -/
theorem not_isNearGroup_of_realization (R : Realization k C N) (hg : R.Generates) {s t : S}
    (hst : s ≠ t) (hs : ¬ IsInvertible (R.X s)) (ht : ¬ IsInvertible (R.X t)) :
    ¬ IsNearGroup k C := by
  rintro ⟨-, X, -, -, hall⟩
  obtain ⟨i⟩ := (hall (R.X s) (R.simple hg s)).resolve_left hs
  obtain ⟨j⟩ := (hall (R.X t) (R.simple hg t)).resolve_left ht
  exact hst (R.eq_of_iso s t ⟨i ≪≫ j.symm⟩)

end Realization

section GrothendieckRing

open FSymbol TambaraYamagami

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] {G : Type x} [Group G] [Fintype G] [DecidableEq G]

/-- **The Grothendieck ring of a near-group category with `n = 0`.** Let `C` be a near-group
category over an algebraically closed field, let the finite group `G` label its invertible
simple objects, by a family `I` with `I a ⊗ I b ≅ I (ab)` that meets every class of invertible
simple objects once, and let `M` be its simple object that is not invertible. If `M` does not
occur in `M ⊗ M`, then the Grothendieck ring of `C` is the Tambara–Yamagami fusion ring of
`G`: some ring isomorphism maps the basis of the fusion ring onto the classes of the simple
objects, the basis element of `a` to the class of `I a` and the last basis element to the
class of `M`. -/
theorem IsNearGroup.exists_isBasedRingIso (h : IsNearGroup k C) (I : G → C) (M : C)
    (hI : ∀ a, Simple (I a) ∧ IsInvertible (I a))
    (hinj : ∀ a b, Nonempty (I a ≅ I b) → a = b)
    (hsurj : ∀ Y : C, Simple Y → IsInvertible Y → ∃ a, Nonempty (Y ≅ I a))
    (hmul : ∀ a b, Nonempty (I a ⊗ I b ≅ I (a * b)))
    [Simple M] (hM : ¬ IsInvertible M) (hn : fusionCoeff k M M M = 0) :
    ∃ φ : (FusionRing G).carrier ≃+* GrothendieckRing C,
      IsBasedRingIso (Set.range (FusionRing G).basis) (GrothendieckRing.simpleClasses C) φ ∧
        (∀ a, φ ((FusionRing G).basis (some a)) = GrothendieckRing.mk (I a)) ∧
        φ ((FusionRing G).basis none) = GrothendieckRing.mk M := by
  have hF := h.1
  have hX : ∀ s, Simple (obj I M s) := by
    rintro (_ | a)
    · exact ‹Simple M›
    · exact (hI a).1
  have hXinj : ∀ s t, Nonempty (obj I M s ≅ obj I M t) → s = t := by
    rintro (_ | a) (_ | b) ⟨e⟩
    · rfl
    · exact absurd ((hI b).2.of_iso e.symm) hM
    · exact absurd ((hI a).2.of_iso e) hM
    · exact congrArg some (hinj a b ⟨e⟩)
  have hXsurj : ∀ Z : C, Simple Z → ∃ s, Nonempty (Z ≅ obj I M s) := by
    intro Z hZ
    by_cases hZi : IsInvertible Z
    · obtain ⟨a, ha⟩ := hsurj Z hZ hZi
      exact ⟨some a, ha⟩
    · exact ⟨none, IsNearGroup.nonempty_iso h hZi hM⟩
  have hunit : Nonempty (𝟙_ C ≅ obj I M (some 1)) := by
    obtain ⟨Y, ⟨e₁⟩, -⟩ := (exists_exactPairing_isIso_iff (I 1)).1 (hI 1).2
    obtain ⟨e⟩ := hmul 1 1
    rw [mul_one] at e
    exact ⟨e₁.symm ≪≫ whiskerRightIso e.symm Y ≪≫ α_ (I 1) (I 1) Y ≪≫
      whiskerLeftIso (I 1) e₁ ≪≫ ρ_ (I 1)⟩
  have hfin : ∀ s t u, Module.finrank k (obj I M u ⟶ obj I M s ⊗ obj I M t) =
      if fusion (A := G) s t u then 1 else 0 := by
    rintro (_ | a) (_ | b) u
    · rcases u with _ | c
      · exact hn.trans (if_neg fun hu => hu rfl).symm
      · exact (IsNearGroup.fusionCoeff_eq_one h (hI c).2 hM).trans
          (if_pos (Option.some_ne_none c)).symm
    · obtain ⟨e⟩ := (IsNearGroup.nonempty_tensor_iso h (hI b).2 hM).2
      exact (finrank_hom_of_iso (k := k) (obj I M) hX hXinj (r := none) e u).trans
        (if_congr Iff.rfl rfl rfl)
    · obtain ⟨e⟩ := (IsNearGroup.nonempty_tensor_iso h (hI a).2 hM).1
      exact (finrank_hom_of_iso (k := k) (obj I M) hX hXinj (r := none) e u).trans
        (if_congr Iff.rfl rfl rfl)
    · obtain ⟨e⟩ := hmul a b
      exact (finrank_hom_of_iso (k := k) (obj I M) hX hXinj (r := some (a * b)) e u).trans
        (if_congr Iff.rfl rfl rfl)
  obtain ⟨R, ε, -, hg, hRX⟩ := Realization.exists_of_simples (k := k) (N := fusion (A := G))
    (obj I M) hX hXinj hXsurj (some 1) hunit
    (by rintro (_ | a) t <;> simp [fusion, eq_comm])
    (by rintro (_ | a) t <;> simp [fusion, eq_comm])
    (fun s t u hN => by rw [hfin, if_pos hN]) (fun s t u hN => by rw [hfin, if_neg hN])
  obtain ⟨i, hi, himg⟩ := Realization.exists_ringEquiv (S := Option G) (FusionRing G).basis R ε hg
    (FusionRing.repr_mul G) (FusionRing.some_one G)
  refine ⟨i, himg, fun a => ?_, ?_⟩
  · rw [hi, hRX]
    rfl
  · rw [hi, hRX]
    rfl

end GrothendieckRing

section TambaraYamagami

open FSymbol TambaraYamagami

variable {k : Type w} [Field k] [IsAlgClosed k] {A : Type x} [CommGroup A] [Fintype A] [DecidableEq A]

/-- **Example and non-example.** The Tambara–Yamagami category `TY(A, χ, τ)` is a near-group
category exactly when the group `A` has at least two elements: its simple objects are the
invertible objects `a ∈ A` and the object `m`, and `m ⊗ m` is the sum of the `a`, so that `m`
is not invertible unless `A` is trivial, in which case `m ⊗ m ≅ 𝟙` and the category is
pointed. -/
theorem isNearGroup_TY_iff (d : Datum k A) :
    IsNearGroup k (TY d).1 ↔ 1 < Fintype.card A := by
  constructor
  · rintro ⟨-, X, hX, hXn, -⟩
    by_contra hA
    have hA1 : Fintype.card A = 1 := le_antisymm (not_lt.1 hA) Fintype.card_pos
    obtain ⟨s, ⟨i⟩⟩ := (realization d).exists_iso_of_simple (realization_generates d) X
    rcases s with _ | a
    · exact hXn ((isInvertible_X_none d hA1).of_iso i)
    · exact hXn ((isInvertible_X_some d a).of_iso i)
  · intro hA
    have := isFusion d
    refine isNearGroup_of_realization (realization d) (realization_generates d) none
      (not_isInvertible_X_none d hA) fun s hs => ?_
    rcases s with _ | a
    · exact absurd rfl hs
    · exact isInvertible_X_some d a

/-- **The group `G` of a Tambara–Yamagami category is `A`.** When `A` has at least two
elements, `TY(A, χ, τ)` is a near-group category in which a simple object is invertible
exactly when it is isomorphic to the object of some `a ∈ A`; the objects of different
elements are not isomorphic, and the tensor product of the objects of `a` and `b` is the
object of `ab`. -/
theorem isNearGroup_TY_group (d : Datum k A) (hA : 1 < Fintype.card A) :
    IsNearGroup k (TY d).1 ∧
      (∀ Y : (TY d).1, Simple Y →
        (IsInvertible Y ↔ ∃ a : A, Nonempty (Y ≅ (realization d).X (some a)))) ∧
      ∀ a b : A,
        (Nonempty ((realization d).X (some a) ≅ (realization d).X (some b)) → a = b) ∧
          Nonempty ((realization d).X (some a) ⊗ (realization d).X (some b) ≅
            (realization d).X (some (a * b))) := by
  refine ⟨(isNearGroup_TY_iff d).2 hA, fun Y hY => ⟨fun hYi => ?_, ?_⟩,
    fun a b => ⟨fun hab => ?_, ?_⟩⟩
  · obtain ⟨s, ⟨i⟩⟩ := (realization d).exists_iso_of_simple (realization_generates d) Y
    rcases s with _ | a
    · exact absurd (hYi.of_iso i.symm) (not_isInvertible_X_none d hA)
    · exact ⟨a, ⟨i.symm⟩⟩
  · rintro ⟨a, ⟨i⟩⟩
    exact (isInvertible_X_some d a).of_iso i.symm
  · exact Option.some_injective _ ((realization d).eq_of_iso _ _ hab)
  · exact ⟨(realization d).isoOfUnique (s := some a) (t := some b) (u := some (a * b)) rfl
      fun _ h => h⟩

/-- **The multiplicity `n` of a Tambara–Yamagami category is `0`.** When `A` has at least
two elements, `TY(A, χ, τ)` is a near-group category whose simple object that is not
invertible is `m`, and `m` does not occur in `m ⊗ m`. -/
theorem isNearGroup_TY_multiplicity (d : Datum k A) (hA : 1 < Fintype.card A) :
    IsNearGroup k (TY d).1 ∧ Simple ((realization d).X none) ∧
      ¬ IsInvertible ((realization d).X none) ∧
      fusionCoeff k ((realization d).X none) ((realization d).X none)
        ((realization d).X none) = 0 := by
  refine ⟨(isNearGroup_TY_iff d).2 hA, simple_X d none, not_isInvertible_X_none d hA, ?_⟩
  rw [(realization d).fusionCoeff_eq, if_neg fun h => h rfl]

/-- **The Grothendieck ring of a near-group category with `n = 0`.** Over an algebraically
closed field, when `A` has at least two elements, the Grothendieck ring of the near-group
category `TY(A, χ, τ)` is the Tambara–Yamagami fusion ring of its group `A`: some ring
isomorphism maps the basis of the fusion ring onto the classes of the simple objects, the
basis element of `a ∈ A` to the class of the object of `a` and the last basis element to
the class of `m`. -/
theorem isNearGroup_TY_grothendieckRing (d : Datum k A)
    (hA : 1 < Fintype.card A) :
    IsNearGroup k (TY d).1 ∧
      ∃ φ : (FusionRing A).carrier ≃+* GrothendieckRing (TY d).1,
        IsBasedRingIso (Set.range (FusionRing A).basis)
          (GrothendieckRing.simpleClasses (TY d).1) φ ∧
        ∀ s, φ ((FusionRing A).basis s) = GrothendieckRing.mk ((realization d).X s) := by
  have hC : IsMultifusion k (TY d).1 := (isFusion d).toIsMultifusion
  have : IsSemisimple (TY d).1 := IsMultifusion.toIsSemisimple (k := k)
  obtain ⟨i, hi, himg⟩ := Realization.exists_ringEquiv (S := Option A) (FusionRing A).basis
    (realization d) (Iso.refl _) (realization_generates d) (FusionRing.repr_mul A)
    (FusionRing.some_one A)
  exact ⟨(isNearGroup_TY_iff d).2 hA, i, himg, hi⟩

/-- **The Ising categories.** Over the complex numbers the group with two elements has
Tambara–Yamagami parameters, and each of them gives a near-group category. -/
theorem isNearGroup_TY_complex :
    Nonempty (Datum ℂ (Multiplicative (ZMod 2))) ∧
      ∀ d : Datum ℂ (Multiplicative (ZMod 2)), IsNearGroup ℂ (TY d).1 := by
  refine ⟨?_, fun d => (isNearGroup_TY_iff d).2 (by decide)⟩
  obtain ⟨χ, hs, hi⟩ := exists_symm_injective_bicharacter (Multiplicative (ZMod 2)) ℂ
  obtain ⟨τ, hτ⟩ := IsAlgClosed.exists_pow_nat_eq
    ((Fintype.card (Multiplicative (ZMod 2)) : ℂ)⁻¹) (n := 2) (by norm_num)
  have hc : (Fintype.card (Multiplicative (ZMod 2)) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact ⟨⟨χ, hs, (injective_iff_forall_eq_one χ).mp hi, τ,
    by rw [hτ, inv_mul_cancel₀ hc]⟩⟩

end TambaraYamagami

section Fibonacci

open FSymbol FSymbol.Fibonacci

variable {k : Type w} [Field k] [IsAlgClosed k]

/-- **Example.** The Fibonacci categories are near-group categories: the unit object is
invertible and the object `τ` is not. -/
theorem isNearGroup_fib (d : Datum k) : IsNearGroup k (Fib d) := by
  have := Fib.isFusion d
  refine isNearGroup_of_realization (Fib.realization d) (Fib.realization_generates d) 1
    (Fib.not_isInvertible_obj_one d) fun s hs => ?_
  have h0 : s = 0 := by
    fin_cases s
    · rfl
    · exact absurd rfl hs
  subst h0
  exact IsInvertible.unit

/-- **The group `G` of a Fibonacci category is trivial and its multiplicity `n` is `1`.** A
Fibonacci category is a near-group category in which a simple object is invertible exactly
when it is isomorphic to the unit object; its simple object that is not invertible is `τ`,
and `τ` occurs once in `τ ⊗ τ`. -/
theorem isNearGroup_fib_group_multiplicity (d : Datum k) :
    IsNearGroup k (Fib d) ∧
      (∀ Y : Fib d, Simple Y → (IsInvertible Y ↔ Nonempty (Y ≅ 𝟙_ (Fib d)))) ∧
      ¬ IsInvertible (Fib.obj d 1) ∧
      fusionCoeff k (Fib.obj d 1) (Fib.obj d 1) (Fib.obj d 1) = 1 := by
  refine ⟨isNearGroup_fib d, fun Y hY => ⟨fun hYi => ?_, ?_⟩, Fib.not_isInvertible_obj_one d, ?_⟩
  · obtain ⟨s, ⟨i⟩⟩ :=
      (Fib.realization d).exists_iso_of_simple (Fib.realization_generates d) Y
    fin_cases s
    · exact ⟨i.symm⟩
    · exact absurd (hYi.of_iso i.symm) (Fib.not_isInvertible_obj_one d)
  · rintro ⟨i⟩
    exact IsInvertible.unit.of_iso i.symm
  · exact ((Fib.realization d).fusionCoeff_eq 1 1 1).trans (if_pos (by decide))

/-- The Fibonacci category over the complex numbers with the standard parameters is a
near-group category. -/
theorem isNearGroup_fib_complex : IsNearGroup ℂ (Fib complexDatum) :=
  isNearGroup_fib complexDatum

end Fibonacci

section NonExamples

open FSymbol

/-- **Non-example: two classes that are not invertible.** The category `SU(2)₄` is not a
near-group category: its simple objects of spins `1/2` and `1` are not isomorphic and neither
is invertible. -/
theorem not_isNearGroup_SU2Four : ¬ IsNearGroup ℂ SU2Four.Model :=
  not_isNearGroup_of_realization SU2Four.Model.realization SU2Four.Model.realization_generates
    (s := 1) (t := 2) (by decide) SU2Four.Model.not_isInvertible_obj_one
    SU2Four.Model.not_isInvertible_obj_two

/-- **Non-example: no class that is not invertible.** The category of finite-dimensional
vector spaces, a pointed fusion category, is not a near-group category. -/
theorem not_isNearGroup_fgModuleCat (k : Type u) [Field k] [IsAlgClosed k] :
    ¬ IsNearGroup k (FGModuleCat.{u} k) := by
  rintro ⟨-, X, hX, hXn, -⟩
  obtain ⟨i⟩ := fgModuleCat_simple_iso X
  exact hXn (IsInvertible.unit.of_iso i.symm)

end NonExamples

end NearGroupSanity

end CategoryTheory
