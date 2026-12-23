/-
Tests for locally finite abelian categories.
-/
import Canon.CategoryTheory.Abelian.LocallyFinite.JordanHolder
import Canon.TensorCat.Basic.Sanity
import Canon.TensorCat.LocallyFiniteAbelian

/-!
# Tests for locally finite abelian categories

* For an abelian category the notion is the class `TensorCat.IsLocallyFinite`
  (`iff_isLocallyFinite`), and it is the class `CategoryTheory.IsLocallyFiniteAbelian` of the
  library of definitions, which reads finite length on chain conditions
  (`iff_categoryTheory_isLocallyFiniteAbelian`).
* Examples: finite-dimensional vector spaces, finitely generated modules over a
  finite-dimensional algebra, finite-dimensional representations of a group, and, in
  characteristic two, those of the group of order two, which are not semisimple.
* Non-examples: all vector spaces over a field; the finite-dimensional real vector spaces as a
  linear category over the rational numbers, whose objects have finite length; the sequences
  of finite-dimensional vector spaces whose maps are eventually isomorphisms, whose spaces of
  morphisms are finite dimensional.
* Properties: the objects are Artinian and Noetherian, every object has a Jordan–Hölder
  series and all its series have the same length, every object is a direct sum of
  indecomposable objects, and over an algebraically closed field the endomorphisms of a
  simple object are the scalars.
-/

namespace TensorCat

namespace LocallyFiniteAbelianSanity

open CategoryTheory CategoryTheory.Limits

universe w v u

section General

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]

/-- Property. For an abelian category, being locally finite is the class
`TensorCat.IsLocallyFinite`, whose first clause says that the category is abelian. -/
theorem iff_isLocallyFinite : IsLocallyFiniteAbelian k C ↔ IsLocallyFinite k C :=
  ⟨fun h => { abelian := ⟨inferInstance, rfl⟩, finite_hom := h.1, hasFiniteLength := h.2 },
    fun h => ⟨h.finite_hom, h.hasFiniteLength⟩⟩

/-- Property. A linear abelian category is locally finite exactly when its spaces of
morphisms are finite dimensional and each of its objects is Artinian and Noetherian. -/
theorem iff_isArtinianObject_and_isNoetherianObject :
    IsLocallyFiniteAbelian k C ↔ (∀ X Y : C, Module.Finite k (X ⟶ Y)) ∧
      ∀ X : C, IsArtinianObject X ∧ IsNoetherianObject X :=
  (iff_isLocallyFinite k).trans
    (BasicSanity.isLocallyFinite_iff_isArtinianObject_and_isNoetherianObject k)

/-- Link. For a linear abelian category the notion is the class
`CategoryTheory.IsLocallyFiniteAbelian` of the library of definitions: the two ask for
finite-dimensional spaces of morphisms, and finite length is a Jordan–Hölder series in the
first and the Artinian and Noetherian conditions in the second. -/
theorem iff_categoryTheory_isLocallyFiniteAbelian :
    IsLocallyFiniteAbelian k C ↔ CategoryTheory.IsLocallyFiniteAbelian k C :=
  (iff_isArtinianObject_and_isNoetherianObject k).trans
    ⟨fun h =>
      { finiteDimensional_hom := h.1
        isFiniteLengthObject := fun X => ⟨(h.2 X).1, (h.2 X).2⟩ },
      fun h => ⟨h.finiteDimensional_hom, fun X =>
        ⟨(h.isFiniteLengthObject X).isArtinianObject,
          (h.isFiniteLengthObject X).isNoetherianObject⟩⟩⟩

variable {k}

/-- Property. In a locally finite abelian category every object has a Jordan–Hölder series,
and any two series of an object have the same length. -/
theorem existsUnique_length (h : IsLocallyFiniteAbelian k C) (X : C) :
    ∃! n : ℕ, BasicSanity.HasSeries (fun _ : C => (1 : ℕ)) X n :=
  BasicSanity.existsUnique_hasSeries_of_hasFiniteLength _ (fun _ _ _ _ _ => rfl) (h.2 X)

/-- Property. In a locally finite abelian category a monomorphism from an object to itself
is an isomorphism. -/
theorem isIso_of_mono (h : IsLocallyFiniteAbelian k C) {X : C} (f : X ⟶ X) [Mono f] :
    IsIso f :=
  BasicSanity.isIso_of_mono_of_hasFiniteLength (h.2 X) f

/-- Property. In a locally finite abelian category every object is a direct sum of finitely
many indecomposable objects. -/
theorem exists_indecomposable_sum (h : IsLocallyFiniteAbelian k C) (X : C) :
    ∃ (n : ℕ) (S : Fin n → C) (b : Bicone S),
      (∀ i, Indecomposable (S i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt) :=
  BasicSanity.exists_indecomposable_sum_of_hasFiniteLength (h.2 X)

/-- Property (Schur's lemma). Over an algebraically closed field, the endomorphisms of a
simple object of a locally finite abelian category are the scalars. -/
theorem finrank_end_simple [IsAlgClosed k] (h : IsLocallyFiniteAbelian k C) (X : C)
    [Simple X] : Module.finrank k (X ⟶ X) = 1 :=
  haveI := h.1 X X
  finrank_endomorphism_simple_eq_one k X

end General

section Examples

variable (k : Type u) [Field k]

/-- Example. The category of finite-dimensional vector spaces over a field is locally
finite. -/
theorem fgModuleCat : IsLocallyFiniteAbelian k (FGModuleCat.{u} k) :=
  (iff_isLocallyFinite k).2 BasicSanity.isLocallyFinite_fgModuleCat

/-- Example. The finitely generated modules over a finite-dimensional algebra over a field
form a locally finite abelian category. -/
theorem fgModuleCat_algebra (K : Type w) [Field K] (A : Type u) [Ring A] [Algebra K A]
    [Module.Finite K A] [IsNoetherianRing A] : IsLocallyFiniteAbelian K (FGModuleCat.{u} A) :=
  (iff_isLocallyFinite K).2
    (BasicSanity.isFiniteAbelian_fgModuleCat_algebra K A).toIsLocallyFinite

/-- Example. The finite-dimensional representations of a group over a field form a locally
finite abelian category. -/
theorem fdRep (G : Type v) [Group G] : IsLocallyFiniteAbelian k (FDRep k G) :=
  (iff_isLocallyFinite k).2 (BasicSanity.isTensor_fdRep k G).toIsLocallyFinite

/-- Example. Over a field of characteristic two, the finite-dimensional representations of
the group of order two form a locally finite abelian category that is not semisimple: the
objects of a locally finite category have finite length, but need not be direct sums of
simple objects. -/
theorem fdRep_cyclicTwo [CharP k 2] :
    IsLocallyFiniteAbelian k (FDRep k (Multiplicative (ZMod 2))) ∧
      ¬ IsSemisimple (FDRep k (Multiplicative (ZMod 2))) :=
  ⟨(iff_isLocallyFinite k).2 (BasicSanity.isTensor_fdRep k _).toIsLocallyFinite,
    BasicSanity.not_isSemisimple_fdRep_cyclicTwo k⟩

/-- Non-example. The category of all vector spaces over a field is not locally finite: the
endomorphisms of a space of infinite dimension are not finite dimensional, and such a space
has no Jordan–Hölder series. -/
theorem not_moduleCat : ¬ IsLocallyFiniteAbelian k (ModuleCat.{u} k) :=
  fun h => BasicSanity.not_isLocallyFinite_moduleCat ((iff_isLocallyFinite k).1 h)

/-- Non-example. The finite-dimensional real vector spaces are not locally finite as a linear
category over the rational numbers, although each of them has finite length: the
endomorphisms of the line are the real numbers. -/
theorem not_rat_real : ¬ IsLocallyFiniteAbelian ℚ (FGModuleCat.{0} ℝ) :=
  fun h => BasicSanity.not_isLocallyFinite_rat_real ((iff_isLocallyFinite ℚ).1 h)

/-- Non-example. Finite length does not follow from the finiteness of the spaces of
morphisms. The sequences `V₀ ⟶ V₁ ⟶ V₂ ⟶ ⋯` of finite-dimensional vector spaces whose maps are
isomorphisms from some index on form an abelian category with finite-dimensional spaces of
morphisms that is not locally finite: the constant sequence `k ⟶ k ⟶ ⋯` contains the
sequences `0 ⟶ ⋯ ⟶ 0 ⟶ k ⟶ k ⟶ ⋯` as a strictly decreasing chain of subobjects, so it has no
Jordan–Hölder series. -/
theorem not_eventuallyIso :
    (Sequences.eventuallyIso k = fun F : ℕ ⥤ FGModuleCat.{u} k =>
        ∃ N : ℕ, ∀ n, N ≤ n → IsIso (F.map (homOfLE (Nat.le_succ n)))) ∧
      (∀ X Y : (Sequences.eventuallyIso k).FullSubcategory, Module.Finite k (X ⟶ Y)) ∧
      ¬ IsLocallyFiniteAbelian k (Sequences.eventuallyIso k).FullSubcategory :=
  ⟨rfl, Sequences.eventuallyIso_finite_hom, fun h => Sequences.not_isArtinianObject_tail k
    ((BasicSanity.hasFiniteLength_iff_isArtinianObject_and_isNoetherianObject
      (Sequences.tail k 0)).1 (h.2 _)).1⟩

end Examples

end LocallyFiniteAbelianSanity

end TensorCat
