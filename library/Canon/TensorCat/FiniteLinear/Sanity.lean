/-
Tests for finite linear categories.
-/
import Canon.CategoryTheory.Linear.FiniteAbelian
import Canon.TensorCat.FiniteLinear
import Canon.TensorCat.LocallyFiniteAbelian.Sanity

/-!
# Tests for finite linear categories

* For an abelian category the notion is the class `TensorCat.IsFiniteAbelian`
  (`iff_isFiniteAbelian`); its third clause is Mathlib's `EnoughProjectives`, and its last
  clause says that a finite set of objects contains a copy of every simple object
  (`iff_enoughProjectives_and_finset`). It is also the class `CategoryTheory.IsFiniteAbelian`
  of the library of definitions (`iff_categoryTheory_isFiniteAbelian`).
* Examples: finite-dimensional vector spaces; finitely generated modules over a
  finite-dimensional algebra; the finite-dimensional representations of a finite group whose
  order is not zero in the field; in characteristic two, those of the group of order two,
  which are not semisimple.
* Non-examples, one for each clause: all vector spaces; the finite-dimensional real vector
  spaces as a linear category over the rational numbers; the finite-dimensional modules over a
  polynomial ring on which the variable acts nilpotently, which have not enough projectives;
  the representations of the group of sequences of signs, which have infinitely many simple
  objects.
* Properties: every object has a projective cover; there is a projective generator, and it
  detects morphisms; every family of pairwise non-isomorphic simple objects is finite.
-/

namespace TensorCat

namespace FiniteLinearSanity

open CategoryTheory CategoryTheory.Limits

universe w v u

section Link

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]

/-- Property. For an abelian category, being finite is the class `TensorCat.IsFiniteAbelian`,
whose first clause says that the category is abelian. -/
theorem iff_isFiniteAbelian : IsFiniteLinear k C ↔ IsFiniteAbelian k C :=
  ⟨fun h =>
    { abelian := ⟨inferInstance, rfl⟩
      finite_hom := h.1.1
      hasFiniteLength := h.1.2
      enoughProjectives := ⟨fun X => by
        obtain ⟨P, p, hP, hp⟩ := h.2.1 X
        exact ⟨⟨P, p⟩⟩⟩
      finite_simples := h.2.2 },
    fun h => ⟨⟨h.finite_hom, h.hasFiniteLength⟩, fun X =>
      haveI := h.enoughProjectives
      ⟨Projective.over X, Projective.π X, inferInstance, inferInstance⟩, h.finite_simples⟩⟩

/-- Link. For a linear abelian category the notion is the class
`CategoryTheory.IsFiniteAbelian` of the library of definitions, in which finite length is
read on the Artinian and Noetherian conditions, projective covers on Mathlib's
`EnoughProjectives`, and the simple objects are listed by a finite set of objects. -/
theorem iff_categoryTheory_isFiniteAbelian :
    IsFiniteLinear k C ↔ CategoryTheory.IsFiniteAbelian k C := by
  classical
  constructor
  · intro h
    have hlf := (LocallyFiniteAbelianSanity.iff_isArtinianObject_and_isNoetherianObject k).1 h.1
    obtain ⟨n, S, -, hS⟩ := h.2.2
    exact
      { finiteDimensional_hom := hlf.1
        isFiniteLengthObject := fun X => ⟨(hlf.2 X).1, (hlf.2 X).2⟩
        enoughProjectives := ((iff_isFiniteAbelian k).1 h).enoughProjectives
        exists_finset_simple := ⟨Finset.univ.image S, fun X hX => by
          obtain ⟨i, hi⟩ := hS X hX
          exact ⟨S i, Finset.mem_image_of_mem S (Finset.mem_univ i), hi⟩⟩ }
  · intro h
    obtain ⟨s, hs⟩ := h.exists_finset_simple
    refine ⟨(LocallyFiniteAbelianSanity.iff_isArtinianObject_and_isNoetherianObject k).2
      ⟨h.finiteDimensional_hom, fun X => ⟨(h.isFiniteLengthObject X).isArtinianObject,
        (h.isFiniteLengthObject X).isNoetherianObject⟩⟩, fun X =>
      haveI := h.enoughProjectives
      ⟨Projective.over X, Projective.π X, inferInstance, inferInstance⟩, ?_⟩
    refine ⟨(s.filter fun Y => Simple Y).card,
      fun i => (((s.filter fun Y => Simple Y).equivFin).symm i : C), fun i => ?_, fun X hX => ?_⟩
    · exact (Finset.mem_filter.1 (((s.filter fun Y => Simple Y).equivFin).symm i).2).2
    · obtain ⟨Y, hY, ⟨e⟩⟩ := hs X hX
      have hYs : Simple Y := Simple.of_iso e.symm
      have hmem : Y ∈ s.filter fun Y => Simple Y := Finset.mem_filter.2 ⟨hY, hYs⟩
      refine ⟨(s.filter fun Y => Simple Y).equivFin ⟨Y, hmem⟩, ⟨e ≪≫ eqToIso ?_⟩⟩
      show Y = (((s.filter fun Y => Simple Y).equivFin).symm
        ((s.filter fun Y => Simple Y).equivFin ⟨Y, hmem⟩) : C)
      rw [Equiv.symm_apply_apply]

end Link

section General

variable (k : Type u) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]

/-- Property. A linear abelian category is finite exactly when it is locally finite, it has
enough projectives in the sense of Mathlib, and some finite set of objects contains an
isomorphic copy of every simple object. -/
theorem iff_enoughProjectives_and_finset :
    IsFiniteLinear k C ↔ IsLocallyFiniteAbelian k C ∧ EnoughProjectives C ∧
      ∃ s : Finset C, ∀ X : C, Simple X → ∃ Y ∈ s, Nonempty (X ≅ Y) := by
  classical
  constructor
  · intro h
    obtain ⟨n, S, -, hS⟩ := h.2.2
    refine ⟨h.1, ((iff_isFiniteAbelian k).1 h).enoughProjectives, Finset.univ.image S,
      fun X hX => ?_⟩
    obtain ⟨i, hi⟩ := hS X hX
    exact ⟨S i, Finset.mem_image_of_mem S (Finset.mem_univ i), hi⟩
  · rintro ⟨hlf, hproj, s, hs⟩
    have := (LocallyFiniteAbelianSanity.iff_isLocallyFinite k).1 hlf
    exact (iff_isFiniteAbelian k).2 ((BasicSanity.isFiniteAbelian_iff_of_isLocallyFinite
      (k := k)).2
      ⟨fun S _ => ⟨Projective.over S, Projective.π S, inferInstance, inferInstance⟩, s, hs⟩)

variable {k}

/-- Property. In a finite linear category every object `X` has a projective cover: an
epimorphism `p : P ⟶ X` from a projective object such that a morphism `q` to `P` is an
epimorphism as soon as `q ≫ p` is one. -/
theorem exists_projectiveCover (h : IsFiniteLinear k C) (X : C) :
    ∃ (P : C) (p : P ⟶ X), Projective P ∧ Epi p ∧
      ∀ (Q : C) (q : Q ⟶ P), Epi (q ≫ p) → Epi q :=
  haveI := (iff_isFiniteAbelian k).1 h
  BasicSanity.exists_projectiveCover_of_isFiniteAbelian (k := k) X

/-- Property. A finite linear category has a projective generator: a projective object `P`
that maps onto every simple object. It detects morphisms: for every non-zero morphism
`f : X ⟶ Y` there is a morphism `g : P ⟶ X` with `g ≫ f ≠ 0`. -/
theorem exists_projective_generator (h : IsFiniteLinear k C) :
    ∃ P : C, Projective P ∧ (∀ S : C, Simple S → ∃ f : P ⟶ S, Epi f) ∧
      ∀ {X Y : C} (f : X ⟶ Y), f ≠ 0 → ∃ g : P ⟶ X, g ≫ f ≠ 0 :=
  haveI := (iff_isFiniteAbelian k).1 h
  BasicSanity.exists_projective_generator_comp_ne_zero (k := k)

/-- Property. In a finite linear category every family of pairwise non-isomorphic simple
objects is finite. -/
theorem finite_of_simple_family (h : IsFiniteLinear k C) (ι : Type u) (L : ι → C)
    (hL : ∀ a, Simple (L a)) (hinj : ∀ a b, Nonempty (L a ≅ L b) → a = b) : Finite ι :=
  haveI := (iff_isFiniteAbelian k).1 h
  BasicSanity.isFiniteAbelian_finite_of_simple_family k C ι L hL hinj

end General

section Examples

variable (k : Type u) [Field k]

/-- Example. The category of finite-dimensional vector spaces over a field is finite: every
object is projective, and the ground field is the only simple object. -/
theorem fgModuleCat : IsFiniteLinear k (FGModuleCat.{u} k) :=
  (iff_isFiniteAbelian k).2 BasicSanity.isFiniteAbelian_fgModuleCat

/-- Example. The finitely generated modules over a finite-dimensional algebra over a field
form a finite linear category. -/
theorem fgModuleCat_algebra (K : Type w) [Field K] (A : Type u) [Ring A] [Algebra K A]
    [Module.Finite K A] [IsNoetherianRing A] : IsFiniteLinear K (FGModuleCat.{u} A) :=
  (iff_isFiniteAbelian K).2 (BasicSanity.isFiniteAbelian_fgModuleCat_algebra K A)

/-- Example (Maschke). The finite-dimensional representations of a finite group whose order
is not zero in the field form a finite linear category. -/
theorem fdRep_of_finite (G : Type u) [Group G] [Finite G] [NeZero (Nat.card G : k)] :
    IsFiniteLinear k (FDRep k G) :=
  haveI := BasicSanity.isFusion_fdRep_of_finite k G
  (iff_isFiniteAbelian k).2 inferInstance

/-- Example. Over a field of characteristic two, the finite-dimensional representations of
the group of order two form a finite linear category that is not semisimple: the regular
representation is projective and maps onto the trivial representation, the only simple
object, but it is not a direct sum of simple objects. -/
theorem fdRep_cyclicTwo [CharP k 2] :
    IsFiniteLinear k (FDRep k (Multiplicative (ZMod 2))) ∧
      ¬ IsSemisimple (FDRep k (Multiplicative (ZMod 2))) :=
  ⟨(iff_isFiniteAbelian k).2 (BasicSanity.isFiniteAbelian_fdRep_cyclicTwo k),
    BasicSanity.not_isSemisimple_fdRep_cyclicTwo k⟩

/-- Non-example. The category of all vector spaces over a field is not finite, although every
vector space is projective and the ground field is the only simple one up to isomorphism:
a space of infinite dimension has no Jordan–Hölder series. -/
theorem not_moduleCat : ¬ IsFiniteLinear k (ModuleCat.{u} k) :=
  fun h => BasicSanity.not_isFiniteAbelian_moduleCat ((iff_isFiniteAbelian k).1 h)

/-- Non-example. The finite-dimensional real vector spaces are not a finite linear category
over the rational numbers, although they have finite length, are projective and have a single
simple object up to isomorphism: the endomorphisms of the line are the real numbers. -/
theorem not_rat_real : ¬ IsFiniteLinear ℚ (FGModuleCat.{0} ℝ) :=
  fun h => LocallyFiniteAbelianSanity.not_rat_real h.1

open scoped Polynomial ModuleCat in
/-- Non-example. Enough projectives do not follow from the other clauses. The modules over
the polynomial ring `k[X]` that are finite dimensional over `k` and on which `X` acts
nilpotently form a locally finite abelian category with a single simple object up to
isomorphism, the line on which `X` acts by zero; but they do not have enough projectives,
since a projective object mapping onto that line would map onto `k[X] / (X ^ n)` for every
`n`, although some power of `X` kills it. So they are not a finite linear category. -/
theorem not_nilpotent :
    (ModuleSub.nilpotent k = fun M : ModuleCat.{u} k[X] =>
        Module.Finite k M ∧ ∃ n : ℕ, ∀ m : M, (Polynomial.X ^ n : k[X]) • m = 0) ∧
      IsLocallyFiniteAbelian k (ModuleSub.nilpotent k).FullSubcategory ∧
      (∃ S : (ModuleSub.nilpotent k).FullSubcategory, Simple S ∧
        ∀ T : (ModuleSub.nilpotent k).FullSubcategory, Simple T → Nonempty (T ≅ S)) ∧
      ¬ IsFiniteLinear k (ModuleSub.nilpotent k).FullSubcategory := by
  obtain ⟨h1, h2, -, h4⟩ := BasicSanity.not_isFiniteAbelian_nilpotent k (ModuleSub.nilpotent k) rfl
  exact ⟨rfl, (LocallyFiniteAbelianSanity.iff_isLocallyFinite k).2 h1, h2,
    fun h => h4 ((iff_isFiniteAbelian k).1 h)⟩

/-- Non-example. Over a field of characteristic other than two, the finite-dimensional
representations of the infinite group `ℕ → ℤˣ` of sequences of signs are locally finite and
all projective, but they are not a finite linear category: the lines on which a sequence acts
by its `n`-th sign are infinitely many pairwise non-isomorphic simple objects. -/
theorem not_fdRep_signs (h2 : ringChar k ≠ 2) :
    IsLocallyFiniteAbelian k (FDRep k (ℕ → ℤˣ)) ∧
      (∀ X : FDRep k (ℕ → ℤˣ), Projective X) ∧ ¬ IsFiniteLinear k (FDRep k (ℕ → ℤˣ)) :=
  ⟨LocallyFiniteAbelianSanity.fdRep k _,
    fun X => haveI := BasicSanity.isSemisimple_fdRep_signs k h2
      BasicSanity.projective_of_isSemisimple X,
    fun h => BasicSanity.not_isFiniteAbelian_fdRep_signs k h2 ((iff_isFiniteAbelian k).1 h)⟩

end Examples

end FiniteLinearSanity

end TensorCat
