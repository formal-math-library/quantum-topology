/-
Objects of finite length and semisimple objects in categories of modules.
-/
import Canon.TensorCat.Basic
import Canon.Lemmas.TensorCat.ModuleLength
import Canon.Lemmas.TensorCat.ModuleValues
import Canon.Lemmas.TensorCat.SemisimpleModuleCat
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.ModuleCat.Kernels
import Mathlib.Algebra.Category.ModuleCat.Simple

/-!
# Finite length and semisimplicity in the category of modules over a ring

For a ring `R` and the category `ModuleCat R` of all its modules:

* `TensorCat.moduleCat_hasFiniteLength_iff`: the objects of finite length are the modules of
  finite length in Mathlib's sense (`IsFiniteLength`);
* `TensorCat.moduleCat_isSemisimpleObject_iff`: the semisimple objects are the finitely
  generated semisimple modules (`IsSemisimpleModule`);
* over a field, the space of finitely supported sequences is a semisimple module that is not a
  semisimple object, so the category of all vector spaces is not semisimple;
* over the integers, `ℤ` neither has finite length nor is semisimple, and the cyclic group of
  order four has finite length but is not semisimple; so the category of abelian groups is
  not semisimple;
* the category of all vector spaces over a field is not locally finite.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits

universe v u

section Ring

variable {R : Type u} [Ring R]

/-- A module of finite length in Mathlib's sense has finite length as an object of the
category of modules. -/
theorem moduleCat_hasFiniteLength_of_isFiniteLength {M : Type v} [AddCommGroup M] [Module R M]
    (h : IsFiniteLength R M) : HasFiniteLength (ModuleCat.of R M) := by
  induction h with
  | @of_subsingleton M _ _ _ =>
    exact HasFiniteLength.zero _ (ModuleCat.isZero_of_subsingleton _)
  | @of_simple_quotient M _ _ N _ _ ih =>
    have hex : Function.Exact N.subtype N.mkQ := LinearMap.exact_subtype_mkQ N
    exact HasFiniteLength.step (ModuleCat.ofHom N.subtype) (ModuleCat.ofHom N.mkQ)
      (by ext x; exact hex.apply_apply_eq_zero x)
      ((ModuleCat.mono_iff_injective _).2 N.injective_subtype)
      ⟨ModuleCat.isColimitCokernelCofork _ _ hex N.mkQ_surjective⟩ ih inferInstance

/-- An object of finite length of the category of modules is a module of finite length in
Mathlib's sense. -/
theorem moduleCat_isFiniteLength_of_hasFiniteLength {M : ModuleCat.{v} R}
    (h : HasFiniteLength M) : IsFiniteLength R M := by
  induction h with
  | zero X hX =>
    have := ModuleCat.subsingleton_of_isZero hX
    exact IsFiniteLength.of_subsingleton
  | @step X Y Z i p w hi hp hX hZ ih =>
    obtain ⟨hp⟩ := hp
    have hinj : Function.Injective i.hom := (ModuleCat.mono_iff_injective i).1 hi
    let e : Z ≅ ModuleCat.of R (Y ⧸ LinearMap.range i.hom) :=
      IsColimit.coconePointUniqueUpToIso hp (ModuleCat.cokernelIsColimit i)
    have : IsSimpleModule R (Y ⧸ LinearMap.range i.hom) :=
      (simple_iff_isSimpleModule (R := R)).1 (Simple.of_iso e.symm)
    exact IsFiniteLength.of_simple_quotient (N := LinearMap.range i.hom)
      ((LinearEquiv.ofInjective i.hom hinj).isFiniteLength ih)

/-- In the category of modules over a ring, the objects of finite length are the modules
of finite length in Mathlib's sense (finite iterated extensions of simple modules). -/
theorem moduleCat_hasFiniteLength_iff (M : ModuleCat.{v} R) :
    HasFiniteLength M ↔ IsFiniteLength R M :=
  ⟨moduleCat_isFiniteLength_of_hasFiniteLength,
    fun h => moduleCat_hasFiniteLength_of_isFiniteLength h⟩

/-- A semisimple object of the category of modules is a semisimple module. -/
theorem moduleCat_isSemisimpleModule_of_isSemisimpleObject {M : ModuleCat.{v} R}
    (h : IsSemisimpleObject M) : IsSemisimpleModule R M :=
  let ⟨_, _, b, hS, ⟨hb⟩, ⟨e⟩⟩ := h
  (moduleCat_isSemisimpleModule_of_bicone b hS hb e).1

/-- In the category of modules over a ring, the semisimple objects (finite direct sums of simple
objects) are the finitely generated semisimple modules. -/
theorem moduleCat_isSemisimpleObject_iff (M : ModuleCat.{v} R) :
    IsSemisimpleObject M ↔ IsSemisimpleModule R M ∧ Module.Finite R M :=
  ⟨fun ⟨_, _, b, hS, ⟨hb⟩, ⟨e⟩⟩ => moduleCat_isSemisimpleModule_of_bicone b hS hb e,
    fun ⟨_, _⟩ => moduleCat_exists_bicone_simple M⟩

end Ring

section Values

/-- The integers do not have finite length as an object of the category of abelian groups
(modules over `ℤ`): the chain of subgroups `2 ^ n ℤ` never stops. -/
theorem moduleCat_int_not_hasFiniteLength : ¬ HasFiniteLength (ModuleCat.of ℤ ℤ) :=
  fun h => not_isFiniteLength_int (moduleCat_isFiniteLength_of_hasFiniteLength h)

/-- The integers are not a semisimple object of the category of abelian groups. -/
theorem moduleCat_int_not_isSemisimpleObject : ¬ IsSemisimpleObject (ModuleCat.of ℤ ℤ) :=
  fun h => not_isSemisimpleModule_int (moduleCat_isSemisimpleModule_of_isSemisimpleObject h)

/-- The cyclic group of order four has finite length as an object of the category of
abelian groups: its Jordan–Hölder series is `0 ⊂ {0, 2} ⊂ ℤ/4`. -/
theorem moduleCat_zmod_four_hasFiniteLength : HasFiniteLength (ModuleCat.of ℤ (ZMod 4)) :=
  moduleCat_hasFiniteLength_of_isFiniteLength isFiniteLength_zmod_four

/-- The cyclic group of order four is not a semisimple object of the category of abelian
groups, although it has finite length. -/
theorem moduleCat_zmod_four_not_isSemisimpleObject :
    ¬ IsSemisimpleObject (ModuleCat.of ℤ (ZMod 4)) :=
  fun h => not_isSemisimpleModule_zmod_four
    (moduleCat_isSemisimpleModule_of_isSemisimpleObject h)

/-- The category of abelian groups is not semisimple. -/
theorem moduleCat_int_not_isSemisimple : ¬ IsSemisimple (ModuleCat.{0} ℤ) :=
  fun h => moduleCat_int_not_isSemisimpleObject (h.isSemisimpleObject _)

/-- Over a field the space of finitely supported sequences is a semisimple module that is not a
semisimple object of the category of vector spaces: it is a direct sum of infinitely many copies
of the field and of no finite number of them. So that category is not semisimple. -/
theorem moduleCat_finsupp_nat_not_isSemisimpleObject (k : Type u) [Field k] :
    IsSemisimpleModule k (ℕ →₀ k) ∧ ¬ IsSemisimpleObject (ModuleCat.of k (ℕ →₀ k)) ∧
      ¬ IsSemisimple (ModuleCat.{u} k) := by
  have h : ¬ IsSemisimpleObject (ModuleCat.of k (ℕ →₀ k)) := fun h => by
    obtain ⟨-, hfin⟩ := (moduleCat_isSemisimpleObject_iff _).1 h
    rcases Module.finite_finsupp_self_iff.1 hfin with h3 | h3
    · exact not_subsingleton k h3
    · exact not_finite ℕ
  exact ⟨isSemisimpleModule_finsupp_nat k, h, fun hC => h (hC.isSemisimpleObject _)⟩

/-- The category of all vector spaces over a field is not locally finite: the
endomorphisms of a vector space of countably infinite dimension are not finite dimensional. -/
theorem moduleCat_not_isLocallyFinite (k : Type u) [Field k] :
    ¬ IsLocallyFinite k (ModuleCat.{u} k) := by
  intro h
  let V : ModuleCat.{u} k := ModuleCat.of k (ℕ →₀ k)
  have h1 : Module.Finite k (V ⟶ V) := h.finite_hom V V
  exact not_finite_end_finsupp_nat k
    (Module.Finite.equiv (ModuleCat.homLinearEquiv (S := k) (M := V) (N := V)))

end Values

end TensorCat
