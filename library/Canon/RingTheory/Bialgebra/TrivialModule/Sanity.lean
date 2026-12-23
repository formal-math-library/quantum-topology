import Canon.RingTheory.Bialgebra.TrivialModule
import Mathlib.RepresentationTheory.Basic
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Tests for the trivial module of a bialgebra

An element acts on the trivial module as the scalar that is its counit; the module is a copy of
`k`; the generator of the group of order two acts as the identity. The module is simple, the maps
from it to a module are the invariants of that module, no other character of the bialgebra gives
it, and for a group algebra it is the trivial representation of the group.
-/

noncomputable section

universe u

open CategoryTheory
open Coalgebra (counit)

namespace Bialgebra.TrivialModuleSanity

variable {k H : Type u} [Field k] [Ring H] [Bialgebra k H]

/-- An element acts on the trivial module as the scalar that is its counit. -/
theorem smul_eq_algebraMap_counit (a : H) (c : trivialModule k H) :
    a • c = algebraMap k H (counit (R := k) a) • c := by
  refine congrArg (fun t : k => t * (show k from c)) ?_
  exact (AlgHom.commutes (counitAlgHom k H) (counit a)).symm

/-- The trivial module is a copy of `k`, an element multiplying it by its counit. -/
theorem exists_addEquiv : ∃ e : trivialModule k H ≃+ k,
    ∀ (a : H) (c : trivialModule k H), e (a • c) = counit (R := k) a * e c :=
  ⟨AddEquiv.refl k, fun _ _ => rfl⟩

/-- On the trivial module of the group of order two the generator acts as the identity. -/
theorem generator_smul :
    ∀ c : trivialModule (ZMod 2) (MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2))),
      (MonoidAlgebra.single (Multiplicative.ofAdd 1) 1 :
        MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2))) • c = c := fun c => by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine (smul_eq_algebraMap_counit _ c).trans ?_
  simp [← MonoidAlgebra.one_def]

/-- A scalar acts on a copy of `k` by multiplication, whichever character of `H` it comes from. -/
theorem algebraMap_smul_augmentationModule (χ : H →ₐ[k] k) (r c : k) :
    algebraMap k H r • (show χ.augmentationModule from c) = r * c :=
  congrArg (· * c) (χ.commutes r)

/-- The trivial module is simple. -/
theorem isSimpleModule : IsSimpleModule H (trivialModule k H) := by
  refine isSimpleModule_iff_toSpanSingleton_surjective.2
    ⟨inferInstanceAs (Nontrivial k), fun c hc d => ?_⟩
  refine ⟨algebraMap k H ((show k from d) * (show k from c)⁻¹), ?_⟩
  exact (algebraMap_smul_augmentationModule _ _ _).trans
    (inv_mul_cancel_right₀ (b := (show k from c)) hc (show k from d))

/-- **Invariants**: a map from the trivial module to `M` is given by its value at `1`, which may be
every element of `M` on which `H` acts through the counit. -/
theorem bijective_invariants (M : ModuleCat.{u} H) :
    Function.Injective (fun φ : trivialModule k H ⟶ M => φ.hom (1 : k)) ∧
      Set.range (fun φ : trivialModule k H ⟶ M => φ.hom (1 : k)) =
        {m | ∀ a : H, a • m = algebraMap k H (counit (R := k) a) • m} := by
  have h1 (c : k) : (show trivialModule k H from c) =
      algebraMap k H c • (show trivialModule k H from (1 : k)) :=
    ((algebraMap_smul_augmentationModule _ _ _).trans (mul_one c)).symm
  refine ⟨fun φ ψ h => ModuleCat.hom_ext (LinearMap.ext fun c => ?_), ?_⟩
  · rw [h1 c, map_smul, map_smul]
    exact congrArg _ h
  · ext m
    constructor
    · rintro ⟨φ, rfl⟩ a
      exact (map_smul φ.hom a _).symm.trans
        ((congrArg φ.hom (smul_eq_algebraMap_counit a _)).trans (map_smul φ.hom _ _))
    · intro hm
      have h2 (a : H) (c : k) : algebraMap k H (counit (R := k) a * c) • m =
          a • algebraMap k H c • m := by
        rw [mul_comm, map_mul, mul_smul, ← hm a, ← mul_smul, Algebra.commutes, mul_smul]
      refine ⟨ModuleCat.ofHom (X := trivialModule k H)
        { toFun := fun c => algebraMap k H c • m
          map_add' := fun c d => (congrArg (· • m) (map_add (algebraMap k H) c d)).trans
            (add_smul _ _ _)
          map_smul' := h2 }, ?_⟩
      exact (congrArg (· • m) (map_one (algebraMap k H))).trans (one_smul _ _)

/-- Only the counit gives the trivial module: another character of `H` gives another module. -/
theorem nonempty_iso_iff (χ : H →ₐ[k] k) :
    Nonempty (χ.augmentationModule ≅ trivialModule k H) ↔ χ = counitAlgHom k H := by
  constructor
  · rintro ⟨e⟩
    have h0 : e.hom.hom (1 : k) ≠ (0 : k) := fun h => one_ne_zero (α := k)
      ((ConcreteCategory.bijective_of_isIso e.hom).1 (h.trans (map_zero e.hom.hom).symm))
    refine AlgHom.ext fun a => mul_right_cancel₀ (M₀ := k) h0 ?_
    have h1 : a • (show χ.augmentationModule from (1 : k)) =
        algebraMap k H (χ a) • (show χ.augmentationModule from (1 : k)) :=
      congrArg (· * (1 : k)) (χ.commutes (χ a)).symm
    exact (algebraMap_smul_augmentationModule (counitAlgHom k H) _ _).symm.trans
      ((map_smul e.hom.hom _ _).symm.trans ((congrArg e.hom.hom h1).symm.trans
        (map_smul e.hom.hom _ _)))
  · rintro rfl
    exact ⟨Iso.refl _⟩

/-- For a group algebra it is the trivial representation of the group. -/
theorem nonempty_equiv_trivial (G : Type u) [Group G] :
    Nonempty ((Representation.trivial k G k).asModule ≃ₗ[MonoidAlgebra k G]
      trivialModule k (MonoidAlgebra k G)) := by
  refine ⟨{ (Representation.trivial k G k).asModuleEquiv.toAddEquiv with
    map_smul' := fun a c => ?_ }⟩
  refine ((Representation.trivial k G k).asModuleEquiv_map_smul a c).trans ?_
  have h : (Representation.trivial k G k).asAlgebraHom =
      (Algebra.lmul k k).comp (counitAlgHom k (MonoidAlgebra k G)) :=
    MonoidAlgebra.algHom_ext (fun g => by ext; simp) (Subsingleton.elim _ _)
  exact DFunLike.congr_fun (DFunLike.congr_fun h a) _

end Bialgebra.TrivialModuleSanity

end
