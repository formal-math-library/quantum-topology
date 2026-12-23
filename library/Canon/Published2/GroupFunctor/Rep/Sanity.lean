/-
Tests of the category of the representations of a group functor.
-/
import Canon.Lemmas.Links2.GroupFunctor.Weight
import Canon.Published2.GroupFunctor.Rep
import Mathlib.RepresentationTheory.Rep.Basic

/-!
# Tests: the representations of a group functor

* The general linear group of a module `V` acts on `V` by its automorphisms.
* The multiplicative group has one-dimensional representations of every weight, and between
  different weights there is no morphism but zero.  Over the field with two elements this needs
  points with values in larger algebras.
* The representations of a constant group functor are Mathlib's representations of the group.
* The forgetful functor is faithful, linear and reflects isomorphisms, and it is not full.
-/

namespace Published2.GroupFunctor.RepTest

universe u

open CategoryTheory TensorProduct AlgebraicGeometry

noncomputable section

/-! ### The natural representation of the general linear group -/

/-- The natural representation of the general linear group of `V`. -/
def natural (k : Type u) [CommRing k] (V : Type u) [AddCommGroup V] [Module k V] :
    Rep (Module.generalLinearGroupFunctor k V) := ⟨V, 𝟙 _⟩

/-- An automorphism of `R ⊗ V` acts on the natural representation by itself. -/
theorem natural_act (k : Type u) [CommRing k] (V : Type u) [AddCommGroup V] [Module k V]
    (R : CommAlgCat.{u} k) (g : LinearMap.GeneralLinearGroup R (R ⊗[k] V)) :
    (natural k V).act R g = g.1 := rfl

/-- Every module carries a representation. -/
theorem exists_rep (k : Type u) [CommRing k] (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) (V : Type u)
    [AddCommGroup V] [Module k V] : ∃ W : Rep G, Nonempty (W ≃ₗ[k] V) :=
  ⟨⟨V, representationOfEnd (fun _ => 1) fun φ _ v =>
    congrArg (· ⊗ₜ v) (map_one φ.hom).symm⟩, ⟨LinearEquiv.refl k V⟩⟩

/-! ### Weights of the multiplicative group -/

/-- The one-dimensional representation of weight `n` of the multiplicative group. -/
abbrev weightRep (k : Type u) [CommRing k] (n : ℤ) : Rep (unitsFunctor k) := ⟨k, weight k n⟩

/-- A point `t` acts on the representation of weight `n` as the scalar `t ^ n`. -/
theorem weightRep_act (k : Type u) [CommRing k] (n : ℤ) (R : CommAlgCat.{u} k) (t : Rˣ)
    (x : R ⊗[k] k) : (weightRep k n).act R t x = ((t ^ n : Rˣ) : R) • x := rfl

/-- There is no morphism but zero between representations of different weights. -/
theorem eq_zero_of_weight_ne (k : Type u) [CommRing k] {m n : ℤ} (hmn : m ≠ n)
    (f : weightRep k m ⟶ weightRep k n) : f = 0 :=
  Rep.hom_ext (eq_zero_of_weightHom_comp k hmn f.1 f.2)

/-- The identity of `k` is a morphism from a weight to itself. -/
theorem id_mem (k : Type u) [CommRing k] (n : ℤ) :
    (LinearMap.id : k →ₗ[k] k) ∈ Rep.homSubmodule (weightRep k n) (weightRep k n) :=
  (𝟙 (weightRep k n) : weightRep k n ⟶ weightRep k n).2

/-- The identity of `k` is no morphism from weight `0` to weight `1`. -/
theorem id_notMem (k : Type u) [CommRing k] [Nontrivial k] :
    (LinearMap.id : k →ₗ[k] k) ∉ Rep.homSubmodule (weightRep k 0) (weightRep k 1) := fun h =>
  one_ne_zero (LinearMap.congr_fun (congrArg Rep.Hom.toLinearMap
    (eq_zero_of_weight_ne k Int.zero_ne_one ⟨_, h⟩) : (LinearMap.id : k →ₗ[k] k) = 0) 1)

/-- Over the field with two elements the multiplicative group has no point but `1` with values in
the field, so that only points with values in larger algebras tell weight `0` from weight `1`. -/
theorem subsingleton_units : Subsingleton (ZMod 2)ˣ := inferInstance

/-! ### Constant group functors -/

section Constant

variable (k : Type u) [CommRing k] (Γ : Type u) [Group Γ]

/-- The constant group functor with value `Γ`. -/
abbrev constant : CommAlgCat.{u} k ⥤ GrpCat.{u} := (Functor.const _).obj (GrpCat.of Γ)

variable {k Γ} {V W : Type u} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- A representation of the group `Γ` as a representation of the constant group functor. -/
abbrev ofRepresentation (ρ : Representation k Γ V) : Rep (constant k Γ) := ⟨V,
  representationOfEnd (G := constant k Γ)
    (fun R => (Module.End.baseChangeHom k R V).toMonoidHom.comp ρ) fun {R S} φ (g : Γ) v => by
      change (ρ g).baseChange S (1 ⊗ₜ v) = φ.hom.toLinearMap.rTensor V ((ρ g).baseChange R (1 ⊗ₜ v))
      rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, LinearMap.rTensor_tmul]
      exact congrArg (· ⊗ₜ ρ g v) (map_one φ.hom).symm⟩

theorem ofRepresentation_act (ρ : Representation k Γ V) (R : CommAlgCat.{u} k) (g : Γ) :
    (ofRepresentation ρ).act R g = (ρ g).baseChange R := rfl

/-- The morphisms between representations of `Γ` are the linear maps that commute with `Γ`. -/
theorem mem_homSubmodule_iff (ρ : Representation k Γ V) (σ : Representation k Γ W)
    (f : V →ₗ[k] W) : f ∈ Rep.homSubmodule (ofRepresentation ρ) (ofRepresentation σ) ↔
      ∀ g, σ g ∘ₗ f = f ∘ₗ ρ g := by
  refine ⟨fun h g => LinearMap.ext fun v => ?_, fun h R (g : Γ) => ?_⟩
  · have h' : (σ g).baseChange k ∘ₗ f.baseChange k = f.baseChange k ∘ₗ (ρ g).baseChange k :=
      h (CommAlgCat.of k k) g
    simpa using congrArg (TensorProduct.lid k W) (LinearMap.congr_fun h' (1 ⊗ₜ v))
  · rw [ofRepresentation_act, ofRepresentation_act, ← LinearMap.baseChange_comp,
      ← LinearMap.baseChange_comp, h g]

/-- Every representation of the constant group functor comes from a representation of `Γ`. -/
theorem exists_eq_ofRepresentation (V : Rep (constant k Γ)) :
    ∃ ρ : Representation k Γ V, ofRepresentation ρ = V := by
  let e : k ⊗[k] V ≃ₗ[k] V := TensorProduct.lid k V
  let ρ : Representation k Γ V := (e.conjRingEquiv : Module.End k (k ⊗[k] V) →* Module.End k V).comp
    (V.act (CommAlgCat.of k k))
  refine ⟨ρ, congrArg (fun r => (⟨V, r⟩ : Rep (constant k Γ))) (NatTrans.ext (funext fun R =>
    GrpCat.hom_ext (MonoidHom.ext fun (g : Γ) => Units.ext (hom_ext_one_tmul fun v => ?_))))⟩
  have h : V.act (CommAlgCat.of k k) g (1 ⊗ₜ v) = 1 ⊗ₜ ρ g v :=
    (e.symm_apply_apply _).symm.trans rfl
  have h' := V.act_map (CommAlgCat.ofHom (Algebra.ofId k R)) g v
  rw [h] at h'
  refine Eq.trans ?_ h'.symm
  change (ρ g).baseChange R (1 ⊗ₜ v) = (Algebra.ofId k R).toLinearMap.rTensor V (1 ⊗ₜ ρ g v)
  rw [LinearMap.baseChange_tmul, LinearMap.rTensor_tmul]
  exact congrArg (· ⊗ₜ ρ g v) (map_one (Algebra.ofId k R)).symm

end Constant

/-! ### The forgetful functor -/

section Forget

variable {k : Type u} [CommRing k] {G : CommAlgCat.{u} k ⥤ GrpCat.{u}}

/-- The module of a representation of weight `n` is a line. -/
theorem forget_weight (k : Type u) [CommRing k] (n : ℤ) :
    Nonempty ((Rep.forget (unitsFunctor k)).obj (weightRep k n) ≃ₗ[k] k) :=
  ⟨LinearEquiv.refl k k⟩

/-- The forgetful functor keeps the module and the linear map. -/
theorem forget_map_apply {V W : Rep G} (f : V ⟶ W) (v : V) :
    ((Rep.forget G).map f).hom v = f.1 v := rfl

instance : (Rep.forget G).Faithful where
  map_injective h := Rep.hom_ext (congrArg ModuleCat.Hom.hom h)

instance : (Rep.forget G).Additive where

instance : (Rep.forget G).Linear k where

/-- A morphism of representations whose linear map is bijective is an isomorphism. -/
theorem isIso_of_bijective {V W : Rep G} (f : V ⟶ W) (hf : Function.Bijective f.1) : IsIso f :=
  (Rep.isoOfLinearEquiv (LinearEquiv.ofBijective f.1 hf) f.2).isIso_hom

/-- The forgetful functor is not full: the modules of two weights are equal. -/
theorem not_full [Nontrivial k] : ¬ (Rep.forget (unitsFunctor k)).Full := fun h => by
  obtain ⟨f, hf⟩ := h.map_surjective (X := weightRep k 0) (Y := weightRep k 1)
    (𝟙 (ModuleCat.of k k))
  have h' : f.1 = (LinearMap.id : k →ₗ[k] k) := congrArg ModuleCat.Hom.hom hf
  exact id_notMem k (h' ▸ f.2)

end Forget

end

end Published2.GroupFunctor.RepTest
