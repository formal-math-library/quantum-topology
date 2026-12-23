/-
Tests for the disjoint union of vectors of the universal construction.
-/
import Canon.Lemmas.Links2.UniversalConstruction.Union
import Canon.Published2.ExtendedSurface.Monoidal
import Canon.Published2.UniversalConstruction.Union
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic

/-!
# Tests for the disjoint union of vectors

The map is determined by its values at the vectors of states.  On the category of extended surfaces
and bordisms it is injective for the invariants that only depend on the weights.  For vector spaces
the state space of `A` is `A` itself, and the map is the tensor product of vectors.  For the squares
of the invariants of vector spaces it is injective but not surjective.
-/

noncomputable section

namespace Published2.UniversalConstruction.UnionSanity

open CategoryTheory MonoidalCategory
open scoped TensorProduct

universe u

section General

variable {C : Type*} [Category* C] [MonoidalCategory C] {k : Type*} [CommRing k]
  {θ : (𝟙_ C ⟶ 𝟙_ C) → k} {A B : C}

/-- The map is determined by its values at the vectors of states. -/
theorem eq_union {f : Space (closedValue θ A) ⊗[k] Space (closedValue θ B) →ₗ[k]
      Space (closedValue θ (A ⊗ B))}
    (hf : ∀ x x', f (vector (closedValue θ A) x ⊗ₜ vector (closedValue θ B) x') =
      vector (closedValue θ (A ⊗ B)) (sideBySide x x')) : f = union θ A B :=
  TensorProduct.ext (hom_ext fun x => hom_ext fun x' => (hf x x').trans (union_tmul θ x x').symm)

end General

/-! ### Extended surfaces -/

section ExtendedSurface

open AlgebraicTopology BordismB

attribute [local instance] ExtendedSurface.category ExtendedSurface.monoidalCategory

/-- The weights of two closed bordisms add up in the composite. -/
theorem weight_comp (f g : 𝟙_ BordismB.ExtendedSurface ⟶ 𝟙_ BordismB.ExtendedSurface) :
    ExtendedSurface.Hom.weight (f ≫ g) =
      ExtendedSurface.Hom.weight f + ExtendedSurface.Hom.weight g := by
  obtain ⟨f, n⟩ := f
  obtain ⟨W, rfl⟩ := f.exists_rep
  let E := BordismB.ExtendedSurface.empty
  have h : Subsingleton (singularCohomologyB ℝ E.surface.carrier ℝ 1) := by
    have := isEmpty_singularSimplex (X := E.surface.carrier) 1
    unfold singularCohomologyB
    infer_instance
  exact sub_eq_self.2 (ExtendedSurface.gluingDefect_eq_zero_left W n g
    (((Submodule.subsingleton_iff ℝ).2 h).elim _ _))

/-- **Cobordisms.**  Let an invariant of closed bordisms be a power of a number, given by the
weight.  Then the disjoint union of cobordisms gives an injective map from `V(S) ⊗ V(T)` to
`V(S ⊔ T)` for all extended surfaces. -/
theorem injective_union_extendedSurface (κ : ℂˣ) (S T : BordismB.ExtendedSurface) :
    Function.Injective (union (fun f : 𝟙_ BordismB.ExtendedSurface ⟶ 𝟙_ _ =>
      ((κ ^ ExtendedSurface.Hom.weight f : ℂˣ) : ℂ)) S T) :=
  injective_union (fun f g => by rw [weight_comp, zpow_add, Units.val_mul]) S T

end ExtendedSurface

/-! ### Vector spaces -/

/-- **Vector spaces.**  The closed objects are the linear maps of the field to itself, which are
numbers.  The state space of a vector space `A` is `A` itself, the states being the vectors of `A`,
and the disjoint union of two vectors is their tensor product. -/
theorem exists_equiv_moduleCat (k : Type u) [Field k] :
    ∃ e : ∀ A : ModuleCat.{u} k, A ≃ₗ[k] Space (closedValue
        (fun f : 𝟙_ (ModuleCat.{u} k) ⟶ 𝟙_ (ModuleCat.{u} k) => f.hom (1 : k)) A),
      (∀ A x, e A (x.hom (1 : k)) = vector _ x) ∧ ∀ (A B : ModuleCat.{u} k) (a : A) (b : B),
        union _ A B (e A a ⊗ₜ e B b) = e (A ⊗ B) (a ⊗ₜ[k] b) := by
  let θ (f : 𝟙_ (ModuleCat.{u} k) ⟶ 𝟙_ (ModuleCat.{u} k)) : k := f.hom (1 : k)
  let s (A : ModuleCat.{u} k) (a : A) : 𝟙_ (ModuleCat.{u} k) ⟶ A :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton k A a)
  have hs (A : ModuleCat.{u} k) (a : A) (y : A ⟶ 𝟙_ (ModuleCat.{u} k)) :
      closedValue θ A (s A a) y = y.hom a := congrArg y.hom (one_smul k a)
  let f (A : ModuleCat.{u} k) : A →ₗ[k] Space (closedValue θ A) :=
    { toFun := fun a => vector _ (s A a)
      map_add' := fun a b => sub_eq_zero.1 (eq_zero_of_forall_evaluate fun y => by
        rw [map_sub, map_add, evaluate_vector, evaluate_vector, evaluate_vector, hs, hs, hs,
          map_add, sub_self])
      map_smul' := fun r a => sub_eq_zero.1 (eq_zero_of_forall_evaluate fun y => by
        rw [map_sub, RingHom.id_apply, map_smul, evaluate_vector, evaluate_vector, hs, hs, map_smul,
          sub_self]) }
  have hx (A : ModuleCat.{u} k) (x : 𝟙_ (ModuleCat.{u} k) ⟶ A) : f A (x.hom (1 : k)) = vector _ x :=
    congrArg (vector _) (ModuleCat.hom_ext (LinearMap.ext_ring (one_smul k _)))
  have hf (A : ModuleCat.{u} k) : Function.Bijective (f A) := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun a ha =>
      (Module.forall_dual_apply_eq_zero_iff k a).1 fun y => ?_, ?_⟩
    · have h := congrArg (evaluate (closedValue θ A) (ModuleCat.ofHom y)) ha
      rwa [map_zero, show f A a = vector _ (s A a) from rfl, evaluate_vector, hs] at h
    · rw [← LinearMap.range_eq_top, ← Submodule.ker_mkQ (LinearMap.range _), LinearMap.ker_eq_top]
      exact hom_ext fun x => (Submodule.Quotient.mk_eq_zero _).2 ⟨_, hx A x⟩
  refine ⟨fun A => .ofBijective (f A) (hf A), hx, fun A B a b => ?_⟩
  refine (union_tmul θ (s A a) (s B b)).trans (congrArg (vector _) ?_)
  refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
  show ((1 : k) • a) ⊗ₜ[k] ((1 : k) • b) = (1 : k) • (a ⊗ₜ[k] b)
  simp

/-- **Not monoidal.**  If the closed object of a number `r` counts for `r ^ 2`, then the disjoint
union of vectors is injective, but not surjective: the determinant gives a linear form on the state
space of two by two matrices which vanishes at all vectors of two states side by side. -/
theorem not_surjective_union :
    let θ (f : 𝟙_ (ModuleCat.{0} ℚ) ⟶ 𝟙_ (ModuleCat.{0} ℚ)) : ℚ := (f.hom (1 : ℚ)) ^ 2
    (∀ A B, Function.Injective (union θ A B)) ∧
      ¬ Function.Surjective (union θ (.of ℚ (Fin 2 → ℚ)) (.of ℚ (Fin 2 → ℚ))) := by
  intro θ
  refine ⟨injective_union fun f g => ?_, fun hs => ?_⟩
  · have h : (f ≫ g).hom (1 : ℚ) = f.hom (1 : ℚ) * g.hom (1 : ℚ) := by
      refine (congrArg g.hom (mul_one (f.hom (1 : ℚ))).symm).trans ?_
      exact map_smul g.hom (f.hom (1 : ℚ)) (1 : ℚ)
    simp only [θ, h, mul_pow]
  let A : ModuleCat.{0} ℚ := .of ℚ (Fin 2 → ℚ)
  let y (i j : Fin 2) : (Fin 2 → ℚ) ⊗[ℚ] (Fin 2 → ℚ) →ₗ[ℚ] ℚ :=
    (TensorProduct.lid ℚ ℚ).toLinearMap ∘ₗ
      TensorProduct.map (LinearMap.proj i) (LinearMap.proj j)
  let ev (l : (Fin 2 → ℚ) ⊗[ℚ] (Fin 2 → ℚ) →ₗ[ℚ] ℚ) : Space (closedValue θ (A ⊗ A)) →ₗ[ℚ] ℚ :=
    evaluate (closedValue θ (A ⊗ A)) (ModuleCat.ofHom l)
  let D := ev (y 0 0 + y 1 1) - ev (y 0 0 - y 1 1) - ev (y 0 1 + y 1 0) + ev (y 0 1 - y 1 0)
  have hev (l) (x : 𝟙_ (ModuleCat.{0} ℚ) ⟶ A ⊗ A) :
      ev l (vector _ x) = (l (x.hom (1 : ℚ))) ^ 2 := evaluate_vector _ _
  have hD : D ∘ₗ union θ A A = 0 := by
    refine TensorProduct.ext (hom_ext fun x => hom_ext fun x' => ?_)
    have hx : (sideBySide x x').hom (1 : ℚ) = x.hom (1 : ℚ) ⊗ₜ[ℚ] x'.hom (1 : ℚ) := rfl
    show D (union θ A A (vector _ x ⊗ₜ vector _ x')) = 0
    rw [union_tmul]
    simp only [D, LinearMap.add_apply, LinearMap.sub_apply, hev, hx, y]
    simp
    ring
  let x : 𝟙_ (ModuleCat.{0} ℚ) ⟶ A ⊗ A := ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ _
    (Pi.single 0 1 ⊗ₜ[ℚ] Pi.single 0 1 + Pi.single 1 1 ⊗ₜ[ℚ] Pi.single 1 1))
  have hx : x.hom (1 : ℚ) =
    Pi.single 0 1 ⊗ₜ[ℚ] Pi.single 0 1 + Pi.single 1 1 ⊗ₜ[ℚ] Pi.single 1 1 := one_smul ℚ _
  obtain ⟨t, ht⟩ := hs (vector _ x)
  have h : D (vector _ x) = 0 := ht ▸ LinearMap.congr_fun hD t
  simp only [D, LinearMap.add_apply, LinearMap.sub_apply, hev, hx, y] at h
  simp at h

end Published2.UniversalConstruction.UnionSanity

end
