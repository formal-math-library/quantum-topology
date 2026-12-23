/-
The one-dimensional weight modules of the unrolled quantum group of `sl(2)` as a monoidal functor
on the integers.
-/
import Canon.QuantumGroup.UnrolledSimple
import Canon.QuantumGroup.UnrolledTensor
import Canon.Lemmas.QuantumGroup.UnrolledSigma
import Mathlib.CategoryTheory.Monoidal.Discrete

/-!
# The monoidal functor `n ↦ ℂ^H_(n r)` on the integers

The unrolled quantum group `U_q^H sl(2)` at `q = exp (π i / r)` has for every integer `n` a
one-dimensional weight module `ℂ^H_(n r)`, on which `E` and `F` act by zero and `H` acts by `n r`.
Weights add under tensor products, so that `ℂ^H_(m r) ⊗ ℂ^H_(n r) ≅ ℂ^H_((m + n) r)` and
`ℂ^H_0` is the unit object: the modules are invertible objects that realise the group `ℤ` in the
category of weight modules.

## Main definitions

* `Published3.UnrolledSl2.oneDimFunctor r`: the functor `n ↦ ℂ^H_(n r)` on the discrete category
  of the integers.
* `Published3.UnrolledSl2.oneDimFunctor.instMonoidal`: its structure of a monoidal functor, with
  the isomorphisms `oneDimTensorIso m n : ℂ^H_(m r) ⊗ ℂ^H_(n r) ≅ ℂ^H_((m + n) r)` and
  `oneDimUnitIso : 𝟙 ≅ ℂ^H_0`.
-/

open CategoryTheory MonoidalCategory QuantumGroup QuantumGroup.UnrolledSl2
open scoped TensorProduct

namespace Published3

universe w v u

/-- A family of objects `σ z` of a monoidal category indexed by an additive monoid, with associative
and unital isomorphisms `σ s ⊗ σ t ≅ σ (s + t)` and `𝟙 ≅ σ 0`, as a monoidal functor on the discrete
monoidal category of the monoid. -/
@[implicit_reducible]
def discreteFunctorMonoidal {C : Type u} [Category.{v} C] [MonoidalCategory C] {Z : Type w}
    [AddMonoid Z] (σ : Z → C) (ε : 𝟙_ C ≅ σ 0) (μ : ∀ s t : Z, σ s ⊗ σ t ≅ σ (s + t))
    (assoc : ∀ s t u : Z, (μ s t).hom ▷ σ u ≫ (μ (s + t) u).hom ≫
        eqToHom (congrArg σ (add_assoc s t u)) =
      (α_ (σ s) (σ t) (σ u)).hom ≫ σ s ◁ (μ t u).hom ≫ (μ s (t + u)).hom)
    (left_unit : ∀ s : Z, (λ_ (σ s)).hom =
      ε.hom ▷ σ s ≫ (μ 0 s).hom ≫ eqToHom (congrArg σ (zero_add s)))
    (right_unit : ∀ s : Z, (ρ_ (σ s)).hom =
      σ s ◁ ε.hom ≫ (μ s 0).hom ≫ eqToHom (congrArg σ (add_zero s))) :
    (Discrete.functor σ).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := ε
      μIso := fun X Y => μ X.as Y.as
      μIso_hom_natural_left := fun {X Y} f X' => by
        obtain rfl : X = Y := Discrete.ext (Discrete.eq_of_hom f)
        rw [Subsingleton.elim f (𝟙 X)]
        simp
      μIso_hom_natural_right := fun {X Y} X' f => by
        obtain rfl : X = Y := Discrete.ext (Discrete.eq_of_hom f)
        rw [Subsingleton.elim f (𝟙 X)]
        simp
      associativity := fun X Y Z => by
        rw [Discrete.functor_map_eq_eqToHom]
        exact assoc X.as Y.as Z.as
      left_unitality := fun X => by
        rw [Discrete.functor_map_eq_eqToHom]
        exact left_unit X.as
      right_unitality := fun X => by
        rw [Discrete.functor_map_eq_eqToHom]
        exact right_unit X.as }

namespace UnrolledSl2

variable {r : ℕ} [NeZero r]

/-- The isomorphism `ℂ^H_(m r) ⊗ ℂ^H_(n r) ≅ ℂ^H_((m + n) r)`, `v ⊗ w ↦ v w`. -/
noncomputable def oneDimTensorIso (m n : ℤ) :
    oneDimModule r m ⊗ oneDimModule r n ≅ oneDimModule r (m + n) :=
  (isWeightModule r).isoMk (Hopf.FDRep.isoOfLinearEquiv
    (WeightModuleB.tensorOneDimEquiv (Fin 1 → ℂ))
    (WeightModuleB.isRepHom_tensorOneDimEquiv _ n _ (by push_cast; ring) _))

/-- The isomorphism `𝟙 ≅ ℂ^H_0` from the unit object, `c ↦ c`. -/
noncomputable def oneDimUnitIso : 𝟙_ (WeightModuleB r) ≅ oneDimModule r 0 :=
  (isWeightModule r).isoMk (Hopf.FDRep.isoOfLinearEquiv
    (LinearEquiv.funUnique (Fin 1) ℂ ℂ).symm (WeightModuleB.isRepHom_funUnique_symm (by simp) _))

/-- The isomorphism `ℂ^H_(m r) ⊗ ℂ^H_(n r) ≅ ℂ^H_((m + n) r)` on a pure tensor. -/
theorem oneDimTensorIso_hom_apply (m n : ℤ) (v w : Fin 1 → ℂ) :
    (oneDimTensorIso (r := r) m n).hom.hom.1 (v ⊗ₜ[ℂ] w) = w 0 • v :=
  WeightModuleB.tensorOneDimEquiv_tmul _ v w

/-- The isomorphism `𝟙 ≅ ℂ^H_0` on a number. -/
theorem oneDimUnitIso_hom_apply (c : ℂ) :
    (oneDimUnitIso (r := r)).hom.hom.1 c = fun _ : Fin 1 => c :=
  rfl

/-- Morphisms `ℂ^H_(a r) ⊗ ℂ^H_(b r) ⟶ ℂ^H_(c r)` that act as `v ⊗ w ↦ v w` are associative, up to
a morphism that acts as the identity map. -/
theorem oneDimModule_assoc {a b c ab bc abc abc' : ℤ}
    (m₁ : oneDimModule r a ⊗ oneDimModule r b ⟶ oneDimModule r ab)
    (m₂ : oneDimModule r ab ⊗ oneDimModule r c ⟶ oneDimModule r abc)
    (e : oneDimModule r abc ⟶ oneDimModule r abc')
    (m₃ : oneDimModule r b ⊗ oneDimModule r c ⟶ oneDimModule r bc)
    (m₄ : oneDimModule r a ⊗ oneDimModule r bc ⟶ oneDimModule r abc')
    (h₁ : ∀ v w : Fin 1 → ℂ, m₁.hom.1 (v ⊗ₜ[ℂ] w) = w 0 • v)
    (h₂ : ∀ v w : Fin 1 → ℂ, m₂.hom.1 (v ⊗ₜ[ℂ] w) = w 0 • v)
    (he : ∀ v : Fin 1 → ℂ, e.hom.1 v = v)
    (h₃ : ∀ v w : Fin 1 → ℂ, m₃.hom.1 (v ⊗ₜ[ℂ] w) = w 0 • v)
    (h₄ : ∀ v w : Fin 1 → ℂ, m₄.hom.1 (v ⊗ₜ[ℂ] w) = w 0 • v) :
    m₁ ▷ oneDimModule r c ≫ m₂ ≫ e =
      (α_ (oneDimModule r a) (oneDimModule r b) (oneDimModule r c)).hom ≫
        oneDimModule r a ◁ m₃ ≫ m₄ := by
  apply ObjectProperty.hom_ext
  apply Hopf.FDRep.hom_ext
  refine TensorProduct.ext_threefold fun x y z => ?_
  rw [WeightModuleB.comp_hom_val, WeightModuleB.comp_hom_val, WeightModuleB.comp_hom_val,
    WeightModuleB.comp_hom_val, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, WeightModuleB.whiskerRight_hom_val, TensorProduct.map_tmul, he,
    WeightModuleB.associator_hom_hom_val, LinearEquiv.coe_coe, TensorProduct.assoc_tmul,
    WeightModuleB.whiskerLeft_hom_val, TensorProduct.map_tmul, h₁, h₃, LinearMap.id_apply,
    LinearMap.id_apply, h₂, h₄, smul_smul]
  rfl

/-- A morphism `ℂ^H_0 ⊗ ℂ^H_(n r) ⟶ ℂ^H_(n r)` that acts as `v ⊗ w ↦ v w` is unital. -/
theorem oneDimModule_left_unit {n z zn : ℤ} (e : 𝟙_ (WeightModuleB r) ⟶ oneDimModule r z)
    (m : oneDimModule r z ⊗ oneDimModule r n ⟶ oneDimModule r zn)
    (l : oneDimModule r zn ⟶ oneDimModule r n)
    (he : ∀ c : ℂ, e.hom.1 c = fun _ : Fin 1 => c)
    (hm : ∀ v w : Fin 1 → ℂ, m.hom.1 (v ⊗ₜ[ℂ] w) = w 0 • v)
    (hl : ∀ v : Fin 1 → ℂ, l.hom.1 v = v) :
    (λ_ (oneDimModule r n)).hom = e ▷ oneDimModule r n ≫ m ≫ l := by
  apply ObjectProperty.hom_ext
  apply Hopf.FDRep.hom_ext
  refine TensorProduct.ext' fun c v => ?_
  rw [WeightModuleB.comp_hom_val, WeightModuleB.comp_hom_val, LinearMap.comp_apply,
    LinearMap.comp_apply, WeightModuleB.whiskerRight_hom_val, TensorProduct.map_tmul, hl, he,
    WeightModuleB.leftUnitor_hom_hom_val, LinearEquiv.coe_coe, TensorProduct.lid_tmul,
    LinearMap.id_apply, hm]
  funext i
  rw [Subsingleton.elim i 0]
  exact mul_comm (G := ℂ) c (v 0)

/-- A morphism `ℂ^H_(n r) ⊗ ℂ^H_0 ⟶ ℂ^H_(n r)` that acts as `v ⊗ w ↦ v w` is unital. -/
theorem oneDimModule_right_unit {n z nz : ℤ} (e : 𝟙_ (WeightModuleB r) ⟶ oneDimModule r z)
    (m : oneDimModule r n ⊗ oneDimModule r z ⟶ oneDimModule r nz)
    (l : oneDimModule r nz ⟶ oneDimModule r n)
    (he : ∀ c : ℂ, e.hom.1 c = fun _ : Fin 1 => c)
    (hm : ∀ v w : Fin 1 → ℂ, m.hom.1 (v ⊗ₜ[ℂ] w) = w 0 • v)
    (hl : ∀ v : Fin 1 → ℂ, l.hom.1 v = v) :
    (ρ_ (oneDimModule r n)).hom = oneDimModule r n ◁ e ≫ m ≫ l := by
  apply ObjectProperty.hom_ext
  apply Hopf.FDRep.hom_ext
  refine TensorProduct.ext' fun v c => ?_
  rw [WeightModuleB.comp_hom_val, WeightModuleB.comp_hom_val, LinearMap.comp_apply,
    LinearMap.comp_apply, WeightModuleB.whiskerLeft_hom_val, TensorProduct.map_tmul, hl, he,
    WeightModuleB.rightUnitor_hom_hom_val, LinearEquiv.coe_coe, TensorProduct.rid_tmul,
    LinearMap.id_apply, hm]

/-- The functor `n ↦ ℂ^H_(n r)` from the discrete category of the integers to the weight modules of
the unrolled quantum group of `sl(2)` at `q = exp (π i / r)`: it sends an integer `n` to the
one-dimensional module on which `E` and `F` act by zero and `H` acts by `n r`.

See more: bcgp-non-semisimple-tqft p.6
See more: costantino-geer-patureau-surgery-non-semisimple p.41
Convention: all multiples `n r` are taken, as in the first source; the second takes the modules with even `n`, on which `K` acts as the identity. -/
noncomputable def oneDimFunctor (r : ℕ) [NeZero r] : Discrete ℤ ⥤ WeightModuleB r :=
  Discrete.functor (oneDimModule r)

/-- The transport between equal modules `ℂ^H_(m r)` and `ℂ^H_(n r)` is the identity map. -/
theorem eqToHom_oneDimModule_apply {m n : ℤ} (h : m = n)
    (h' : oneDimModule r m = oneDimModule r n) (v : Fin 1 → ℂ) : (eqToHom h').hom.1 v = v := by
  subst h
  rfl

/-- The functor `n ↦ ℂ^H_(n r)` is monoidal, for the addition of the integers: the isomorphisms
`ℂ^H_(m r) ⊗ ℂ^H_(n r) ≅ ℂ^H_((m + n) r)` and `𝟙 ≅ ℂ^H_0` are the multiplication of complex numbers
and the identity map of `ℂ`.

See more: costantino-geer-patureau-surgery-non-semisimple p.41
Convention: the source writes these isomorphisms as equalities, for the modules with even `n`. -/
noncomputable instance oneDimFunctor.instMonoidal : (oneDimFunctor r).Monoidal :=
  discreteFunctorMonoidal (oneDimModule r) oneDimUnitIso oneDimTensorIso
    (fun _ _ _ => oneDimModule_assoc _ _ _ _ _ (oneDimTensorIso_hom_apply _ _)
      (oneDimTensorIso_hom_apply _ _) (eqToHom_oneDimModule_apply (by exact add_assoc _ _ _) _)
      (oneDimTensorIso_hom_apply _ _) (oneDimTensorIso_hom_apply _ _))
    (fun _ => oneDimModule_left_unit _ _ _ oneDimUnitIso_hom_apply (oneDimTensorIso_hom_apply _ _)
      (eqToHom_oneDimModule_apply (by exact zero_add _) _))
    (fun _ => oneDimModule_right_unit _ _ _ oneDimUnitIso_hom_apply (oneDimTensorIso_hom_apply _ _)
      (eqToHom_oneDimModule_apply (by exact add_zero _) _))

end UnrolledSl2

end Published3
