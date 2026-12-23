import Canon.Published2.DeEquivariantization.FreeEquivariant
import Canon.Lemmas.CategoryTheory.DeEquivariantization.RepExample
import Canon.Lemmas.CategoryTheory.DeEquivariantization.Reverse

/-!
# Tests of the equivariant free modules

Forgetting the action of `G` gives the free module functor, and the generating object is invariant.
For the representations of `G` over themselves the action is right translation of functions, and
the functor is fully faithful.
-/

namespace Published2.FreeEquivariantSanity

universe v₁ u₁ u

open CategoryTheory MonoidalCategory TensorCat TensorProduct
open FreeModule DeEquivariantization

attribute [local instance] CentralFunctor.tensorCategory

section General

variable {k : Type u} [Field k] {G : Type u} [Group G] [Finite G]
  {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] [IsIdempotentComplete D]
  (T : CentralFunctor (Rep.FinDim k G) D)

/-- Without the action of `G` the equivariant module on `X` is the free module on `X`. -/
theorem freeEquivariant_obj (X : D) :
    ((freeEquivariant T).obj X).obj = (freeLeft T.regularAlgebra.X).obj X :=
  rfl

/-- The generating object is invariant. -/
theorem freeUnit_u (X : D) (g : G) :
    freeUnit T.regularAlgebra.X X ≫ (((freeEquivariant T).obj X).u g).hom.hom =
      freeUnit T.regularAlgebra.X X :=
  freeUnit_translation T g X

end General

section Self

variable (k : Type u) [Field k] (G : Type u) [Group G] [Finite G]

/-- The category of representations of `G` as a tensor category over itself. -/
noncomputable abbrev self : CentralFunctor (Rep.FinDim k G) (Rep.FinDim k G) :=
  (Rep.FinDim.selfCentral k G).reverse

variable {k G}

/-- For representations the element `g` sends `f ⊗ v` to `f (· g) ⊗ v`. -/
theorem u_apply (V : Rep.FinDim k G) (g : G) (f : G → k) (v : V.obj.V) :
    (((freeEquivariant (self k G)).obj V).u g).hom.hom.hom.hom (f ⊗ₜ[k] v) =
      (fun x => f (x * g)) ⊗ₜ[k] v :=
  rfl

/-- A morphism of representations `φ` goes to `f ⊗ v ↦ f ⊗ φ v`. -/
theorem map_apply {V W : Rep.FinDim k G} (φ : V ⟶ W) (f : G → k) (v : V.obj.V) :
    ((freeEquivariant (self k G)).map φ).1.hom.hom.hom (f ⊗ₜ[k] v) = f ⊗ₜ[k] φ.hom.hom v :=
  rfl

/-- The value at `x` of a function with values in `W`. -/
noncomputable def eval (W : Rep.FinDim k G) (x : G) : (G → k) ⊗[k] W.obj.V →ₗ[k] W.obj.V :=
  (TensorProduct.lid k W.obj.V).toLinearMap ∘ₗ (LinearMap.proj x).rTensor W.obj.V

omit [Finite G] in
theorem eval_tmul (W : Rep.FinDim k G) (x : G) (f : G → k) (w : W.obj.V) :
    eval W x (f ⊗ₜ[k] w) = f x • w :=
  rfl

/-- A function whose values are all equal to `w` is `1 ⊗ w`. -/
theorem eq_one_tmul (W : Rep.FinDim k G) (t : (G → k) ⊗[k] W.obj.V) (w : W.obj.V)
    (h : ∀ x, eval W x t = w) : t = 1 ⊗ₜ[k] w := by
  classical
  have := Fintype.ofFinite G
  have key : ∀ t : (G → k) ⊗[k] W.obj.V,
      ∑ x, (Pi.single x (1 : k) : G → k) ⊗ₜ[k] eval W x t = t := by
    intro t
    induction t with
    | zero => simp
    | tmul f w =>
      simp only [eval_tmul, ← TensorProduct.smul_tmul, ← TensorProduct.sum_tmul]
      congr 1
      ext x
      simp [Finset.sum_apply, Pi.single_apply]
    | add a b ha hb => simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib, ha, hb]
  rw [← key t, ← key (1 ⊗ₜ[k] w)]
  exact Finset.sum_congr rfl fun x _ => by rw [h x, eval_tmul, Pi.one_apply, one_smul]

/-- Different morphisms of representations go to different morphisms. -/
theorem faithful_freeEquivariant : (freeEquivariant (self k G)).Faithful where
  map_injective {V W} φ ψ h := by
    refine ObjectProperty.hom_ext _ (Rep.hom_ext (Representation.IntertwiningMap.ext
      (LinearMap.ext fun v => ?_)))
    have h2 : (1 : G → k) ⊗ₜ[k] φ.hom.hom v = (1 : G → k) ⊗ₜ[k] ψ.hom.hom v :=
      congrArg (fun f => f.1.hom.hom.hom ((1 : G → k) ⊗ₜ[k] v)) h
    simpa [eval_tmul] using congrArg (eval W 1) h2

/-- The group acts on functions by moving the variable. -/
theorem eval_u (W : Rep.FinDim k G) (g x : G) (t : (G → k) ⊗[k] W.obj.V) :
    eval W x ((((freeEquivariant (self k G)).obj W).u g).hom.hom.hom.hom t) = eval W (x * g) t := by
  have h : eval W x ∘ₗ
      ((((freeEquivariant (self k G)).obj W).u g).hom.hom.hom.hom).toLinearMap = eval W (x * g) :=
    TensorProduct.ext' fun f w => rfl
  exact LinearMap.congr_fun h t

/-- Every morphism of equivariant modules between free modules comes from a morphism of
representations. -/
theorem full_freeEquivariant : (freeEquivariant (self k G)).Full where
  map_surjective {V W} φ := by
    have hu : ∀ (g : G) (v : V.obj.V),
        (((freeEquivariant (self k G)).obj W).u g).hom.hom.hom.hom
          (φ.1.hom.hom.hom ((1 : G → k) ⊗ₜ[k] v)) = φ.1.hom.hom.hom ((1 : G → k) ⊗ₜ[k] v) :=
      fun g v => congrArg (fun f => f.hom.hom.hom ((1 : G → k) ⊗ₜ[k] v)) (φ.2 g)
    let ψ : V.obj.V →ₗ[k] W.obj.V :=
      eval W 1 ∘ₗ φ.1.hom.hom.hom.toLinearMap ∘ₗ TensorProduct.mk k (G → k) V.obj.V 1
    have hψ : ∀ v, φ.1.hom.hom.hom ((1 : G → k) ⊗ₜ[k] v) = (1 : G → k) ⊗ₜ[k] ψ v := fun v =>
      eq_one_tmul W _ _ fun x => (congrArg (fun y => eval W y _) (one_mul x)).symm.trans
        ((eval_u W x 1 _).symm.trans (congrArg (eval W 1) (hu x v)))
    have hc : ∀ (g : G) (v : V.obj.V), ψ (V.obj.ρ g v) = W.obj.ρ g (ψ v) := fun g v => by
      have h1 : φ.1.hom.hom.hom ((1 : G → k) ⊗ₜ[k] V.obj.ρ g v) =
          (1 : G → k) ⊗ₜ[k] W.obj.ρ g (ψ v) := by
        have h2 := Rep.hom_comm_apply φ.1.hom.hom g ((1 : G → k) ⊗ₜ[k] v)
        rw [hψ] at h2
        exact h2
      exact (congrArg (eval W 1) h1).trans (one_smul k (W.obj.ρ g (ψ v)))
    refine ⟨ObjectProperty.homMk (Rep.ofHom (ψ.intertwiningMap_of_isIntertwiningMap _ _ hc)),
      Equivariant.hom_ext (((adjunction _).homEquiv V _).injective ?_)⟩
    exact ObjectProperty.hom_ext _ (Rep.hom_ext (Representation.IntertwiningMap.ext
      (LinearMap.ext fun v => (hψ v).symm)))

/-- In the representations of the group of order two, the equivariant module on `V` has twice the
dimension of `V`. -/
theorem finrank_freeEquivariant (V : Rep.FinDim ℚ (Multiplicative (ZMod 2))) :
    Module.finrank ℚ ((freeEquivariant
      (Rep.FinDim.selfCentral ℚ (Multiplicative (ZMod 2))).reverse).obj V).obj.X.obj.V =
        2 * Module.finrank ℚ V.obj.V :=
  (Rep.FinDim.finrank_tensorObj
    (self ℚ (Multiplicative (ZMod 2))).regularAlgebra.X V).trans
      (congrArg (· * _) ((Rep.FinDim.finrank_regularAlgebra ℚ (Multiplicative (ZMod 2))).trans
        (by decide)))

end Self

end Published2.FreeEquivariantSanity
