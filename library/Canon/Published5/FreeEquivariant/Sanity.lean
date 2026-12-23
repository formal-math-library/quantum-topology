/-
Tests of the canonical tensor functor to the equivariantization of a de-equivariantization.
-/
import Canon.Lemmas.Published5.FreeEquivariantEquivalence
import Canon.Lemmas.Published5.FreeEquivariantMonoidal
import Canon.Published5.FreeEquivariant
import Canon.TensorCat.Gauging.DeEquivariantization

/-!
# Tests of the free modules as equivariant objects

* Without the actions of the group the functor is the free module functor. A morphism of equivariant
  modules from `A ⊗ X` to `M` is the same as a morphism from `X` to the invariants of `M`.
* If the order of the group is invertible, the functor is an equivalence.
* The tensor structure is the only one under which the projection to the tensor product over `A`
  becomes the product of free modules.
* For the representations of `G`, an element `g` takes a function `f` to `x ↦ f (x * g)`, and the
  tensor structure multiplies the functions: `(f ⊗ x) ⊗ (g ⊗ y)` goes to `f g ⊗ (x ⊗ y)`.
* The free modules on the two representations of dimension one of the group with two elements are
  isomorphic as modules, but not as equivariant modules.
-/

noncomputable section

universe v₁ u₁ u

namespace Published5

open CategoryTheory MonoidalCategory TensorCat
open TensorCat.Gauging (centralFunctorOfBraided)
open Functor.LaxMonoidal

attribute [local instance] CentralFunctor.tensorCategory CentralFunctor.tensorProjection

section General

variable {k : Type u} [Field k] {G : Type u} [Group G] [Finite G]
  {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] [IsIdempotentComplete D]
  (Φ : CentralFunctor (Rep.FinDim k G) D)

/-- Without the actions of the group, the functor is the free module functor. -/
theorem freeEquivariant_comp_forget :
    (freeEquivariant Φ).toFunctor ⋙ Equivariant.forget Φ.deEquivAction = Φ.free :=
  rfl

omit [IsIdempotentComplete D] in
/-- A morphism from `A ⊗ X` that commutes with an automorphism of `A` sends `X` to invariants. -/
theorem one_act_invariant {A X M : D} [MonObj A] {r : A ⟶ A} (hr : MonObj.one ≫ r = MonObj.one)
    {φ : A ⊗ X ⟶ M} {v : M ⟶ M} (h : φ ≫ v = r ▷ X ≫ φ) :
    ((λ_ X).inv ≫ MonObj.one ▷ X ≫ φ) ≫ v = (λ_ X).inv ≫ MonObj.one ▷ X ≫ φ := by
  rw [Category.assoc, Category.assoc, h, ← comp_whiskerRight_assoc, hr]

variable {Φ} in
/-- A morphism of equivariant modules from `A ⊗ X` to `M` is the same as a morphism from `X` to the
invariants of the action of the group on `M`. -/
theorem freeEquivariant_hom {X : D} {M : Equivariant Φ.deEquivAction} :
    Set.BijOn (fun φ : (freeEquivariant Φ).obj X ⟶ M =>
      (λ_ X).inv ≫ MonObj.one (X := Φ.regularAlgebra.X) ▷ X ≫ φ.1.hom) Set.univ
      {i : X ⟶ M.obj.X | ∀ g, i ≫ (M.u g).hom.hom = i} := by
  refine ⟨fun φ _ g => ?_, fun φ _ ψ _ h => ?_, fun i hi => ⟨freeLift M i hi, trivial, ?_⟩⟩
  · exact one_act_invariant (IsMonHom.one_hom (regularTranslationAut Φ g).hom)
      (congrArg Mod.Hom.hom (φ.2 g))
  · exact Equivariant.hom_ext (Mod.hom_ext _ _
      ((whiskerLeft_one_act φ.1.isModHom.smul_hom).symm.trans
        ((congrArg (fun i => _ ◁ i ≫ _) h).trans (whiskerLeft_one_act ψ.1.isModHom.smul_hom))))
  · change (λ_ X).inv ≫ _ ▷ X ≫ _ ◁ i ≫ ModObj.smul (M := Φ.regularAlgebra.X) = i
    rw [← whisker_exchange_assoc, ModObj.one_smul_self]
    simp

/-- **The equivariantization of the de-equivariantization of `D` is `D`**: if the order of the group
is invertible, the functor `X ↦ A ⊗ X` to the equivariant modules is an equivalence. -/
theorem isEquivalence_freeEquivariant [Preadditive D] [Linear k D] [MonoidalPreadditive D]
    [MonoidalLinear k D] [(Φ.toFunctor ⋙ Center.forget D).Additive] [NeZero (Nat.card G : k)] :
    (freeEquivariant Φ).toFunctor.IsEquivalence where
  faithful := faithful_freeEquivariant Φ
  full := full_freeEquivariant Φ
  essSurj := essSurj_freeEquivariant Φ

omit [IsIdempotentComplete D] in
/-- The product of two free modules moves the second factor `A` past `X` and multiplies the two
factors `A`. -/
theorem freeProduct_eq (X Y : D) : freeProduct Φ X Y =
    (α_ Φ.regularAlgebra.X X (Φ.regularAlgebra.X ⊗ Y)).hom ≫ Φ.regularAlgebra.X ◁
      ((α_ X Φ.regularAlgebra.X Y).inv ≫ (Φ.regularBraiding X).inv ▷ Y ≫ (α_ _ X Y).hom) ≫
        (α_ _ _ (X ⊗ Y)).inv ≫ MonObj.mul ▷ (X ⊗ Y) := by
  have h {A : D} [MonObj A] (b : X ⊗ A ⟶ A ⊗ X) : (α_ (A ⊗ X) A Y).inv ≫
      ((α_ A X A).hom ≫ A ◁ b ≫ (α_ A A X).inv ≫ MonObj.mul ▷ X) ▷ Y ≫ (α_ A X Y).hom =
      (α_ A X (A ⊗ Y)).hom ≫ A ◁ ((α_ X A Y).inv ≫ b ▷ Y ≫ (α_ A X Y).hom) ≫
        (α_ A A (X ⊗ Y)).inv ≫ MonObj.mul ▷ (X ⊗ Y) := by
    monoidal
  exact h _

/-- The projection to the tensor product over `A`, followed by the tensor isomorphism, moves the
second factor `A` past `X` and multiplies the two factors `A`. -/
theorem μ_freeEquivariant_eq (X Y : D) :
    μ (Mod.forget Φ.regularAlgebra.X) ((freeEquivariant Φ).obj X).obj
      ((freeEquivariant Φ).obj Y).obj ≫ (μ (freeEquivariant Φ).toFunctor X Y).1.hom =
    (α_ Φ.regularAlgebra.X X (Φ.regularAlgebra.X ⊗ Y)).hom ≫ Φ.regularAlgebra.X ◁
      ((α_ X Φ.regularAlgebra.X Y).inv ≫ (Φ.regularBraiding X).inv ▷ Y ≫ (α_ _ X Y).hom) ≫
        (α_ _ _ (X ⊗ Y)).inv ≫ MonObj.mul ▷ (X ⊗ Y) :=
  (μ_freeEquivariant Φ X Y).trans (freeProduct_eq Φ X Y)

/-- The tensor structure is the only one for which the projection becomes the product of the free
modules. -/
theorem eq_monoidal_freeEquivariant_iff (s : (freeEquivariant Φ).toFunctor.Monoidal) :
    s = (freeEquivariant Φ).monoidal ↔ ∀ X Y,
      μ (Mod.forget Φ.regularAlgebra.X) ((freeEquivariant Φ).obj X).obj
        ((freeEquivariant Φ).obj Y).obj ≫ (s.μ X Y).1.hom = freeProduct Φ X Y :=
  ⟨fun hs => hs ▸ μ_freeEquivariant Φ, (existsUnique_freeMonoidal Φ).choose_spec.2 s⟩

end General

section Rep

variable {k : Type u} [Field k] {G : Type u} [Group G] [Finite G]

/-- For the representations of `G`, an element `g` takes a function `f` to `x ↦ f (x * g)`. -/
theorem freeEquivariant_u_apply (X : Rep.FinDim k G) (g : G) (f : G → k) (x : X.obj.V) :
    (((freeEquivariant (centralFunctorOfBraided (𝟭 (Rep.FinDim k G)))).obj
      X).u g).hom.hom.hom.hom (f ⊗ₜ[k] x) = (fun t => f (t * g)) ⊗ₜ[k] x :=
  rfl

/-- For the representations of `G`, the dimension of `A ⊗ X` is the order of the group times the
dimension of `X`. -/
theorem finrank_freeEquivariant (X : Rep.FinDim k G) :
    Module.finrank k ((freeEquivariant
      (centralFunctorOfBraided (𝟭 (Rep.FinDim k G)))).obj X).obj.X.obj.V =
      Nat.card G * Module.finrank k X.obj.V :=
  finrank_regular_tensorObj k G X

/-- For the group with two elements, the dimension of `A ⊗ X` is twice the dimension of `X`. -/
theorem finrank_freeEquivariant_two (X : Rep.FinDim ℚ ℤˣ) :
    Module.finrank ℚ ((freeEquivariant
      (centralFunctorOfBraided (𝟭 (Rep.FinDim ℚ ℤˣ)))).obj X).obj.X.obj.V =
      2 * Module.finrank ℚ X.obj.V := by
  rw [finrank_freeEquivariant, Nat.card_eq_fintype_card, Fintype.card_units_int]

/-- For the representations of `G`, the tensor isomorphism multiplies the functions. -/
theorem μ_freeEquivariant_apply (X Y : Rep.FinDim k G) (f g : G → k) (x : X.obj.V) (y : Y.obj.V) :
    letI Φ := centralFunctorOfBraided (𝟭 (Rep.FinDim k G))
    (μ (Mod.forget Φ.regularAlgebra.X) ((freeEquivariant Φ).obj X).obj
      ((freeEquivariant Φ).obj Y).obj ≫ (μ (freeEquivariant Φ).toFunctor X Y).1.hom).hom.hom
        ((f ⊗ₜ[k] x) ⊗ₜ[k] (g ⊗ₜ[k] y)) = (f * g) ⊗ₜ[k] (x ⊗ₜ[k] y) :=
  congrArg (fun a => a.hom.hom ((f ⊗ₜ[k] x) ⊗ₜ[k] (g ⊗ₜ[k] y)))
    (μ_freeEquivariant (centralFunctorOfBraided (𝟭 (Rep.FinDim k G))) X Y)

/-- For the representations of the group with two elements over the rational numbers, the tensor
isomorphism multiplies the functions. -/
theorem μ_freeEquivariant_two (X Y : Rep.FinDim ℚ ℤˣ) (f g : ℤˣ → ℚ) (x : X.obj.V) (y : Y.obj.V) :
    letI Φ := centralFunctorOfBraided (𝟭 (Rep.FinDim ℚ ℤˣ))
    (μ (Mod.forget Φ.regularAlgebra.X) ((freeEquivariant Φ).obj X).obj
      ((freeEquivariant Φ).obj Y).obj ≫ (μ (freeEquivariant Φ).toFunctor X Y).1.hom).hom.hom
        ((f ⊗ₜ[ℚ] x) ⊗ₜ[ℚ] (g ⊗ₜ[ℚ] y)) = (f * g) ⊗ₜ[ℚ] (x ⊗ₜ[ℚ] y) :=
  μ_freeEquivariant_apply X Y f g x y

/-- The representations of `G` are the equivariant modules over the functions on `G`. -/
instance [NeZero (Nat.card G : k)] :
    (freeEquivariant (centralFunctorOfBraided (𝟭 (Rep.FinDim k G)))).toFunctor.IsEquivalence :=
  haveI : ((centralFunctorOfBraided (𝟭 (Rep.FinDim k G))).toFunctor ⋙ Center.forget _).Additive :=
    ⟨rfl⟩
  isEquivalence_freeEquivariant _

/-- The representation by signs of the group with two elements. -/
def unitSignRep : Rep.FinDim ℚ ℤˣ :=
  ⟨Rep.of (X := ℚ) (((algebraMap ℚ (Module.End ℚ ℚ)).comp (Int.castRingHom ℚ)).toMonoidHom.comp
    (Units.coeHom ℤ)), inferInstanceAs (Module.Finite ℚ ℚ)⟩

/-- The element `-1` acts by the sign. -/
theorem unitSignRep_apply (h : ℤˣ) (c : ℚ) : unitSignRep.obj.ρ h c = ((h : ℤ) : ℚ) * c :=
  rfl

/-- Multiplication of a function on the group with two elements with the function of signs. -/
def signTwist : (ℤˣ → ℚ) →ₗ[ℚ] ℤˣ → ℚ :=
  LinearMap.mulLeft ℚ fun x => ((x : ℤ) : ℚ)

/-- The value of the product at `x`. -/
theorem signTwist_apply (f : ℤˣ → ℚ) (x : ℤˣ) : signTwist f x = ((x : ℤ) : ℚ) * f x :=
  rfl

/-- The square of the function of signs is constant. -/
theorem signTwist_signTwist (f : ℤˣ → ℚ) : signTwist (signTwist f) = f := by
  funext x
  rcases Int.units_eq_one_or x with rfl | rfl <;> simp [signTwist_apply]

/-- Multiplication with the function of signs is linear over the functions. -/
theorem signTwist_mul (a f : ℤˣ → ℚ) : signTwist (a * f) = a * signTwist f :=
  funext fun _ => mul_left_comm _ _ _

/-- On a free module, the signs of the representation can be moved to the functions. -/
theorem signTwist_translate (h : ℤˣ) (f : ℤˣ → ℚ) (c : ℚ) :
    signTwist (fun x => f (h⁻¹ * x)) ⊗ₜ[ℚ] (((h : ℤ) : ℚ) * c) =
      (fun x => signTwist f (h⁻¹ * x)) ⊗ₜ[ℚ] c := by
  rw [← smul_eq_mul, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  congr 1
  funext x
  rcases Int.units_eq_one_or h with rfl | rfl <;> simp [signTwist_apply]

/-- The isomorphism between the free modules on the representation by signs and on the trivial
representation that multiplies the functions with the signs. -/
def unitSignFree : (Rep.FinDim.regularAlgebraMon ℚ ℤˣ).X ⊗ unitSignRep ≅
    (Rep.FinDim.regularAlgebraMon ℚ ℤˣ).X ⊗ 𝟙_ (Rep.FinDim ℚ ℤˣ) where
  hom := (Rep.finiteDimensional ℚ ℤˣ).fullyFaithfulι.preimage
    (Rep.ofHom ⟨LinearMap.rTensor ℚ signTwist,
      fun h => TensorProduct.ext' fun f c => signTwist_translate h f c⟩)
  inv := (Rep.finiteDimensional ℚ ℤˣ).fullyFaithfulι.preimage
    (Rep.ofHom ⟨LinearMap.rTensor ℚ signTwist, fun h => TensorProduct.ext' fun f c => by
      have h1 := signTwist_translate h f (((h : ℤ) : ℚ) * c)
      have h2 : ((h : ℤ) : ℚ) * (((h : ℤ) : ℚ) * c) = c := by
        rcases Int.units_eq_one_or h with rfl | rfl <;> simp
      rw [h2] at h1
      exact h1⟩)
  hom_inv_id := (Rep.finiteDimensional ℚ ℤˣ).fullyFaithfulι.map_injective (Rep.hom_ext
    (Representation.IntertwiningMap.ext (TensorProduct.ext' fun f c =>
      congrArg (· ⊗ₜ[ℚ] c) (signTwist_signTwist f))))
  inv_hom_id := (Rep.finiteDimensional ℚ ℤˣ).fullyFaithfulι.map_injective (Rep.hom_ext
    (Representation.IntertwiningMap.ext (TensorProduct.ext' fun f c =>
      congrArg (· ⊗ₜ[ℚ] c) (signTwist_signTwist f))))

/-- The free modules on the trivial representation and on the representation by signs are isomorphic
as modules, but not as equivariant modules. -/
theorem exists_free_iso_not_equivariant : ∃ X Y : Rep.FinDim ℚ ℤˣ,
    Nonempty ((centralFunctorOfBraided (𝟭 (Rep.FinDim ℚ ℤˣ))).free.obj X ≅
        (centralFunctorOfBraided (𝟭 (Rep.FinDim ℚ ℤˣ))).free.obj Y) ∧
      IsEmpty ((freeEquivariant (centralFunctorOfBraided (𝟭 (Rep.FinDim ℚ ℤˣ)))).obj X ≅
        (freeEquivariant (centralFunctorOfBraided (𝟭 (Rep.FinDim ℚ ℤˣ)))).obj Y) := by
  refine ⟨unitSignRep, 𝟙_ _, ⟨?_⟩, ⟨fun i => ?_⟩⟩
  · exact modIsoMk (M := (freeOver (centralFunctorOfBraided (𝟭 (Rep.FinDim ℚ ℤˣ)))).obj unitSignRep)
      (N := (freeOver (centralFunctorOfBraided (𝟭 (Rep.FinDim ℚ ℤˣ)))).obj (𝟙_ _)) unitSignFree
      ((Rep.finiteDimensional ℚ ℤˣ).fullyFaithfulι.map_injective (Rep.hom_ext
        (Representation.IntertwiningMap.ext (TensorProduct.ext (LinearMap.ext fun a =>
          TensorProduct.ext' fun f c => congrArg (· ⊗ₜ[ℚ] c) (signTwist_mul a f))))))
  · have : NeZero (Nat.card ℤˣ : ℚ) := ⟨by simp [Nat.card_eq_fintype_card]⟩
    let j :=
      (freeEquivariant (centralFunctorOfBraided (𝟭 (Rep.FinDim ℚ ℤˣ)))).toFunctor.preimageIso i
    let l : ℚ →ₗ[ℚ] ℚ := j.hom.hom.hom.toLinearMap
    have h1 : l (unitSignRep.obj.ρ (-1) (1 : ℚ)) = l 1 :=
      LinearMap.congr_fun (j.hom.hom.hom.isIntertwining' (-1)) (1 : ℚ)
    rw [unitSignRep_apply] at h1
    have h2 : l (j.inv.hom.hom (1 : ℚ)) = 1 :=
      congrArg (fun f => f.hom.hom (1 : ℚ)) j.inv_hom_id
    have h3 : l = 0 := LinearMap.ext_ring (by simpa [neg_eq_self] using h1)
    exact one_ne_zero (h2.symm.trans (LinearMap.congr_fun h3 _))

end Rep

end Published5

end
