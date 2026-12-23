/-
Tests for balanced functors and balanced transformations.
-/
import Canon.Lemmas.TensorCat.BalancedTransformations
import Canon.Lemmas.TensorCat.DegenerateMonoidal
import Canon.Lemmas.TensorCat.FiniteModules.VectBalanced
import Canon.Lemmas.TensorCat.RelativeDeligneUnit
import Canon.Lemmas.TensorCat.RigidBilinear
import Canon.Lemmas.TensorCat.TrivialAction
import Canon.Lemmas.TensorCat.Vec
import Canon.TensorCat.Balanced
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Functor.Currying
import Mathlib.CategoryTheory.Products.Associator

namespace TensorCat.BalancedSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

section general

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
variable {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
variable {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L]

/-- A balanced functor is additive in its second variable. -/
theorem map_add_right (B : BalancedFunctor k C M N L) (m : M) {n n' : N} (f g : n ⟶ n') :
    (B.functor.obj m).map (f + g) = (B.functor.obj m).map f + (B.functor.obj m).map g :=
  have := (B.isRightExactBilinear.1 m).1
  (B.functor.obj m).map_add

/-- A balanced functor is additive in its first variable. -/
theorem map_add_left (B : BalancedFunctor k C M N L) {m m' : M} (f g : m ⟶ m') (n : N) :
    (B.functor.map (f + g)).app n = (B.functor.map f).app n + (B.functor.map g).app n :=
  have := (B.isRightExactBilinear.2 n).1
  (B.functor.flip.obj n).map_add

/-- A balanced functor is `k`-linear in its second variable. -/
theorem map_smul_right (B : BalancedFunctor k C M N L) (m : M) {n n' : N} (a : k)
    (f : n ⟶ n') : (B.functor.obj m).map (a • f) = a • (B.functor.obj m).map f :=
  have := (B.isRightExactBilinear.1 m).2.1
  (B.functor.obj m).map_smul a f

/-- A balanced functor is `k`-linear in its first variable. -/
theorem map_smul_left (B : BalancedFunctor k C M N L) {m m' : M} (a : k) (f : m ⟶ m')
    (n : N) : (B.functor.map (a • f)).app n = a • (B.functor.map f).app n :=
  have := (B.isRightExactBilinear.2 n).2.1
  (B.functor.flip.obj n).map_smul a f

/-- The functor `M × C × N → L`, `(m, c, n) ↦ F (m ⊙ᵣ c, n)`, for a functor of two variables
`F`: first act on `M`, then apply `F`. -/
def actFirst (C : Type u) [Category.{v} C] [MonoidalCategory C] [MonoidalRightAction C M]
    (F : M ⥤ N ⥤ L) : (M × C) × N ⥤ L :=
  (Functor.uncurry.obj (MonoidalRightAction.curriedAction C M).flip).prod (𝟭 N) ⋙
    Functor.uncurry.obj F

/-- The functor `M × C × N → L`, `(m, c, n) ↦ F (m, c ⊙ₗ n)`, for a functor of two variables
`F`: first act on `N`, then apply `F`. -/
def actSecond (C : Type u) [Category.{v} C] [MonoidalCategory C] [MonoidalLeftAction C N]
    (F : M ⥤ N ⥤ L) : (M × C) × N ⥤ L :=
  (prod.associativity M C N).functor ⋙
    (𝟭 M).prod (Functor.uncurry.obj (MonoidalLeftAction.curriedAction C N)) ⋙
      Functor.uncurry.obj F

/-- The balancing isomorphisms of a balanced functor `F` are the components of a natural
isomorphism between the two functors `M × C × N → L` obtained from `F` by acting on the
first or on the second variable: this is the balancing as a single natural isomorphism
`F ∘ (⊗ × id) ≅ F ∘ (id × ⊗)`. -/
theorem exists_natIso_balancing (B : BalancedFunctor k C M N L) :
    ∃ e : actFirst C B.functor ≅ actSecond C B.functor,
      ∀ (m : M) (c : C) (n : N), e.hom.app ((m, c), n) = (B.balancing m c n).hom :=
  ⟨NatIso.ofComponents (fun x => B.balancing x.1.1 x.1.2 x.2) (by
    rintro ⟨⟨m, c⟩, n⟩ ⟨⟨m', c'⟩, n'⟩ ⟨⟨f, g⟩, h⟩
    have h1 := B.balancing_naturality f g h
    rw [MonoidalRightAction.actionHom_def, MonoidalLeftAction.actionHom_def] at h1
    change ((B.functor.map (f ⊵ᵣ c ≫ m' ⊴ᵣ g)).app n ≫ (B.functor.obj (m' ⊙ᵣ c')).map h) ≫
        (B.balancing m' c' n').hom =
      (B.balancing m c n).hom ≫ (B.functor.map f).app (c ⊙ₗ n) ≫
        (B.functor.obj m').map (g ⊵ₗ n ≫ c' ⊴ₗ h)
    rw [Category.assoc]
    exact h1), fun _ _ _ => rfl⟩

end general

section abelian

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable {M : Type u} [Category.{v} M] [Abelian M] [Linear k M] [MonoidalRightAction C M]
variable {N : Type u} [Category.{v} N] [Abelian N] [Linear k N] [MonoidalLeftAction C N]
variable {L : Type u} [Category.{v} L] [Abelian L] [Linear k L]

/-- Between abelian categories, which is the setting of the source, a balanced functor is
right exact in its second variable in the classical sense: it sends an epimorphism to an
epimorphism. -/
theorem epi_map_right (B : BalancedFunctor k C M N L) (m : M) {n n' : N} (f : n ⟶ n')
    [Epi f] : Epi ((B.functor.obj m).map f) := by
  have := (B.isRightExactBilinear.1 m).2.2
  infer_instance

/-- Between abelian categories, a balanced functor is right exact in its first variable in
the classical sense: it sends an epimorphism to an epimorphism. -/
theorem epi_map_left (B : BalancedFunctor k C M N L) {m m' : M} (f : m ⟶ m') [Epi f]
    (n : N) : Epi ((B.functor.map f).app n) := by
  have := (B.isRightExactBilinear.2 n).2.2
  exact inferInstanceAs (Epi ((B.functor.flip.obj n).map f))

end abelian

section vect

variable (k : Type w) [Field k]

/-- The tensor product of finite-dimensional vector spaces over `k`, as a balanced functor:
the category of finite-dimensional vector spaces acts on itself on both sides, and the
balancing `(X ⊗ Y) ⊗ Z ≅ X ⊗ (Y ⊗ Z)` is the associator. -/
noncomputable def tensorVect :
    BalancedFunctor k (FGModuleCat.{w} k) (FGModuleCat.{w} k) (FGModuleCat.{w} k)
      (FGModuleCat.{w} k) :=
  BalancedFunctor.ofLeftAction k (FGModuleCat.{w} k) (FGModuleCat.{w} k)
    (isRightExactBilinear_curriedTensor_of_rigid k _ fgModuleCat_nonempty_rigidCategory)

/-- The underlying functor of `tensorVect` is the tensor product. -/
theorem tensorVect_obj_obj (X Y : FGModuleCat.{w} k) :
    ((tensorVect k).functor.obj X).obj Y = X ⊗ Y :=
  rfl

/-- The balancing of `tensorVect` is the associator. -/
theorem tensorVect_balancing (X Y Z : FGModuleCat.{w} k) :
    (tensorVect k).balancing X Y Z = α_ X Y Z :=
  rfl

variable {k}

/-- Two scalar multiples of the identity of the one-dimensional space `k` are equal only if
the scalars are. -/
theorem smul_id_unit_injective {a b : k}
    (h : a • 𝟙 (𝟙_ (FGModuleCat.{w} k)) = b • 𝟙 (𝟙_ (FGModuleCat.{w} k))) : a = b := by
  have h1 := congrArg (fun f : 𝟙_ (FGModuleCat.{w} k) ⟶ 𝟙_ (FGModuleCat.{w} k) =>
    f.hom.hom (1 : k)) h
  change a • (1 : k) = b • (1 : k) at h1
  simpa using h1

/-- If `a • 𝟙 X = 𝟙 X` then the same holds for every object isomorphic to `X`. -/
theorem smul_id_of_iso {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A] {a : k}
    {X Y : A} (i : X ≅ Y) (h : a • 𝟙 X = 𝟙 X) : a • 𝟙 Y = 𝟙 Y := by
  have := congrArg (fun t => i.inv ≫ t ≫ i.hom) h
  simpa only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Iso.inv_hom_id] using this

variable (k)

/-- Among the scalar multiples `a • α` of the associator, only the associator itself is the
balancing of a balanced functor structure on the tensor product of finite-dimensional vector
spaces: the triangle condition fixes the normalisation. -/
theorem smul_associator_balancing_iff (a : k) :
    (∃ (B : BalancedFunctor k (FGModuleCat.{w} k) (FGModuleCat.{w} k) (FGModuleCat.{w} k)
        (FGModuleCat.{w} k)) (e : B.functor ≅ curriedTensor (FGModuleCat.{w} k)),
      ∀ X Y Z : FGModuleCat.{w} k,
        (B.balancing X Y Z).hom ≫ (e.hom.app X).app (Y ⊗ Z) =
          (e.hom.app (X ⊗ Y)).app Z ≫ (a • (α_ X Y Z).hom)) ↔ a = 1 := by
  constructor
  · rintro ⟨B, e, h⟩
    have h1 := h (𝟙_ _) (𝟙_ _) (𝟙_ _)
    have h2 := B.triangle (𝟙_ (FGModuleCat.{w} k)) (𝟙_ (FGModuleCat.{w} k))
    have n1 : (B.functor.obj (𝟙_ _)).map (λ_ (𝟙_ (FGModuleCat.{w} k))).hom ≫
        (e.hom.app (𝟙_ _)).app (𝟙_ _) =
        (e.hom.app (𝟙_ _)).app (𝟙_ _ ⊗ 𝟙_ _) ≫ 𝟙_ _ ◁ (λ_ (𝟙_ (FGModuleCat.{w} k))).hom :=
      (e.hom.app (𝟙_ _)).naturality (λ_ (𝟙_ (FGModuleCat.{w} k))).hom
    have n2 : (B.functor.map (ρ_ (𝟙_ (FGModuleCat.{w} k))).hom).app (𝟙_ _) ≫
        (e.hom.app (𝟙_ _)).app (𝟙_ _) =
        (e.hom.app (𝟙_ _ ⊗ 𝟙_ _)).app (𝟙_ _) ≫ (ρ_ (𝟙_ (FGModuleCat.{w} k))).hom ▷ 𝟙_ _ :=
      congrArg (fun t => t.app (𝟙_ (FGModuleCat.{w} k)))
        (e.hom.naturality (ρ_ (𝟙_ (FGModuleCat.{w} k))).hom)
    have h3 : (e.hom.app (𝟙_ _ ⊗ 𝟙_ _)).app (𝟙_ _) ≫
        (a • (ρ_ (𝟙_ (FGModuleCat.{w} k))).hom ▷ 𝟙_ _) =
        (e.hom.app (𝟙_ _ ⊗ 𝟙_ _)).app (𝟙_ _) ≫ (ρ_ (𝟙_ (FGModuleCat.{w} k))).hom ▷ 𝟙_ _ := by
      rw [← n2]
      change _ = (B.functor.map (ρᵣ[FGModuleCat.{w} k] (𝟙_ (FGModuleCat.{w} k))).hom).app (𝟙_ _) ≫ _
      rw [← h2]
      change _ = ((B.balancing (𝟙_ _) (𝟙_ _) (𝟙_ _)).hom ≫
        (B.functor.obj (𝟙_ _)).map (λ_ (𝟙_ (FGModuleCat.{w} k))).hom) ≫ _
      rw [Category.assoc, n1, reassoc_of% h1, Linear.smul_comp, triangle]
    have h4 : a • (ρ_ (𝟙_ (FGModuleCat.{w} k))).hom ▷ 𝟙_ (FGModuleCat.{w} k) =
        (ρ_ (𝟙_ (FGModuleCat.{w} k))).hom ▷ 𝟙_ (FGModuleCat.{w} k) := by
      have : IsIso ((e.hom.app (𝟙_ (FGModuleCat.{w} k) ⊗ 𝟙_ _)).app (𝟙_ _)) := inferInstance
      exact (cancel_epi _).1 h3
    have h5 : a • 𝟙 ((𝟙_ (FGModuleCat.{w} k) ⊗ 𝟙_ (FGModuleCat.{w} k)) ⊗
        𝟙_ (FGModuleCat.{w} k)) = 𝟙 _ := by
      have := congrArg
        (fun t => t ≫ (ρ_ (𝟙_ (FGModuleCat.{w} k))).inv ▷ 𝟙_ (FGModuleCat.{w} k)) h4
      simp only [Linear.smul_comp, hom_inv_whiskerRight] at this
      exact this
    have h6 : a • 𝟙 (𝟙_ (FGModuleCat.{w} k)) = (1 : k) • 𝟙 (𝟙_ (FGModuleCat.{w} k)) := by
      rw [one_smul]
      exact smul_id_of_iso (ρ_ _ ≪≫ ρ_ _) h5
    exact smul_id_unit_injective h6
  · rintro rfl
    refine ⟨tensorVect k, Iso.refl _, fun X Y Z => ?_⟩
    change (α_ X Y Z).hom ≫ 𝟙 _ = 𝟙 _ ≫ ((1 : k) • (α_ X Y Z).hom)
    simp

end vect

section unitLaw

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable [Preadditive C] [Linear k C]
variable {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
variable {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L]

/-- The action of a linear monoidal category `C` on a left module category `N`, as a functor
of two variables `C × N → N`, has a `C`-balanced structure whose balancing
`(c ⊗ c') ⊙ₗ n ≅ c ⊙ₗ (c' ⊙ₗ n)` is the associator of the action; here `C` acts on itself
from the right by its tensor product. -/
theorem exists_balancing_curriedAction
    (h : IsRightExactBilinear k (MonoidalLeftAction.curriedAction C N)) :
    ∃ (B : BalancedFunctor k C C N N)
      (e : B.functor ≅ MonoidalLeftAction.curriedAction C N),
      ∀ (c c' : C) (n : N),
        (B.balancing c c' n).hom ≫ (e.hom.app c).app (c' ⊙ₗ n) =
          (e.hom.app (c ⊗ c')).app n ≫ (αₗ c c' n).hom :=
  ⟨BalancedFunctor.ofLeftAction k C N h, Iso.refl _, fun _ _ _ =>
    (Category.comp_id _).trans (Category.id_comp _).symm⟩

/-- Every `C`-balanced functor `F` out of `C × N` is the action `C × N → N` followed by its
restriction `F (𝟙_ C, -)` to the unit object, by a natural isomorphism that carries the
associator of the action to the balancing of `F`. -/
theorem exists_iso_curriedAction_comp (F : BalancedFunctor k C C N L) :
    ∃ e : MonoidalLeftAction.curriedAction C N ⋙
        (Functor.whiskeringRight N N L).obj (F.functor.obj (𝟙_ C)) ≅ F.functor,
      ∀ (c c' : C) (n : N),
        (F.functor.obj (𝟙_ C)).map (αₗ c c' n).hom ≫ (e.hom.app c).app (c' ⊙ₗ n) =
          (e.hom.app (c ⊗ c')).app n ≫ (F.balancing c c' n).hom :=
  ⟨NatIso.ofComponents (fun c => NatIso.ofComponents
      (fun n => LeftActionUnit.unitIso F.functor F.balancing c n)
      (fun {n n'} f => LeftActionUnit.unitIso_naturality_right F.balancing_naturality c f))
      (fun {c c'} g => by
        ext n
        exact LeftActionUnit.unitIso_naturality_left F.balancing_naturality g n),
    fun c c' n => LeftActionUnit.unitIso_comm F.balancing_naturality F.pentagon c c' n⟩

/-- A balanced transformation between balanced functors out of `C × N` is determined by its
components at the unit object of `C`. -/
theorem hom_ext_of_unit {F F' : BalancedFunctor k C C N L} (θ θ' : BalancedFunctor.Hom F F')
    (h : θ.natTrans.app (𝟙_ C) = θ'.natTrans.app (𝟙_ C)) : θ = θ' := by
  apply BalancedFunctor.Hom.ext
  ext c n
  have h1 := θ.comm (𝟙_ C) c n
  have h2 := θ'.comm (𝟙_ C) c n
  rw [h] at h1
  have h3 : (θ.natTrans.app (𝟙_ C ⊗ c)).app n = (θ'.natTrans.app (𝟙_ C ⊗ c)).app n :=
    (cancel_mono (F'.balancing (𝟙_ C) c n).hom).1 (h1.symm.trans h2)
  have n1 := congrArg (fun t => t.app n) (θ.natTrans.naturality (λ_ c).inv)
  have n2 := congrArg (fun t => t.app n) (θ'.natTrans.naturality (λ_ c).inv)
  simp only [NatTrans.comp_app] at n1 n2
  have i1 : IsIso ((F'.functor.map (λ_ c).inv).app n) := inferInstance
  rw [← cancel_mono ((F'.functor.map (λ_ c).inv).app n), ← n1, ← n2, h3]

/-- The balanced transformations between two functors on `N` composed with the action
`C × N → N` are exactly the whiskerings of the natural transformations between these
functors. -/
theorem postcompFunctor_map_bijective
    (h : IsRightExactBilinear k (MonoidalLeftAction.curriedAction C N))
    (G G' : (rightExactLinear k N L).FullSubcategory) :
    Function.Bijective (fun θ : G ⟶ G' =>
      (((BalancedFunctor.ofLeftAction k C N h).postcompFunctor L).map θ :
        BalancedFunctor.Hom _ _)) :=
  ⟨fun _ _ e => ((BalancedFunctor.ofLeftAction k C N h).postcompFunctor L).map_injective e,
    fun η => ((BalancedFunctor.ofLeftAction k C N h).postcompFunctor L).map_surjective η⟩

end unitLaw

section representations

/-- The tensor product of the finite-dimensional representations of a monoid `G` over a
field is a balanced functor for the action of these representations on themselves from both
sides, with the associator as balancing. -/
theorem exists_balancing_curriedTensor_fdRep (K : Type u) [Field K] (G : Type u) [Monoid G] :
    ∃ (B : BalancedFunctor K (FDRep K G) (FDRep K G) (FDRep K G) (FDRep K G))
      (e : B.functor ≅ curriedTensor (FDRep K G)),
      ∀ X Y Z : FDRep K G,
        (B.balancing X Y Z).hom ≫ (e.hom.app X).app (Y ⊗ Z) =
          (e.hom.app (X ⊗ Y)).app Z ≫ (α_ X Y Z).hom :=
  ⟨BalancedFunctor.ofLeftAction K (FDRep K G) (FDRep K G)
      (isRightExactBilinear_curriedTensor_fdRep K G), Iso.refl _, fun _ _ _ =>
    (Category.comp_id _).trans (Category.id_comp _).symm⟩

variable (K : Type u) [Field K]

/-- The action of the element `0` of the multiplicative monoid `{0, 1}` on a representation,
as an endomorphism of the representation. -/
def zeroAct (X : FDRep K (ZMod 2)) : X ⟶ X where
  hom := Action.ρ X 0
  comm g := by
    have h : (g * 0 : ZMod 2) = 0 * g := mul_comm g 0
    have h1 : Action.ρ X (0 * g) = Action.ρ X (g * 0) := by rw [h]
    rw [map_mul, map_mul] at h1
    exact h1

/-- The action of `0` commutes with every morphism of representations. -/
theorem zeroAct_naturality {X Y : FDRep K (ZMod 2)} (f : X ⟶ Y) :
    f ≫ zeroAct K Y = zeroAct K X ≫ f := by
  apply Action.Hom.ext
  exact (f.comm 0).symm

/-- Letting `0` act on the first factor, as a natural endomorphism of the tensor product of
the representations of the monoid `{0, 1}`. -/
def zeroActTensor : curriedTensor (FDRep K (ZMod 2)) ⟶ curriedTensor (FDRep K (ZMod 2)) where
  app X := (curriedTensor (FDRep K (ZMod 2))).map (zeroAct K X)
  naturality X Y f := by
    rw [← Functor.map_comp, ← Functor.map_comp, zeroAct_naturality]

/-- On the trivial representation `0` acts by the identity. -/
theorem zeroAct_unit : zeroAct K (𝟙_ (FDRep K (ZMod 2))) = 𝟙 _ := by
  apply Action.Hom.ext
  exact Action.tensorUnit_ρ

/-- On the product of the trivial representation with the line on which `0` acts by zero,
`0` acts by zero. -/
theorem zeroAct_unit_tensor_zeroActionLine :
    zeroAct K (𝟙_ (FDRep K (ZMod 2)) ⊗ zeroActionLine K) = 0 := by
  apply Action.Hom.ext
  change Action.ρ (𝟙_ (FDRep K (ZMod 2)) ⊗ zeroActionLine K) 0 = 0
  rw [Action.tensor_ρ, zeroActionLine_ρ_zero, MonoidalPreadditive.tensor_zero]

/-- Balancing is a condition on transformations: on the representations of the monoid
`{0, 1}`, the tensor product with its associator is a balanced functor, and letting `0` act
on the first factor is a natural endomorphism of the underlying functor that no balanced
transformation has as its underlying transformation. -/
theorem exists_natTrans_forall_hom_natTrans_ne :
    ∃ (B : BalancedFunctor K (FDRep K (ZMod 2)) (FDRep K (ZMod 2)) (FDRep K (ZMod 2))
        (FDRep K (ZMod 2))) (η : B.functor ⟶ B.functor),
      ∀ θ : BalancedFunctor.Hom B B, θ.natTrans ≠ η := by
  refine ⟨BalancedFunctor.ofLeftAction K (FDRep K (ZMod 2)) (FDRep K (ZMod 2))
    (isRightExactBilinear_curriedTensor_fdRep K (ZMod 2)), zeroActTensor K, fun θ hθ => ?_⟩
  have h := θ.comm (𝟙_ (FDRep K (ZMod 2))) (zeroActionLine K) (𝟙_ (FDRep K (ZMod 2)))
  rw [hθ] at h
  change (α_ (𝟙_ (FDRep K (ZMod 2))) (zeroActionLine K) (𝟙_ (FDRep K (ZMod 2)))).hom ≫
      zeroAct K (𝟙_ (FDRep K (ZMod 2))) ▷ (zeroActionLine K ⊗ 𝟙_ (FDRep K (ZMod 2))) =
    zeroAct K (𝟙_ (FDRep K (ZMod 2)) ⊗ zeroActionLine K) ▷ 𝟙_ (FDRep K (ZMod 2)) ≫
      (α_ (𝟙_ (FDRep K (ZMod 2))) (zeroActionLine K) (𝟙_ (FDRep K (ZMod 2)))).hom at h
  rw [zeroAct_unit, zeroAct_unit_tensor_zeroActionLine, id_whiskerRight, Category.comp_id,
    MonoidalPreadditive.zero_whiskerRight, zero_comp] at h
  have h1 : 𝟙 ((𝟙_ (FDRep K (ZMod 2)) ⊗ zeroActionLine K) ⊗ 𝟙_ (FDRep K (ZMod 2))) = 0 := by
    rw [← Iso.hom_inv_id (α_ (𝟙_ (FDRep K (ZMod 2))) (zeroActionLine K)
      (𝟙_ (FDRep K (ZMod 2)))), h, zero_comp]
  apply zeroActionLine_id_ne_zero K
  have e : (𝟙_ (FDRep K (ZMod 2)) ⊗ zeroActionLine K) ⊗ 𝟙_ (FDRep K (ZMod 2)) ≅
      zeroActionLine K := ρ_ _ ≪≫ λ_ _
  have := congrArg (fun t => e.inv ≫ t ≫ e.hom) h1
  simpa only [Category.id_comp, Iso.inv_hom_id, zero_comp, comp_zero] using this

/-- A balanced transformation that is not the identity: on the representations of the group
`{1, -1}` over a field with `2 ≠ 0`, letting `-1` act on both factors is a balanced automorphism
of the tensor product, whose balancing is the associator; its square is the identity. -/
theorem exists_hom_ne_id_comp_self (h2 : (2 : K) ≠ 0) :
    ∃ (B : BalancedFunctor K (FDRep K ℤˣ) (FDRep K ℤˣ) (FDRep K ℤˣ) (FDRep K ℤˣ))
      (e : B.functor ≅ curriedTensor (FDRep K ℤˣ)) (η : B ⟶ B),
      (∀ X Y Z : FDRep K ℤˣ, (B.balancing X Y Z).hom ≫ (e.hom.app X).app (Y ⊗ Z) =
        (e.hom.app (X ⊗ Y)).app Z ≫ (α_ X Y Z).hom) ∧
      (∀ X Y : FDRep K ℤˣ, ((e.inv.app X).app Y ≫ (η.natTrans.app X).app Y ≫
        (e.hom.app X).app Y).hom = Action.ρ X (-1) ⊗ₘ Action.ρ Y (-1)) ∧
      η ≠ 𝟙 B ∧ η ≫ η = 𝟙 B := by
  obtain ⟨η, hη, h⟩ := BalancedFunctor.exists_hom_fdRep_intUnits K h2
  refine ⟨_, Iso.refl _, η, fun _ _ _ => (Category.comp_id _).trans (Category.id_comp _).symm,
    fun X Y => ?_, h⟩
  exact congrArg Action.Hom.hom
    ((Category.id_comp _).trans ((Category.comp_id _).trans (hη X Y)))

end representations

section vectTransformations

variable {k : Type w} [Field k]
variable {M : Type (w + 1)} [Category.{w} M] [Preadditive M] [Linear k M]
  [MonoidalRightAction (FGModuleCat.{w} k) M]
variable {N : Type (w + 1)} [Category.{w} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction (FGModuleCat.{w} k) N]
variable {L : Type (w + 1)} [Category.{w} L] [Preadditive L] [Linear k L]

/-- Over the category of finite-dimensional vector spaces, balancing is no condition on
transformations: every natural transformation between the underlying functors of two
balanced functors is a balanced transformation. -/
theorem exists_hom_natTrans_eq_of_vect
    (hM : IsRightExactBilinear k (MonoidalRightAction.curriedAction (FGModuleCat.{w} k) M))
    (F G : BalancedFunctor k (FGModuleCat.{w} k) M N L) (η : F.functor ⟶ G.functor) :
    ∃ θ : BalancedFunctor.Hom F G, θ.natTrans = η :=
  ⟨⟨η, fun m c n => FiniteModules.balancing_comm_of_natTrans hM F G η m c n⟩, rfl⟩

/-- Over the category of finite-dimensional vector spaces, a balancing is no extra datum
either: when the vector spaces act on `M` and on `N` by functors that are right exact and
linear in each variable, every functor `M × N → L` that is right exact and linear in each
variable is the underlying functor of exactly one balanced functor. So the balanced functors
over vector spaces are the right exact bilinear functors, the functors of the Deligne tensor
product. -/
theorem existsUnique_functor_eq_of_vect
    (hM : IsRightExactBilinear k (MonoidalRightAction.curriedAction (FGModuleCat.{w} k) M))
    (hN : IsRightExactBilinear k (MonoidalLeftAction.curriedAction (FGModuleCat.{w} k) N))
    (T : M ⥤ N ⥤ L) (hT : IsRightExactBilinear k T) :
    ∃! B : BalancedFunctor k (FGModuleCat.{w} k) M N L, B.functor = T :=
  ⟨FiniteModules.vectBalancedFunctor hM hN hT, rfl, fun _ hB =>
    FiniteModules.eq_of_functor_eq_vect hM _ _ hB⟩

end vectTransformations

section transformations

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
variable {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
variable {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L]

/-- The identity transformation of a balanced functor is balanced. -/
theorem id_natTrans (B : BalancedFunctor k C M N L) :
    BalancedFunctor.Hom.natTrans (𝟙 B) = 𝟙 B.functor :=
  rfl

/-- The composite of two balanced transformations is balanced. -/
theorem comp_natTrans {B B' B'' : BalancedFunctor k C M N L} (η : B ⟶ B') (θ : B' ⟶ B'') :
    BalancedFunctor.Hom.natTrans (η ≫ θ) =
      BalancedFunctor.Hom.natTrans η ≫ BalancedFunctor.Hom.natTrans θ :=
  rfl

/-- A balanced transformation is an isomorphism of balanced functors exactly when its
underlying natural transformation is an isomorphism: the inverse of a balanced natural
isomorphism is balanced. -/
theorem isIso_iff_isIso_natTrans {B B' : BalancedFunctor k C M N L} (η : B ⟶ B') :
    IsIso η ↔ IsIso (BalancedFunctor.Hom.natTrans η) := by
  constructor
  · intro h
    exact ⟨⟨BalancedFunctor.Hom.natTrans (inv η),
      congrArg BalancedFunctor.Hom.natTrans (IsIso.hom_inv_id η),
      congrArg BalancedFunctor.Hom.natTrans (IsIso.inv_hom_id η)⟩⟩
  · intro h
    have e : (BalancedFunctor.isoMk (asIso (BalancedFunctor.Hom.natTrans η)) η.comm).hom = η :=
      BalancedFunctor.Hom.ext rfl
    rw [← e]
    infer_instance

end transformations

section trivialAction

variable {k : Type w} [Field k] {G : Type u} [Monoid G]
variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
variable {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N]
variable {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L]

/-- Multiplication by an invertible scalar, as an automorphism of an object of a linear
category. -/
def smulIso (a : kˣ) (X : L) : X ≅ X where
  hom := (a : k) • 𝟙 X
  inv := ((a⁻¹ : kˣ) : k) • 𝟙 X
  hom_inv_id := by
    rw [Linear.smul_comp, Linear.comp_smul, smul_smul, Category.id_comp, ← Units.val_mul,
      mul_inv_cancel, Units.val_one, one_smul]
  inv_hom_id := by
    rw [Linear.smul_comp, Linear.comp_smul, smul_smul, Category.id_comp, ← Units.val_mul,
      inv_mul_cancel, Units.val_one, one_smul]

attribute [local instance] trivialLeftAction trivialRightAction

/-- When a monoidal category acts trivially on both module categories, the balancing at a
tensor product is the composite of the two balancings, and the balancing at the unit object
is the identity: the pentagon and the triangle in their simplest case. -/
theorem balancing_tensor_of_trivial {C : Type u} [Category.{v} C] [MonoidalCategory C]
    (B : BalancedFunctor k C M N L) (m : M) (c c' : C) (n : N) :
    (B.balancing m (c ⊗ c') n).hom = (B.balancing m c' n).hom ≫ (B.balancing m c n).hom ∧
      (B.balancing m (𝟙_ C) n).hom = 𝟙 ((B.functor.obj m).obj n) := by
  have e1 : (B.functor.map (αᵣ m c c').hom).app n = 𝟙 ((B.functor.obj m).obj n) := by
    change (B.functor.map (𝟙 m)).app n = 𝟙 ((B.functor.obj m).obj n)
    rw [CategoryTheory.Functor.map_id]
    rfl
  have e2 : (B.functor.obj m).map (αₗ c c' n).hom = 𝟙 ((B.functor.obj m).obj n) :=
    (B.functor.obj m).map_id n
  have e3 : (B.functor.obj m).map (λₗ[C] n).hom = 𝟙 ((B.functor.obj m).obj n) :=
    (B.functor.obj m).map_id n
  have e4 : (B.functor.map (ρᵣ[C] m).hom).app n = 𝟙 ((B.functor.obj m).obj n) := by
    change (B.functor.map (𝟙 m)).app n = 𝟙 ((B.functor.obj m).obj n)
    rw [CategoryTheory.Functor.map_id]
    rfl
  constructor
  · have h := B.pentagon m c c' n
    rw [e1, e2] at h
    exact ((Category.comp_id _).symm.trans h.symm).trans (Category.id_comp _)
  · have h := B.triangle m n
    rw [e3, e4] at h
    exact (Category.comp_id _).symm.trans h

/-- A functor of two variables with a character `χ` of a monoid `G`, as a balanced functor
for the discrete monoidal category of `G` acting trivially on both sides: the balancing at
`g` is multiplication by `χ g`. -/
def scalarBalanced (F : M ⥤ N ⥤ L) (hF : IsRightExactBilinear k F) (χ : G →* kˣ) :
    BalancedFunctor k (DiscreteIn G) M N L where
  functor := F
  isRightExactBilinear := hF
  balancing m g n := smulIso (χ g.as) ((F.obj m).obj n)
  balancing_naturality {m m' c c' n n'} f g h := by
    obtain rfl := DiscreteIn.eq_of_hom g
    change (F.map f).app n ≫ (F.obj m').map h ≫ ((χ c.as : k) • 𝟙 ((F.obj m').obj n')) =
      ((χ c.as : k) • 𝟙 ((F.obj m).obj n)) ≫ (F.map f).app n ≫ (F.obj m').map h
    rw [Linear.comp_smul, Linear.comp_smul, Linear.smul_comp, Category.comp_id,
      Category.id_comp]
  pentagon m c c' n := by
    have e1 : (F.map (𝟙 m)).app n = 𝟙 ((F.obj m).obj n) := by
      rw [CategoryTheory.Functor.map_id]
      rfl
    change (F.map (𝟙 m)).app n ≫ ((χ c'.as : k) • 𝟙 ((F.obj m).obj n)) ≫
        ((χ c.as : k) • 𝟙 ((F.obj m).obj n)) =
      ((χ (c.as * c'.as) : k) • 𝟙 ((F.obj m).obj n)) ≫ (F.obj m).map (𝟙 n)
    rw [e1, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id, Linear.smul_comp,
      Linear.comp_smul, Category.id_comp, smul_smul, map_mul, Units.val_mul, mul_comm]
  triangle m n := by
    have e1 : (F.map (𝟙 m)).app n = 𝟙 ((F.obj m).obj n) := by
      rw [CategoryTheory.Functor.map_id]
      rfl
    change ((χ (1 : G) : k) • 𝟙 ((F.obj m).obj n)) ≫ (F.obj m).map (𝟙 n) = (F.map (𝟙 m)).app n
    rw [e1, CategoryTheory.Functor.map_id, Category.comp_id, map_one, Units.val_one, one_smul]

/-- A natural transformation between two functors twisted by characters `χ` and `χ'` is
balanced exactly when it is killed by `χ g - χ' g` for every `g`: it must intertwine the
two multiplications. -/
theorem hom_scalarBalanced_iff {F F' : M ⥤ N ⥤ L} (hF : IsRightExactBilinear k F)
    (hF' : IsRightExactBilinear k F') (χ χ' : G →* kˣ) (η : F ⟶ F') :
    (∃ θ : BalancedFunctor.Hom (scalarBalanced F hF χ) (scalarBalanced F' hF' χ'),
        θ.natTrans = η) ↔
      ∀ (g : G) (m : M) (n : N),
        (χ g : k) • (η.app m).app n = (χ' g : k) • (η.app m).app n := by
  have key : ∀ (g : DiscreteIn G) (m : M) (n : N),
      ((scalarBalanced F hF χ).balancing m g n).hom ≫ (η.app m).app n =
          (η.app m).app n ≫ ((scalarBalanced F' hF' χ').balancing m g n).hom ↔
        (χ g.as : k) • (η.app m).app n = (χ' g.as : k) • (η.app m).app n := by
    intro g m n
    change ((χ g.as : k) • 𝟙 ((F.obj m).obj n)) ≫ (η.app m).app n =
        (η.app m).app n ≫ ((χ' g.as : k) • 𝟙 ((F'.obj m).obj n)) ↔ _
    rw [Linear.smul_comp, Linear.comp_smul, Category.comp_id, Category.id_comp]
  constructor
  · rintro ⟨θ, hθ⟩ g m n
    have h := θ.comm m (DiscreteIn.mk g) n
    rw [hθ] at h
    exact (key (DiscreteIn.mk g) m n).1 h
  · intro h
    exact ⟨⟨η, fun m g n => (key g m n).2 (h g.as m n)⟩, rfl⟩

/-- The identity transformation of a functor with a nonzero value is not a balanced
transformation between its twists by two characters that differ: a natural transformation
of the underlying functors need not be balanced. -/
theorem not_hom_id_scalarBalanced {F : M ⥤ N ⥤ L} (hF : IsRightExactBilinear k F)
    (χ χ' : G →* kˣ) {g : G} (hg : χ g ≠ χ' g) {m : M} {n : N}
    (hmn : ¬ IsZero ((F.obj m).obj n)) :
    ¬ ∃ θ : BalancedFunctor.Hom (scalarBalanced F hF χ) (scalarBalanced F hF χ'),
      θ.natTrans = 𝟙 F := by
  intro h
  have h1 := (hom_scalarBalanced_iff hF hF χ χ' (𝟙 F)).1 h g m n
  apply hmn
  rw [IsZero.iff_id_eq_zero]
  have h2 : ((χ g : k) - (χ' g : k)) • 𝟙 ((F.obj m).obj n) = 0 := by
    rw [sub_smul]
    exact sub_eq_zero.2 h1
  rcases smul_eq_zero.1 h2 with h3 | h3
  · exact absurd (Units.ext (sub_eq_zero.1 h3)) hg
  · exact h3

end trivialAction

end TensorCat.BalancedSanity
