import Canon.Topology.Category.CompactlyGenerated.Pointed
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.PullbackObjObj
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Topology.MetricSpace.Pseudo.Constructions

universe u w u₁ v₁

open CategoryTheory Limits Topology TopologicalSpace unitInterval Topology.Homotopy

namespace TopCat

def kProd (X Y : TopCat.{w}) : CompactlyGenerated.{u, w} :=
  toCompactlyGenerated.{u, w}.obj (TopCat.of (X × Y))

def kSmashSetoid {X Y : TopCat.{w}} (x₀ : X) (y₀ : Y) : Setoid (X × Y) :=
  ⟨fun p q => p = q ∨ ((p.1 = x₀ ∨ p.2 = y₀) ∧ (q.1 = x₀ ∨ q.2 = y₀)),
    ⟨fun _ => .inl rfl, fun h => h.elim (fun h => .inl h.symm) fun h => .inr h.symm,
      fun h h' => by rcases h with rfl | h <;> rcases h' with rfl | h' <;> tauto⟩⟩

def kSmash {X Y : TopCat.{w}} (x₀ : X) (y₀ : Y) : Under (CompactlyGenerated.of.{u} PUnit.{w + 1}) :=
  letI : TopologicalSpace (X × Y) := (kProd.{u} X Y).toTop.str
  haveI : UCompactlyGeneratedSpace.{u} (X × Y) := (kProd.{u} X Y).is_compactly_generated
  Under.mk (Y := CompactlyGenerated.of.{u} (Quotient (kSmashSetoid x₀ y₀)))
    (ConcreteCategory.ofHom (C := CompactlyGenerated.{u, w})
      (ContinuousMap.const _ (Quotient.mk (kSmashSetoid x₀ y₀) (x₀, y₀))))

def kSmash.mk {X Y : TopCat.{w}} (x₀ : X) (y₀ : Y) :
    C(kProd.{u} X Y, (kSmash.{u} x₀ y₀).right) :=
  ⟨Quotient.mk (kSmashSetoid x₀ y₀), continuous_quotient_mk'⟩

end TopCat

namespace CGWHTop

def point : CGWHTop.{u, w} :=
  ⟨CompactlyGenerated.of.{u} PUnit.{w + 1}, ⟨fun _ _ => isClosed_discrete _⟩⟩

def unitInterval : CGWHTop.{u, w} :=
  ⟨CompactlyGenerated.of.{u} (ULift.{w} I), ⟨fun _ g => (isCompact_range g.continuous).isClosed⟩⟩

def endpoint (t : I) : point.{u, w} ⟶ unitInterval.{u, w} :=
  ObjectProperty.homMk (CompactlyGenerated.ofHom (ContinuousMap.const _ (ULift.up t)))

end CGWHTop

namespace CategoryTheory.Functor

def IsHCofibration {C : Type u₁} [Category.{v₁} C] (tensor : C ⥤ CGWHTop.{u, w} ⥤ C)
    (ε : tensor.flip.obj CGWHTop.point.{u, w} ≅ 𝟭 C) {A B : C} (f : A ⟶ B) : Prop :=
  ∀ ⦃X : C⦄ (φ : B ⟶ X) (H : (tensor.obj A).obj CGWHTop.unitInterval ⟶ X),
    ε.inv.app A ≫ (tensor.obj A).map (CGWHTop.endpoint 0) ≫ H = f ≫ φ →
      ∃ H' : (tensor.obj B).obj CGWHTop.unitInterval ⟶ X, (tensor.map f).app _ ≫ H' = H ∧
        ε.inv.app B ≫ (tensor.obj B).map (CGWHTop.endpoint 0) ≫ H' = φ

end CategoryTheory.Functor

structure IsCGTopologicalGroup (G : Type w) [Group G] [TopologicalSpace G] : Prop where
  uCompactlyGeneratedSpace : UCompactlyGeneratedSpace.{u} G
  weakHausdorffSpace : WeakHausdorffSpace.{u} G
  continuous_mul : Continuous[compactlyGenerated.{u} (G × G), _] fun p : G × G => p.1 * p.2
  isHomeomorph_shear : @IsHomeomorph (G × G) (G × G) (compactlyGenerated.{u} (G × G))
    (compactlyGenerated.{u} (G × G)) fun p => (p.1, p.1 * p.2)

namespace MonoidHom

def centralizer {K G : Type*} [Group K] [Group G] (α : K →* G) : Subgroup G :=
  Subgroup.centralizer (Set.range α)

def graphFixedPoints {K G : Type*} [Group K] [Group G] (α : K →* G) (X : Type*)
    [MulAction (K × G) X] : Set X :=
  {x | ∀ k : K, ((k, α k) : K × G) • x = x}

end MonoidHom

namespace ContinuousMap

variable {A : Type*} {X : Type*} {Y : Type*} [TopologicalSpace A] [TopologicalSpace X]
  [TopologicalSpace Y]

abbrev HomotopyFiberOver (f : C(X, Y)) (y₀ : Y) : Type _ :=
  {p : C(I, Y) × X // p.1 0 = y₀ ∧ p.1 1 = f p.2}

def HomotopyFiberOver.basepoint (f : C(X, Y)) (y₀ : Y) (x₀ : X) (h : f x₀ = y₀) :
    f.HomotopyFiberOver y₀ :=
  ⟨(ContinuousMap.const I y₀, x₀), rfl, h.symm⟩

def toHomotopyFiberOver (i : C(A, X)) (f : C(X, Y)) (y₀ : Y) (h : ∀ a, f (i a) = y₀) :
    C(A, f.HomotopyFiberOver y₀) :=
  ⟨fun a => ⟨(ContinuousMap.const I y₀, i a), rfl, (h a).symm⟩,
    (continuous_const.prodMk i.continuous).subtype_mk _⟩

structure IsHomotopyFiberSequence (i : C(A, X)) (f : C(X, Y)) (y₀ : Y) : Prop where
  comp_eq : ∀ a, f (i a) = y₀
  bijective_pi0 : Function.Bijective (ZerothHomotopy.lift
    (ZerothHomotopy.mk ∘ i.toHomotopyFiberOver f y₀ comp_eq)
    fun _ _ p => ZerothHomotopy.sound (p.map (i.toHomotopyFiberOver f y₀ comp_eq).continuous))
  bijective_pi : ∀ (n : ℕ) (a : A), Function.Bijective
    (Quotient.map' (s₁ := GenLoop.Homotopic.setoid (Fin n) a)
      (s₂ := GenLoop.Homotopic.setoid (Fin n) (i.toHomotopyFiberOver f y₀ comp_eq a))
      (fun p => (⟨(i.toHomotopyFiberOver f y₀ comp_eq).comp p.1,
        fun t ht => congrArg (i.toHomotopyFiberOver f y₀ comp_eq) (p.2 t ht)⟩ :
          Ω^ (Fin n) (f.HomotopyFiberOver y₀) (i.toHomotopyFiberOver f y₀ comp_eq a)))
      (fun _ _ ⟨H⟩ => ⟨H.compContinuousMap (i.toHomotopyFiberOver f y₀ comp_eq)⟩) :
        π_ n A a → π_ n (f.HomotopyFiberOver y₀) (i.toHomotopyFiberOver f y₀ comp_eq a))

end ContinuousMap
