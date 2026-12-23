import Canon.Skein.Cluster.FockGoncharov.PositiveSpace
import Canon.Skein.Cluster.FockGoncharov.Torus
import Mathlib.Algebra.Order.Positive.Field
import Mathlib.LinearAlgebra.TensorProduct.Basic

noncomputable section

open CategoryTheory ClusterAlgebra

universe u w

abbrev MaxPlusTropical (A : Type u) : Type u := Tropical Aᵒᵈ

def MaxPlusTropical.trop {A : Type u} (a : A) : MaxPlusTropical A :=
  Tropical.trop (OrderDual.toDual a)

def MaxPlusTropical.untrop {A : Type u} (x : MaxPlusTropical A) : A := (Tropical.untrop x).ofDual

def HahnSeries.withLeadingCoeffIn {K : Type u} [Field K] (P : Set K) : Set (HahnSeries ℤ K) :=
  {f | f ≠ 0 ∧ f.leadingCoeff ∈ P}

namespace AlgebraicGeometry
namespace PositiveTorus

abbrev cocharacterPoints (H : PositiveTorus) (P : Type w) [CoefficientSemifield P] :
    Type w := TensorProduct ℤ (Module.Dual ℤ H.Λ) (Additive P)

def cocharacterPointsMap {H₁ H₂ : PositiveTorus} (f : H₂.Λ →+ H₁.Λ) (P : Type w)
    [CoefficientSemifield P] : H₁.cocharacterPoints P →+ H₂.cocharacterPoints P :=
  (TensorProduct.map (Module.Dual.transpose (R := ℤ) f.toIntLinearMap)
    LinearMap.id).toAddMonoidHom

def pointsFunctor (P : Type w) [CoefficientSemifield P] : PositiveTorus ⥤ Type w where
  obj H := H.Point P
  map φ := TypeCat.ofHom fun l =>
    { toFun := fun f => l.toFun (PositiveMap.pullback φ f)
      map_add' := fun f g h e => l.map_add' _ _ _ (PositiveMap.map_add' φ f g h e)
      map_mul' := fun f g h e => l.map_mul' _ _ _ (PositiveMap.map_mul' φ f g h e) }

variable (H : PositiveTorus) {A : Type} [Field A] [LinearOrder A] [IsStrictOrderedRing A]

instance : MulAction {c : A // 0 < c} (H.Point (MaxPlusTropical A)) where
  smul c l :=
    { toFun := fun f => Tropical.trop (OrderDual.toDual (c * OrderDual.ofDual (Tropical.untrop
        (l.toFun f))))
      map_add' := fun f g h e => by
        rw [l.map_add' f g h e]; apply Tropical.untrop_injective
        simp only [Tropical.untrop_add, ofDual_inf, mul_max_of_nonneg _ _ c.2.le, toDual_sup,
          Tropical.trop_min, Tropical.untrop_trop]
      map_mul' := fun f g h e => by
        rw [l.map_mul' f g h e]; apply Tropical.untrop_injective
        simp only [Tropical.untrop_mul, ofDual_add, mul_add, toDual_add, Tropical.trop_add,
          Tropical.untrop_trop] }
  one_smul l := Point.ext <| funext fun f => by
    change Tropical.trop (OrderDual.toDual (((1 : {c : A // 0 < c}) : A) * _)) = _
    rw [Positive.val_one, one_mul]; rfl
  mul_smul c d l := Point.ext <| funext fun f => by
    change Tropical.trop (OrderDual.toDual (((c * d : {c : A // 0 < c}) : A) * _)) = _
    rw [Positive.val_mul, mul_assoc]; rfl

def projectivizedTropicalPoints (A : Type) [Field A] [LinearOrder A] [IsStrictOrderedRing A] :
    Type := Quotient ((MulAction.orbitRel {c : A // 0 < c} (H.Point (MaxPlusTropical A))).comap
    (Subtype.val : {l : H.Point (MaxPlusTropical A) // l.toFun ≠ fun _ => 1} → _))

end PositiveTorus
def PositiveBirationalIso.projectivizedTropicalization {H₁ H₂ : PositiveTorus}
    (ψ : PositiveBirationalIso H₁ H₂) (A : Type) [Field A] [LinearOrder A] [IsStrictOrderedRing A] :
    H₁.projectivizedTropicalPoints A → H₂.projectivizedTropicalPoints A :=
  Quotient.map (fun l => ⟨PositiveTorus.Point.map ψ l.1, fun h => l.2 <| funext fun f =>
      (congrArg l.1.toFun (Subtype.ext (ψ.pullback.apply_symm_apply f.1).symm)).trans
        (congrFun h ⟨ψ.pullback.symm f, ψ.mapsTo_pullback_symm f.2⟩)⟩)
    fun _ _ ⟨c, hc⟩ => ⟨c, PositiveTorus.Point.ext
      (congrArg (fun m => (PositiveTorus.Point.map ψ m).toFun) hc)⟩

namespace PositiveSpace
variable (X : PositiveSpace.{u})

def projectivizedTropicalPoints (α₀ : X.G) (A : Type) [Field A] [LinearOrder A]
    [IsStrictOrderedRing A] : Type u :=
  {p : ∀ α : X.G, (α ⟶ α₀) → PositiveTorus.projectivizedTropicalPoints (X.ψ.obj α) A //
    ∀ {α β : X.G} (g : α ⟶ β) (f : β ⟶ α₀),
      PositiveBirationalIso.projectivizedTropicalization (X.ψ.map g) A (p α (g ≫ f)) = p β f}

abbrev thurstonBoundary (α₀ : X.G) : Type u := X.projectivizedTropicalPoints α₀ ℝ

end PositiveSpace

open PositiveTorus.Birational (toPos) in
structure GeneralizedPositiveSpace where
  ι : Type u
  [preorder : Preorder ι]
  [isDirected : IsDirected ι (· ≤ ·)]
  [nonempty : Nonempty ι]
  space : ι → PositiveSpace.{u}
  isThin : ∀ i, Quiver.IsThin (space i).G
  restrictionFunctor : ∀ {i j : ι}, i ≤ j → (space j).G ⥤ (space i).G
  restriction : ∀ {i j : ι} (h : i ≤ j),
    (space j).ψ ⋙ toPos ⟶ restrictionFunctor h ⋙ (space i).ψ ⋙ toPos
  restrictionFunctor_refl : ∀ i, restrictionFunctor (le_refl i) = 𝟭 _
  restrictionFunctor_trans : ∀ {i j k : ι} (hij : i ≤ j) (hjk : j ≤ k),
    restrictionFunctor (hij.trans hjk) = restrictionFunctor hjk ⋙ restrictionFunctor hij
  restriction_refl : ∀ i α, (restriction (le_refl i)).app α = eqToHom (congrArg (fun F :
    (space i).G ⥤ (space i).G => toPos.obj ((space i).ψ.obj (F.obj α)))
      (restrictionFunctor_refl i).symm)
  restriction_trans : ∀ {i j k : ι} (hij : i ≤ j) (hjk : j ≤ k) α,
    (restriction (hij.trans hjk)).app α ≫ eqToHom (congrArg (fun F : (space k).G ⥤ (space i).G =>
      toPos.obj ((space i).ψ.obj (F.obj α))) (restrictionFunctor_trans hij hjk)) =
    (restriction hjk).app α ≫ (restriction hij).app ((restrictionFunctor hjk).obj α)

attribute [instance] GeneralizedPositiveSpace.preorder GeneralizedPositiveSpace.isDirected

def GeneralizedPositiveSpace.points (G : GeneralizedPositiveSpace.{u}) (P : Type w)
    [CoefficientSemifield P] : Type (max u w) :=
  {x : ∀ (i : G.ι) (α : (G.space i).G), ((G.space i).ψ.obj α).Point P //
    (∀ (i : G.ι) {α β : (G.space i).G} (f : α ⟶ β),
      PositiveTorus.Point.map ((G.space i).ψ.map f) (x i α) = x i β) ∧
    ∀ {i j : G.ι} (h : i ≤ j) (α : (G.space j).G)
      (f : ((G.space i).ψ.obj ((G.restrictionFunctor h).obj α)).positiveFunctions),
      (x j α).toFun (PositiveMap.pullback ((G.restriction h).app α) f) =
        (x i ((G.restrictionFunctor h).obj α)).toFun f}

namespace PositiveAtlas
variable {Y : Scheme.{0}} [IrreducibleSpace Y] {n : ℕ}

def Dominates (A' A : PositiveAtlas Y n) : Prop :=
  ∃ i : A.Index ↪ A'.Index, ∀ α, (A'.chart (i α)).toRationalMap = (A.chart α).toRationalMap

instance : Preorder (PositiveAtlas Y n) where
  le A A' := A'.Dominates A
  le_refl _ := ⟨Function.Embedding.refl _, fun _ => rfl⟩
  le_trans _ _ _ := fun ⟨i, hi⟩ ⟨j, hj⟩ => ⟨i.trans j, fun α => (hj (i α)).trans (hi α)⟩

def maximalCharts (A : PositiveAtlas Y n) : Set (standardTorus n ⤏ Y) :=
  {ψ | ∃ A' : PositiveAtlas Y n, A ≤ A' ∧ ∃ α, (A'.chart α).toRationalMap = ψ}

def regularPart (A : PositiveAtlas Y n) : Set Y :=
  ⋃ ψ ∈ A.maximalCharts, ⋃ f : {f : (standardTorus n).PartialMap Y //
    IsOpenImmersion f.hom ∧ f.toRationalMap = ψ}, Set.range f.1.hom

end PositiveAtlas

end AlgebraicGeometry
