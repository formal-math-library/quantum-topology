import Canon.Topology.Knot.ColoredJones.Quantum

open Set Topology CategoryTheory MonoidalCategory Limits LaurentPolynomial
open scoped TensorProduct unitInterval

noncomputable section

universe w w₁ w₂ w₃

namespace StatedSkein

/-- The non-directed ribbon graph category realised on `C`: objects `ℕ`, `β : |∂_r β| → |∂_l β|`
onto and equal exactly on `∂S`-isotopic tangles, composition and `⊗` by stacking. The tensor
product is strict stacking with `n ⊗ m = n + m`: `obj` with `μ k l : obj k ⊗ obj l ≅ obj (k + l)`
and `unit : 𝟙 ≅ obj 0` is a monoidal functor from the discrete monoidal category on `(ℕ, +)`
(unit and associativity coherence, up to `eqToHom` along `0 + l = l`, `k + 0 = k` and
`k + l + m = k + (l + m)`), so `μ` is the source's identification of `k ⊗ l` with `k + l`.
See more: costantino-le-stated-skein, §5.1, p. 48 (the non-directed ribbon graph category).
Catalogue: qt-con-ribbon-category-of-unoriented-non-directed-tangles. -/
structure NonDirectedTangleCategory (C : Type w₁) [Category.{w₂} C] [MonoidalCategory C] where
  /-- The objects. -/
  obj : ℕ ≃ C
  /-- The morphism of a tangle. -/
  toHom : ∀ β : SquareTangle, obj (β.boundaryCount 1) ⟶ obj (β.boundaryCount 0)
  /-- Every morphism `k → l` is the morphism of a tangle with `k` right and `l` left ends. -/
  exists_toHom : ∀ {k l : ℕ} (f : obj k ⟶ obj l), ∃ (β : SquareTangle)
    (hk : β.boundaryCount 1 = k) (hl : β.boundaryCount 0 = l),
    toHom β = eqToHom (congrArg obj hk) ≫ f ≫ eqToHom (congrArg obj hl.symm)
  /-- Two tangles have the same morphism exactly when they are `∂S`-isotopic. -/
  toHom_eq_iff : ∀ (β β' : SquareTangle) (hk : β.boundaryCount 1 = β'.boundaryCount 1)
    (hl : β.boundaryCount 0 = β'.boundaryCount 0), toHom β = eqToHom (congrArg obj hk) ≫
      toHom β' ≫ eqToHom (congrArg obj hl.symm) ↔ β.Isotopic β'
  /-- The morphism of a composite tangle is the composite of the morphisms. -/
  toHom_comp : ∀ (β β' β'' : SquareTangle) (h₁ : β''.boundaryCount 1 = β.boundaryCount 1)
    (h₂ : β.boundaryCount 0 = β'.boundaryCount 1)
    (h₃ : β'.boundaryCount 0 = β''.boundaryCount 0),
    β.IsComposite β' β'' → toHom β'' = eqToHom (congrArg obj h₁) ≫ toHom β ≫
      eqToHom (congrArg obj h₂) ≫ toHom β' ≫ eqToHom (congrArg obj h₃)
  /-- The tensor structure on objects. -/
  μ : ∀ k l, obj k ⊗ obj l ≅ obj (k + l)
  /-- The unit object is `0`. -/
  unit : 𝟙_ C ≅ obj 0
  /-- Left unitality: `λ_{obj l}` is `unit ▷ obj l` followed by `μ 0 l` (`0 + l = l`). -/
  leftUnitor_hom : ∀ l, (λ_ (obj l)).hom =
    (unit.hom ▷ obj l) ≫ (μ 0 l).hom ≫ eqToHom (congrArg obj (Nat.zero_add l))
  /-- Right unitality: `ρ_{obj k}` is `obj k ◁ unit` followed by `μ k 0` (`k + 0 = k`). -/
  rightUnitor_hom : ∀ k, (ρ_ (obj k)).hom =
    (obj k ◁ unit.hom) ≫ (μ k 0).hom ≫ eqToHom (congrArg obj (Nat.add_zero k))
  /-- Associativity: `μ` is compatible with `α` (`k + l + m = k + (l + m)`). -/
  associativity : ∀ k l m, (μ k l).hom ▷ obj m ≫ (μ (k + l) m).hom ≫
      eqToHom (congrArg obj (Nat.add_assoc k l m)) =
    (α_ (obj k) (obj l) (obj m)).hom ≫ obj k ◁ (μ l m).hom ≫ (μ k (l + m)).hom
  /-- The morphism of a stacked tangle is the tensor product of the morphisms. -/
  toHom_tensor : ∀ (β β' β'' : SquareTangle)
    (h₁ : β''.boundaryCount 1 = β.boundaryCount 1 + β'.boundaryCount 1)
    (h₂ : β.boundaryCount 0 + β'.boundaryCount 0 = β''.boundaryCount 0), β.IsTensor β' β'' →
      toHom β'' = eqToHom (congrArg obj h₁) ≫ (μ _ _).inv ≫ (toHom β ⊗ₘ toHom β') ≫
        (μ _ _).hom ≫ eqToHom (congrArg obj h₂)

namespace NonDirectedTangleCategory

variable {C : Type w₁} [Category.{w₂} C] [MonoidalCategory C] (G : NonDirectedTangleCategory C)
  (F : C ⥤ ModuleCat.{0} ℤ[T;T⁻¹]) [F.Monoidal]

/-- `F(2) ≅ V ⊗ V` from `F(1) ≅ V`, through `2 = 1 ⊗ 1` (the upper point first) and
monoidality.
See more: costantino-le-stated-skein, §5.1, p. 48, equations (110)-(113).
Catalogue: qt-con-reshetikhin-turaev-operator-invariant. -/
def tensorSquareIso (e : F.obj (G.obj 1) ≅ ModuleCat.of ℤ[T;T⁻¹] StateModule) :
    F.obj (G.obj 2) ≅ ModuleCat.of ℤ[T;T⁻¹] (StateModule ⊗[ℤ[T;T⁻¹]] StateModule) :=
  F.mapIso (G.μ 1 1).symm ≪≫ (Functor.Monoidal.μIso F _ _).symm ≪≫ (e ⊗ᵢ e)

/-- `F(0) ≅ R` through `0 = 𝟙` and monoidality.
See more: costantino-le-stated-skein, §5.1, p. 48, equations (110)-(113).
Catalogue: qt-con-reshetikhin-turaev-operator-invariant. -/
def unitIso : F.obj (G.obj 0) ≅ ModuleCat.of ℤ[T;T⁻¹] ℤ[T;T⁻¹] :=
  F.mapIso G.unit.symm ≪≫ (Functor.Monoidal.εIso F).symm

/-- `F(n) ≅ V^{⊗n}` from `F(1) ≅ V`: `F(0) ≅ R ≅ V^{⊗0}`, and `F(n + 2) ≅ V^{⊗(n+1)} ⊗ V`
through `n + 2 = (n + 1) ⊗ 1` and monoidality, the upper points first (factor `0` is the upper
boundary point, as in `tensorSquareIso`).
See more: costantino-le-stated-skein, §5.1, p. 48 (Z(n) = V^{⊗n}).
Catalogue: qt-con-reshetikhin-turaev-operator-invariant. -/
def tensorPowIso (e : F.obj (G.obj 1) ≅ ModuleCat.of ℤ[T;T⁻¹] StateModule) :
    ∀ n : ℕ, F.obj (G.obj n) ≅ ModuleCat.of ℤ[T;T⁻¹] (⨂[ℤ[T;T⁻¹]]^n StateModule)
  | 0 => G.unitIso F ≪≫ (PiTensorProduct.isEmptyEquiv (Fin 0)).symm.toModuleIso
  | 1 => e ≪≫ (PiTensorProduct.subsingletonEquiv (R := ℤ[T;T⁻¹])
        (s := fun _ : Fin 1 => StateModule) 0).symm.toModuleIso
  | n + 2 => F.mapIso (G.μ (n + 1) 1).symm ≪≫ (Functor.Monoidal.μIso F _ _).symm ≪≫
      (tensorPowIso e (n + 1) ⊗ᵢ e) ≪≫
      (TensorProduct.congr (LinearEquiv.refl _ _)
        (PiTensorProduct.subsingletonEquiv (R := ℤ[T;T⁻¹])
          (s := fun _ : Fin 1 => StateModule) 0).symm ≪≫ₗ TensorPower.mulEquiv ≪≫ₗ
        TensorPower.cast ℤ[T;T⁻¹] StateModule (rfl : n + 1 + 1 = n + 2)).toModuleIso

end NonDirectedTangleCategory

/-- The Reshetikhin–Turaev operator invariant `Z` for `U_{q²}(sl₂)`: a monoidal functor to
`R`-modules with `Z(1) = V` (so `Z(n) = V^{⊗n}`), given on caps, cups and crossings by
(110)–(113). The selectors `IsFlatArc` and `IsCrossing` contain `IsBlackboard`, hence
`β.circles = 0`: the three fields bind a single arc or a single crossing (meant: the cap, the
cup and the two crossings valued in (110)–(113); Figure 23 prints five elementary tangles), never
one with closed components added. The first factor of
`V ⊗ V` is the upper boundary point (`IsTensor` puts `β` above `β'`). Which pictured crossing is
(112) rests on the convention stated at `SquareTangle.IsCrossing`.
Not claimed: the existence and the uniqueness of `Z`, which the source asserts.
See more: costantino-le-stated-skein, §5.1, p. 48, equations (110)-(113).
Catalogue: qt-con-reshetikhin-turaev-operator-invariant. -/
structure OperatorInvariant {C : Type w₁} [Category.{w₂} C] [MonoidalCategory C]
    (G : NonDirectedTangleCategory C) where
  /-- The functor `Z`. -/
  toFunctor : C ⥤ ModuleCat.{0} ℤ[T;T⁻¹]
  /-- `Z` preserves the tensor product. -/
  [monoidal : toFunctor.Monoidal]
  /-- `Z(1) = V`. -/
  objOne : toFunctor.obj (G.obj 1) ≅ ModuleCat.of ℤ[T;T⁻¹] StateModule
  /-- `Z` of a cap (a flat arc with two right ends) is `Z(cap)` (110). -/
  map_cap : ∀ (β : SquareTangle) (h₁ : β.boundaryCount 1 = 2) (h₀ : β.boundaryCount 0 = 0),
    β.IsFlatArc → toFunctor.map (eqToHom (congrArg G.obj h₁.symm) ≫ G.toHom β ≫
      eqToHom (congrArg G.obj h₀)) = (G.tensorSquareIso toFunctor objOne).hom ≫
        ModuleCat.ofHom capMap ≫ (G.unitIso toFunctor).inv
  /-- `Z` of a cup (a flat arc with two left ends) is `Z(cup)` (111). -/
  map_cup : ∀ (β : SquareTangle) (h₁ : β.boundaryCount 1 = 0) (h₀ : β.boundaryCount 0 = 2),
    β.IsFlatArc → toFunctor.map (eqToHom (congrArg G.obj h₁.symm) ≫ G.toHom β ≫
      eqToHom (congrArg G.obj h₀)) = (G.unitIso toFunctor).hom ≫ ModuleCat.ofHom cupMap ≫
        (G.tensorSquareIso toFunctor objOne).inv
  /-- `Z` of a positive / negative crossing is given by (112) / (113). -/
  map_crossing : ∀ (pos : Bool) (β : SquareTangle) (h₁ : β.boundaryCount 1 = 2)
    (h₀ : β.boundaryCount 0 = 2), β.IsCrossing pos →
      toFunctor.map (eqToHom (congrArg G.obj h₁.symm) ≫ G.toHom β ≫
        eqToHom (congrArg G.obj h₀)) = (G.tensorSquareIso toFunctor objOne).hom ≫
          ModuleCat.ofHom (crossingMap pos) ≫ (G.tensorSquareIso toFunctor objOne).inv

attribute [instance] OperatorInvariant.monoidal

/-- The matrix entry `⟨ν|Z(β)|μ⟩ ∈ R` of (114), `ν ∈ {±}^{|∂_l β|}`, `μ ∈ {±}^{|∂_r β|}`: that of
`Z(β) : V^{⊗|∂_r β|} → V^{⊗|∂_l β|}` read through `Z(n) ≅ V^{⊗n}` (`tensorPowIso`).
See more: costantino-le-stated-skein, §5.1, p. 48, equation (114).
Catalogue: qt-con-reshetikhin-turaev-operator-invariant. -/
def OperatorInvariant.matrixEntry {C : Type w₁} [Category.{w₂} C] [MonoidalCategory C]
    {G : NonDirectedTangleCategory C} (Z : OperatorInvariant G) (β : SquareTangle)
    (ν : Fin (β.boundaryCount 0) → Bool) (μ : Fin (β.boundaryCount 1) → Bool) : ℤ[T;T⁻¹] :=
  StatedSkein.matrixEntry ((G.tensorPowIso Z.toFunctor Z.objOne _).inv ≫
    Z.toFunctor.map (G.toHom β) ≫ (G.tensorPowIso Z.toFunctor Z.objOne _).hom).hom ν μ

end StatedSkein
