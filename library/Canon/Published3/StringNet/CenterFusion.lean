/-
The excitations of a tensor product and of the unit object of the Drinfeld centre.
-/
import Canon.Published3.StringNet.CenterExcitation

/-!
# Fusion of the bulk excitations of the Drinfeld centre

The objects of the Drinfeld centre of `C` give excitations in the bulk of the Levin–Wen model of
`C`.  The tensor product of two objects gives the fusion of their excitations, and the unit object
gives the vacuum.

## Main definitions

* `Published3.centerFusion`: the excitation of `F ⊗ G` is the fusion of those of `F` and `G`.
* `Published3.centerUnitIso`: the excitation of the unit object is the vacuum.
-/

universe w v u

noncomputable section

namespace Published3

open CategoryTheory MonoidalCategory MonoidalOpposite TensorCat DrinfeldCenter

attribute [local instance] twoSidedLeftAction

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A string passes a tensor product of two objects of the centre by passing the second and then
the first. -/
theorem centerCrossing_tensorObj (F G : DrinfeldCenter C) (x b y : C) :
    centerCrossing (F ⊗ G) x b y =
      (x ◁ (α_ b ((forget C).obj F) ((forget C).obj G)).inv) ▷ y ≫
        centerCrossing G x (b ⊗ (forget C).obj F) y ≫ centerCrossing F x b y ▷ (forget C).obj G ≫
          (α_ _ _ _).hom := by
  simp only [centerCrossing]
  rw [halfBraiding_tensorObj]
  change (α_ x b ((forget C).obj F ⊗ (forget C).obj G)).inv ▷ y ≫
    (α_ (x ⊗ b) ((forget C).obj F ⊗ (forget C).obj G) y).hom ≫ (x ⊗ b) ◁ _ ≫
      (α_ (x ⊗ b) y ((forget C).obj F ⊗ (forget C).obj G)).inv = _
  monoidal

/-- A string passes the unit object of the centre by unit constraints. -/
theorem centerCrossing_tensorUnit (x b y : C) :
    centerCrossing (𝟙_ (DrinfeldCenter C)) x b y =
      (x ◁ (ρ_ b).hom) ▷ y ≫ (ρ_ ((x ⊗ b) ⊗ y)).inv := by
  rw [centerCrossing, halfBraiding_unit]
  change (α_ x b (𝟙_ C)).inv ▷ y ≫ (α_ (x ⊗ b) (𝟙_ C) y).hom ≫
    (x ⊗ b) ◁ ((λ_ y).hom ≫ (ρ_ y).inv) ≫ (α_ (x ⊗ b) y (𝟙_ C)).inv = _
  monoidal

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- Two morphisms `a ⟶ b ⊗ G` and `b ⟶ c ⊗ F` joined to a morphism `a ⟶ c ⊗ (F ⊗ G)`. -/
def joinStates {F G : C} (a b c : C) : (b ⟶ c ⊗ F) →ₗ[k] (a ⟶ b ⊗ G) →ₗ[k] (a ⟶ c ⊗ F ⊗ G) :=
  LinearMap.mk₂ k (fun e e' => e' ≫ e ▷ G ≫ (α_ c F G).hom) (by simp) (by simp) (by simp) (by simp)

variable [IsLocallyFinite k C]

/-- **The excitation of a tensor product of the centre is the fusion** of the excitations of the
factors: two neighbouring states, the morphism `a ⟶ b ⊗ G` followed along the wall by the morphism
`b ⟶ c ⊗ F`, are joined to the morphism `a ⟶ b ⊗ G ⟶ (c ⊗ F) ⊗ G ≅ c ⊗ (F ⊗ G)`, and this pairing
is universal.

See more: kitaev-kong-models-gapped-boundaries p.12; kitaev-kong-models-gapped-boundaries p.14; egno-tensor-categories p.180
Convention: the order is that of `TensorCat.BoundaryExcitation.Fusion`, the first factor next to the label that follows: the functor of `F ⊗ G` is that of `F` followed by that of `G`, `c ↦ (c ⊗ F) ⊗ G`. -/
def centerFusion (F G : DrinfeldCenter C) :
    (centerExcitation k F).Fusion (centerExcitation k G) (centerExcitation k (F ⊗ G)) where
  pairing a b c := joinStates k a b c
  pairing_mapLeft {a a'} b c f (e : b ⟶ c ⊗ (forget C).obj F) (e' : a ⟶ b ⊗ (forget C).obj G) := by
    change (f ≫ e') ≫ e ▷ _ ≫ _ = f ≫ e' ≫ e ▷ _ ≫ _
    simp
  pairing_mapRight a b c c' f (e : b ⟶ c ⊗ (forget C).obj F) (e' : a ⟶ b ⊗ (forget C).obj G) := by
    change e' ≫ (e ≫ f ▷ _) ▷ _ ≫ (α_ _ _ _).hom = (e' ≫ e ▷ _ ≫ (α_ _ _ _).hom) ≫ f ▷ (_ ⊗ _)
    simp
  balanced a b b' c f (e : b' ⟶ c ⊗ (forget C).obj F) (e' : a ⟶ b ⊗ (forget C).obj G) := by
    change (e' ≫ f ▷ _) ≫ e ▷ _ ≫ _ = e' ≫ (f ≫ e) ▷ _ ≫ _
    simp
  pairing_strip x a b c (e : b ⟶ c ⊗ (forget C).obj F) (e' : a ⟶ b ⊗ (forget C).obj G) := by
    change ((x.1 ◁ e') ▷ x.2.unmop ≫ centerCrossing G _ _ _) ≫
        ((x.1 ◁ e) ▷ x.2.unmop ≫ centerCrossing F _ _ _) ▷ _ ≫ (α_ _ _ _).hom =
      (x.1 ◁ (e' ≫ e ▷ _ ≫ (α_ _ _ _).hom)) ▷ x.2.unmop ≫ centerCrossing (F ⊗ G) _ _ _
    have h := centerCrossing_naturality G (𝟙 x.1) e (𝟙 x.2.unmop)
    simp only [id_tensorHom, tensorHom_id] at h
    rw [Category.assoc, comp_whiskerRight, Category.assoc, ← reassoc_of% h,
      centerCrossing_tensorObj]
    simp
  universal a c N ν hν := by
    refine ⟨ν (c ⊗ (forget C).obj F) (𝟙 (c ⊗ (forget C).obj F)) ∘ₗ
      Linear.rightComp k a (α_ c ((forget C).obj F) ((forget C).obj G)).inv,
      fun b (e : b ⟶ c ⊗ (forget C).obj F) (e' : a ⟶ b ⊗ (forget C).obj G) => ?_, fun h hh => ?_⟩
    · have h := hν e (𝟙 (c ⊗ (forget C).obj F)) e'
      change ν _ _ ((e' ≫ e ▷ _ ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv) = _
      refine (congrArg (ν _ _) ?_).trans (h.trans (congrArg (fun t => ν b t e') ?_))
      · change _ = e' ≫ e ▷ _
        simp
      · exact Category.comp_id e
    · ext (e : a ⟶ c ⊗ (forget C).obj F ⊗ (forget C).obj G)
      refine Eq.trans ?_ (hh _ (𝟙 (c ⊗ (forget C).obj F)) (e ≫ (α_ _ _ _).inv))
      refine congrArg h ?_
      change e = (e ≫ (α_ _ _ _).inv) ≫ 𝟙 _ ▷ _ ≫ (α_ _ _ _).hom
      simp

/-- **The excitation of the unit object of the centre is the vacuum**: the isomorphism of
excitations that sends a state `a ⟶ b ⊗ 𝟙` to the morphism `a ⟶ b`, by the unit constraint.

See more: kitaev-kong-models-gapped-boundaries p.14; kitaev-kong-models-gapped-boundaries p.17; egno-tensor-categories p.180
Convention: the vacuum is `TensorCat.BoundaryExcitation.vacuum` on the trivial domain wall, the excitation of the identity functor. -/
def centerUnitIso :
    centerExcitation k (𝟙_ (DrinfeldCenter C)) ≅ BoundaryExcitation.vacuum k (C × Cᴹᵒᵖ) C where
  hom :=
    { app := fun a b => Linear.rightComp k a (ρ_ b).hom
      mapLeft_app := fun b g e => Category.assoc g (Y := b ⊗ 𝟙_ C) e _
      mapRight_app := fun a b b' g (e : a ⟶ b ⊗ 𝟙_ C) => by
        change (e ≫ g ▷ 𝟙_ C) ≫ (ρ_ b').hom = (e ≫ (ρ_ b).hom) ≫ g
        simp
      strip_app := fun x a b (e : a ⟶ b ⊗ 𝟙_ C) => by
        change ((x.1 ◁ e) ▷ x.2.unmop ≫ centerCrossing (𝟙_ (DrinfeldCenter C)) _ _ _) ≫
          (ρ_ ((x.1 ⊗ b) ⊗ x.2.unmop)).hom = (x.1 ◁ (e ≫ (ρ_ b).hom)) ▷ x.2.unmop
        simp [centerCrossing_tensorUnit] }
  inv :=
    { app := fun a b => Linear.rightComp k a (ρ_ b).inv
      mapLeft_app := fun b g e => Category.assoc g (Y := b) e _
      mapRight_app := fun a b b' g (e : a ⟶ b) => by
        change (e ≫ g) ≫ (ρ_ b').inv = (e ≫ (ρ_ b).inv) ≫ g ▷ 𝟙_ C
        simp
      strip_app := fun x a b (e : a ⟶ b) => by
        change (x.1 ◁ e) ▷ x.2.unmop ≫ (ρ_ ((x.1 ⊗ b) ⊗ x.2.unmop)).inv =
          (x.1 ◁ (e ≫ (ρ_ b).inv)) ▷ x.2.unmop ≫ centerCrossing (𝟙_ (DrinfeldCenter C)) _ _ _
        rw [centerCrossing_tensorUnit]
        simp }
  hom_inv_id := by
    refine BoundaryExcitation.Hom.ext ?_
    funext a b
    ext (e : a ⟶ b ⊗ 𝟙_ C)
    change (e ≫ (ρ_ b).hom) ≫ (ρ_ b).inv = e
    simp
  inv_hom_id := by
    refine BoundaryExcitation.Hom.ext ?_
    funext a b
    ext (e : a ⟶ b)
    change (e ≫ (ρ_ b).inv) ≫ (ρ_ b).hom = e
    simp

end Published3
