import Canon.Lemmas.Links3.TensorCat.GaugeCharge
import Canon.Published3.StringNet.CenterExcitation.Sanity
import Canon.Published3.StringNet.CenterFusion

/-!
# Tests for the fusion of the bulk excitations of the Drinfeld centre

* The identity morphisms, as states, are joined to the associativity constraint.
* The braiding of the centre is the exchange of two excitations.
* Joining a state with the vacuum gives the state back.
* The charges of the gauge theory of a finite group fuse by multiplying their characters; in the
  toric code two electric charges, neither of which is the vacuum, fuse to the vacuum.
-/

namespace Published3.CenterFusionSanity

universe w v u

open CategoryTheory MonoidalCategory MonoidalOpposite TensorCat DrinfeldCenter StringNet
open CenterExcitationSanity

attribute [local instance] twoSidedLeftAction

section General

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [IsLocallyFinite k C]

/-- Value. The identity morphism of `(c ⊗ F) ⊗ G`, a state of `G`, and the identity morphism of
`c ⊗ F`, a state of `F`, are joined to the associativity constraint. -/
theorem pairing_id (F G : DrinfeldCenter C) (c : C) :
    (centerFusion k F G).pairing ((c ⊗ (forget C).obj F) ⊗ (forget C).obj G)
        (c ⊗ (forget C).obj F) c (𝟙 (c ⊗ (forget C).obj F)) (𝟙 (_ ⊗ (forget C).obj G)) =
      ((α_ c ((forget C).obj F) ((forget C).obj G)).hom : _ ⟶ c ⊗ (forget C).obj (F ⊗ G)) := by
  change 𝟙 _ ≫ 𝟙 (c ⊗ (forget C).obj F) ▷ (forget C).obj G ≫ (α_ _ _ _).hom = _
  simp

/-- Property. The braiding of the centre is carried to the exchange of two excitations: a string
pulled around the one from the right and a string pulled around the other from the left. -/
theorem map_braiding (F G : DrinfeldCenter C) {p u q v : C} (e : p ⟶ u ⊗ (forget C).obj F)
    (e' : q ⟶ v ⊗ (forget C).obj G) :
    ((centerFusion k F G).pairing (p ⊗ q) (p ⊗ v) (u ⊗ v)
          (stripRight (centerExcitation k F) v p u e) (stripLeft (centerExcitation k G) p q v e') :
        p ⊗ q ⟶ (u ⊗ v) ⊗ (forget C).obj (F ⊗ G)) ≫ (u ⊗ v) ◁ (forget C).map (β_ F G).hom =
      (centerFusion k G F).pairing (p ⊗ q) (u ⊗ q) (u ⊗ v)
        (stripLeft (centerExcitation k G) u q v e')
        (stripRight (centerExcitation k F) q p u e) := by
  rw [stripRight_centerExcitation, stripLeft_centerExcitation, stripLeft_centerExcitation,
    stripRight_centerExcitation]
  change (((p ◁ e' ≫ (α_ _ _ _).inv) ≫ (e ▷ v ≫ (α_ _ _ _).hom ≫ u ◁ (halfBraiding F v).hom ≫
      (α_ _ _ _).inv) ▷ (forget C).obj G ≫ (α_ (u ⊗ v) _ _).hom) ≫
        (u ⊗ v) ◁ (halfBraiding F ((forget C).obj G)).hom : p ⊗ q ⟶ _) =
    (e ▷ q ≫ (α_ _ _ _).hom ≫ u ◁ (halfBraiding F q).hom ≫ (α_ _ _ _).inv) ≫
      (u ◁ e' ≫ (α_ _ _ _).inv) ▷ (forget C).obj F ≫ (α_ (u ⊗ v) _ _).hom
  have h := halfBraiding_naturality F e'
  rw [halfBraiding_tensor] at h
  calc _ = (p ◁ e' ≫ e ▷ _) ≫ 𝟙 _ ⊗≫ u ◁ ((halfBraiding F v).hom ▷ (forget C).obj G ⊗≫
        v ◁ (halfBraiding F ((forget C).obj G)).hom) ⊗≫ 𝟙 _ := by
        monoidal
    _ = e ▷ q ≫ 𝟙 _ ⊗≫ u ◁ ((forget C).obj F ◁ e' ≫ (α_ _ _ _).inv ≫
        (halfBraiding F v).hom ▷ (forget C).obj G ≫ (α_ _ _ _).hom ≫
          v ◁ (halfBraiding F ((forget C).obj G)).hom ≫ (α_ _ _ _).inv) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
        monoidal
    _ = _ := by
        rw [h]
        monoidal

/-- Property. Joining a state with the vacuum, read through the isomorphism of the unit object,
gives the state back. -/
theorem joined_unit (G : DrinfeldCenter C) {a b c : C} (x : b ⟶ c ⊗ 𝟙_ C)
    (y : a ⟶ b ⊗ (forget C).obj G) :
    ((centerFusion k (𝟙_ (DrinfeldCenter C)) G).pairing a b c x y :
        a ⟶ c ⊗ (forget C).obj (𝟙_ (DrinfeldCenter C) ⊗ G)) ≫ c ◁ (forget C).map (λ_ G).hom =
      (centerExcitation k G).mapRight a ((centerUnitIso k).hom.app b c x) y := by
  change ((y ≫ x ▷ (forget C).obj G ≫ (α_ c (𝟙_ C) _).hom) ≫ c ◁ (λ_ ((forget C).obj G)).hom :
    a ⟶ _) = y ≫ (x ≫ (ρ_ c).hom) ▷ (forget C).obj G
  monoidal

end General

section Charges

/-- Example. The charges of the gauge theory of a finite group, given by its characters, fuse by
multiplying the characters: for the unit isomorphism of the charge of `χ` and the charge of `χ'`
with the charge of `χ * χ'`, two neighbouring states are joined to their composite. -/
theorem map_chargeMul {k : Type u} [Field k] {G : Type v} [Group G] [Finite G]
    {ω : groupCohomology.mulCocycles₃ G kˣ} (χ χ' : G →* kˣ) {a b c : VecG k ω}
    (x : b ⟶ c ⊗ 𝟙_ (VecG k ω)) (y : a ⟶ b ⊗ 𝟙_ (VecG k ω)) :
    ((centerFusion k (VecG.charge ω χ) (VecG.charge ω χ')).pairing a b c x y :
        a ⟶ c ⊗ (forget (VecG k ω)).obj (VecG.charge ω χ ⊗ VecG.charge ω χ')) ≫
          c ◁ (forget (VecG k ω)).map (VecG.chargeMul ω (rfl : χ * χ' = _)).hom =
      (y ≫ (ρ_ b).hom ≫ x : a ⟶ c ⊗ 𝟙_ (VecG k ω)) := by
  change (y ≫ x ▷ 𝟙_ _ ≫ (α_ c (𝟙_ _) (𝟙_ _)).hom) ≫ c ◁ (λ_ (𝟙_ (VecG k ω))).hom = _
  monoidal

/-- Example. In the toric code, the model of graded vector spaces of the group `ℤˣ` of order two,
the electric charge, that of the sign character, is not the vacuum, and two electric charges fuse to
the vacuum: two neighbouring states are joined to their composite. -/
theorem toric_charge :
    let C := VecG ℂ (1 : groupCohomology.mulCocycles₃ ℤˣ ℂˣ)
    let e : DrinfeldCenter C := VecG.charge 1 (Units.map (Int.castRingHom ℂ))
    IsEmpty (centerExcitation ℂ e ≅ BoundaryExcitation.vacuum ℂ (C × Cᴹᵒᵖ) C) ∧
      ∃ φ : centerExcitation ℂ (e ⊗ e) ≅ BoundaryExcitation.vacuum ℂ (C × Cᴹᵒᵖ) C,
        ∀ {a b c : C} (x : b ⟶ c ⊗ 𝟙_ C) (y : a ⟶ b ⊗ 𝟙_ C),
          φ.hom.app a c ((centerFusion ℂ e e).pairing a b c x y) =
            ((y ≫ (ρ_ b).hom) ≫ x ≫ (ρ_ c).hom : a ⟶ c) := by
  intro C e
  refine ⟨isEmpty_charge_iso_vacuum (VecG.halfBraiding_charge_single _) fun h => ?_, ?_⟩
  · have h1 := congrArg (fun t : ℤˣ →* ℂˣ => ((t (-1) : ℂˣ) : ℂ)) h
    norm_num at h1
  · have h : Units.map (Int.castRingHom ℂ).toMonoidHom * Units.map (Int.castRingHom ℂ).toMonoidHom =
        (1 : ℤˣ →* ℂˣ) :=
      MonoidHom.ext fun u => by
        rw [MonoidHom.mul_apply, ← map_mul, Int.units_mul_self, map_one, MonoidHom.one_apply]
    refine ⟨(BulkFusion.centerExcitationFunctor C ℂ).mapIso
      (VecG.chargeMul 1 h ≪≫ VecG.chargeOne ℂ 1) ≪≫ centerUnitIso ℂ, fun {a b c} x y => ?_⟩
    change ((y ≫ x ▷ 𝟙_ C ≫ (α_ c (𝟙_ C) (𝟙_ C)).hom) ≫ c ◁ ((λ_ (𝟙_ C)).hom ≫ 𝟙 (𝟙_ C))) ≫
      (ρ_ c).hom = _
    monoidal

end Charges

end Published3.CenterFusionSanity
