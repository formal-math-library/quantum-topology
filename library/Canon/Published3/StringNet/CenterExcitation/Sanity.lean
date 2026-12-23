import Canon.Lemmas.TensorCat.VecG.CharacterHalfBraiding
import Canon.Lemmas.TensorCat.VecG.Fusion
import Canon.Published3.StringNet.CenterExcitation
import Canon.StringNet.BulkFusion.Sanity

/-!
# Tests for the bulk excitations of objects of the Drinfeld centre

* A string from the left acts on a state by tensoring, and a string from the right by tensoring
  and passing the object of the centre.
* The morphisms of excitations are the morphisms of the centre.
* The unit object with a half-braiding that is a scalar at `y`: a string `y` from the right picks
  up this scalar.
* The charges of the gauge theory of a finite group, given by its characters, are excitations that
  are not the vacuum unless the character is trivial.
-/

namespace Published3.CenterExcitationSanity

universe w v u

open CategoryTheory MonoidalCategory MonoidalOpposite TensorCat DrinfeldCenter StringNet

attribute [local instance] twoSidedLeftAction

section Values

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- A morphism of excitations commutes with the strings from the left. -/
theorem app_stripLeft {E E' : BoundaryExcitation k (C × Cᴹᵒᵖ) C} (f : E ⟶ E') (x a b : C)
    (e : E.obj a b) : f.app _ _ (stripLeft E x a b e) = stripLeft E' x a b (f.app a b e) :=
  (f.mapRight_app _ _ _).trans (congrArg _ ((f.mapLeft_app _ _ _).trans
    (congrArg _ (f.strip_app (x, mop (𝟙_ C)) a b e))))

/-- A morphism of excitations commutes with the strings from the right. -/
theorem app_stripRight {E E' : BoundaryExcitation k (C × Cᴹᵒᵖ) C} (f : E ⟶ E') (y a b : C)
    (e : E.obj a b) : f.app _ _ (stripRight E y a b e) = stripRight E' y a b (f.app a b e) :=
  (f.mapRight_app _ _ _).trans (congrArg _ ((f.mapLeft_app _ _ _).trans
    (congrArg _ (f.strip_app (𝟙_ C, mop y) a b e))))

variable [MonoidalPreadditive C] [MonoidalLinear k C] [IsLocallyFinite k C]

/-- Value. A string from the left acts on a state `a ⟶ b ⊗ Z` by tensoring on the left. -/
theorem stripLeft_centerExcitation (Z : DrinfeldCenter C) (x : C) {a b : C}
    (e : a ⟶ b ⊗ (forget C).obj Z) :
    stripLeft (centerExcitation k Z) x a b e = (x ◁ e ≫ (α_ x b _).inv : x ⊗ a ⟶ _) := by
  change ((ρ_ (x ⊗ a)).inv ≫ (x ◁ e) ▷ 𝟙_ C ≫ centerCrossing Z x b (𝟙_ C)) ≫
    (ρ_ (x ⊗ b)).hom ▷ (forget C).obj Z = _
  have h : (halfBraiding Z (𝟙_ C)).hom = (ρ_ ((forget C).obj Z)).hom ≫ (λ_ _).inv :=
    HalfBraiding.β_tensorUnit_hom_eq (Sigma.snd (show Center C from Z))
  rw [centerCrossing, h]
  monoidal

/-- Value. A string from the right acts on a state `a ⟶ b ⊗ Z` by tensoring on the right and then
passing `Z` by the half-braiding. -/
theorem stripRight_centerExcitation (Z : DrinfeldCenter C) (y : C) {a b : C}
    (e : a ⟶ b ⊗ (forget C).obj Z) :
    stripRight (centerExcitation k Z) y a b e =
      (e ▷ y ≫ (α_ b _ y).hom ≫ b ◁ (halfBraiding Z y).hom ≫ (α_ b y _).inv : a ⊗ y ⟶ _) := by
  change ((λ_ a).inv ▷ y ≫ (𝟙_ C ◁ e) ▷ y ≫ centerCrossing Z (𝟙_ C) b y) ≫
    ((λ_ b).hom ▷ y) ▷ (forget C).obj Z = _
  rw [centerCrossing]
  monoidal

/-- Property. The morphisms of excitations are the morphisms `f` of the centre: they send a state
`e` to `e` followed by `b ◁ f`. -/
theorem exists_homEquiv (Z Z' : DrinfeldCenter C) :
    ∃ F : (Z ⟶ Z') ≃ (centerExcitation k Z ⟶ centerExcitation k Z'),
      ∀ (f : Z ⟶ Z') (a b : C) (e : a ⟶ b ⊗ (forget C).obj Z),
        (F f).app a b e = (e ≫ b ◁ (forget C).map f : a ⟶ b ⊗ (forget C).obj Z') := by
  refine ⟨.ofBijective (BulkFusion.centerExcitationFunctor C k).map ⟨fun f g h => hom_ext ?_,
    fun (φ : centerExcitation k Z ⟶ centerExcitation k Z') => ?_⟩, fun _ _ _ _ => rfl⟩
  · have h1 : (λ_ ((forget C).obj Z)).inv ≫ 𝟙_ C ◁ (forget C).map f =
        (λ_ ((forget C).obj Z)).inv ≫ 𝟙_ C ◁ (forget C).map g :=
      congrArg (fun t : centerExcitation k Z ⟶ centerExcitation k Z' =>
        t.app ((forget C).obj Z) (𝟙_ C) (λ_ ((forget C).obj Z)).inv) h
    simpa only [id_whiskerLeft, Iso.inv_hom_id_assoc, cancel_mono] using h1
  · let s : (forget C).obj Z ⟶ 𝟙_ C ⊗ (forget C).obj Z := (λ_ _).inv
    let t : (forget C).obj Z ⟶ 𝟙_ C ⊗ (forget C).obj Z' := φ.app _ (𝟙_ C) s
    have hb : ∀ b : C, φ.app (b ⊗ (forget C).obj Z) b (𝟙 (b ⊗ (forget C).obj Z)) =
        (b ◁ (t ≫ (λ_ _).hom) : b ⊗ (forget C).obj Z ⟶ b ⊗ (forget C).obj Z') := fun b => by
      have h1 : φ.app (b ⊗ (forget C).obj Z) (b ⊗ 𝟙_ C) (b ◁ s ≫ (α_ b (𝟙_ C) _).inv) =
          (b ◁ t ≫ (α_ b (𝟙_ C) _).inv : b ⊗ (forget C).obj Z ⟶ _) :=
        (congrArg (φ.app _ _) (stripLeft_centerExcitation Z b s).symm).trans
          ((app_stripLeft φ b _ _ s).trans (stripLeft_centerExcitation Z' b t))
      have h2 := φ.mapRight_app _ (ρ_ b).hom (b ◁ s ≫ (α_ b (𝟙_ C) _).inv)
      refine (congrArg (φ.app _ b) ?_).trans (h2.trans ((congrArg
        ((centerExcitation k Z').mapRight _ (ρ_ b).hom) h1).trans ?_))
      · change 𝟙 _ = (b ◁ (λ_ _).inv ≫ (α_ b (𝟙_ C) _).inv) ≫ (ρ_ b).hom ▷ (forget C).obj Z
        monoidal
      · change (b ◁ t ≫ (α_ b (𝟙_ C) _).inv) ≫ (ρ_ b).hom ▷ (forget C).obj Z' = _
        monoidal
    have ht : ∀ {a b : C} (e : a ⟶ b ⊗ (forget C).obj Z),
        φ.app a b e = (e ≫ b ◁ (t ≫ (λ_ _).hom) : a ⟶ b ⊗ (forget C).obj Z') := fun {a b} e =>
      (congrArg (φ.app a b) (Category.comp_id e).symm).trans
        ((φ.mapLeft_app b e (𝟙 (b ⊗ (forget C).obj Z))).trans
          (congrArg ((centerExcitation k Z').mapLeft b e) (hb b)))
    refine ⟨homMk (t ≫ (λ_ _).hom) fun U => ?_, ?_⟩
    · have h1 : ((s ▷ U ≫ (α_ _ _ _).hom ≫ 𝟙_ C ◁ (halfBraiding Z U).hom ≫ (α_ _ _ _).inv) ≫
          (𝟙_ C ⊗ U) ◁ (t ≫ (λ_ _).hom) : (forget C).obj Z ⊗ U ⟶ _) =
            t ▷ U ≫ (α_ _ _ _).hom ≫ 𝟙_ C ◁ (halfBraiding Z' U).hom ≫ (α_ _ _ _).inv :=
        (ht _).symm.trans ((congrArg (φ.app _ _) (stripRight_centerExcitation Z U s).symm).trans
          ((app_stripRight φ U _ _ s).trans (stripRight_centerExcitation Z' U t)))
      have h2 := congrArg (fun r => r ≫ (λ_ U).hom ▷ (forget C).obj Z') h1
      calc _ = (t ▷ U ≫ (α_ _ _ _).hom ≫ 𝟙_ C ◁ (halfBraiding Z' U).hom ≫ (α_ _ _ _).inv) ≫
            (λ_ U).hom ▷ (forget C).obj Z' := by monoidal
        _ = _ := h2.symm.trans (by
          change ((((λ_ _).inv ▷ U ≫ _) ≫ _) ≫ _) = _
          monoidal)
    · refine BoundaryExcitation.Hom.ext ?_
      funext a b
      ext (e : a ⟶ b ⊗ (forget C).obj Z)
      exact (ht e).symm

/-- Value. When the half-braiding of the unit object at `y` is `c` times the unit constraints, the
string `y` passes the excitation from the right with the factor `c`, compared with the vacuum. -/
theorem stripRight_charge {β : HalfBraiding (𝟙_ C)} {y : C} {c : k}
    (hβ : (β.β y).hom = c • ((λ_ y).hom ≫ (ρ_ y).inv)) {a b : C} (e : a ⟶ b ⊗ 𝟙_ C) :
    stripRight (centerExcitation k (DrinfeldCenter.mk (𝟙_ C) β)) y a b e =
      (c • (e ≫ (ρ_ b).hom) ▷ y ≫ (ρ_ _).inv : a ⊗ y ⟶ (b ⊗ y) ⊗ 𝟙_ C) := by
  refine (stripRight_centerExcitation (DrinfeldCenter.mk (𝟙_ C) β) y e).trans ?_
  change e ▷ y ≫ (α_ b (𝟙_ C) y).hom ≫ b ◁ (β.β y).hom ≫ (α_ b y (𝟙_ C)).inv = _
  rw [hβ]
  simp

/-- Property. When the half-braiding of the unit object at `y` is `c` times the unit constraints,
the string `y` pulled around the excitation from the right gives `c` times what it gives from the
left. -/
theorem mapRight_stripRight_charge {β : HalfBraiding (𝟙_ C)} {y : C} {c : k}
    (hβ : (β.β y).hom = c • ((λ_ y).hom ≫ (ρ_ y).inv)) {s : 𝟙_ C ⟶ 𝟙_ C ⊗ 𝟙_ C} {r : k}
    (hs : s = r • (ρ_ (𝟙_ C)).inv) :
    (centerExcitation k (DrinfeldCenter.mk (𝟙_ C) β)).mapRight y (λ_ y).hom
        ((centerExcitation k (DrinfeldCenter.mk (𝟙_ C) β)).mapLeft _ (λ_ y).inv
          (stripRight (centerExcitation k (DrinfeldCenter.mk (𝟙_ C) β)) y _ _ s)) =
      c • (centerExcitation k (DrinfeldCenter.mk (𝟙_ C) β)).mapRight y (ρ_ y).hom
        ((centerExcitation k (DrinfeldCenter.mk (𝟙_ C) β)).mapLeft _ (ρ_ y).inv
          (stripLeft (centerExcitation k (DrinfeldCenter.mk (𝟙_ C) β)) y _ _ s)) := by
  refine (congrArg (fun t => (centerExcitation k (DrinfeldCenter.mk (𝟙_ C) β)).mapRight y
    (λ_ y).hom ((centerExcitation k (DrinfeldCenter.mk (𝟙_ C) β)).mapLeft _ (λ_ y).inv t))
      (stripRight_charge hβ s)).trans (Eq.trans ?_ (congrArg (fun t => c •
        (centerExcitation k (DrinfeldCenter.mk (𝟙_ C) β)).mapRight y (ρ_ y).hom
          ((centerExcitation k (DrinfeldCenter.mk (𝟙_ C) β)).mapLeft _ (ρ_ y).inv t))
            (stripLeft_centerExcitation (DrinfeldCenter.mk (𝟙_ C) β) y s).symm))
  change ((λ_ y).inv ≫ (c • (s ≫ (ρ_ (𝟙_ C)).hom) ▷ y ≫ (ρ_ (𝟙_ C ⊗ y)).inv)) ≫
    (λ_ y).hom ▷ 𝟙_ C = c • (((ρ_ y).inv ≫ y ◁ s ≫ (α_ y (𝟙_ C) (𝟙_ C)).inv) ≫ (ρ_ y).hom ▷ 𝟙_ C)
  rw [hs]
  simp

end Values

section Charges

variable {k : Type u} [Field k] {G : Type v} [Group G] [Finite G]
  {ω : groupCohomology.mulCocycles₃ G kˣ}

/-- Example. The charges of the gauge theory of a finite group `G`: for graded vector spaces and a
character `χ` of `G`, the unit object with a half-braiding that is `χ g` in degree `g` is an
excitation, and it is not the vacuum unless `χ` is trivial. -/
theorem isEmpty_charge_iso_vacuum {β : HalfBraiding (𝟙_ (VecG k ω))} {χ : G →* kˣ}
    (hβ : ∀ g, (β.β (VecG.single k ω g)).hom =
      ((χ g : kˣ) : k) • ((λ_ (VecG.single k ω g)).hom ≫ (ρ_ (VecG.single k ω g)).inv))
    (hχ : χ ≠ 1) :
    IsEmpty (centerExcitation k (DrinfeldCenter.mk (𝟙_ (VecG k ω)) β) ≅
      BoundaryExcitation.vacuum k (VecG k ω × (VecG k ω)ᴹᵒᵖ) (VecG k ω)) := by
  refine ⟨fun φ => hχ (MonoidHom.ext fun g => Units.ext ?_)⟩
  let I : VecG k ω := 𝟙_ (VecG k ω)
  let y : VecG k ω := VecG.single k ω g
  let E := centerExcitation k (DrinfeldCenter.mk (𝟙_ (VecG k ω)) β)
  let V := BoundaryExcitation.vacuum k (VecG k ω × (VecG k ω)ᴹᵒᵖ) (VecG k ω)
  let s : E.obj I I := φ.inv.app I I (𝟙 I)
  have hs : φ.hom.app I I s = 𝟙 I :=
    congrArg (fun t : V ⟶ V => t.app I I (𝟙 I)) φ.inv_hom_id
  obtain ⟨r, hr⟩ : ∃ r : k, s = (r • (ρ_ I).inv : I ⟶ I ⊗ 𝟙_ (VecG k ω)) := by
    obtain ⟨r, hr⟩ := (IsFusion.unit_end (k := k) (C := VecG k ω)).2
      ((show I ⟶ I ⊗ 𝟙_ (VecG k ω) from s) ≫ (ρ_ I).hom)
    refine ⟨r, (cancel_mono (ρ_ I).hom).1 (hr.symm.trans ?_)⟩
    rw [Linear.smul_comp, Iso.inv_hom_id]
    exact Algebra.algebraMap_eq_smul_one r
  have h := congrArg (φ.hom.app y y) (mapRight_stripRight_charge (hβ g) hr)
  have hR : φ.hom.app y y (E.mapRight y (λ_ y).hom (E.mapLeft _ (λ_ y).inv
      (stripRight E y I I s))) = 𝟙 y := by
    refine (φ.hom.mapRight_app _ _ _).trans ((congrArg (V.mapRight y (λ_ y).hom)
      ((φ.hom.mapLeft_app _ _ _).trans (congrArg (V.mapLeft _ (λ_ y).inv)
        ((app_stripRight φ.hom y I I s).trans ((congrArg (stripRight V y I I) hs).trans
          (BulkFusionSanity.stripRight_vacuum y (𝟙 I))))))).trans ?_)
    change ((λ_ y).inv ≫ 𝟙 I ▷ y) ≫ (λ_ y).hom = 𝟙 y
    simp [I]
  have hL : φ.hom.app y y (E.mapRight y (ρ_ y).hom (E.mapLeft _ (ρ_ y).inv
      (stripLeft E y I I s))) = 𝟙 y := by
    refine (φ.hom.mapRight_app _ _ _).trans ((congrArg (V.mapRight y (ρ_ y).hom)
      ((φ.hom.mapLeft_app _ _ _).trans (congrArg (V.mapLeft _ (ρ_ y).inv)
        ((app_stripLeft φ.hom y I I s).trans ((congrArg (stripLeft V y I I) hs).trans
          (BulkFusionSanity.stripLeft_vacuum y (𝟙 I))))))).trans ?_)
    change ((ρ_ y).inv ≫ y ◁ 𝟙 I) ≫ (ρ_ y).hom = 𝟙 y
    simp [I]
  have h1 : (1 : k) • 𝟙 y = ((χ g : kˣ) : k) • 𝟙 y := (one_smul k (𝟙 y)).trans
    (hR.symm.trans (h.trans ((map_smul _ _ _).trans (congrArg (((χ g : kˣ) : k) • ·) hL))))
  exact (smul_left_injective k (VecG.id_single_ne_zero (k := k) (ω := ω) g) h1).symm

end Charges

end Published3.CenterExcitationSanity
