import Canon.RepresentationTheory.HarishChandraBimodule.CharacterDModule
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
import Mathlib.CategoryTheory.Action
import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

universe v₁ v₃ u₁ u₃ w

open CategoryTheory MonoidalCategory MonoidalLeftAction Functor.LaxLeftLinear
  Functor.OplaxLeftLinear Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped MonoidalLeftAction

namespace RT.Witnesses.RepresentationTheory.HarishChandraBimodule.CharacterDModule

section Restrict

variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A] {B : Type u₃} [Category.{v₃} B]
  [MonoidalCategory B] (F : A ⥤ B) [F.Monoidal] {D : Type w} [Category.{v₃} D]
  [MonoidalLeftAction B D]

/-- An object of `D` seen in `res_F D`. -/
abbrev up (d : D) : RestrictAction F D := d

theorem res_actionObj (a : A) (d : D) : (a ⊙ₗ up F d : RestrictAction F D) = F.obj a ⊙ₗ d := rfl

theorem res_actionHomLeft {a a' : A} (f : a ⟶ a') (d : D) :
    (f ⊵ₗ up F d : a ⊙ₗ up F d ⟶ a' ⊙ₗ up F d) = F.map f ⊵ₗ d := rfl

theorem res_actionHomRight (a : A) {d d' : D} (f : d ⟶ d') :
    (a ⊴ₗ (show up F d ⟶ up F d' from f) : a ⊙ₗ up F d ⟶ a ⊙ₗ up F d') = F.obj a ⊴ₗ f := rfl

theorem res_assoc_hom (a a' : A) (d : D) :
    ((αₗ a a' (up F d)).hom : (a ⊗ a') ⊙ₗ up F d ⟶ a ⊙ₗ a' ⊙ₗ up F d) =
      (δ F a a' ⊵ₗ d) ≫ (αₗ (F.obj a) (F.obj a') d).hom := by
  simp
  rfl

theorem res_unit_hom (d : D) :
    ((λₗ[A] (up F d)).hom : 𝟙_ A ⊙ₗ up F d ⟶ up F d) = (η F ⊵ₗ d) ≫ (λₗ[B] d).hom := by
  simp
  rfl

end Restrict

section Helper

variable {C : Type*} [Category* C] [MonoidalCategory C] {D : Type*} [Category* D]
  {D' : Type*} [Category* D'] [MonoidalLeftAction C D] [MonoidalLeftAction C D']

/-- A left-linear structure from invertible lineators satisfying the lax axioms. -/
@[instance_reducible]
def leftLinearOfIso (G : D ⥤ D') (m : ∀ (c : C) (d : D), c ⊙ₗ G.obj d ≅ G.obj (c ⊙ₗ d))
    (h₁ : ∀ {c c' : C} (f : c ⟶ c') (d : D),
      f ⊵ₗ G.obj d ≫ (m c' d).hom = (m c d).hom ≫ G.map (f ⊵ₗ d))
    (h₂ : ∀ (c : C) {d d' : D} (f : d ⟶ d'),
      c ⊴ₗ G.map f ≫ (m c d').hom = (m c d).hom ≫ G.map (c ⊴ₗ f))
    (h₃ : ∀ (c c' : C) (d : D), (m (c ⊗ c') d).hom ≫ G.map (αₗ c c' d).hom =
      (αₗ c c' (G.obj d)).hom ≫ c ⊴ₗ (m c' d).hom ≫ (m c (c' ⊙ₗ d)).hom)
    (h₄ : ∀ d : D, (λₗ (G.obj d)).hom = (m (𝟙_ C) d).hom ≫ G.map (λₗ d).hom) :
    G.LeftLinear C where
  μₗ c d := (m c d).hom
  δₗ c d := (m c d).inv
  μₗ_naturality_left := h₁
  μₗ_naturality_right := h₂
  μₗ_associativity := h₃
  μₗ_unitality := h₄
  δₗ_naturality_left f d := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]; exact (h₁ f d).symm
  δₗ_naturality_right c _ _ f := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]; exact (h₂ c f).symm
  δₗ_associativity c c' d := by
    rw [← cancel_epi (m (c ⊗ c') d).hom, Iso.hom_inv_id_assoc, ← Category.assoc,
      ← Category.assoc, h₃]
    simp [← actionHomRight_comp]
  δₗ_unitality_inv d := by
    rw [← cancel_mono (m (𝟙_ C) d).hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Iso.inv_comp_eq, h₄]
    simp [← G.map_comp]
  μₗ_comp_δₗ c d := (m c d).hom_inv_id
  δₗ_comp_μₗ c d := (m c d).inv_hom_id

end Helper

section Regular

variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A] {B : Type u₃} [Category.{v₃} B]
  [MonoidalCategory B] (F : A ⥤ B) [F.Monoidal]

/-- `F` as a functor `A → res_F B`, the unit of `ind_F A = B`. -/
def unitFun : A ⥤ RestrictAction F B := F

/-- `F` is `A`-linear `A → res_F B`, with lineator the monoidal structure `μ` of `F`. -/
instance unitFun.leftLinear : (unitFun F).LeftLinear A :=
  leftLinearOfIso (unitFun F) (fun a x => Functor.Monoidal.μIso F a x)
    (fun f x => μ_natural_left F f x) (fun a _ _ f => μ_natural_right F a f)
    (fun a a' x => by
      change μ F _ _ ≫ F.map (α_ a a' x).hom =
        ((δ F a a' ▷ F.obj x) ≫ (α_ _ _ _).hom) ≫ F.obj a ◁ μ F a' x ≫ μ F a (a' ⊗ x)
      rw [Category.assoc, ← Functor.LaxMonoidal.associativity, ← comp_whiskerRight_assoc]
      simp)
    (fun x => by
      change (η F ▷ F.obj x) ≫ (λ_ _).hom = μ F _ _ ≫ F.map (λ_ x).hom
      simp)

theorem unitFun_μₗ (a x : A) : μₗ (unitFun F) a x = μ F a x := rfl

variable {E : Type u₃} [Category.{v₃} E] [MonoidalLeftAction B E]

/-- `b ↦ b ⊙ e`, the free `B`-module functor on `e`. -/
@[simps]
def actR (e : E) : B ⥤ E where
  obj b := b ⊙ₗ e
  map f := f ⊵ₗ e

/-- `b ↦ b ⊙ e` is `B`-linear, with lineator the inverse associator. -/
instance actR.leftLinear (e : E) : (actR (B := B) e).LeftLinear B :=
  leftLinearOfIso (actR e) (fun b b' => (αₗ b b' e).symm)
    (fun f b' => by
      change f ⊵ₗ (b' ⊙ₗ e) ≫ (αₗ _ b' e).inv = (αₗ _ b' e).inv ≫ (f ▷ b') ⊵ₗ e
      rw [whiskerRight_actionHomLeft]; simp)
    (fun b _ _ f => by
      change b ⊴ₗ (f ⊵ₗ e) ≫ (αₗ b _ e).inv = (αₗ b _ e).inv ≫ (b ◁ f) ⊵ₗ e
      rw [whiskerLeft_actionHomLeft, Iso.inv_hom_id_assoc])
    (fun b b' b'' => by
      change (αₗ (b ⊗ b') b'' e).inv ≫ (α_ b b' b'').hom ⊵ₗ e =
        (αₗ b b' (b'' ⊙ₗ e)).hom ≫ b ⊴ₗ (αₗ b' b'' e).inv ≫ (αₗ b (b' ⊗ b'') e).inv
      rw [Iso.inv_comp_eq, ← associator_actionHom_assoc]
      simp [← actionHomRight_comp_assoc])
    (fun b => by
      change (λₗ (b ⊙ₗ e)).hom = (αₗ (𝟙_ B) b e).inv ≫ (λ_ b).hom ⊵ₗ e
      simp)

section Kappa

variable (H : B ⥤ E) [H.LeftLinear B]

/-- A `B`-linear `H : B → E` is `b ↦ b ⊙ H 𝟙`: `H b → H(b ⊗ 𝟙) → b ⊙ H 𝟙`. -/
def kap (b : B) : H.obj b ⟶ b ⊙ₗ H.obj (𝟙_ B) := H.map (ρ_ b).inv ≫ δₗ H b (𝟙_ B)

/-- The inverse of `kap`. -/
def kapInv (b : B) : b ⊙ₗ H.obj (𝟙_ B) ⟶ H.obj b := μₗ H b (𝟙_ B) ≫ H.map (ρ_ b).hom

@[reassoc (attr := simp)]
theorem kap_kapInv (b : B) : kap H b ≫ kapInv H b = 𝟙 _ := by
  simp [kap, kapInv]

@[reassoc (attr := simp)]
theorem kapInv_kap (b : B) : kapInv H b ≫ kap H b = 𝟙 _ := by
  simp only [kap, kapInv, Category.assoc, ← H.map_comp_assoc, Iso.hom_inv_id, H.map_id,
    Category.id_comp]
  exact Functor.LeftLinear.μₗ_comp_δₗ H b (𝟙_ B)

instance (b : B) : IsIso (kap H b) := ⟨kapInv H b, kap_kapInv H b, kapInv_kap H b⟩

@[reassoc]
theorem kap_natural {b b' : B} (f : b ⟶ b') :
    H.map f ≫ kap H b' = kap H b ≫ f ⊵ₗ H.obj (𝟙_ B) := by
  change H.map f ≫ H.map (ρ_ b').inv ≫ δₗ H b' (𝟙_ B) =
    (H.map (ρ_ b).inv ≫ δₗ H b (𝟙_ B)) ≫ f ⊵ₗ H.obj (𝟙_ B)
  rw [Category.assoc, ← δₗ_naturality_left, ← H.map_comp_assoc, ← H.map_comp_assoc]
  congr 2
  exact (rightUnitor_inv_naturality f)

theorem kap_linear (b y : B) :
    μₗ H b y ≫ kap H (b ⊙ₗ y) = (b ⊴ₗ kap H y) ≫ (αₗ b y (H.obj (𝟙_ B))).inv := by
  unfold kap
  rw [← cancel_mono (αₗ b y (H.obj (𝟙_ B))).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  erw [δₗ_associativity]
  have hh : (ρ_ (b ⊙ₗ y)).inv ≫ (αₗ b y (𝟙_ B)).hom = b ⊴ₗ (ρ_ y).inv := by
    change (ρ_ (b ⊗ y)).inv ≫ (α_ b y _).hom = b ◁ (ρ_ y).inv
    simp
  rw [← H.map_comp_assoc, hh, ← μₗ_naturality_right_assoc]
  erw [Functor.LeftLinear.μₗ_comp_δₗ_assoc]
  rw [actionHomRight_comp]

@[reassoc]
theorem kapInv_natural {b b' : B} (f : b ⟶ b') :
    f ⊵ₗ H.obj (𝟙_ B) ≫ kapInv H b' = kapInv H b ≫ H.map f := by
  rw [← cancel_epi (kap H b), ← kap_natural_assoc]
  simp

theorem kapInv_linear (b y : B) :
    (αₗ b y (H.obj (𝟙_ B))).inv ≫ kapInv H (b ⊙ₗ y) = (b ⊴ₗ kapInv H y) ≫ μₗ H b y := by
  rw [← cancel_epi (b ⊴ₗ kap H y), ← reassoc_of% kap_linear H]
  simp only [kap_kapInv, Category.comp_id, ← actionHomRight_comp_assoc, Category.id_comp,
    actionHomRight_id]

end Kappa

variable {H₁ H₂ : B ⥤ E} [H₁.LeftLinear B] [H₂.LeftLinear B]

/-- The `B`-linear transformation `H₁ → H₂` determined by `φ : H₁ 𝟙 → H₂ 𝟙`. -/
@[simps]
def extNat (φ : H₁.obj (𝟙_ B) ⟶ H₂.obj (𝟙_ B)) : H₁ ⟶ H₂ where
  app b := kap H₁ b ≫ b ⊴ₗ φ ≫ kapInv H₂ b
  naturality {b b'} f := by
    rw [reassoc_of% kap_natural H₁ f, ← action_exchange_assoc, kapInv_natural]
    simp

theorem extNat_linear (φ : H₁.obj (𝟙_ B) ⟶ H₂.obj (𝟙_ B)) (b y : B) :
    μₗ H₁ b y ≫ (extNat φ).app (b ⊙ₗ y) = (b ⊴ₗ (extNat φ).app y) ≫ μₗ H₂ b y := by
  have hn : (αₗ b y (H₁.obj (𝟙_ B))).inv ≫ (b ⊙ₗ y) ⊴ₗ φ =
      b ⊴ₗ y ⊴ₗ φ ≫ (αₗ b y (H₂.obj (𝟙_ B))).inv := by
    simp
  simp only [extNat_app, reassoc_of% kap_linear H₁, actionHomRight_comp_assoc]
  rw [reassoc_of% hn, kapInv_linear]

theorem eq_extNat (τ : H₁ ⟶ H₂)
    (hτ : ∀ b y : B, μₗ H₁ b y ≫ τ.app (b ⊙ₗ y) = (b ⊴ₗ τ.app y) ≫ μₗ H₂ b y) :
    τ = extNat (τ.app (𝟙_ B)) := by
  ext b
  rw [extNat_app, kap, kapInv, Category.assoc, ← reassoc_of% (hτ b (𝟙_ B)),
    Functor.LeftLinear.δₗ_comp_μₗ_assoc]
  have := τ.naturality (ρ_ b).inv
  erw [reassoc_of% this]
  simp [← H₂.map_comp]

theorem extNat_comp (φ : H₁.obj (𝟙_ B) ⟶ H₂.obj (𝟙_ B)) {H₃ : B ⥤ E} [H₃.LeftLinear B]
    (ψ : H₂.obj (𝟙_ B) ⟶ H₃.obj (𝟙_ B)) : extNat φ ≫ extNat ψ = extNat (φ ≫ ψ) := by
  ext b
  simp [actionHomRight_comp]

theorem extNat_id : extNat (𝟙 (H₁.obj (𝟙_ B))) = 𝟙 H₁ := by
  ext b
  simp

section Lift

variable (G : A ⥤ RestrictAction F E) [G.LeftLinear A]

/-- `G` read as an `E`-valued functor. -/
def Gd : A ⥤ E := G

/-- The lineator of `G`, read in `E`: `F a ⊙ G x → G (a ⊗ x)`. -/
def μd (a x : A) : F.obj a ⊙ₗ (Gd F G).obj x ⟶ (Gd F G).obj (a ⊗ x) := μₗ G a x

/-- The inverse lineator of `G`, read in `E`. -/
def δd (a x : A) : (Gd F G).obj (a ⊗ x) ⟶ F.obj a ⊙ₗ (Gd F G).obj x := δₗ G a x

@[reassoc (attr := simp)]
theorem μd_δd (a x : A) : μd F G a x ≫ δd F G a x = 𝟙 _ :=
  Functor.LeftLinear.μₗ_comp_δₗ G a x

@[reassoc (attr := simp)]
theorem δd_μd (a x : A) : δd F G a x ≫ μd F G a x = 𝟙 _ :=
  Functor.LeftLinear.δₗ_comp_μₗ G a x

@[reassoc]
theorem μd_natural_left {a a' : A} (f : a ⟶ a') (x : A) :
    F.map f ⊵ₗ (Gd F G).obj x ≫ μd F G a' x = μd F G a x ≫ (Gd F G).map (f ▷ x) :=
  μₗ_naturality_left G f x

@[reassoc]
theorem μd_natural_right (a : A) {x x' : A} (f : x ⟶ x') :
    F.obj a ⊴ₗ (Gd F G).map f ≫ μd F G a x' = μd F G a x ≫ (Gd F G).map (a ◁ f) :=
  μₗ_naturality_right G a f

@[reassoc]
theorem μd_assoc (a a' x : A) :
    μd F G (a ⊗ a') x ≫ (Gd F G).map (α_ a a' x).hom =
      δ F a a' ⊵ₗ (Gd F G).obj x ≫ (αₗ (F.obj a) (F.obj a') ((Gd F G).obj x)).hom ≫
        F.obj a ⊴ₗ μd F G a' x ≫ μd F G a (a' ⊗ x) := by
  have h := μₗ_associativity G a a' x
  rw [res_assoc_hom F (D := E) a a' (G.obj x)] at h
  exact h.trans (Category.assoc _ _ _)

/-- `F a ⊙ G 𝟙 ≅ G (a ⊗ 𝟙) ≅ G a`. -/
@[simps]
def liftIsoApp (a : A) : F.obj a ⊙ₗ (Gd F G).obj (𝟙_ A) ≅ (Gd F G).obj a where
  hom := μd F G a (𝟙_ A) ≫ (Gd F G).map (ρ_ a).hom
  inv := (Gd F G).map (ρ_ a).inv ≫ δd F G a (𝟙_ A)
  hom_inv_id := by
    rw [Category.assoc, ← Functor.map_comp_assoc, Iso.hom_inv_id]
    erw [CategoryTheory.Functor.map_id]
    simp
  inv_hom_id := by
    rw [Category.assoc, δd_μd_assoc, ← Functor.map_comp, Iso.inv_hom_id]
    erw [CategoryTheory.Functor.map_id]

/-- The isomorphism `unit ⋙ H ≅ G` of the lift, `H = (− ⊙ G 𝟙)`. -/
def liftIso : F ⋙ actR (B := B) (E := E) ((Gd F G).obj (𝟙_ A)) ≅ Gd F G :=
  NatIso.ofComponents (fun a => liftIsoApp F G a)
    (fun {a a'} f => by
      change F.map f ⊵ₗ _ ≫ μd F G a' (𝟙_ A) ≫ (Gd F G).map (ρ_ a').hom =
        (μd F G a (𝟙_ A) ≫ (Gd F G).map (ρ_ a).hom) ≫ (Gd F G).map f
      rw [μd_natural_left_assoc, ← Functor.map_comp, rightUnitor_naturality, Functor.map_comp,
        Category.assoc])

theorem liftIso_compat (a x : A) :
    μₗ (actR (B := B) (E := E) ((Gd F G).obj (𝟙_ A))) (F.obj a) ((unitFun F).obj x) ≫
        (actR (B := B) (E := E) ((Gd F G).obj (𝟙_ A))).map (μₗ (unitFun F) a x) ≫
          (liftIso F G).hom.app (a ⊙ₗ x) =
      (F.obj a ⊴ₗ (liftIso F G).hom.app x) ≫ μd F G a x := by
  change (αₗ (F.obj a) (F.obj x) ((Gd F G).obj (𝟙_ A))).inv ≫ (μ F a x ⊵ₗ _) ≫
      μd F G (a ⊗ x) (𝟙_ A) ≫ (Gd F G).map (ρ_ (a ⊗ x)).hom =
    F.obj a ⊴ₗ (μd F G x (𝟙_ A) ≫ (Gd F G).map (ρ_ x).hom) ≫ μd F G a x
  rw [rightUnitor_tensor_hom, Functor.map_comp, μd_assoc_assoc, ← comp_actionHomLeft_assoc,
    Functor.Monoidal.μ_δ, id_actionHomLeft, Category.id_comp, Iso.inv_hom_id_assoc,
    ← μd_natural_right, actionHomRight_comp_assoc]

end Lift

section Unique

@[reassoc]
theorem kap_F (H : B ⥤ E) [H.LeftLinear B] (a : A) :
    kap H (F.obj a) ≫ F.obj a ⊴ₗ H.map (ε F) =
      H.map (F.map (ρ_ a).inv ≫ δ F a (𝟙_ A)) ≫ δₗ H (F.obj a) (F.obj (𝟙_ A)) := by
  unfold kap
  rw [Category.assoc, ← δₗ_naturality_right, ← H.map_comp_assoc]
  congr 2
  change (ρ_ (F.obj a)).inv ≫ F.obj a ◁ ε F = _
  simp

theorem kapInv_F (H : B ⥤ E) [H.LeftLinear B] (a : A) :
    F.obj a ⊴ₗ H.map (η F) ≫ kapInv H (F.obj a) =
      μₗ H (F.obj a) (F.obj (𝟙_ A)) ≫ H.map (μ F a (𝟙_ A) ≫ F.map (ρ_ a).hom) := by
  unfold kapInv
  rw [μₗ_naturality_right_assoc, ← H.map_comp]
  congr 2
  change F.obj a ◁ η F ≫ (ρ_ (F.obj a)).hom = _
  simp

variable (θ : F ⋙ H₁ ≅ F ⋙ H₂)

/-- `H₁ 𝟙 → H₁ (F 𝟙) → H₂ (F 𝟙) → H₂ 𝟙`, the value at `𝟙` of the lifted isomorphism. -/
def phi : H₁.obj (𝟙_ B) ⟶ H₂.obj (𝟙_ B) := H₁.map (ε F) ≫ θ.hom.app (𝟙_ A) ≫ H₂.map (η F)

omit [MonoidalLeftAction B E] [H₁.LeftLinear B] [H₂.LeftLinear B] in
theorem phi_comp_phi_symm : phi F θ ≫ phi F θ.symm = 𝟙 _ := by
  simp [phi, ← H₂.map_comp_assoc]

/-- The `B`-linear isomorphism `H₁ ≅ H₂` lifting `θ`. -/
@[simps]
def liftIsoB : H₁ ≅ H₂ where
  hom := extNat (phi F θ)
  inv := extNat (phi F θ.symm)
  hom_inv_id := by rw [extNat_comp, phi_comp_phi_symm, extNat_id]
  inv_hom_id := by
    have h := phi_comp_phi_symm F θ.symm
    rw [Iso.symm_symm_eq] at h
    rw [extNat_comp, h, extNat_id]

theorem liftIsoB_app (a : A)
    (h : μₗ H₁ (F.obj a) (F.obj (𝟙_ A)) ≫ H₁.map (μ F a (𝟙_ A)) ≫ θ.hom.app (a ⊗ 𝟙_ A) =
      (F.obj a ⊴ₗ θ.hom.app (𝟙_ A)) ≫ μₗ H₂ (F.obj a) (F.obj (𝟙_ A)) ≫
        H₂.map (μ F a (𝟙_ A))) :
    (extNat (phi F θ)).app (F.obj a) = θ.hom.app a := by
  rw [extNat_app, phi, actionHomRight_comp, actionHomRight_comp]
  simp only [Category.assoc]
  rw [kap_F_assoc, kapInv_F, H₂.map_comp, ← reassoc_of% h,
    Functor.LeftLinear.δₗ_comp_μₗ_assoc, ← H₁.map_comp_assoc]
  simp only [Category.assoc, Functor.Monoidal.δ_μ, Category.comp_id]
  have hn := θ.hom.naturality (ρ_ a).inv
  erw [reassoc_of% hn]
  simp [← H₂.map_comp, ← F.map_comp]

theorem liftIsoB_unique (θ' : H₁ ≅ H₂)
    (h : Functor.isoWhiskerLeft (unitFun F) θ' = θ)
    (hl : ∀ (b y : B), μₗ H₁ b y ≫ θ'.hom.app (b ⊙ₗ y) = (b ⊴ₗ θ'.hom.app y) ≫ μₗ H₂ b y) :
    θ' = liftIsoB F θ := by
  ext1
  rw [eq_extNat θ'.hom hl, liftIsoB_hom]
  congr 1
  have h1 : θ'.hom.app (F.obj (𝟙_ A)) = θ.hom.app (𝟙_ A) := by
    rw [← h]; rfl
  rw [phi, ← h1, θ'.hom.naturality_assoc, ← H₂.map_comp]
  simp

end Unique

/-- `ind_F A = B`: `B` with its regular action and the unit `F : A → res_F B` is the induction of
the regular `A`-module category `A` along a monoidal functor `F : A → B`. -/
def regularInduction : Induction F A B where
  unit := unitFun F
  exists_lift E _ _ G _ := ⟨actR (B := B) (E := E) ((Gd F G).obj (𝟙_ A)), inferInstance,
    liftIso F G, liftIso_compat F G⟩
  unique_lift E _ _ H₁ H₂ _ _ θ hθ := ⟨liftIsoB F θ,
    ⟨fun b y => extNat_linear _ b y, by
      ext a
      exact liftIsoB_app F θ a (hθ a (𝟙_ A))⟩,
    fun θ' ⟨hl, h⟩ => liftIsoB_unique F θ θ' h hl⟩

end Regular

open Polynomial in
/-- `ind_f QCoh(𝔸¹_ℚ) = QCoh(Spec ℚ)` for the origin `f : Spec ℚ → 𝔸¹_ℚ`: the regular
`ℚ[X]`-module category `ModuleCat ℚ[X]` induced along `f^* = ℚ ⊗_{ℚ[X]} − : ModuleCat ℚ[X] →
ModuleCat ℚ` (`X ↦ 0`) is `ModuleCat ℚ` with its regular action, the unit being `f^*`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §3.1.1, prose (p. 18).
Catalogue: rt-con-restriction-induction-functors-res-f-ind-f-module-categories. -/
noncomputable def originInduction :
    Induction (ModuleCat.extendScalars (evalRingHom (0 : ℚ))) (ModuleCat.{0} ℚ[X])
      (ModuleCat.{0} ℚ) :=
  regularInduction _

section Horocycle

/-- `SL₂(𝔽₂)`. -/
abbrev SL2F2 := Matrix.SpecialLinearGroup (Fin 2) (ZMod 2)

/-- The unipotent `[[1,1],[0,1]]`. -/
def unipotentU : SL2F2 := ⟨!![1, 1; 0, 1], by decide⟩

/-- The Weyl element `[[0,1],[1,0]]`. -/
def weylS : SL2F2 := ⟨!![0, 1; 1, 0], by decide⟩

/-- The Borel of `SL₂(𝔽₂)`, equal to its unipotent radical `⟨[[1,1],[0,1]]⟩`. -/
def borelSL2 : Subgroup SL2F2 := Subgroup.zpowers unipotentU

/-- The flag variety's points `B = G/B = ℙ¹(𝔽₂)`. -/
abbrev FlagSL2 := SL2F2 ⧸ borelSL2

/-- The points of `G`, acted on by conjugation. -/
@[ext] structure ConjSL2 where
  /-- The group element. -/
  val : SL2F2

instance : MulAction SL2F2 ConjSL2 where
  smul h g := ⟨h * g.val * h⁻¹⟩
  one_smul g := by ext1; show 1 * g.val * 1⁻¹ = g.val; group
  mul_smul h k g := by
    ext1; show h * k * g.val * (h * k)⁻¹ = h * (k * g.val * k⁻¹) * h⁻¹; group

/-- The points of `G × B`, with `h • (g, x) = (h g h⁻¹, h x)`. -/
@[ext] structure GBSL2 where
  /-- The `G` coordinate. -/
  g : SL2F2
  /-- The `B` coordinate. -/
  x : FlagSL2

instance : MulAction SL2F2 GBSL2 where
  smul h p := ⟨h * p.g * h⁻¹, h • p.x⟩
  one_smul p := by
    refine GBSL2.ext ?_ ?_
    · show 1 * p.g * 1⁻¹ = p.g; group
    · exact one_smul _ p.x
  mul_smul h k p := by
    refine GBSL2.ext ?_ ?_
    · show h * k * p.g * (h * k)⁻¹ = h * (k * p.g * k⁻¹) * h⁻¹; group
    · exact mul_smul h k p.x

/-- `pr (g, x) = g`. -/
def horoPr (p : GBSL2) : ConjSL2 := ⟨p.g⟩

/-- `f (g, x) = (g x, x)`. -/
def horoF (p : GBSL2) : FlagSL2 × FlagSL2 := (p.g • p.x, p.x)

theorem horoPr_smul (h : SL2F2) (p : GBSL2) : horoPr (h • p) = h • horoPr p := rfl

theorem horoF_smul (h : SL2F2) (p : GBSL2) : horoF (h • p) = h • horoF p := by
  show ((h * p.g * h⁻¹) • h • p.x, h • p.x) = (h • p.g • p.x, h • p.x)
  rw [smul_smul, smul_smul, inv_mul_cancel_right]

/-- The functor of action groupoids along an equivariant map. -/
def mapAct {G : Type} [Group G] {X Z : Type} [MulAction G X] [MulAction G Z] (φ : X → Z)
    (hφ : ∀ (g : G) (x : X), φ (g • x) = g • φ x) :
    ActionCategory G X ⥤ ActionCategory G Z where
  obj p := ActionCategory.objEquiv G Z (φ p.back)
  map {p q} m := ⟨m.val, by
    have := m.property
    show m.val • φ p.back = φ q.back
    rw [← hφ]; congr 1⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `G`-equivariant sheaves of `ℚ`-vector spaces on a finite `G`-set `X`. -/
abbrev EqSh (X : Type) [MulAction SL2F2 X] := ActionCategory SL2F2 X ⥤ ModuleCat.{0} ℚ

/-- `pr` on action groupoids. -/
def horoPrA : ActionCategory SL2F2 GBSL2 ⥤ ActionCategory SL2F2 ConjSL2 :=
  mapAct horoPr horoPr_smul

/-- `f` on action groupoids. -/
def horoFA : ActionCategory SL2F2 GBSL2 ⥤ ActionCategory SL2F2 (FlagSL2 × FlagSL2) :=
  mapAct horoF horoF_smul

theorem card_SL2F2 : Fintype.card SL2F2 = 6 := by decide

theorem weylS_not_mem_borelSL2 : weylS ∉ borelSL2 := by
  rintro ⟨k, hk⟩
  have h2 : unipotentU ^ (2 : ℤ) = 1 := by decide
  simp only at hk
  rw [zpow_eq_zpow_emod k h2] at hk
  rcases Int.emod_two_eq k with h | h <;> rw [h] at hk <;> revert hk <;> decide

/-- `B = ℙ¹(𝔽₂)` is not a point: the flags `B` and `sB` differ. -/
theorem flagSL2_one_ne_weylS : (QuotientGroup.mk 1 : FlagSL2) ≠ QuotientGroup.mk weylS := by
  rw [Ne, QuotientGroup.eq, inv_one, one_mul]
  exact weylS_not_mem_borelSL2

/-- The horocycle correspondence `G ←pr– G × B –f→ Y` of `G = SL₂(𝔽₂)` on its finite sets of
`𝔽₂`-points (`B = ℙ¹(𝔽₂)`, `Y = G/U × G/U`, `f(g, x) = (g x, x)`, `dim B = 1`), with
`G`-equivariant sheaves of `ℚ`-vector spaces in place of the equivariant derived categories:
`f^*` is restriction along `f` with right adjoint `f_*` the right Kan extension, `pr_! = pr_*`
is the left Kan extension along `pr` with right adjoint `pr^! = pr^*` the restriction.
See more: Bezrukavnikov–Finkelberg–Ostrik, Character D-modules via Drinfeld center of
Harish-Chandra bimodules, §2.5, unnumbered (p. 7); finite-field shadow.
Catalogue: rt-con-functor-h-triangulated-category-character-d-modules. -/
noncomputable def sl2F2Horocycle :
    HorocycleCorrespondence (EqSh (FlagSL2 × FlagSL2)) (EqSh GBSL2) (EqSh ConjSL2) where
  pullF := (Functor.whiskeringLeft _ _ _).obj horoFA
  pushF := horoFA.ran
  pushPr := horoPrA.lan
  shriekPr := (Functor.whiskeringLeft _ _ _).obj horoPrA
  adjF := horoFA.ranAdjunction _
  adjPr := horoPrA.lanAdjunction _
  dimB := 1

end Horocycle

end RT.Witnesses.RepresentationTheory.HarishChandraBimodule.CharacterDModule
