import Canon.RepresentationTheory.GeometricLanglands.ArthurInduction
import Canon.RepresentationTheory.GeometricLanglands.ArthurInduction.Sanity
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.RepresentationTheory.Rep.Basic
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalRightAction

namespace RT.Witnesses.RepresentationTheory.GeometricLanglands.ArthurInduction

/-- `Rep ℚ μ₂`: the representations of `ℤ/2` over `ℚ`, the `1`-categorical shadow of `H_Ǧ`. -/
abbrev RepMu2 := Rep.{0} ℚ (Multiplicative (ZMod 2))

/-- The tensor product bifunctor `Rep ℚ μ₂ × Rep ℚ μ₂ → Rep ℚ μ₂`, `(v, n) ↦ v ⊗ n`, balanced by
the associator `(v ⊗ w) ⊗ n ≅ v ⊗ (w ⊗ n)`: the balancing is natural and compatible with the
associativity and unit constraints. -/
noncomputable def repBalanced :
    { β : ∀ v w n : RepMu2, (v ⊗ w) ⊗ n ≅ v ⊗ (w ⊗ n) //
      (∀ {v v' w w' n n' : RepMu2} (f : v ⟶ v') (g : w ⟶ w') (h : n ⟶ n'),
        ((f ⊗ₘ g) ⊗ₘ h) ≫ (β v' w' n').hom = (β v w n).hom ≫ (f ⊗ₘ (g ⊗ₘ h))) ∧
      (∀ v w x n : RepMu2,
        (α_ v w x).hom ▷ n ≫ (β v (w ⊗ x) n).hom ≫ v ◁ (α_ w x n).hom =
          (β (v ⊗ w) x n).hom ≫ (β v w (x ⊗ n)).hom) ∧
      (∀ v n : RepMu2,
        (β v (𝟙_ RepMu2) n).hom ≫ v ◁ (λ_ n).hom = (ρ_ v).hom ▷ n) } :=
  ⟨fun v w n => α_ v w n,
    fun f g h => MonoidalCategory.associator_naturality f g h,
    fun v w x n => MonoidalCategory.pentagon v w x n,
    fun v n => MonoidalCategory.triangle v n⟩

noncomputable section UnitTensor

universe v₁ v₂ u₁ u₂

/-- A bifunctor `C × C → E` (in curried form), coherently balanced over the monoidal category `C`
acting on itself from the right and from the left. -/
structure TensorBalanced (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C]
    (E : Type u₂) [Category.{v₂} E] where
  /-- The bifunctor. -/
  bifunctor : C ⥤ C ⥤ E
  /-- The balancing `F(v ⊗ w, n) ≅ F(v, w ⊗ n)`. -/
  balancing (v w n : C) : (bifunctor.obj (v ⊗ w)).obj n ≅ (bifunctor.obj v).obj (w ⊗ n)
  balancing_left {v v' : C} (f : v ⟶ v') (w n : C) :
    (bifunctor.map (f ▷ w)).app n ≫ (balancing v' w n).hom =
      (balancing v w n).hom ≫ (bifunctor.map f).app (w ⊗ n)
  balancing_middle (v : C) {w w' : C} (g : w ⟶ w') (n : C) :
    (bifunctor.map (v ◁ g)).app n ≫ (balancing v w' n).hom =
      (balancing v w n).hom ≫ (bifunctor.obj v).map (g ▷ n)
  balancing_right (v w : C) {n n' : C} (h : n ⟶ n') :
    (bifunctor.obj (v ⊗ w)).map h ≫ (balancing v w n').hom =
      (balancing v w n).hom ≫ (bifunctor.obj v).map (w ◁ h)
  balancing_assoc (v w x n : C) :
    (bifunctor.map (α_ v w x).hom).app n ≫ (balancing v (w ⊗ x) n).hom ≫
        (bifunctor.obj v).map (α_ w x n).hom =
      (balancing (v ⊗ w) x n).hom ≫ (balancing v w (x ⊗ n)).hom
  balancing_unit (v n : C) :
    (balancing v (𝟙_ C) n).hom ≫ (bifunctor.obj v).map (λ_ n).hom =
      (bifunctor.map (ρ_ v).hom).app n

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {E : Type u₂} [Category.{v₂} E]

/-- A morphism of balanced bifunctors: a natural transformation compatible with the balancings. -/
@[ext]
structure TensorBalanced.Hom (F G : TensorBalanced C E) where
  /-- The natural transformation. -/
  natTrans : F.bifunctor ⟶ G.bifunctor
  comm (v w n : C) :
    (F.balancing v w n).hom ≫ (natTrans.app v).app (w ⊗ n) =
      (natTrans.app (v ⊗ w)).app n ≫ (G.balancing v w n).hom

instance : Category.{max u₁ v₂} (TensorBalanced C E) where
  Hom F G := TensorBalanced.Hom F G
  id F :=
    { natTrans := 𝟙 F.bifunctor
      comm := fun v w n => by simp }
  comp a b :=
    { natTrans := a.natTrans ≫ b.natTrans
      comm := fun v w n => by
        change _ ≫ (a.natTrans.app v).app (w ⊗ n) ≫ (b.natTrans.app v).app (w ⊗ n) =
          ((a.natTrans.app (v ⊗ w)).app n ≫ (b.natTrans.app (v ⊗ w)).app n) ≫ _
        rw [← Category.assoc, a.comm, Category.assoc, b.comm, Category.assoc] }
  id_comp a := TensorBalanced.Hom.ext (Category.id_comp a.natTrans)
  comp_id a := TensorBalanced.Hom.ext (Category.comp_id a.natTrans)
  assoc a b c := TensorBalanced.Hom.ext (Category.assoc a.natTrans b.natTrans c.natTrans)

/-- An isomorphism of bifunctors compatible with the balancings is one of balanced bifunctors. -/
def tensorBalancedIso {F G : TensorBalanced C E} (i : F.bifunctor ≅ G.bifunctor)
    (h : ∀ v w n : C, (F.balancing v w n).hom ≫ (i.hom.app v).app (w ⊗ n) =
      (i.hom.app (v ⊗ w)).app n ≫ (G.balancing v w n).hom) : F ≅ G where
  hom := ⟨i.hom, h⟩
  inv := ⟨i.inv, fun v w n => by
    have h1 : (i.hom.app v).app (w ⊗ n) ≫ (i.inv.app v).app (w ⊗ n) = 𝟙 _ :=
      congrArg (fun t : F.bifunctor ⟶ F.bifunctor => (t.app v).app (w ⊗ n)) i.hom_inv_id
    have h2 : (i.inv.app (v ⊗ w)).app n ≫ (i.hom.app (v ⊗ w)).app n = 𝟙 _ :=
      congrArg (fun t : G.bifunctor ⟶ G.bifunctor => (t.app (v ⊗ w)).app n) i.inv_hom_id
    calc (G.balancing v w n).hom ≫ (i.inv.app v).app (w ⊗ n)
        = ((i.inv.app (v ⊗ w)).app n ≫ (i.hom.app (v ⊗ w)).app n) ≫
            (G.balancing v w n).hom ≫ (i.inv.app v).app (w ⊗ n) := by
          rw [h2, Category.id_comp]
      _ = (i.inv.app (v ⊗ w)).app n ≫ ((i.hom.app (v ⊗ w)).app n ≫
            (G.balancing v w n).hom) ≫ (i.inv.app v).app (w ⊗ n) := by
          simp only [Category.assoc]
      _ = (i.inv.app (v ⊗ w)).app n ≫ (F.balancing v w n).hom := by
          rw [← h v w n, Category.assoc, h1, Category.comp_id]⟩
  hom_inv_id := TensorBalanced.Hom.ext i.hom_inv_id
  inv_hom_id := TensorBalanced.Hom.ext i.inv_hom_id

/-- The bifunctor `(v, n) ↦ G(v ⊗ n)`. -/
def tensorBifunctor (G : C ⥤ E) : C ⥤ C ⥤ E where
  obj v :=
    { obj := fun n => G.obj (v ⊗ n)
      map := fun h => G.map (v ◁ h)
      map_id := fun n => by
        change G.map (v ◁ 𝟙 n) = 𝟙 (G.obj (v ⊗ n))
        rw [MonoidalCategory.whiskerLeft_id, G.map_id]
      map_comp := fun h k => by
        change G.map (v ◁ (h ≫ k)) = G.map (v ◁ h) ≫ G.map (v ◁ k)
        rw [MonoidalCategory.whiskerLeft_comp, G.map_comp] }
  map {v v'} f :=
    { app := fun n => G.map (f ▷ n)
      naturality := fun n n' h => by
        change G.map (v ◁ h) ≫ G.map (f ▷ n') = G.map (f ▷ n) ≫ G.map (v' ◁ h)
        rw [← G.map_comp, ← G.map_comp, MonoidalCategory.whisker_exchange] }
  map_id v := by
    ext n
    change G.map (𝟙 v ▷ n) = 𝟙 (G.obj (v ⊗ n))
    rw [MonoidalCategory.id_whiskerRight, G.map_id]
  map_comp f g := by
    ext n
    change G.map ((f ≫ g) ▷ n) = G.map (f ▷ n) ≫ G.map (g ▷ n)
    rw [MonoidalCategory.comp_whiskerRight, G.map_comp]

/-- The bifunctor `(v, n) ↦ G(v ⊗ n)`, balanced by the associator. -/
def tensorBalancedOf (G : C ⥤ E) : TensorBalanced C E where
  bifunctor := tensorBifunctor G
  balancing v w n := G.mapIso (α_ v w n)
  balancing_left {v v'} f w n := by
    change G.map ((f ▷ w) ▷ n) ≫ G.map (α_ v' w n).hom =
      G.map (α_ v w n).hom ≫ G.map (f ▷ (w ⊗ n))
    rw [← G.map_comp, ← G.map_comp, MonoidalCategory.associator_naturality_left]
  balancing_middle v {w w'} g n := by
    change G.map ((v ◁ g) ▷ n) ≫ G.map (α_ v w' n).hom =
      G.map (α_ v w n).hom ≫ G.map (v ◁ (g ▷ n))
    rw [← G.map_comp, ← G.map_comp, MonoidalCategory.associator_naturality_middle]
  balancing_right v w {n n'} h := by
    change G.map ((v ⊗ w) ◁ h) ≫ G.map (α_ v w n').hom =
      G.map (α_ v w n).hom ≫ G.map (v ◁ (w ◁ h))
    rw [← G.map_comp, ← G.map_comp, MonoidalCategory.associator_naturality_right]
  balancing_assoc v w x n := by
    change G.map ((α_ v w x).hom ▷ n) ≫ G.map (α_ v (w ⊗ x) n).hom ≫
        G.map (v ◁ (α_ w x n).hom) =
      G.map (α_ (v ⊗ w) x n).hom ≫ G.map (α_ v w (x ⊗ n)).hom
    rw [← G.map_comp, ← G.map_comp, ← G.map_comp, MonoidalCategory.pentagon]
  balancing_unit v n := by
    change G.map (α_ v (𝟙_ C) n).hom ≫ G.map (v ◁ (λ_ n).hom) = G.map ((ρ_ v).hom ▷ n)
    rw [← G.map_comp, MonoidalCategory.triangle]

variable (C E) in
/-- Restriction along the tensor product: `G ↦ ((v, n) ↦ G(v ⊗ n))`. -/
def precompTensor : (C ⥤ E) ⥤ TensorBalanced C E where
  obj G := tensorBalancedOf G
  map {G G'} τ :=
    { natTrans :=
        { app := fun v =>
            { app := fun n => τ.app (v ⊗ n)
              naturality := fun _ _ h => τ.naturality (v ◁ h) }
          naturality := fun _ _ f => by
            ext n
            exact τ.naturality (f ▷ n) }
      comm := fun v w n => τ.naturality (α_ v w n).hom }
  map_id G := TensorBalanced.Hom.ext (by
    ext v n
    rfl)
  map_comp τ σ := TensorBalanced.Hom.ext (by
    ext v n
    rfl)

variable (C E) in
/-- Evaluation of the first variable at the unit: `F ↦ F(𝟙, -)`. -/
def evalUnit : TensorBalanced C E ⥤ (C ⥤ E) where
  obj F := F.bifunctor.obj (𝟙_ C)
  map a := a.natTrans.app (𝟙_ C)
  map_id _ := rfl
  map_comp _ _ := rfl

theorem bifunctor_map_app_comp (B : C ⥤ C ⥤ E) {a b c : C} (f : a ⟶ b) (g : b ⟶ c) (n : C) :
    (B.map f).app n ≫ (B.map g).app n = (B.map (f ≫ g)).app n := by
  rw [B.map_comp, NatTrans.comp_app]

/-- `F(v, n) ≅ F(𝟙 ⊗ v, n) ≅ F(𝟙, v ⊗ n)`. -/
def balancedUnitIso (F : TensorBalanced C E) (v n : C) :
    (F.bifunctor.obj v).obj n ≅ (F.bifunctor.obj (𝟙_ C)).obj (v ⊗ n) :=
  (F.bifunctor.mapIso (λ_ v).symm).app n ≪≫ F.balancing (𝟙_ C) v n

theorem balancedUnitIso_right (F : TensorBalanced C E) (v : C) {n n' : C} (h : n ⟶ n') :
    (F.bifunctor.obj v).map h ≫ (F.bifunctor.map (λ_ v).inv).app n' ≫
        (F.balancing (𝟙_ C) v n').hom =
      ((F.bifunctor.map (λ_ v).inv).app n ≫ (F.balancing (𝟙_ C) v n).hom) ≫
        (F.bifunctor.obj (𝟙_ C)).map (v ◁ h) := by
  rw [← Category.assoc, (F.bifunctor.map (λ_ v).inv).naturality h, Category.assoc,
    F.balancing_right (𝟙_ C) v h, Category.assoc]

theorem balancedUnitIso_left (F : TensorBalanced C E) {v v' : C} (f : v ⟶ v') (n : C) :
    (F.bifunctor.map f).app n ≫ (F.bifunctor.map (λ_ v').inv).app n ≫
        (F.balancing (𝟙_ C) v' n).hom =
      ((F.bifunctor.map (λ_ v).inv).app n ≫ (F.balancing (𝟙_ C) v n).hom) ≫
        (F.bifunctor.obj (𝟙_ C)).map (f ▷ n) := by
  rw [Category.assoc, ← F.balancing_middle (𝟙_ C) f n, ← Category.assoc, ← Category.assoc,
    bifunctor_map_app_comp, bifunctor_map_app_comp, MonoidalCategory.leftUnitor_inv_naturality]

theorem balancedUnitIso_balancing (F : TensorBalanced C E) (v w n : C) :
    (F.balancing v w n).hom ≫ (F.bifunctor.map (λ_ v).inv).app (w ⊗ n) ≫
        (F.balancing (𝟙_ C) v (w ⊗ n)).hom =
      ((F.bifunctor.map (λ_ (v ⊗ w)).inv).app n ≫ (F.balancing (𝟙_ C) (v ⊗ w) n).hom) ≫
        (F.bifunctor.obj (𝟙_ C)).map (α_ v w n).hom := by
  have hu : (λ_ v).inv ▷ w ≫ (α_ (𝟙_ C) v w).hom = (λ_ (v ⊗ w)).inv := by simp
  rw [← Category.assoc, ← F.balancing_left (λ_ v).inv w n, Category.assoc,
    ← F.balancing_assoc (𝟙_ C) v w n, ← Category.assoc, bifunctor_map_app_comp, hu,
    Category.assoc]

theorem balancedUnitIso_natural {F G : TensorBalanced C E} (a : TensorBalanced.Hom F G)
    (v n : C) :
    (a.natTrans.app v).app n ≫ (G.bifunctor.map (λ_ v).inv).app n ≫
        (G.balancing (𝟙_ C) v n).hom =
      ((F.bifunctor.map (λ_ v).inv).app n ≫ (F.balancing (𝟙_ C) v n).hom) ≫
        (a.natTrans.app (𝟙_ C)).app (v ⊗ n) := by
  have hn : (F.bifunctor.map (λ_ v).inv).app n ≫ (a.natTrans.app (𝟙_ C ⊗ v)).app n =
      (a.natTrans.app v).app n ≫ (G.bifunctor.map (λ_ v).inv).app n :=
    congrArg (fun t : F.bifunctor.obj v ⟶ G.bifunctor.obj (𝟙_ C ⊗ v) => t.app n)
      (a.natTrans.naturality (λ_ v).inv)
  rw [Category.assoc, a.comm (𝟙_ C) v n, ← Category.assoc, ← Category.assoc, hn]

/-- The isomorphism of bifunctors `F(v, n) ≅ F(𝟙, v ⊗ n)`. -/
def balancedBifunctorIso (F : TensorBalanced C E) :
    F.bifunctor ≅ tensorBifunctor (F.bifunctor.obj (𝟙_ C)) :=
  NatIso.ofComponents
    (fun v => NatIso.ofComponents (fun n => balancedUnitIso F v n)
      (fun h => balancedUnitIso_right F v h))
    (fun f => by
      ext n
      exact balancedUnitIso_left F f n)

/-- A balanced bifunctor `F` is the restriction of `F(𝟙, -)` along the tensor product. -/
def balancedIso (F : TensorBalanced C E) :
    F ≅ tensorBalancedOf (F.bifunctor.obj (𝟙_ C)) :=
  tensorBalancedIso (balancedBifunctorIso F) (fun v w n => balancedUnitIso_balancing F v w n)

/-- `G ≅ G(𝟙 ⊗ -)`. -/
def functorUnitIso (G : C ⥤ E) : G ≅ (tensorBifunctor G).obj (𝟙_ C) :=
  NatIso.ofComponents (fun n => G.mapIso (λ_ n).symm) (fun {n n'} h => by
    change G.map h ≫ G.map (λ_ n').inv = G.map (λ_ n).inv ≫ G.map (𝟙_ C ◁ h)
    rw [← G.map_comp, ← G.map_comp, MonoidalCategory.leftUnitor_inv_naturality])

variable (C E) in
/-- Functors out of `C` are the same as balanced bifunctors out of `C × C`. -/
def unitTensorEquivalence : (C ⥤ E) ≌ TensorBalanced C E :=
  CategoryTheory.Equivalence.mk (precompTensor C E) (evalUnit C E)
    (NatIso.ofComponents (fun G => functorUnitIso G) (fun τ => by
      ext n
      exact (τ.naturality (λ_ n).inv).symm))
    (NatIso.ofComponents (F := 𝟭 (TensorBalanced C E)) (G := evalUnit C E ⋙ precompTensor C E)
      (fun F => balancedIso F) (fun a => TensorBalanced.Hom.ext (by
        ext v n
        exact balancedUnitIso_natural a v n))).symm

/-- `Rep ℚ μ₂ ⊗_{Rep ℚ μ₂} Rep ℚ μ₂ ≃ Rep ℚ μ₂`, with `v ⊠ n = v ⊗ n`: for every category `E`,
restriction along `(v, n) ↦ v ⊗ n` is an equivalence from the functors `Rep ℚ μ₂ → E` to the
coherently balanced bifunctors `Rep ℚ μ₂ × Rep ℚ μ₂ → E`. -/
noncomputable def repUnitTensor (E : Type u₂) [Category.{v₂} E] :
    { e : (RepMu2 ⥤ E) ≌ TensorBalanced RepMu2 E // e.functor = precompTensor RepMu2 E } :=
  ⟨unitTensorEquivalence RepMu2 E, rfl⟩

end UnitTensor

/-- The adjoint representation of `GL₂(ℚ)` on `𝔤𝔩₂(ℚ) = M₂(ℚ)`: `g · X = g X g⁻¹`. -/
def glAd : Representation ℚ (GL (Fin 2) ℚ) (Matrix (Fin 2) (Fin 2) ℚ) where
  toFun g := LinearMap.mulLeft ℚ (g : Matrix (Fin 2) (Fin 2) ℚ) ∘ₗ
    LinearMap.mulRight ℚ ((g⁻¹ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ)
  map_one' := by
    refine LinearMap.ext fun X => ?_
    simp
  map_mul' g h := by
    refine LinearMap.ext fun X => ?_
    simp [mul_assoc]

/-- `𝔾_m × SL₂ → GL₂`, `(t, g) ↦ t g`: the principal `SL₂` of `GL₂` times its centralizer. -/
def centralPrincipal : ℚˣ × Matrix.SpecialLinearGroup (Fin 2) ℚ →* GL (Fin 2) ℚ where
  toFun p := Units.map (algebraMap ℚ (Matrix (Fin 2) (Fin 2) ℚ)).toMonoidHom p.1 *
    Matrix.SpecialLinearGroup.toGL p.2
  map_one' := by simp
  map_mul' p q := by
    ext : 1
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul, Units.val_mul, Units.coe_map,
      RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe]
    rw [mul_assoc, mul_assoc,
      Algebra.left_comm (Matrix.SpecialLinearGroup.toGL p.2 : Matrix (Fin 2) (Fin 2) ℚ)]

/-- The principal Arthur `SL₂` of `GL₂`, with `Ȟ = 𝔾_m` its centralizer: even, since
`-1 ∈ SL₂` maps to the central `-1 ∈ GL₂`. -/
def principalArthurGL2 : GeometricLanglands.EvenArthurSL2 ℚˣ glAd where
  toMonoidHom := centralPrincipal
  even := by
    have hg : ((centralPrincipal (1, -1) : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) = -1 := by
      simp [centralPrincipal]
    have hinv : (((centralPrincipal (1, -1))⁻¹ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) =
        -1 := by
      have h := (centralPrincipal (1, -1)).mul_inv
      rw [hg, neg_one_mul, neg_eq_iff_eq_neg] at h
      exact h
    refine LinearMap.ext fun X => ?_
    change ((centralPrincipal (1, -1) : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) *
      (X * (((centralPrincipal (1, -1))⁻¹ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ)) = X
    rw [hg, hinv]
    simp

section Idempotent

open Coalgebra

variable {A H : Type*} [CommRing A] [CommRing H] [Bialgebra A H]

/-- The trivial endomorphism `x ↦ ε(x) · 1` of a bialgebra. -/
noncomputable abbrev trivialEnd : H →ₐc[A] H :=
  (Bialgebra.unitBialgHom A H).comp (Bialgebra.counitBialgHom A H)

theorem trivialEnd_apply (x : H) : trivialEnd (A := A) x = algebraMap A H (counit x) := rfl

/-- `x ↦ e x + (1 - e) ε(x)`. -/
noncomputable def idemLinear (e : A) : H →ₗ[A] H :=
  e • LinearMap.id + (1 - e) • (trivialEnd (A := A) (H := H) : H →ₗ[A] H)

theorem idemLinear_apply (e : A) (x : H) :
    idemLinear e x = e • x + (1 - e) • algebraMap A H (counit x) := rfl

/-- For an idempotent `e`, `x ↦ e x + (1 - e) ε(x)` is an algebra endomorphism. -/
noncomputable def idemAlgHom (e : A) (he : IsIdempotentElem e) : H →ₐ[A] H :=
  AlgHom.ofLinearMap (idemLinear e) (by simp [idemLinear_apply]) (by
    intro x y
    simp only [idemLinear_apply, Algebra.smul_def, Bialgebra.counit_mul, map_mul, map_sub,
      map_one]
    have h : algebraMap A H e * algebraMap A H e = algebraMap A H e := by
      rw [← map_mul, he.eq]
    linear_combination (-1 : H) * (x * y - x * algebraMap A H (counit y) -
      algebraMap A H (counit x) * y + algebraMap A H (counit x) * algebraMap A H (counit y)) * h)

/-- For an idempotent `e`, `x ↦ e x + (1 - e) ε(x)` is a bialgebra endomorphism: the identity on
the `e`-part of `Spec A`, trivial on the `(1 - e)`-part. -/
noncomputable def idemBialgHom (e : A) (he : IsIdempotentElem e) : H →ₐc[A] H :=
  .ofAlgHom (idemAlgHom e he)
    (by
      ext x
      simp [idemAlgHom, idemLinear_apply, Bialgebra.counit_algebraMap]
      ring)
    (by
      apply AlgHom.toLinearMap_injective
      have hT := CoalgHomClass.map_comp_comul (trivialEnd (A := A) (H := H))
      have h1 : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he.eq, sub_self]
      have h2 : (1 - e) * e = 0 := by rw [mul_comm, h1]
      have h3 : (1 - e) * (1 - e) = 1 - e := by
        rw [sub_mul, one_mul, h1, sub_zero]
      change TensorProduct.map (idemLinear e) (idemLinear e) ∘ₗ comul =
        comul ∘ₗ idemLinear e
      simp only [idemLinear, TensorProduct.map_add_left, TensorProduct.map_add_right,
        TensorProduct.map_smul_left, TensorProduct.map_smul_right, LinearMap.add_comp,
        LinearMap.smul_comp, LinearMap.comp_add, LinearMap.comp_smul, TensorProduct.map_id,
        LinearMap.id_comp, LinearMap.comp_id, hT]
      simp only [smul_add, smul_smul, he.eq, h1, h2, h3, zero_smul, add_zero, zero_add])

theorem idemBialgHom_apply (e : A) (he : IsIdempotentElem e) (x : H) :
    idemBialgHom e he x = e • x + (1 - e) • algebraMap A H (counit x) := rfl

end Idempotent

section HomScheme

open scoped TensorProduct
open AlgebraicGeometry Coalgebra

/-- `𝒪(μ₂) = ℚ[ℤˣ]`, the group algebra of the character group `ℤˣ ≅ ℤ/2` of `μ₂`. -/
abbrev OMu2 := MonoidAlgebra ℚ ℤˣ

/-- The coordinate function `t ∈ 𝒪(μ₂)`, `t² = 1`. -/
noncomputable abbrev gen : OMu2 := MonoidAlgebra.of ℚ ℤˣ (-1)

/-- The point `-1 ∈ μ₂(ℚ)`: `t ↦ -1`. -/
noncomputable def evalNegOne₀ : OMu2 →ₐ[ℚ] ℚ :=
  MonoidAlgebra.lift ℚ ℚ ℤˣ ((Int.castRingHom ℚ).toMonoidHom.comp (Units.coeHom ℤ))

/-- The `A`-point `-1 ∈ μ₂(A)`, as an `A`-algebra map `A ⊗ 𝒪(μ₂) → A`. -/
noncomputable def evalNegOne (A : Type) [CommRing A] [Algebra ℚ A] :
    A ⊗[ℚ] OMu2 →ₐ[A] A :=
  (Algebra.TensorProduct.rid ℚ A A).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id A A) evalNegOne₀)

theorem gen_mul_gen : gen * gen = 1 := by
  rw [← map_mul, Int.units_mul_self, map_one]

variable (A : Type) [CommRing A] [Algebra ℚ A]

theorem evalNegOne_tmul (a : A) (w : OMu2) :
    evalNegOne A (a ⊗ₜ[ℚ] w) = evalNegOne₀ w • a := by
  simp [evalNegOne]

theorem counit_gen : counit (R := ℚ) gen = 1 := by
  simp [gen]

theorem evalNegOne₀_gen : evalNegOne₀ gen = -1 := by
  simp [evalNegOne₀, gen]

theorem half_mul_two : algebraMap ℚ A (1 / 2) * 2 = 1 := by
  rw [← map_ofNat (algebraMap ℚ A) 2, ← map_mul]
  norm_num

/-- `e = (1 - u) / 2`: for `u = θ(-1)` the idempotent on which `θ` is the identity. -/
noncomputable def idemOf (u : A) : A := algebraMap ℚ A (1 / 2) * (1 - u)

theorem idemOf_idem {u : A} (hu : u * u = 1) : IsIdempotentElem (idemOf A u) := by
  unfold IsIdempotentElem idemOf
  linear_combination (algebraMap ℚ A (1 / 2) * algebraMap ℚ A (1 / 2)) * hu +
    (algebraMap ℚ A (1 / 2) * (1 - u)) * half_mul_two A

theorem map_idemOf {B : Type} [CommRing B] [Algebra ℚ B] (f : A →ₐ[ℚ] B) (u : A) :
    f (idemOf A u) = idemOf B (f u) := by
  simp [idemOf, map_mul, map_sub, AlgHom.commutes]

/-- The `A`-point of `μ₂ = Spec 𝒪(μ₂)` attached to an `A`-valued point `y` of `Y`. -/
noncomputable abbrev muScheme : Over (Spec (.of ℚ)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℚ OMu2)))

/-- The ring map `𝒪(μ₂) → A` of an `A`-point of `μ₂`. -/
noncomputable def ptHom (y : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℚ A))) ⟶ muScheme) :
    OMu2 →+* A :=
  (Spec.preimage y.left).hom

/-- The `A`-point of `μ₂` of a ring map `𝒪(μ₂) → A` (automatically over `Spec ℚ`). -/
noncomputable def pointOf (φ : OMu2 →+* A) :
    Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℚ A))) ⟶ muScheme :=
  Over.homMk (Spec.map (CommRingCat.ofHom φ)) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (Subsingleton.elim _ _))

omit [Algebra ℚ A] in
theorem ptHom_mul_self (φ : OMu2 →+* A) : φ gen * φ gen = 1 := by
  rw [← map_mul, gen_mul_gen, map_one]

/-- The homomorphism `θ_u = e · id + (1 - e) · (unit ∘ counit)`, `e = (1 - u) / 2`, of the
`A`-point `u = φ(t)` of `μ₂`. -/
noncomputable def thetaOf (φ : OMu2 →+* A) : (A ⊗[ℚ] OMu2) →ₐc[A] (A ⊗[ℚ] OMu2) :=
  idemBialgHom (idemOf A (φ gen)) (idemOf_idem A (ptHom_mul_self A φ))

/-- `θ ↦ θ(-1)`: the ring map `𝒪(μ₂) → A`, `w ↦ θ^*(w)(-1)`. -/
noncomputable def phiOf (θ : (A ⊗[ℚ] OMu2) →ₐc[A] (A ⊗[ℚ] OMu2)) : OMu2 →+* A :=
  ((evalNegOne A).toRingHom.comp (θ : (A ⊗[ℚ] OMu2) →+* (A ⊗[ℚ] OMu2))).comp
    Algebra.TensorProduct.includeRight.toRingHom

theorem thetaOf_tmul (φ : OMu2 →+* A) (w : OMu2) :
    thetaOf A φ ((1 : A) ⊗ₜ[ℚ] w) = idemOf A (φ gen) ⊗ₜ w +
      ((1 - idemOf A (φ gen)) * algebraMap ℚ A (counit w)) ⊗ₜ 1 := by
  rw [thetaOf, idemBialgHom_apply, TensorProduct.counit_tmul,
    Algebra.TensorProduct.algebraMap_apply, TensorProduct.smul_tmul', TensorProduct.smul_tmul',
    smul_eq_mul, mul_one, smul_eq_mul, CommSemiring.counit_apply, Algebra.smul_def, mul_one,
    Algebra.algebraMap_self, RingHom.id_apply]

theorem phiOf_thetaOf (φ : OMu2 →+* A) : phiOf A (thetaOf A φ) = φ := by
  refine MonoidAlgebra.ringHom_ext (fun r => ?_) (fun m => ?_)
  · exact DFunLike.congr_fun (Subsingleton.elim ((phiOf A (thetaOf A φ)).comp
      MonoidAlgebra.singleOneRingHom) (φ.comp MonoidAlgebra.singleOneRingHom)) r
  rcases Int.units_eq_one_or m with rfl | rfl
  · rw [← MonoidAlgebra.one_def, map_one, map_one]
  · change evalNegOne A (thetaOf A φ ((1 : A) ⊗ₜ[ℚ] gen)) = φ gen
    rw [thetaOf_tmul, map_add, evalNegOne_tmul, evalNegOne_tmul, evalNegOne₀_gen, map_one]
    simp only [counit_gen, map_one, mul_one, neg_smul, one_smul, idemOf]
    linear_combination (φ gen - 1) * half_mul_two A

theorem tmul_decomp (z : A ⊗[ℚ] OMu2) : ∃ a b : A, z = a ⊗ₜ 1 + b ⊗ₜ gen := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, 0, by simp⟩
  | tmul a w =>
    induction w using MonoidAlgebra.induction_on with
    | of m =>
      rcases Int.units_eq_one_or m with rfl | rfl
      · exact ⟨a, 0, by simp [MonoidAlgebra.one_def]⟩
      · exact ⟨0, a, by simp⟩
    | add x y hx hy =>
      obtain ⟨a₁, b₁, h₁⟩ := hx
      obtain ⟨a₂, b₂, h₂⟩ := hy
      exact ⟨a₁ + a₂, b₁ + b₂, by
        rw [TensorProduct.tmul_add, h₁, h₂, TensorProduct.add_tmul, TensorProduct.add_tmul]
        abel⟩
    | smul r x hx =>
      obtain ⟨a₁, b₁, h₁⟩ := hx
      exact ⟨r • a₁, r • b₁, by
        rw [TensorProduct.tmul_smul, h₁, smul_add, TensorProduct.smul_tmul',
          TensorProduct.smul_tmul']⟩
  | add x y hx hy =>
    obtain ⟨a₁, b₁, h₁⟩ := hx
    obtain ⟨a₂, b₂, h₂⟩ := hy
    exact ⟨a₁ + a₂, b₁ + b₂, by
      rw [h₁, h₂, TensorProduct.add_tmul, TensorProduct.add_tmul]
      abel⟩

theorem thetaOf_phiOf (θ : (A ⊗[ℚ] OMu2) →ₐc[A] (A ⊗[ℚ] OMu2)) : thetaOf A (phiOf A θ) = θ := by
  have hgen : thetaOf A (phiOf A θ) ((1 : A) ⊗ₜ[ℚ] gen) = θ ((1 : A) ⊗ₜ[ℚ] gen) := by
    obtain ⟨a, b, hab⟩ := tmul_decomp A (θ ((1 : A) ⊗ₜ[ℚ] gen))
    have hε := CoalgHomClass.counit_comp_apply (R := A) θ ((1 : A) ⊗ₜ[ℚ] gen)
    rw [hab] at hε
    simp only [map_add, TensorProduct.counit_tmul, counit_gen, Bialgebra.counit_one,
      CommSemiring.counit_apply, one_smul] at hε
    have hφ : phiOf A θ gen = a - b := by
      change evalNegOne A (θ ((1 : A) ⊗ₜ[ℚ] gen)) = a - b
      rw [hab, map_add, evalNegOne_tmul, evalNegOne_tmul, evalNegOne₀_gen, map_one]
      simp [sub_eq_add_neg]
    have he : idemOf A (phiOf A θ gen) = b := by
      rw [hφ, idemOf]
      linear_combination b * half_mul_two A - algebraMap ℚ A (1 / 2) * hε
    rw [thetaOf_tmul, he, hab]
    simp only [counit_gen, map_one, mul_one]
    rw [show 1 - b = a by linear_combination -hε, add_comm]
  apply DFunLike.ext _ _
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a w =>
    rw [← mul_one a, ← smul_eq_mul, ← TensorProduct.smul_tmul', map_smul, map_smul]
    congr 1
    induction w using MonoidAlgebra.induction_on with
    | of m =>
      rcases Int.units_eq_one_or m with rfl | rfl
      · rw [map_one, ← Algebra.TensorProduct.one_def, map_one, map_one]
      · exact hgen
    | add x y hx hy => rw [TensorProduct.tmul_add, map_add, map_add, hx, hy]
    | smul r x hx =>
      rw [TensorProduct.tmul_smul, ← algebraMap_smul A r, map_smul, map_smul, hx]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

theorem mem_compatibleHoms_top (θ : (A ⊗[ℚ] OMu2) →ₐc[A] (A ⊗[ℚ] OMu2)) :
    θ ∈ HopfAlgebra.compatibleHoms OMu2 OMu2 ⊤ ⊤ A := by
  intro w _
  generalize θ ((1 : A) ⊗ₜ[ℚ] w) = z
  induction z using TensorProduct.induction_on with
  | zero => exact Submodule.zero_mem _
  | tmul a x =>
    rw [← mul_one a, ← smul_eq_mul, ← TensorProduct.smul_tmul']
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, Submodule.mem_top, rfl⟩)
  | add x y hx hy => exact Submodule.add_mem _ hx hy

theorem ptHom_pointOf (φ : OMu2 →+* A) : ptHom A (pointOf A φ) = φ := by
  simp [ptHom, pointOf]

theorem pointOf_ptHom (y : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℚ A))) ⟶ muScheme) :
    pointOf A (ptHom A y) = y := by
  ext : 1
  simp [ptHom, pointOf]

end HomScheme

/-- The Hom-scheme `Hom(μ₂, μ₂)` over `ℚ`, lattices `W₁ = W₂ = 𝒪(μ₂)`: represented by
`μ₂ = Spec 𝒪(μ₂)` (two points), an `A`-homomorphism `θ` corresponding to the `A`-point `θ(-1)`;
`θ = e · id + (1 - e) · (unit ∘ counit)` with `e = (1 - θ(-1)) / 2`. -/
noncomputable def muTwoHomScheme :
    HopfAlgebra.CompatibleHomScheme (⊤ : Submodule ℚ OMu2) (⊤ : Submodule ℚ OMu2) where
  scheme := muScheme
  equiv A _ _ :=
    { toFun y := ⟨thetaOf A (ptHom A y), mem_compatibleHoms_top A _⟩
      invFun θ := pointOf A (phiOf A θ.1)
      left_inv y := by
        change pointOf A (phiOf A (thetaOf A (ptHom A y))) = y
        rw [phiOf_thetaOf, pointOf_ptHom]
      right_inv θ := Subtype.ext (by
        change thetaOf A (ptHom A (pointOf A (phiOf A θ.1))) = θ.1
        rw [ptHom_pointOf, thetaOf_phiOf]) }
  natural {A B} _ _ _ _ f y y' h w := by
    change thetaOf B (ptHom B y') ((1 : B) ⊗ₜ[ℚ] w) =
      Algebra.TensorProduct.map f (AlgHom.id ℚ OMu2) (thetaOf A (ptHom A y) ((1 : A) ⊗ₜ[ℚ] w))
    have hy : ptHom B y' = f.toRingHom.comp (ptHom A y) := by
      unfold ptHom
      rw [h, ← AlgebraicGeometry.Spec.map_preimage y.left, ← AlgebraicGeometry.Spec.map_comp,
        AlgebraicGeometry.Spec.preimage_map, AlgebraicGeometry.Spec.preimage_map]
      rfl
    rw [thetaOf_tmul, thetaOf_tmul, map_add, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.map_tmul, hy]
    simp [map_idemOf, map_mul, map_sub, AlgHom.commutes]

end RT.Witnesses.RepresentationTheory.GeometricLanglands.ArthurInduction
