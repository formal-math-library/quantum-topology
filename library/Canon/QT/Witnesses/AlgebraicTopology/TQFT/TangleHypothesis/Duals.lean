import Canon.AlgebraicTopology.TQFT.TangleHypothesis.Duals

namespace QT.Witnesses.AlgebraicTopology.TQFT.TangleHypothesis.Duals

section HomotopyQuotient

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

variable {C E : Type*} [Category C] [Category E] [MonoidalCategory C] [MonoidalCategory E]
  [BraidedCategory C] [BraidedCategory E] {σ : C ⥤ C} [σ.Monoidal] {F : C ⥤ E} [F.Braided]
  (θ : F ≅ σ ⋙ F) [NatTrans.IsMonoidal θ.hom]

/-- `F(W ⊗ X) ≅ F(W ⊗ σX)`, `θ` applied to the second tensor factor. -/
def twist (W X : C) : F.obj (W ⊗ X) ≅ F.obj (W ⊗ σ.obj X) :=
  (Functor.Monoidal.μIso F W X).symm ≪≫ whiskerLeftIso (F.obj W) (θ.app X) ≪≫
    Functor.Monoidal.μIso F W (σ.obj X)

theorem twist_hom (W X : C) :
    (twist θ W X).hom = δ F W X ≫ F.obj W ◁ θ.hom.app X ≫ μ F W (σ.obj X) := rfl

theorem θ_app_tensor (X X' : C) : θ.hom.app (X ⊗ X') = δ F X X' ≫
    (θ.hom.app X ⊗ₘ θ.hom.app X') ≫ μ F (σ.obj X) (σ.obj X') ≫ F.map (μ σ X X') := by
  have h := NatTrans.IsMonoidal.tensor (τ := θ.hom) X X'
  rw [Functor.LaxMonoidal.comp_μ] at h
  rw [← h, Functor.Monoidal.δ_μ_assoc]

theorem twist_natural {W W₁ X X₁ : C} (f : W ⟶ W₁) (g : X ⟶ X₁) :
    F.map (f ⊗ₘ g) ≫ (twist θ W₁ X₁).hom = (twist θ W X).hom ≫ F.map (f ⊗ₘ σ.map g) := by
  rw [twist_hom, twist_hom, ← δ_natural_assoc, Category.assoc, Category.assoc, ← μ_natural]
  congr 1
  rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
    tensorHom_comp_tensorHom_assoc]
  have := θ.hom.naturality g
  simp only [Functor.comp_map] at this
  rw [this]
  simp

theorem twist_tensor (W X W' X' : C) :
    μ F (W ⊗ X) (W' ⊗ X') ≫ F.map (tensorμ W X W' X') ≫ (twist θ (W ⊗ W') (X ⊗ X')).hom =
      ((twist θ W X).hom ⊗ₘ (twist θ W' X').hom) ≫ μ F (W ⊗ σ.obj X) (W' ⊗ σ.obj X') ≫
        F.map (tensorμ W (σ.obj X) W' (σ.obj X') ≫ (W ⊗ W') ◁ μ σ X X') := by
  have hA : μ F (W ⊗ X) (W' ⊗ X') ≫ F.map (tensorμ W X W' X') ≫ δ F (W ⊗ W') (X ⊗ X') =
      (δ F W X ⊗ₘ δ F W' X') ≫ tensorμ _ _ _ _ ≫ (μ F W W' ⊗ₘ μ F X X') := by
    rw [← cancel_epi (μ F W X ⊗ₘ μ F W' X'), ← tensorμ_comp_μ_tensorHom_μ_comp_μ_assoc]
    simp
  have hB := tensorμ_comp_μ_tensorHom_μ_comp_μ F W (σ.obj X) W' (σ.obj X')
  rw [twist_hom, twist_hom, twist_hom, reassoc_of% hA, θ_app_tensor θ, Functor.map_comp,
    ← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom]
  simp only [Category.assoc]
  rw [reassoc_of% hB.symm, ← μ_natural_right]
  simp only [← id_tensorHom]
  slice_rhs 2 3 => erw [tensorμ_natural]
  simp only [tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.comp_id, Category.assoc,
    Functor.Monoidal.μ_δ_assoc, id_tensorHom_id]

theorem twist_unit : ε F ≫ F.map (λ_ (𝟙_ C)).inv ≫ (twist θ (𝟙_ C) (𝟙_ C)).hom =
    ε F ≫ F.map ((λ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ ε σ) := by
  have hu := NatTrans.IsMonoidal.unit (τ := θ.hom)
  rw [Functor.LaxMonoidal.comp_ε] at hu
  rw [twist_hom, Functor.map_comp, Functor.Monoidal.map_leftUnitor_inv_assoc,
    Functor.Monoidal.map_leftUnitor_inv_assoc, Functor.Monoidal.μ_δ_assoc, ← μ_natural_right,
    leftUnitor_inv_naturality_assoc, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
    whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, hu]

section Thin

variable [∀ X Y : C, Subsingleton (X ⟶ Y)]

theorem map_eq_map {X Y : C} (f g : X ⟶ Y) : F.map f = F.map g := by
  rw [Subsingleton.elim f g]

/-- `F A ⟶ F(W ⊗ X) ⟶ F(W ⊗ σX) ⟶ F B`. -/
def tw {A B W X : C} (u : A ⟶ W ⊗ X) (v : W ⊗ σ.obj X ⟶ B) : F.obj A ⟶ F.obj B :=
  F.map u ≫ (twist θ W X).hom ≫ F.map v

theorem map_tw {A' A B W X : C} (k : A' ⟶ A) (u : A ⟶ W ⊗ X) (v : W ⊗ σ.obj X ⟶ B) :
    F.map k ≫ tw θ u v = tw θ (k ≫ u) v := by
  simp [tw]

theorem tw_tensor {A A' B B' W X W' X' W'' X'' : C} (u : A ⟶ W ⊗ X) (v : W ⊗ σ.obj X ⟶ B)
    (u' : A' ⟶ W' ⊗ X') (v' : W' ⊗ σ.obj X' ⟶ B') (u'' : A ⊗ A' ⟶ W'' ⊗ X'')
    (v'' : W'' ⊗ σ.obj X'' ⟶ B ⊗ B') (p : W ⊗ W' ⟶ W'') (q : X ⊗ X' ⟶ X'') :
    μ F A A' ≫ tw θ u'' v'' = (tw θ u v ⊗ₘ tw θ u' v') ≫ μ F B B' := by
  have h1 : u'' = (u ⊗ₘ u') ≫ tensorμ W X W' X' ≫ (p ⊗ₘ q) := Subsingleton.elim _ _
  simp only [tw, h1, Functor.map_comp, Category.assoc]
  rw [reassoc_of% (twist_natural θ p q), ← μ_natural_assoc, reassoc_of% (twist_tensor θ W X W' X'),
    ← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom]
  simp only [Category.assoc, μ_natural, ← Functor.map_comp]
  rw [map_eq_map (_ ≫ _) (v ⊗ₘ v')]

theorem tw_unit {W X : C} (u : 𝟙_ C ⟶ W ⊗ X) (v : W ⊗ σ.obj X ⟶ 𝟙_ C) (p : W ⟶ 𝟙_ C)
    (q : X ⟶ 𝟙_ C) (r : 𝟙_ C ⊗ σ.obj (𝟙_ C) ⟶ W ⊗ σ.obj X) : ε F ≫ tw θ u v = ε F := by
  have h1 : (twist θ W X).hom = F.map (p ⊗ₘ q) ≫ (twist θ (𝟙_ C) (𝟙_ C)).hom ≫ F.map r := by
    rw [reassoc_of% (twist_natural θ p q), ← F.map_comp, map_eq_map (_ ≫ r) (𝟙 _), F.map_id,
      Category.comp_id]
  rw [tw, h1]
  simp only [Category.assoc]
  rw [← F.map_comp_assoc, map_eq_map (u ≫ _) (λ_ (𝟙_ C)).inv,
    reassoc_of% (twist_unit θ), ← F.map_comp, ← F.map_comp, map_eq_map (_ ≫ _) (𝟙 _),
    F.map_id, Category.comp_id]

theorem twist_braid (μa : σ ⋙ σ ≅ 𝟭 C)
    (hθ : ∀ c, θ.hom.app c ≫ θ.hom.app (σ.obj c) = F.map (μa.inv.app c)) (W X : C)
    (g : X ⊗ σ.obj W ⟶ σ.obj (W ⊗ σ.obj X)) :
    F.map (β_ W X).hom ≫ (twist θ X W).hom ≫ F.map g =
      (twist θ W X).hom ≫ θ.hom.app (W ⊗ σ.obj X) := by
  have hL : F.map (β_ W X).hom ≫ (twist θ X W).hom = δ F W X ≫ θ.hom.app W ▷ F.obj X ≫
      μ F (σ.obj W) X ≫ F.map (β_ (σ.obj W) X).hom := by
    rw [Functor.LaxBraided.braided, Functor.map_braiding, twist_hom]
    simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc]
    erw [BraidedCategory.braiding_naturality_left_assoc]
  have hR : (twist θ W X).hom ≫ θ.hom.app (W ⊗ σ.obj X) = δ F W X ≫ θ.hom.app W ▷ F.obj X ≫
      μ F (σ.obj W) X ≫ F.map (σ.obj W ◁ μa.inv.app X ≫ μ σ W (σ.obj X)) := by
    rw [twist_hom, θ_app_tensor θ]
    simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc]
    rw [MonoidalCategory.tensorHom_def]
    simp only [Category.assoc]
    erw [whisker_exchange_assoc]
    erw [← MonoidalCategory.whiskerLeft_comp_assoc, hθ X]
    simp only [Functor.comp_obj]
    rw [μ_natural_right_assoc, Functor.map_comp]
    rfl
  rw [reassoc_of% hL, hR, ← F.map_comp, map_eq_map (_ ≫ g)]

theorem tw_braid (μa : σ ⋙ σ ≅ 𝟭 C)
    (hθ : ∀ c, θ.hom.app c ≫ θ.hom.app (σ.obj c) = F.map (μa.inv.app c))
    {A A' B W X : C} (u : A ⟶ W ⊗ X) (v : W ⊗ σ.obj X ⟶ B) (v₀ : B ⟶ W ⊗ σ.obj X)
    (u' : A' ⟶ X ⊗ W) (v' : X ⊗ σ.obj W ⟶ σ.obj B) (k : A ⟶ A') :
    F.map k ≫ tw θ u' v' = tw θ u v ≫ θ.hom.app B := by
  have hn := θ.hom.naturality v
  simp only [Functor.comp_map] at hn
  rw [tw, tw, Category.assoc, Category.assoc, hn,
    ← reassoc_of% (twist_braid θ μa hθ W X (v' ≫ σ.map v₀)), ← F.map_comp_assoc,
    ← F.map_comp_assoc, ← F.map_comp, map_eq_map (k ≫ u') (u ≫ (β_ W X).hom),
    map_eq_map (_ ≫ σ.map v) v']

end Thin

end HomotopyQuotient

section Model

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

variable (M : Type) [CommMonoid M]

instance : SymmetricCategory (Discrete M) where
  symmetry _ _ := Subsingleton.elim _ _

/-- The swap `(a, b) ↦ (b, a)` of `D × D = Discrete (M × M)`, `D = Discrete M`. -/
abbrev sqSwap : Discrete (M × M) ⥤ Discrete (M × M) :=
  Discrete.monoidalFunctor (MulEquiv.prodComm (M := M) (N := M)).toMonoidHom

/-- The tensor product `D × D ⥤ D`. -/
abbrev sqMul : Discrete (M × M) ⥤ Discrete M := Discrete.monoidalFunctor (mulMonoidHom : M × M →* M)

/-- The first inclusion `D ⥤ D × D`, `a ↦ (a, 1)`. -/
abbrev sqInl : Discrete M ⥤ Discrete (M × M) := Discrete.monoidalFunctor (MonoidHom.inl M M)

@[simp] theorem sqSwap_obj_as (X : Discrete (M × M)) : ((sqSwap M).obj X).as = X.as.swap := rfl

@[simp] theorem sqMul_obj_as (X : Discrete (M × M)) :
    ((sqMul M).obj X).as = X.as.1 * X.as.2 := rfl

@[simp] theorem sqInl_obj_as (X : Discrete M) : ((sqInl M).obj X).as = (X.as, 1) := rfl

/-- The swap squares to the identity. -/
def sqSwapSq : sqSwap M ⋙ sqSwap M ≅ 𝟭 (Discrete (M × M)) :=
  Discrete.natIso fun _ => Discrete.eqToIso (by simp)

/-- The braiding `a ⊗ b ≅ b ⊗ a`, as `π ≅ σ ⋙ π`. -/
def sqη : sqMul M ≅ sqSwap M ⋙ sqMul M :=
  Discrete.natIso fun _ => Discrete.eqToIso (by simp [mul_comm])

variable {M}

/-- The object `(a, 1)` of `D × D`. -/
abbrev sqL (a : M) : Discrete (M × M) := ⟨(a, 1)⟩

/-- The morphism of `D × D` between two equal objects. -/
abbrev sqHom {X Y : Discrete (M × M)} (h₁ : X.as.1 = Y.as.1) (h₂ : X.as.2 = Y.as.2) : X ⟶ Y :=
  Discrete.eqToHom (Prod.ext h₁ h₂)

variable {D : Type*} [Category D] [MonoidalCategory D] [BraidedCategory D]

section Lift

variable (F : Discrete (M × M) ⥤ D) [F.Braided] (θ : F ≅ sqSwap M ⋙ F)
  [NatTrans.IsMonoidal θ.hom]

/-- `F(ab, 1) ≅ F(a, 1) ⊗ F(b, 1) ≅ F(a, 1) ⊗ F(1, b) ≅ F(a, b)`. -/
def sqφ : sqMul M ⋙ sqInl M ⋙ F ≅ F :=
  Discrete.natIso fun c => F.mapIso (Discrete.eqToIso (by simp) :
      (sqInl M).obj ((sqMul M).obj c) ≅ sqL c.as.1 ⊗ sqL c.as.2) ≪≫ twist θ _ _ ≪≫
    F.mapIso (Discrete.eqToIso (by simp) : sqL c.as.1 ⊗ (sqSwap M).obj (sqL c.as.2) ≅ c)

theorem sqφ_hom_app (c : Discrete (M × M)) : (sqφ F θ).hom.app c =
    tw θ (sqHom (by simp) (by simp) : (sqInl M).obj ((sqMul M).obj c) ⟶ sqL c.as.1 ⊗ sqL c.as.2)
      (sqHom (by simp) (by simp) : sqL c.as.1 ⊗ (sqSwap M).obj (sqL c.as.2) ⟶ c) := rfl

instance : NatTrans.IsMonoidal (sqφ F θ).hom where
  unit := by
    rw [Functor.LaxMonoidal.comp_ε, Functor.LaxMonoidal.comp_ε]
    simp only [Functor.comp_map, sqφ_hom_app, Category.assoc]
    rw [map_tw, map_tw]
    exact tw_unit θ _ _ (sqHom (by simp) (by simp)) (sqHom (by simp) (by simp))
      (sqHom (by simp) (by simp))
  tensor c c' := by
    rw [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_μ]
    simp only [Functor.comp_map, sqφ_hom_app, Category.assoc]
    rw [map_tw, map_tw]
    exact tw_tensor θ _ _ _ _ _ _ (sqHom (by simp) (by simp)) (sqHom (by simp) (by simp))

theorem sqφ_compat
    (hθ : ∀ c, θ.hom.app c ≫ θ.hom.app ((sqSwap M).obj c) = F.map ((sqSwapSq M).inv.app c))
    (c : Discrete (M × M)) : (sqInl M ⋙ F).map ((sqη M).hom.app c) ≫
      (sqφ F θ).hom.app ((sqSwap M).obj c) = (sqφ F θ).hom.app c ≫ θ.hom.app c := by
  rw [Functor.comp_map, sqφ_hom_app, sqφ_hom_app]
  exact tw_braid θ (sqSwapSq M) hθ _ _ (sqHom (by simp) (by simp)) _ _ _

end Lift

section Unique

variable (L L' : Discrete M ⥤ D) [L.Braided] [L'.Braided] (φ : sqMul M ⋙ L ≅ sqMul M ⋙ L')
  [NatTrans.IsMonoidal φ.hom]

theorem sandwich {X Y Z W : Discrete M} {P P' : D} (f f' : X ⟶ Y) (a : L.obj Y ⟶ P)
    (b : P ⟶ P') (c : P' ⟶ L'.obj Z) (g g' : Z ⟶ W) :
    L.map f ≫ a ≫ b ≫ c ≫ L'.map g = L.map f' ≫ a ≫ b ≫ c ≫ L'.map g' := by
  rw [Subsingleton.elim f f', Subsingleton.elim g g']

theorem sandwich₁ {X Y Z W : Discrete M} (f f' : X ⟶ Y) (a : L.obj Y ⟶ L'.obj Z)
    (g g' : Z ⟶ W) : L.map f ≫ a ≫ L'.map g = L.map f' ≫ a ≫ L'.map g' := by
  rw [Subsingleton.elim f f', Subsingleton.elim g g']

theorem sqT {c c' : Discrete (M × M)} (j : c ⟶ c') (j' : c' ⟶ c) :
    φ.hom.app c = L.map ((sqMul M).map j) ≫ φ.hom.app c' ≫ L'.map ((sqMul M).map j') := by
  have h := φ.hom.naturality j
  simp only [Functor.comp_map] at h
  rw [reassoc_of% h, ← L'.map_comp, ← Functor.map_comp, Subsingleton.elim (j ≫ j') (𝟙 _)]
  simp

theorem sqS (c c' : Discrete (M × M)) : φ.hom.app (c ⊗ c') = L.map (δ (sqMul M) c c') ≫
    δ L _ _ ≫ (φ.hom.app c ⊗ₘ φ.hom.app c') ≫ μ L' _ _ ≫ L'.map (μ (sqMul M) c c') := by
  have h := NatTrans.IsMonoidal.tensor (τ := φ.hom) c c'
  rw [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_μ] at h
  simp only [Category.assoc] at h
  rw [← h, Functor.Monoidal.δ_μ_assoc, ← L.map_comp_assoc, Functor.Monoidal.δ_μ, L.map_id,
    Category.id_comp]

theorem sqH (hφ : ∀ c, L.map ((sqη M).hom.app c) ≫ φ.hom.app ((sqSwap M).obj c) =
      φ.hom.app c ≫ L'.map ((sqη M).hom.app c))
    (c : Discrete (M × M)) (k : (sqMul M).obj ((sqSwap M).obj c) ⟶ (sqMul M).obj c) :
    φ.hom.app ((sqSwap M).obj c) = L.map k ≫ φ.hom.app c ≫ L'.map ((sqη M).hom.app c) := by
  rw [← hφ, ← L.map_comp_assoc, Subsingleton.elim (k ≫ _) (𝟙 _), L.map_id, Category.id_comp]

theorem sqK (hφ : ∀ c, L.map ((sqη M).hom.app c) ≫ φ.hom.app ((sqSwap M).obj c) =
      φ.hom.app c ≫ L'.map ((sqη M).hom.app c)) (a b : M)
    (x : (sqMul M).obj ⟨(a, b)⟩ ⟶ (sqMul M).obj (sqL (a * b)))
    (y : (sqMul M).obj (sqL (a * b)) ⟶ (sqMul M).obj ⟨(a, b)⟩) :
    φ.hom.app ⟨(a, b)⟩ = L.map x ≫ φ.hom.app (sqL (a * b)) ≫ L'.map y := by
  rw [sqT L L' φ (sqHom (by simp) (by simp) :
      (⟨(a, b)⟩ : Discrete (M × M)) ⟶ sqL a ⊗ (sqSwap M).obj (sqL b)) (sqHom (by simp) (by simp)),
    sqT L L' φ (sqHom (by simp) (by simp) : sqL (a * b) ⟶ sqL a ⊗ sqL b)
      (sqHom (by simp) (by simp)),
    sqS L L' φ, sqS L L' φ, sqH L L' φ hφ (sqL b) (Discrete.eqToHom (by simp))]
  have e1 : ∀ (k : (sqMul M).obj ((sqSwap M).obj (sqL b)) ⟶ (sqMul M).obj (sqL b)),
      φ.hom.app (sqL a) ⊗ₘ (L.map k ≫ φ.hom.app (sqL b) ≫ L'.map ((sqη M).hom.app (sqL b))) =
      _ ◁ L.map k ≫ (φ.hom.app (sqL a) ⊗ₘ φ.hom.app (sqL b)) ≫
        _ ◁ L'.map ((sqη M).hom.app (sqL b)) := by
    intro k
    simp only [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
  rw [e1]
  simp only [Category.assoc, Functor.comp_obj]
  rw [δ_natural_right_assoc, μ_natural_right_assoc]
  simp only [Category.assoc, ← Functor.map_comp_assoc, ← Functor.map_comp]
  apply sandwich

/-- The monoidal isomorphism `L ≅ L'` induced by `φ`: at `m`, `φ` at `(m, 1)`. -/
def sqψ : L ≅ L' :=
  Discrete.natIso fun m => L.mapIso (Discrete.eqToIso (by simp) : m ≅ (sqMul M).obj (sqL m.as)) ≪≫
    φ.app (sqL m.as) ≪≫ L'.mapIso (Discrete.eqToIso (by simp))

theorem sqψ_hom_app (m : Discrete M) : (sqψ L L' φ).hom.app m =
    L.map (Discrete.eqToHom (by simp) : m ⟶ (sqMul M).obj (sqL m.as)) ≫ φ.hom.app (sqL m.as) ≫
      L'.map (Discrete.eqToHom (by simp)) := rfl

instance : NatTrans.IsMonoidal (sqψ L L' φ).hom where
  unit := by
    have hu := NatTrans.IsMonoidal.unit (τ := φ.hom)
    rw [Functor.LaxMonoidal.comp_ε, Functor.LaxMonoidal.comp_ε, Category.assoc] at hu
    rw [sqψ_hom_app, sqT L L' φ (sqHom (by simp) (by simp) : sqL (𝟙_ (Discrete M)).as ⟶ 𝟙_ _)
      (sqHom (by simp) (by simp))]
    simp only [Category.assoc, ← Functor.map_comp_assoc]
    rw [Subsingleton.elim (_ ≫ _) (ε (sqMul M)), reassoc_of% hu, ← L'.map_comp, ← L'.map_comp,
      Subsingleton.elim (_ ≫ _) (𝟙 _), L'.map_id, Category.comp_id]
  tensor m n := by
    rw [sqψ_hom_app, sqψ_hom_app, sqψ_hom_app, sqT L L' φ (sqHom (by simp) (by simp) :
      sqL (m ⊗ n).as ⟶ sqL m.as ⊗ sqL n.as) (sqHom (by simp) (by simp)), sqS L L' φ]
    simp only [Category.assoc, ← Functor.map_comp_assoc]
    rw [Subsingleton.elim (_ ≫ _) ((Discrete.eqToHom (by simp) :
        m ⟶ (sqMul M).obj (sqL m.as)) ⊗ₘ (Discrete.eqToHom (by simp) :
        n ⟶ (sqMul M).obj (sqL n.as))), ← μ_natural_assoc, Functor.Monoidal.μ_δ_assoc,
      ← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom]
    simp only [Category.assoc, μ_natural, ← Functor.map_comp]
    congr 4
    exact Subsingleton.elim _ _

theorem sqψ_app_π (hφ : ∀ c, L.map ((sqη M).hom.app c) ≫ φ.hom.app ((sqSwap M).obj c) =
      φ.hom.app c ≫ L'.map ((sqη M).hom.app c)) (c : Discrete (M × M)) :
    (sqψ L L' φ).hom.app ((sqMul M).obj c) = φ.hom.app c := by
  obtain ⟨⟨a, b⟩⟩ := c
  rw [sqψ_hom_app, sqK L L' φ hφ a b (Discrete.eqToHom (by simp)) (Discrete.eqToHom (by simp))]
  exact sandwich₁ L L' _ _ _ _ _

end Unique

/-- The homotopy quotient of `D × D` (`D = Discrete M`, symmetric monoidal) by the swap action:
`(D × D)_hZ/2 ≃ D`, with `π = ⊗ : D × D ⥤ D` and `η` the braiding `a ⊗ b ≅ b ⊗ a`. A
homotopy-invariant `(F, θ)` factors through `L = F(-, 1)`, via
`F(ab, 1) ≅ F(a, 1) ⊗ F(b, 1) ≅ F(a, 1) ⊗ F(1, b) ≅ F(a, b)` (using `θ` on the second factor). -/
def sqQuotient (M : Type) [CommMonoid M] : HomotopyQuotientZ2 (sqSwap M) (sqSwapSq M) where
  Q := Discrete M
  π := sqMul M
  η := sqη M
  isMonoidal_η := ⟨Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩
  cocycle _ := Subsingleton.elim _ _
  lift _ _ _ _ F _ θ _ hθ := ⟨sqInl M ⋙ F, inferInstance, sqφ F θ, inferInstance, sqφ_compat F θ hθ⟩
  unique _ _ _ _ L L' _ _ φ _ hφ := by
    refine ⟨sqψ L L' φ, ⟨inferInstance, sqψ_app_π L L' φ hφ⟩, fun ψ hψ => ?_⟩
    ext m
    have h := ψ.hom.naturality (Discrete.eqToHom (by simp) : m ⟶ (sqMul M).obj (sqL m.as))
    rw [sqψ_hom_app, ← hψ.2 (sqL m.as), reassoc_of% h, ← L'.map_comp,
      Subsingleton.elim (_ ≫ _) (𝟙 _), L'.map_id, Category.comp_id]

/-- `(D × D)_hZ/2 ≃ D` for `D` the discrete symmetric monoidal category of the free commutative
monoid `Multiplicative ℕ` on one generator: the homotopy quotient of `D × D` by the swap. -/
def natSquareQuotient :
    HomotopyQuotientZ2 (sqSwap (Multiplicative ℕ)) (sqSwapSq (Multiplicative ℕ)) :=
  sqQuotient (Multiplicative ℕ)

end Model

end QT.Witnesses.AlgebraicTopology.TQFT.TangleHypothesis.Duals

open Set Topology Manifold Bundle
open scoped Manifold ContDiff

noncomputable section

namespace QT.Witnesses.AlgebraicTopology.TQFT.TangleHypothesis.Duals

/-- The standard basis of `ℝ^d`. -/
abbrev stdBasis (d : ℕ) : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
  (EuclideanSpace.basisFun (Fin d) ℝ).toBasis

/-- The constant (standard) orientation of `ℝ^d`. -/
def stdOrientation (d : ℕ) : TangentOrientation (𝓡 d) (EuclideanSpace ℝ (Fin d)) d where
  toFun _ := (stdBasis d).orientation
  exists_frame _ := by
    refine ⟨univ, Filter.univ_mem,
      fun i x => (tangentBundleModelSpaceHomeomorph (𝓡 d)).symm (x, stdBasis d i), fun i =>
        ((tangentBundleModelSpaceHomeomorph (𝓡 d)).symm.continuous.comp
          (continuous_id.prodMk continuous_const)).continuousOn, true, fun x _ => ?_⟩
    refine ⟨stdBasis d, fun i => ?_, iff_of_true rfl rfl⟩
    simp only [tangentBundleModelSpaceHomeomorph_coe_symm]
    exact ⟨rfl, rfl⟩

/-- `ℝ^d` with its standard orientation, an object of `Or_d`. -/
abbrev euclidean (d : ℕ) : OrientedManifoldCat.{0} d :=
  ⟨⟨EuclideanSpace ℝ (Fin d)⟩, stdOrientation d⟩

/-- The oriented plane `ℝ²`, an object of `Or_2`. -/
def plane : OrientedManifoldCat.{0} 2 := euclidean 2

theorem mfderiv_add_const_apply {d : ℕ} (v x w : EuclideanSpace ℝ (Fin d)) :
    mfderiv (𝓡 d) (𝓡 d) (fun y : EuclideanSpace ℝ (Fin d) => y + v) x w = w := by
  rw [mfderiv_eq_fderiv, fderiv_add_const, fderiv_fun_id]
  rfl

/-- The translation `y ↦ y + v` of `ℝ^d`, an orientation-preserving open embedding. -/
def translate (d : ℕ) (v : EuclideanSpace ℝ (Fin d)) :
    OrientedManifoldCat.Embedding (euclidean d) (euclidean d) where
  toFun y := y + v
  isOpenEmbedding := (Homeomorph.addRight v).isOpenEmbedding
  isLocalDiffeomorph := Diffeomorph.isLocalDiffeomorph (n := ∞) (I := 𝓡 d) (J := 𝓡 d)
    ⟨Equiv.addRight v, contMDiff_iff_contDiff.2 (contDiff_id.add contDiff_const),
      contMDiff_iff_contDiff.2 (contDiff_id.sub contDiff_const)⟩
  isPreservedBy x b b' hb := by
    obtain rfl : b' = b := Module.Basis.eq_of_apply_eq fun i => by
      rw [hb i]
      exact mfderiv_add_const_apply v x (b i)
    rfl

/-- The translation of the oriented plane by `(1, 0)`, a morphism `ℝ² ⟶ ℝ²` of `Or_2`. -/
def planeShift : OrientedManifoldCat.Embedding plane plane :=
  translate 2 (EuclideanSpace.single 0 1)

end QT.Witnesses.AlgebraicTopology.TQFT.TangleHypothesis.Duals

