import Canon.PrTensor.Presentation.Proofs.Model4.CellTwo.SideActionLaws

/-!
# The crossings of an action on a collage

An action of a monoidal category on a collage gives at each point a monoidal functor, acting on
the unit, and composing with its values on either side is acting. So each value crosses every
cell, one factor after the other in both variables.

## Main definitions

* `BraidedDualizability.BrTensModel.SideAction.at₀`: the monoidal functor at a point, with
  `SideAction.μ` and `SideAction.ε`;
* `BraidedDualizability.BrTensModel.SideAction.σ`, `SideAction.σ'`: composing with a value is
  acting;
* `BraidedDualizability.BrTensModel.SideAction.cross`: the crossing.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {Q : Type} [Preorder Q] {B : Collage k Q}

/-- The two unitors of a unit agree. -/
theorem collage_lu_unit (B : Collage k Q) (p : Q) :
    (B.lu le_rfl (B.unit p)).hom = (B.ru le_rfl (B.unit p)).hom :=
  letI := B.monoidal p
  unitors_equal (C := B.Cell p p le_rfl)

namespace SideAction

variable {A : Type (u + 1)} [Category.{u} A] [MonoidalCategory A] (S : SideAction B A)

/-- The functor at a point: acting on the unit. -/
def at₀ (p : Q) : A ⥤ B.Cell p p le_rfl :=
  (S.act p p le_rfl).flip.obj (B.unit p)

theorem at₀_map (p : Q) {x y : A} (f : x ⟶ y) :
    (S.at₀ p).map f = S.map le_rfl f (𝟙 (B.unit p)) := by
  simp [at₀, map, bimap]

/-- The comparison followed by morphisms, followed by an acted pair of morphisms. -/
@[reassoc]
theorem Θ_map {p q r : Q} (g : p ≤ q) (g' : q ≤ r) {x y z z' : A} (v : x ⊗ y ⟶ z) (e : z ⟶ z')
    {m : B.Cell p q g} {n : B.Cell q r g'} {o o' : B.Cell p r (g.trans g')}
    (φ : B.mul g g' m n ⟶ o) (c : o ⟶ o') :
    S.Θ g g' v φ ≫ S.map (g.trans g') e c = S.Θ g g' (v ≫ e) (φ ≫ c) := by
  simp [Θ, map, bimap_comp]

/-- Its tensor constraint. -/
def μ (p : Q) (x y : A) :
    B.mul le_rfl le_rfl ((S.at₀ p).obj x) ((S.at₀ p).obj y) ≅ (S.at₀ p).obj (x ⊗ y) :=
  S.ΘIso le_rfl le_rfl (Iso.refl (x ⊗ y)) (B.lu le_rfl (B.unit p))

/-- Its unit constraint. -/
def ε (p : Q) : B.unit p ≅ (S.at₀ p).obj (𝟙_ A) :=
  (S.j le_rfl (B.unit p)).symm

theorem μ_hom (p : Q) (x y : A) :
    (S.μ p x y).hom = S.Θ le_rfl le_rfl (𝟙 (x ⊗ y)) (B.lu le_rfl (B.unit p)).hom :=
  rfl

/-- The tensor constraint is natural in both variables. -/
theorem μ_naturality (p : Q) {x x' y y' : A} (f : x ⟶ x') (f' : y ⟶ y') :
    B.mulHom le_rfl le_rfl ((S.at₀ p).map f) ((S.at₀ p).map f') ≫ (S.μ p x' y').hom =
      (S.μ p x y).hom ≫ (S.at₀ p).map (f ⊗ₘ f') := by
  rw [at₀_map, at₀_map, at₀_map, μ_hom, μ_hom]
  exact S.Θ_naturality le_rfl le_rfl (𝟙 (x ⊗ y)) (𝟙 (x' ⊗ y')) (by simp) (by simp)

theorem μ_naturality_left (p : Q) {x x' : A} (f : x ⟶ x') (y : A) :
    B.mulRight le_rfl le_rfl ((S.at₀ p).map f) ((S.at₀ p).obj y) ≫ (S.μ p x' y).hom =
      (S.μ p x y).hom ≫ (S.at₀ p).map (f ▷ y) := by
  simpa [Collage.mulHom_id_right] using S.μ_naturality p f (𝟙 y)

theorem μ_naturality_right (p : Q) (x : A) {y y' : A} (f : y ⟶ y') :
    B.mulLeft le_rfl le_rfl ((S.at₀ p).obj x) ((S.at₀ p).map f) ≫ (S.μ p x y').hom =
      (S.μ p x y).hom ≫ (S.at₀ p).map (x ◁ f) := by
  simpa [Collage.mulHom_id_left] using S.μ_naturality p (𝟙 x) f

/-- The tensor constraint is associative. -/
theorem μ_assoc (p : Q) (x y z : A) :
    B.mulRight le_rfl le_rfl (S.μ p x y).hom ((S.at₀ p).obj z) ≫ (S.μ p (x ⊗ y) z).hom ≫
        (S.at₀ p).map (α_ x y z).hom =
      (B.assoc le_rfl le_rfl le_rfl ((S.at₀ p).obj x) ((S.at₀ p).obj y) ((S.at₀ p).obj z)).hom ≫
        B.mulLeft le_rfl le_rfl ((S.at₀ p).obj x) (S.μ p y z).hom ≫
          (S.μ p x (y ⊗ z)).hom := by
  rw [μ_hom, μ_hom, μ_hom, μ_hom, at₀_map]
  refine (congrArg (B.mulRight le_rfl le_rfl _ _ ≫ ·)
    (S.Θ_map le_rfl le_rfl _ _ _ _)).trans ?_
  refine S.Θ_assoc le_rfl le_rfl le_rfl _ _ _ _ (by simp) _ _ _ _ ?_
  rw [Category.comp_id]
  exact (congrArg (fun t ↦ B.mulRight le_rfl le_rfl t (B.unit p) ≫
    (B.lu le_rfl (B.unit p)).hom) (collage_lu_unit B p)).trans
      ((reassoc_of% (B.triangle le_rfl le_rfl (B.unit p) (B.unit p))) _).symm

/-- The constraints are unital on the left. -/
theorem μ_lu (p : Q) (x : A) :
    B.mulRight le_rfl le_rfl (S.ε p).hom ((S.at₀ p).obj x) ≫ (S.μ p (𝟙_ A) x).hom ≫
        (S.at₀ p).map (λ_ x).hom =
      (B.lu le_rfl ((S.at₀ p).obj x)).hom := by
  rw [μ_hom, at₀_map]
  refine (congrArg (B.mulRight le_rfl le_rfl _ _ ≫ ·)
    (S.Θ_map le_rfl le_rfl _ _ _ _)).trans (Eq.trans ?_ (S.Φ_lu le_rfl x (B.unit p)))
  simp [Θ, ε, map]

/-- The constraints are unital on the right. -/
theorem μ_ru (p : Q) (x : A) :
    B.mulLeft le_rfl le_rfl ((S.at₀ p).obj x) (S.ε p).hom ≫ (S.μ p x (𝟙_ A)).hom ≫
        (S.at₀ p).map (ρ_ x).hom =
      (B.ru le_rfl ((S.at₀ p).obj x)).hom := by
  rw [μ_hom, at₀_map, collage_lu_unit]
  refine (congrArg (B.mulLeft le_rfl le_rfl _ _ ≫ ·)
    (S.Θ_map le_rfl le_rfl _ _ _ _)).trans (Eq.trans ?_ (S.Φ_ru le_rfl x (B.unit p)))
  simp [Θ, ε, map]

variable {p q r : Q}

/-- A value composed with a cell on its right is acting. -/
def σ (g : p ≤ q) (x : A) (m : B.Cell p q g) :
    B.mul le_rfl g ((S.at₀ p).obj x) m ≅ S.obj g x m :=
  S.tlIso le_rfl g x (B.lu g m)

/-- A value composed with a cell on its left is acting. -/
def σ' (g : p ≤ q) (x : A) (m : B.Cell p q g) :
    B.mul g le_rfl m ((S.at₀ q).obj x) ≅ S.obj g x m :=
  S.trIso g le_rfl x (B.ru g m)

theorem σ_hom (g : p ≤ q) (x : A) (m : B.Cell p q g) :
    (S.σ g x m).hom = S.tl le_rfl g x (B.lu g m).hom :=
  rfl

theorem σ'_hom (g : p ≤ q) (x : A) (m : B.Cell p q g) :
    (S.σ' g x m).hom = S.tr g le_rfl x (B.ru g m).hom :=
  rfl

/-- Composing with a value is natural. -/
@[reassoc]
theorem σ_naturality (g : p ≤ q) {x x' : A} (f : x ⟶ x') {m m' : B.Cell p q g} (φ : m ⟶ m') :
    B.mulHom le_rfl g ((S.at₀ p).map f) φ ≫ (S.σ g x' m').hom =
      (S.σ g x m).hom ≫ S.map g f φ := by
  rw [at₀_map, σ_hom, σ_hom]
  exact S.tl_naturality le_rfl g f (by rw [Collage.mulHom_id_left]; exact B.lu_naturality g φ)

/-- Composing with a value is natural. -/
@[reassoc]
theorem σ'_naturality (g : p ≤ q) {x x' : A} (f : x ⟶ x') {m m' : B.Cell p q g} (φ : m ⟶ m') :
    B.mulHom g le_rfl φ ((S.at₀ q).map f) ≫ (S.σ' g x' m').hom =
      (S.σ' g x m).hom ≫ S.map g f φ := by
  rw [at₀_map, σ'_hom, σ'_hom]
  exact S.tr_naturality g le_rfl f (by rw [Collage.mulHom_id_right]; exact B.ru_naturality g φ)

/-- Composing with a value, of a composite. -/
@[reassoc]
theorem σ_mul (g : p ≤ q) (g' : q ≤ r) (x : A) (m : B.Cell p q g) (n : B.Cell q r g') :
    B.mulRight g g' (S.σ g x m).hom n ≫ S.tl g g' x (𝟙 (B.mul g g' m n)) =
      (B.assoc le_rfl g g' ((S.at₀ p).obj x) m n).hom ≫
        (S.σ (g.trans g') x (B.mul g g' m n)).hom := by
  refine (S.tl_tl le_rfl g g' (B.lu g m).hom (𝟙 (B.mul g g' m n)) (𝟙 (B.mul g g' m n))
    (B.lu (g.trans g') (B.mul g g' m n)).hom ?_ x).trans ?_
  · rw [Category.comp_id, ← B.assoc_lu g g' m n]
    simp [Collage.mulLeft]
  · simp [Collage.mulLeft, σ_hom]
    rfl

/-- Composing with a value, of a composite. -/
@[reassoc]
theorem σ'_mul (g : p ≤ q) (g' : q ≤ r) (x : A) (m : B.Cell p q g) (n : B.Cell q r g') :
    (B.assoc g g' le_rfl m n ((S.at₀ r).obj x)).hom ≫ B.mulLeft g g' m (S.σ' g' x n).hom ≫
        S.tr g g' x (𝟙 (B.mul g g' m n)) =
      (S.σ' (g.trans g') x (B.mul g g' m n)).hom := by
  refine (S.tr_tr g g' le_rfl (𝟙 (B.mul g g' m n)) (B.ru (g.trans g') (B.mul g g' m n)).hom
    (B.ru g' n).hom (𝟙 (B.mul g g' m n)) ?_ x).symm.trans ?_
  · rw [Category.comp_id, B.assoc_ru g g' m n]
    simp [Collage.mulRight]
  · simp [Collage.mulRight, σ'_hom]

/-- Composing with a value between two cells. -/
@[reassoc]
theorem σ'_σ (g : p ≤ q) (g' : q ≤ r) (x : A) (m : B.Cell p q g) (n : B.Cell q r g') :
    B.mulRight g g' (S.σ' g x m).hom n ≫ S.tl g g' x (𝟙 (B.mul g g' m n)) =
      (B.assoc g le_rfl g' m ((S.at₀ q).obj x) n).hom ≫ B.mulLeft g g' m (S.σ g' x n).hom ≫
        S.tr g g' x (𝟙 (B.mul g g' m n)) :=
  S.tr_tl g le_rfl g' (B.ru g m).hom (𝟙 (B.mul g g' m n)) (B.lu g' n).hom
    (𝟙 (B.mul g g' m n))
    (by rw [Category.comp_id, Category.comp_id]; exact (B.triangle g g' m n).symm) x

/-- The crossing of a value and a cell. -/
def cross (g : p ≤ q) (x : A) (m : B.Cell p q g) :
    B.mul le_rfl g ((S.at₀ p).obj x) m ≅ B.mul g le_rfl m ((S.at₀ q).obj x) :=
  S.σ g x m ≪≫ (S.σ' g x m).symm

theorem cross_naturality_left (g : p ≤ q) {x y : A} (f : x ⟶ y) (m : B.Cell p q g) :
    B.mulRight le_rfl g ((S.at₀ p).map f) m ≫ (S.cross g y m).hom =
      (S.cross g x m).hom ≫ B.mulLeft g le_rfl m ((S.at₀ q).map f) := by
  rw [← cancel_mono (S.σ' g y m).hom]
  simp only [cross, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, ← Collage.mulHom_id_left, ← Collage.mulHom_id_right]
  rw [S.σ_naturality g f (𝟙 m), S.σ'_naturality g f (𝟙 m), Iso.inv_hom_id_assoc]

theorem cross_naturality_right (g : p ≤ q) (x : A) {m n : B.Cell p q g} (φ : m ⟶ n) :
    B.mulLeft le_rfl g ((S.at₀ p).obj x) φ ≫ (S.cross g x n).hom =
      (S.cross g x m).hom ≫ B.mulRight g le_rfl φ ((S.at₀ q).obj x) := by
  rw [← cancel_mono (S.σ' g x n).hom]
  simp only [cross, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, ← Collage.mulHom_id_left, ← Collage.mulHom_id_right]
  rw [← CategoryTheory.Functor.map_id (S.at₀ p), S.σ_naturality g (𝟙 x) φ,
    ← CategoryTheory.Functor.map_id (S.at₀ q), S.σ'_naturality g (𝟙 x) φ, Iso.inv_hom_id_assoc]

/-- A composite of cells is crossed one factor after the other. -/
theorem cross_comp (g : p ≤ q) (g' : q ≤ r) (x : A) (m : B.Cell p q g) (n : B.Cell q r g') :
    (S.cross (g.trans g') x (B.mul g g' m n)).hom =
      (B.assoc le_rfl g g' ((S.at₀ p).obj x) m n).inv ≫ B.mulRight g g' (S.cross g x m).hom n ≫
        (B.assoc g le_rfl g' m ((S.at₀ q).obj x) n).hom ≫
          B.mulLeft g g' m (S.cross g' x n).hom ≫
            (B.assoc g g' le_rfl m n ((S.at₀ r).obj x)).inv := by
  rw [← cancel_mono (S.σ' (g.trans g') x (B.mul g g' m n)).hom]
  simp only [cross, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, Collage.mulRight_comp, Collage.mulLeft_comp]
  have e₁ : B.mulLeft g g' m (S.σ' g' x n).inv ≫ B.mulLeft g g' m (S.σ' g' x n).hom = 𝟙 _ := by
    simp [Collage.mulLeft]
  have e₂ : B.mulRight g g' (S.σ' g x m).inv n ≫ B.mulRight g g' (S.σ' g x m).hom n = 𝟙 _ := by
    simp [Collage.mulRight]
  rw [← S.σ'_mul g g' x m n, Iso.inv_hom_id_assoc, reassoc_of% e₁, ← S.σ'_σ g g' x m n,
    reassoc_of% e₂, S.σ_mul g g' x m n, Iso.inv_hom_id_assoc]

/-- A tensor product of values crosses one factor after the other. -/
theorem cross_tensor (g : p ≤ q) (x y : A) (m : B.Cell p q g) :
    B.mulRight le_rfl g (S.μ p x y).hom m ≫ (S.cross g (x ⊗ y) m).hom =
      (B.assoc le_rfl le_rfl g ((S.at₀ p).obj x) ((S.at₀ p).obj y) m).hom ≫
        B.mulLeft le_rfl g ((S.at₀ p).obj x) (S.cross g y m).hom ≫
          (B.assoc le_rfl g le_rfl ((S.at₀ p).obj x) m ((S.at₀ q).obj y)).inv ≫
            B.mulRight g le_rfl (S.cross g x m).hom ((S.at₀ q).obj y) ≫
              (B.assoc g le_rfl le_rfl m ((S.at₀ q).obj x) ((S.at₀ q).obj y)).hom ≫
                B.mulLeft g le_rfl m (S.μ q x y).hom := by
  have t₁ := S.Θ_tl le_rfl le_rfl g (B.lu le_rfl (B.unit p)).hom (B.lu g m).hom (B.lu g m).hom
    (B.lu g m).hom (by
      rw [collage_lu_unit]
      exact ((reassoc_of% (B.triangle le_rfl g (B.unit p) m)) _).symm) (𝟙 (x ⊗ y))
  have t₂ := S.tl_Θ le_rfl g le_rfl (B.lu g m).hom (B.ru g m).hom (B.ru g m).hom (B.lu g m).hom
    (by
      erw [B.ru_naturality g (B.lu g m).hom, ← B.assoc_ru le_rfl g (B.unit p) m]
      simp) (𝟙 (x ⊗ y))
  have t₃ := S.tr_Θ g le_rfl le_rfl (B.ru g m).hom (B.ru g m).hom (B.lu le_rfl (B.unit q)).hom
    (B.ru g m).hom ((reassoc_of% (B.triangle g le_rfl m (B.unit q))) _).symm (𝟙 (x ⊗ y))
  rw [← S.μ_hom, ← S.σ_hom, ← S.σ_hom] at t₁
  rw [← S.σ_hom, ← S.σ'_hom] at t₂
  rw [← S.σ'_hom, ← S.σ'_hom, ← S.μ_hom] at t₃
  rw [← cancel_mono (S.σ' g (x ⊗ y) m).hom]
  simp only [cross, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, Collage.mulRight_comp, Collage.mulLeft_comp]
  have e₁ : B.mulLeft le_rfl g ((S.at₀ p).obj x) (S.σ' g y m).inv ≫
      B.mulLeft le_rfl g ((S.at₀ p).obj x) (S.σ' g y m).hom = 𝟙 _ := by
    simp [Collage.mulLeft]
  have e₂ : B.mulRight g le_rfl (S.σ' g x m).inv ((S.at₀ q).obj y) ≫
      B.mulRight g le_rfl (S.σ' g x m).hom ((S.at₀ q).obj y) = 𝟙 _ := by
    simp [Collage.mulRight]
  erw [← t₃, reassoc_of% e₂, t₂, Iso.inv_hom_id_assoc, reassoc_of% e₁]
  exact t₁

end SideAction

end BraidedDualizability.BrTensModel

end
