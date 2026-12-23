import Canon.PrTensor.Presentation.Proofs.Model.Level

/-!
# Actions of a monoidal category on the cells of a collage

A monoidal category acts on a collage when it acts on every category of cells and composing two
acted cells is acting by the tensor product on their composite, coherently with associators and
units. The cells at a side of a plane act so on the cells in the middle, composition along the
other direction being that of the collage.

## Main definitions

* `BraidedDualizability.BrTensModel.SideAction`: such actions;
* `BraidedDualizability.BrTensModel.SideAction.Θ`: the comparison followed by a morphism of the
  acting category;
* `BraidedDualizability.BrTensModel.SideAction.tl`, `SideAction.tr`: an acted cell composed with
  a cell on either side.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

/-- An action of a monoidal category on every category of cells of a collage, turning composition
into the tensor product. -/
structure SideAction {k : Type u} [Field k] {Q : Type} [Preorder Q] (B : Collage k Q)
    (A : Type (u + 1)) [Category.{u} A] [MonoidalCategory A] where
  /-- The action on the cells from `p` to `q`. -/
  act : ∀ (p q : Q) (g : p ≤ q), A ⥤ B.Cell p q g ⥤ B.Cell p q g
  /-- A composite of acted cells is the composite acted on by the tensor product. -/
  Φ : ∀ {p q r : Q} (g : p ≤ q) (g' : q ≤ r) (x : A) (m : B.Cell p q g) (y : A)
    (n : B.Cell q r g'),
    B.mul g g' (((act p q g).obj x).obj m) (((act q r g').obj y).obj n) ≅
      ((act p r (g.trans g')).obj (x ⊗ y)).obj (B.mul g g' m n)
  /-- The comparison is natural. -/
  Φ_naturality : ∀ {p q r : Q} (g : p ≤ q) (g' : q ≤ r) {x x' : A} (f : x ⟶ x')
    {m m' : B.Cell p q g} (φ : m ⟶ m') {y y' : A} (f' : y ⟶ y') {n n' : B.Cell q r g'}
    (ψ : n ⟶ n'),
    B.mulHom g g' (bimap (act p q g) f φ) (bimap (act q r g') f' ψ) ≫ (Φ g g' x' m' y' n').hom =
      (Φ g g' x m y n).hom ≫
        bimap (act p r (g.trans g')) (f ⊗ₘ f') (B.mulHom g g' φ ψ)
  /-- The comparison is associative. -/
  Φ_assoc : ∀ {p q r s : Q} (g : p ≤ q) (g' : q ≤ r) (g'' : r ≤ s) (x : A) (m : B.Cell p q g)
    (y : A) (n : B.Cell q r g') (z : A) (o : B.Cell r s g''),
    B.mulRight (g.trans g') g'' (Φ g g' x m y n).hom (((act r s g'').obj z).obj o) ≫
        (Φ (g.trans g') g'' (x ⊗ y) (B.mul g g' m n) z o).hom ≫
          bimap (act p s ((g.trans g').trans g'')) (α_ x y z).hom (B.assoc g g' g'' m n o).hom =
      (B.assoc g g' g'' _ _ _).hom ≫
        B.mulLeft g (g'.trans g'') (((act p q g).obj x).obj m) (Φ g' g'' y n z o).hom ≫
          (Φ g (g'.trans g'') x m (y ⊗ z) (B.mul g' g'' n o)).hom
  /-- The unit acts as the identity. -/
  j : ∀ {p q : Q} (g : p ≤ q) (m : B.Cell p q g), ((act p q g).obj (𝟙_ A)).obj m ≅ m
  /-- The unit isomorphism is natural. -/
  j_naturality : ∀ {p q : Q} (g : p ≤ q) {m m' : B.Cell p q g} (φ : m ⟶ m'),
    bimap (act p q g) (𝟙 (𝟙_ A)) φ ≫ (j g m').hom = (j g m).hom ≫ φ
  /-- The unit isomorphism is multiplicative. -/
  Φ_j : ∀ {p q r : Q} (g : p ≤ q) (g' : q ≤ r) (m : B.Cell p q g) (n : B.Cell q r g'),
    (Φ g g' (𝟙_ A) m (𝟙_ A) n).hom ≫
        bimap (act p r (g.trans g')) (λ_ (𝟙_ A)).hom (𝟙 (B.mul g g' m n)) ≫
          (j (g.trans g') (B.mul g g' m n)).hom =
      B.mulHom g g' (j g m).hom (j g' n).hom
  /-- The comparison is unital on the left. -/
  Φ_lu : ∀ {p q : Q} (g : p ≤ q) (x : A) (m : B.Cell p q g),
    B.mulRight le_rfl g (j le_rfl (B.unit p)).inv (((act p q g).obj x).obj m) ≫
        (Φ le_rfl g (𝟙_ A) (B.unit p) x m).hom ≫
          bimap (act p q g) (λ_ x).hom (B.lu g m).hom =
      (B.lu g (((act p q g).obj x).obj m)).hom
  /-- The comparison is unital on the right. -/
  Φ_ru : ∀ {p q : Q} (g : p ≤ q) (x : A) (m : B.Cell p q g),
    B.mulLeft g le_rfl (((act p q g).obj x).obj m) (j le_rfl (B.unit q)).inv ≫
        (Φ g le_rfl x m (𝟙_ A) (B.unit q)).hom ≫
          bimap (act p q g) (ρ_ x).hom (B.ru g m).hom =
      (B.ru g (((act p q g).obj x).obj m)).hom

namespace SideAction

variable {k : Type u} [Field k] {Q : Type} [Preorder Q] {B : Collage k Q} {A : Type (u + 1)}
  [Category.{u} A] [MonoidalCategory A] (S : SideAction B A)

/-- An acted cell. -/
abbrev obj {p q : Q} (g : p ≤ q) (x : A) (m : B.Cell p q g) : B.Cell p q g :=
  ((S.act p q g).obj x).obj m

/-- The action on a pair of morphisms. -/
abbrev map {p q : Q} (g : p ≤ q) {x x' : A} (f : x ⟶ x') {m m' : B.Cell p q g} (φ : m ⟶ m') :
    S.obj g x m ⟶ S.obj g x' m' :=
  bimap (S.act p q g) f φ

/-- The action on a pair of isomorphisms. -/
def mapIso {p q : Q} (g : p ≤ q) {x x' : A} (f : x ≅ x') {m m' : B.Cell p q g} (φ : m ≅ m') :
    S.obj g x m ≅ S.obj g x' m' where
  hom := S.map g f.hom φ.hom
  inv := S.map g f.inv φ.inv
  hom_inv_id := by rw [bimap_comp, f.hom_inv_id, φ.hom_inv_id, bimap_id]
  inv_hom_id := by rw [bimap_comp, f.inv_hom_id, φ.inv_hom_id, bimap_id]

@[simp]
theorem mapIso_hom {p q : Q} (g : p ≤ q) {x x' : A} (f : x ≅ x') {m m' : B.Cell p q g}
    (φ : m ≅ m') : (S.mapIso g f φ).hom = S.map g f.hom φ.hom :=
  rfl

/-- The inverse of the unit isomorphism is natural. -/
@[reassoc]
theorem j_inv_naturality {p q : Q} (g : p ≤ q) {m m' : B.Cell p q g} (φ : m ⟶ m') :
    φ ≫ (S.j g m').inv = (S.j g m).inv ≫ S.map g (𝟙 (𝟙_ A)) φ := by
  rw [Iso.comp_inv_eq, Category.assoc, S.j_naturality, Iso.inv_hom_id_assoc]

variable {p q r s : Q}

/-- The comparison followed by a morphism of the acting category and a morphism of cells. -/
def Θ (g : p ≤ q) (g' : q ≤ r) {x y z : A} (v : x ⊗ y ⟶ z) {m : B.Cell p q g}
    {n : B.Cell q r g'} {o : B.Cell p r (g.trans g')} (φ : B.mul g g' m n ⟶ o) :
    B.mul g g' (S.obj g x m) (S.obj g' y n) ⟶ S.obj (g.trans g') z o :=
  (S.Φ g g' x m y n).hom ≫ S.map (g.trans g') v φ

/-- The comparison followed by two morphisms is natural. -/
@[reassoc]
theorem Θ_naturality (g : p ≤ q) (g' : q ≤ r) {x y z x' y' z' : A} (v : x ⊗ y ⟶ z)
    (v' : x' ⊗ y' ⟶ z') {f : x ⟶ x'} {f' : y ⟶ y'} {e : z ⟶ z'}
    (h : (f ⊗ₘ f') ≫ v' = v ≫ e) {m m' : B.Cell p q g} {n n' : B.Cell q r g'}
    {o o' : B.Cell p r (g.trans g')} {φ : B.mul g g' m n ⟶ o} {φ' : B.mul g g' m' n' ⟶ o'}
    {a : m ⟶ m'} {b : n ⟶ n'} {c : o ⟶ o'} (h' : B.mulHom g g' a b ≫ φ' = φ ≫ c) :
    B.mulHom g g' (S.map g f a) (S.map g' f' b) ≫ S.Θ g g' v' φ' =
      S.Θ g g' v φ ≫ S.map (g.trans g') e c := by
  simp only [Θ, map, Category.assoc]
  rw [← Category.assoc, S.Φ_naturality, Category.assoc, bimap_comp, bimap_comp, h, h']

/-- The comparison followed by two morphisms is associative. -/
theorem Θ_assoc (g : p ≤ q) (g' : q ≤ r) (g'' : r ≤ s) {x y z xy yz w : A} (v : x ⊗ y ⟶ xy)
    (v₁ : xy ⊗ z ⟶ w) (v' : y ⊗ z ⟶ yz) (v₂ : x ⊗ yz ⟶ w)
    (h : v ▷ z ≫ v₁ = (α_ x y z).hom ≫ x ◁ v' ≫ v₂) {m : B.Cell p q g} {n : B.Cell q r g'}
    {o : B.Cell r s g''} {mn : B.Cell p r (g.trans g')} {no : B.Cell q s (g'.trans g'')}
    {out : B.Cell p s ((g.trans g').trans g'')} (φ : B.mul g g' m n ⟶ mn)
    (φ₁ : B.mul (g.trans g') g'' mn o ⟶ out) (φ' : B.mul g' g'' n o ⟶ no)
    (φ₂ : B.mul g (g'.trans g'') m no ⟶ out)
    (h' : B.mulRight (g.trans g') g'' φ o ≫ φ₁ =
      (B.assoc g g' g'' m n o).hom ≫ B.mulLeft g (g'.trans g'') m φ' ≫ φ₂) :
    B.mulRight (g.trans g') g'' (S.Θ g g' v φ) (S.obj g'' z o) ≫
        S.Θ (g.trans g') g'' v₁ φ₁ =
      (B.assoc g g' g'' (S.obj g x m) (S.obj g' y n) (S.obj g'' z o)).hom ≫
        B.mulLeft g (g'.trans g'') (S.obj g x m) (S.Θ g' g'' v' φ') ≫
          S.Θ g (g'.trans g'') v₂ φ₂ := by
  have e₁ : B.mulRight (g.trans g') g'' (S.map (g.trans g') v φ) (S.obj g'' z o) ≫
        (S.Φ (g.trans g') g'' xy mn z o).hom =
      (S.Φ (g.trans g') g'' (x ⊗ y) (B.mul g g' m n) z o).hom ≫
        S.map ((g.trans g').trans g'') (v ▷ z) (B.mulRight (g.trans g') g'' φ o) := by
    simpa [map, obj, Collage.mulHom, Collage.mulLeft, Collage.mulRight] using
      S.Φ_naturality (g.trans g') g'' v φ (𝟙 z) (𝟙 o)
  have e₂ : B.mulLeft g (g'.trans g'') (S.obj g x m) (S.map (g'.trans g'') v' φ') ≫
        (S.Φ g (g'.trans g'') x m yz no).hom =
      (S.Φ g (g'.trans g'') x m (y ⊗ z) (B.mul g' g'' n o)).hom ≫
        S.map (g.trans (g'.trans g'')) (x ◁ v') (B.mulLeft g (g'.trans g'') m φ') := by
    simpa [map, obj, Collage.mulHom, Collage.mulLeft, Collage.mulRight] using
      S.Φ_naturality g (g'.trans g'') (𝟙 x) (𝟙 m) v' φ'
  simp only [Θ, Collage.mulRight_comp, Collage.mulLeft_comp, Category.assoc]
  rw [reassoc_of% e₁, reassoc_of% e₂]
  simp only [map, bimap_comp]
  rw [h, h', ← reassoc_of% (S.Φ_assoc g g' g'' x m y n z o)]
  simp [bimap_comp]

/-- Associativity of the comparison, with morphisms into the acted cells absorbed. -/
theorem Θ_assoc_absorb (g : p ≤ q) (g' : q ≤ r) (g'' : r ≤ s) {x y z xy yz w : A}
    (v : x ⊗ y ⟶ xy) (v₁ : xy ⊗ z ⟶ w) (v' : y ⊗ z ⟶ yz) (v₂ : x ⊗ yz ⟶ w)
    (h : v ▷ z ≫ v₁ = (α_ x y z).hom ≫ x ◁ v' ≫ v₂) {m : B.Cell p q g} {n : B.Cell q r g'}
    {o : B.Cell r s g''} {mn : B.Cell p r (g.trans g')} {no : B.Cell q s (g'.trans g'')}
    {out : B.Cell p s ((g.trans g').trans g'')} (φ : B.mul g g' m n ⟶ mn)
    (φ₁ : B.mul (g.trans g') g'' mn o ⟶ out) (φ' : B.mul g' g'' n o ⟶ no)
    (φ₂ : B.mul g (g'.trans g'') m no ⟶ out)
    (h' : B.mulRight (g.trans g') g'' φ o ≫ φ₁ =
      (B.assoc g g' g'' m n o).hom ≫ B.mulLeft g (g'.trans g'') m φ' ≫ φ₂)
    {X : B.Cell p q g} {Y : B.Cell q r g'} {Z : B.Cell r s g''} (a : X ⟶ S.obj g x m)
    (b : Y ⟶ S.obj g' y n) (c : Z ⟶ S.obj g'' z o) :
    B.mulRight (g.trans g') g'' (B.mulHom g g' a b ≫ S.Θ g g' v φ) Z ≫
        B.mulHom (g.trans g') g'' (𝟙 _) c ≫ S.Θ (g.trans g') g'' v₁ φ₁ =
      (B.assoc g g' g'' X Y Z).hom ≫
        B.mulLeft g (g'.trans g'') X (B.mulHom g' g'' b c ≫ S.Θ g' g'' v' φ') ≫
          B.mulHom g (g'.trans g'') a (𝟙 _) ≫ S.Θ g (g'.trans g'') v₂ φ₂ := by
  have e := S.Θ_assoc g g' g'' v v₁ v' v₂ h φ φ₁ φ' φ₂ h'
  simp only [← Collage.mulHom_id_right, ← Collage.mulHom_id_left,
    Collage.mulHom_comp_assoc, Category.id_comp, Category.comp_id] at e ⊢
  have e₁ : B.mulHom (g.trans g') g'' (B.mulHom g g' a b ≫ S.Θ g g' v φ) c =
      B.mulHom (g.trans g') g'' (B.mulHom g g' a b) c ≫
        B.mulHom (g.trans g') g'' (S.Θ g g' v φ) (𝟙 _) := by
    rw [Collage.mulHom_comp, Category.comp_id]
  have e₂ : B.mulHom g (g'.trans g'') a (B.mulHom g' g'' b c ≫ S.Θ g' g'' v' φ') =
      B.mulHom g (g'.trans g'') a (B.mulHom g' g'' b c) ≫
        B.mulHom g (g'.trans g'') (𝟙 _) (S.Θ g' g'' v' φ') := by
    rw [Collage.mulHom_comp, Category.comp_id]
  rw [e₁, e₂, Category.assoc, Category.assoc, e]
  rw [reassoc_of% (B.assoc_naturality g g' g'' a b c)]

/-- An acted cell composed with a cell on its right. -/
def tl (g : p ≤ q) (g' : q ≤ r) (x : A) {m : B.Cell p q g} {n : B.Cell q r g'}
    {o : B.Cell p r (g.trans g')} (φ : B.mul g g' m n ⟶ o) :
    B.mul g g' (S.obj g x m) n ⟶ S.obj (g.trans g') x o :=
  B.mulHom g g' (𝟙 _) (S.j g' n).inv ≫ S.Θ g g' (ρ_ x).hom φ

/-- An acted cell composed with a cell on its left. -/
def tr (g : p ≤ q) (g' : q ≤ r) (x : A) {m : B.Cell p q g} {n : B.Cell q r g'}
    {o : B.Cell p r (g.trans g')} (φ : B.mul g g' m n ⟶ o) :
    B.mul g g' m (S.obj g' x n) ⟶ S.obj (g.trans g') x o :=
  B.mulHom g g' (S.j g m).inv (𝟙 _) ≫ S.Θ g g' (λ_ x).hom φ

/-- The comparison followed by two isomorphisms. -/
def ΘIso (g : p ≤ q) (g' : q ≤ r) {x y z : A} (v : x ⊗ y ≅ z) {m : B.Cell p q g}
    {n : B.Cell q r g'} {o : B.Cell p r (g.trans g')} (φ : B.mul g g' m n ≅ o) :
    B.mul g g' (S.obj g x m) (S.obj g' y n) ≅ S.obj (g.trans g') z o :=
  S.Φ g g' x m y n ≪≫ S.mapIso (g.trans g') v φ

/-- An acted cell composed with a cell on its right, as an isomorphism. -/
def tlIso (g : p ≤ q) (g' : q ≤ r) (x : A) {m : B.Cell p q g} {n : B.Cell q r g'}
    {o : B.Cell p r (g.trans g')} (φ : B.mul g g' m n ≅ o) :
    B.mul g g' (S.obj g x m) n ≅ S.obj (g.trans g') x o :=
  B.mulIso g g' (Iso.refl _) (S.j g' n).symm ≪≫ S.ΘIso g g' (ρ_ x) φ

/-- An acted cell composed with a cell on its left, as an isomorphism. -/
def trIso (g : p ≤ q) (g' : q ≤ r) (x : A) {m : B.Cell p q g} {n : B.Cell q r g'}
    {o : B.Cell p r (g.trans g')} (φ : B.mul g g' m n ≅ o) :
    B.mul g g' m (S.obj g' x n) ≅ S.obj (g.trans g') x o :=
  B.mulIso g g' (S.j g m).symm (Iso.refl _) ≪≫ S.ΘIso g g' (λ_ x) φ

/-- An acted cell composed on its right is natural. -/
@[reassoc]
theorem tl_naturality (g : p ≤ q) (g' : q ≤ r) {x x' : A} (f : x ⟶ x') {m m' : B.Cell p q g}
    {n n' : B.Cell q r g'} {o o' : B.Cell p r (g.trans g')} {φ : B.mul g g' m n ⟶ o}
    {φ' : B.mul g g' m' n' ⟶ o'} {a : m ⟶ m'} {b : n ⟶ n'} {c : o ⟶ o'}
    (h : B.mulHom g g' a b ≫ φ' = φ ≫ c) :
    B.mulHom g g' (S.map g f a) b ≫ S.tl g g' x' φ' =
      S.tl g g' x φ ≫ S.map (g.trans g') f c := by
  rw [tl, tl, Category.assoc, ← S.Θ_naturality g g' (ρ_ x).hom (ρ_ x').hom (f := f)
    (f' := 𝟙 (𝟙_ A)) (e := f) (by simp) h, Collage.mulHom_comp_assoc,
    Collage.mulHom_comp_assoc, Category.comp_id, Category.id_comp, S.j_inv_naturality]

/-- An acted cell composed on its left is natural. -/
@[reassoc]
theorem tr_naturality (g : p ≤ q) (g' : q ≤ r) {x x' : A} (f : x ⟶ x') {m m' : B.Cell p q g}
    {n n' : B.Cell q r g'} {o o' : B.Cell p r (g.trans g')} {φ : B.mul g g' m n ⟶ o}
    {φ' : B.mul g g' m' n' ⟶ o'} {a : m ⟶ m'} {b : n ⟶ n'} {c : o ⟶ o'}
    (h : B.mulHom g g' a b ≫ φ' = φ ≫ c) :
    B.mulHom g g' a (S.map g' f b) ≫ S.tr g g' x' φ' =
      S.tr g g' x φ ≫ S.map (g.trans g') f c := by
  rw [tr, tr, Category.assoc, ← S.Θ_naturality g g' (λ_ x).hom (λ_ x').hom
    (f := 𝟙 (𝟙_ A)) (f' := f) (e := f) (by simp) h, Collage.mulHom_comp_assoc,
    Collage.mulHom_comp_assoc, Category.comp_id, Category.id_comp, S.j_inv_naturality]

/-- The inverse of the unit isomorphism after a composite. -/
theorem j_inv_mul (g : p ≤ q) (g' : q ≤ r) {m : B.Cell p q g} {n : B.Cell q r g'}
    {o : B.Cell p r (g.trans g')} (φ : B.mul g g' m n ⟶ o) :
    φ ≫ (S.j (g.trans g') o).inv =
      B.mulHom g g' (S.j g m).inv (S.j g' n).inv ≫ S.Θ g g' (λ_ (𝟙_ A)).hom φ := by
  rw [← cancel_mono (S.j (g.trans g') o).hom, Category.assoc, Iso.inv_hom_id, Category.assoc,
    Θ, Category.assoc, Category.comp_id]
  have e := S.j_naturality (g.trans g') φ
  have e' : S.map (g.trans g') (λ_ (𝟙_ A)).hom φ = S.map (g.trans g') (λ_ (𝟙_ A)).hom (𝟙 _) ≫
      S.map (g.trans g') (𝟙 _) φ := by
    simp [map, bimap_comp]
  rw [e', Category.assoc, e, reassoc_of% (S.Φ_j g g' m n), Collage.mulHom_comp_assoc,
    Iso.inv_hom_id, Iso.inv_hom_id, Collage.mulHom_id, Category.id_comp]

end SideAction

end BraidedDualizability.BrTensModel

end
