import Canon.PrTensor.Presentation.Proofs.Model.Level

/-!
# Squares over a morphism of collages

For a morphism `F` of collages and comparison maps `a : X' ⟶ F X`, `b : Y' ⟶ F Y`, a map
`X' ⟶ Y'` lies over a map `X ⟶ Y` when the evident square commutes. Lying over is closed under
composition, inverses and composites of cells, and contains the associators and the unitors. An
equation between pasted structure maps of two collages is thereby reduced to one square for each
of their pieces.

## Main definitions

* `BraidedDualizability.BrTensModel.LiesOver`: a map lies over another.
* `BraidedDualizability.BrTensModel.pairMap`: the comparison of a composite of two cells.
-/

noncomputable section

open CategoryTheory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {P : Type} [Preorder P] {B B' : Collage k P}
  (F : CollageHom B B')

/-- The square of a map `f'` of cells of the target, two comparisons and the image of a map `f` of
cells of the source commutes. -/
def LiesOver {i j : P} {h : i ≤ j} {X Y : B.Cell i j h} {X' Y' : B'.Cell i j h}
    (a : X' ⟶ (F.app i j h).obj X) (b : Y' ⟶ (F.app i j h).obj Y) (f' : X' ⟶ Y') (f : X ⟶ Y) :
    Prop :=
  f' ≫ b = a ≫ (F.app i j h).map f

/-- The comparison of a composite of two cells from those of the factors. -/
def pairMap {i j l : P} (h : i ≤ j) (h' : j ≤ l) {X : B.Cell i j h} {Y : B.Cell j l h'}
    {X' : B'.Cell i j h} {Y' : B'.Cell j l h'} (a : X' ⟶ (F.app i j h).obj X)
    (b : Y' ⟶ (F.app j l h').obj Y) :
    B'.mul h h' X' Y' ⟶ (F.app i l (h.trans h')).obj (B.mul h h' X Y) :=
  B'.mulHom h h' a b ≫ (F.μ h h' X Y).hom

namespace LiesOver

variable {F} {i j l p : P} {h : i ≤ j} {h' : j ≤ l} {h'' : l ≤ p}

theorem eq {X Y : B.Cell i j h} {X' Y' : B'.Cell i j h} {a : X' ⟶ (F.app i j h).obj X}
    {b : Y' ⟶ (F.app i j h).obj Y} {f' : X' ⟶ Y'} {f : X ⟶ Y} (e : LiesOver F a b f' f) :
    f' ≫ b = a ≫ (F.app i j h).map f :=
  e

/-- An identity lies over an identity. -/
theorem refl {X : B.Cell i j h} {X' : B'.Cell i j h} (a : X' ⟶ (F.app i j h).obj X) :
    LiesOver F a a (𝟙 X') (𝟙 X) := by
  simp [LiesOver]

/-- Composites of maps that lie over maps lie over their composites. -/
theorem comp {X Y Z : B.Cell i j h} {X' Y' Z' : B'.Cell i j h}
    {a : X' ⟶ (F.app i j h).obj X} {b : Y' ⟶ (F.app i j h).obj Y}
    {c : Z' ⟶ (F.app i j h).obj Z} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g' : Y' ⟶ Z'} {g : Y ⟶ Z}
    (e : LiesOver F a b f' f) (e' : LiesOver F b c g' g) :
    LiesOver F a c (f' ≫ g') (f ≫ g) := by
  unfold LiesOver at e e' ⊢
  rw [Category.assoc, e', reassoc_of% e, Functor.map_comp]

/-- The inverse of an isomorphism lying over an isomorphism lies over its inverse. -/
theorem symm {X Y : B.Cell i j h} {X' Y' : B'.Cell i j h} {a : X' ⟶ (F.app i j h).obj X}
    {b : Y' ⟶ (F.app i j h).obj Y} {f' : X' ≅ Y'} {f : X ≅ Y}
    (e : LiesOver F a b f'.hom f.hom) : LiesOver F b a f'.inv f.inv := by
  unfold LiesOver at e ⊢
  rw [Iso.inv_comp_eq, ← Category.assoc, e, Category.assoc, ← Functor.map_comp, f.hom_inv_id,
    CategoryTheory.Functor.map_id, Category.comp_id]

/-- Composites of cells of maps that lie over maps lie over the composites of these. -/
theorem mulHom {X₁ Y₁ : B.Cell i j h} {X₁' Y₁' : B'.Cell i j h} {X₂ Y₂ : B.Cell j l h'}
    {X₂' Y₂' : B'.Cell j l h'} {a₁ : X₁' ⟶ (F.app i j h).obj X₁}
    {b₁ : Y₁' ⟶ (F.app i j h).obj Y₁} {a₂ : X₂' ⟶ (F.app j l h').obj X₂}
    {b₂ : Y₂' ⟶ (F.app j l h').obj Y₂} {f' : X₁' ⟶ Y₁'} {f : X₁ ⟶ Y₁} {g' : X₂' ⟶ Y₂'}
    {g : X₂ ⟶ Y₂} (e₁ : LiesOver F a₁ b₁ f' f) (e₂ : LiesOver F a₂ b₂ g' g) :
    LiesOver F (pairMap F h h' a₁ a₂) (pairMap F h h' b₁ b₂) (B'.mulHom h h' f' g')
      (B.mulHom h h' f g) := by
  unfold LiesOver at e₁ e₂ ⊢
  unfold pairMap
  rw [B'.mulHom_comp_assoc, e₁, e₂, ← B'.mulHom_comp_assoc, F.μ_naturality, Category.assoc]

/-- The same with the second factor fixed. -/
theorem mulRight {X₁ Y₁ : B.Cell i j h} {X₁' Y₁' : B'.Cell i j h} {Z : B.Cell j l h'}
    {Z' : B'.Cell j l h'} {a₁ : X₁' ⟶ (F.app i j h).obj X₁}
    {b₁ : Y₁' ⟶ (F.app i j h).obj Y₁} (c : Z' ⟶ (F.app j l h').obj Z) {f' : X₁' ⟶ Y₁'}
    {f : X₁ ⟶ Y₁} (e : LiesOver F a₁ b₁ f' f) :
    LiesOver F (pairMap F h h' a₁ c) (pairMap F h h' b₁ c) (B'.mulRight h h' f' Z')
      (B.mulRight h h' f Z) := by
  simpa only [Collage.mulHom_id_right] using e.mulHom (refl c)

/-- The same with the first factor fixed. -/
theorem mulLeft {Z : B.Cell i j h} {Z' : B'.Cell i j h} {X₂ Y₂ : B.Cell j l h'}
    {X₂' Y₂' : B'.Cell j l h'} (c : Z' ⟶ (F.app i j h).obj Z)
    {a₂ : X₂' ⟶ (F.app j l h').obj X₂} {b₂ : Y₂' ⟶ (F.app j l h').obj Y₂} {g' : X₂' ⟶ Y₂'}
    {g : X₂ ⟶ Y₂} (e : LiesOver F a₂ b₂ g' g) :
    LiesOver F (pairMap F h h' c a₂) (pairMap F h h' c b₂) (B'.mulLeft h h' Z' g')
      (B.mulLeft h h' Z g) := by
  simpa only [Collage.mulHom_id_left] using (refl c).mulHom e

/-- The associator lies over the associator. -/
theorem assoc {X : B.Cell i j h} {Y : B.Cell j l h'} {Z : B.Cell l p h''}
    {X' : B'.Cell i j h} {Y' : B'.Cell j l h'} {Z' : B'.Cell l p h''}
    (a : X' ⟶ (F.app i j h).obj X) (b : Y' ⟶ (F.app j l h').obj Y)
    (c : Z' ⟶ (F.app l p h'').obj Z) :
    LiesOver F (pairMap F (h.trans h') h'' (pairMap F h h' a b) c)
      (pairMap F h (h'.trans h'') a (pairMap F h' h'' b c)) (B'.assoc h h' h'' X' Y' Z').hom
      (B.assoc h h' h'' X Y Z).hom := by
  unfold LiesOver pairMap
  have e₁ : B'.mulHom h (h'.trans h'') a (B'.mulHom h' h'' b c ≫ (F.μ h' h'' Y Z).hom) =
      B'.mulHom h (h'.trans h'') a (B'.mulHom h' h'' b c) ≫
        B'.mulLeft h (h'.trans h'') _ (F.μ h' h'' Y Z).hom := by
    rw [← B'.mulHom_id_left, B'.mulHom_comp, Category.comp_id]
  have e₂ : B'.mulHom (h.trans h') h'' (B'.mulHom h h' a b ≫ (F.μ h h' X Y).hom) c =
      B'.mulHom (h.trans h') h'' (B'.mulHom h h' a b) c ≫
        B'.mulRight (h.trans h') h'' (F.μ h h' X Y).hom _ := by
    rw [← B'.mulHom_id_right, B'.mulHom_comp, Category.comp_id]
  simp only [e₁, e₂, Category.assoc]
  rw [← B'.assoc_naturality_assoc, F.μ_assoc]

/-- The left unitor lies over the left unitor. -/
theorem leftUnitor {X : B.Cell i j h} {X' : B'.Cell i j h}
    (a : X' ⟶ (F.app i j h).obj X) :
    LiesOver F (pairMap F le_rfl h (F.ε i).hom a) a (B'.lu h X').hom (B.lu h X).hom := by
  unfold LiesOver pairMap
  rw [← B'.lu_naturality, ← F.μ_lu h X, ← B'.mulHom_id_left le_rfl h,
    ← B'.mulHom_id_right le_rfl h, B'.mulHom_comp_assoc, Category.id_comp, Category.comp_id,
    Category.assoc]

/-- The right unitor lies over the right unitor. -/
theorem rightUnitor {X : B.Cell i j h} {X' : B'.Cell i j h}
    (a : X' ⟶ (F.app i j h).obj X) :
    LiesOver F (pairMap F h le_rfl a (F.ε j).hom) a (B'.ru h X').hom (B.ru h X).hom := by
  unfold LiesOver pairMap
  rw [← B'.ru_naturality, ← F.μ_ru h X, ← B'.mulHom_id_left h le_rfl,
    ← B'.mulHom_id_right h le_rfl, B'.mulHom_comp_assoc, Category.id_comp, Category.comp_id,
    Category.assoc]

end LiesOver

end BraidedDualizability.BrTensModel

end
