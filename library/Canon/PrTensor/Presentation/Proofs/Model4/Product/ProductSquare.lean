import Canon.PrTensor.Presentation.Proofs.Model.Level

/-!
# Squares over a product of collages

For a product `Φ` of collages and comparisons `a : X' ⟶ Φ (X₁, X₂)`, `b : Y' ⟶ Φ (Y₁, Y₂)`, a map
`X' ⟶ Y'` lies over a pair of maps when the evident square commutes. Lying over is closed under
composition, inverses and composites of cells, and contains the associators, so it passes to
every exchange pasted from a crossing and associators.

## Main definitions

* `BraidedDualizability.BrTensModel.productPair`: the comparison of a composite of two cells with
  the product of the composites;
* `BraidedDualizability.BrTensModel.ProductLiesOver`: a map lies over a pair of maps.

## Main results

* `BraidedDualizability.BrTensModel.ProductLiesOver.exchange`: an exchange of middle factors along
  a crossing lies over the exchanges along the two crossings below it.
-/

noncomputable section

open CategoryTheory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {P : Type} [Preorder P] {A B C : Collage k P}
  (Φ : CollageProduct A B C)

/-- The comparison of a composite of two cells from those of the factors. -/
def productPair {i j l : P} (h : i ≤ j) (h' : j ≤ l) {X₁ : A.Cell i j h} {X₂ : B.Cell i j h}
    {Y₁ : A.Cell j l h'} {Y₂ : B.Cell j l h'} {X : C.Cell i j h} {Y : C.Cell j l h'}
    (a : X ⟶ Φ.obj h X₁ X₂) (b : Y ⟶ Φ.obj h' Y₁ Y₂) :
    C.mul h h' X Y ⟶ Φ.obj (h.trans h') (A.mul h h' X₁ Y₁) (B.mul h h' X₂ Y₂) :=
  C.mulHom h h' a b ≫ (Φ.interchange h h' X₁ X₂ Y₁ Y₂).hom

/-- A map of the first factor composes into the comparison of that factor. -/
theorem mulRight_productPair {i j l : P} (h : i ≤ j) (h' : j ≤ l) {X₁ : A.Cell i j h}
    {X₂ : B.Cell i j h} {Y₁ : A.Cell j l h'} {Y₂ : B.Cell j l h'} {W X : C.Cell i j h}
    {Y : C.Cell j l h'} (f : W ⟶ X) (a : X ⟶ Φ.obj h X₁ X₂) (b : Y ⟶ Φ.obj h' Y₁ Y₂) :
    C.mulRight h h' f Y ≫ productPair Φ h h' a b = productPair Φ h h' (f ≫ a) b := by
  unfold productPair
  rw [← C.mulHom_id_right h h', C.mulHom_comp_assoc, Category.id_comp]

/-- A map of the second factor composes into the comparison of that factor. -/
theorem mulLeft_productPair {i j l : P} (h : i ≤ j) (h' : j ≤ l) {X₁ : A.Cell i j h}
    {X₂ : B.Cell i j h} {Y₁ : A.Cell j l h'} {Y₂ : B.Cell j l h'} {X : C.Cell i j h}
    {W Y : C.Cell j l h'} (f : W ⟶ Y) (a : X ⟶ Φ.obj h X₁ X₂) (b : Y ⟶ Φ.obj h' Y₁ Y₂) :
    C.mulLeft h h' X f ≫ productPair Φ h h' a b = productPair Φ h h' a (f ≫ b) := by
  unfold productPair
  rw [← C.mulHom_id_left h h', C.mulHom_comp_assoc, Category.id_comp]

/-- Maps before a comparison of a composite pass into the comparisons of the factors. -/
theorem mulHom_productPair {i j l : P} (h : i ≤ j) (h' : j ≤ l) {X₁ : A.Cell i j h}
    {X₂ : B.Cell i j h} {Y₁ : A.Cell j l h'} {Y₂ : B.Cell j l h'} {W X : C.Cell i j h}
    {V Y : C.Cell j l h'} (u : W ⟶ X) (v : V ⟶ Y) (a : X ⟶ Φ.obj h X₁ X₂)
    (b : Y ⟶ Φ.obj h' Y₁ Y₂) :
    C.mulHom h h' u v ≫ productPair Φ h h' a b = productPair Φ h h' (u ≫ a) (v ≫ b) := by
  simp only [productPair, C.mulHom_comp_assoc]

/-- Two cells compared by identities are compared by the exchange. -/
theorem productPair_id {i j l : P} (h : i ≤ j) (h' : j ≤ l) (X₁ : A.Cell i j h)
    (X₂ : B.Cell i j h) (Y₁ : A.Cell j l h') (Y₂ : B.Cell j l h') :
    productPair Φ h h' (𝟙 (Φ.obj h X₁ X₂)) (𝟙 (Φ.obj h' Y₁ Y₂)) =
      (Φ.interchange h h' X₁ X₂ Y₁ Y₂).hom := by
  simp [productPair]

/-- The square of a map `f'` of cells of the target, two comparisons and the product of two maps
of cells of the factors commutes. -/
def ProductLiesOver {i j : P} {h : i ≤ j} {X₁ Y₁ : A.Cell i j h} {X₂ Y₂ : B.Cell i j h}
    {X Y : C.Cell i j h} (a : X ⟶ Φ.obj h X₁ X₂) (b : Y ⟶ Φ.obj h Y₁ Y₂) (f' : X ⟶ Y)
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) : Prop :=
  f' ≫ b = a ≫ Φ.map h f g

namespace ProductLiesOver

variable {Φ} {i j l p : P} {h : i ≤ j} {h' : j ≤ l} {h'' : l ≤ p}

theorem eq {X₁ Y₁ : A.Cell i j h} {X₂ Y₂ : B.Cell i j h} {X Y : C.Cell i j h}
    {a : X ⟶ Φ.obj h X₁ X₂} {b : Y ⟶ Φ.obj h Y₁ Y₂} {f' : X ⟶ Y} {f : X₁ ⟶ Y₁} {g : X₂ ⟶ Y₂}
    (e : ProductLiesOver Φ a b f' f g) : f' ≫ b = a ≫ Φ.map h f g :=
  e

/-- An identity lies over identities. -/
theorem refl {X₁ : A.Cell i j h} {X₂ : B.Cell i j h} {X : C.Cell i j h}
    (a : X ⟶ Φ.obj h X₁ X₂) : ProductLiesOver Φ a a (𝟙 X) (𝟙 X₁) (𝟙 X₂) := by
  rw [ProductLiesOver, Φ.map_id, Category.id_comp, Category.comp_id]

/-- Composites lie over composites. -/
theorem comp {X₁ Y₁ Z₁ : A.Cell i j h} {X₂ Y₂ Z₂ : B.Cell i j h} {X Y Z : C.Cell i j h}
    {a : X ⟶ Φ.obj h X₁ X₂} {b : Y ⟶ Φ.obj h Y₁ Y₂} {c : Z ⟶ Φ.obj h Z₁ Z₂} {f' : X ⟶ Y}
    {g' : Y ⟶ Z} {f₁ : X₁ ⟶ Y₁} {f₂ : X₂ ⟶ Y₂} {g₁ : Y₁ ⟶ Z₁} {g₂ : Y₂ ⟶ Z₂}
    (e : ProductLiesOver Φ a b f' f₁ f₂) (e' : ProductLiesOver Φ b c g' g₁ g₂) :
    ProductLiesOver Φ a c (f' ≫ g') (f₁ ≫ g₁) (f₂ ≫ g₂) := by
  unfold ProductLiesOver at e e' ⊢
  rw [Category.assoc, e', reassoc_of% e, Φ.map_comp]

/-- The inverse of an isomorphism lying over isomorphisms lies over their inverses. -/
theorem symm {X₁ Y₁ : A.Cell i j h} {X₂ Y₂ : B.Cell i j h} {X Y : C.Cell i j h}
    {a : X ⟶ Φ.obj h X₁ X₂} {b : Y ⟶ Φ.obj h Y₁ Y₂} {f' : X ≅ Y} {f : X₁ ≅ Y₁} {g : X₂ ≅ Y₂}
    (e : ProductLiesOver Φ a b f'.hom f.hom g.hom) :
    ProductLiesOver Φ b a f'.inv f.inv g.inv := by
  unfold ProductLiesOver at e ⊢
  rw [Iso.inv_comp_eq, ← Category.assoc, e, Category.assoc, Φ.map_comp, f.hom_inv_id,
    g.hom_inv_id, Φ.map_id, Category.comp_id]

/-- Composites of cells of maps that lie over pairs lie over the composites of these. -/
theorem mulHom {X₁ Y₁ : A.Cell i j h} {X₂ Y₂ : B.Cell i j h} {X Y : C.Cell i j h}
    {Z₁ W₁ : A.Cell j l h'} {Z₂ W₂ : B.Cell j l h'} {Z W : C.Cell j l h'}
    {a : X ⟶ Φ.obj h X₁ X₂} {b : Y ⟶ Φ.obj h Y₁ Y₂} {c : Z ⟶ Φ.obj h' Z₁ Z₂}
    {d : W ⟶ Φ.obj h' W₁ W₂} {f' : X ⟶ Y} {g' : Z ⟶ W} {f₁ : X₁ ⟶ Y₁} {f₂ : X₂ ⟶ Y₂}
    {g₁ : Z₁ ⟶ W₁} {g₂ : Z₂ ⟶ W₂} (e : ProductLiesOver Φ a b f' f₁ f₂)
    (e' : ProductLiesOver Φ c d g' g₁ g₂) :
    ProductLiesOver Φ (productPair Φ h h' a c) (productPair Φ h h' b d) (C.mulHom h h' f' g')
      (A.mulHom h h' f₁ g₁) (B.mulHom h h' f₂ g₂) := by
  unfold ProductLiesOver at e e' ⊢
  unfold productPair
  rw [C.mulHom_comp_assoc, e, e', ← C.mulHom_comp_assoc, Φ.interchange_naturality, Category.assoc]

/-- The same with the second factor fixed. -/
theorem mulRight {X₁ Y₁ : A.Cell i j h} {X₂ Y₂ : B.Cell i j h} {X Y : C.Cell i j h}
    {Z₁ : A.Cell j l h'} {Z₂ : B.Cell j l h'} {Z : C.Cell j l h'}
    {a : X ⟶ Φ.obj h X₁ X₂} {b : Y ⟶ Φ.obj h Y₁ Y₂} (c : Z ⟶ Φ.obj h' Z₁ Z₂) {f' : X ⟶ Y}
    {f₁ : X₁ ⟶ Y₁} {f₂ : X₂ ⟶ Y₂} (e : ProductLiesOver Φ a b f' f₁ f₂) :
    ProductLiesOver Φ (productPair Φ h h' a c) (productPair Φ h h' b c) (C.mulRight h h' f' Z)
      (A.mulRight h h' f₁ Z₁) (B.mulRight h h' f₂ Z₂) := by
  simpa only [Collage.mulHom_id_right] using e.mulHom (refl c)

/-- The same with the first factor fixed. -/
theorem mulLeft {X₁ : A.Cell i j h} {X₂ : B.Cell i j h} {X : C.Cell i j h}
    {Z₁ W₁ : A.Cell j l h'} {Z₂ W₂ : B.Cell j l h'} {Z W : C.Cell j l h'}
    (a : X ⟶ Φ.obj h X₁ X₂) {c : Z ⟶ Φ.obj h' Z₁ Z₂} {d : W ⟶ Φ.obj h' W₁ W₂} {g' : Z ⟶ W}
    {g₁ : Z₁ ⟶ W₁} {g₂ : Z₂ ⟶ W₂} (e : ProductLiesOver Φ c d g' g₁ g₂) :
    ProductLiesOver Φ (productPair Φ h h' a c) (productPair Φ h h' a d) (C.mulLeft h h' X g')
      (A.mulLeft h h' X₁ g₁) (B.mulLeft h h' X₂ g₂) := by
  simpa only [Collage.mulHom_id_left] using (refl a).mulHom e

/-- The associator lies over the associators. -/
theorem assoc {X₁ : A.Cell i j h} {X₂ : B.Cell i j h} {X : C.Cell i j h}
    {Y₁ : A.Cell j l h'} {Y₂ : B.Cell j l h'} {Y : C.Cell j l h'}
    {Z₁ : A.Cell l p h''} {Z₂ : B.Cell l p h''} {Z : C.Cell l p h''}
    (a : X ⟶ Φ.obj h X₁ X₂) (b : Y ⟶ Φ.obj h' Y₁ Y₂) (c : Z ⟶ Φ.obj h'' Z₁ Z₂) :
    ProductLiesOver Φ (productPair Φ (h.trans h') h'' (productPair Φ h h' a b) c)
      (productPair Φ h (h'.trans h'') a (productPair Φ h' h'' b c))
      (C.assoc h h' h'' X Y Z).hom (A.assoc h h' h'' X₁ Y₁ Z₁).hom
      (B.assoc h h' h'' X₂ Y₂ Z₂).hom := by
  unfold ProductLiesOver productPair
  have e₁ : C.mulHom h (h'.trans h'') a
        (C.mulHom h' h'' b c ≫ (Φ.interchange h' h'' Y₁ Y₂ Z₁ Z₂).hom) =
      C.mulHom h (h'.trans h'') a (C.mulHom h' h'' b c) ≫
        C.mulLeft h (h'.trans h'') _ (Φ.interchange h' h'' Y₁ Y₂ Z₁ Z₂).hom := by
    rw [← C.mulHom_id_left, C.mulHom_comp, Category.comp_id]
  have e₂ : C.mulHom (h.trans h') h''
        (C.mulHom h h' a b ≫ (Φ.interchange h h' X₁ X₂ Y₁ Y₂).hom) c =
      C.mulHom (h.trans h') h'' (C.mulHom h h' a b) c ≫
        C.mulRight (h.trans h') h'' (Φ.interchange h h' X₁ X₂ Y₁ Y₂).hom _ := by
    rw [← C.mulHom_id_right, C.mulHom_comp, Category.comp_id]
  simp only [e₁, e₂, Category.assoc]
  rw [← C.assoc_naturality_assoc, Φ.interchange_assoc]

/-- The left unitor lies over the left unitors. -/
theorem leftUnitor {X₁ : A.Cell i j h} {X₂ : B.Cell i j h} {X : C.Cell i j h}
    (a : X ⟶ Φ.obj h X₁ X₂) :
    ProductLiesOver Φ (productPair Φ le_rfl h (Φ.unitIso i).hom a) a (C.lu h X).hom
      (A.lu h X₁).hom (B.lu h X₂).hom := by
  unfold ProductLiesOver productPair
  rw [← C.lu_naturality, ← Φ.interchange_lu h X₁ X₂, ← C.mulHom_id_left le_rfl h,
    ← C.mulHom_id_right le_rfl h, C.mulHom_comp_assoc, Category.id_comp, Category.comp_id,
    Category.assoc]

/-- The right unitor lies over the right unitors. -/
theorem rightUnitor {X₁ : A.Cell i j h} {X₂ : B.Cell i j h} {X : C.Cell i j h}
    (a : X ⟶ Φ.obj h X₁ X₂) :
    ProductLiesOver Φ (productPair Φ h le_rfl a (Φ.unitIso j).hom) a (C.ru h X).hom
      (A.ru h X₁).hom (B.ru h X₂).hom := by
  unfold ProductLiesOver productPair
  rw [← C.ru_naturality, ← Φ.interchange_ru h X₁ X₂, ← C.mulHom_id_left h le_rfl,
    ← C.mulHom_id_right h le_rfl, C.mulHom_comp_assoc, Category.id_comp, Category.comp_id,
    Category.assoc]

/-- An exchange of the middle factors of a composite of four along a crossing lies over the
exchanges along crossings over which the crossing lies. -/
theorem exchange {o m m' n r s : P} {hf : o ≤ m} {hg : m ≤ n} {hh : n ≤ r} {hg' : m ≤ m'}
    {hh' : m' ≤ r} {hi : r ≤ s}
    {F₁ : A.Cell o m hf} {F₂ : B.Cell o m hf} {F : C.Cell o m hf}
    {G₁ : A.Cell m n hg} {G₂ : B.Cell m n hg} {G : C.Cell m n hg}
    {H₁ : A.Cell n r hh} {H₂ : B.Cell n r hh} {H : C.Cell n r hh}
    {G₁' : A.Cell m m' hg'} {G₂' : B.Cell m m' hg'} {G' : C.Cell m m' hg'}
    {H₁' : A.Cell m' r hh'} {H₂' : B.Cell m' r hh'} {H' : C.Cell m' r hh'}
    {I₁ : A.Cell r s hi} {I₂ : B.Cell r s hi} {I : C.Cell r s hi}
    (a : F ⟶ Φ.obj hf F₁ F₂) (b : G ⟶ Φ.obj hg G₁ G₂) (c : H ⟶ Φ.obj hh H₁ H₂)
    (b' : G' ⟶ Φ.obj hg' G₁' G₂') (c' : H' ⟶ Φ.obj hh' H₁' H₂') (d : I ⟶ Φ.obj hi I₁ I₂)
    {γ : C.mul hg hh G H ⟶ C.mul hg' hh' G' H'}
    {γ₁ : A.mul hg hh G₁ H₁ ⟶ A.mul hg' hh' G₁' H₁'}
    {γ₂ : B.mul hg hh G₂ H₂ ⟶ B.mul hg' hh' G₂' H₂'}
    (e : ProductLiesOver Φ (productPair Φ hg hh b c) (productPair Φ hg' hh' b' c') γ γ₁ γ₂) :
    ProductLiesOver Φ
      (productPair Φ (hf.trans hg) (hh.trans hi) (productPair Φ hf hg a b)
        (productPair Φ hh hi c d))
      (productPair Φ (hf.trans hg') (hh'.trans hi) (productPair Φ hf hg' a b')
        (productPair Φ hh' hi c' d))
      ((C.assoc hf hg (hh.trans hi) F G (C.mul hh hi H I)).hom ≫
        C.mulLeft hf (hg.trans (hh.trans hi)) F ((C.assoc hg hh hi G H I).inv ≫
          C.mulRight (hg'.trans hh') hi γ I ≫ (C.assoc hg' hh' hi G' H' I).hom) ≫
            (C.assoc hf hg' (hh'.trans hi) F G' (C.mul hh' hi H' I)).inv)
      ((A.assoc hf hg (hh.trans hi) F₁ G₁ (A.mul hh hi H₁ I₁)).hom ≫
        A.mulLeft hf (hg.trans (hh.trans hi)) F₁ ((A.assoc hg hh hi G₁ H₁ I₁).inv ≫
          A.mulRight (hg'.trans hh') hi γ₁ I₁ ≫ (A.assoc hg' hh' hi G₁' H₁' I₁).hom) ≫
            (A.assoc hf hg' (hh'.trans hi) F₁ G₁' (A.mul hh' hi H₁' I₁)).inv)
      ((B.assoc hf hg (hh.trans hi) F₂ G₂ (B.mul hh hi H₂ I₂)).hom ≫
        B.mulLeft hf (hg.trans (hh.trans hi)) F₂ ((B.assoc hg hh hi G₂ H₂ I₂).inv ≫
          B.mulRight (hg'.trans hh') hi γ₂ I₂ ≫ (B.assoc hg' hh' hi G₂' H₂' I₂).hom) ≫
            (B.assoc hf hg' (hh'.trans hi) F₂ G₂' (B.mul hh' hi H₂' I₂)).inv) :=
  (assoc a b (productPair Φ hh hi c d)).comp
    ((mulLeft a ((assoc b c d).symm.comp ((e.mulRight d).comp (assoc b' c' d)))).comp
      (assoc a b' (productPair Φ hh' hi c' d)).symm)

end ProductLiesOver

/-- The exchanges with cells on the two sides commute. -/
theorem productPair_assoc_middle {i j l p : P} (h : i ≤ j) (h' : j ≤ l) (h'' : l ≤ p)
    {X₁ : A.Cell i j h} {X₂ : B.Cell i j h} {X : C.Cell i j h} {Y₁ : A.Cell j l h'}
    {Y₂ : B.Cell j l h'} {Z₁ : A.Cell l p h''} {Z₂ : B.Cell l p h''} {Z : C.Cell l p h''}
    (a : X ⟶ Φ.obj h X₁ X₂) (c : Z ⟶ Φ.obj h'' Z₁ Z₂) :
    C.mulRight (h.trans h') h'' (productPair Φ h h' a (𝟙 (Φ.obj h' Y₁ Y₂))) Z ≫
        productPair Φ (h.trans h') h'' (𝟙 _) c ≫
          Φ.map ((h.trans h').trans h'') (A.assoc h h' h'' X₁ Y₁ Z₁).hom
            (B.assoc h h' h'' X₂ Y₂ Z₂).hom =
      (C.assoc h h' h'' X (Φ.obj h' Y₁ Y₂) Z).hom ≫
        C.mulLeft h (h'.trans h'') X (productPair Φ h' h'' (𝟙 (Φ.obj h' Y₁ Y₂)) c) ≫
          productPair Φ h (h'.trans h'') a (𝟙 _) := by
  rw [mulLeft_productPair, ← Category.assoc, mulRight_productPair, Category.comp_id,
    Category.comp_id]
  exact (ProductLiesOver.assoc _ _ _).eq.symm

end BraidedDualizability.BrTensModel

end
