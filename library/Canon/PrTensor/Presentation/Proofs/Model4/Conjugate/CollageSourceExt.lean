import Canon.PrTensor.Presentation.Proofs.Model4.Conjugate.Collage

/-!
# Recognising induced collages

A collage mapping by equivalences with the same data as given inducing data is the induced one,
and data of compositions can be moved along equalities of the categories of cells.

## Main results

* `BraidedDualizability.BrTensModel.CollageSource.collage_eq_of_heq`: recognition.
* `BraidedDualizability.BrTensModel.exists_comp_of_eq`: moving a composition.
* `BraidedDualizability.BrTensModel.exists_comp_default`: some composition always exists.
-/

noncomputable section

open CategoryTheory Limits

namespace BraidedDualizability.BrTensModel

open Canon TensModel

universe u

variable {k : Type u} [Field k] {P : Type} [Preorder P]

/-- Morphisms of collages out of equal sources with equal functors and comparisons are equal. -/
theorem collageHom_heq {A A' B : Collage k P} (hA : A = A') {F : CollageHom A B}
    {F' : CollageHom A' B} (happ : HEq F.app F'.app)
    (hμ : HEq (@CollageHom.μ _ _ _ _ _ _ F) (@CollageHom.μ _ _ _ _ _ _ F'))
    (hε : HEq F.ε F'.ε) : HEq F F' := by
  subst hA
  obtain ⟨a, c, e, μ, ε, _, _, _, _, _⟩ := F
  obtain ⟨a', c', e', μ', ε', _, _, _, _, _⟩ := F'
  cases happ
  cases hμ
  cases hε
  rfl

/-- A collage mapping by equivalences with the data of given inducing data is the induced one,
and so is its morphism. -/
theorem CollageSource.collage_eq_of_heq {A B : Collage k P} (S : CollageSource B)
    (F : CollageHom A B) (hhom : ∀ i j h, S.hom i j h = A.hom i j h)
    (happ : ∀ i j h, HEq (S.app i j h) (F.app i j h))
    (hcomp : ∀ {i j l : P} (h : i ≤ j) (h' : j ≤ l), HEq (S.comp h h') (A.comp h h'))
    (hμ : ∀ {i j l : P} (h : i ≤ j) (h' : j ≤ l),
      HEq (fun X Y ↦ S.μ h h' X Y) fun X Y ↦ F.μ h h' X Y)
    (hunit : ∀ i, HEq (S.unit i) (A.unit i)) (hε : ∀ i, HEq (S.ε i) (F.ε i)) :
    S.collage = A ∧ HEq S.toHom F := by
  obtain ⟨D, φ, hc, he, c, u, μ, ε, _, _⟩ := S
  obtain rfl : D = A.hom := funext fun i ↦ funext fun j ↦ funext fun h ↦ hhom i j h
  obtain rfl : φ = F.app := funext fun i ↦ funext fun j ↦ funext fun h ↦ eq_of_heq (happ i j h)
  obtain rfl : @c = @A.comp := by
    funext i j l h h'
    exact eq_of_heq (hcomp h h')
  obtain rfl : u = A.unit := funext fun i ↦ eq_of_heq (hunit i)
  obtain rfl : @μ = @F.μ := by
    funext i j l h h'
    exact eq_of_heq (hμ h h')
  obtain rfl : ε = F.ε := funext fun i ↦ eq_of_heq (hε i)
  have := he
  exact ⟨collage_ofHom F, collageHom_heq (collage_ofHom F) HEq.rfl HEq.rfl HEq.rfl⟩

variable {B : Collage k P}

/-- A composition on categories of cells equal to given ones, with the same comparison. -/
theorem exists_comp_of_eq {i j l : P} (h : i ≤ j) (h' : j ≤ l) {D₁ D₂ D₃ E₁ E₂ E₃ : PrCode k}
    (φ₁ : D₁.Obj ⥤ B.Cell i j h) (φ₂ : D₂.Obj ⥤ B.Cell j l h')
    (φ₃ : D₃.Obj ⥤ B.Cell i l (h.trans h')) (ψ₁ : E₁.Obj ⥤ B.Cell i j h)
    (ψ₂ : E₂.Obj ⥤ B.Cell j l h') (ψ₃ : E₃.Obj ⥤ B.Cell i l (h.trans h'))
    (c₀ : E₁.Obj ⥤ E₂.Obj ⥤ E₃.Obj)
    (μ₀ : ∀ X Y, B.mul h h' (ψ₁.obj X) (ψ₂.obj Y) ≅ ψ₃.obj ((c₀.obj X).obj Y))
    (hl : ∀ {X X' : E₁.Obj} (f : X ⟶ X') (Y : E₂.Obj),
      B.mulRight h h' (ψ₁.map f) (ψ₂.obj Y) ≫ (μ₀ X' Y).hom =
        (μ₀ X Y).hom ≫ ψ₃.map ((c₀.map f).app Y))
    (hr : ∀ (X : E₁.Obj) {Y Y' : E₂.Obj} (g : Y ⟶ Y'),
      B.mulLeft h h' (ψ₁.obj X) (ψ₂.map g) ≫ (μ₀ X Y').hom =
        (μ₀ X Y).hom ≫ ψ₃.map ((c₀.obj X).map g))
    (e₁ : D₁ = E₁) (e₂ : D₂ = E₂) (e₃ : D₃ = E₃) (w₁ : HEq φ₁ ψ₁) (w₂ : HEq φ₂ ψ₂)
    (w₃ : HEq φ₃ ψ₃) :
    ∃ (c : D₁.Obj ⥤ D₂.Obj ⥤ D₃.Obj)
      (μ : ∀ X Y, B.mul h h' (φ₁.obj X) (φ₂.obj Y) ≅ φ₃.obj ((c.obj X).obj Y)),
      ((∀ {X X' : D₁.Obj} (f : X ⟶ X') (Y : D₂.Obj),
          B.mulRight h h' (φ₁.map f) (φ₂.obj Y) ≫ (μ X' Y).hom =
            (μ X Y).hom ≫ φ₃.map ((c.map f).app Y)) ∧
        ∀ (X : D₁.Obj) {Y Y' : D₂.Obj} (g : Y ⟶ Y'),
          B.mulLeft h h' (φ₁.obj X) (φ₂.map g) ≫ (μ X Y').hom =
            (μ X Y).hom ≫ φ₃.map ((c.obj X).map g)) ∧
      HEq c c₀ ∧ HEq μ μ₀ := by
  subst e₁ e₂ e₃
  cases w₁
  cases w₂
  cases w₃
  exact ⟨c₀, μ₀, ⟨hl, hr⟩, HEq.rfl, HEq.rfl⟩

/-- A composition compared with that of a collage along functors, the last one an equivalence. -/
theorem exists_comp_default {i j l : P} (h : i ≤ j) (h' : j ≤ l) {D₁ D₂ D₃ : PrCode k}
    (φ₁ : D₁.Obj ⥤ B.Cell i j h) (φ₂ : D₂.Obj ⥤ B.Cell j l h')
    (φ₃ : D₃.Obj ⥤ B.Cell i l (h.trans h')) [φ₃.IsEquivalence] :
    ∃ (c : D₁.Obj ⥤ D₂.Obj ⥤ D₃.Obj)
      (μ : ∀ X Y, B.mul h h' (φ₁.obj X) (φ₂.obj Y) ≅ φ₃.obj ((c.obj X).obj Y)),
      (∀ {X X' : D₁.Obj} (f : X ⟶ X') (Y : D₂.Obj),
          B.mulRight h h' (φ₁.map f) (φ₂.obj Y) ≫ (μ X' Y).hom =
            (μ X Y).hom ≫ φ₃.map ((c.map f).app Y)) ∧
        ∀ (X : D₁.Obj) {Y Y' : D₂.Obj} (g : Y ⟶ Y'),
          B.mulLeft h h' (φ₁.obj X) (φ₂.map g) ≫ (μ X Y').hom =
            (μ X Y).hom ≫ φ₃.map ((c.obj X).map g) :=
  ⟨φ₁ ⋙ B.comp h h' ⋙ (Functor.whiskeringLeft _ _ _).obj φ₂ ⋙
      (Functor.whiskeringRight _ _ _).obj φ₃.inv,
    fun _ _ ↦ (φ₃.asEquivalence.counitIso.app _).symm,
    fun _ _ ↦ φ₃.asEquivalence.counitIso.inv.naturality _,
    fun _ _ _ _ ↦ φ₃.asEquivalence.counitIso.inv.naturality _⟩

end BraidedDualizability.BrTensModel

end
