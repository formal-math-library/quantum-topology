import Canon.PrTensor.Presentation.Proofs.Model4.Core.PlaneHom
import Canon.PrTensor.Presentation.Proofs.Model4.Glue.FrameHom

/-!
# Renaming points in morphisms of planes

Restriction along monotone maps inverse to one another is bijective on morphisms of planes, so
morphisms glued on two added top elements give morphisms glued on `[a + 1]`. The rows of two
morphisms which agree over the shared point glue exactly.

## Main results

* `PlaneHom.bijective_restrict`: renaming is bijective on morphisms.
* `PlaneHom.exists_glued_rows`: the rows of a glued morphism.
-/

noncomputable section

open Canon CategoryTheory

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {P Q P' Q' I : Type} [Preorder P] [Preorder Q] [Preorder P']
  [Preorder Q'] [Preorder I]

namespace PlaneHom

/-- Restriction keeps equality of morphisms between equal planes. -/
theorem heq_restrict_of_eq {A B A' B' : Plane k P Q} (hA : A = A') (hB : B = B')
    {F : PlaneHom A B} {G : PlaneHom A' B'} (h : HEq F G) (f : P' →o P) (e : Q' →o Q) :
    HEq (F.restrict f e) (G.restrict f e) := by
  subst hA hB
  cases h
  rfl

/-- Restrictions along two paths with equal composites give equal planes and morphisms. -/
theorem restrict_twice {P₁ P₂ R : Type} [Preorder P₁] [Preorder P₂] [Preorder R] {f₁ : P₁ →o P}
    {g₁ : R →o P₁} {f₂ : P₂ →o P} {g₂ : R →o P₂} (e : f₁.comp g₁ = f₂.comp g₂) :
    (∀ A : Plane k P Q, (A.restrict f₁ OrderHom.id).restrict g₁ OrderHom.id =
      (A.restrict f₂ OrderHom.id).restrict g₂ OrderHom.id) ∧
      ∀ {A B : Plane k P Q} (F : PlaneHom A B),
        HEq ((F.restrict f₁ OrderHom.id).restrict g₁ OrderHom.id)
          ((F.restrict f₂ OrderHom.id).restrict g₂ OrderHom.id) := by
  have hP (A : Plane k P Q) : (A.restrict f₁ OrderHom.id).restrict g₁ OrderHom.id =
      (A.restrict f₂ OrderHom.id).restrict g₂ OrderHom.id := by
    rw [Plane.restrict_restrict, Plane.restrict_restrict, e]
  have hH {A B : Plane k P Q} (F : PlaneHom A B) :
      HEq ((F.restrict f₁ OrderHom.id).restrict g₁ OrderHom.id)
        ((F.restrict f₂ OrderHom.id).restrict g₂ OrderHom.id) := by
    have key : ∀ (φ φ' : R →o P), φ = φ' →
        (∀ p q g, HEq ((F.row p q g).restrict φ) ((F.row p q g).restrict φ')) ∧
        (∀ {p q r : Q} (g : p ≤ q) (g' : q ≤ r) {i j : R} (h : i ≤ j)
          (X : A.Cell (φ i) (φ j) (φ.monotone h) p q g)
          (Y : A.Cell (φ i) (φ j) (φ.monotone h) q r g')
          (X' : A.Cell (φ' i) (φ' j) (φ'.monotone h) p q g)
          (Y' : A.Cell (φ' i) (φ' j) (φ'.monotone h) q r g'), HEq X X' → HEq Y Y' →
            HEq (F.vμ g g' (φ.monotone h) X Y) (F.vμ g g' (φ'.monotone h) X' Y')) ∧
        ∀ (p : Q) {i j : R} (h : i ≤ j), HEq (F.vε p (φ.monotone h)) (F.vε p (φ'.monotone h)) := by
      intro φ φ' hφ
      subst hφ
      refine ⟨fun _ _ _ ↦ HEq.rfl, fun g g' _ _ h X Y X' Y' hX hY ↦ ?_, fun _ _ _ _ ↦ HEq.rfl⟩
      cases hX
      cases hY
      rfl
    obtain ⟨hr, hμ, hε⟩ := key _ _ e
    exact PlaneHom.heq_of_heq (hP A) (hP B) hr hμ hε
  exact ⟨hP, hH⟩

variable {f : P' →o P} {f' : P →o P'} {e : Q' →o Q} {e' : Q →o Q'}

/-- Restrictions along maps inverse on one side give back planes and morphisms. -/
theorem restrict_restrict_inverse (hf : f.comp f' = OrderHom.id) (he : e.comp e' = OrderHom.id) :
    (∀ A : Plane k P Q, (A.restrict f e).restrict f' e' = A) ∧
      ∀ {A B : Plane k P Q} (F : PlaneHom A B), HEq ((F.restrict f e).restrict f' e') F := by
  have hP (A : Plane k P Q) : (A.restrict f e).restrict f' e' = A := by
    rw [Plane.restrict_restrict, hf, he, Plane.restrict_id]
  have hH {A B : Plane k P Q} (F : PlaneHom A B) :
      HEq ((F.restrict f e).restrict f' e') F := by
    have key : ∀ (φ : P →o P) (ψ : Q →o Q), φ = OrderHom.id → ψ = OrderHom.id →
        (∀ p q g, HEq ((F.row (ψ p) (ψ q) (ψ.monotone g)).restrict φ) (F.row p q g)) ∧
        (∀ {p q r : Q} (g : p ≤ q) (g' : q ≤ r) {i j : P} (h : i ≤ j)
          (X : A.Cell (φ i) (φ j) (φ.monotone h) (ψ p) (ψ q) (ψ.monotone g))
          (Y : A.Cell (φ i) (φ j) (φ.monotone h) (ψ q) (ψ r) (ψ.monotone g'))
          (X' : A.Cell i j h p q g) (Y' : A.Cell i j h q r g'), HEq X X' → HEq Y Y' →
            HEq (F.vμ (ψ.monotone g) (ψ.monotone g') (φ.monotone h) X Y) (F.vμ g g' h X' Y')) ∧
        ∀ (p : Q) {i j : P} (h : i ≤ j), HEq (F.vε (ψ p) (φ.monotone h)) (F.vε p h) := by
      intro φ ψ hφ hψ
      subst hφ hψ
      refine ⟨fun _ _ _ ↦ HEq.rfl, fun g g' _ _ h X Y X' Y' hX hY ↦ ?_, fun _ _ _ _ ↦ HEq.rfl⟩
      cases hX
      cases hY
      rfl
    obtain ⟨hr, hμ, hε⟩ := key _ _ hf he
    exact PlaneHom.heq_of_heq (hP A) (hP B) hr hμ hε
  exact ⟨hP, hH⟩

/-- Restriction along monotone maps inverse to one another is bijective on morphisms. -/
theorem bijective_restrict {A B : Plane k P Q} (hf : f.comp f' = OrderHom.id)
    (hf' : f'.comp f = OrderHom.id) (he : e.comp e' = OrderHom.id)
    (he' : e'.comp e = OrderHom.id) :
    Function.Bijective fun F : PlaneHom A B ↦ F.restrict f e := by
  obtain ⟨hP, hH⟩ := restrict_restrict_inverse (k := k) hf he
  obtain ⟨-, hH'⟩ := restrict_restrict_inverse (k := k) hf' he'
  refine ⟨fun F G h ↦ eq_of_heq ((hH F).symm.trans
    ((heq_of_eq (congrArg (fun K ↦ K.restrict f' e') h)).trans (hH G))), fun F' ↦
      ⟨cast (congrArg₂ PlaneHom (hP A) (hP B)) (F'.restrict f' e'), eq_of_heq ?_⟩⟩
  exact (heq_restrict_of_eq (hP A).symm (hP B).symm (cast_heq _ _) f e).trans (hH' F')

variable {A B : Plane k (WithTop (WithTop I)) Q}

/-- The rows of morphisms on the old and on the two last points which are equal over the shared
point glue exactly. -/
theorem exists_glued_rows (hA : ∀ p q g, (A.row p q g).IsMoritaDiagram)
    (s : PlaneHom (A.restrict (Tail.oldPoints I) OrderHom.id)
      (B.restrict (Tail.oldPoints I) OrderHom.id))
    (t : PlaneHom (A.restrict (Tail.lastPoints I) OrderHom.id)
      (B.restrict (Tail.lastPoints I) OrderHom.id))
    (h : s.restrict (OrderHom.const PUnit.{1} (⊤ : WithTop I)) OrderHom.id =
      t.restrict (OrderHom.const PUnit.{1} CollageHom.firstLast) OrderHom.id) :
    ∃ F : ∀ p q g, CollageHom (A.row p q g) (B.row p q g),
      ∀ p q g, (F p q g).restrict (Tail.oldPoints I) = s.row p q g ∧
        (F p q g).restrict (Tail.lastPoints I) = t.row p q g := by
  choose F hF using fun p q g ↦ exists_glue_hom_exact (s.row p q g) (t.row p q g)
    (congrArg (fun K : PlaneHom
      ((A.restrict (Tail.oldPoints I) OrderHom.id).restrict
        (OrderHom.const PUnit.{1} (⊤ : WithTop I)) OrderHom.id)
      ((B.restrict (Tail.oldPoints I) OrderHom.id).restrict
        (OrderHom.const PUnit.{1} (⊤ : WithTop I)) OrderHom.id) ↦ K.row p q g) h) (hA p q g)
  exact ⟨F, hF⟩

end PlaneHom

end BraidedDualizability.BrTensModel

end
