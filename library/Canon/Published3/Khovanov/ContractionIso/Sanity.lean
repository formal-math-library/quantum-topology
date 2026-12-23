import Canon.Published3.Khovanov.Contraction.Sanity
import Canon.Published3.Khovanov.ContractionIso

/-!
# Tests for the contraction as an isomorphism of bimodules

The isomorphism and its inverse on tensors and contractions. Without shifts it is the isomorphism of
the source. For a cap above a cup the inverse takes `1` and `X` apart.
-/

namespace Published3.Khovanov.ContractionIsoSanity

open CategoryTheory TangleB RightGradedModuleCat KhovanovArc SmallTangles

open ContractionSanity
open KhovanovArc.ComposeSanity (cap cup cap_cup_mul)

variable {k m n : ℕ} {D₂ : PD (2 * m) (2 * k)} {D₁ : PD (2 * n) (2 * m)} {s₂ : D₂.State}
  {s₁ : D₁.State} {s : (D₂.stack D₁).State} {i j l : ℤ}

/-- The isomorphism is the contraction in one direction. -/
theorem contractionIso_hom_tensor (hs : s = Fin.append s₂ s₁) (h : i + j = l)
    (x : Generator D₂ s₂ → ℤ) (y : Generator D₁ s₁ → ℤ) :
    (contractionIso hs h).hom.1 (tensor x y) = composeMap hs x y :=
  rfl

/-- In the other direction the isomorphism takes a contraction apart. -/
theorem contractionIso_inv_composeMap (hs : s = Fin.append s₂ s₁) (h : i + j = l)
    (x : Generator D₂ s₂ → ℤ) (y : Generator D₁ s₁ → ℤ) :
    (contractionIso hs h).inv.1 (composeMap hs x y) = tensor x y :=
  DFunLike.congr_fun (congrArg Subtype.val (contractionIso hs h).hom_inv_id) (tensor x y)

/-- The shift by zero is the bimodule itself. -/
def shiftZeroIso (G : GradedBimodule (ArcAlgebra.grading k) (ArcAlgebra.grading n) ℤ) :
    G.shift 0 ≅ G where
  hom := ⟨AddMonoidHom.id _, fun _ _ => rfl, fun _ _ => rfl, fun z _ hx => sub_zero z ▸ hx⟩
  inv := ⟨AddMonoidHom.id _, fun _ _ => rfl, fun _ _ => rfl,
    fun z _ hx => (congrArg G.deg (sub_zero z)).symm ▸ hx⟩

/-- Without shifts it is the isomorphism of the source, between `F(b) ⊗ F(a)` and `F(b a)`. -/
theorem exists_iso_unshifted (hs : s = Fin.append s₂ s₁) :
    ∃ e : ((GradedBimodule.tensorOver (ArcAlgebra.grading k) (ArcAlgebra.grading m)
        (ArcAlgebra.grading n) ℤ).obj (resolutionBimodule D₂ s₂)).obj (resolutionBimodule D₁ s₁) ≅
        resolutionBimodule (D₂.stack D₁) s,
      ∀ (x : Generator D₂ s₂ → ℤ) (y : Generator D₁ s₁ → ℤ),
        e.hom.1 (BalancedTensorProduct.tmul (ArcAlgebra m) (M := (resolutionBimodule D₂ s₂).carrier)
          (N := (resolutionBimodule D₁ s₁).carrier) x y) = composeMap hs x y :=
  ⟨((GradedBimodule.tensorOver _ _ _ ℤ).mapIso (shiftZeroIso _).symm).app _ ≪≫
    ((GradedBimodule.tensorOver _ _ _ ℤ).obj _).mapIso (shiftZeroIso _).symm ≪≫
    contractionIso hs (add_zero 0) ≪≫ shiftZeroIso _, fun _ _ => rfl⟩

/-- The element `1` (for `false`) or `X` (for `true`) of the bimodule of a cap above a cup, which is
a circle. -/
def circleElement (p : Bool) : Generator (cap.stack cup) (emptyState _ rfl) → ℤ :=
  fun u => if decide (∀ C, u.2 C = true) = p then 1 else 0

/-- For a cap above a cup the inverse sends `1` to `1 ⊗ 1`, and `X` to `1 ⊗ X` and to `X ⊗ 1`, which
are equal. The cap and the cup are closed by the matching `A` of two points. -/
theorem contractionIso_inv_cap_cup (A : Matching 1) (p q : Bool) (h : (p && q) = false) :
    (contractionIso (append_emptyState cap cup rfl rfl rfl) (add_zero (0 : ℤ))).inv.1
        (circleElement (p || q)) =
      tensor (Pi.single (⟨(A, noMatching), fun _ => p⟩ : Generator cap _) 1)
        (Pi.single (⟨(noMatching, A), fun _ => q⟩ : Generator cup _) 1) := by
  rw [← contractionIso_inv_composeMap (append_emptyState cap cup rfl rfl rfl) (add_zero (0 : ℤ))]
  congr 1
  funext u
  refine Eq.trans ?_ (cap_cup_mul _ _ u).symm
  revert A p q u
  decide +kernel

end Published3.Khovanov.ContractionIsoSanity
