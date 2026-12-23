import Canon.PrTensor.Presentation.Proofs.Model4.CellTwo.SideAction

/-!
# Associativity of acting on either factor of a composite

The six forms of the associativity of the comparison of an action of a monoidal category on a
collage in which one or two of the three factors are acted on trivially.

## Main results

* `BraidedDualizability.BrTensModel.SideAction.tl_tl`, `SideAction.tr_tl`, `SideAction.tr_tr`:
  one acted factor;
* `BraidedDualizability.BrTensModel.SideAction.Θ_tl`, `SideAction.tl_Θ`, `SideAction.tr_Θ`: two
  acted factors.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

namespace SideAction

variable {k : Type u} [Field k] {Q : Type} [Preorder Q] {B : Collage k Q} {A : Type (u + 1)}
  [Category.{u} A] [MonoidalCategory A] (S : SideAction B A) {p q r s : Q} (g : p ≤ q)
  (g' : q ≤ r) (g'' : r ≤ s) {m : B.Cell p q g} {n : B.Cell q r g'} {o : B.Cell r s g''}
  {mn : B.Cell p r (g.trans g')} {no : B.Cell q s (g'.trans g'')}
  {out : B.Cell p s ((g.trans g').trans g'')} (φ : B.mul g g' m n ⟶ mn)
  (φ₁ : B.mul (g.trans g') g'' mn o ⟶ out) (φ' : B.mul g' g'' n o ⟶ no)
  (φ₂ : B.mul g (g'.trans g'') m no ⟶ out)
  (h' : B.mulRight (g.trans g') g'' φ o ≫ φ₁ =
    (B.assoc g g' g'' m n o).hom ≫ B.mulLeft g (g'.trans g'') m φ' ≫ φ₂)

include h'

/-- The first of three factors is acted on. -/
@[reassoc]
theorem tl_tl (x : A) :
    B.mulRight (g.trans g') g'' (S.tl g g' x φ) o ≫ S.tl (g.trans g') g'' x φ₁ =
      (B.assoc g g' g'' (S.obj g x m) n o).hom ≫
        B.mulLeft g (g'.trans g'') (S.obj g x m) φ' ≫ S.tl g (g'.trans g'') x φ₂ := by
  have e := S.Θ_assoc_absorb g g' g'' (ρ_ x).hom (ρ_ x).hom (λ_ (𝟙_ A)).hom (ρ_ x).hom
    (by monoidal) φ φ₁ φ' φ₂ h' (𝟙 (S.obj g x m)) (S.j g' n).inv (S.j g'' o).inv
  rw [← S.j_inv_mul g' g'' φ'] at e
  refine e.trans ?_
  simp only [tl, ← Collage.mulHom_id_left, Collage.mulHom_comp_assoc, Category.comp_id]

/-- The middle of three factors is acted on. -/
@[reassoc]
theorem tr_tl (x : A) :
    B.mulRight (g.trans g') g'' (S.tr g g' x φ) o ≫ S.tl (g.trans g') g'' x φ₁ =
      (B.assoc g g' g'' m (S.obj g' x n) o).hom ≫
        B.mulLeft g (g'.trans g'') m (S.tl g' g'' x φ') ≫ S.tr g (g'.trans g'') x φ₂ :=
  S.Θ_assoc_absorb g g' g'' (λ_ x).hom (ρ_ x).hom (ρ_ x).hom (λ_ x).hom
    (by monoidal) φ φ₁ φ' φ₂ h' (S.j g m).inv (𝟙 (S.obj g' x n)) (S.j g'' o).inv

/-- The last of three factors is acted on. -/
@[reassoc]
theorem tr_tr (x : A) :
    B.mulRight (g.trans g') g'' φ (S.obj g'' x o) ≫ S.tr (g.trans g') g'' x φ₁ =
      (B.assoc g g' g'' m n (S.obj g'' x o)).hom ≫
        B.mulLeft g (g'.trans g'') m (S.tr g' g'' x φ') ≫ S.tr g (g'.trans g'') x φ₂ := by
  have e := S.Θ_assoc_absorb g g' g'' (λ_ (𝟙_ A)).hom (λ_ x).hom (λ_ x).hom (λ_ x).hom
    (by monoidal) φ φ₁ φ' φ₂ h' (S.j g m).inv (S.j g' n).inv (𝟙 (S.obj g'' x o))
  rw [← S.j_inv_mul g g' φ] at e
  refine Eq.trans ?_ e
  simp only [tr, ← Collage.mulHom_id_right, Collage.mulHom_comp_assoc, Category.comp_id]

/-- The first two of three factors are acted on. -/
@[reassoc]
theorem Θ_tl {x y z : A} (v : x ⊗ y ⟶ z) :
    B.mulRight (g.trans g') g'' (S.Θ g g' v φ) o ≫ S.tl (g.trans g') g'' z φ₁ =
      (B.assoc g g' g'' (S.obj g x m) (S.obj g' y n) o).hom ≫
        B.mulLeft g (g'.trans g'') (S.obj g x m) (S.tl g' g'' y φ') ≫
          S.Θ g (g'.trans g'') v φ₂ := by
  have e := S.Θ_assoc_absorb g g' g'' v (ρ_ z).hom (ρ_ y).hom v
    (by simp) φ φ₁ φ' φ₂ h' (𝟙 (S.obj g x m)) (𝟙 (S.obj g' y n)) (S.j g'' o).inv
  simpa [tl] using e

/-- The outer two of three factors are acted on. -/
@[reassoc]
theorem tl_Θ {x y z : A} (v : x ⊗ y ⟶ z) :
    B.mulRight (g.trans g') g'' (S.tl g g' x φ) (S.obj g'' y o) ≫
        S.Θ (g.trans g') g'' v φ₁ =
      (B.assoc g g' g'' (S.obj g x m) n (S.obj g'' y o)).hom ≫
        B.mulLeft g (g'.trans g'') (S.obj g x m) (S.tr g' g'' y φ') ≫
          S.Θ g (g'.trans g'') v φ₂ := by
  have e := S.Θ_assoc_absorb g g' g'' (ρ_ x).hom v (λ_ y).hom v
    (by simp) φ φ₁ φ' φ₂ h' (𝟙 (S.obj g x m)) (S.j g' n).inv (𝟙 (S.obj g'' y o))
  simpa [tl, tr] using e

/-- The last two of three factors are acted on. -/
@[reassoc]
theorem tr_Θ {x y z : A} (v : x ⊗ y ⟶ z) :
    B.mulRight (g.trans g') g'' (S.tr g g' x φ) (S.obj g'' y o) ≫
        S.Θ (g.trans g') g'' v φ₁ =
      (B.assoc g g' g'' m (S.obj g' x n) (S.obj g'' y o)).hom ≫
        B.mulLeft g (g'.trans g'') m (S.Θ g' g'' v φ') ≫ S.tr g (g'.trans g'') z φ₂ := by
  have e := S.Θ_assoc_absorb g g' g'' (λ_ x).hom v v (λ_ z).hom
    (by simp) φ φ₁ φ' φ₂ h' (S.j g m).inv (𝟙 (S.obj g' x n)) (𝟙 (S.obj g'' y o))
  simpa [tr] using e

end SideAction

end BraidedDualizability.BrTensModel

end
