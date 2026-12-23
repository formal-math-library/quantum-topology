import Canon.Other.Proofs.HigherCategory.SegalSpace.SymmetricMonoidal
import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Diagram

/-!
# Restrictions of a diagram of strings of grids

In a diagram of categories of strings of grids the cells of labels are objects and morphisms over
short simplices; their faces are taken by the restriction functors in each variable.

* `GridDiagram.restrP`, `restrQ`, `restrS`, `restrG`: restriction in each variable;
* `GridDiagram.column`: the simplicial category of strings at a fixed grid shape;
* `GridDiagram.FixesP`, `FixesQ`, `FixesS`, `FixesEnds`: morphisms restricting to identities on
  the two ends of a direction of length one.
-/

universe w

open CategoryTheory Simplicial Opposite

namespace BraidedDualizability.BrTensModel

namespace GridDiagram

variable (G : GridDiagram.{w})

/-- Restriction along a map in the first direction of grids. -/
abbrev restrP (m : ℕ) {p p' : ℕ} (f : (⦋p'⦌ : SimplexCategory) ⟶ ⦋p⦌) (q l : ℕ) :
    G.cat m p q l ⥤ G.cat m p' q l :=
  (G.map (X := (Canon.SegalGamma.mk m, op ⦋p⦌, op ⦋q⦌, op ⦋l⦌))
    (Y := (Canon.SegalGamma.mk m, op ⦋p'⦌, op ⦋q⦌, op ⦋l⦌)) (𝟙 _, f.op, 𝟙 _, 𝟙 _)).toFunctor

/-- Restriction along a map in the second direction of grids. -/
abbrev restrQ (m p : ℕ) {q q' : ℕ} (f : (⦋q'⦌ : SimplexCategory) ⟶ ⦋q⦌) (l : ℕ) :
    G.cat m p q l ⥤ G.cat m p q' l :=
  (G.map (X := (Canon.SegalGamma.mk m, op ⦋p⦌, op ⦋q⦌, op ⦋l⦌))
    (Y := (Canon.SegalGamma.mk m, op ⦋p⦌, op ⦋q'⦌, op ⦋l⦌)) (𝟙 _, 𝟙 _, f.op, 𝟙 _)).toFunctor

/-- Restriction along a map of lengths of strings. -/
abbrev restrS (m p q : ℕ) {l l' : ℕ} (f : (⦋l'⦌ : SimplexCategory) ⟶ ⦋l⦌) :
    G.cat m p q l ⥤ G.cat m p q l' :=
  (G.map (X := (Canon.SegalGamma.mk m, op ⦋p⦌, op ⦋q⦌, op ⦋l⦌))
    (Y := (Canon.SegalGamma.mk m, op ⦋p⦌, op ⦋q⦌, op ⦋l'⦌)) (𝟙 _, 𝟙 _, 𝟙 _, f.op)).toFunctor

/-- Restriction along a map of finite pointed sets. -/
abbrev restrG {m m' : ℕ} (f : Canon.SegalGamma.mk m ⟶ Canon.SegalGamma.mk m') (p q l : ℕ) :
    G.cat m p q l ⥤ G.cat m' p q l :=
  (G.map (X := (Canon.SegalGamma.mk m, op ⦋p⦌, op ⦋q⦌, op ⦋l⦌))
    (Y := (Canon.SegalGamma.mk m', op ⦋p⦌, op ⦋q⦌, op ⦋l⦌)) (f, 𝟙 _, 𝟙 _, 𝟙 _)).toFunctor

/-- The simplicial category of strings of grids of one shape over fixed points. -/
abbrev column (γ : Canon.SegalGamma) (p q : SimplexCategoryᵒᵖ) :
    SimplexCategoryᵒᵖ ⥤ Cat.{w, w} :=
  Prod.sectR q SimplexCategoryᵒᵖ ⋙ Prod.sectR p (SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ) ⋙
    Prod.sectR γ (SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ) ⋙ G

/-- The first component of a pair. -/
abbrev fstMap : Canon.SegalGamma.mk 2 ⟶ Canon.SegalGamma.mk 1 := Canon.SegalGamma.proj 2 0

/-- The second component of a pair. -/
abbrev sndMap : Canon.SegalGamma.mk 2 ⟶ Canon.SegalGamma.mk 1 := Canon.SegalGamma.proj 2 1

/-- The product of a pair. -/
abbrev mulMap : Canon.SegalGamma.mk 2 ⟶ Canon.SegalGamma.mk 1 :=
  ⟨fun _ : Fin 2 ↦ some (0 : Fin 1)⟩

/-- The unit map of pointed sets. -/
abbrev unitMap : Canon.SegalGamma.mk 0 ⟶ Canon.SegalGamma.mk 1 := ⟨fun i : Fin 0 ↦ i.elim0⟩

/-- The exchange of two points. -/
abbrev swapMap : Canon.SegalGamma.mk 2 ⟶ Canon.SegalGamma.mk 2 :=
  ⟨fun i : Fin 2 ↦ some (Fin.rev i)⟩

variable {G}

/-- A morphism restricts to identities on the two ends of the first direction of grids. -/
def FixesP {m q l : ℕ} {x y : G.cat m 1 q l} (v : x ⟶ y) : Prop :=
  ∀ i : Fin 2, ∃ h : (G.restrP m (SimplexCategory.δ i) q l).obj x =
      (G.restrP m (SimplexCategory.δ i) q l).obj y,
    (G.restrP m (SimplexCategory.δ i) q l).map v = eqToHom h

/-- A morphism restricts to identities on the two ends of the second direction of grids. -/
def FixesQ {m p l : ℕ} {x y : G.cat m p 1 l} (v : x ⟶ y) : Prop :=
  ∀ i : Fin 2, ∃ h : (G.restrQ m p (SimplexCategory.δ i) l).obj x =
      (G.restrQ m p (SimplexCategory.δ i) l).obj y,
    (G.restrQ m p (SimplexCategory.δ i) l).map v = eqToHom h

/-- A morphism restricts to identities on the two ends of strings of length one. -/
def FixesS {m p q : ℕ} {x y : G.cat m p q 1} (v : x ⟶ y) : Prop :=
  ∀ i : Fin 2, ∃ h : (G.restrS m p q (SimplexCategory.δ i)).obj x =
      (G.restrS m p q (SimplexCategory.δ i)).obj y,
    (G.restrS m p q (SimplexCategory.δ i)).map v = eqToHom h

/-- A morphism between strings of length one of grids on a square fixes all its ends. -/
def FixesEnds {m : ℕ} {x y : G.cat m 1 1 1} (v : x ⟶ y) : Prop :=
  FixesP v ∧ FixesQ v ∧ FixesS v

end GridDiagram

end BraidedDualizability.BrTensModel
