import Canon.RepresentationTheory.Soergel.Diagrammatic.Basic

universe u

open Module CategoryTheory MonoidalCategory

namespace CoxeterMatrix.Realization

variable {B : Type u} {M : CoxeterMatrix B} {k h : Type*} [CommRing k] [AddCommGroup h]
  [Module k h] [Module.Free k h] [Module.Finite k h]

local notation "𝓡" => SymmetricAlgebra k (Dual k h)

/-- The graph `φ : X → Y` with a box labelled `f ∈ R` placed in its leftmost region:
`(𝟙 ⊗ X ≅ X) ∘ (f ⊗ id_X) ∘ (X ≅ 𝟙 ⊗ X)` followed by `φ`. This is the left action of `R`
on the morphism spaces of the diagrammatic category, i.e. the source's scalars after
base change.
See more: Elias–Williamson, *Soergel calculus*, Remark 5.6.
Catalogue: rt-con-color-removal. -/
def SoergelGenerators.boxSMul {P : M.Realization k h} {C : Type*} [Category C]
    [MonoidalCategory C] [Preadditive C] [Linear k C] (G : P.SoergelGenerators C) (f : 𝓡)
    {X Y : C} (φ : X ⟶ Y) : X ⟶ Y :=
  (λ_ X).inv ≫ (G.box f : 𝟙_ C ⟶ 𝟙_ C) ▷ X ≫ (λ_ X).hom ≫ φ

variable {B₂ : Type*} {M₂ : CoxeterMatrix B₂} {h₂ : Type*} [AddCommGroup h₂] [Module k h₂]
  [Module.Free k h₂] [Module.Finite k h₂]

/-- The image `ι(ψ)` of a Soergel graph `ψ : B_x → B_y` under a generator-preserving functor,
read as a graph `B_{e(x)} → B_{e(y)}` through the identifications `ι(B_x) ≅ B_{e(x)}`: the same
graph with every colour `s` recoloured `e(s)` and every box `f` relabelled `φ(f)`. For
`x = y = []` this is `ε ≫ ι(ψ) ≫ η`, the convention of `GeneratorFunctor.map_box`.
See more: Elias–Williamson, *Soergel calculus*, Remark 5.6.
Catalogue: rt-con-color-removal. -/
def GeneratorFunctor.mapGraph {P : M.Realization k h} {P₂ : M₂.Realization k h₂}
    {C₁ C₂ : Type*} [Category C₁] [MonoidalCategory C₁] [Preadditive C₁] [Linear k C₁]
    [Category C₂] [MonoidalCategory C₂] [Preadditive C₂] [Linear k C₂]
    {G₁ : P.SoergelGenerators C₁} {G₂ : P₂.SoergelGenerators C₂} {e : B → B₂}
    {φ : 𝓡 →ₐ[k] SymmetricAlgebra k (Dual k h₂)} (ι : GeneratorFunctor G₁ G₂ e φ)
    {x y : List B}
    (ψ : (x.map G₁.obj).foldr (· ⊗ ·) (𝟙_ C₁) ⟶ (y.map G₁.obj).foldr (· ⊗ ·) (𝟙_ C₁)) :
    ((x.map e).map G₂.obj).foldr (· ⊗ ·) (𝟙_ C₂) ⟶
      ((y.map e).map G₂.obj).foldr (· ⊗ ·) (𝟙_ C₂) :=
  (G₁.mapWordIso G₂ ι.functor ι.objIso x).inv ≫ ι.functor.map ψ ≫
    (G₁.mapWordIso G₂ ι.functor ι.objIso y).hom

/-- A colour removal of a Soergel graph `φ : B_{e(x)} → B_{e(y)}` of `D_{S₂}` whose boundary
colours all lie in `S₁` (through `e : S₁ ↪ S₂`), for the inclusion functor
`ι : D_{S₁} → D_{S₂}`: a finite list of pairs `(fᵢ, ψᵢ)`, `fᵢ ∈ R₂` a polynomial and
`ψᵢ : B_x → B_y` a graph of `D_{S₁}`, with `φ = Σᵢ fᵢ · ι(ψᵢ)` (`fᵢ` a box in the leftmost
region). So `φ` lies in the span, over `R₂`, of graphs using no colour outside `e(S₁)`: every
extraneous colour is removed at once. Boxes are taken from `R₂`, not `R₁` (ι is full only
after base change); boxes in inner regions are not needed, as polynomial forcing moves them
to the left at the cost of further graphs coloured in `S₁`. The empty list is a colour removal
of `0`. A colour removal is data (the rewriting), not the mere fact that one exists.
See more: Elias–Williamson, *Soergel calculus*, Remark 5.6.
Catalogue: rt-con-color-removal. -/
structure DiagrammaticHeckeModel.Inclusion.ColorRemoval {P : M.Realization k h}
    {P₂ : M₂.Realization k h₂} {W W₂ : Type*} [Group W] [Group W₂] {cs : CoxeterSystem M W}
    {cs₂ : CoxeterSystem M₂ W₂} {D₁ : P.DiagrammaticHeckeModel cs}
    {D₂ : P₂.DiagrammaticHeckeModel cs₂} {e : B ↪ B₂} {ψ : Dual k h →ₗ[k] Dual k h₂}
    {hM : ∀ s t, M₂ (e s) (e t) = M s t} {hψ : ∀ s, ψ (P.root s) = P₂.root (e s)}
    {hψ' : ∀ s x, ψ x (P₂.coroot (e s)) = x (P.coroot s)}
    (ι : D₁.Inclusion D₂ e ψ hM hψ hψ') {x y : List B}
    (φ : ((x.map e).map D₂.gens.obj).foldr (· ⊗ ·) (𝟙_ D₂.C) ⟶
      ((y.map e).map D₂.gens.obj).foldr (· ⊗ ·) (𝟙_ D₂.C)) where
  /-- The terms `(fᵢ, ψᵢ)`: a polynomial of `R₂` and a graph coloured by `S₁`. -/
  terms : List (SymmetricAlgebra k (Dual k h₂) ×
    ((x.map D₁.gens.obj).foldr (· ⊗ ·) (𝟙_ D₁.C) ⟶
      (y.map D₁.gens.obj).foldr (· ⊗ ·) (𝟙_ D₁.C)))
  /-- `φ = Σᵢ fᵢ · ι(ψᵢ)`. -/
  eq : φ = (terms.map fun p ↦ D₂.gens.boxSMul p.1 (ι.mapGraph p.2)).sum

end CoxeterMatrix.Realization
