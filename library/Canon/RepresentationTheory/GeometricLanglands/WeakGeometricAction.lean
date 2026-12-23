import Canon.AlgebraicGeometry.IndCoh.DerivedFiberProduct
import Canon.AlgebraicGeometry.Perverse.Basic
import Canon.RepresentationTheory.GeometricLanglands.AffineFlag
import Canon.RepresentationTheory.GeometricLanglands.AffineHecke
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.CategoryTheory.Limits.Indization.Category
import Mathlib.CategoryTheory.Monoidal.Skeleton
import Mathlib.CategoryTheory.Subobject.NoetherianObject
import Mathlib.CategoryTheory.Triangulated.TStructure.Heart

universe w v₁ u₁ v u

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite

namespace CategoryTheory

/-- A weak homomorphism from a group `Γ` to a monoidal category `C`: a group homomorphism from `Γ`
to the group `(Skeleton C)ˣ` of isomorphism classes of invertible objects of `C`.
See more: bezrukavnikov-mirkovic-noncommutative-springer, §1.1, unnumbered (p. 10).
Catalogue: rt-def-weak-homomorphism-group-monoidal-category. -/
abbrev MonoidalCategory.WeakHom (Γ : Type*) [Group Γ] (C : Type u) [Category.{v} C]
    [MonoidalCategory C] :=
  Γ →* (Skeleton C)ˣ

end CategoryTheory

namespace AlgebraicGeometry.SheafFormalism

variable {C : Type u} [Category.{v} C] [HasPullbacks C] (F : SheafFormalism.{v, u, v₁, u₁} C)
  (Γ : Type*) [Group Γ] {X S : C} (f : X ⟶ S)

/-- The structure sheaf of the diagonal, `O_Δ = Δ_* O_X ∈ D(X ×_S X)`, the unit for convolution.
See more: bezrukavnikov-mirkovic-noncommutative-springer, §1.1, unnumbered (p. 10).
Catalogue: rt-def-weak-geometric-action-group-x-s. -/
def diagonalSheaf : F.D (pullback f f) :=
  (F.push (pullback.diagonal f)).obj (F.unit X)

/-- A weak geometric action of a group `Γ` on `X` over `S`: a weak homomorphism from `Γ` to
`D⁻(qCoh(X ×_S X))` with convolution, given by kernels `K_γ` with `K_1 ≅ O_Δ` and
`K_{γγ'} ≅ K_γ * K_{γ'}`.
See more: bezrukavnikov-mirkovic-noncommutative-springer, §1.1, unnumbered (p. 10).
Catalogue: rt-def-weak-geometric-action-group-x-s. -/
structure WeakGeometricAction where
  /-- The kernel `K_γ ∈ D(X ×_S X)` of `γ`. -/
  kernel : Γ → F.D (pullback f f)
  /-- `K_1 ≅ O_Δ`. -/
  kernelOne : Nonempty (kernel 1 ≅ F.diagonalSheaf f)
  /-- `K_{γγ'} ≅ K_γ * K_{γ'}`. -/
  kernelMul (γ γ' : Γ) :
    Nonempty (kernel (γ * γ') ≅ ((F.convolution f).obj (kernel γ)).obj (kernel γ'))

variable {F Γ f} in
/-- A weak geometric action is finite for the subcategories `coh Z = D^b(Coh(Z)) ⊂ D⁻(qCoh(Z))` if
every kernel lies in `D^b(Coh(X ×_S X))` and every `K_γ · −` preserves `D^b(Coh(X))`.
See more: bezrukavnikov-mirkovic-noncommutative-springer, §1.1, unnumbered (p. 11).
Catalogue: rt-def-finite-weak-geometric-action. -/
def WeakGeometricAction.IsFinite (ρ : F.WeakGeometricAction Γ f)
    (coh : ∀ Z : C, ObjectProperty (F.D Z)) : Prop :=
  ∀ γ : Γ, coh _ (ρ.kernel γ) ∧
    ∀ M : F.D X, coh X M → coh X (((F.convolutionAction f).obj (ρ.kernel γ)).obj M)

end AlgebraicGeometry.SheafFormalism

namespace CategoryTheory.AbelianPullbackFormalism

variable {S : Type u} [Category.{v} S] [CartesianMonoidalCategory S]
  (F : AbelianPullbackFormalism.{v₁, u₁} S) {X : S} [HasDerivedCategory.{w} (F.Mod X)]
  {W : Type*} {cell : W → S} (incl : ∀ w, cell w ⟶ X)

/-- `D^b_(B)(G/B)`: for the Bruhat cells `X_w ⟶ X = G/B`, the bounded complexes `K` each of whose
cohomology sheaves restricts on each cell to a constant sheaf `a_w^* V` with `V` noetherian
(finite-dimensional) on the point.
See more: amrw-koszul-tilting, §1.2, unnumbered (prose).
Catalogue: rt-con-constructible-derived-category-perverse-sheaves-flag-variety. -/
def bruhatConstructible : ObjectProperty (DerivedCategory (F.Mod X)) := fun K =>
  DerivedCategory.TStructure.t.bounded K ∧ ∀ (n : ℤ) (w : W), ∃ V : F.Mod (𝟙_ S),
    IsNoetherianObject V ∧ Nonempty ((F.pull (incl w)).obj
      ((DerivedCategory.homologyFunctor _ n).obj K) ≅ (F.pull (toUnit (cell w))).obj V)

/-- `Perv_(B)(G/B)`: the Bruhat-constructible complexes in the heart of the perverse t-structure
`p`.
See more: amrw-koszul-tilting, §1.2, unnumbered (prose).
Catalogue: rt-con-constructible-derived-category-perverse-sheaves-flag-variety. -/
def bruhatPerverse (p : Triangulated.TStructure (DerivedCategory (F.Mod X))) :
    ObjectProperty (DerivedCategory (F.Mod X)) :=
  F.bruhatConstructible incl ⊓ p.heart

end CategoryTheory.AbelianPullbackFormalism

namespace CategoryTheory.Monodromy

variable {P : Type u} [Category.{v} P] {Λ : Type*} [AddCommGroup Λ]
  (mon : Multiplicative Λ →* Aut (𝟭 P))

/-- The monodromy `λ ∈ Λ` acting on `Hom(M, N)`, `M` a pro-object and `N ∈ P`, by
`φ ↦ mon_λ(N) ∘ φ`.
See more: bezrukavnikov-two-realizations-affine-hecke, §3.1, unnumbered.
Catalogue: rt-def-pro-completed-categories-p-d-p-iw-d-iw. -/
def proAct (M : (Ind Pᵒᵖ)ᵒᵖ) (N : P) (l : Λ) :
    ((Ind.inclusion Pᵒᵖ).obj M.unop).obj (op (op N)) →
      ((Ind.inclusion Pᵒᵖ).obj M.unop).obj (op (op N)) :=
  ((Ind.inclusion Pᵒᵖ).obj M.unop).map ((mon (Multiplicative.ofAdd l)).hom.app N).op.op

/-- The pro-objects `M` of `P` whose monodromy coinvariants lie in `P`: there are `X ∈ P` and an
invariant `p : M ⟶ X` through which every invariant `φ : M ⟶ N`, `N ∈ P`, factors uniquely.
See more: bezrukavnikov-two-realizations-affine-hecke, §3.1, unnumbered.
Catalogue: rt-def-pro-completed-categories-p-d-p-iw-d-iw. -/
def HasCoinvariantsIn : ObjectProperty (Ind Pᵒᵖ)ᵒᵖ := fun M =>
  ∃ (X : P) (p : ((Ind.inclusion Pᵒᵖ).obj M.unop).obj (op (op X))),
    (∀ l, proAct mon M X l p = p) ∧
    ∀ (N : P) (φ : ((Ind.inclusion Pᵒᵖ).obj M.unop).obj (op (op N))),
      (∀ l, proAct mon M N l φ = φ) →
        ∃! g : X ⟶ N, ((Ind.inclusion Pᵒᵖ).obj M.unop).map g.op.op p = φ

/-- The pro-completed category `P̂` (for `P = P_{I₀I₀}` with its left monodromy) or `P̂_IW` (for
`P = P_IW`): the pro-objects of `P` with monodromy coinvariants in `P`.
See more: bezrukavnikov-two-realizations-affine-hecke, §3.1, unnumbered.
Catalogue: rt-def-pro-completed-categories-p-d-p-iw-d-iw. -/
abbrev ProCompletion : Type _ :=
  (HasCoinvariantsIn mon).FullSubcategory

end CategoryTheory.Monodromy
