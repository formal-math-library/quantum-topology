import Canon.HigherCat.SegalFunctor
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.CategoryTheory.Functor.Currying

/-!
# The bar construction of a Γ-space

The simplicial circle `Δ[1]/∂Δ[1]` is a simplicial finite pointed set, with the set `⟨k⟩` in degree
`k`. The values of a Γ-space `A` on it form a simplicial space, the bar construction of `A`. Its
diagonal receives the suspension of `A⟨1⟩`.
-/

universe u v w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat

namespace Published2.GammaSpace

variable {C : Type w} [Category.{v} C]

/-- Segal's bar construction of a functor `A` from `Γ` to a category `C`: the simplicial object
`⦋k⦌ ↦ A⟨k⟩` of the values of `A` on the simplicial circle `Δ[1]/∂Δ[1]`.

See more: schwede-symmetric-spectra p.152
Convention: the source evaluates a Γ-space at any finite pointed simplicial set; this is its value at the circle. -/
def bar (A : SegalGamma ⥤ C) : SimplicialObject C :=
  SegalGamma.ofSimplex ⋙ A

variable (A : SegalGamma ⥤ SSet.{u})

/-- The classifying space of a Γ-space `A`: the diagonal of its bar construction, with the set of
`k`-simplices of `A⟨k⟩` in degree `k`. It is the value of `A` at the simplicial circle.

See more: schwede-symmetric-spectra p.152 -/
def classifyingSpace : SSet.{u} :=
  Functor.diag SimplexCategoryᵒᵖ ⋙ Functor.uncurry.obj (bar A)

/-- The map `A⟨m⟩ × Δ[m] ⟶ B A` to the classifying space of a Γ-space `A`. A `k`-simplex of `Δ[m]`
gives a pointed map from `⟨m⟩` to `⟨k⟩`, which is applied to the `k`-simplices of `A⟨m⟩`. -/
def ofSimplex (m : ℕ) : A.obj m ⊗ Δ[m] ⟶ classifyingSpace A where
  app k := ↾fun x ↦ (A.map (SegalGamma.ofSimplex.map (SSet.stdSimplex.objEquiv x.2).op)).app k x.1
  naturality k l θ := ConcreteCategory.hom_ext _ _ fun x ↦ by
    have h : SegalGamma.ofSimplex.map (SSet.stdSimplex.objEquiv ((Δ[m] : SSet.{u}).map θ x.2)).op =
        SegalGamma.ofSimplex.map (SSet.stdSimplex.objEquiv x.2).op ≫
          SegalGamma.ofSimplex.map θ := by
      rw [← Functor.map_comp]
      rfl
    change (A.map (SegalGamma.ofSimplex.map (SSet.stdSimplex.objEquiv
        ((Δ[m] : SSet.{u}).map θ x.2)).op)).app l ((A.obj m).map θ x.1) =
      (A.obj _).map θ ((A.map (SegalGamma.ofSimplex.map θ)).app k
        ((A.map (SegalGamma.ofSimplex.map (SSet.stdSimplex.objEquiv x.2).op)).app k x.1))
    rw [h, A.map_comp]
    exact NatTrans.naturality_apply (A.map _ ≫ A.map (SegalGamma.ofSimplex.map θ)) θ x.1

/-- The map from `A⟨0⟩` to the classifying space of a Γ-space `A`. -/
def ofZero : A.obj (0 : ℕ) ⟶ classifyingSpace A :=
  lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _) ≫ ofSimplex A 0

/-- The projection of the cylinder `A⟨1⟩ × Δ[1]` to `A⟨0⟩`. -/
def toZero : A.obj (1 : ℕ) ⊗ Δ[1] ⟶ A.obj (0 : ℕ) :=
  fst _ _ ≫ SimplicialObject.δ (bar A) (0 : Fin 2)

/-- The part of the cylinder `A⟨1⟩ × Δ[1]` that the smash product with the circle collapses: the two
ends, and the cylinder on the image of `A⟨0⟩`. -/
def collapsed : (A.obj (1 : ℕ) ⊗ Δ[1]).Subcomplex :=
  (SSet.Subcomplex.range (SimplicialObject.σ (bar A) (0 : Fin 1))).unionProd ∂Δ[1]

/-- On the collapsed part of the cylinder the map to the classifying space goes through `A⟨0⟩`. -/
theorem collapsed_ι_ofSimplex :
    (collapsed A).ι ≫ ofSimplex A 1 = ((collapsed A).ι ≫ toZero A) ≫ ofZero A := by
  ext k ⟨⟨x, t⟩, h⟩
  have comp : ∀ {l m n : SimplexCategory} (f : m ⟶ l) (g : n ⟶ m) (z : (A.obj l.len).obj k),
      (A.map (SegalGamma.ofSimplex.map g.op)).app k
        ((A.map (SegalGamma.ofSimplex.map f.op)).app k z) =
          (A.map (SegalGamma.ofSimplex.map (g ≫ f).op)).app k z := fun f g z ↦ by
    rw [op_comp, SegalGamma.ofSimplex.map_comp, A.map_comp]
    rfl
  refine Eq.trans ?_
    (comp (SimplexCategory.δ (0 : Fin 2)) (SimplexCategory.const k.unop ⦋0⦌ 0) x).symm
  change (A.map (SegalGamma.ofSimplex.map (SSet.stdSimplex.objEquiv t).op)).app k x = _
  rcases h with ⟨-, ht⟩ | ⟨⟨y, rfl⟩, -⟩
  · obtain ⟨i, hi⟩ : ∃ i : Fin 2, ∀ a, SSet.stdSimplex.asOrderHom t a ≠ i := by
      by_contra! h
      exact ht fun i ↦ h i
    have h1 : ∀ i b : Fin 2, b ≠ i → b = i.rev := by decide
    have h2 : SSet.stdSimplex.objEquiv t =
        SimplexCategory.const k.unop ⦋0⦌ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ i.rev :=
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a ↦ h1 i _ (hi a)))
    have h3 : SegalGamma.ofSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i.rev).op =
        SegalGamma.ofSimplex.map (SimplexCategory.δ (0 : Fin 2)).op :=
      InducedCategory.hom_ext (Pointed.Hom.ext (funext fun _ ↦ Subsingleton.elim (α := Fin 1) _ _))
    rw [h2, op_comp, op_comp, SegalGamma.ofSimplex.map_comp, SegalGamma.ofSimplex.map_comp, h3]
  · refine (comp (SimplexCategory.σ (0 : Fin 1)) _ y).trans
      (Eq.trans ?_ (comp (SimplexCategory.σ (0 : Fin 1)) _ y).symm)
    rw [SimplexCategory.isTerminalZero.hom_ext (_ ≫ SimplexCategory.σ (0 : Fin 1))]

/-- The smash product `A(S⁰) ∧ S¹` of the value `A⟨1⟩` of a Γ-space at `S⁰` with the circle: in the
cylinder `A⟨1⟩ × Δ[1]` the two ends and the cylinder on the image of `A⟨0⟩` are collapsed to
`A⟨0⟩`. -/
noncomputable def smashCircle : SSet.{u} :=
  pushout (collapsed A).ι ((collapsed A).ι ≫ toZero A)

/-- The assembly map `A(S⁰) ∧ S¹ ⟶ A(S¹)` of a Γ-space `A`, from the suspension of `A⟨1⟩` to the
classifying space. A `k`-simplex of the circle is an element of the finite pointed set `⟨k⟩`, and so
a pointed map from `⟨1⟩` to `⟨k⟩`, which is applied to the `k`-simplices of `A⟨1⟩`.

See more: schwede-symmetric-spectra p.149
See more: schwede-symmetric-spectra p.152
Convention: `A⟨0⟩` need not be a point; the smash product is formed over it, and is that of pointed simplicial sets when `A⟨0⟩` is a point. -/
noncomputable def suspension : smashCircle A ⟶ classifyingSpace A :=
  pushout.desc (ofSimplex A 1) (ofZero A) (collapsed_ι_ofSimplex A)

end Published2.GammaSpace
