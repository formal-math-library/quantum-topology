import Canon.Other.Proofs.Lemmas.Manifold.FlatDisc
import Canon.Other.Proofs.Lemmas.Manifold.Pants.Morse
import Canon.Other.Proofs.Lemmas.TQFT.Surface.Exchange
import Canon.Other.Proofs.Lemmas.TQFT.Surface.ModelInduction
import Canon.Other.Proofs.Lemmas.TQFT.Surface.ModelMorphisms

/-!
# The shape of a model bordism with few circles

A bordism that is a model beside cylinders has `r` circles besides those of the model, and for
`r = 0` and `r = 1` it is the model, or one circle beside the model, up to diffeomorphisms.

## Main results

* `componentCount_circlePower`, `componentCount_eq_of_isDiffeoHom`;
* `IsModelHom.exists_shape`;
* `exists_eq_of_zero`, `exists_eq_of_one`.
-/

open CategoryTheory MonoidalCategory Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Canon.TQFT

/-- A power of the circle has as many components as its exponent. -/
theorem componentCount_circlePower :
    ∀ r, componentCount (circlePower r).manifold.carrier = r
  | 0 => componentCount_empty
  | r + 1 => (Labelling.componentCount_sum _ _).trans
      (by rw [componentCount_circlePower r, componentCount_circle])

/-- Diffeomorphic one-manifolds have as many components as each other. -/
theorem componentCount_eq_of_isDiffeoHom {X Y : Bord 1} {f : X ⟶ Y} (hf : IsDiffeoHom f) :
    componentCount X.manifold.carrier = componentCount Y.manifold.carrier :=
  let ⟨φ, _, _⟩ := hf
  Nat.card_congr (Labelling.componentsEquiv φ.toHomeomorph)

/-- A morphism beside `r` circles, between diffeomorphisms. -/
def IsBeside (r : ℕ) {X Y M N : Bord 1} (g : M ⟶ N) (φ : X ⟶ Y) : Prop :=
  ∃ (a : X ⟶ circlePower r ⊗ M) (b : circlePower r ⊗ N ⟶ Y),
    IsDiffeoHom a ∧ IsDiffeoHom b ∧ φ = a ≫ (circlePower r ◁ g) ≫ b

/-- The circles of the ends of a morphism beside cylinders. -/
theorem IsBeside.componentCount_eq {r : ℕ} {X Y M N : Bord 1} {g : M ⟶ N} {φ : X ⟶ Y}
    (h : IsBeside r g φ) :
    componentCount X.manifold.carrier = r + componentCount M.manifold.carrier ∧
      componentCount Y.manifold.carrier = r + componentCount N.manifold.carrier := by
  obtain ⟨a, b, ha, hb, -⟩ := h
  exact ⟨(componentCount_eq_of_isDiffeoHom ha).trans ((Labelling.componentCount_sum _ _).trans
      (by rw [componentCount_circlePower])),
    (componentCount_eq_of_isDiffeoHom hb).symm.trans ((Labelling.componentCount_sum _ _).trans
      (by rw [componentCount_circlePower]))⟩

/-- The four possible shapes of a model beside cylinders, with the numbers of circles. -/
theorem IsModelHom.exists_shape {X Y : Bord 1} {φ : X ⟶ Y} (h : IsModelHom φ) :
    ∃ r,
      (componentCount X.manifold.carrier = r + 2 ∧ componentCount Y.manifold.carrier = r + 1 ∧
        IsBeside r pantsMulHom φ) ∨
      (componentCount X.manifold.carrier = r + 1 ∧ componentCount Y.manifold.carrier = r + 2 ∧
        IsBeside r pantsComulHom φ) ∨
      (componentCount X.manifold.carrier = r + 1 ∧ componentCount Y.manifold.carrier = r ∧
        IsBeside r discToHom φ) ∨
      (componentCount X.manifold.carrier = r ∧ componentCount Y.manifold.carrier = r + 1 ∧
        IsBeside r discFromHom φ) := by
  obtain ⟨M, N, K, hK, r, σ₀, hσ₀, σ₁, hσ₁, e⟩ := h
  have hb : IsBeside r (Bord.homMk (X := ⟨M⟩) (Y := ⟨N⟩) K) φ :=
    ⟨_, _, ⟨σ₀, hσ₀, rfl⟩, ⟨σ₁, hσ₁, rfl⟩, e⟩
  refine ⟨r, ?_⟩
  cases hK
  · have := hb.componentCount_eq
    rw [componentCount_circle_disjointUnion_circle, componentCount_circle] at this
    exact .inl ⟨this.1, this.2, hb⟩
  · have := hb.componentCount_eq
    rw [componentCount_circle_disjointUnion_circle, componentCount_circle] at this
    exact .inr (.inl ⟨this.1, this.2, hb⟩)
  · have := hb.componentCount_eq
    rw [componentCount_circle, componentCount_empty] at this
    exact .inr (.inr (.inl ⟨this.1, this.2, hb⟩))
  · have := hb.componentCount_eq
    rw [componentCount_circle, componentCount_empty] at this
    exact .inr (.inr (.inr ⟨this.1, this.2, hb⟩))

/-- Beside no circle a morphism stands alone, between diffeomorphisms. -/
theorem exists_eq_of_zero {X Y M N : Bord 1} {g : M ⟶ N} {φ : X ⟶ Y} (h : IsBeside 0 g φ) :
    ∃ (a : X ⟶ M) (b : N ⟶ Y), IsDiffeoHom a ∧ IsDiffeoHom b ∧ φ = a ≫ g ≫ b := by
  obtain ⟨a, b, ha, hb, rfl⟩ := h
  refine ⟨a ≫ (λ_ M).hom, (λ_ N).inv ≫ b, ha.comp (IsDiffeoHom.leftUnitor_hom M),
    (IsDiffeoHom.leftUnitor_inv N).comp hb, ?_⟩
  show a ≫ (𝟙_ (Bord 1) ◁ g) ≫ b = _
  simp

/-- Beside one circle a morphism stands beside the circle, between diffeomorphisms. -/
theorem exists_eq_of_one {X Y M N : Bord 1} {g : M ⟶ N} {φ : X ⟶ Y} (h : IsBeside 1 g φ) :
    ∃ (a : X ⟶ Bord.circle ⊗ M) (b : Bord.circle ⊗ N ⟶ Y),
      IsDiffeoHom a ∧ IsDiffeoHom b ∧ φ = a ≫ (Bord.circle ◁ g) ≫ b := by
  obtain ⟨a, b, ha, hb, rfl⟩ := h
  refine ⟨a ≫ ((λ_ Bord.circle).hom ▷ M), ((λ_ Bord.circle).inv ▷ N) ≫ b,
    ha.comp ((IsDiffeoHom.leftUnitor_hom _).whiskerRight M),
    ((IsDiffeoHom.leftUnitor_inv _).whiskerRight N).comp hb, ?_⟩
  show a ≫ ((𝟙_ (Bord 1) ⊗ Bord.circle) ◁ g) ≫ b = _
  rw [Category.assoc, ← whisker_exchange_assoc, ← comp_whiskerRight_assoc, Iso.hom_inv_id,
    id_whiskerRight, Category.id_comp]

end Canon.TQFT
