import Canon.Other.Proofs.Lemmas.Category.Frobenius.Genus
import Canon.Other.Proofs.Lemmas.TQFT.Surface.CircleRelabel

/-!
# States that are unions of split surfaces with handles

For a commutative Frobenius structure on the circle of `Bord 1`, a split is a composite of
coproducts and counits out of one circle, and a normal state is a disjoint union of states which
are handles on the unit followed by a split. Every circle of a normal state can be moved to the
front, so normal states are stable under the product, the coproduct, the unit and the counit on
the front circles.

## Main definitions

* `IsSplit f`, `IsNormalState s`, `PreservesNormal φ`.

## Main results

* `IsNormalState.exists_front`;
* `preservesNormal_mul`, `preservesNormal_comul`, `preservesNormal_one`, `preservesNormal_counit`;
* `IsNormalState.closed`: a closed normal state is trivial or begins with a genus.
-/

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj

noncomputable section

namespace Canon

universe v u

section Coherence

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {S Y Y' Z Z' V W W' : C}

/-- A state beside another, inside the front decomposition of a third. -/
private theorem pair_nested (a : 𝟙_ C ⟶ S ⊗ Y) (t : 𝟙_ C ⟶ Z) (u : 𝟙_ C ⟶ V) (z' : Y ⊗ Z ⟶ W')
    (z : W' ⊗ V ⟶ W) :
    (λ_ (𝟙_ C)).inv ≫ (((λ_ (𝟙_ C)).inv ≫ (a ⊗ₘ t) ≫ (α_ S Y Z).hom ≫ S ◁ z') ⊗ₘ u) ≫
        (α_ S W' V).hom ≫ S ◁ z =
      (λ_ (𝟙_ C)).inv ≫ (a ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ (t ⊗ₘ u))) ≫ (α_ S Y (Z ⊗ V)).hom ≫
        S ◁ ((α_ Y Z V).inv ≫ z' ▷ V ≫ z) := by
  calc _ = ((λ_ (𝟙_ C)).inv ≫ (((λ_ (𝟙_ C)).inv ≫ (a ⊗ₘ t)) ⊗ₘ u)) ≫
        ((α_ S Y Z).hom ≫ S ◁ z') ▷ V ≫ (α_ S W' V).hom ≫ S ◁ z := by
        simp [tensorHom_def', Category.assoc]
    _ = ((λ_ (𝟙_ C)).inv ≫ (a ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ (t ⊗ₘ u))) ≫ (α_ (S ⊗ Y) Z V).inv) ≫
        ((α_ S Y Z).hom ≫ S ◁ z') ▷ V ≫ (α_ S W' V).hom ≫ S ◁ z := by
        congr 1
        monoidal
    _ = _ := by simp

/-- A morphism on the front circle acts on the first component. -/
private theorem front_whiskerRight {M : C} (φ : S ⟶ M) {a : 𝟙_ C ⟶ S ⊗ Y} (t : 𝟙_ C ⟶ Z)
    (z : Y ⊗ Z ⟶ W) :
    ((λ_ (𝟙_ C)).inv ≫ (a ⊗ₘ t) ≫ (α_ S Y Z).hom ≫ S ◁ z) ≫ φ ▷ W =
      (λ_ (𝟙_ C)).inv ≫ ((a ≫ φ ▷ Y) ⊗ₘ t) ≫ (α_ M Y Z).hom ≫ M ◁ z := by
  simp only [Category.assoc]
  rw [whisker_exchange, ← associator_naturality_left_assoc]
  simp only [tensorHom_def', comp_whiskerRight, Category.assoc]

variable [SymmetricCategory C]

/-- The order of two states does not matter. -/
private theorem swap_states (t : 𝟙_ C ⟶ Z) (u : 𝟙_ C ⟶ V) :
    (λ_ (𝟙_ C)).inv ≫ (u ⊗ₘ t) ≫ (β_ V Z).hom = (λ_ (𝟙_ C)).inv ≫ (t ⊗ₘ u) := by
  rw [BraidedCategory.braiding_naturality, braiding_tensorUnit_left]
  simp [unitors_equal, unitors_inv_equal]

/-- The product on the front circles of two components makes one component. -/
private theorem merge_states (m : S ⊗ S ⟶ S) (a : 𝟙_ C ⟶ S ⊗ Y) (b : 𝟙_ C ⟶ S ⊗ Y')
    (t : 𝟙_ C ⟶ Z) (z' : Y' ⊗ Z ⟶ Z') (z : Z' ⊗ Y ⟶ W) :
    ((λ_ (𝟙_ C)).inv ≫ (a ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ (b ⊗ₘ t) ≫ (α_ S Y' Z).hom ≫ S ◁ z')) ≫
        (α_ S Y (S ⊗ Z')).hom ≫ S ◁ ((β_ Y (S ⊗ Z')).hom ≫ (α_ S Z' Y).hom ≫ S ◁ z)) ≫
          (α_ S S W).inv ≫ m ▷ W =
      (λ_ (𝟙_ C)).inv ≫
        (((λ_ (𝟙_ C)).inv ≫ (a ⊗ₘ b) ≫ tensorμ S Y S Y' ≫ m ▷ (Y ⊗ Y')) ⊗ₘ t) ≫
          (α_ S (Y ⊗ Y') Z).hom ≫
            S ◁ ((α_ Y Y' Z).hom ≫ Y ◁ z' ≫ (β_ Y Z').hom ≫ z) := by
  have h1 : (λ_ (𝟙_ C)).inv ≫ (a ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ (b ⊗ₘ t))) =
      (λ_ (𝟙_ C)).inv ≫ (((λ_ (𝟙_ C)).inv ≫ (a ⊗ₘ b)) ⊗ₘ t) ≫ (α_ _ _ _).hom := by
    monoidal
  have h2 : (α_ S Y (S ⊗ Z')).hom ≫ S ◁ ((β_ Y (S ⊗ Z')).hom ≫ (α_ S Z' Y).hom ≫ S ◁ z) ≫
      (α_ S S W).inv ≫ m ▷ W =
      tensorμ S Y S Z' ≫ (S ⊗ S) ◁ ((β_ Y Z').hom ≫ z) ≫ m ▷ W := by
    simp [tensorμ, BraidedCategory.braiding_tensor_right_hom]
  have h4 : Y ◁ (S ◁ z') ≫ (α_ Y S Z').inv ≫ (β_ Y S).hom ▷ Z' ≫ (α_ S Y Z').hom =
      (α_ Y S (Y' ⊗ Z)).inv ≫ (β_ Y S).hom ▷ (Y' ⊗ Z) ≫ (α_ S Y (Y' ⊗ Z)).hom ≫
        S ◁ Y ◁ z' := by
    rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, associator_naturality_right]
  have h3 : (S ⊗ Y) ◁ (α_ S Y' Z).hom ≫ (S ⊗ Y) ◁ (S ◁ z') ≫ tensorμ S Y S Z' =
      (α_ (S ⊗ Y) (S ⊗ Y') Z).inv ≫ tensorμ S Y S Y' ▷ Z ≫
        (α_ (S ⊗ S) (Y ⊗ Y') Z).hom ≫ (S ⊗ S) ◁ ((α_ Y Y' Z).hom ≫ Y ◁ z') := by
    calc _ = (S ⊗ Y) ◁ (α_ S Y' Z).hom ≫ (α_ S Y (S ⊗ Y' ⊗ Z)).hom ≫
          S ◁ (Y ◁ (S ◁ z') ≫ (α_ Y S Z').inv ≫ (β_ Y S).hom ▷ Z' ≫ (α_ S Y Z').hom) ≫
            (α_ S S (Y ⊗ Z')).inv := by simp [tensorμ]
      _ = _ := by
        rw [h4, tensorμ]
        monoidal
  calc _ = ((λ_ (𝟙_ C)).inv ≫ (a ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ (b ⊗ₘ t)))) ≫
        ((S ⊗ Y) ◁ (α_ S Y' Z).hom ≫ (S ⊗ Y) ◁ (S ◁ z')) ≫
          (α_ S Y (S ⊗ Z')).hom ≫ S ◁ ((β_ Y (S ⊗ Z')).hom ≫ (α_ S Z' Y).hom ≫ S ◁ z) ≫
            (α_ S S W).inv ≫ m ▷ W := by
        simp [tensorHom_def, Category.assoc]
    _ = (λ_ (𝟙_ C)).inv ≫ (((λ_ (𝟙_ C)).inv ≫ (a ⊗ₘ b)) ⊗ₘ t) ≫ tensorμ S Y S Y' ▷ Z ≫
        (α_ (S ⊗ S) (Y ⊗ Y') Z).hom ≫ (S ⊗ S) ◁ ((α_ Y Y' Z).hom ≫ Y ◁ z') ≫
          (S ⊗ S) ◁ ((β_ Y Z').hom ≫ z) ≫ m ▷ W := by
        rw [h1, h2]
        simp only [Category.assoc]
        rw [reassoc_of% h3]
        simp
    _ = (λ_ (𝟙_ C)).inv ≫ (((λ_ (𝟙_ C)).inv ≫ (a ⊗ₘ b)) ⊗ₘ t) ≫ tensorμ S Y S Y' ▷ Z ≫
        (α_ (S ⊗ S) (Y ⊗ Y') Z).hom ≫ m ▷ ((Y ⊗ Y') ⊗ Z) ≫
          S ◁ ((α_ Y Y' Z).hom ≫ Y ◁ z' ≫ (β_ Y Z').hom ≫ z) := by
        simp only [← whisker_exchange, ← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc]
    _ = _ := by simp [tensorHom_def']

end Coherence

namespace TQFT

section States

variable [MonObj Bord.circle] [ComonObj Bord.circle]

/-- The composites of coproducts and counits out of one circle, up to diffeomorphisms. -/
inductive IsSplit : ∀ {X : Bord 1}, (Bord.circle ⟶ X) → Prop
  | single {X : Bord 1} {d : Bord.circle ⟶ X} : IsDiffeoHom d → IsSplit d
  | close {X : Bord 1} {d : 𝟙_ (Bord 1) ⟶ X} : IsDiffeoHom d → IsSplit (ε[Bord.circle] ≫ d)
  | node {Y Y' X : Bord 1} {f : Bord.circle ⟶ Y} {f' : Bord.circle ⟶ Y'} {d : Y ⊗ Y' ⟶ X} :
      IsSplit f → IsSplit f' → IsDiffeoHom d → IsSplit (Δ[Bord.circle] ≫ (f ⊗ₘ f') ≫ d)

/-- The states which are disjoint unions of handles on the unit followed by splits. -/
inductive IsNormalState : ∀ {X : Bord 1}, (𝟙_ (Bord 1) ⟶ X) → Prop
  | unit {X : Bord 1} {d : 𝟙_ (Bord 1) ⟶ X} : IsDiffeoHom d → IsNormalState d
  | component {Y Z X : Bord 1} (n : ℕ) {f : Bord.circle ⟶ Y} {t : 𝟙_ (Bord 1) ⟶ Z} {d : Y ⊗ Z ⟶ X} :
      IsSplit f → IsNormalState t → IsDiffeoHom d →
        IsNormalState ((λ_ (𝟙_ (Bord 1))).inv ≫ ((genusState Bord.circle n ≫ f) ⊗ₘ t) ≫ d)

/-- A morphism beside cylinders sends normal states to normal states. -/
def PreservesNormal {X Y : Bord 1} (φ : X ⟶ Y) : Prop :=
  ∀ ⦃W : Bord 1⦄ (s : 𝟙_ (Bord 1) ⟶ X ⊗ W), IsNormalState s → IsNormalState (s ≫ φ ▷ W)

variable {X Y W : Bord 1}

/-- Normal states are stable under diffeomorphisms of their ends. -/
theorem IsNormalState.comp {s : 𝟙_ (Bord 1) ⟶ X} (hs : IsNormalState s) {d : X ⟶ Y}
    (hd : IsDiffeoHom d) : IsNormalState (s ≫ d) := by
  cases hs with
  | unit he => exact .unit (he.comp hd)
  | component n h ht he => simp only [Category.assoc]; exact .component n h ht (he.comp hd)

variable [IsFrobeniusObj Bord.circle] [IsCommComonObj Bord.circle]

omit [MonObj Bord.circle] [IsFrobeniusObj Bord.circle] in
/-- A circle at an end of a split is the first leg of a coproduct. -/
theorem IsSplit.exists_front {f : Bord.circle ⟶ X} (hf : IsSplit f) {d : X ⟶ Bord.circle ⊗ W}
    (hd : IsDiffeoHom d) :
    ∃ f' : Bord.circle ⟶ W, IsSplit f' ∧ f ≫ d = Δ[Bord.circle] ≫ Bord.circle ◁ f' := by
  induction hf generalizing W with
  | @single X e he =>
    have hc := componentCount_eq_of_isDiffeoHom (he.comp hd)
    rw [componentCount_tensor] at hc
    have hW : componentCount W.manifold.carrier = 0 := by omega
    obtain ⟨u, hu⟩ := exists_isDiffeoHom_of_empty hW
    refine ⟨ε[Bord.circle] ≫ u, .close hu, ?_⟩
    rw [MonoidalCategory.whiskerLeft_comp, ComonObj.comul_counit_assoc]
    exact (he.comp hd).eq_of_componentCount_le_one
      ((IsDiffeoHom.rightUnitor_inv Bord.circle).comp (hu.whiskerLeft Bord.circle)) (by
        rw [componentCount_tensor, hW, add_zero]; exact componentCount_circle.le)
  | @close X e he =>
    have hc := componentCount_eq_of_isDiffeoHom (he.comp hd)
    rw [componentCount_tensor, show componentCount Bord.circle.manifold.carrier = 1 from
      componentCount_circle, show componentCount (𝟙_ (Bord 1)).manifold.carrier = 0 from
      componentCount_empty] at hc
    omega
  | @node Y Y' X g g' e hg hg' he ih ih' =>
    rcases (he.comp hd).exists_front with ⟨A, a, z, ha, hz, eq⟩ | ⟨B, b, z, hb, hz, eq⟩
    · obtain ⟨g₁, hg₁, e₁⟩ := ih ha
      refine ⟨Δ[Bord.circle] ≫ (g₁ ⊗ₘ g') ≫ z, .node hg₁ hg' hz, ?_⟩
      simp only [Category.assoc, eq, MonoidalCategory.whiskerLeft_comp, ComonObj.comul_assoc_assoc]
      rw [reassoc_of% (show (g ⊗ₘ g') ≫ a ▷ Y' = (g ≫ a) ⊗ₘ g' by simp [tensorHom_def']), e₁]
      simp [tensorHom_def', whisker_exchange_assoc]
    · obtain ⟨g₁, hg₁, e₁⟩ := ih' hb
      refine ⟨Δ[Bord.circle] ≫ (g₁ ⊗ₘ g) ≫ z, .node hg₁ hg hz, ?_⟩
      simp only [Category.assoc, eq, MonoidalCategory.whiskerLeft_comp, ComonObj.comul_assoc_assoc,
        BraidedCategory.braiding_naturality_assoc, IsCommComonObj.comul_comm_assoc]
      rw [reassoc_of% (show (g' ⊗ₘ g) ≫ b ▷ Y = (g' ≫ b) ⊗ₘ g by simp [tensorHom_def']), e₁]
      simp [tensorHom_def', whisker_exchange_assoc]

omit [IsFrobeniusObj Bord.circle] in
/-- A circle of a normal state is at the front of one component. -/
theorem IsNormalState.exists_front {s : 𝟙_ (Bord 1) ⟶ X} (hs : IsNormalState s)
    {d : X ⟶ Bord.circle ⊗ W} (hd : IsDiffeoHom d) :
    ∃ (Y Z : Bord 1) (n : ℕ) (f : Bord.circle ⟶ Y) (t : 𝟙_ (Bord 1) ⟶ Z) (z : Y ⊗ Z ⟶ W),
      IsSplit f ∧ IsNormalState t ∧ IsDiffeoHom z ∧
        s ≫ d = (λ_ (𝟙_ (Bord 1))).inv ≫
          ((genusState Bord.circle n ≫ Δ[Bord.circle] ≫ Bord.circle ◁ f) ⊗ₘ t) ≫
            (α_ Bord.circle Y Z).hom ≫ Bord.circle ◁ z := by
  induction hs generalizing W with
  | @unit X e he =>
    have hc := componentCount_eq_of_isDiffeoHom (he.comp hd)
    rw [componentCount_tensor, show componentCount Bord.circle.manifold.carrier = 1 from
      componentCount_circle, show componentCount (𝟙_ (Bord 1)).manifold.carrier = 0 from
      componentCount_empty] at hc
    omega
  | @component Y Z X n f t e hf ht he ih =>
    rcases (he.comp hd).exists_front with ⟨A, a, z, ha, hz, eq⟩ | ⟨B, b, z, hb, hz, eq⟩
    · obtain ⟨f₁, hf₁, e₁⟩ := hf.exists_front ha
      refine ⟨A, Z, n, f₁, t, z, hf₁, ht, hz, ?_⟩
      rw [← e₁]
      simp only [Category.assoc, eq]
      simp [tensorHom_def', comp_whiskerRight]
    · obtain ⟨Y₁, Z₁, m, f₁, t₁, z₁, hf₁, ht₁, hz₁, e₁⟩ := ih hb
      refine ⟨Y₁, Z₁ ⊗ Y, m, f₁, (λ_ (𝟙_ (Bord 1))).inv ≫ (t₁ ⊗ₘ (genusState Bord.circle n ≫ f)),
        (α_ Y₁ Z₁ Y).inv ≫ z₁ ▷ Y ≫ z, hf₁, ?_,
        (IsDiffeoHom.associator_inv _ _ _).comp ((hz₁.whiskerRight Y).comp hz), ?_⟩
      · rw [← swap_states]
        exact .component n hf ht₁ (IsDiffeoHom.braiding_hom _ _)
      · simp only [Category.assoc, eq]
        rw [reassoc_of% (swap_states t (genusState Bord.circle n ≫ f))]
        rw [← pair_nested, ← e₁]
        simp [tensorHom_def', comp_whiskerRight]

omit [IsFrobeniusObj Bord.circle] [IsCommComonObj Bord.circle] in
/-- The unit makes a new component. -/
theorem preservesNormal_one : PreservesNormal η[Bord.circle] := fun W s hs => by
  rw [show s ≫ η[Bord.circle] ▷ W = (λ_ (𝟙_ (Bord 1))).inv ≫
    ((genusState Bord.circle 0 ≫ 𝟙 Bord.circle) ⊗ₘ (s ≫ (λ_ W).hom)) ≫ 𝟙 (Bord.circle ⊗ W) by
      simp [genusState, tensorHom_def']]
  exact .component 0 (.single (IsDiffeoHom.id Bord.circle))
    (hs.comp (IsDiffeoHom.leftUnitor_hom W)) (IsDiffeoHom.id _)

omit [IsFrobeniusObj Bord.circle] in
/-- The counit shortens a component. -/
theorem preservesNormal_counit : PreservesNormal ε[Bord.circle] := fun W s hs => by
  obtain ⟨Y, Z, n, f, t, z, hf, ht, hz, e⟩ := hs.exists_front (IsDiffeoHom.id _)
  rw [Category.comp_id] at e
  rw [e, front_whiskerRight,
    show (genusState Bord.circle n ≫ Δ[Bord.circle] ≫ Bord.circle ◁ f) ≫ ε[Bord.circle] ▷ Y =
      (genusState Bord.circle n ≫ f) ≫ (λ_ Y).inv by simp [whisker_exchange]]
  rw [show (λ_ (𝟙_ (Bord 1))).inv ≫ (((genusState Bord.circle n ≫ f) ≫ (λ_ Y).inv) ⊗ₘ t) ≫
      (α_ (𝟙_ (Bord 1)) Y Z).hom ≫ 𝟙_ (Bord 1) ◁ z =
    (λ_ (𝟙_ (Bord 1))).inv ≫ ((genusState Bord.circle n ≫ f) ⊗ₘ t) ≫ (z ≫ (λ_ W).inv) by
      simp [tensorHom_def']]
  exact .component n hf ht (hz.comp (IsDiffeoHom.leftUnitor_inv W))

omit [IsFrobeniusObj Bord.circle] in
/-- The coproduct lengthens a component. -/
theorem preservesNormal_comul : PreservesNormal Δ[Bord.circle] := fun W s hs => by
  obtain ⟨Y, Z, n, f, t, z, hf, ht, hz, e⟩ := hs.exists_front (IsDiffeoHom.id _)
  rw [Category.comp_id] at e
  rw [e, front_whiskerRight,
    show (genusState Bord.circle n ≫ Δ[Bord.circle] ≫ Bord.circle ◁ f) ≫ Δ[Bord.circle] ▷ Y =
      genusState Bord.circle n ≫ Δ[Bord.circle] ≫ (Δ[Bord.circle] ⊗ₘ f) ≫ 𝟙 _ by
        simp [tensorHom_def', whisker_exchange]]
  refine .component n (.node ?_ hf (IsDiffeoHom.id _)) ht
    ((IsDiffeoHom.associator_hom _ _ _).comp (hz.whiskerLeft _))
  rw [show Δ[Bord.circle] = Δ[Bord.circle] ≫ (𝟙 Bord.circle ⊗ₘ 𝟙 Bord.circle) ≫ 𝟙 _ by simp]
  exact .node (.single (IsDiffeoHom.id Bord.circle)) (.single (IsDiffeoHom.id Bord.circle))
    (IsDiffeoHom.id _)

/-- The product adds a handle to a component or makes one component of two. -/
theorem preservesNormal_mul : PreservesNormal μ[Bord.circle] := fun W s hs => by
  obtain ⟨Y, Z, n, f, t, z, hf, ht, hz, e⟩ :=
    hs.exists_front (IsDiffeoHom.associator_hom Bord.circle Bord.circle W)
  rw [show s = (s ≫ (α_ Bord.circle Bord.circle W).hom) ≫
      (α_ Bord.circle Bord.circle W).inv by simp, e]
  rcases hz.exists_front with ⟨A, a, z₁, ha, hz₁, rfl⟩ | ⟨B, b, z₁, hb, hz₁, rfl⟩
  · obtain ⟨f₁, hf₁, e₁⟩ := hf.exists_front ha
    rw [show ((((λ_ (𝟙_ (Bord 1))).inv ≫ ((genusState Bord.circle n ≫ Δ[Bord.circle] ≫
        Bord.circle ◁ f) ⊗ₘ t) ≫ (α_ Bord.circle Y Z).hom ≫
        Bord.circle ◁ (a ▷ Z ≫ (α_ Bord.circle A Z).hom ≫ Bord.circle ◁ z₁)) ≫
            (α_ Bord.circle Bord.circle W).inv)) ≫ μ[Bord.circle] ▷ W =
        (λ_ (𝟙_ (Bord 1))).inv ≫ ((genusState Bord.circle (n + 1) ≫ Δ[Bord.circle] ≫
            (𝟙 Bord.circle ⊗ₘ f₁) ≫ 𝟙 _) ⊗ₘ t) ≫
          ((α_ Bord.circle A Z).hom ≫ Bord.circle ◁ z₁) by
      calc _ = ((λ_ (𝟙_ (Bord 1))).inv ≫
            ((genusState Bord.circle n ≫ Δ[Bord.circle] ≫ Bord.circle ◁ (f ≫ a) ≫
                (α_ Bord.circle Bord.circle A).inv) ⊗ₘ t) ≫
              (α_ (Bord.circle ⊗ Bord.circle) A Z).hom ≫ (Bord.circle ⊗ Bord.circle) ◁ z₁) ≫
                  μ[Bord.circle] ▷ W := by
            simp [tensorHom_def']
        _ = (λ_ (𝟙_ (Bord 1))).inv ≫ ((genusState Bord.circle n ≫ Δ[Bord.circle] ≫
            Bord.circle ◁ (f ≫ a) ≫ (α_ Bord.circle Bord.circle A).inv ≫
            μ[Bord.circle] ▷ A) ⊗ₘ t) ≫ (α_ Bord.circle A Z).hom ≫ Bord.circle ◁ z₁ := by
            rw [front_whiskerRight]
            simp only [Category.assoc]
        _ = _ := by
            rw [e₁, MonoidalCategory.whiskerLeft_comp, Category.assoc,
              associator_inv_naturality_right_assoc, whisker_exchange, comul_comul_mul_assoc]
            simp [genusState]]
    exact .component (n + 1)
      (.node (.single (IsDiffeoHom.id Bord.circle)) hf₁ (IsDiffeoHom.id _)) ht
      ((IsDiffeoHom.associator_hom _ _ _).comp (hz₁.whiskerLeft _))
  · obtain ⟨Y₁, Z₁, m, f₁, t₁, z₂, hf₁, ht₁, hz₂, e₁⟩ := ht.exists_front hb
    rw [show (((λ_ (𝟙_ (Bord 1))).inv ≫ ((genusState Bord.circle n ≫ Δ[Bord.circle] ≫
        Bord.circle ◁ f) ⊗ₘ t) ≫ (α_ Bord.circle Y Z).hom ≫
        Bord.circle ◁ ((β_ Y Z).hom ≫ b ▷ Y ≫ (α_ Bord.circle B Y).hom ≫ Bord.circle ◁ z₁)) ≫
            (α_ Bord.circle Bord.circle W).inv) ≫ μ[Bord.circle] ▷ W =
        (λ_ (𝟙_ (Bord 1))).inv ≫ ((genusState Bord.circle (n + m) ≫ Δ[Bord.circle] ≫
            (𝟙 Bord.circle ⊗ₘ (Δ[Bord.circle] ≫ (f ⊗ₘ f₁) ≫ 𝟙 _)) ≫ 𝟙 _) ⊗ₘ t₁) ≫
          ((α_ Bord.circle (Y ⊗ Y₁) Z₁).hom ≫
            Bord.circle ◁ ((α_ Y Y₁ Z₁).hom ≫ Y ◁ z₂ ≫ (β_ Y B).hom ≫ z₁)) by
      calc _ = ((λ_ (𝟙_ (Bord 1))).inv ≫
            ((genusState Bord.circle n ≫ Δ[Bord.circle] ≫ Bord.circle ◁ f) ⊗ₘ (t ≫ b)) ≫
              (α_ Bord.circle Y (Bord.circle ⊗ B)).hom ≫ Bord.circle ◁
                ((β_ Y (Bord.circle ⊗ B)).hom ≫ (α_ Bord.circle B Y).hom ≫ Bord.circle ◁ z₁)) ≫
            (α_ Bord.circle Bord.circle W).inv ≫ μ[Bord.circle] ▷ W := by
            simp [tensorHom_def, ← BraidedCategory.braiding_naturality_right_assoc]
        _ = _ := by
            rw [e₁, merge_states]
            simp only [Category.comp_id, id_tensorHom, MonoidalCategory.whiskerLeft_comp]
            congr 3
            rw [← genusState_mul, ← tensorHom_comp_tensorHom, Category.assoc,
              ← tensorHom_comp_tensorHom, Category.assoc, ← id_tensorHom, ← id_tensorHom,
              tensorμ_natural_assoc, Category.assoc, id_tensorHom_id, id_tensorHom,
              whisker_exchange, comul_tensor_comul_mul_assoc]
            simp]
    exact .component (n + m) (.node (.single (IsDiffeoHom.id Bord.circle))
      (.node hf hf₁ (IsDiffeoHom.id _)) (IsDiffeoHom.id _)) ht₁
      ((IsDiffeoHom.associator_hom _ _ _).comp (((IsDiffeoHom.associator_hom _ _ _).comp
        ((hz₂.whiskerLeft _).comp ((IsDiffeoHom.braiding_hom _ _).comp hz₁))).whiskerLeft _))

omit [MonObj Bord.circle] [IsFrobeniusObj Bord.circle] [IsCommComonObj Bord.circle] in
/-- A split without circles at its end is the counit. -/
theorem IsSplit.eq_counit {f : Bord.circle ⟶ X} (hf : IsSplit f)
    (h : componentCount X.manifold.carrier = 0) :
    ∃ e : 𝟙_ (Bord 1) ⟶ X, IsDiffeoHom e ∧ f = ε[Bord.circle] ≫ e := by
  induction hf with
  | @single X d hd =>
    rw [← componentCount_eq_of_isDiffeoHom hd] at h
    exact absurd (componentCount_circle.symm.trans h) one_ne_zero
  | @close X d hd => exact ⟨d, hd, rfl⟩
  | @node Y Y' X g g' d hg hg' hd ih ih' =>
    rw [← componentCount_eq_of_isDiffeoHom hd, componentCount_tensor] at h
    obtain ⟨e, he, rfl⟩ := ih (by omega)
    obtain ⟨e', he', rfl⟩ := ih' (by omega)
    refine ⟨(λ_ (𝟙_ (Bord 1))).inv ≫ (e ⊗ₘ e') ≫ d,
      (IsDiffeoHom.leftUnitor_inv _).comp ((he.tensorHom he').comp hd), ?_⟩
    have hε : Δ[Bord.circle] ≫ (ε[Bord.circle] ⊗ₘ ε[Bord.circle]) =
        ε[Bord.circle] ≫ (λ_ (𝟙_ (Bord 1))).inv := by
      simp [tensorHom_def', unitors_inv_equal]
    rw [← tensorHom_comp_tensorHom, Category.assoc, reassoc_of% hε]

omit [IsFrobeniusObj Bord.circle] [IsCommComonObj Bord.circle] in
/-- A normal state without circles at its end is trivial or begins with a surface of some
genus. -/
theorem IsNormalState.closed {s : 𝟙_ (Bord 1) ⟶ X} (hs : IsNormalState s)
    (h : componentCount X.manifold.carrier = 0) :
    ∃ e : 𝟙_ (Bord 1) ⟶ X, IsDiffeoHom e ∧
      (s = e ∨ ∃ (n : ℕ) (ψ : 𝟙_ (Bord 1) ⟶ 𝟙_ (Bord 1)),
        s = genusState Bord.circle n ≫ ε[Bord.circle] ≫ ψ ≫ e) := by
  induction hs with
  | @unit X d hd => exact ⟨d, hd, .inl rfl⟩
  | @component Y Z X n f t d hf ht hd ih =>
    rw [← componentCount_eq_of_isDiffeoHom hd, componentCount_tensor] at h
    obtain ⟨e, he, rfl⟩ := hf.eq_counit (by omega)
    obtain ⟨e', he', -⟩ := ih (by omega)
    have := he'.isIso
    refine ⟨(λ_ (𝟙_ (Bord 1))).inv ≫ (e ⊗ₘ e') ≫ d,
      (IsDiffeoHom.leftUnitor_inv _).comp ((he.tensorHom he').comp hd),
      .inr ⟨n, t ≫ inv e', ?_⟩⟩
    obtain ⟨u, rfl⟩ : ∃ u, t = u ≫ e' := ⟨t ≫ inv e', by simp⟩
    have h1 : (λ_ (𝟙_ (Bord 1))).inv ≫ ((genusState Bord.circle n ≫ ε[Bord.circle]) ⊗ₘ u) =
        (genusState Bord.circle n ≫ ε[Bord.circle]) ≫ u ≫ (λ_ (𝟙_ (Bord 1))).inv := by
      rw [tensorHom_def]
      simp [unitors_inv_equal, unitors_equal]
    rw [← Category.assoc (genusState Bord.circle n), ← tensorHom_comp_tensorHom, Category.assoc,
      reassoc_of% h1]
    simp

end States

end TQFT

end Canon
