/-
A module category over pairs as a bimodule category over the two factors.
-/
import Canon.Other.Proofs.HigherCategory.TensorMorita.Bimodule
import Canon.Other.Proofs.Lemmas.Category.Monoidal.OppositeMap
import Canon.Other.Proofs.Category.RestrictedAction
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.IdentityComposition
import Canon.PrTensor.Presentation.Proofs.AdjointOne.Restrict.PairLinear
import Mathlib.CategoryTheory.Monoidal.Action.Opposites
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Module categories over pairs as bimodule categories

Let pairs in `C × D` act on `M` from the right and let `u : G ⥤ Cᴹᵒᵖ` be monoidal. Then `G` acts
from the left by `g ⊙ₗ m = m ⊙ᵣ (u g, 𝟙)` and `D` from the right by the pairs `(𝟙, d)`, and the
two actions commute by exchanging the pairs.

* `BraidedDualizability.AdjointOne.pairLeftAction`, `pairRightAction`: the two actions.
* `BraidedDualizability.AdjointOne.pairMiddle`: they commute.
* `BraidedDualizability.AdjointOne.pairBimodule`: the bimodule category.
-/

open CategoryTheory MonoidalCategory MonoidalOpposite
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod

namespace BraidedDualizability.AdjointOne

open Canon

universe w v₀ u₀

section Exchange

variable {W : Type*} [Category W] [MonoidalCategory W] {M : Type*} [Category M]
  [MonoidalRightAction W M]

/-- Exchanging two acting objects. -/
def actExchange (m : M) {P Q : W} (σ : P ⊗ Q ≅ Q ⊗ P) : (m ⊙ᵣ P) ⊙ᵣ Q ≅ (m ⊙ᵣ Q) ⊙ᵣ P where
  hom := (αᵣ m P Q).inv ≫ m ⊴ᵣ σ.hom ≫ (αᵣ m Q P).hom
  inv := (αᵣ m Q P).inv ≫ m ⊴ᵣ σ.inv ≫ (αᵣ m P Q).hom
  hom_inv_id := by simp
  inv_hom_id := by simp

/-- Exchanging two acting objects is natural in the object acted on. -/
theorem actExchange_naturality {m m' : M} (g : m ⟶ m') {P Q : W} (σ : P ⊗ Q ≅ Q ⊗ P) :
    (g ⊵ᵣ P) ⊵ᵣ Q ≫ (actExchange m' σ).hom = (actExchange m σ).hom ≫ (g ⊵ᵣ Q) ⊵ᵣ P := by
  have h₁ : (g ⊵ᵣ P) ⊵ᵣ Q ≫ (αᵣ m' P Q).inv = (αᵣ m P Q).inv ≫ g ⊵ᵣ (P ⊗ Q) := by simp
  have h₂ : g ⊵ᵣ (Q ⊗ P) ≫ (αᵣ m' Q P).hom = (αᵣ m Q P).hom ≫ (g ⊵ᵣ Q) ⊵ᵣ P := by simp
  simp only [actExchange, Category.assoc]
  rw [reassoc_of% h₁, ← MonoidalRightAction.action_exchange_assoc, h₂]

/-- Exchanging is natural in the first acting object. -/
theorem actExchange_naturality_fst (m : M) {P P' Q : W} (f : P ⟶ P') {σ : P ⊗ Q ≅ Q ⊗ P}
    {σ' : P' ⊗ Q ≅ Q ⊗ P'} (h : f ▷ Q ≫ σ'.hom = σ.hom ≫ Q ◁ f) :
    (m ⊴ᵣ f) ⊵ᵣ Q ≫ (actExchange m σ').hom = (actExchange m σ).hom ≫ (m ⊙ᵣ Q) ⊴ᵣ f := by
  have h₁ : (m ⊴ᵣ f) ⊵ᵣ Q = (αᵣ m P Q).inv ≫ m ⊴ᵣ (f ▷ Q) ≫ (αᵣ m P' Q).hom := by simp
  simp only [actExchange, Category.assoc, h₁, Iso.hom_inv_id_assoc]
  rw [← MonoidalRightAction.actionHomRight_comp_assoc, h]
  simp

/-- Exchanging is natural in the second acting object. -/
theorem actExchange_naturality_snd (m : M) {P Q Q' : W} (g : Q ⟶ Q') {σ : P ⊗ Q ≅ Q ⊗ P}
    {σ' : P ⊗ Q' ≅ Q' ⊗ P} (h : P ◁ g ≫ σ'.hom = σ.hom ≫ g ▷ P) :
    (m ⊙ᵣ P) ⊴ᵣ g ≫ (actExchange m σ').hom = (actExchange m σ).hom ≫ (m ⊴ᵣ g) ⊵ᵣ P := by
  have h₁ : (m ⊴ᵣ g) ⊵ᵣ P = (αᵣ m Q P).inv ≫ m ⊴ᵣ (g ▷ P) ≫ (αᵣ m Q' P).hom := by simp
  simp only [actExchange, Category.assoc, h₁, MonoidalRightAction.action_actionHomRight,
    Iso.hom_inv_id_assoc]
  rw [← MonoidalRightAction.actionHomRight_comp_assoc, h]
  simp

/-- Reassociating three acting objects. -/
@[reassoc]
theorem actionAssoc_hom_inv (m : M) (P Q R : W) :
    (αᵣ m P Q).hom ⊵ᵣ R ≫ (αᵣ (m ⊙ᵣ P) Q R).inv ≫ (αᵣ m P (Q ⊗ R)).inv =
      (αᵣ m (P ⊗ Q) R).inv ≫ m ⊴ᵣ (α_ P Q R).hom := by
  rw [← cancel_epi (αᵣ m (P ⊗ Q) R).hom, Iso.hom_inv_id_assoc,
    ← MonoidalRightAction.actionHom_associator_assoc]
  simp

/-- Reassociating three acting objects the other way. -/
@[reassoc]
theorem actionAssoc_inv_hom (m : M) (P Q R : W) :
    (αᵣ m P (Q ⊗ R)).hom ≫ (αᵣ (m ⊙ᵣ P) Q R).hom ≫ (αᵣ m P Q).inv ⊵ᵣ R =
      m ⊴ᵣ (α_ P Q R).inv ≫ (αᵣ m (P ⊗ Q) R).hom := by
  rw [← cancel_epi (m ⊴ᵣ (α_ P Q R).hom), MonoidalRightAction.actionHom_associator_assoc]
  simp

/-- Exchanging with a tensor product in the first place. -/
theorem actExchange_tensor_fst (m : M) {P P' Q : W} (σ : P ⊗ Q ≅ Q ⊗ P)
    (σ' : P' ⊗ Q ≅ Q ⊗ P') {τ : (P' ⊗ P) ⊗ Q ≅ Q ⊗ P' ⊗ P}
    (h : τ.hom = (α_ P' P Q).hom ≫ P' ◁ σ.hom ≫ (α_ P' Q P).inv ≫ σ'.hom ▷ P ≫
      (α_ Q P' P).hom) :
    (actExchange m τ).hom ≫ (αᵣ (m ⊙ᵣ Q) P' P).hom =
      (αᵣ m P' P).hom ⊵ᵣ Q ≫ (actExchange (m ⊙ᵣ P') σ).hom ≫
        (actExchange m σ').hom ⊵ᵣ P := by
  simp only [actExchange, h, MonoidalRightAction.actionHomRight_comp,
    MonoidalRightAction.comp_actionHomLeft, Category.assoc,
    MonoidalRightAction.action_actionHomRight]
  rw [actionAssoc_hom_inv_assoc, actionAssoc_inv_hom_assoc]
  simp

/-- Exchanging with a tensor product in the second place. -/
theorem actExchange_tensor_snd (m : M) {P Q Q' : W} (σ : P ⊗ Q ≅ Q ⊗ P)
    (σ' : P ⊗ Q' ≅ Q' ⊗ P) {τ : P ⊗ Q ⊗ Q' ≅ (Q ⊗ Q') ⊗ P}
    (h : τ.hom = (α_ P Q Q').inv ≫ σ.hom ▷ Q' ≫ (α_ Q P Q').hom ≫ Q ◁ σ'.hom ≫
      (α_ Q Q' P).inv) :
    (actExchange m τ).hom ≫ (αᵣ m Q Q').hom ⊵ᵣ P =
      (αᵣ (m ⊙ᵣ P) Q Q').hom ≫ (actExchange m σ).hom ⊵ᵣ Q' ≫
        (actExchange (m ⊙ᵣ Q) σ').hom := by
  simp only [actExchange, h, MonoidalRightAction.actionHomRight_comp,
    MonoidalRightAction.comp_actionHomLeft, Category.assoc,
    MonoidalRightAction.action_actionHomRight]
  have e : m ⊴ᵣ (α_ Q Q' P).inv ≫ (αᵣ m (Q ⊗ Q') P).hom ≫ (αᵣ m Q Q').hom ⊵ᵣ P =
      (αᵣ m Q (Q' ⊗ P)).hom ≫ (αᵣ (m ⊙ᵣ Q) Q' P).hom := by
    rw [← MonoidalRightAction.actionHom_associator,
      ← MonoidalRightAction.actionHomRight_comp_assoc, Iso.inv_hom_id,
      MonoidalRightAction.actionHomRight_id, Category.id_comp]
  rw [← cancel_epi (αᵣ m P (Q ⊗ Q')).hom, actionAssoc_inv_hom_assoc, actionAssoc_hom_inv_assoc, e]
  simp

/-- The pentagon of exchanging with a product in the first place. -/
theorem actExchange_pentagon_fst (m : M) {P P' R Q : W} {σ : P ⊗ Q ≅ Q ⊗ P}
    {σ' : P' ⊗ Q ≅ Q ⊗ P'} {ρ : R ⊗ Q ≅ Q ⊗ R} (a : R ⟶ P' ⊗ P)
    (h : a ▷ Q ≫ (α_ P' P Q).hom ≫ P' ◁ σ.hom ≫ (α_ P' Q P).inv ≫ σ'.hom ▷ P ≫
      (α_ Q P' P).hom = ρ.hom ≫ Q ◁ a) :
    (actExchange m ρ).hom ≫ (m ⊙ᵣ Q) ⊴ᵣ a ≫ (αᵣ (m ⊙ᵣ Q) P' P).hom =
      (m ⊴ᵣ a ≫ (αᵣ m P' P).hom) ⊵ᵣ Q ≫ (actExchange (m ⊙ᵣ P') σ).hom ≫
        (actExchange m σ').hom ⊵ᵣ P := by
  let τ : (P' ⊗ P) ⊗ Q ≅ Q ⊗ P' ⊗ P :=
    α_ P' P Q ≪≫ whiskerLeftIso P' σ ≪≫ (α_ P' Q P).symm ≪≫ whiskerRightIso σ' P ≪≫ α_ Q P' P
  rw [MonoidalRightAction.comp_actionHomLeft, Category.assoc,
    ← actExchange_tensor_fst m σ σ' (τ := τ) (by simp [τ]),
    ← reassoc_of% actExchange_naturality_fst m a (σ := ρ) (σ' := τ) (by simpa [τ] using h)]

/-- The pentagon of exchanging with a product in the second place. -/
theorem actExchange_pentagon_snd (m : M) {P Q Q' R : W} {σ : P ⊗ Q ≅ Q ⊗ P}
    {σ' : P ⊗ Q' ≅ Q' ⊗ P} {ρ : P ⊗ R ≅ R ⊗ P} (b : R ⟶ Q ⊗ Q')
    (h : P ◁ b ≫ (α_ P Q Q').inv ≫ σ.hom ▷ Q' ≫ (α_ Q P Q').hom ≫ Q ◁ σ'.hom ≫
      (α_ Q Q' P).inv = ρ.hom ≫ b ▷ P) :
    (actExchange m ρ).hom ≫ (m ⊴ᵣ b ≫ (αᵣ m Q Q').hom) ⊵ᵣ P =
      ((m ⊙ᵣ P) ⊴ᵣ b ≫ (αᵣ (m ⊙ᵣ P) Q Q').hom) ≫ (actExchange m σ).hom ⊵ᵣ Q' ≫
        (actExchange (m ⊙ᵣ Q) σ').hom := by
  let τ : P ⊗ Q ⊗ Q' ≅ (Q ⊗ Q') ⊗ P :=
    (α_ P Q Q').symm ≪≫ whiskerRightIso σ Q' ≪≫ α_ Q P Q' ≪≫ whiskerLeftIso Q σ' ≪≫
      (α_ Q Q' P).symm
  rw [MonoidalRightAction.comp_actionHomLeft, Category.assoc,
    ← actExchange_tensor_snd m σ σ' (τ := τ) (by simp [τ]),
    ← reassoc_of% actExchange_naturality_snd m b (σ := ρ) (σ' := τ) (by simpa [τ] using h)]

/-- The triangle of exchanging with the unit in the first place. -/
theorem actExchange_triangle_fst (m : M) {R Q : W} {σ : R ⊗ Q ≅ Q ⊗ R} (a : R ⟶ 𝟙_ W)
    (h : σ.hom ≫ Q ◁ a ≫ (ρ_ Q).hom = a ▷ Q ≫ (λ_ Q).hom) :
    (actExchange m σ).hom ≫ (m ⊙ᵣ Q) ⊴ᵣ a ≫ (ρᵣ (m ⊙ᵣ Q)).hom =
      (m ⊴ᵣ a ≫ (ρᵣ m).hom) ⊵ᵣ Q := by
  have h' := congrArg (m ⊴ᵣ ·) h
  simp only [MonoidalRightAction.actionHomRight_comp,
    MonoidalRightAction.actionHom_rightUnitor, MonoidalRightAction.actionHom_leftUnitor] at h'
  simp only [actExchange, MonoidalRightAction.comp_actionHomLeft,
    MonoidalRightAction.action_actionHomRight, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← cancel_epi (αᵣ m R Q).hom, Iso.hom_inv_id_assoc]
  simpa [MonoidalRightAction.actionHomRight_whiskerRight] using h'

/-- The triangle of exchanging with the unit in the second place. -/
theorem actExchange_triangle_snd (m : M) {P R : W} {σ : P ⊗ R ≅ R ⊗ P} (b : R ⟶ 𝟙_ W)
    (h : σ.hom ≫ b ▷ P ≫ (λ_ P).hom = P ◁ b ≫ (ρ_ P).hom) :
    (actExchange m σ).hom ≫ (m ⊴ᵣ b ≫ (ρᵣ m).hom) ⊵ᵣ P =
      (m ⊙ᵣ P) ⊴ᵣ b ≫ (ρᵣ (m ⊙ᵣ P)).hom := by
  have h' := congrArg (m ⊴ᵣ ·) h
  simp only [MonoidalRightAction.actionHomRight_comp,
    MonoidalRightAction.actionHom_rightUnitor, MonoidalRightAction.actionHom_leftUnitor] at h'
  simp only [actExchange, MonoidalRightAction.comp_actionHomLeft,
    MonoidalRightAction.action_actionHomRight, Category.assoc]
  rw [← cancel_epi (αᵣ m P R).hom, Iso.hom_inv_id_assoc]
  simpa [MonoidalRightAction.actionHomRight_whiskerRight] using h'

end Exchange

section Swap

variable {C : Type*} [Category C] [MonoidalCategory C] {D : Type*} [Category D]
  [MonoidalCategory D]

/-- Exchanging pairs is natural in the first factor. -/
theorem pairSwap_inv_naturality_fst {c c' : C} (f : c ⟶ c') (d : D) :
    ((f ×ₘ 𝟙 (𝟙_ D)) : (c, 𝟙_ D) ⟶ (c', 𝟙_ D)) ▷ (𝟙_ C, d) ≫ (pairSwap c' d).inv =
      (pairSwap c d).inv ≫
        ((𝟙_ C, d) : C × D) ◁ ((f ×ₘ 𝟙 (𝟙_ D)) : (c, 𝟙_ D) ⟶ (c', 𝟙_ D)) := by
  ext <;> simp [pairSwap, Iso.prod]

/-- Exchanging pairs is natural in the second factor. -/
theorem pairSwap_inv_naturality_snd (c : C) {d d' : D} (g : d ⟶ d') :
    ((c, 𝟙_ D) : C × D) ◁ ((𝟙 (𝟙_ C) ×ₘ g) : (𝟙_ C, d) ⟶ (𝟙_ C, d')) ≫ (pairSwap c d').inv =
      (pairSwap c d).inv ≫
        ((𝟙 (𝟙_ C) ×ₘ g) : (𝟙_ C, d) ⟶ (𝟙_ C, d')) ▷ ((c, 𝟙_ D) : C × D) := by
  ext <;> simp [pairSwap, Iso.prod]

/-- Exchanging with a product of first factors. -/
theorem pairSwap_inv_tensor_fst {x c c' : C} (f : x ⟶ c' ⊗ c) (d : D) :
    letI P : C × D := (c, 𝟙_ D)
    letI P' : C × D := (c', 𝟙_ D)
    letI Q : C × D := (𝟙_ C, d)
    letI a : ((x, 𝟙_ D) : C × D) ⟶ P' ⊗ P := f ×ₘ (λ_ (𝟙_ D)).inv
    a ▷ Q ≫ (α_ P' P Q).hom ≫ P' ◁ (pairSwap c d).inv ≫ (α_ P' Q P).inv ≫
      (pairSwap c' d).inv ▷ P ≫ (α_ Q P' P).hom = (pairSwap x d).inv ≫ Q ◁ a := by
  ext <;> dsimp [pairSwap, Iso.prod] <;> monoidal

/-- Exchanging with a product of second factors. -/
theorem pairSwap_inv_tensor_snd {x d d' : D} (g : x ⟶ d ⊗ d') (c : C) :
    letI P : C × D := (c, 𝟙_ D)
    letI Q : C × D := (𝟙_ C, d)
    letI Q' : C × D := (𝟙_ C, d')
    letI b : ((𝟙_ C, x) : C × D) ⟶ Q ⊗ Q' := (λ_ (𝟙_ C)).inv ×ₘ g
    P ◁ b ≫ (α_ P Q Q').inv ≫ (pairSwap c d).inv ▷ Q' ≫ (α_ Q P Q').hom ≫
      Q ◁ (pairSwap c d').inv ≫ (α_ Q Q' P).inv = (pairSwap c x).inv ≫ b ▷ P := by
  ext <;> dsimp [pairSwap, Iso.prod] <;> monoidal

/-- Exchanging with the unit of the first factor. -/
theorem pairSwap_inv_unit_fst {x : C} (f : x ⟶ 𝟙_ C) (d : D) :
    letI Q : C × D := (𝟙_ C, d)
    letI a : ((x, 𝟙_ D) : C × D) ⟶ 𝟙_ (C × D) := f ×ₘ 𝟙 (𝟙_ D)
    (pairSwap x d).inv ≫ Q ◁ a ≫ (ρ_ Q).hom = a ▷ Q ≫ (λ_ Q).hom := by
  ext <;> dsimp [pairSwap, Iso.prod] <;> monoidal

/-- Exchanging with the unit of the second factor. -/
theorem pairSwap_inv_unit_snd {x : D} (g : x ⟶ 𝟙_ D) (c : C) :
    letI P : C × D := (c, 𝟙_ D)
    letI b : ((𝟙_ C, x) : C × D) ⟶ 𝟙_ (C × D) := 𝟙 (𝟙_ C) ×ₘ g
    (pairSwap c x).inv ≫ b ▷ P ≫ (λ_ P).hom = P ◁ b ≫ (ρ_ P).hom := by
  ext <;> dsimp [pairSwap, Iso.prod] <;> monoidal

end Swap

section Pairs

variable {C : Type*} [Category C] [MonoidalCategory C] {D : Type*} [Category D]
  [MonoidalCategory D] {G : Type*} [Category G] [MonoidalCategory G]
  (u : G ⥤ Cᴹᵒᵖ) [u.Monoidal] (M : Type*) [Category M] [MonoidalRightAction (C × D) M]

attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction

/-- The left action `g ⊙ₗ m = m ⊙ᵣ (u g, 𝟙)`. -/
@[instance_reducible]
def pairLeftAction : MonoidalLeftAction G M :=
  restrictLeftAction (u ⋙ mopMap (inclLeft C D) : G ⥤ (C × D)ᴹᵒᵖ) M

/-- The right action `m ⊙ᵣ d = m ⊙ᵣ (𝟙, d)`. -/
@[instance_reducible]
def pairRightAction : MonoidalRightAction D M :=
  restrictRightAction (inclRight C D) M

variable {M}

/-- The two actions commute by exchanging the pairs. -/
def pairMiddle (g : G) (m : M) (d : D) :
    letI := pairLeftAction (D := D) u M
    letI := pairRightAction (C := C) (D := D) M
    (g ⊙ₗ m) ⊙ᵣ d ≅ g ⊙ₗ (m ⊙ᵣ d) :=
  actExchange m (pairSwap (u.obj g).unmop d).symm

variable (k : Type w) [CommRing k] [Preadditive C] [Linear k C] [Preadditive D] [Linear k D]
  [Preadditive G] [Linear k G] [Preadditive M] [Linear k M]

omit [Preadditive C] [Linear k C] [Preadditive D] [Linear k D] in
/-- The inverse comparisons of the inclusions of the factors. -/
theorem incl_δ (x y : C) (z t : D) :
    δ (inclLeft C D) x y = 𝟙 (x ⊗ y) ×ₘ (λ_ (𝟙_ D)).inv ∧
      δ (inclRight C D) z t = (λ_ (𝟙_ C)).inv ×ₘ 𝟙 (z ⊗ t) := by
  obtain ⟨h₁, h₂⟩ := incl_μ x y z t
  constructor
  · refine (cancel_mono (μ (inclLeft C D) x y)).1 ((Functor.Monoidal.δ_μ _ x y).trans ?_)
    erw [h₁]
    exact Prod.ext (Category.id_comp _).symm (Iso.inv_hom_id (λ_ (𝟙_ D))).symm
  · refine (cancel_mono (μ (inclRight C D) z t)).1 ((Functor.Monoidal.δ_μ _ z t).trans ?_)
    erw [h₂]
    exact Prod.ext (Iso.inv_hom_id (λ_ (𝟙_ C))).symm (Category.id_comp _).symm

omit [Preadditive C] [Linear k C] [Preadditive D] [Linear k D] in
/-- The inverse unit comparisons of the inclusions of the factors. -/
theorem incl_η :
    η (inclLeft C D) = 𝟙 (𝟙_ (C × D)) ∧ η (inclRight C D) = 𝟙 (𝟙_ (C × D)) := by
  obtain ⟨h₁, h₂⟩ := incl_ε (C := C) (D := D)
  constructor
  · refine (cancel_mono (ε (inclLeft C D))).1 ((Functor.Monoidal.η_ε _).trans ?_)
    erw [h₁]
    exact Prod.ext (Category.id_comp _).symm (Category.id_comp _).symm
  · refine (cancel_mono (ε (inclRight C D))).1 ((Functor.Monoidal.η_ε _).trans ?_)
    erw [h₂]
    exact Prod.ext (Category.id_comp _).symm (Category.id_comp _).symm

/-- The bimodule category of a module category over pairs. -/
@[instance_reducible]
def pairBimodule (hM : ∀ w : C × D, IsRightExactLinear k (MonoidalRightAction.actionRight M w))
    (h₁ : ∀ m : M, IsRightExactLinear k
      (u ⋙ unmopFunctor C ⋙ inclLeft C D ⋙ MonoidalRightAction.actionLeft (C × D) m))
    (h₂ : ∀ m : M, IsRightExactLinear k
      (inclRight C D ⋙ MonoidalRightAction.actionLeft (C × D) m)) :
    letI := pairLeftAction (D := D) u M
    letI := pairRightAction (C := C) (D := D) M
    BimoduleCategory k G D M :=
  letI := pairLeftAction (D := D) u M
  letI := pairRightAction (C := C) (D := D) M
  { left_actionLeft := fun g ↦ hM _
    left_actionRight := h₁
    right_actionRight := fun d ↦ hM _
    right_actionLeft := h₂
    middle := pairMiddle u
    middle_naturality_left := fun {g g'} f m d ↦
      actExchange_naturality_fst m ((inclLeft C D).map (u.map f).unmop)
        (pairSwap_inv_naturality_fst (u.map f).unmop d)
    middle_naturality := fun g {m m'} f d ↦ actExchange_naturality f _
    middle_naturality_right := fun g m {d d'} f ↦
      actExchange_naturality_snd m ((inclRight C D).map f)
        (pairSwap_inv_naturality_snd (u.obj g).unmop f)
    pentagon_left := fun g g' m d ↦
      actExchange_pentagon_fst m (δ (u ⋙ mopMap (inclLeft C D)) g g').unmop (by
        have e : (δ (u ⋙ mopMap (inclLeft C D)) g g').unmop =
            (inclLeft C D).map (δ u g g').unmop ≫
              δ (inclLeft C D) (u.obj g').unmop (u.obj g).unmop := rfl
        rw [(incl_δ (C := C) (D := D) _ _ (𝟙_ D) (𝟙_ D)).1] at e
        have e' : (δ (u ⋙ mopMap (inclLeft C D)) g g').unmop =
            ((δ u g g').unmop ×ₘ (λ_ (𝟙_ D)).inv) := e.trans (by
          ext
          · exact Category.comp_id _
          · exact Category.id_comp _)
        rw [e']
        exact pairSwap_inv_tensor_fst (δ u g g').unmop d)
    pentagon_right := fun g m d d' ↦
      actExchange_pentagon_snd m (δ (inclRight C D) d d') (by
        rw [(incl_δ (C := C) (D := D) (𝟙_ C) (𝟙_ C) d d').2]
        exact pairSwap_inv_tensor_snd (𝟙 (d ⊗ d')) (u.obj g).unmop)
    triangle_left := fun m d ↦
      actExchange_triangle_fst m (η (u ⋙ mopMap (inclLeft C D))).unmop (by
        have e : (η (u ⋙ mopMap (inclLeft C D))).unmop =
            (inclLeft C D).map (η u).unmop ≫ η (inclLeft C D) := rfl
        rw [(incl_η (C := C) (D := D)).1] at e
        have e' : (η (u ⋙ mopMap (inclLeft C D))).unmop = ((η u).unmop ×ₘ 𝟙 (𝟙_ D)) :=
          e.trans (Category.comp_id _)
        rw [e']
        exact pairSwap_inv_unit_fst (η u).unmop d)
    triangle_right := fun g m ↦
      actExchange_triangle_snd m (η (inclRight C D)) (by
        rw [(incl_η (C := C) (D := D)).2]
        exact pairSwap_inv_unit_snd (𝟙 (𝟙_ D)) (u.obj g).unmop) }

end Pairs

end BraidedDualizability.AdjointOne
