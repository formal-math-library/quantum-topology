import Canon.Other.Proofs.Lemmas.TQFT.Extended.CurveShapeIso
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Generator.CuspFlip
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Twists of elbows

With one sign of points an elbow and the elbow with its two points exchanged are related by a
sweep, and the relation between these sweeps and the death of a circle follows from the Morse
relations.

## Main results

* `MooreBordism.exists_iso_of_ends`: bordisms of arcs between two ends are isomorphic by sweeps.
* `Bord2.cap_twist`: the death of a circle does not see which elbow was twisted.
-/

open Set CategoryTheory Bicategory

noncomputable section

namespace Canon

universe u

variable {ε : Type u} [InvolutiveNeg ε] {X Y : BordismPoints ε}

/-- Two bordisms of arcs with the same two ends are isomorphic by sweeps. -/
theorem MooreBordism.exists_iso_of_ends {M N : X ⟶ Y} (hM : MooreBordism.IsArcs M)
    (hN : MooreBordism.IsArcs N) {z₀ z₁ : BordismAmbient ⊕ BordismAmbient}
    (hall : ∀ z, MooreBordism.IsEnd M z → z = z₀ ∨ z = z₁) :
    ∃ e : M ≅ N, TwoCell.IsSweep e.hom := by
  have : IsEmpty (MooreBordism.circles M) :=
    isEmpty_coe_sort.2 (MooreBordism.isArcs_iff_circles_eq_empty.1 hM)
  have : IsEmpty (MooreBordism.circles N) :=
    isEmpty_coe_sort.2 (MooreBordism.isArcs_iff_circles_eq_empty.1 hN)
  have key : ∀ z z', MooreBordism.Linked M z z' → MooreBordism.Linked N z z' := by
    intro z z' h
    obtain ⟨δ, hδ, k, -⟩ := id h
    obtain ⟨δ', hδ', k', -⟩ := h.symm
    have hz := hall z (k.isEnd hδ).2.1
    have hz' := hall z' (k'.isEnd hδ').2.1
    obtain ⟨w, hw⟩ := MooreBordism.exists_linked N (z := z) (k.isEnd hδ).2.1
    obtain ⟨δ'', hδ'', k'', -⟩ := hw.symm
    suffices w = z' from this ▸ hw
    rcases hall w (k''.isEnd hδ'').2.1 with rfl | rfl <;> rcases hz with rfl | rfl <;>
      rcases hz' with rfl | rfl <;>
      first
      | rfl
      | exact absurd rfl hw.ne
      | exact absurd rfl h.ne
  obtain ⟨φ, hφ⟩ := MooreBordism.exists_diffeo_of_shape (M := M) (N := N) key
    (Equiv.equivOfIsEmpty _ _) fun C ↦ isEmptyElim C
  have hs := TwoCell.isSweep_ofDiffeo (K := M) (K' := N) φ hφ
  obtain ⟨e, he, -⟩ := TwoCell.exists_inv_of_isSweep _ (h := hs)
  exact ⟨e, he ▸ hs⟩

namespace Bord2

universe w v v'

/-- If a saddle cancels with a cap on either elbow and moves past the map `b`, the cap does not see
which elbow `b` twisted. -/
theorem cap_twist {B : Type v'} [Bicategory.{w, v} B] {P U : B} {e : P ⟶ U} {c : U ⟶ P}
    {b : P ⟶ P} (s : 𝟙 P ⟶ e ≫ c) (k : c ≫ e ⟶ 𝟙 U) (u : b ≫ e ⟶ e) (w : c ≫ b ⟶ c)
    (h₁ : (ρ_ c).inv ≫ c ◁ s ⊗≫ k ▷ c ≫ (λ_ c).hom = 𝟙 c)
    (h₂ : (λ_ e).inv ≫ s ▷ e ⊗≫ e ◁ k ≫ (ρ_ e).hom = 𝟙 e)
    (h₃ : (ρ_ b).inv ≫ b ◁ s ⊗≫ u ▷ c = (λ_ b).inv ≫ s ▷ b ⊗≫ e ◁ w) :
    c ◁ u ≫ k = (α_ c b e).inv ≫ w ▷ e ≫ k := by
  calc c ◁ u ≫ k = 𝟙 _ ⊗≫ c ◁ b ◁ ((λ_ e).inv ≫ s ▷ e ⊗≫ e ◁ k ≫ (ρ_ e).hom) ⊗≫
        (c ◁ u ≫ k) := by rw [h₂]; bicategory
    _ = 𝟙 _ ⊗≫ c ◁ (b ◁ s) ▷ e ⊗≫ ((c ≫ b ≫ e) ◁ k ≫ (c ◁ u ≫ k) ▷ 𝟙 U) ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ c ◁ (b ◁ s) ▷ e ⊗≫ ((c ◁ u ≫ k) ▷ (c ≫ e) ≫ 𝟙 U ◁ k) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ c ◁ ((ρ_ b).inv ≫ b ◁ s ⊗≫ u ▷ c) ▷ e ⊗≫ k ▷ c ▷ e ⊗≫ k := by
      bicategory
    _ = 𝟙 _ ⊗≫ c ◁ ((λ_ b).inv ≫ s ▷ b ⊗≫ e ◁ w) ▷ e ⊗≫ k ▷ c ▷ e ⊗≫ k := by rw [h₃]
    _ = 𝟙 _ ⊗≫ c ◁ s ▷ b ▷ e ⊗≫ ((c ≫ e) ◁ w ≫ k ▷ c) ▷ e ⊗≫ k := by bicategory
    _ = 𝟙 _ ⊗≫ c ◁ s ▷ b ▷ e ⊗≫ (k ▷ (c ≫ b) ≫ 𝟙 U ◁ w) ▷ e ⊗≫ k := by
      rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ ((ρ_ c).inv ≫ c ◁ s ⊗≫ k ▷ c ≫ (λ_ c).hom) ▷ b ▷ e ⊗≫ w ▷ e ≫ k := by
      bicategory
    _ = (α_ c b e).inv ≫ w ▷ e ≫ k := by rw [h₁]; bicategory

open SymmetricMonoidalBicategoryData

/-- A pair which is its own turn moves past the braiding, up to sweeps. -/
theorem IsTurn.isConj_past {A : BordismPoints ε}
    {f : tensorObj A A ⟶ SymmetricMonoidalBicategoryData.unit}
    {g : SymmetricMonoidalBicategoryData.unit ⟶ tensorObj A A}
    {p : CellPair (f ≫ g) (𝟙 (tensorObj A A))} (h : IsTurn p p) :
    TwoCell.IsConj (braiding A A ◁ p.inv) (p.inv ▷ braiding A A) :=
  (h.2.whiskerLeft _).trans ((TwoCell.isConj_assoc' _ _ _).symm.trans
    ((TwoCell.isConj_whiskerLeft_of_isSweep _ (syllepsis A A).inv).trans
      (TwoCell.isConj_id_whiskerLeft _)))

/-- The first cell of a pair which is its own turn moves past the braiding, up to sweeps. -/
theorem IsTurn.isConj_past_hom {A : BordismPoints ε}
    {f : tensorObj A A ⟶ SymmetricMonoidalBicategoryData.unit}
    {g : SymmetricMonoidalBicategoryData.unit ⟶ tensorObj A A}
    {p : CellPair (f ≫ g) (𝟙 (tensorObj A A))} (h : IsTurn p p) :
    TwoCell.IsConj (braiding A A ◁ p.hom) (p.hom ▷ braiding A A) :=
  (h.1.whiskerLeft _).trans ((TwoCell.isConj_assoc' _ _ _).symm.trans
    ((TwoCell.isConj_whiskerLeft_of_isSweep _ (syllepsis A A).inv).trans
      (TwoCell.isConj_id_whiskerLeft _)))

end Bord2

end Canon
