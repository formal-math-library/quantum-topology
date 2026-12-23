import Canon.Other.Proofs.Lemmas.TQFT.Extended.Generator.SweepStructure

/-!
# 2-morphisms conjugate by sweeps

Two 2-morphisms are conjugate if sweeps at their ends exchange them. This is an equivalence
relation kept by whiskering and disjoint union, and conjugate 2-morphisms have the same pastings
with sweeps between bordisms of arcs.

## Main definitions

* `TwoCell.IsConj η θ`: conjugacy by sweeps.

## Main results

* `TwoCell.IsConj.eq_of_isArcs`.
-/

open CategoryTheory Bicategory

noncomputable section

namespace Canon

universe u

variable {ε : Type u} [InvolutiveNeg ε] {X X' Y Y' Z : BordismPoints ε}

namespace TwoCell

variable {K L K' L' K'' L'' : X ⟶ Y}

/-- Two 2-morphisms are exchanged by sweeps at their ends. -/
def IsConj (η : K ⟶ L) (θ : K' ⟶ L') : Prop :=
  ∃ (σ : K ⟶ K') (τ : L ⟶ L'), IsSweep σ ∧ IsSweep τ ∧ η ≫ τ = σ ≫ θ

variable {η : K ⟶ L} {θ : K' ⟶ L'} {ζ : K'' ⟶ L''}

theorem IsConj.refl (η : K ⟶ L) : IsConj η η :=
  ⟨𝟙 K, 𝟙 L, isSweep_id K, isSweep_id L, by simp⟩

theorem IsConj.symm (h : IsConj η θ) : IsConj θ η := by
  obtain ⟨σ, τ, hσ, hτ, he⟩ := h
  obtain ⟨e, rfl, he'⟩ := exists_inv_of_isSweep σ (h := hσ)
  obtain ⟨f, rfl, hf'⟩ := exists_inv_of_isSweep τ (h := hτ)
  exact ⟨e.inv, f.inv, he', hf', by rw [Iso.eq_inv_comp, ← Category.assoc, ← he]; simp⟩

theorem IsConj.trans (h : IsConj η θ) (h' : IsConj θ ζ) : IsConj η ζ := by
  obtain ⟨σ, τ, _, _, he⟩ := h
  obtain ⟨σ', τ', _, _, he'⟩ := h'
  exact ⟨σ ≫ σ', τ ≫ τ', isSweep_comp σ σ', isSweep_comp τ τ',
    by rw [reassoc_of% he, he', Category.assoc]⟩

/-- Sweeps on either side do not matter. -/
theorem isConj_sweep_comp (σ : K ⟶ K') (θ : K' ⟶ L') (τ : L' ⟶ L) [IsSweep σ] [IsSweep τ] :
    IsConj (σ ≫ θ ≫ τ) θ := by
  obtain ⟨e, rfl, he⟩ := exists_inv_of_isSweep τ
  exact ⟨σ, e.inv, inferInstance, he, by simp⟩

/-- A sweep before does not matter. -/
theorem isConj_comp_left (σ : K ⟶ K') (θ : K' ⟶ L') [IsSweep σ] : IsConj (σ ≫ θ) θ :=
  ⟨σ, 𝟙 L', inferInstance, isSweep_id L', Category.comp_id _⟩

/-- A sweep after does not matter. -/
theorem isConj_comp_right (θ : K' ⟶ L') (τ : L' ⟶ L) [IsSweep τ] : IsConj (θ ≫ τ) θ := by
  obtain ⟨e, rfl, he⟩ := exists_inv_of_isSweep τ
  exact ⟨𝟙 K', e.inv, isSweep_id K', he, by simp⟩

theorem IsConj.whiskerLeft (h : IsConj η θ) (k : Z ⟶ X) : IsConj (k ◁ η) (k ◁ θ) := by
  obtain ⟨σ, τ, _, _, he⟩ := h
  exact ⟨k ◁ σ, k ◁ τ, isSweep_whiskerLeft k σ, isSweep_whiskerLeft k τ,
    by rw [← whiskerLeft_comp, he, whiskerLeft_comp]⟩

theorem IsConj.whiskerRight (h : IsConj η θ) (k : Y ⟶ Z) : IsConj (η ▷ k) (θ ▷ k) := by
  obtain ⟨σ, τ, _, _, he⟩ := h
  exact ⟨σ ▷ k, τ ▷ k, isSweep_whiskerRight σ k, isSweep_whiskerRight τ k,
    by rw [← comp_whiskerRight, he, comp_whiskerRight]⟩

theorem IsConj.sumHom₂ {M N M' N' : X' ⟶ Y'} {μ : M ⟶ N} {ν : M' ⟶ N'} (h : IsConj η θ)
    (h' : IsConj μ ν) : IsConj (BordismPoints.sumHom₂ η μ) (BordismPoints.sumHom₂ θ ν) := by
  obtain ⟨σ, τ, _, _, he⟩ := h
  obtain ⟨σ', τ', _, _, he'⟩ := h'
  exact ⟨BordismPoints.sumHom₂ σ σ', BordismPoints.sumHom₂ τ τ', isSweep_sumHom₂ σ σ',
    isSweep_sumHom₂ τ τ', by
      rw [← BordismPoints.sumHom₂_comp, he, he', BordismPoints.sumHom₂_comp]⟩

/-- Whiskering by bordisms between which there is a sweep gives conjugate 2-morphisms. -/
theorem isConj_whiskerRight_of_isSweep (η : K ⟶ L) {g g' : Y ⟶ Z} (κ : g ⟶ g') [IsSweep κ] :
    IsConj (η ▷ g) (η ▷ g') :=
  ⟨K ◁ κ, L ◁ κ, isSweep_whiskerLeft K κ, isSweep_whiskerLeft L κ, (whisker_exchange η κ).symm⟩

/-- Whiskering by bordisms between which there is a sweep gives conjugate 2-morphisms. -/
theorem isConj_whiskerLeft_of_isSweep (η : K ⟶ L) {k k' : Z ⟶ X} (κ : k ⟶ k') [IsSweep κ] :
    IsConj (k ◁ η) (k' ◁ η) :=
  ⟨κ ▷ K, κ ▷ L, isSweep_whiskerRight κ K, isSweep_whiskerRight κ L, whisker_exchange κ η⟩

theorem isConj_assoc (η : K ⟶ L) {W : BordismPoints ε} (g : Y ⟶ Z) (k : Z ⟶ W) :
    IsConj ((η ▷ g) ▷ k) (η ▷ (g ≫ k)) :=
  ⟨(α_ K g k).hom, (α_ L g k).hom, isSweep_associator _ _ _, isSweep_associator _ _ _,
    associator_naturality_left η g k⟩

theorem isConj_assoc' {W : BordismPoints ε} (k : W ⟶ Z) (f : Z ⟶ X) (η : K ⟶ L) :
    IsConj ((k ≫ f) ◁ η) (k ◁ f ◁ η) :=
  ⟨(α_ k f K).hom, (α_ k f L).hom, isSweep_associator _ _ _, isSweep_associator _ _ _,
    associator_naturality_right k f η⟩

theorem isConj_middle {W : BordismPoints ε} (k : W ⟶ X) (η : K ⟶ L) (g : Y ⟶ Z) :
    IsConj ((k ◁ η) ▷ g) (k ◁ η ▷ g) :=
  ⟨(α_ k K g).hom, (α_ k L g).hom, isSweep_associator _ _ _, isSweep_associator _ _ _,
    associator_naturality_middle k η g⟩

theorem isConj_flatten {W W' : BordismPoints ε} (k : W ⟶ X) (η : K ⟶ L) (g : Y ⟶ Z)
    (g' : Z ⟶ W') : IsConj ((k ◁ η ▷ g) ▷ g') (k ◁ η ▷ (g ≫ g')) :=
  (isConj_middle k _ g').trans ((isConj_assoc η g g').whiskerLeft k)

theorem isConj_whiskerRight_id (η : K ⟶ L) : IsConj (η ▷ 𝟙 Y) η :=
  ⟨(ρ_ K).hom, (ρ_ L).hom, isSweep_rightUnitor _, isSweep_rightUnitor _,
    rightUnitor_naturality η⟩

theorem isConj_id_whiskerLeft (η : K ⟶ L) : IsConj (𝟙 X ◁ η) η :=
  ⟨(λ_ K).hom, (λ_ L).hom, isSweep_leftUnitor _, isSweep_leftUnitor _,
    leftUnitor_naturality η⟩

/-- Two 2-bordisms diffeomorphic along diffeomorphisms of their ends which keep positions far out
give conjugate 2-morphisms. -/
theorem isConj_of_along {φ : MooreBordism.Diffeo K K'} {ψ : MooreBordism.Diffeo L L'}
    {S : TwoBordism K L} {T : TwoBordism K' L'}
    (hφ : ∃ R, ∀ p ∈ (MooreBordism.toSubmanifold K).carrier, R < |p.1| → (φ.toFun p).2 = p.2)
    (hψ : ∃ R, ∀ p ∈ (MooreBordism.toSubmanifold L).carrier, R < |p.1| → (ψ.toFun p).2 = p.2)
    (h : TwoBordism.IsDiffeomorphicAlong φ ψ S T) :
    IsConj (K := K) (L := L) (K' := K') (L' := L') (TwoCell.mk S) (TwoCell.mk T) :=
  exists_sweep_exchange hφ hψ h

/-- Only the surface and the curves of a 2-bordism matter up to conjugation. -/
theorem isConj_reshape {S : TwoBordism K L} {T : TwoBordism K' L'}
    (hK : MooreBordism.toSubmanifold K = MooreBordism.toSubmanifold K')
    (hL : MooreBordism.toSubmanifold L = MooreBordism.toSubmanifold L')
    (h : S.toSubmanifold = T.toSubmanifold) :
    IsConj (K := K) (L := L) (K' := K') (L' := L') (TwoCell.mk S) (TwoCell.mk T) :=
  isConj_of_along (φ := MooreBordism.Diffeo.ofEq hK) (ψ := MooreBordism.Diffeo.ofEq hL)
    ⟨0, fun _ _ _ => rfl⟩ ⟨0, fun _ _ _ => rfl⟩
    ⟨_root_.id, _root_.id, h ▸ SignedSubmanifold.isSignedMap_id _,
      h ▸ SignedSubmanifold.isSignedMap_id _, fun _ _ => rfl, fun _ _ => rfl,
      TwoBordism.hasBoundary_id _, TwoBordism.hasBoundary_id _⟩

/-- Pastings with sweeps of conjugate 2-morphisms between bordisms of arcs are equal. -/
theorem IsConj.eq_of_isArcs {S T : X ⟶ Y} (h : IsConj η θ) (hS : MooreBordism.IsArcs S)
    (hT : MooreBordism.IsArcs T) (σ₁ : S ⟶ K) (τ₁ : L ⟶ T) (σ₂ : S ⟶ K') (τ₂ : L' ⟶ T)
    [IsSweep σ₁] [IsSweep τ₁] [IsSweep σ₂] [IsSweep τ₂] : σ₁ ≫ η ≫ τ₁ = σ₂ ≫ θ ≫ τ₂ := by
  obtain ⟨σ, τ, _, _, he⟩ := h
  obtain ⟨e, rfl, _⟩ := exists_inv_of_isSweep σ₂
  have h₁ : σ₁ ≫ σ = e.hom := by
    rw [← cancel_mono e.inv, e.hom_inv_id]
    exact eq_of_isSweep hS _ _
  rw [eq_of_isSweep hT τ₁ (τ ≫ τ₂), reassoc_of% he, reassoc_of% h₁]

/-- Conjugate 2-morphisms between the same bordisms of arcs are equal. -/
theorem IsConj.eq {θ' : K ⟶ L} (h : IsConj η θ') (hK : MooreBordism.IsArcs K)
    (hL : MooreBordism.IsArcs L) : η = θ' := by
  have := isSweep_id K
  have := isSweep_id L
  simpa using h.eq_of_isArcs hK hL (𝟙 K) (𝟙 L) (𝟙 K) (𝟙 L)

end TwoCell

end Canon
