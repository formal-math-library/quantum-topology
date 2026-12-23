import Canon.PrTensor.Presentation.Proofs.Model4.Conjugate.Transport

/-!
# Lifting isomorphisms given on families of boxes

A morphism of planes and isomorphisms of its restrictions to some sub-grids of boxes, agreeing
where the sub-grids overlap, give an isomorphic morphism restricting exactly to the prescribed
ones: only the functors on the boxes concerned are replaced.

## Main results

* `BraidedDualizability.BrTensModel.PlaneHom.exists_lift_boxes`: isomorphisms on families of boxes
  lift.
-/

noncomputable section

open CategoryTheory

namespace BraidedDualizability.BrTensModel

open Canon BraidedDualizability.TensModel

universe u

variable {k : Type u} [Field k] {P Q : Type} [Preorder P] [Preorder Q] {ι : Type}
  {P' Q' : ι → Type} [∀ t, Preorder (P' t)] [∀ t, Preorder (Q' t)]

namespace PlaneHom

variable {X Y : Plane k P Q} (F : PlaneHom X Y) (f : ∀ t, P' t →o P) (e : ∀ t, Q' t →o Q)
  (G : ∀ t, PlaneHom (X.restrict (f t) (e t)) (Y.restrict (f t) (e t)))
  (φ : ∀ t, F.restrict (f t) (e t) ≅ G t)

/-- Isomorphisms of the restrictions of a morphism to families of boxes agree on overlaps. -/
def AgreeOnBoxes : Prop :=
  ∀ (t t' : ι) (a b : P' t) (h : a ≤ b) (p q : Q' t) (g : p ≤ q) (a' b' : P' t') (h' : a' ≤ b')
    (p' q' : Q' t') (g' : p' ≤ q'), f t a = f t' a' → f t b = f t' b' → e t p = e t' p' →
      e t q = e t' q' →
        HEq ((G t).box g h) ((G t').box g' h') ∧
          HEq (boxIso (φ t) g h) (boxIso (φ t') g' h')

/-- Functors and isomorphisms of functors on all boxes with the prescribed values. -/
theorem exists_box_choice (hφ : F.AgreeOnBoxes f e G φ) (p q : Q) (g : p ≤ q) (i j : P)
    (h : i ≤ j) :
    ∃ (A : X.Cell i j h p q g ⥤ Y.Cell i j h p q g) (v : F.box g h ≅ A),
      ∀ (t : ι) (a b : P' t) (h₀ : a ≤ b) (c d : Q' t) (g₀ : c ≤ d), i = f t a → j = f t b →
        p = e t c → q = e t d → HEq A ((G t).box g₀ h₀) ∧ HEq v (boxIso (φ t) g₀ h₀) := by
  by_cases hh : ∃ (t : ι) (a b : P' t) (_ : a ≤ b) (c d : Q' t) (_ : c ≤ d),
      i = f t a ∧ j = f t b ∧ p = e t c ∧ q = e t d
  · obtain ⟨t, a, b, h₀, c, d, g₀, rfl, rfl, rfl, rfl⟩ := hh
    exact ⟨(G t).box g₀ h₀, boxIso (φ t) g₀ h₀, fun t' a' b' h₀' c' d' g₀' h₁ h₂ h₃ h₄ ↦
      hφ t t' a b h₀ c d g₀ a' b' h₀' c' d' g₀' h₁ h₂ h₃ h₄⟩
  · exact ⟨_, Iso.refl _, fun t a b h₀ c d g₀ h₁ h₂ h₃ h₄ ↦
      absurd ⟨t, a, b, h₀, c, d, g₀, h₁, h₂, h₃, h₄⟩ hh⟩

/-- Equal isomorphisms of functors up to the identification of the targets give an identity. -/
theorem inv_comp_eq_eqToHom {C : Type*} [Category C] {a b b' : C} {p : a ≅ b} {r : a ≅ b'}
    (hb : b = b') (hp : HEq p r) : p.inv ≫ r.hom = eqToHom hb := by
  subst hb
  cases eq_of_heq hp
  simp

/-- Isomorphisms with equal targets and equal as isomorphisms have equal maps. -/
theorem heq_hom {C : Type*} [Category C] {a b b' : C} {p : a ≅ b} {r : a ≅ b'} (hb : b = b')
    (hp : HEq p r) : HEq p.hom r.hom := by
  subst hb
  rw [eq_of_heq hp]

/-- Isomorphisms of restrictions to families of boxes agreeing on overlaps lift to the
morphism. -/
theorem exists_lift_boxes (hφ : F.AgreeOnBoxes f e G φ) :
    ∃ (F' : PlaneHom X Y) (v : F ≅ F'), ∀ t, F'.restrict (f t) (e t) = G t ∧
      HEq ((restrictFunctor (f t) (e t)).map v.hom) (φ t).hom := by
  choose A v hv using F.exists_box_choice f e G φ hφ
  refine ⟨F.transport A v, F.transportIso A v, fun t ↦ ?_⟩
  have hb : ∀ p q (g : p ≤ q) i j (h : i ≤ j),
      boxIso ((restrictFunctor (f t) (e t)).mapIso (F.transportIso A v)) g h =
        v (e t p) (e t q) ((e t).monotone g) (f t i) (f t j) ((f t).monotone h) :=
    fun p q g i j h ↦ Iso.ext rfl
  have w : ∀ p q (g : p ≤ q) i j (h : i ≤ j),
      (((F.transport A v).restrict (f t) (e t)).row p q g).app i j h =
        ((G t).row p q g).app i j h :=
    fun p q g i j h ↦ eq_of_heq (hv _ _ _ _ _ _ t i j h p q g rfl rfl rfl rfl).1
  have hw : (F.transport A v).restrict (f t) (e t) = G t :=
    eq_of_icon _ w ((restrictFunctor (f t) (e t)).map (F.transportIso A v).inv ≫ (φ t).hom)
      fun p q g i j h ↦ inv_comp_eq_eqToHom (w p q g i j h)
        (p := boxIso ((restrictFunctor (f t) (e t)).mapIso (F.transportIso A v)) g h)
        (r := boxIso (φ t) g h) ((heq_of_eq (hb p q g i j h)).trans
          (hv _ _ ((e t).monotone g) _ _ ((f t).monotone h) t i j h p q g rfl rfl rfl rfl).2)
  refine ⟨hw, ?_⟩
  have key : ∀ (H : PlaneHom (X.restrict (f t) (e t)) (Y.restrict (f t) (e t)))
      (ψ : F.restrict (f t) (e t) ⟶ H), H = G t →
      (∀ p q (g : p ≤ q) i j (h : i ≤ j),
        HEq ((ψ.app p q g).app i j h) (((φ t).hom.app p q g).app i j h)) → HEq ψ (φ t).hom := by
    rintro H ψ rfl hψ
    exact heq_of_eq (hom_ext fun p q g ↦ CollageHom.hom_ext fun i j h ↦ eq_of_heq (hψ p q g i j h))
  exact key _ _ hw fun p q g i j h ↦ heq_hom (w p q g i j h)
    (p := boxIso ((restrictFunctor (f t) (e t)).mapIso (F.transportIso A v)) g h)
    (r := boxIso (φ t) g h) ((heq_of_eq (hb p q g i j h)).trans
          (hv _ _ ((e t).monotone g) _ _ ((f t).monotone h) t i j h p q g rfl rfl rfl rfl).2)

end PlaneHom

end BraidedDualizability.BrTensModel

end
