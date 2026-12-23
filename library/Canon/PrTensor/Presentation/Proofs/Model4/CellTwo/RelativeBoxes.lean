import Canon.PrTensor.Presentation.Proofs.Model4.Conjugate.Boundary

/-!
# Equivalences of planes relative to families of boxes

Two equivalences out of one plane with equal restrictions to some families of boxes give an
equivalence between their targets which is exactly the identity on these boxes.

## Main results

* `BraidedDualizability.BrTensModel.PlaneHom.exists_equivalence_id_boxes`.
-/

noncomputable section

open CategoryTheory

namespace BraidedDualizability.BrTensModel

open Canon BraidedDualizability.TensModel

universe u

variable {k : Type u} [Field k] {P Q : Type} [Preorder P] [Preorder Q]

/-- A family over boxes has equal values at equal boxes. -/
theorem Plane.heq_cell {β : ∀ (i j : P), i ≤ j → ∀ (p q : Q), p ≤ q → Sort*}
    (x : ∀ i j h p q g, β i j h p q g) {i i' j j' : P} {p p' q q' : Q} (h : i ≤ j) (h' : i' ≤ j')
    (g : p ≤ q) (g' : p' ≤ q') (hi : i = i') (hj : j = j') (hp : p = p') (hq : q = q') :
    HEq (x i j h p q g) (x i' j' h' p' q' g') := by
  subst hi hj hp hq
  rfl

namespace PlaneHom

variable {Z A B : Plane k P Q}

/-- The composite of the inverse of a morphism with an equal one is isomorphic to the identity by
the isomorphism of the inverse. -/
theorem exists_inverse_comp_iso (hAB : A = B) (H : PlaneHom Z A) (G : PlaneHom Z B)
    [∀ p q g i j h, ((H.row p q g).app i j h).IsEquivalence] (hHG : HEq H G) :
    ∃ (K : PlaneHom A B) (φ : H.inverse.comp G ≅ K), HEq K (PlaneHom.id A) ∧
      ∀ (i j : P) (h : i ≤ j) (p q : Q) (g : p ≤ q),
        HEq (K.box g h) (𝟭 (A.Cell i j h p q g)) ∧
          HEq (boxIso φ g h) (boxIso H.inverseComp g h) := by
  subst hAB
  cases hHG
  exact ⟨PlaneHom.id A, H.inverseComp, HEq.rfl, fun _ _ _ _ _ _ ↦ ⟨HEq.rfl, HEq.rfl⟩⟩

/-- The isomorphism of the inverse on a box is the counit there. -/
theorem boxIso_inverseComp (H : PlaneHom Z A)
    [∀ p q g i j h, ((H.row p q g).app i j h).IsEquivalence] {p q : Q} (g : p ≤ q) {i j : P}
    (h : i ≤ j) :
    HEq (boxIso H.inverseComp g h) ((H.row p q g).app i j h).asEquivalence.counitIso :=
  heq_of_eq (Iso.ext rfl)

/-- The counit of a restriction is that of the morphism at the larger box. -/
theorem counitIso_restrict {P' Q' : Type} [Preorder P'] [Preorder Q'] (H : PlaneHom Z A)
    [∀ p q g i j h, ((H.row p q g).app i j h).IsEquivalence] (f : P' →o P) (e : Q' →o Q)
    [∀ p q g i j h, (((H.restrict f e).row p q g).app i j h).IsEquivalence] {p q : Q'} (g : p ≤ q)
    {i j : P'} (h : i ≤ j) :
    HEq (((H.restrict f e).row p q g).app i j h).asEquivalence.counitIso
      ((H.row (e p) (e q) (e.monotone g)).app (f i) (f j)
        (f.monotone h)).asEquivalence.counitIso :=
  HEq.rfl

/-- Two equivalences out of a plane with equal restrictions to families of boxes give an
equivalence between their targets that is the identity on these boxes. -/
theorem exists_equivalence_id_boxes (H : PlaneHom Z A) (G : PlaneHom Z B)
    [∀ p q g i j h, ((H.row p q g).app i j h).IsEquivalence]
    [∀ p q g i j h, ((G.row p q g).app i j h).IsEquivalence] {ι : Type} {P' Q' : ι → Type}
    [∀ t, Preorder (P' t)] [∀ t, Preorder (Q' t)] (f : ∀ t, P' t →o P) (e : ∀ t, Q' t →o Q)
    (hAB : ∀ t, A.restrict (f t) (e t) = B.restrict (f t) (e t))
    (hHG : ∀ t, HEq (H.restrict (f t) (e t)) (G.restrict (f t) (e t))) :
    ∃ F : PlaneHom A B, (∀ p q g i j h, ((F.row p q g).app i j h).IsEquivalence) ∧
      ∀ t, HEq (F.restrict (f t) (e t)) (PlaneHom.id (A.restrict (f t) (e t))) := by
  choose K φ₀ hK hφ using fun t ↦
    exists_inverse_comp_iso (hAB t) (H.restrict (f t) (e t)) (G.restrict (f t) (e t)) (hHG t)
  let F₀ := H.inverse.comp G
  obtain ⟨φ, hφ₀⟩ : ∃ φ : ∀ t, F₀.restrict (f t) (e t) ≅ K t,
      ∀ t (a b : P' t) (h : a ≤ b) (p q : Q' t) (g : p ≤ q),
        HEq (boxIso (φ t) g h) (boxIso (φ₀ t) g h) :=
    ⟨φ₀, fun _ _ _ _ _ _ _ ↦ HEq.rfl⟩
  have key : ∀ t (a b : P' t) (h : a ≤ b) (p q : Q' t) (g : p ≤ q),
      HEq ((K t).box g h) (𝟭 (A.Cell (f t a) (f t b) ((f t).monotone h) (e t p) (e t q)
          ((e t).monotone g))) ∧
        HEq (boxIso (φ t) g h) (boxIso H.inverseComp ((e t).monotone g) ((f t).monotone h)) :=
    fun t a b h p q g ↦
      ⟨(hφ t a b h p q g).1, ((hφ₀ t a b h p q g).trans (hφ t a b h p q g).2).trans
        (((boxIso_inverseComp (H.restrict (f t) (e t)) g h).trans
          (counitIso_restrict H (f t) (e t) g h)).trans
            (boxIso_inverseComp H ((e t).monotone g) ((f t).monotone h)).symm)⟩
  have hF : F₀.AgreeOnBoxes f e K φ := by
    intro t t' a b h p q g a' b' h' p' q' g' ha hb hp hq
    have h₁ := key t a b h p q g
    have h₂ := key t' a' b' h' p' q' g'
    refine ⟨h₁.1.trans (HEq.trans ?_ h₂.1.symm), h₁.2.trans (HEq.trans ?_ h₂.2.symm)⟩
    · exact Plane.heq_cell (fun i j h p q g ↦ 𝟭 (A.Cell i j h p q g)) _ _ _ _ ha hb hp hq
    · exact Plane.heq_cell (fun i j h p q g ↦ boxIso H.inverseComp g h) _ _ _ _ ha hb hp hq
  obtain ⟨F, v, hv⟩ := F₀.exists_lift_boxes f e K φ hF
  refine ⟨F, fun p q g i j h ↦ ?_, fun t ↦ (heq_of_eq (hv t).1).trans (hK t)⟩
  have : (F₀.box g h).IsEquivalence :=
    inferInstanceAs (((H.row p q g).app i j h).inv ⋙ (G.row p q g).app i j h).IsEquivalence
  exact Functor.isEquivalence_of_iso (boxIso v g h)

end PlaneHom

end BraidedDualizability.BrTensModel

end
