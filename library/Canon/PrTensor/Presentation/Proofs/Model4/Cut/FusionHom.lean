import Canon.PrTensor.Presentation.Proofs.Model4.Core.GridHom
import Canon.PrTensor.Presentation.Proofs.Model4.Cut.FusionGrid

/-!
# Morphisms of grids of braided fusion categories

A morphism of grids preserves compact objects when it does so on every box.  This passes along
invertible icons and composition, holds of morphisms that are equivalences on all boxes, and for
Morita grids that are fusion it may be checked over single colours.

## Main definitions

* `BraidedDualizability.BrTensModel.GridHom.IsCompact`, `GridHom.IsBoxwiseEquivalence`,
  `GridHom.IsSplitRight`, `GridHom.IsSplitLeft`.

## Main results

* `GridHom.IsCompact.of_single`: compactness over single colours suffices.
* `GridHom.isBoxwiseEquivalence_of_split`: one-sided quasi-inverses suffice.
-/

universe u

open CategoryTheory Limits

namespace BraidedDualizability.BrTensModel.GridHom

open Canon TensModel Cut

attribute [local instance] Cardinal.fact_isRegular_aleph0

variable {k : Type u} [Field k] {m : ℕ} {P Q : Type} [Preorder P] [Preorder Q]
  {L L' L'' : GridData k m P Q}

/-- A morphism of grids preserves compact objects on every box. -/
def IsCompact (F : GridHom L L') : Prop :=
  ∀ S, (F.hom S).IsCompact

/-- A morphism of grids is an equivalence on every box. -/
def IsBoxwiseEquivalence (F : GridHom L L') : Prop :=
  ∀ (S : Fin m → Bool) i j (h : i ≤ j) p q (g : p ≤ q), (F.box S g h).IsEquivalence

/-- The functors on a box of isomorphic morphisms are isomorphic. -/
def boxIso {F G : GridHom L L'} (e : F ≅ G) (S : Fin m → Bool) {p q : Q} (g : p ≤ q) {i j : P}
    (h : i ≤ j) : F.box S g h ≅ G.box S g h where
  hom := ((e.hom.app S).app p q g).app i j h
  inv := ((e.inv.app S).app p q g).app i j h
  hom_inv_id := NatTrans.ext (funext fun X ↦
    congrArg (fun t : F ⟶ F ↦ Icon.cellApp t S g h X) e.hom_inv_id)
  inv_hom_id := NatTrans.ext (funext fun X ↦
    congrArg (fun t : G ⟶ G ↦ Icon.cellApp t S g h X) e.inv_hom_id)

/-- Preserving compact objects passes along invertible icons. -/
theorem IsCompact.of_iso {F G : GridHom L L'} (e : F ≅ G) (hF : F.IsCompact) : G.IsCompact :=
  fun S i j h p q g ↦ isCompactPreserving_of_iso (boxIso e S g h) (hF S i j h p q g)

/-- The identity preserves compact objects. -/
theorem isCompact_id : (GridHom.id L).IsCompact :=
  fun _ _ _ _ _ _ _ _ hX ↦ hX

/-- Preserving compact objects is closed under composition. -/
theorem IsCompact.comp {F : GridHom L L'} {G : GridHom L' L''} (hF : F.IsCompact)
    (hG : G.IsCompact) : (F.comp G).IsCompact :=
  fun S i j h p q g _ hX ↦ hG S i j h p q g _ (hF S i j h p q g _ hX)

/-- A restriction of a morphism preserving compact objects preserves them. -/
theorem IsCompact.pullback {m' : ℕ} {P' Q' : Type} [Preorder P'] [Preorder Q']
    {F : GridHom L L'} (hF : F.IsCompact) (φ : ColourMap m' m) (f : P' →o P) (e : Q' →o Q) :
    (F.pullback φ f e).IsCompact :=
  fun S i j h p q g ↦ hF (φ.toFun S) (f i) (f j) (f.monotone h) (e p) (e q) (e.monotone g)

/-- A morphism that is an equivalence on every box preserves compact objects. -/
theorem IsBoxwiseEquivalence.isCompact {F : GridHom L L'} (hF : F.IsBoxwiseEquivalence) :
    F.IsCompact := fun S i j h p q g ↦
  have : ((F.hom S).row p q g |>.app i j h).IsEquivalence := hF S i j h p q g
  isCompactPreserving_of_isEquivalence _

/-- The target of a morphism from a fusion grid that is an equivalence on every box is fusion. -/
theorem IsBoxwiseEquivalence.isFusion {F : GridHom L L'} (hF : F.IsBoxwiseEquivalence)
    (hL : L.IsFusion) : L'.IsFusion := fun S ↦
  (hL S).of_hom (F.hom S) (hF S)

/-- Being an equivalence on every box passes along invertible icons. -/
theorem IsBoxwiseEquivalence.of_iso {F G : GridHom L L'} (e : F ≅ G)
    (hF : F.IsBoxwiseEquivalence) : G.IsBoxwiseEquivalence := fun S i j h p q g ↦
  have := hF S i j h p q g
  Functor.isEquivalence_of_iso (boxIso e S g h)

/-- The identity is an equivalence on every box. -/
theorem isBoxwiseEquivalence_id : (GridHom.id L).IsBoxwiseEquivalence :=
  fun S i j h p q g ↦ inferInstanceAs (𝟭 ((L.plane S).Cell i j h p q g)).IsEquivalence

/-- The second of two morphisms is an equivalence on every box when the first and the composite
are. -/
theorem IsBoxwiseEquivalence.of_comp {F : GridHom L L'} {G : GridHom L' L''}
    (hF : F.IsBoxwiseEquivalence) (h : (F.comp G).IsBoxwiseEquivalence) :
    G.IsBoxwiseEquivalence := fun S i j e p q g ↦
  have := hF S i j e p q g
  have : (F.box S g e ⋙ G.box S g e).IsEquivalence := h S i j e p q g
  Functor.isEquivalence_of_comp_left (F.box S g e) _

/-- The first of two morphisms is an equivalence on every box when the second and the composite
are. -/
theorem IsBoxwiseEquivalence.of_comp_right {F : GridHom L L'} {G : GridHom L' L''}
    (hG : G.IsBoxwiseEquivalence) (h : (F.comp G).IsBoxwiseEquivalence) :
    F.IsBoxwiseEquivalence := fun S i j e p q g ↦
  have := hG S i j e p q g
  have : (F.box S g e ⋙ G.box S g e).IsEquivalence := h S i j e p q g
  Functor.isEquivalence_of_comp_right _ (G.box S g e)

/-- Every functor on a box of a morphism has a quasi-inverse on the right. -/
def IsSplitRight (F : GridHom L L') : Prop :=
  ∀ (S : Fin m → Bool) i j (h : i ≤ j) p q (g : p ≤ q),
    ∃ A : (L'.plane S).Cell i j h p q g ⥤ (L.plane S).Cell i j h p q g,
      Nonempty (F.box S g h ⋙ A ≅ 𝟭 _)

/-- Every functor on a box of a morphism has a quasi-inverse on the left. -/
def IsSplitLeft (F : GridHom L L') : Prop :=
  ∀ (S : Fin m → Bool) i j (h : i ≤ j) p q (g : p ≤ q),
    ∃ A : (L'.plane S).Cell i j h p q g ⥤ (L.plane S).Cell i j h p q g,
      Nonempty (A ⋙ F.box S g h ≅ 𝟭 _)

/-- Splitting on the right passes along invertible icons. -/
theorem IsSplitRight.of_iso {F G : GridHom L L'} (e : F ≅ G) (hF : F.IsSplitRight) :
    G.IsSplitRight := fun S i j h p q g ↦
  let ⟨A, ⟨a⟩⟩ := hF S i j h p q g
  ⟨A, ⟨Functor.isoWhiskerRight (boxIso e S g h).symm A ≪≫ a⟩⟩

/-- Splitting on the left passes along invertible icons. -/
theorem IsSplitLeft.of_iso {F G : GridHom L L'} (e : F ≅ G) (hF : F.IsSplitLeft) :
    G.IsSplitLeft := fun S i j h p q g ↦
  let ⟨A, ⟨a⟩⟩ := hF S i j h p q g
  ⟨A, ⟨Functor.isoWhiskerLeft A (boxIso e S g h).symm ≪≫ a⟩⟩

/-- The first morphism of a composite that is an equivalence on every box splits on the right. -/
theorem isSplitRight_of_comp {F : GridHom L L'} {G : GridHom L' L''}
    (h : (F.comp G).IsBoxwiseEquivalence) : F.IsSplitRight := fun S i j e p q g ↦
  have : (F.box S g e ⋙ G.box S g e).IsEquivalence := h S i j e p q g
  ⟨G.box S g e ⋙ (F.box S g e ⋙ G.box S g e).inv, ⟨(Functor.associator _ _ _).symm ≪≫
    (F.box S g e ⋙ G.box S g e).asEquivalence.unitIso.symm⟩⟩

/-- The second morphism of a composite that is an equivalence on every box splits on the left. -/
theorem isSplitLeft_of_comp {F : GridHom L L'} {G : GridHom L' L''}
    (h : (F.comp G).IsBoxwiseEquivalence) : G.IsSplitLeft := fun S i j e p q g ↦
  have : (F.box S g e ⋙ G.box S g e).IsEquivalence := h S i j e p q g
  ⟨(F.box S g e ⋙ G.box S g e).inv ⋙ F.box S g e, ⟨Functor.associator _ _ _ ≪≫
    (F.box S g e ⋙ G.box S g e).asEquivalence.counitIso⟩⟩

/-- A morphism that splits on both sides is an equivalence on every box. -/
theorem isBoxwiseEquivalence_of_split {F : GridHom L L'} (h : F.IsSplitRight)
    (h' : F.IsSplitLeft) : F.IsBoxwiseEquivalence := fun S i j e p q g ↦ by
  obtain ⟨A, ⟨a⟩⟩ := h S i j e p q g
  obtain ⟨A', ⟨a'⟩⟩ := h' S i j e p q g
  let b : A ≅ A' :=
    (Functor.leftUnitor _).symm ≪≫ Functor.isoWhiskerRight a'.symm _ ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ a ≪≫ Functor.rightUnitor _
  exact (CategoryTheory.Equivalence.mk (F.box S g e) A a.symm
    (Functor.isoWhiskerRight b _ ≪≫ a')).isEquivalence_functor

section Colours

variable {F : GridHom L L'}

/-- A morphism of Morita grids preserves compact objects on a colour set that is empty. -/
theorem isCompact_hom_of_isColourEmpty (hL : L.IsMorita) (hL' : L'.IsMorita)
    {S : Fin m → Bool} (hS : IsColourEmpty S) : (F.hom S).IsCompact := fun i j h p q g ↦
  have := isEquivalence_of_isFreeOn (hL.isFreeOn hS p q g i j h) (hL'.isFreeOn hS p q g i j h)
    (((F.hom S).row p q g).cocontinuous i j h) (F.oneIso hS g h).symm
  isCompactPreserving_of_isEquivalence _

/-- A morphism of fusion Morita grids preserves compact objects on a disjoint union of colour
sets when it does so on both. -/
theorem isCompact_hom_of_sum (hL : L.IsMorita) (hL' : L'.IsMorita) (hf : L.IsFusion)
    (hf' : L'.IsFusion) {T U W : Fin m → Bool} (s : IsColourSum T U W)
    (hT : (F.hom T).IsCompact) (hU : (F.hom U).IsCompact) : (F.hom W).IsCompact := by
  intro i j h p q g
  obtain ⟨iM, hM⟩ := (hf T).cell i j h p q g
  obtain ⟨iN, hN⟩ := (hf U).cell i j h p q g
  obtain ⟨iM', hM'⟩ := (hf' T).cell i j h p q g
  obtain ⟨iN', hN'⟩ := (hf' U).cell i j h p q g
  obtain ⟨iW, hW⟩ := (hf W).cell i j h p q g
  let _ := iW.abelian
  let _ := iM.abelian
  let _ := iN.abelian
  let _ := iM'.abelian
  let _ := iN'.abelian
  have := (((F.hom W).row p q g).cocontinuous i j h).preservesColimits
  refine (hL.isDeligneProduct s p q g i j h).isCompactPreserving _ fun x y hx hy ↦ ?_
  have := hT i j h p q g x hx
  have := hU i j h p q g y hy
  have : IsFinitelyPresentable.{u}
      (L'.times s g h ((F.box T g h).obj x) ((F.box U g h).obj y)) :=
    (hL'.isDeligneProduct s p q g i j h).isFinitelyPresentable_obj _ _
  exact isCardinalPresentable_of_iso (F.ν s g h x y) Cardinal.aleph0.{u}

/-- A morphism of fusion Morita grids preserves compact objects when it does over single
colours. -/
theorem IsCompact.of_single (hL : L.IsMorita) (hL' : L'.IsMorita) (hf : L.IsFusion)
    (hf' : L'.IsFusion) {single : Fin m → Fin m → Bool} (hs : IsSingleColour single)
    (h : ∀ a, (F.hom (single a)).IsCompact) : F.IsCompact := by
  suffices ∀ (n : ℕ) (S : Fin m → Bool), (Finset.univ.filter fun x ↦ S x = true).card ≤ n →
      (F.hom S).IsCompact from fun S ↦ this _ S le_rfl
  intro n
  induction n with
  | zero =>
    intro S hS
    refine isCompact_hom_of_isColourEmpty hL hL' fun x ↦ ?_
    by_contra hx
    have : x ∈ Finset.univ.filter fun x ↦ S x = true := by simpa using hx
    rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hS)] at this
    exact Finset.notMem_empty x this
  | succ n ih =>
    intro S hS
    by_cases hne : ∃ a, S a = true
    · obtain ⟨a, ha⟩ := hne
      obtain ⟨S', hsum, hS'⟩ := hs.exists_rest ha
      refine isCompact_hom_of_sum hL hL' hf hf' hsum (h a) (ih S' ?_)
      have hsub : (Finset.univ.filter fun x ↦ S' x = true) ⊆
          (Finset.univ.filter fun x ↦ S x = true).erase a := fun x hx ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hx ⊢
        exact ⟨fun e ↦ by subst e; simp [hS'] at hx, hsum.apply_right hx⟩
      have := (Finset.card_le_card hsub).trans_eq (Finset.card_erase_of_mem (by simpa using ha))
      omega
    · exact isCompact_hom_of_isColourEmpty hL hL' fun x ↦ by simpa using fun e ↦ hne ⟨x, e⟩

end Colours

end BraidedDualizability.BrTensModel.GridHom
