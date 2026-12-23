/-
Tests for the normal form of the two-dimensional cobordisms.
-/
import Canon.Lemmas.Links2.TwoDimBordism.ConnectedSurface
import Canon.Published2.TwoDimBordism.NormalForm

/-!
# Tests for `Published2.TwoDimBordism.normalForm` and `Published2.TwoDimBordism.HasNormalForm`

* The bordisms that represent `normalForm m g n` are the connected bordisms from `m` circles to `n`
  circles of genus `g` (`mk_eq_normalForm_iff`); so different genera give different cobordisms
  (`normalForm_eq_iff`).  The outer parts are the connected surfaces of genus zero.
* Values: the disc, the cylinder, the pair of pants, the closed surfaces.
* A cobordism with the normal form `L` has one component for each entry of `L`, and its circles and
  the sum of its genera are read off `L` (`hasNormalForm_counts`).
* Every cobordism out of the empty one-manifold has a normal form (`exists_hasNormalForm`).
* The twist of two circles is a disjoint union of two cylinders up to the order of its circles
  (`hasNormalForm_braiding`), and it is not connected (`not_hasNormalForm_braiding`).
-/

namespace Published2.TwoDimBordism.NormalFormSanity

open BordismB ClosedOrientedManifold CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

/-! ### Connected surfaces -/

/-- The in-part is a connected surface of genus zero. -/
theorem counts_inPart (m : ℕ) : Hom.compCount (inPart m) = 1 ∧ Hom.genusSum (inPart m) = 0 := by
  induction m using Nat.twoStepInduction with
  | zero => exact ⟨compCount_mk_disc, genusSum_mk_disc⟩
  | one => exact ⟨(isGeometric_rightUnitor circle).compCount_hom.trans
      (card_circles_tensorPow_circle 1), (isGeometric_rightUnitor circle).genusSum_hom⟩
  | more m _ ih => exact ⟨(counts_whiskerLeft_comp_pants ih.1).1,
      (counts_whiskerLeft_comp_pants ih.1).2.trans ih.2⟩

/-- The out-part is a connected surface of genus zero whose component has an incoming circle. -/
theorem counts_outPart (n : ℕ) : Hom.IsInSurjective (outPart n) ∧ Hom.compCount (outPart n) = 1 ∧
    Hom.genusSum (outPart n) = 0 := by
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨isInSurjective_mk_cap, compCount_mk_cap, genusSum_mk_cap⟩
  | one => exact ⟨(isGeometric_rightUnitor circle).symm.isInSurjective_hom,
      (isGeometric_rightUnitor circle).symm.compCount_hom.trans card_circles_circle,
      (isGeometric_rightUnitor circle).symm.genusSum_hom⟩
  | more n _ ih =>
    obtain ⟨h₁, h₂, h₃⟩ := counts_copants_comp_whiskerLeft ih.1 ih.2.1
    exact ⟨h₁, h₂, h₃.trans ih.2.2⟩

/-- The normal form is a connected surface of genus `g`. -/
theorem counts_normalForm (m g n : ℕ) :
    Hom.compCount (normalForm m g n) = 1 ∧ Hom.genusSum (normalForm m g n) = g := by
  obtain ⟨h₁, h₂⟩ := counts_inPart m
  obtain ⟨h₃, h₄, h₅⟩ := counts_outPart n
  have hm := Hom.compCount_comp_eq_one (compCount_handlePow g) h₃
  have hc := Hom.compCount_comp_eq_one h₁ ((isInSurjective_handlePow g).comp h₃)
  refine ⟨hc, ?_⟩
  have e₁ := Hom.genusSum_comp (handlePow g) (outPart n)
  have e₂ := Hom.genusSum_comp (inPart m) (handlePow g ≫ outPart n)
  rw [hm, compCount_handlePow, h₄, genusSum_handlePow, h₅, card_circles_circle] at e₁
  rw [hc, hm, h₁, h₂, card_circles_circle] at e₂
  change Hom.genusSum (inPart m ≫ handlePow g ≫ outPart n) = g
  omega

/-- **The normal form of a connected surface**: a bordism from `m` circles to `n` circles represents
`normalForm m g n` if and only if it is connected of genus `g`. -/
theorem mk_eq_normalForm_iff {m g n : ℕ}
    (W : BordismB (BraidRep.tensorPow circle m) (BraidRep.tensorPow circle n)) :
    Hom.mk W = normalForm m g n ↔ ConnectedSpace W.carrier ∧ ∀ c, genus W c = g :=
  mk_eq_iff_of_counts (counts_normalForm m g n).1 (counts_normalForm m g n).2 W

/-- Normal forms with the same circles and different genera are different. -/
theorem normalForm_eq_iff {m g g' n : ℕ} : normalForm m g n = normalForm m g' n ↔ g = g' := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  rw [← (counts_normalForm m g n).2, h, (counts_normalForm m g' n).2]

/-- The normal form with one incoming circle, one outgoing circle and genus zero is the cylinder. -/
theorem normalForm_one_zero_one : normalForm 1 0 1 = 𝟙 (BraidRep.tensorPow circle 1) := by
  change (ρ_ circle).hom ≫ 𝟙 circle ≫ (ρ_ circle).inv = 𝟙 (circle ⊗ 𝟙_ _)
  rw [Category.id_comp, Iso.hom_inv_id]

/-- The normal form without boundary circles is the closed surface. -/
theorem normalForm_zero_zero (g : ℕ) : normalForm 0 g 0 = closedSurface g :=
  (Category.assoc _ _ _).symm

/-- The normal form without incoming circles is the surface of genus `g` with `k + 1` outgoing
circles that is made of a disc, `g` handles and reversed pairs of pants on the first circle. -/
theorem normalForm_zero_succ (g k : ℕ) : normalForm 0 g (k + 1) = hspider g k := by
  obtain ⟨W, hW⟩ := Hom.exists_rep (hspider g k)
  rw [← hW]
  exact ((mk_eq_normalForm_iff (m := 0) (n := k + 1) W).2
    ((mk_eq_iff_of_counts (compCount_hspider g k) (genusSum_hspider g k) W).1 hW)).symm

/-! ### Surfaces with several components -/

/-- The numbers of components, of incoming and of outgoing circles and the sum of the genera of a
cobordism are read off its normal form. -/
theorem hasNormalForm_counts {L : List (ℕ × ℕ × ℕ)} {M N : ClosedOrientedManifold 1} {f : M ⟶ N}
    (h : HasNormalForm L f) :
    Hom.compCount f = L.length ∧
      Fintype.card (ConnectedComponents M.carrier) = (L.map fun c => c.1).sum ∧
      Hom.genusSum f = (L.map fun c => c.2.1).sum ∧
      Fintype.card (ConnectedComponents N.carrier) = (L.map fun c => c.2.2).sum := by
  induction h with
  | empty =>
    exact ⟨(Hom.compCount_id _).trans card_circles_unit, card_circles_unit, Hom.genusSum_id _,
      card_circles_unit⟩
  | union m g n _ ih =>
    obtain ⟨h₁, h₂, h₃, h₄⟩ := ih
    obtain ⟨k₁, k₂⟩ := counts_normalForm m g n
    rw [Hom.compCount_tensorHom, Hom.genusSum_tensorHom, card_circles_tensorObj,
      card_circles_tensorObj, card_circles_tensorPow_circle, card_circles_tensorPow_circle, h₁, h₂,
      h₃, h₄, k₁, k₂]
    simp [add_comm]
  | relabel φ hφ ψ hψ _ ih =>
    obtain ⟨h₁, h₂, h₃, h₄⟩ := ih
    have a := isGeometric_isoOfDiffeo φ hφ
    have b := isGeometric_isoOfDiffeo ψ hψ
    exact ⟨(a.compCount_hom_comp _).trans ((b.compCount_comp_hom _).trans h₁),
      a.card_circles_eq.trans h₂,
      (a.genusSum_hom_comp _).trans ((b.genusSum_comp_hom _).trans h₃),
      b.card_circles_eq.symm.trans h₄⟩

/-- Isomorphisms of the ends which are attached to diffeomorphisms do not change the normal form. -/
theorem hasNormalForm_comp_iso {L : List (ℕ × ℕ × ℕ)} {M N M' N' : ClosedOrientedManifold 1}
    {f : M ⟶ N} (h : HasNormalForm L f) {φ : M' ≅ M} (hφ : IsGeometric φ) {ψ : N ≅ N'}
    (hψ : IsGeometric ψ) : HasNormalForm L (φ.hom ≫ f ≫ ψ.hom) := by
  obtain ⟨d, hd, rfl⟩ := hφ
  obtain ⟨e, he, rfl⟩ := hψ
  exact h.relabel d hd e he

/-- Two morphisms out of the unit object, tensored in either order, differ by the braiding of
their targets. -/
theorem unit_tensorHom_comp_braiding {C : Type*} [Category C] [MonoidalCategory C]
    [BraidedCategory C] {A B : C} (a : 𝟙_ C ⟶ A) (b : 𝟙_ C ⟶ B) :
    (ρ_ (𝟙_ C)).inv ≫ (a ⊗ₘ b) ≫ (β_ A B).hom = (ρ_ (𝟙_ C)).inv ≫ (b ⊗ₘ a) := by
  rw [BraidedCategory.braiding_naturality, braiding_tensorUnit_tensorUnit, Category.id_comp]

/-- **Every cobordism out of the empty one-manifold has a normal form**: it is a disjoint union of
connected surfaces, each of which is a disc followed by handles and by reversed pairs of pants, or a
closed surface. -/
theorem exists_hasNormalForm {N : ClosedOrientedManifold 1}
    (f : 𝟙_ (ClosedOrientedManifold 1) ⟶ N) : ∃ L, HasNormalForm L f := by
  have h : IsHandledForest f := by
    obtain ⟨W, rfl⟩ := Hom.exists_rep f
    exact isHandledForest_mk W
  induction h with
  | unit => exact ⟨[], .empty⟩
  | tree g h k _ ih =>
    obtain ⟨L, hL⟩ := ih
    have e := hasNormalForm_comp_iso (HasNormalForm.union 0 h (k + 1) hL)
      (isGeometric_rightUnitor (𝟙_ (ClosedOrientedManifold 1))).symm (isGeometric_braiding _ _)
    rw [normalForm_zero_succ] at e
    exact ⟨(0, h, k + 1) :: L, unit_tensorHom_comp_braiding (hspider h k) g ▸ e⟩
  | closed g h _ ih =>
    obtain ⟨L, hL⟩ := ih
    have e := hasNormalForm_comp_iso (HasNormalForm.union 0 h 0 hL)
      (isGeometric_leftUnitor (𝟙_ (ClosedOrientedManifold 1))).symm (isGeometric_leftUnitor _)
    rw [normalForm_zero_zero] at e
    exact ⟨(0, h, 0) :: L, comp_eq_leftUnitor_inv_comp_tensorHom (closedSurface h) g ▸ e⟩
  | iso f φ hφ _ ih =>
    obtain ⟨L, hL⟩ := ih
    have e := hasNormalForm_comp_iso hL (isGeometric_refl _) hφ
    rw [Iso.refl_hom, Category.id_comp] at e
    exact ⟨L, e⟩

/-- A relabelling has the normal form of the cylinder over any one-manifold diffeomorphic to its
source. -/
theorem hasNormalForm_of_isGeometric {L : List (ℕ × ℕ × ℕ)} {X M N : ClosedOrientedManifold 1}
    (h : HasNormalForm L (𝟙 X)) {α : M ≅ X} (hα : IsGeometric α) {φ : M ≅ N}
    (hφ : IsGeometric φ) : HasNormalForm L φ.hom := by
  have e := hasNormalForm_comp_iso h hα (hα.symm.trans hφ)
  rwa [Category.id_comp, Iso.trans_hom, Iso.symm_hom, Iso.hom_inv_id_assoc] at e

/-- **The twist** of two circles is a disjoint union of two cylinders, up to the order of the
circles. -/
theorem hasNormalForm_braiding :
    HasNormalForm [(1, 0, 1), (1, 0, 1)] (β_ circle circle).hom := by
  have h := HasNormalForm.union 1 0 1 (HasNormalForm.union 1 0 1 HasNormalForm.empty)
  rw [normalForm_one_zero_one, id_tensorHom_id, id_tensorHom_id] at h
  exact hasNormalForm_of_isGeometric h ((isGeometric_rightUnitor circle).symm.tensor
    ((isGeometric_rightUnitor circle).symm.trans (isGeometric_rightUnitor (circle ⊗ 𝟙_ _)).symm))
    (isGeometric_braiding circle circle)

/-- The twist is not connected, so it does not have the normal form of the connected surface with
two incoming and two outgoing circles. -/
theorem not_hasNormalForm_braiding : ¬ HasNormalForm [(2, 0, 2)] (β_ circle circle).hom := by
  intro h
  have h₁ := (hasNormalForm_counts h).1
  have h₂ := (hasNormalForm_counts hasNormalForm_braiding).1
  rw [h₂] at h₁
  exact absurd h₁ (by decide)

end Published2.TwoDimBordism.NormalFormSanity
