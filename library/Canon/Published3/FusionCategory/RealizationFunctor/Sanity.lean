import Canon.Lemmas.Links3.FusionCategory.Antiparticle
import Canon.Published3.FusionCategory.FSymbolSystem.Sanity
import Canon.Published3.FusionCategory.RealizationFunctor
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# Tests for the functor from coordinates

* The functor sends a family of labels to a direct sum, and a matrix to the morphism with these
  coefficients. It is linear, full and faithful.
* It is an equivalence exactly if every object is a direct sum of the objects `X a`. This holds in
  the standard bases, for instance of the Fibonacci category, but not for the vacuum alone. -/

namespace Published3.RealizationFunctorSanity

universe w v u uS

open CategoryTheory MonoidalCategory Limits FSymbolSystem

section General

variable {k : Type w} [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [HasFiniteBiproducts C]
  {S : Type uS} [Fintype S] [DecidableEq S] {N : S → S → S → Prop} [∀ a b c, Decidable (N a b c)]
  {vacuum : S} (B : SplittingBases k C N vacuum)
  (hB : ∀ a, ∃ b, Nonempty (ExactPairing (B.X a) (B.X b)))

/-- An object is sent to the direct sum of the objects `X a` of its members. -/
theorem realize_obj (Y : (B.fSymbolSystem hB).MatrixCat) :
    (B.realize hB).obj Y = ⨁ fun p : Σ a, Members Y a => B.X p.1 :=
  rfl

/-- The entries of a matrix are the coefficients of its image between the summands. -/
theorem ι_comp_realize_map_comp_π {Y Z : (B.fSymbolSystem hB).MatrixCat} (f : Y ⟶ Z) (a : S)
    (i : Members Y a) (j : Members Z a) :
    biproduct.ι (fun p : Σ a, Members Y a => B.X p.1) ⟨a, i⟩ ≫ (B.realize hB).map f ≫
      biproduct.π (fun p : Σ a, Members Z a => B.X p.1) ⟨a, j⟩ = f.1 i.1 j.1 • 𝟙 (B.X a) :=
  (B.eq_coeff_smul a _).trans (congrArg (· • 𝟙 (B.X a))
    ((FSymbol.rel_chosenTransferFunctor_map (B.fSymbolSystem hB).memberChoice
      (fun Y => B.sumDecomp (Members Y)) f a i j).symm.trans (entry_memberDecomp f a i j)))

/-- The functor is linear. -/
theorem realize_linear : ∃ _ : (B.realize hB).Additive, (B.realize hB).Linear k :=
  ⟨FSymbol.chosenTransferFunctor_additive _ _, FSymbol.chosenTransferFunctor_linear _ _⟩

/-- The functor is full and faithful. -/
theorem realize_full_faithful : (B.realize hB).Full ∧ (B.realize hB).Faithful :=
  ⟨FSymbol.chosenTransferFunctor_full _ _, FSymbol.chosenTransferFunctor_faithful _ _⟩

/-- The functor is an equivalence exactly if every object of the category is a finite direct sum of
objects `X a`. -/
theorem isEquivalence_iff : (B.realize hB).IsEquivalence ↔
    ∀ Z : C, ∃ (n : ℕ) (l : Fin n → S), Nonempty (Z ≅ ⨁ fun i => B.X (l i)) := by
  constructor
  · intro h Z
    let Y := (B.realize hB).objPreimage Z
    let e := Fintype.equivFin (Σ a, Members Y a)
    refine ⟨_, fun i => (e.symm i).1, ⟨((B.realize hB).objObjPreimageIso Z).symm ≪≫ ?_⟩⟩
    exact biproduct.whiskerEquiv e fun p => eqToIso (congrArg (fun q : Σ a, Members Y a => B.X q.1)
      (e.symm_apply_apply p))
  · intro h
    refine FSymbol.chosenTransferFunctor_isEquivalence_of_generates _ _ fun Z => ?_
    obtain ⟨n, l, ⟨i⟩⟩ := h Z
    refine ⟨n, l, fun j => biproduct.ι (fun i => B.X (l i)) j ≫ i.inv,
      fun j => i.hom ≫ biproduct.π (fun i => B.X (l i)) j, fun j => by simp, fun j j' hj => ?_, ?_⟩
    · simp [biproduct.ι_π_ne _ hj]
    · simp only [Category.assoc]
      rw [← Preadditive.comp_sum]
      simp only [← Category.assoc (biproduct.π _ _), ← Preadditive.sum_comp, biproduct.total]
      simp

end General

section Examples

variable {k : Type w} [CommRing k] {S : Type u} [Fintype S] [DecidableEq S] (T : FSymbolSystem k S)

/-- For the standard bases of the category in coordinates the functor is an equivalence. -/
theorem isEquivalence_realize_standardBases :
    (T.standardBases.realize T.exists_exactPairing).IsEquivalence :=
  FSymbol.chosenTransferFunctor_isEquivalence_of_generates _ _
    (FusionMat.realization_generates T.coherent)

/-- The vacuum alone, with the morphisms of the unit object, as splitting bases for one label. -/
noncomputable def vacuumBases : SplittingBases k T.MatrixCat (fun _ _ _ : Fin 1 => True) 0 where
  X _ := 𝟙_ _
  v _ _ _ := (λ_ _).inv
  w _ _ _ := (λ_ _).hom
  coeff _ f := T.standardBases.coeff T.vacuum f
  v_eq_zero _ _ _ h := absurd trivial h
  w_eq_zero _ _ _ h := absurd trivial h
  v_w _ _ _ _ := Iso.inv_hom_id _
  sum_w_v _ _ := (Fintype.sum_unique _).trans (Iso.hom_inv_id _)
  hom_eq_zero a b h := absurd (Subsingleton.elim a b) h
  eq_coeff_smul _ f := T.standardBases.eq_coeff_smul T.vacuum f
  coeff_smul_id _ c := T.standardBases.coeff_smul_id T.vacuum c
  unitIso := Iso.refl _
  isUnital :=
    { fusion_left := fun a b => ⟨fun _ => Subsingleton.elim a b, fun _ => trivial⟩
      fusion_right := fun a b => ⟨fun _ => Subsingleton.elim a b, fun _ => trivial⟩
      v_left := fun _ => by simp
      v_right := fun _ => by simp [unitors_inv_equal] }

/-- The vacuum is its own antiparticle. -/
theorem exists_exactPairing_vacuumBases (a : Fin 1) :
    ∃ b, Nonempty (ExactPairing ((vacuumBases T).X a) ((vacuumBases T).X b)) :=
  ⟨a, ⟨(exactPairingUnit : ExactPairing (𝟙_ T.MatrixCat) (𝟙_ T.MatrixCat))⟩⟩

/-- If there is a second label, the vacuum alone does not give the whole category: the functor is
not an equivalence. -/
theorem not_isEquivalence_realize_vacuumBases [Nontrivial k] {a : S} (ha : a ≠ T.vacuum) :
    ¬ ((vacuumBases T).realize (exists_exactPairing_vacuumBases T)).IsEquivalence := by
  intro h
  obtain ⟨n, l, ⟨i⟩⟩ := (isEquivalence_iff (vacuumBases T) _).1 h (T.standardBases.X a)
  have h0 : i.hom = 0 := biproduct.hom_ext _ _ fun j =>
    (T.standardBases.hom_eq_zero a T.vacuum ha _).trans zero_comp.symm
  have h1 := T.standardBases.coeff_id a
  rw [← i.hom_inv_id, h0, zero_comp, T.standardBases.coeff_zero] at h1
  exact zero_ne_one h1

open FSymbol.Fibonacci FSymbolSystemSanity in
/-- The functor from coordinates to the Fibonacci category is an equivalence for the bases of the
vacuum and the particle, but not for those of the vacuum alone. -/
theorem isEquivalence_fibonacci {k : Type v} [Field k] (d : Datum k) :
    ((fibonacci d).standardBases.realize (fibonacci d).exists_exactPairing).IsEquivalence ∧
      ¬ ((vacuumBases (fibonacci d)).realize
        (exists_exactPairing_vacuumBases (fibonacci d))).IsEquivalence :=
  ⟨isEquivalence_realize_standardBases _,
    not_isEquivalence_realize_vacuumBases (a := 1) _ (by decide : (1 : Fin 2) ≠ 0)⟩

end Examples

end Published3.RealizationFunctorSanity
