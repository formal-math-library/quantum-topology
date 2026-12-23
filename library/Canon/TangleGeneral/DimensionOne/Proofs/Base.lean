import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.BaseChange
import Canon.TangleGeneral.Glued.Proofs.Evaluation

/-!
# The value at a label on theories with universal caps

Theories without critical points of the last time are maps from the labels on the two sides to
the endomorphisms, and they prescribe, at the labels of the extrema, a section of the values at
pairs of ends.  When universal caps over these values have the value at either end as a trivial
fibration, a theory with a section of universal caps over it is glued from its two maps and that
section, so that the value at one label of a weakly contractible space of labels is a weak
equivalence.

## Main results

* `TangleGeneral.DimensionOne.rlp_sectionValues`
* `TangleGeneral.DimensionOne.isWeakEquivalence_value_of_values`: for values of sections of any
  kind, as in every dimension.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen
open TangleGeneral.Glued

noncomputable section

namespace TangleGeneral.DimensionOne

variable {T Y E : SSet.{0}}

/-- If the values at the two ends form a trivial fibration over `T × E × E`, so do they on
sections. -/
theorem rlp_sectionValues {ρ : Y ⟶ T} {p q : Y ⟶ E}
    (h : (MorphismProperty.monomorphisms SSet.{0}).rlp (lift ρ (lift p q))) :
    (MorphismProperty.monomorphisms SSet.{0}).rlp (sectionValues ρ p q) := by
  intro A B i (hi : Mono i)
  refine ⟨fun {u v} sq => ?_⟩
  have : Mono (T ◁ i) := (NatTrans.mono_iff_mono_app _).2 fun n ↦ (mono_iff_injective _).2
    fun x y hxy ↦ Prod.ext (congrArg Prod.fst hxy :)
      ((mono_iff_injective _).1 (inferInstanceAs (Mono (i.app n))) (congrArg Prod.snd hxy :))
  have := h (T ◁ i) (MorphismProperty.monomorphisms.infer_property _)
  have hu : uncurry (u ≫ sectionSpaceι ρ) ≫ ρ = fst T A := by
    rw [← uncurry_natural_right, Category.assoc, pullback.condition, ← Category.assoc,
      uncurry_natural_left, uncurry_curry, whiskerLeft_fst]
  have hfst : u ≫ sectionSpaceι ρ ≫ (ihom T).map p = i ≫ v ≫ fst _ _ := by
    simpa using sq.w =≫ fst _ _
  have hsnd : u ≫ sectionSpaceι ρ ≫ (ihom T).map q = i ≫ v ≫ snd _ _ := by
    simpa using sq.w =≫ snd _ _
  have sq' : CommSq (uncurry (u ≫ sectionSpaceι ρ)) (T ◁ i) (lift ρ (lift p q))
      (lift (fst T B) (lift (uncurry (v ≫ fst _ _)) (uncurry (v ≫ snd _ _)))) := ⟨by
    simp only [comp_lift, hu, whiskerLeft_fst, ← uncurry_natural_left, ← uncurry_natural_right,
      Category.assoc, hfst, hsnd]⟩
  have hl := sq'.fac_right
  have hρ : sq'.lift ≫ ρ = fst T B := by simpa using hl =≫ fst _ _
  refine ⟨⟨⟨pullback.lift (curry sq'.lift) (toUnit B) ?_, ?_, ?_⟩⟩⟩
  · rw [← curry_natural_right, hρ, ← curry_natural_left, whiskerLeft_fst]
  · refine pullback.hom_ext ?_ (toUnit_unique _ _)
    rw [Category.assoc, pullback.lift_fst, ← curry_natural_left, sq'.fac_left, curry_uncurry]
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [sectionValues, lift_fst, comp_lift]
      rw [pullback.lift_fst_assoc, ← curry_natural_right,
        show sq'.lift ≫ p = uncurry (v ≫ fst _ _) by simpa using hl =≫ (snd _ _ ≫ fst _ _),
        curry_uncurry]
    · simp only [sectionValues, lift_snd, comp_lift]
      rw [pullback.lift_fst_assoc, ← curry_natural_right,
        show sq'.lift ≫ q = uncurry (v ≫ snd _ _) by simpa using hl =≫ (snd _ _ ≫ snd _ _),
        curry_uncurry]

variable {W M X : SSet.{0}} {ρ : Y ⟶ T} {p q : Y ⟶ E} {π : W ⟶ T} {a : W ⟶ Y}

/-- **The value at a label, for values of sections of any kind.** Let the values of theories at
the labels be a weak equivalence onto a space `M`, which restricts by `r` to values `F` of the
sections `v` which the theories prescribe, let `F` be a trivial fibration, and let `g` be a weak
equivalence on the pairs of a point of `M` and a section of `W` with the same values.  Then `g` is
a weak equivalence on the theories with a section of `W` over theirs. -/
theorem isWeakEquivalence_value_of_values {N : SSet.{0}} [SSet.KanComplex X] [SSet.KanComplex M]
    [SSet.KanComplex N] [Fibration a] (ha : a ≫ ρ = π) {F : sectionSpace ρ ⟶ N}
    (hF : (MorphismProperty.monomorphisms SSet.{0}).rlp F) (v : X ⟶ sectionSpace ρ) (ev : X ⟶ M)
    (r : M ⟶ N) (w : v ≫ F = ev ≫ r) (hev : Canon.IsWeakEquivalence ev) {g : M ⟶ E}
    (hglue : Canon.IsWeakEquivalence (pullback.fst r (sectionSpaceMap a ha ≫ F) ≫ g)) :
    Canon.IsWeakEquivalence (pullback.snd (sectionSpaceMap a ha) v ≫ ev ≫ g) := by
  have : Fibration F := (fibration_iff _).2 fun _ _ j hj => hF j
    (by
      simp only [J, MorphismProperty.iSup_iff] at hj
      obtain ⟨n, ⟨k⟩⟩ := hj
      exact MorphismProperty.monomorphisms.infer_property _)
  have : SSet.KanComplex (sectionSpace ρ) := isFibrant_of_fibration F
  have : Fibration (sectionSpaceMap a ha) := by
    have sq : IsPullback (sectionSpaceι π) (sectionSpaceMap a ha) ((ihom T).map a)
        (sectionSpaceι ρ) :=
      by simpa using (isPullback_sectionSpace (f := 𝟙 Y) (κ := a) (c := 𝟙 W)
        (IsPullback.of_vert_isIso ⟨by simp⟩) ha).flip
    exact HigherCat.fibration_of_isPullback sq
  have hmap := Canon.IsWeakEquivalence.pullback_map
    (show sectionSpaceMap a ha ≫ F = 𝟙 _ ≫ sectionSpaceMap a ha ≫ F by rw [Category.id_comp]) w
    (.of_isIso (𝟙 (sectionSpace π))) hev (Canon.IsWeakEquivalence.of_rlp hF)
  have h := hmap.comp ((Canon.IsWeakEquivalence.of_isIso
    (pullbackSymmetry (sectionSpaceMap a ha ≫ F) r).hom).comp hglue)
  convert h using 1
  simp [pullback.map, pullback.lift_snd_assoc]

end TangleGeneral.DimensionOne
