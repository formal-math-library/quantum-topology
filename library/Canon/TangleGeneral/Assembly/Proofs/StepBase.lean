import Canon.TangleGeneral.DimensionOne.Proofs.BaseWiring
import Canon.TangleGeneral.DimensionOne.Proofs.PairsOverPoint

/-!
# Evaluation at the origin on pairs with universal caps, in any dimension

The pairs of a map without critical points and caps are chosen by their sections of capped
configurations over the labels of the extrema.  Over an object, the maps without critical points
which are constant there are read by values that may be twisted along the labels: a weak
equivalence onto some space of values, compatible with values of the sections which are a trivial
fibration.  When the value at a label is a weak equivalence on these values glued with universal
sections, evaluation at the origin is one on the chosen pairs.  These are the exports of the
regular theories, of the values of caps and of the gluing that enter the base of a step.

## Main definitions

* `TangleGeneral.RegularValues`: the values over an object and what they have to satisfy.

## Main results

* `TangleGeneral.isWeakEquivalence_base_of_regularValues`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
  HomotopicalAlgebra
open SSet.modelCategoryQuillen
open Canon (mapSpace componentsSubcomplex)
open HigherCat (NUpleSimplicialSpace)
open TangleGeneral.Glued (sectionSpace sectionSpaceι sectionSpaceMap)
open TangleGeneral.DimensionOne (constFibre constFibreι constFibreMap capped familyLabel
  pairsSection sectionClasses)
open TangleGeneral.Local (Diagram)

noncomputable section

namespace TangleGeneral

variable {N : ℕ} {C : NUpleSimplicialSpace.{0} N} {A₀ B₀ B R Q L : Diagram N} {T Y : SSet.{0}}
  {a : B₀ ⟶ A₀} {b : B₀ ⟶ B} (p : pushout a b ⟶ R) (att : Q ⋙ tensorRight T ⟶ R) (i : Q ⟶ L)
  {ρ : Y ⟶ T} (β : Y ⟶ mapSpace Q (Canon.InjectiveReplacement.obj C))
  (P : Set (SSet.π₀ (capped β (mapSpace.precomp i (Canon.InjectiveReplacement.obj C)))))
  (v : mapSpace R (Canon.InjectiveReplacement.obj C) ⟶ sectionSpace ρ)

/-- **Values over an object** of the maps without critical points and of their sections. -/
structure RegularValues (x : C.Obj) where
  /-- The configurations over the object. -/
  configurations : SSet.{0}
  /-- They are over the labels. -/
  label : configurations ⟶ T
  /-- They are configurations. -/
  incl : configurations ⟶ Y
  /-- Over the labels. -/
  incl_label : incl ≫ ρ = label
  /-- The sections over the object which the maps prescribe. -/
  sections : constFibre (pushout.inl a b ≫ p) x ⟶ sectionSpace label
  /-- They are those of the maps. -/
  sections_incl : sections ≫ sectionSpaceMap incl incl_label =
    constFibreι (pushout.inl a b ≫ p) x ≫ v
  /-- The values of the maps. -/
  values : SSet.{0}
  /-- The values of the sections. -/
  sectionValues : SSet.{0}
  /-- The values are a Kan complex. -/
  kanComplex_values : SSet.KanComplex values
  /-- So are those of the sections. -/
  kanComplex_sectionValues : SSet.KanComplex sectionValues
  /-- The values of sections. -/
  toSectionValues : sectionSpace label ⟶ sectionValues
  /-- They are a trivial fibration. -/
  rlp_toSectionValues : (MorphismProperty.monomorphisms SSet.{0}).rlp toSectionValues
  /-- The values of maps. -/
  toValues : constFibre (pushout.inl a b ≫ p) x ⟶ values
  /-- They are a weak equivalence. -/
  isWeakEquivalence_toValues : Canon.IsWeakEquivalence toValues
  /-- The values of maps restrict to values of sections. -/
  restrict : values ⟶ sectionValues
  /-- Compatibly. -/
  toValues_restrict : sections ≫ toSectionValues = toValues ≫ restrict
  /-- The value at the label of the origin. -/
  valueAt : values ⟶ constFibre b x
  /-- It is the value at the attached cell. -/
  toValues_valueAt : toValues ≫ valueAt = constFibreMap (g := pushout.inl a b ≫ p) (g' := b) a
    (pushout.inr a b ≫ p)
    (by rw [← Category.assoc, ← pushout.condition, Category.assoc]) x
  /-- It is a weak equivalence on values glued with universal sections. -/
  isWeakEquivalence_glued :
    let P' := SSet.mapπ₀ (pullback.map (incl ≫ β) (mapSpace.precomp i _) β (mapSpace.precomp i _)
      incl (𝟙 _) (𝟙 _) (by simp) (by simp)) ⁻¹' P
    Canon.IsWeakEquivalence (pullback.fst restrict (sectionSpaceMap
      (π := familyLabel label (incl ≫ β)
        (mapSpace.precomp i (Canon.InjectiveReplacement.obj C)) P') (ρ := label)
      ((componentsSubcomplex (capped (incl ≫ β)
        (mapSpace.precomp i (Canon.InjectiveReplacement.obj C))) P').ι ≫ pullback.fst _ _)
          (Category.assoc _ _ _) ≫ toSectionValues) ≫ valueAt)

variable {β P v}

/-- **Evaluation at the origin on pairs with universal caps.** Over a levelwise contractible base,
if at every object there are values of the maps without critical points, restriction to the base
with the cell attached is a weak equivalence on the pairs whose capped configurations lie in
`P`. -/
theorem isWeakEquivalence_base_of_regularValues [Mono (pushout.inl a b)] [Mono i]
    [Mono (pushout.inl a b ≫ p)] (hC : ∀ d, SSet.KanComplex (C.obj d))
    (hA₀ : ∀ d, HigherCat.IsWeakEquivalence (toUnit (A₀.obj d)))
    (hv : v ≫ sectionSpaceι ρ ≫ (ihom T).map β =
      mapSpace.precomp att (Canon.InjectiveReplacement.obj C) ≫ (Local.tensorMapIso Q _ T).hom)
    (h : ∀ x : C.Obj, RegularValues p i β P v x) :
    Canon.IsWeakEquivalence ((componentsSubcomplex _ (SSet.mapπ₀ (pairsSection i hv) ⁻¹'
        sectionClasses (pullback.fst β _ ≫ ρ) P)).ι ≫
      pullback.fst _ _ ≫ mapSpace.precomp p (Canon.InjectiveReplacement.obj C)) := by
  have hZ := Canon.InjectiveReplacement.isInjectivelyFibrant hC
  have := Local.mono_whiskerRight i T
  refine DimensionOne.isWeakEquivalence_pairs_of_strictFibres att _ hC hA₀ p _ fun x ↦ ?_
  obtain ⟨Y', ρ', e, he, v', hι, M, N', _, _, F, hF, ev, hev, r, w, g, hval, hglue⟩ := h x
  have := DimensionOne.kanComplex_constFibre (x := x) hC (pushout.inl a b ≫ p)
  have key := DimensionOne.isWeakEquivalence_value_of_values_pairs hZ P hv
    (v' := v') (ι := constFibreι (pushout.inl a b ≫ p) x) (a := e)
    (f' := constFibreι (pushout.inl a b ≫ p) x ≫ mapSpace.precomp att _)
    (by rw [Functor.map_comp, ← Category.assoc (sectionSpaceι ρ'),
      ← Glued.sectionSpaceMap_ι e he, Category.assoc, reassoc_of% hι, hv, Category.assoc])
    rfl he hι hF ev r w hev hglue
  rw [hval] at key
  convert key using 4 <;> simp [DimensionOne.pairsι, pullback.map]

end TangleGeneral
