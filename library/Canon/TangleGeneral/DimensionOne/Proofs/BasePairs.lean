import Canon.TangleGeneral.DimensionOne.Proofs.BaseWiring
import Canon.TangleGeneral.DimensionOne.Proofs.PairsOverPoint

/-!
# Pairs over a point with universal configurations

Let maps out of a diagram prescribe sections of configurations, and let those constant at an
object on the base prescribe sections of configurations with values at two ends in the maps out
of the attached cell that are constant at the object on its boundary.  When their values at labels
glue, the value at the cell is a weak equivalence on the pairs over the object with all their
capped configurations in chosen components.

## Main results

* `TangleGeneral.DimensionOne.isWeakEquivalence_strictPairs`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
  HomotopicalAlgebra
open SSet.modelCategoryQuillen
open Canon (mapSpace componentsSubcomplex)
open HigherCat (NUpleSimplicialSpace)
open TangleGeneral.Glued

noncomputable section

namespace TangleGeneral.DimensionOne

variable {N : ℕ} {C : NUpleSimplicialSpace.{0} N}

variable {A₀ R B₀ B A L : Local.Diagram N} {T Y Y' M : SSet.{0}} {ρ : Y ⟶ T} {ρ' : Y' ⟶ T}
  {vR : A ⋙ tensorRight T ⟶ R} {i : A ⟶ L}
  {v : mapSpace R (Canon.InjectiveReplacement.obj C) ⟶ sectionSpace ρ}
  {β : Y ⟶ mapSpace A (Canon.InjectiveReplacement.obj C)} {a : Y' ⟶ Y}

/-- **Pairs over an object with universal configurations.**  Let `v` be the sections prescribed
by maps out of `R` and `v'` those of the maps constant at `x` on the base.  If the values of the
latter at labels are a weak equivalence compatible with the sections, the values at both ends are
a trivial fibration on configurations and the values at labels glue to the values at the cell,
then the value at the cell is a weak equivalence on the pairs over `x` whose capped configurations
are all in `P`. -/
theorem isWeakEquivalence_strictPairs (hC : ∀ d, SSet.KanComplex (C.obj d)) [Mono i]
    (hv : v ≫ sectionSpaceι ρ ≫ (ihom T).map β =
      mapSpace.precomp vR (Canon.InjectiveReplacement.obj C) ≫ (Local.tensorMapIso A _ T).hom)
    (P : Set (SSet.π₀ (capped β (mapSpace.precomp i (Canon.InjectiveReplacement.obj C)))))
    (x : C.Obj) {g₀ : A₀ ⟶ R} [Mono g₀] {b : B₀ ⟶ B} [Mono b] {c : B₀ ⟶ A₀} {f : B ⟶ R}
    (hcell : b ≫ f = c ≫ g₀)
    {v' : constFibre g₀ x ⟶ sectionSpace ρ'} (ha : a ≫ ρ = ρ')
    (hι : v' ≫ sectionSpaceMap a ha = constFibreι g₀ x ≫ v)
    {p q : Y' ⟶ constFibre b x}
    (hY : (MorphismProperty.monomorphisms SSet.{0}).rlp (lift ρ' (lift p q))) [SSet.KanComplex M]
    (ev : constFibre g₀ x ⟶ M)
    (r : M ⟶ (ihom T).obj (constFibre b x) ⊗ (ihom T).obj (constFibre b x))
    (w : v' ≫ sectionValues ρ' p q = ev ≫ r) (hev : Canon.IsWeakEquivalence ev)
    {g : M ⟶ constFibre b x} (hg : ev ≫ g = constFibreMap c f hcell x)
    (hglue : let P' := SSet.mapπ₀ (pullback.map (a ≫ β) (mapSpace.precomp i _) β
        (mapSpace.precomp i _) a (𝟙 _) (𝟙 _) (by simp) (by simp)) ⁻¹' P
      Canon.IsWeakEquivalence (pullback.fst r (sectionValues
        (familyLabel ρ' (a ≫ β) (mapSpace.precomp i _) P')
        (familyFst p (a ≫ β) (mapSpace.precomp i _) P')
        (familySnd q (a ≫ β) (mapSpace.precomp i _) P')) ≫ g)) :
    Canon.IsWeakEquivalence ((componentsSubcomplex _
      (SSet.mapπ₀ (pairsι x g₀ vR (Functor.whiskerRight i (tensorRight T))) ⁻¹'
        (SSet.mapπ₀ (pairsSection i hv) ⁻¹'
          sectionClasses (pullback.fst β (mapSpace.precomp i _) ≫ ρ) P))).ι ≫
      pullback.fst _ _ ≫ constFibreMap c f hcell x) := by
  have := kanComplex_constFibre x hC g₀
  have := kanComplex_constFibre x hC b
  have hv' : v' ≫ sectionSpaceι ρ' ≫ (ihom T).map (a ≫ β) =
      (constFibreι g₀ x ≫ mapSpace.precomp vR (Canon.InjectiveReplacement.obj C)) ≫
        (Local.tensorMapIso A _ T).hom := by
    rw [Category.assoc, ← hv, ← reassoc_of% hι, sectionSpaceMap_ι_assoc, Functor.map_comp]
  have h := isWeakEquivalence_value_of_pairs
    (Canon.InjectiveReplacement.isInjectivelyFibrant hC) P hv hv' rfl ha hι hY ev r w hev hglue
  rw [hg] at h
  convert h using 4
  all_goals
    congr 2

end TangleGeneral.DimensionOne
