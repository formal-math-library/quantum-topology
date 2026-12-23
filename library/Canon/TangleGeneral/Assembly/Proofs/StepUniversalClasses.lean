import Canon.TangleGeneral.Assembly.Proofs.StepTwisted
import Canon.TangleGeneral.DimensionOne.Proofs.UniversalExtensions

/-!
# Universal configurations over an object, read at a point

A step chooses the capped configurations all of whose lifts to the parameters of the first pairs
have unit data: intersections of components below classes.  Pulled back along a map of
configurations over the labels they are the components below the pulled back classes, and a
configuration over a point, with a cap, is universal exactly when all its lifts are in the
classes.

## Main results

* `TangleGeneral.DimensionOne.mk_mem_classesBelow_iff`,
  `TangleGeneral.DimensionOne.preimage_classesBelow_of_isPullback`
* `TangleGeneral.RegularValues.mk_mem_universalOver_iInter_iff`,
  `TangleGeneral.RegularValues.mk_mem_cappedAt_universalOver_iInter_iff`: at a point.
-/

open CategoryTheory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen
open Canon (mapSpace)
open HigherCat (NUpleSimplicialSpace)
open TangleGeneral.Local (Diagram)
open TangleGeneral.DimensionOne (capped cappedAt classesBelow)

noncomputable section

namespace TangleGeneral.DimensionOne

variable {Q C : SSet.{0}} [SSet.KanComplex C] (χ : Q ⟶ C) [Fibration χ]

/-- A vertex is below `E` exactly when all vertices over it are in `E`. -/
theorem mk_mem_classesBelow_iff (E : Set (SSet.π₀ Q)) (y : C _⦋0⦌) :
    SSet.π₀.mk y ∈ classesBelow χ E ↔ ∀ x, χ.app (op ⦋0⦌) x = y → SSet.π₀.mk x ∈ E := by
  refine ⟨fun h x hx ↦ preimage_classesBelow_subset χ E ?_, fun h ⟨c, hc, hcy⟩ ↦ ?_⟩
  · rwa [Set.mem_preimage, SSet.mapπ₀_mk, hx]
  · obtain ⟨x, rfl, hx⟩ := exists_mk_eq_and_app_eq χ c hcy
    exact hc (h x hx)

/-- **Components below classes pull back** along a base change of a fibration. -/
theorem preimage_classesBelow_of_isPullback {Q' C' : SSet.{0}} {μ : Q' ⟶ Q} {χ' : Q' ⟶ C'}
    {m : C' ⟶ C} (sq : IsPullback μ χ' χ m) (E : Set (SSet.π₀ Q)) :
    SSet.mapπ₀ m ⁻¹' classesBelow χ E = classesBelow χ' (SSet.mapπ₀ μ ⁻¹' E) := by
  ext c
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective c
  rw [Set.mem_preimage, SSet.mapπ₀_mk, mk_mem_classesBelow_iff]
  constructor
  · rintro h ⟨c', hc', hcy⟩
    obtain ⟨x', rfl⟩ := SSet.π₀.mk_surjective c'
    refine hc' (preimage_classesBelow_subset χ E ?_)
    rw [Set.mem_preimage, SSet.mapπ₀_mk, SSet.mapπ₀_mk, ← NatTrans.comp_app_apply, sq.w,
      NatTrans.comp_app_apply, ← SSet.mapπ₀_mk m, ← SSet.mapπ₀_mk χ', hcy, SSet.mapπ₀_mk,
      mk_mem_classesBelow_iff]
    exact h
  · intro h x hx
    have w : SSet.const (X := Δ[0]) x ≫ χ = SSet.const (X := Δ[0]) y ≫ m := by
      rw [SSet.const_comp, SSet.const_comp, hx]
    let x' := SSet.yonedaEquiv (sq.lift _ _ w)
    have hfst : μ.app (op ⦋0⦌) x' = x := by
      rw [← SSet.yonedaEquiv_comp, sq.lift_fst, SSet.yonedaEquiv_const]
    have hsnd : χ'.app (op ⦋0⦌) x' = y := by
      rw [← SSet.yonedaEquiv_comp, sq.lift_snd, SSet.yonedaEquiv_const]
    by_contra hx'
    refine h ⟨SSet.π₀.mk x', ?_, by rw [SSet.mapπ₀_mk, hsnd]⟩
    rwa [Set.mem_compl_iff, Set.mem_preimage, SSet.mapπ₀_mk, hfst]

end TangleGeneral.DimensionOne

namespace TangleGeneral.RegularValues

variable {N : ℕ} {C : NUpleSimplicialSpace.{0} N} {Q L : Diagram N} {T Y Conf : SSet.{0}}
  [SSet.KanComplex Y] {i : Q ⟶ L}
  [Fibration (mapSpace.precomp i (Canon.InjectiveReplacement.obj C))] {ρ : Y ⟶ T}
  {β : Y ⟶ mapSpace Q (Canon.InjectiveReplacement.obj C)} {label : Conf ⟶ T} (incl : Conf ⟶ Y)
  (hincl : incl ≫ ρ = label) {ι : Type*} {S : ι → SSet.{0}} (f : ∀ a, S a ⟶ T)
  [∀ a, Fibration (f a)]
  (E : ∀ a, Set (SSet.π₀ (pullback (f a)
    (pullback.fst β (mapSpace.precomp i (Canon.InjectiveReplacement.obj C)) ≫ ρ) : SSet.{0})))

/-- A configuration with a cap over an object is universal exactly when all its lifts are in the
classes. -/
theorem mk_mem_universalOver_iInter_iff
    (z : (capped (incl ≫ β) (mapSpace.precomp i (Canon.InjectiveReplacement.obj C))) _⦋0⦌) :
    SSet.π₀.mk z ∈ universalOver incl (⋂ a, classesBelow (pullback.snd (f a) _) (E a)) ↔
      ∀ a, ∀ x, (pullback.snd (f a) _).app (op ⦋0⦌) x =
        (pullback.map (incl ≫ β) (mapSpace.precomp i _) β (mapSpace.precomp i _) incl (𝟙 _) (𝟙 _)
          (by simp) (by simp)).app (op ⦋0⦌) z → SSet.π₀.mk x ∈ E a := by
  have := Canon.fibration_pullback_fst β (mapSpace.precomp i (Canon.InjectiveReplacement.obj C))
  have : SSet.KanComplex (capped β (mapSpace.precomp i (Canon.InjectiveReplacement.obj C))) :=
    isFibrant_of_fibration (pullback.fst β _)
  rw [Set.mem_preimage, SSet.mapπ₀_mk, Set.mem_iInter]
  refine forall_congr' fun a ↦ ?_
  have := Canon.fibration_pullback_snd (f a)
    (pullback.fst β (mapSpace.precomp i (Canon.InjectiveReplacement.obj C)) ≫ ρ)
  exact DimensionOne.mk_mem_classesBelow_iff _ _ _

/-- **Universality at a point of the band**: a configuration over a label with a cap is universal
exactly when all its lifts are in the classes. -/
theorem mk_mem_cappedAt_universalOver_iInter_iff (t : T _⦋0⦌)
    (z : (pullback (pullback.fst label (SSet.const (X := Δ[0]) t) ≫ incl ≫ β)
      (mapSpace.precomp i (Canon.InjectiveReplacement.obj C)) : SSet.{0}) _⦋0⦌) :
    SSet.π₀.mk z ∈ SSet.mapπ₀ (cappedAt label (incl ≫ β) (mapSpace.precomp i _) t) ⁻¹'
        universalOver incl (⋂ a, classesBelow (pullback.snd (f a) _) (E a)) ↔
      ∀ a, ∀ x, (pullback.snd (f a) _).app (op ⦋0⦌) x =
        (cappedAt label (incl ≫ β) (mapSpace.precomp i _) t ≫
          pullback.map (incl ≫ β) (mapSpace.precomp i _) β (mapSpace.precomp i _) incl (𝟙 _) (𝟙 _)
            (by simp) (by simp)).app (op ⦋0⦌) z → SSet.π₀.mk x ∈ E a := by
  rw [Set.mem_preimage, SSet.mapπ₀_mk, mk_mem_universalOver_iInter_iff incl f E]
  simp only [NatTrans.comp_app_apply]

end TangleGeneral.RegularValues

end
