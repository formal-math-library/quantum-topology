import Canon.TangleGeneral.DimensionOne.Proofs.UniversalExtensions

/-!
# Extension over the universal components of a cell and a path of cells

Let a cell and then a path of cells be attached with the same parameters, the boundary of the
second read up to homotopy from configurations with a filler of the first.  If one fibre of pairs
of fillers in each of some chosen components is contractible, as at aligned parameters over units
of adjunctions, then maps with configurations in these extend along both steps.  Every map out of
the second step has universal configurations: in the components of those with a pair of fillers.

## Main results

* `TangleGeneral.DimensionOne.extendsOver_birthPath`
* `TangleGeneral.DimensionOne.mk_mem_classesOver_birthPath`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra
open CartesianMonoidalCategory (toUnit)
open SSet.modelCategoryQuillen
open Canon (mapSpace componentsSubcomplex IsInjectivelyFibrant)
open TangleGeneral.Local (classesOver ExtendsOver)
open TangleGeneral.Values (sectionsThrough configurationFiller)

noncomputable section

namespace TangleGeneral.DimensionOne

variable {J : Type} [SmallCategory J] {Z V A B W R D Y : J ⥤ SSet.{0}} {S Q : SSet.{0}}
  {b : A ⋙ tensorRight S ⟶ V} {i : A ⟶ B} {c : B ⋙ tensorRight S ⟶ W} {j : V ⟶ W}
  (w₁ : b ≫ j = Functor.whiskerRight i (tensorRight S) ≫ c)
  {r : R ⟶ D} {ρ : R ⋙ tensorRight S ⟶ W} {d : D ⋙ tensorRight S ⟶ Y} {t : W ⟶ Y}
  (w₂ : ρ ≫ t = Functor.whiskerRight r (tensorRight S) ≫ d)
  {β : Q ⟶ mapSpace A Z} (e : S ⊗ mapSpace V Z ⟶ Q)
  (he : e ≫ β = mapSpace.tensorEquiv A Z S _ (mapSpace.precomp b Z))
  (φ : pullback β (mapSpace.precomp i Z) ⟶ mapSpace R Z)

/-- The configurations with a pair of fillers, over their configurations. -/
abbrev pairFillers (r : R ⟶ D) : pullback φ (mapSpace.precomp r Z) ⟶ Q :=
  pullback.fst φ (mapSpace.precomp r Z) ≫ pullback.fst β (mapSpace.precomp i Z)

/-- The maps all of whose configurations are universal: in the components of those with a pair of
fillers. -/
abbrev universalMaps (r : R ⟶ D) : Set (SSet.π₀ (mapSpace V Z)) :=
  sectionsThrough e (Set.range (SSet.mapπ₀ (pairFillers φ r)))

include w₂ in
/-- **Extension along a cell and a path of cells over chosen components**, from one contractible
fibre of pairs in each of them. -/
theorem extendsOver_birthPath [SSet.KanComplex S] [SSet.KanComplex Q] [Mono i] [Mono r] [Mono j]
    [Mono t] (hZ : IsInjectivelyFibrant Z)
    (he₁ : Canon.IsWeakEquivalence (mapSpace.precomp (pushout.desc j c w₁) Z))
    (he₂ : Canon.IsWeakEquivalence (mapSpace.precomp (pushout.desc t d w₂) Z))
    (hφ : Canon.IsHomotopic
      ((mapSpace.tensorEquiv R Z S _).symm (configurationFiller w₁ e he ≫ φ))
      (mapSpace.precomp ρ Z))
    (P : Set (SSet.π₀ Q))
    (h : ∀ q : Q _⦋0⦌, SSet.π₀.mk q ∈ P → ∃ a : Q _⦋0⦌, SSet.π₀.mk q = SSet.π₀.mk a ∧
      HigherCat.IsWeakEquivalence
        (toUnit (pullback (pairFillers φ r) (SSet.const (X := Δ[0]) a)))) :
    ExtendsOver Z (sectionsThrough e P) (j ≫ t) := by
  have := Canon.mapSpace.fibration_precomp i hZ
  have := Canon.mapSpace.fibration_precomp r hZ
  have := Canon.fibration_pullback_fst β (mapSpace.precomp i Z)
  have := Canon.fibration_pullback_fst φ (mapSpace.precomp r Z)
  exact Values.extendsOver_sectionsThrough w₁ w₂ e he hZ he₁ he₂ hφ
    (.of_rlp (rlp_pullback_snd_components (pairFillers φ r) P h))

include w₂ in
/-- **Every map out of the second step has universal configurations.** -/
theorem mk_mem_classesOver_birthPath [Mono r] (hZ : IsInjectivelyFibrant Z)
    (hφ : Canon.IsHomotopic
      ((mapSpace.tensorEquiv R Z S _).symm (configurationFiller w₁ e he ≫ φ))
      (mapSpace.precomp ρ Z))
    (y : (mapSpace Y Z) _⦋0⦌) :
    SSet.π₀.mk y ∈ classesOver Z (j ≫ t) (universalMaps e φ r) :=
  Values.mk_mem_classesOver_sectionsThrough w₁ w₂ e he hZ hφ subset_rfl y

end TangleGeneral.DimensionOne
