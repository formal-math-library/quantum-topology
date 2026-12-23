import Canon.TangleGeneral.Values.Proofs.BirthPath.Unit

/-!
# Values on the boundary of the paths from a shape

Let the boundary `R` of the paths be the part `R₁` at the far end with the cell attached at the
near one, and lie in a shape `K` locally made of two halves.  When the far part lies in the halves
and the near cell in a piece `N` of the shape, itself local over its part `N₀` in the halves, the
value on `R` of a family on `K` is, up to homotopy, that of any value on `N` agreeing on `N₀`,
with the given values at the far end.

## Main results

* `TangleGeneral.DimensionOne.isHomotopic_precomp_withFarEnd`
* `TangleGeneral.DimensionOne.isHomotopic_precomp_fillersMap`: the same for a box of the piece.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen
open Canon (mapSpace IsInjectivelyFibrant)
open TangleGeneral.Values (withFarEnd withFarEnd_far withFarEnd_near fillersAt fillersMap)

noncomputable section

namespace TangleGeneral.DimensionOne

variable {J : Type} [SmallCategory J] {Z O B R₁ R K N₀ N : J ⥤ SSet.{0}} {i₀ : O ⟶ B}
  {bd : O ⟶ R₁} {r₁ : R₁ ⟶ R} {cell : B ⟶ R}

/-- **Values with a given far end.**  The value `q` on the shape restricts to `r` as the value
`ω` on the piece at the near end, with `c` at the far one. -/
theorem isHomotopic_precomp_withFarEnd (hZ : IsInjectivelyFibrant Z)
    (sq : IsPushout bd i₀ r₁ cell) {n₀ : N₀ ⟶ N} [Mono n₀]
    (hn₀ : Canon.IsWeakEquivalence (mapSpace.precomp n₀ Z)) (n : N ⟶ K) (ν : B ⟶ N)
    {r : R ⟶ K} (hν : cell ≫ r = ν ≫ n) (ν₀ : O ⟶ N₀) (hν₀ : i₀ ≫ ν = ν₀ ≫ n₀)
    {L : SSet.{0}} (q : L ⟶ mapSpace K Z) {c : (mapSpace R₁ Z) _⦋0⦌}
    (hc : q ≫ mapSpace.precomp (r₁ ≫ r) Z = SSet.const c) (ω : L ⟶ mapSpace N Z)
    (hω : ω ≫ mapSpace.precomp n₀ Z = q ≫ mapSpace.precomp (n₀ ≫ n) Z)
    {read : L ⟶ pullback (mapSpace.precomp i₀ Z)
      (SSet.const (X := Δ[0]) ((mapSpace.precomp bd Z).app _ c))}
    (hread : read ≫ pullback.fst _ _ = ω ≫ mapSpace.precomp ν Z) :
    Canon.IsHomotopic (q ≫ mapSpace.precomp r Z) (read ≫ withFarEnd sq c) := by
  have := Canon.mapSpace.fibration_precomp n₀ hZ
  have := Canon.mapSpace.kanComplex (X := N₀) hZ
  let d := ω ≫ mapSpace.precomp n₀ Z
  let P := pullback (mapSpace.precomp n₀ Z) d
  have hsnd : (MorphismProperty.monomorphisms SSet.{0}).rlp
      (pullback.snd (mapSpace.precomp n₀ Z) d) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ d) hn₀.rlp_of_fibration
  let v : L ⟶ P := pullback.lift ω (𝟙 L) (Category.id_comp _).symm
  let v' : L ⟶ P := pullback.lift (q ≫ mapSpace.precomp n Z) (𝟙 L) (by
    rw [Category.assoc, ← Canon.mapSpace.precomp_comp, Category.id_comp]
    exact hω.symm)
  have hv : Canon.IsHomotopic v' v :=
    Canon.isHomotopic_of_rlp hsnd ((pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm)
  have hd : d ≫ mapSpace.precomp ν₀ Z = SSet.const ((mapSpace.precomp bd Z).app _ c) := by
    calc d ≫ mapSpace.precomp ν₀ Z
        = q ≫ mapSpace.precomp (ν₀ ≫ n₀ ≫ n) Z := by
          simp only [d, hω, Category.assoc, ← Canon.mapSpace.precomp_comp]
      _ = q ≫ mapSpace.precomp (bd ≫ r₁ ≫ r) Z := by
          rw [← reassoc_of% hν₀, ← hν, reassoc_of% sq.w]
      _ = _ := by rw [Canon.mapSpace.precomp_comp, reassoc_of% hc, SSet.const_comp]
  -- values on the piece over the given ones give fillers of the near end
  let Φ : P ⟶ pullback (mapSpace.precomp i₀ Z)
      (SSet.const (X := Δ[0]) ((mapSpace.precomp bd Z).app _ c)) :=
    pullback.lift (pullback.fst _ _ ≫ mapSpace.precomp ν Z)
      (SSet.stdSimplex.isTerminalObj₀.from P) (by
        rw [Category.assoc, ← Canon.mapSpace.precomp_comp, hν₀, Canon.mapSpace.precomp_comp,
          reassoc_of% pullback.condition, hd, SSet.comp_const, SSet.comp_const])
  have h : v ≫ Φ = read := by
    refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    simp only [v, Φ, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, hread]
  have h' : v' ≫ Φ ≫ withFarEnd sq c = q ≫ mapSpace.precomp r Z := by
    refine (Canon.mapSpace.isPullback_precomp sq Z).hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, withFarEnd_far, SSet.comp_const, SSet.comp_const,
        Category.assoc, ← Canon.mapSpace.precomp_comp, hc]
    · rw [Category.assoc, Category.assoc, withFarEnd_near, Category.assoc,
        ← Canon.mapSpace.precomp_comp, hν]
      simp only [v', Φ, pullback.lift_fst, pullback.lift_fst_assoc, Category.assoc,
        ← Canon.mapSpace.precomp_comp]
  rw [← h, ← h', Category.assoc]
  exact hv.postcomp _

/-- **Values with a given far end, through a box.**  When the cell is a box `b` of a diagram `P`
along the piece, and `long` reads in that box maps `g` out of `P` which agree with `q` on `N₀`, the
value `q` restricts to `r` as the box with `c` at the far end. -/
theorem isHomotopic_precomp_fillersMap (hZ : IsInjectivelyFibrant Z)
    (sq : IsPushout bd i₀ r₁ cell) {A' C P : J ⥤ SSet.{0}} {i' : A' ⟶ C} {eO : O ⟶ A'}
    {eC : B ⟶ C} (w₀ : eO ≫ i' = i₀ ≫ eC) {x : (mapSpace A' Z) _⦋0⦌}
    {c : (mapSpace R₁ Z) _⦋0⦌}
    (hc₀ : (mapSpace.precomp eO Z).app _ x = (mapSpace.precomp bd Z).app _ c)
    {n₀ : N₀ ⟶ N} [Mono n₀] (hn₀ : Canon.IsWeakEquivalence (mapSpace.precomp n₀ Z)) (n : N ⟶ K)
    (ν : B ⟶ N) {r : R ⟶ K} (hν : cell ≫ r = ν ≫ n) (ν₀ : O ⟶ N₀) (hν₀ : i₀ ≫ ν = ν₀ ≫ n₀)
    {b : C ⟶ P} (m : N ⟶ P) (hm : ν ≫ m = eC ≫ b) {L : SSet.{0}} (g : L ⟶ mapSpace P Z)
    {long : L ⟶ pullback (mapSpace.precomp i' Z) (SSet.const (X := Δ[0]) x)}
    (hlong : long ≫ pullback.fst _ _ = g ≫ mapSpace.precomp b Z)
    (q : L ⟶ mapSpace K Z) (hc : q ≫ mapSpace.precomp (r₁ ≫ r) Z = SSet.const c)
    (hq : g ≫ mapSpace.precomp (n₀ ≫ m) Z = q ≫ mapSpace.precomp (n₀ ≫ n) Z) :
    Canon.IsHomotopic (q ≫ mapSpace.precomp r Z) (long ≫ fillersMap w₀ hc₀ ≫ withFarEnd sq c) := by
  rw [← Category.assoc long]
  refine isHomotopic_precomp_withFarEnd hZ sq hn₀ n ν hν ν₀ hν₀ q hc
    (g ≫ mapSpace.precomp m Z) ?_ ?_
  · rw [Category.assoc, ← Canon.mapSpace.precomp_comp, hq]
  · rw [Category.assoc, Category.assoc, fillersMap, pullback.map, pullback.lift_fst,
      reassoc_of% hlong, ← Canon.mapSpace.precomp_comp, ← Canon.mapSpace.precomp_comp, hm]

end TangleGeneral.DimensionOne
