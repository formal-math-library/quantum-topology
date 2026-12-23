import Canon.Bridge.Proofs.HigherCat.WeakEquivalence
import Canon.CobordismLow.DimensionTwo.Proofs.Assembly.CapPairs
import Canon.Lemmas.HigherCat.Contractible
import Canon.Lemmas.HigherCat.EmbeddingFibre
import Canon.TangleGeneral.Local.Proofs.Extension

/-!
# Pairs of fillers over one configuration

Let `R` be the boundary of a cell of paths and `R₁` its side with the far end, whose inclusion in
the paths is seen as an equivalence.  A map into the values on `R` which is fixed on `R₁` has then
contractible lifts to paths exactly as far as it carries all fillers of the near end.  So the
pairs of fillers over one configuration form a contractible space as soon as, up to homotopy, the
fillers of the first cell give the fillers of the near end by a weak equivalence.

## Main definitions

* `TangleGeneral.Values.fillersAt`: the fillers over one configuration.

## Main results

* `TangleGeneral.Values.isWeakEquivalence_toUnit_pullback_of_isHomotopic`: invariance under
  homotopy.
* `TangleGeneral.Values.isWeakEquivalence_toUnit_pullback_of_reading`: fixed on the far end.
* `TangleGeneral.Values.isWeakEquivalence_toUnit_pairs_fibre`: the fibre of the pairs.
-/

open CategoryTheory Simplicial Opposite Limits HomotopicalAlgebra
open CartesianMonoidalCategory (toUnit toUnit_unique)
open SSet.modelCategoryQuillen
open Canon (mapSpace componentsSubcomplex IsInjectivelyFibrant)

noncomputable section

namespace TangleGeneral.Values

/-- Homotopic maps have contractible fibre products with a fibration at the same time. -/
theorem isWeakEquivalence_toUnit_pullback_of_isHomotopic {G M E : SSet.{0}} [SSet.KanComplex G]
    [SSet.KanComplex M] {f g : G ⟶ M} (h : Canon.IsHomotopic f g) (p : E ⟶ M) [Fibration p]
    (hg : HigherCat.IsWeakEquivalence (toUnit (pullback g p))) :
    HigherCat.IsWeakEquivalence (toUnit (pullback f p)) := by
  have huniv (f₀ : G ⟶ M) : IsIso (CobordismLow.Local.capPairs f₀ p Set.univ).ι :=
    Local.isIso_componentsSubcomplex_ι fun _ ↦ Set.mem_univ _
  have := huniv f
  have := huniv g
  have h₁ : Canon.IsWeakEquivalence ((CobordismLow.Local.capPairs g p Set.univ).ι ≫
      pullback.fst g p ≫ toUnit G) :=
    (Canon.IsWeakEquivalence.of_isIso _).comp
      ((toUnit_unique (pullback.fst g p ≫ toUnit G) (toUnit _)) ▸
        (HigherCat.Bridge.isWeakEquivalence_iff _).2 hg)
  have h₂ := CobordismLow.Local.isWeakEquivalence_components_pullback_of_isHomotopic h p Set.univ h₁
  rw [toUnit_unique (pullback.fst f p ≫ toUnit G) (toUnit _)] at h₂
  exact (HigherCat.Bridge.isWeakEquivalence_iff _).1
    ((Canon.IsWeakEquivalence.comp_iff_right (.of_isIso _)).1 h₂)

variable {J : Type} [SmallCategory J] {Z O B R₁ R D : J ⥤ SSet.{0}} {i₀ : O ⟶ B} {bd : O ⟶ R₁}
  {r₁ : R₁ ⟶ R} {cell : B ⟶ R} (sq : IsPushout bd i₀ r₁ cell) {r : R ⟶ D}

include sq in
/-- **Fixed on the far end.**  Values on the boundary of the paths which are fixed on `R₁` and
give all fillers of the near end lift to paths in a contractible space. -/
theorem isWeakEquivalence_toUnit_pullback_of_reading (hZ : IsInjectivelyFibrant Z) [Mono r₁]
    [Mono r] (hloc : Canon.IsWeakEquivalence (mapSpace.precomp (r₁ ≫ r) Z))
    {G : SSet.{0}} [SSet.KanComplex G] {ψ : G ⟶ mapSpace R Z} {c : (mapSpace R₁ Z) _⦋0⦌}
    (hc : ψ ≫ mapSpace.precomp r₁ Z = SSet.const c)
    {read : G ⟶ pullback (mapSpace.precomp i₀ Z)
      (SSet.const (X := Δ[0]) ((mapSpace.precomp bd Z).app _ c))}
    (hread : Canon.IsWeakEquivalence read)
    (hfst : read ≫ pullback.fst _ _ = ψ ≫ mapSpace.precomp cell Z) :
    HigherCat.IsWeakEquivalence (toUnit (pullback ψ (mapSpace.precomp r Z))) := by
  have := Canon.mapSpace.kanComplex (X := R₁) hZ
  have := Canon.kanComplex_point.{0}
  have := Canon.mapSpace.fibration_precomp r hZ
  have := Canon.mapSpace.fibration_precomp r₁ hZ
  have := Canon.mapSpace.fibration_precomp (r₁ ≫ r) hZ
  -- the values with given far end are the fillers of the near one
  let R₀ := pullback (mapSpace.precomp r₁ Z) (SSet.const (X := Δ[0]) c)
  have := Canon.fibration_pullback_snd (mapSpace.precomp r₁ Z) (SSet.const (X := Δ[0]) c)
  have : SSet.KanComplex R₀ := isFibrant_of_fibration (pullback.snd _ _)
  let ψ₀ : G ⟶ R₀ := pullback.lift ψ (SSet.stdSimplex.isTerminalObj₀.from G)
    (by rw [hc, SSet.comp_const])
  let k := ((IsPullback.of_hasPullback (mapSpace.precomp r₁ Z)
    (SSet.const (X := Δ[0]) c)).paste_horiz
      (Canon.mapSpace.isPullback_precomp sq Z).flip).isoPullback ≪≫
    pullback.congrHom rfl (SSet.const_comp c (mapSpace.precomp bd Z))
  have hk : ψ₀ ≫ k.hom = read := by
    refine pullback.hom_ext ?_
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [hfst]
    simp [k, ψ₀, pullback.map, pullback.lift_fst, pullback.lift_fst_assoc]
  have hψ₀ : Canon.IsWeakEquivalence ψ₀ :=
    (Canon.IsWeakEquivalence.comp_iff_left (.of_isIso k.hom)).1 (hk.symm ▸ hread)
  -- the paths with given far end are contractible
  let C := pullback (mapSpace.precomp (r₁ ≫ r) Z) (SSet.const (X := Δ[0]) c)
  have hC : Canon.IsWeakEquivalence (pullback.snd _ _ : C ⟶ Δ[0]) :=
    .of_rlp (MorphismProperty.pullback_snd _ _ hloc.rlp_of_fibration)
  let m : C ⟶ R₀ := pullback.lift (pullback.fst _ _ ≫ mapSpace.precomp r Z) (pullback.snd _ _)
    (by rw [Category.assoc, ← Canon.mapSpace.precomp_comp, pullback.condition])
  have hm : IsPullback (pullback.fst _ _) m (mapSpace.precomp r Z) (pullback.fst _ _) := by
    refine IsPullback.of_bot ?_ (pullback.lift_fst _ _ _).symm
      (IsPullback.of_hasPullback (mapSpace.precomp r₁ Z) (SSet.const (X := Δ[0]) c))
    rw [pullback.lift_snd, ← Canon.mapSpace.precomp_comp]
    exact IsPullback.of_hasPullback _ _
  have : Fibration m := HigherCat.fibration_of_isPullback hm
  -- so are the lifts
  let u : pullback ψ (mapSpace.precomp r Z) ⟶ C :=
    pullback.lift (pullback.snd _ _) (pullback.fst _ _ ≫
      SSet.stdSimplex.isTerminalObj₀.from G) (by
      rw [Canon.mapSpace.precomp_comp, ← reassoc_of% pullback.condition, hc, SSet.comp_const,
        SSet.comp_const])
  have hu : IsPullback u (pullback.fst ψ (mapSpace.precomp r Z)) m ψ₀ := by
    refine IsPullback.of_right (h₁₂ := pullback.fst _ _) ?_ ?_ hm
    · rw [pullback.lift_fst, pullback.lift_fst]
      exact (IsPullback.of_hasPullback ψ (mapSpace.precomp r Z)).flip
    · refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, Category.assoc,
        pullback.lift_fst]
      exact pullback.condition.symm
  have h := (hψ₀.of_isPullback hu).comp hC
  exact (HigherCat.isWeakEquivalence_toUnit_iff ((HigherCat.Bridge.isWeakEquivalence_iff _).1 h)).2
    HigherCat.isWeakEquivalence_toUnit_stdSimplex_zero

/-- The fillers over one configuration, among the configurations with fillers. -/
abbrev fillersAt {A B' : J ⥤ SSet.{0}} (i : A ⟶ B') {Q : SSet.{0}} (β : Q ⟶ mapSpace A Z)
    (a : Q _⦋0⦌) :
    pullback (mapSpace.precomp i Z) (SSet.const (X := Δ[0]) (β.app _ a)) ⟶
      pullback β (mapSpace.precomp i Z) :=
  pullback.lift (pullback.snd _ _ ≫ SSet.const a) (pullback.fst _ _)
    (by rw [Category.assoc, SSet.const_comp, pullback.condition])

include sq in
/-- **The pairs of fillers over one configuration.**  Let `φ` read the boundary of the paths from
configurations with fillers of a cell `i`.  If over the configuration `a`, along a weak
equivalence `e` onto its fillers, `φ` is homotopic to values fixed on `R₁` which give all fillers
of the near end, the pairs of fillers over `a` are contractible. -/
theorem isWeakEquivalence_toUnit_pairs_fibre (hZ : IsInjectivelyFibrant Z) [Mono r₁] [Mono r] {A B' : J ⥤ SSet.{0}} {i : A ⟶ B'} [Mono i] {Q : SSet.{0}} {β : Q ⟶ mapSpace A Z}
    {φ : pullback β (mapSpace.precomp i Z) ⟶ mapSpace R Z} (a : Q _⦋0⦌)
    (hloc : Canon.IsWeakEquivalence (mapSpace.precomp (r₁ ≫ r) Z)) {G : SSet.{0}}
    [SSet.KanComplex G]
    {e : G ⟶ pullback (mapSpace.precomp i Z) (SSet.const (X := Δ[0]) (β.app _ a))}
    (he : Canon.IsWeakEquivalence e) {ψ : G ⟶ mapSpace R Z}
    (hψ : Canon.IsHomotopic (e ≫ fillersAt i β a ≫ φ) ψ) {c : (mapSpace R₁ Z) _⦋0⦌}
    (hc : ψ ≫ mapSpace.precomp r₁ Z = SSet.const c)
    {read : G ⟶ pullback (mapSpace.precomp i₀ Z)
      (SSet.const (X := Δ[0]) ((mapSpace.precomp bd Z).app _ c))}
    (hread : Canon.IsWeakEquivalence read)
    (hfst : read ≫ pullback.fst _ _ = ψ ≫ mapSpace.precomp cell Z) :
    HigherCat.IsWeakEquivalence (toUnit (pullback
      (pullback.fst φ (mapSpace.precomp r Z) ≫ pullback.fst β (mapSpace.precomp i Z))
      (SSet.const (X := Δ[0]) a))) := by
  have := Canon.mapSpace.kanComplex (X := A) hZ
  have := Canon.mapSpace.kanComplex (X := R) hZ
  have := Canon.kanComplex_point.{0}
  have := Canon.mapSpace.fibration_precomp r hZ
  have := Canon.mapSpace.fibration_precomp i hZ
  let F := pullback (mapSpace.precomp i Z) (SSet.const (X := Δ[0]) (β.app _ a))
  have := Canon.fibration_pullback_snd (mapSpace.precomp i Z)
    (SSet.const (X := Δ[0]) (β.app _ a))
  have : SSet.KanComplex F := isFibrant_of_fibration (pullback.snd _ _)
  let ιa : F ⟶ pullback β (mapSpace.precomp i Z) := fillersAt i β a
  -- over the fillers
  let ν : pullback (e ≫ ιa ≫ φ) (mapSpace.precomp r Z) ⟶
      pullback (ιa ≫ φ) (mapSpace.precomp r Z) :=
    pullback.lift (pullback.fst _ _ ≫ e) (pullback.snd _ _)
      (by rw [Category.assoc]; exact pullback.condition)
  have hν : IsPullback ν (pullback.fst _ _) (pullback.fst (ιa ≫ φ) (mapSpace.precomp r Z)) e := by
    refine IsPullback.of_right (h₁₂ := pullback.snd _ _) ?_ (pullback.lift_fst _ _ _)
      (IsPullback.of_hasPullback (ιa ≫ φ) (mapSpace.precomp r Z)).flip
    rw [pullback.lift_snd]
    exact (IsPullback.of_hasPullback _ _).flip
  have := Canon.fibration_pullback_fst (ιa ≫ φ) (mapSpace.precomp r Z)
  have h₁ : HigherCat.IsWeakEquivalence (toUnit (pullback (ιa ≫ φ) (mapSpace.precomp r Z))) := by
    refine (HigherCat.isWeakEquivalence_toUnit_iff
      ((HigherCat.Bridge.isWeakEquivalence_iff _).1 (he.of_isPullback hν))).1 ?_
    exact isWeakEquivalence_toUnit_pullback_of_isHomotopic hψ _
      (isWeakEquivalence_toUnit_pullback_of_reading sq hZ hloc hc hread hfst)
  -- the fibre of the pairs
  let n : pullback (ιa ≫ φ) (mapSpace.precomp r Z) ⟶ pullback φ (mapSpace.precomp r Z) :=
    pullback.lift (pullback.fst _ _ ≫ ιa) (pullback.snd _ _)
      ((Category.assoc _ _ _).trans pullback.condition)
  have hn : IsPullback n (pullback.fst _ _) (pullback.fst φ (mapSpace.precomp r Z)) ιa := by
    refine IsPullback.of_right (h₁₂ := pullback.snd φ (mapSpace.precomp r Z)) ?_
      (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback φ (mapSpace.precomp r Z)).flip
    rw [pullback.lift_snd]
    exact (IsPullback.of_hasPullback _ _).flip
  have hfill : IsPullback ιa (pullback.snd _ _) (pullback.fst β (mapSpace.precomp i Z))
      (SSet.const a) := by
    refine IsPullback.of_right (h₁₂ := pullback.snd β (mapSpace.precomp i Z)) ?_
      (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback β (mapSpace.precomp i Z)).flip
    rw [pullback.lift_snd, SSet.const_comp]
    exact IsPullback.of_hasPullback _ _
  exact (HigherCat.isWeakEquivalence_toUnit_iff (HigherCat.isWeakEquivalence_of_isIso
    (hn.paste_vert hfill).isoPullback.hom)).1 h₁

end TangleGeneral.Values
