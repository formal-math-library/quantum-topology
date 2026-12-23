import Canon.TangleGeneral.Glued.Proofs.Twisted.Evaluation
import Canon.TangleGeneral.Glued.Proofs.Twisted.Sections

/-!
# Sections glued to sections of caps along discs

Let a weakly contractible simplicial set be covered by `L` and a bundle of discs `R` over `T`,
meeting in `S`, let `V` be fibred over `L` and let caps over `T` have boundary values in `V` over
`S`, by a trivial fibration onto its part over `S`.  Then a section over `L` with a section of caps
having its values on `S` amounts to a point of the fibre at a vertex: sections of caps are sections
of their pull back to the discs.

## Main results

* `TangleGeneral.Glued.isWeakEquivalence_pullback_boundaryValues`
* `TangleGeneral.Glued.isWeakEquivalence_pullback_sectionSpaceMap`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen

noncomputable section

namespace TangleGeneral.Glued

variable {P V V' W W' T : SSet.{0}} {L R S : P.Subcomplex}

/-- **Sections glued to sections of caps along discs.** Let `L` and `R` cover a weakly contractible
`P` with common part `S`, let `c : R ⟶ T` be a weak equivalence, `V` and `W` Kan fibrations over
`L` and `T` and `e` a trivial fibration over `S` from the part of `W` onto that of `V`.  Then
sections of `V` with sections of `W` having these values on `S` are weakly equivalent to the fibre
of `V` at any vertex by the value there. -/
theorem isWeakEquivalence_pullback_boundaryValues [SSet.KanComplex T] (hSL : S ≤ L) (hSR : S ≤ R)
    (hcover : L ⊔ R = ⊤) (hinf : L ⊓ R ≤ S) (hP : HigherCat.IsWeakEquivalence (toUnit P))
    (c : (R : SSet.{0}) ⟶ T) (hc : Canon.IsWeakEquivalence c)
    (ε : V ⟶ (L : SSet.{0})) [Fibration ε] (π : W ⟶ T) [Fibration π]
    {εS : V' ⟶ (S : SSet.{0})} {bV : V' ⟶ V}
    (sqV : IsPullback εS bV (SSet.Subcomplex.homOfLE hSL) ε)
    {π' : W' ⟶ (S : SSet.{0})} {bW : W' ⟶ W}
    (sq : IsPullback π' bW (SSet.Subcomplex.homOfLE hSR ≫ c) π) (e : W' ⟶ V') (he : e ≫ εS = π')
    (hrlp : (MorphismProperty.monomorphisms SSet.{0}).rlp e) (x : (L : SSet.{0}) _⦋0⦌) :
    Canon.IsWeakEquivalence (pullback.fst (sectionSpaceRestrict sqV)
      (sectionSpaceRestrict sq ≫ sectionSpaceMap e he) ≫ sectionEval ε x) := by
  -- caps over the discs
  let ρ := pullback.snd π c
  have : Fibration ρ := Canon.fibration_pullback_snd _ _
  let sqR : IsPullback ρ (pullback.fst π c) c π := (IsPullback.of_hasPullback π c).flip
  let bS : W' ⟶ pullback π c :=
    pullback.lift bW (π' ≫ SSet.Subcomplex.homOfLE hSR) (by rw [← sq.w, Category.assoc])
  have sqS : IsPullback π' bS (SSet.Subcomplex.homOfLE hSR) ρ := by
    refine (IsPullback.of_right ?_ (pullback.lift_snd _ _ _)
      (IsPullback.of_hasPullback π c)).flip
    rw [pullback.lift_fst]
    exact sq.flip
  have hfac : sectionSpaceRestrict sq = sectionSpaceRestrict sqR ≫ sectionSpaceRestrict sqS := by
    have := mono_sectionSpaceι_map sq
    refine (cancel_mono (sectionSpaceι π' ≫ (ihom (S : SSet.{0})).map bW)).1 ?_
    rw [sectionSpaceRestrict_ι, Category.assoc, ← pullback.lift_fst bW
      (π' ≫ SSet.Subcomplex.homOfLE hSR) (by rw [← sq.w, Category.assoc]),
      Functor.map_comp, sectionSpaceRestrict_ι_assoc, ← NatTrans.naturality,
      sectionSpaceRestrict_ι_assoc, MonoidalClosed.pre_map, NatTrans.comp_app]
  -- sections over the discs may replace sections of caps
  let r := sectionSpaceRestrict sqV
  let val := sectionSpaceRestrict sqS ≫ sectionSpaceMap e he
  have : Fibration εS := HigherCat.fibration_of_isPullback sqV.flip
  have : SSet.KanComplex (sectionSpace εS) := kanComplex_sectionSpace εS
  have : SSet.KanComplex (sectionSpace π) := kanComplex_sectionSpace π
  have : SSet.KanComplex (sectionSpace ρ) := kanComplex_sectionSpace ρ
  have : Fibration r := fibration_sectionSpaceRestrict sqV
  have hR := isWeakEquivalence_sectionSpaceRestrict sqR hc
  have w₂ : (sectionSpaceRestrict sq ≫ sectionSpaceMap e he) ≫ 𝟙 _ =
      sectionSpaceRestrict sqR ≫ val := by
    rw [Category.comp_id, hfac, Category.assoc]
  have w₁ : r ≫ 𝟙 _ = 𝟙 _ ≫ r := by simp
  have hmap := Canon.IsWeakEquivalence.pullback_map (g' := val) w₁ w₂
    (.of_isIso _) hR (.of_isIso _)
  -- values in sections over the band may be read in the maps to `V`
  let κ : sectionSpace εS ⟶ (ihom (S : SSet.{0})).obj V :=
    sectionSpaceι εS ≫ (ihom (S : SSet.{0})).map bV
  have : Mono κ := mono_sectionSpaceι_map sqV
  have hr : r ≫ κ = sectionSpaceι ε ≫ (MonoidalClosed.pre _).app V := sectionSpaceRestrict_ι sqV
  have hval : val ≫ κ = discValues sqS (e ≫ bV) := by
    simp only [val, κ, discValues, Category.assoc, sectionSpaceMap_ι_assoc, Functor.map_comp]
  let φ : pullback r val ⟶ pullback (sectionSpaceι ε ≫ (MonoidalClosed.pre _).app V)
      (discValues sqS (e ≫ bV)) :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _) (by
      rw [← hr, ← hval, pullback.condition_assoc])
  have : IsIso φ := ⟨pullback.lift (pullback.fst _ _) (pullback.snd _ _) ((cancel_mono κ).1 (by
    rw [Category.assoc, Category.assoc, hr, hval, pullback.condition])),
    by ext <;> simp [φ, pullback.lift_fst, pullback.lift_snd],
    by ext <;> simp [φ, pullback.lift_fst, pullback.lift_snd]⟩
  have he₀ : (e ≫ bV) ≫ ε = π' ≫ SSet.Subcomplex.homOfLE hSL := by
    rw [Category.assoc, ← sqV.w, reassoc_of% he]
  have hlift : pullback.lift (e ≫ bV) π' he₀ = e ≫ sqV.flip.isoPullback.hom := by
    apply pullback.hom_ext <;> simp [he, pullback.lift_fst, pullback.lift_snd]
  have h := isWeakEquivalence_twistedEval hSL hSR hcover hinf hP sqS (e ≫ bV) he₀ (hlift ▸
    MorphismProperty.comp_mem _ _ _ hrlp (MorphismProperty.rlp_of_isIso _ _)) x
  have key := hmap.comp ((Canon.IsWeakEquivalence.of_isIso φ).comp h)
  simpa [φ, r, pullback.map, pullback.lift_fst, pullback.lift_fst_assoc] using key

/-- **Sections glued to sections of families of caps.** As
`isWeakEquivalence_pullback_boundaryValues`, the boundary values of caps being those `eY` of the
families `Y` to which they map by `a`. -/
theorem isWeakEquivalence_pullback_sectionSpaceMap {Y Y' : SSet.{0}} [SSet.KanComplex T]
    (hSL : S ≤ L) (hSR : S ≤ R) (hcover : L ⊔ R = ⊤) (hinf : L ⊓ R ≤ S)
    (hP : HigherCat.IsWeakEquivalence (toUnit P)) (c : (R : SSet.{0}) ⟶ T)
    (hc : Canon.IsWeakEquivalence c) (ε : V ⟶ (L : SSet.{0})) [Fibration ε] (π : W ⟶ T)
    [Fibration π] {εS : V' ⟶ (S : SSet.{0})} {bV : V' ⟶ V}
    (sqV : IsPullback εS bV (SSet.Subcomplex.homOfLE hSL) ε)
    {π' : W' ⟶ (S : SSet.{0})} {bW : W' ⟶ W}
    (sq : IsPullback π' bW (SSet.Subcomplex.homOfLE hSR ≫ c) π) {ρY : Y ⟶ T}
    {ρ' : Y' ⟶ (S : SSet.{0})} {bY : Y' ⟶ Y}
    (sqY : IsPullback ρ' bY (SSet.Subcomplex.homOfLE hSR ≫ c) ρY) (a : W ⟶ Y) (ha : a ≫ ρY = π)
    (eY : Y' ⟶ V') (heY : eY ≫ εS = ρ') (a' : W' ⟶ Y') (ha' : a' ≫ ρ' = π')
    (w : a' ≫ bY = bW ≫ a) (hrlp : (MorphismProperty.monomorphisms SSet.{0}).rlp (a' ≫ eY))
    (x : (L : SSet.{0}) _⦋0⦌) :
    Canon.IsWeakEquivalence (pullback.fst (sectionSpaceRestrict sqV)
      (sectionSpaceMap a ha ≫ sectionSpaceRestrict sqY ≫ sectionSpaceMap eY heY) ≫
        sectionEval ε x) := by
  have he : (a' ≫ eY) ≫ εS = π' := by rw [Category.assoc, heY, ha']
  have e : sectionSpaceMap a ha ≫ sectionSpaceRestrict sqY ≫ sectionSpaceMap eY heY =
      sectionSpaceRestrict sq ≫ sectionSpaceMap (a' ≫ eY) he := by
    rw [← Category.assoc, sectionSpaceMap_restrict sq sqY a ha a' ha' w, Category.assoc]
    refine congrArg (sectionSpaceRestrict sq ≫ ·) ((cancel_mono (sectionSpaceι εS)).1 ?_)
    rw [Category.assoc, sectionSpaceMap_ι, sectionSpaceMap_ι_assoc, sectionSpaceMap_ι,
      Functor.map_comp]
  have h := isWeakEquivalence_pullback_boundaryValues hSL hSR hcover hinf hP c hc ε π sqV sq
    (a' ≫ eY) he hrlp x
  have hiso := (Canon.IsWeakEquivalence.of_isIso
    (pullback.congrHom (rfl : sectionSpaceRestrict sqV = _) e).hom).comp h
  simpa [pullback.congrHom, pullback.lift_fst_assoc] using hiso

end TangleGeneral.Glued
