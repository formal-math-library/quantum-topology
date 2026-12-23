import Canon.TangleGeneral.Local.Proofs.Extension

/-!
# Tangles of dimension one from their generators

Let the maxima and the births of pairs extend uniquely over chosen components `U` of maps out of
the tangles whose height has only minima, every map restricting into `U`, and let all tangles be
reached from these by a map seen as an equivalence.  Then restriction to a part `p` is a weak
equivalence on the maps out of all tangles as soon as it is one on `U`.  If the minimum is
attached to the tangles without critical points up to a map seen as an equivalence, it is one on
the components over a set of pairs as soon as it is one on the pairs.

## Main results

* `TangleGeneral.DimensionOne.isWeakEquivalence_precomp_of_generators`
* `TangleGeneral.DimensionOne.isWeakEquivalence_minima_of_pairs`
-/

open CategoryTheory Simplicial Opposite Limits
open Canon (mapSpace componentsSubcomplex IsInjectivelyFibrant)
open TangleGeneral.Local (classesOver ExtendsOver toPairs)

noncomputable section

namespace TangleGeneral.DimensionOne

variable {J : Type} [SmallCategory J] {Z : J ⥤ SSet.{0}}
  {P₀ regular minima births total A B : J ⥤ SSet.{0}}
  {v : A ⟶ regular} {i : A ⟶ B} {j : regular ⟶ minima} {cap : B ⟶ minima} {t : minima ⟶ births}
  {r : births ⟶ total} {p : P₀ ⟶ regular}

/-- **Restriction from the generators.** Let maps in `U` extend along `t`, every map out of
`births` restrict into `U`, and `Z` see `r` as an equivalence.  If restriction along `p` is a weak
equivalence on `U`, it is one on the maps out of `total`. -/
theorem isWeakEquivalence_precomp_of_generators (hZ : IsInjectivelyFibrant Z) [Mono t]
    (hr : Canon.IsWeakEquivalence (mapSpace.precomp r Z))
    (U : Set (SSet.π₀ (mapSpace minima Z))) (hext : ExtendsOver Z U t)
    (hforced : ∀ y : (mapSpace births Z) _⦋0⦌, SSet.π₀.mk y ∈ classesOver Z t U)
    (hbase : Canon.IsWeakEquivalence
      ((componentsSubcomplex _ U).ι ≫ mapSpace.precomp (p ≫ j) Z)) :
    Canon.IsWeakEquivalence (mapSpace.precomp (p ≫ j ≫ t ≫ r) Z) := by
  have hbirths := hext.isWeakEquivalence_eval_of_forall hZ hforced hbase
  rw [← Canon.mapSpace.precomp_comp] at hbirths
  have := hr.comp hbirths
  rw [← Canon.mapSpace.precomp_comp] at this
  simpa only [Category.assoc] using this

/-- **From minima to pairs.** With the minimum attached to `regular`, restriction along `p` is a
weak equivalence on the maps out of `minima` over a set `S` of components of the pairs when it is
one on `S`. -/
theorem isWeakEquivalence_minima_of_pairs (hZ : IsInjectivelyFibrant Z) [Mono i]
    (h : v ≫ j = i ≫ cap)
    (he : Canon.IsWeakEquivalence (mapSpace.precomp (pushout.desc j cap h) Z))
    (S : Set (SSet.π₀ (pullback (mapSpace.precomp v Z) (mapSpace.precomp i Z) : SSet.{0})))
    (hS : Canon.IsWeakEquivalence
      ((componentsSubcomplex _ S).ι ≫ pullback.fst _ _ ≫ mapSpace.precomp p Z)) :
    Canon.IsWeakEquivalence ((componentsSubcomplex _ (SSet.mapπ₀ (toPairs Z h) ⁻¹' S)).ι ≫
      mapSpace.precomp (p ≫ j) Z) := by
  rw [Canon.mapSpace.precomp_comp]
  exact Local.isWeakEquivalence_eval_of_attached hZ h he S hS

end TangleGeneral.DimensionOne
