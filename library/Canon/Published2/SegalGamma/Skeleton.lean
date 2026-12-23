import Canon.Lemmas.InfinityCat.GammaFinPointed

/-!
# The two skeletons of the category of finite pointed sets

Segal's category `Γ` has the objects `⟨m⟩ = {0, …, m}`, pointed at `0`.  The category over which
symmetric monoidal ∞-categories are defined has the objects `{*, 1, …, m}`, pointed at `*`.  Both
are skeletons of the category of finite pointed sets, and they are isomorphic.

## Main definitions

* `Published2.SegalGamma.skeletonEquivalence`: the isomorphism of the two categories, as an
  equivalence.
-/

universe u

open CategoryTheory HigherCat InfinityCat

namespace Published2.SegalGamma

/-- The **isomorphism of Segal's category `Γ` with the category of the finite pointed sets**
`{*, 1, …, m}`, as an equivalence of categories.  It sends `⟨m⟩ = {0, …, m}` to `{*, 1, …, m}` and
renames the base point `0` as `*`: a pointed map `f` from `⟨m⟩` to `⟨k⟩` goes to the pointed map that
sends `i` to `f i`, or to `*` if `f i` is `0`.

See more: calaque-scheimbauer-infinity-n-cobordisms p.21
See more: lurie-ha p.165 ; lurie-ha p.166
Convention: `Γ` is the category of pointed maps itself, not its opposite as in Segal's paper. -/
def skeletonEquivalence : SegalGamma ≌ FinPtd.{u} where
  functor := FinPtd.ofGamma
  inverse := FinPtd.toGamma
  unitIso := eqToIso FinPtd.ofGamma_comp_toGamma.symm
  counitIso := eqToIso FinPtd.toGamma_comp_ofGamma
  functor_unitIso_comp m := by
    rw [eqToIso.hom, eqToIso.hom, eqToHom_app, eqToHom_app, eqToHom_map, eqToHom_trans, eqToHom_refl]

end Published2.SegalGamma
