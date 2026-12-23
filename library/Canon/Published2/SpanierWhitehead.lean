/-
The shift of the Spanier–Whitehead category.
-/
import Canon.Topology.StableSpace

/-!
# The shift of the Spanier–Whitehead category

An object `(X, n)` of the Spanier–Whitehead category stands for the `n`-fold suspension of `X`.  So
an object can be suspended in two ways, by raising `n` and by suspending the space `X`, and the
results are isomorphic.

## Main definitions

* `Published2.SpanierWhitehead.shift m`: the functor `(X, n) ↦ (X, n + m)` on all formal
  suspensions.
* `Published2.SpanierWhitehead.finiteShift m`: the same functor on the finite spectra.
* `Published2.SpanierWhitehead.iteratedSuspensionIso`: the isomorphism `(Σ^k X, n) ≅ (X, n + k)`.
-/

universe u

namespace Published2.SpanierWhitehead

open CategoryTheory Topology FormalSuspension

/-- The *shift functor* `(X, n) ↦ (X, n + m)` of the category of formal suspensions and stable maps,
for an integer `m`.  The stable map `(X, a) ⟶ (Y, b)` that a pointed map `Σ^p X ⟶ Σ^q Y` represents
goes to the stable map `(X, a + m) ⟶ (Y, b + m)` that the same pointed map represents.

See more: schwede-symmetric-spectra p.291
See more: lurie-ha p.131
See more: lurie-ha p.132
See more: schwede-symmetric-spectra p.290
Convention: the pointed spaces are arbitrary; for finite CW complexes the functor is `finiteShift`, and the suspension functor is the case `m = 1`. -/
def shift (m : ℤ) : FormalSuspension.{u} ⥤ FormalSuspension.{u} where
  obj E := E.suspend m
  map {E F} := Quot.map
    (fun f => ⟨⟨f.1.1, by
      have := f.1.2
      change E.degree + m - _ = F.degree + m - _
      omega⟩, f.2⟩) (by
      rintro f _ (⟨g, hg, rfl⟩ | rfl)
      exacts [.inl ⟨g, hg, rfl⟩, .inr rfl])
  map_id _ := rfl
  map_comp φ ψ := by
    induction φ using Quot.ind with | mk f => ?_
    induction ψ using Quot.ind with | mk g => ?_
    rw [← StableMap.mk_iterate_susp f (g.1.1.1 - f.1.1.2),
      ← StableMap.mk_iterate_susp g (f.1.1.2 - g.1.1.1)]
    have h := StableMap.Rep.iterate_susp_stage_eq f g
    exact (congrArg _ (StableMap.comp_mk_mk _ _ h)).trans
      (Eq.symm (StableMap.comp_mk_mk _ _ (by exact h)))

/-- The *shift functor* `(X, n) ↦ (X, n + m)` of the Spanier–Whitehead category of finite spectra,
for an integer `m`.

See more: schwede-symmetric-spectra p.291
See more: lurie-ha p.131
See more: lurie-ha p.132
See more: schwede-symmetric-spectra p.290
Convention: the suspension functor is the case `m = 1`. -/
def finiteShift (m : ℤ) : FiniteSpectrum.{u} ⥤ FiniteSpectrum.{u} :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ shift m) fun E => E.property

/-- The isomorphism `(Σ^k X, n) ≅ (X, n + k)` in the category of formal suspensions and stable maps,
for a pointed space `X` and its `k`-fold reduced suspension.  The identity map of `Σ^k X` represents
it and its inverse.

See more: schwede-symmetric-spectra p.291
See more: lurie-ha p.131
See more: lurie-ha p.132
See more: schwede-symmetric-spectra p.290 -/
def iteratedSuspensionIso (X : PointedTopCat.{u}) (k : ℕ) (n : ℤ) :
    (⟨(PointedTopCat.iteratedSuspension k).obj X, n⟩ : FormalSuspension.{u}) ≅ ⟨X, n + k⟩ where
  hom := StableMap.of 0 k (by simp) (𝟙 ((PointedTopCat.iteratedSuspension k).obj X))
  inv := StableMap.of k 0 (by simp) (𝟙 ((PointedTopCat.iteratedSuspension k).obj X))
  hom_inv_id := (StableMap.comp_of_of ..).trans
    (congrArg (StableMap.of 0 0 rfl) (Category.id_comp _))
  inv_hom_id := (StableMap.comp_of_of ..).trans
    ((congrArg (StableMap.of k k rfl) (Category.id_comp _)).trans (StableMap.of_id _ k))

end Published2.SpanierWhitehead
