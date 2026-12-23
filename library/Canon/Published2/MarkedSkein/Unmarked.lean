/-
Links of a surface without marked points and framed links of the thickened surface.
-/
import Canon.Lemmas.Skein.MarkedEmpty

/-!
# Links of a surface without marked points

A link of a marked surface `(F, B)` may have components that end over the points of `B`.  When
`B` is empty there are none, and the links of `(F, ∅)` are the framed links of the thickened
surface, up to the same isotopies.  So the skein algebra of a marked surface without marked points
is the usual Kauffman bracket skein algebra of the surface.

## Main definitions

* `Published2.MarkedSkein.unmarkedLinkEquiv`: the bijection between the isotopy classes of links
  of `(F, ∅)` and the isotopy classes of framed links of `F × ℝ`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published2.MarkedSkein

open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  [IsManifold I ∞ F] [T2Space F]

/-- **Links of a surface without marked points.**  The bijection `L(F, ∅) → L(F × ℝ)` between the
isotopy classes of links of the marked surface `(F, ∅)` and the isotopy classes of framed links of
the thickened surface: the class of a link goes to the class of the framed link with the same
points.

See more: przytycki-sikora-skein-algebras-surfaces p.1
See more: przytycki-sikora-skein-algebras-surfaces p.2
See more: muller-skein-cluster-marked-surfaces p.12 -/
def unmarkedLinkEquiv :
    MarkedLinkClass I (∅ : Set F) ≃ LinkClass (I.prod 𝓘(ℝ, ℝ)) (F × ℝ) :=
  Equiv.ofBijective
    (Quot.map MarkedLink.toFramedLink fun _ _ h => (MarkedLink.isotopic_iff_bandIsotopic.1 h).isotopic)
    ⟨by
      rintro ⟨L⟩ ⟨L'⟩ h
      exact FramedLink.IsotopicB.mk_toMarkedLink_eq
        (Quotient.exact (s := FramedLink.isotopySetoid (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) h), by
      rintro ⟨K⟩
      exact ⟨MarkedLinkClass.mk (K.toMarkedLink ∅), rfl⟩⟩

end Published2.MarkedSkein
