import Canon.Other.Proofs.Lemmas.Knot.DiagramLinkingMatrix
import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedExistence
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Modular.ColourInvariance

/-!
# The number that the Reshetikhin–Turaev formula gives to a framed link

The formula takes one value on all diagrams of a framed link labelled by its components, also
after reversing components, and every framed link has such a diagram. So it defines a number of
the link.

## Main definitions

* `Canon.Modular.linkValue`

## Main results

* `Canon.reshetikhinTuraevFormula_eq_of_isIsotopicUnoriented`
* `Canon.Modular.linkValue_eq`
* `Canon.Modular.linkValue_congr`
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon

universe w v u

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [∀ s : SimpleClass C, HasScalarEnd_o k s.rep]
  [Finite (SimpleClass C)] [IsFusionCategory k C]

open SlicedTangle

/-- Diagrams of framed links that are isotopic up to orientation, labelled by their components,
get one number from the formula. -/
theorem reshetikhinTuraevFormula_eq_of_isIsotopicUnoriented (D : k) {L L' : SpatialFramedLink}
    {m m' : ℕ} {d : SlicedTangle (Fin m) (NoCoupon (Fin m)) [] []}
    {d' : SlicedTangle (Fin m') (NoCoupon (Fin m')) [] []}
    (hd : d.IsComponentLabelled) (hd' : d'.IsComponentLabelled)
    (hLL : L.IsIsotopicUnoriented L') (h : d.linkDiagram.RepresentsFramed L)
    (h' : d'.linkDiagram.RepresentsFramed L') :
    reshetikhinTuraevFormula k C D L d hd = reshetikhinTuraevFormula k C D L' d' hd' := by
  obtain rfl : m = m' := by
    obtain ⟨σ, -⟩ := hd.exists_isNumberedDiagram h
    obtain ⟨σ', -⟩ := hd'.exists_isNumberedDiagram h'
    obtain ⟨r, e, -⟩ := hLL
    exact Fin.equiv_iff_eq.1 ⟨(σ.trans e).trans σ'.symm⟩
  obtain ⟨hp, hn⟩ : L'.sigmaPos = L.sigmaPos ∧ L'.sigmaNeg = L.sigmaNeg := hLL.inertia_eq
  rw [reshetikhinTuraevFormula, reshetikhinTuraevFormula, hp, hn,
    colouringSum_eq_of_isIsotopicUnoriented k C hd hd' hLL h h']

namespace Modular

/-- The number that the formula gives to a framed link, at some diagram numbered by its
components. -/
def linkValue (D : k) (L : SpatialFramedLink) : k :=
  reshetikhinTuraevFormula k C D L L.exists_isNumberedDiagram.choose
    L.exists_isNumberedDiagram.choose_spec.isComponentLabelled

variable {k C}

/-- Every diagram of the link that is labelled by its components gives the number. -/
theorem linkValue_eq (D : k) {L : SpatialFramedLink} {m : ℕ}
    {d : SlicedTangle (Fin m) (NoCoupon (Fin m)) [] []} (hd : d.IsComponentLabelled)
    (h : d.linkDiagram.RepresentsFramed L) :
    linkValue k C D L = reshetikhinTuraevFormula k C D L d hd :=
  reshetikhinTuraevFormula_eq_of_isIsotopicUnoriented k C D _ hd
    (SpatialFramedLink.isIsotopicUnoriented_refl L)
    L.exists_isNumberedDiagram.choose_spec.representsFramed h

/-- Links isotopic without orientation have one number. -/
theorem linkValue_congr (D : k) {L L' : SpatialFramedLink} (hLL : L.IsIsotopicUnoriented L') :
    linkValue k C D L = linkValue k C D L' :=
  reshetikhinTuraevFormula_eq_of_isIsotopicUnoriented k C D _ _ hLL
    L.exists_isNumberedDiagram.choose_spec.representsFramed
    L'.exists_isNumberedDiagram.choose_spec.representsFramed

end Modular

end Canon
