/-
Tests for the topological types of links.
-/
import Canon.Knot.Standard
import Canon.Lemmas.SharedLemmasB.ParametrizedLinks
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Knot.ParametrizedBridge
import Canon.Lemmas.Knot.SmoothIsotopyExtension
import Canon.Lemmas.Knot.TrefoilKnotted
import Canon.Lemmas.Links3.Knot.LinkType
import Canon.Published2.AmbientIsotopy.Basic.Sanity
import Canon.Published3.Knot.LinkType

/-!
# Tests for `Published3.LinkType`

* Two links of `ℝ³` have the same type exactly when an ambient isotopy carries one to the other, up
  to the numbering of the components.
* The types of links with one component are the knot types `KnotType`.
* The links given by maps of the circle have the same type exactly when they are isotopic with
  unnumbered components.
* Renumbering the components does not change the type of a link.
* The trefoil and the unknot have different types, and so have the Hopf link and the Hopf link with
  one component reversed.
-/

namespace Published3
namespace LinkTypeSanity

open Published2 (AmbientIsotopy)
open scoped Manifold ContDiff

/-- Property: two links in a finite-dimensional space, such as `ℝ³`, have the same type exactly when
an ambient isotopy carries the components of the first, in some order, to those of the second. -/
theorem mk_eq_mk_iff_exists_ambientIsotopy {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} (L L' : Knot.Link 𝓘(ℝ, E) E n) :
    LinkType.mk L = LinkType.mk L' ↔ ∃ (φ : AmbientIsotopy 𝓘(ℝ, E) E) (σ : Equiv.Perm (Fin n)),
      ∀ i t, φ.stage 1 (L (σ i) t) = L' i t := by
  rw [LinkType.mk_eq_mk_iff]
  refine Iff.trans (exists_congr fun σ => Knot.Link.isotopic_iff_smoothAmbientIsotopic.trans
    (Published2.AmbientIsotopySanity.smoothAmbientIsotopic_iff _ _)) (exists_comm.trans
      (exists_congr fun φ => exists_congr fun σ => ?_))
  exact ⟨fun h i t => congrFun h (i, t), fun h => funext fun p => h p.1 p.2⟩

/-- Property: the types of links with one component in `ℝ³` are the knot types. -/
theorem exists_equiv_knotType :
    ∃ e : LinkType 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 ≃ KnotType,
      ∀ K, e (LinkType.mk K) = K.knotType := by
  have h : ∀ K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      K.Equivalent K' ↔ K.knotType = K'.knotType := fun K K' =>
    Knot.Link.equivalent_iff_isotopic.trans Knot.Link.knotType_eq_iff.symm
  refine ⟨Equiv.ofBijective (Quotient.lift Knot.Link.knotType fun K K' => (h K K').1) ⟨?_, ?_⟩,
    fun K => rfl⟩
  · intro T T' hT
    obtain ⟨K, rfl⟩ := LinkType.mk_surjective T
    obtain ⟨K', rfl⟩ := LinkType.mk_surjective T'
    exact LinkType.mk_eq_mk_iff.2 ((h K K').2 hT)
  · intro T
    obtain ⟨K, rfl⟩ := Knot.Link.knotType_surjective T
    exact ⟨LinkType.mk K, rfl⟩

/-- Property: links given by maps of the circle have the same type exactly when they are isotopic as
links with unnumbered components. -/
theorem mk_linkEquiv_eq_iff {n : ℕ} (L L' : ParametrizedLink n) :
    LinkType.mk (SharedLemmasB.ParametrizedLinks.linkEquiv n L) =
      LinkType.mk (SharedLemmasB.ParametrizedLinks.linkEquiv n L') ↔ L.IsotopicUnnumbered L' :=
  LinkType.mk_eq_mk_iff.trans SharedLemmasB.ParametrizedLinks.equivalent_linkEquiv_iff

/-- Property: a link of `ℝ³` has the same type when its components are renumbered. -/
theorem mk_reindex {n : ℕ}
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (σ : Equiv.Perm (Fin n)) : LinkType.mk (L.reindex σ) = LinkType.mk L :=
  LinkType.mk_eq_mk_iff.2 (L.equivalent_reindex σ).symm

/-- Value: the trefoil does not have the type of the unknot. -/
theorem mk_leftTrefoil_ne : LinkType.mk Knot.leftTrefoil ≠ LinkType.mk Knot.unknot := fun h =>
  Knot.not_isotopic_leftTrefoil_unknot
    (Knot.Link.equivalent_iff_isotopic.1 (LinkType.mk_eq_mk_iff.1 h))

/-- Value: the type of the Hopf link changes when one of its components is reversed. -/
theorem mk_reorient_hopfLink_ne :
    LinkType.mk (Knot.hopfLink.reorient ![false, true]) ≠ LinkType.mk Knot.hopfLink := by
  intro h
  obtain ⟨σ, hσ⟩ := (LinkType.mk_eq_mk_iff.1 h).exists_perm_linkingNumber_eq
  have h1 := hσ 0 1
  have hne : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  rw [Knot.Link.linkingNumber_reorient_of_ne, Knot.Link.linkingNumber_hopfLink hne,
    Knot.Link.linkingNumber_hopfLink (by decide)] at h1
  · norm_num at h1
  · revert hne
    generalize σ 0 = a
    generalize σ 1 = b
    revert a b
    decide

end LinkTypeSanity
end Published3
