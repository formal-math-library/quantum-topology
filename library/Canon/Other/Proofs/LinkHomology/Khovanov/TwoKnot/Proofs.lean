import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.TheoremFour
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.TwoKnotUpToSign
import Canon.Other.Proofs.LinkHomology.Khovanov.TwoKnot
import Mathlib.Algebra.Group.Hom.Instances

/-!
# Proof that Khovanov homology gives a numerical invariant of 2-knots
-/

open scoped DirectSum

namespace Canon.LinkHomology

/-- The invariant of 2-knots exists.

Route: the maps of Jacobsson and Khovanov are those of movies, and their invariance up to sign is
taken from Bar-Natan's Theorem 4 (`LinkCobordism.toKobUpToSign_map_eq_of_isIsotopicRelBoundary`)
through the tautological functor (`exists_sign_movieMap_of_toKobUpToSign_eq`), which gives
`exists_twoKnotInvariant_of_formalMaps`. Departure: neither of their computations is followed. -/
theorem exists_twoKnotInvariant_proved :
    Nonempty ((⨁ p : ℤ × ℤ, khovanovHomology ℤ (LinkDiagram.circles 0) p.1 p.2) ≃+ ℤ) ∧
      (∀ S : LinkCobordism (Link.unlink 0) (Link.unlink 0),
        ∃ (J : S.Representation) (f : _), J.IsEmptyLinkMap ℤ f) ∧
      (∀ (S : LinkCobordism (Link.unlink 0) (Link.unlink 0)) (J J' : S.Representation)
        (f f' : _), J.IsEmptyLinkMap ℤ f → J'.IsEmptyLinkMap ℤ f' →
          f = f' ∨ f = (-1 : ℤ) • f') ∧
      ∃ N : LinkCobordism (Link.unlink 0) (Link.unlink 0) → ℕ,
        (∀ (S : LinkCobordism (Link.unlink 0) (Link.unlink 0)) (J : S.Representation) (f : _),
          J.IsEmptyLinkMap ℤ f →
            (∃! m : ℤ, f = m • AddMonoidHom.id _) ∧
              ∀ m : ℤ, f = m • AddMonoidHom.id _ → m.natAbs = N S) ∧
          ∀ S T, S.IsIsotopicRelBoundary T → N S = N T :=
  exists_twoKnotInvariant_of_formalMaps (fun _ _ hX hY _ J => J.exists_isFormalMovieMap hX hY)
    LinkCobordism.toKobUpToSign_map_eq_of_isIsotopicRelBoundary

end Canon.LinkHomology
