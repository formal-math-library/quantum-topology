/-
Every listed surface has an accepted certificate.
-/
import Canon.Bridge.Proofs.Surface.DegreeOne
import Canon.Lemmas.Surface.TypeCompact
import Canon.Lemmas.Triangulation.Realization
import Canon.Surface.ConjugacyProblem.Proofs.Double.Certificate
import Canon.Surface.ConjugacyProblem.Proofs.Double.RimCycles
import Canon.Surface.ConjugacyProblem.Proofs.Double.Surface
import Canon.Surface.ConjugacyProblem.Proofs.SurfaceGenus

/-!
# Accepted certificates exist

A closed surface as double has the surface group as fundamental group, and so a marking with a
certificate; the rim of a surface consists of cycles.

* `exists_checksDouble`: an accepted certificate, of the genus of the double.
* `exists_checksDouble_of_isListedSurface`: every listed surface has an accepted certificate.
* `isOfType_of_checksMarking`: the genus of an accepted certificate is that of the double.
-/

open Canon.CharacterVariety.CharacterRigidity (SurfaceGroup)

namespace NormalSurfaces.Conjugacy

variable {c : ℕ × List (List ℕ)} {G : ℕ}

/-- The double is path-connected when it is a connected surface. -/
theorem pathConnectedSpace_listedDouble (hD : Surface.IsOfType (ListedDouble c) G 0 0) :
    PathConnectedSpace (ListedDouble c) :=
  have := hD.connectedSpace
  pathConnectedSpace_iff_connectedSpace.2 this

/-- **A listed surface with a closed surface as double has an accepted certificate of its
genus.** -/
theorem exists_checksDouble {A : ℕ → GenWord → Bool} (hA : IsWordTest A)
    (hM : TopManifold.IsTopologicalManifold 2 (Manifold3.tetrahedraSpace c))
    (hD : Surface.IsOfType (ListedDouble c) G 0 0) :
    ∃ z : DoubleCert, checksDouble A c z = true := by
  have := pathConnectedSpace_listedDouble hD
  obtain ⟨Z, hZ⟩ := exists_checksCycles hM
  obtain ⟨e⟩ := hD.nonempty_mulEquiv_surfaceGroup (basePoint c)
  obtain ⟨z, hz, hzZ⟩ := exists_checksMarking hA
    (e.symm.trans (MulEquiv.inv' (FundamentalGroup (ListedDouble c) (basePoint c)))) Z
  exact ⟨z, by simp only [checksDouble, hz, hZ z hzZ, Bool.and_self]⟩

/-- **Every listed surface has an accepted certificate.** -/
theorem exists_checksDouble_of_isListedSurface {A : ℕ → GenWord → Bool} (hA : IsWordTest A)
    (hc : IsListedSurface c) : ∃ z : DoubleCert, checksDouble A c z = true :=
  have ⟨_, hD⟩ := exists_isOfType_listedDouble hc
  exists_checksDouble hA hc.1 hD

/-- **The double of a listed surface has the genus of every accepted marking of it.** -/
theorem isOfType_of_checksMarking {A : ℕ → GenWord → Bool} (hA : IsWordTest A)
    (hc : IsListedSurface c) {z : DoubleCert} (h : checksMarking A c z = true) :
    Surface.IsOfType (ListedDouble c) z.1.1 0 0 := by
  obtain ⟨G, hD⟩ := exists_isOfType_listedDouble hc
  have := pathConnectedSpace_listedDouble hD
  obtain ⟨e, -⟩ := exists_marking hA h
  obtain ⟨d⟩ := hD.nonempty_mulEquiv_surfaceGroup (basePoint c)
  rwa [genus_eq_of_surfaceGroup_mulEquiv
    (e.trans ((MulEquiv.inv' (FundamentalGroup (ListedDouble c) (basePoint c))).symm.trans d))]

end NormalSurfaces.Conjugacy
