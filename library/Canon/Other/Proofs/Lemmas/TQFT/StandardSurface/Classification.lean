import Canon.Other.Proofs.Lemmas.Manifold.ClosedBordism
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Type
import Canon.Other.Proofs.Lemmas.TQFT.StandardCollar
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.EulerChar
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.SurfaceType
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.Twist
import Canon.Other.Proofs.Lemmas.TQFT.Surface.AssociativityRelations
import Canon.Other.Proofs.Lemmas.TQFT.Surface.ClosedNormalForm
import Canon.Other.Proofs.Lemmas.TQFT.Surface.FrobeniusRelations
import Canon.Other.Proofs.Lemmas.TQFT.Surface.ModelClassification
import Canon.Other.Proofs.Lemmas.TQFT.Surface.UnitRelations

/-!
# The classification of closed oriented surfaces

Every closed connected oriented surface is diffeomorphic, with its orientation, to the boundary of
the rounded standard handlebody of some genus. In `Bord 1` it is a sphere with handles, and the
standard surface of that genus has the same Euler characteristic.

## Main results

* `Canon.StandardSurface.exists_diffeomorph_standardSurface`;
* `Canon.StandardSurface.exists_diffeomorph_of_hasEulerChar`: the Euler characteristic decides;
* `Canon.StandardSurface.exists_diffeomorph_of_isSurfaceOfType`: so does the genus.
-/

open CategoryTheory Set
open scoped Manifold ContDiff

noncomputable section

namespace Canon.StandardSurface

open TQFT

/-- A connected closed surface is the closed surface of some genus in `Bord 1`. -/
private theorem exists_genus
    (W : Bordism (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.empty 1))
    [ConnectedSpace W.carrier] :
    ∃ n : ℕ, HasEulerChar W.carrier (2 - 2 * (n : ℤ)) := by
  have hmodel := @isModelHom_of_oneCriticalPoint
  obtain ⟨n, hn⟩ := exists_homMk_eq_closedSurfaceHom hmodel (pantsMulHom_assoc hmodel)
    (pantsMulHom_unit hmodel) (pantsComulHom_assoc hmodel) (pantsComulHom_counit hmodel)
    (pantsMulHom_frobenius hmodel).1 (pantsMulHom_frobenius hmodel).2 W
  obtain ⟨N, hN, -, hχ⟩ := exists_bordism_closedSurfaceHom n
  obtain ⟨Φ, -⟩ := Bord.homMk_eq_iff.1 (hn.trans hN.symm)
  exact ⟨n, hχ.of_homeomorph Φ.toHomeomorph.symm⟩

/-- Connected closed oriented surfaces with the same Euler characteristic are diffeomorphic with
their orientations. -/
theorem exists_diffeomorph_of_hasEulerChar {S S' : ClosedOrientedManifold 2}
    [ConnectedSpace S.carrier] [ConnectedSpace S'.carrier] {χ : ℤ}
    (h : HasEulerChar S.carrier χ) (h' : HasEulerChar S'.carrier χ) :
    ∃ e : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.carrier,
      IsOrientationPreserving S.orientation S'.orientation e := by
  have hmodel := @isModelHom_of_oneCriticalPoint
  obtain ⟨W, φ, hφ⟩ := exists_bordism_diffeomorph 1 S
  obtain ⟨W', φ', hφ'⟩ := exists_bordism_diffeomorph 1 S'
  have : ConnectedSpace W.carrier := φ.toHomeomorph.surjective.connectedSpace φ.continuous
  have : ConnectedSpace W'.carrier := φ'.toHomeomorph.surjective.connectedSpace φ'.continuous
  obtain ⟨Φ, hΦ, -⟩ := Bordism.isEquivalent_of_hasEulerChar hmodel (pantsMulHom_assoc hmodel)
    (pantsMulHom_unit hmodel) (pantsComulHom_assoc hmodel) (pantsComulHom_counit hmodel)
    (pantsMulHom_frobenius hmodel).1 (pantsMulHom_frobenius hmodel).2
    (h.of_homeomorph φ.toHomeomorph) (h'.of_homeomorph φ'.toHomeomorph)
  exact ⟨(φ.trans Φ).trans φ'.symm, hφ'.symm_diffeomorph.comp
    (hΦ.comp hφ (Φ.mdifferentiable (by simp)) (φ.mdifferentiable (by simp)))
    (φ'.symm.mdifferentiable (by simp)) ((φ.trans Φ).mdifferentiable (by simp))⟩

/-- Every closed connected oriented surface is diffeomorphic, with its orientation, to the
standard surface of some genus. -/
theorem exists_diffeomorph_standardSurface (S : ClosedOrientedManifold 2)
    [ConnectedSpace S.carrier] :
    ∃ g, ∃ e : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (StandardCollar.surface g).carrier,
      IsOrientationPreserving S.orientation (StandardCollar.orientation g) e := by
  obtain ⟨W, φ, -⟩ := exists_bordism_diffeomorph 1 S
  have : ConnectedSpace W.carrier := φ.toHomeomorph.surjective.connectedSpace φ.continuous
  obtain ⟨n, hn⟩ := exists_genus W
  have : ConnectedSpace (StandardCollar.surface n).carrier :=
    inferInstanceAs (ConnectedSpace (RegularFunction.ZeroSet _))
  exact ⟨n, exists_diffeomorph_of_hasEulerChar (S' := StandardCollar.surface n)
    (hn.of_homeomorph φ.toHomeomorph.symm) (hasEulerChar_surface n)⟩

/-- A closed oriented surface of genus `g` is diffeomorphic, with its orientation, to the standard
surface of genus `g`. -/
theorem exists_diffeomorph_of_isSurfaceOfType (S : ClosedOrientedManifold 2) {g : ℕ}
    (h : IsSurfaceOfType g 0 S.carrier) :
    ∃ e : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (StandardCollar.surface g).carrier,
      IsOrientationPreserving S.orientation (StandardCollar.orientation g) e := by
  have := h.connectedSpace
  obtain ⟨n, e, he⟩ := exists_diffeomorph_standardSurface S
  obtain rfl : g = n := ((h.of_homeomorph e.toHomeomorph).unique (isSurfaceOfType n)).1
  exact ⟨e, he⟩

end Canon.StandardSurface

end
