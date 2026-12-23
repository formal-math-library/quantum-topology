/-
The classification of simply connected smooth four-manifolds by their intersection forms.
-/
import Canon.Bridge.Proofs.SimplyConnectedFour.Conversion
import Canon.Lemmas.SimplyConnectedFour.Proofs.Boundary.Homeomorph
import Canon.Lemmas.SimplyConnectedFour.Proofs.Boundary.IsometryTransport
import Canon.Lemmas.SimplyConnectedFour.Proofs.Closed.Homeomorph
import Canon.TopManifold.SimplyConnectedFour.Statements

/-!
# The theorems of Freedman and Boyer on smooth simply connected 4-manifolds

Both parts: manifolds with isometric forms have surgeries on circles to one manifold in which the
two families of spheres have dual classes; excess crossings are removed by topological Whitney
moves along flat discs; then surgery on one family is surgery on the other.
-/

open AlgebraicTopology SimplyConnectedFour HandleCalculus.Wall
open scoped Manifold ContDiff

namespace TopManifold

/-- **The theorems of Freedman and Boyer for smooth manifolds.** A compact simply connected
oriented smooth 4-manifold is determined up to homeomorphism by its intersection form, when it is
closed, and relative to the boundary when that is an integral homology sphere.

Route: isometric forms give surgeries on circles to one manifold whose spheres pair to the
identity matrix (`SimplyConnectedFour.exists_dualSystems`; for fillings
`SimplyConnectedFour.exists_relativeDualSystems`), in place of an h-cobordism.  The spheres are
put in position by finger moves (`SimplyConnectedFour.exists_position`), and the disc embedding
theorem, in the form `DiscEmbedding.exists_flatDiscs_of_dualSpheres` which keeps given boundary
tubes, gives the Whitney moves (`SimplyConnectedFour.exists_homeomorph_whitney_of_flatDiscs`).
The crossed families are exchanged (`TopManifold.SphereSurgery.exists_homeomorph_of_dual_systems`;
for fillings in the double, `SimplyConnectedFour.exists_homeomorph_of_double`).  A homeomorphism
of the boundaries is first made smooth (`SimplyConnectedFour.exists_bordisms_of_isometry`).  Only
smooth manifolds occur, so neither the Kirby-Siebenmann invariant nor five-dimensional handle
theory is used. -/
theorem exists_homeomorph_of_simplyConnected_of_isometry_proved :
    (∀ (X Y : Type)
      [TopologicalSpace X] [T2Space X] [CompactSpace X] [SimplyConnectedSpace X]
      [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X] [IsManifold (𝓡 4) ∞ X]
      [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [SimplyConnectedSpace Y]
      [ChartedSpace (EuclideanSpace ℝ (Fin 4)) Y] [IsManifold (𝓡 4) ∞ Y]
      (oX : Manifold.Orientation (𝓡 4) X) (oY : Manifold.Orientation (𝓡 4) Y),
      (∃ P, Manifold.IsHomologyIntersectionForm oX (k := 2) P) ∧
        ∀ P Q, Manifold.IsHomologyIntersectionForm oX (k := 2) P →
          Manifold.IsHomologyIntersectionForm oY (k := 2) Q →
          ∀ φ : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
                (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)) ≃ₗ[ℤ]
              (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
                (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)),
            (∀ x y, Q (φ x) (φ y) = P x y) →
              ∃ f : X ≃ₜ Y, oX.HomeomorphPreserves oY f) ∧
    ∀ (X Y M N : Type)
      [TopologicalSpace X] [T2Space X] [CompactSpace X] [SimplyConnectedSpace X]
      [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
      [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [SimplyConnectedSpace Y]
      [ChartedSpace (EuclideanHalfSpace 4) Y] [IsManifold (𝓡∂ 4) ∞ Y]
      [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
      [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
      (oX : Manifold.Orientation (𝓡∂ 4) X) (oY : Manifold.Orientation (𝓡∂ 4) Y)
      (oM : Manifold.Orientation (𝓡 3) M) (oN : Manifold.Orientation (𝓡 3) N)
      (i : M → X) (j : N → Y) (h : M ≃ₜ N),
      oM.IsBoundary i oX → oN.IsBoundary j oY →
        Manifold3.IsIntegralHomologySphere (𝓡 3) M → Manifold3.IsIntegralHomologySphere (𝓡 3) N →
        oM.HomeomorphPreserves oN h →
      (∃ P, Manifold.IsHomologyIntersectionForm oX (k := 2) P) ∧
        ∀ P Q, Manifold.IsHomologyIntersectionForm oX (k := 2) P →
          Manifold.IsHomologyIntersectionForm oY (k := 2) Q →
          ∀ φ : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
                (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)) ≃ₗ[ℤ]
              (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
                (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)),
            (∀ x y, Q (φ x) (φ y) = P x y) →
              ∃ f : X ≃ₜ Y, ∀ m, f (i m) = j (h m) := by
  refine ⟨fun X Y => ?_, fun X Y M N => ?_⟩
  · intro _ _ _ _ _ _ _ _ _ _ _ _ oX oY
    refine ⟨exists_isHomologyIntersectionForm oX, fun P Q hP hQ φ hφ => ?_⟩
    have : SimplyConnectedSpace (ofEuclidean X oX).carrier := ‹SimplyConnectedSpace X›
    have : SimplyConnectedSpace (ofEuclidean Y oY).carrier := ‹SimplyConnectedSpace Y›
    obtain ⟨f, x, hd, hp⟩ := exists_homeomorph_closed_of_isometry (ofEuclidean X oX)
      (ofEuclidean Y oY) ((isHomologyIntersectionForm_ofEuclidean_iff oX P).1 hP)
      ((isHomologyIntersectionForm_ofEuclidean_iff oY Q).1 hQ) φ hφ
    exact exists_homeomorphPreserves_of_ofEuclidean oX f hd hp
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ oX oY oM oN i j h hi hj hM hN hh
    obtain ⟨P₀, hP₀, -⟩ := Forms.exists_unimodular_form_of_homologySphere hi hM
    refine ⟨⟨P₀, hP₀⟩, fun P Q hP hQ φ hφ => ?_⟩
    obtain ⟨B, W, W', PW, QW, g, hW, hW', hB, hPW, -, hQW, -, hg, hext⟩ :=
      exists_bordisms_of_isometry hi hj hM hh hP hQ hφ
    obtain ⟨f, hf⟩ := exists_homeomorph_outEnd_of_isometry hB hPW hQW g hg
    exact hext f hf

end TopManifold
