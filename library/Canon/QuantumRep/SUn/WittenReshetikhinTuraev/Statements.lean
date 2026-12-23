/-
The geometric quantisations of the moduli of flat SU(N)-connections give the SU(N) theory of
Witten, Reshetikhin and Turaev: statement.
-/
import Canon.Homfly.SUNSkein
import Canon.LinearAlgebra.ProjectiveGeneralLinearGroup
import Canon.QuantumRep.SUn.MappingClassRep
import Canon.QuantumRep.SUn.WittenReshetikhinTuraev
import Canon.ReshetikhinTuraev.GraphTQFT
import Canon.Surface.ClosedOriented
import Canon.TensorCat.AdditiveCompletion
import Canon.TensorCat.Modular
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Projectivization.Basic

/-!
# Geometric quantisation and the skein theory of `SU(N)`

* `QuantumRep.SUn.exists_projectiveEquiv_skeinTheory`: the flat sections of the projectivised
  bundle of level-`k` quantisations form, with their action of mapping classes, the projective
  space of the surface in the skein theory of `SU(N)` at level `k`.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR FlatConnection
open scoped Manifold ContDiff LinearAlgebra.Projectivization

noncomputable section

namespace QuantumRep.SUn

/-- **Andersen and Ueno: geometric quantisation gives the `SU(N)` theory of Witten, Reshetikhin
and Turaev.**  Let `N ≥ 2`, `k ≥ 1` and `g ≥ 2`.  Let `X` be a closed oriented surface of genus
`g` with some Lagrangian subspace and `p` a point of it.  A point `σ` of Teichmüller space makes
`X` a curve `C_σ` with the orientation of `X`.  As `QuantumModuli` puts `-*` on the moduli, `σ` is
read there by the uniformisation of the conjugate curve, whose moduli space that is: the markings
`μ` of `X` less `p` are those for the orientation opposite to that of `X`.  They exist, and for
each of them the following holds.

*Geometric side.*  The moduli space of flat `SU(N)`-connections with trivial holonomy at `p` has
the prequantum bundle `L`, ample for all complex structures of Teichmüller space; the spaces
`H⁰(M_σ, L^k)` are finite-dimensional, Hitchin's connection of their projectivisations has a flat
section through every non-zero vector, and the mapping class group of `X` acts on these flat
sections.

*Skein side.*  Blanchet's category `H^{SU(N)}_k` is the completed category `H^{N,k}` at
`s = exp(πi/(N+k))`, `x = exp(-πi/(N(N+k)))` with direct sums.  It is modular, and for every
square root of its dimension it has a field theory; in each such theory let `V(X)` be the space
of `X` without marked points.  A diffeomorphism acts on it by the map of its mapping cylinder, and
this gives a projective representation `a` of the mapping class group of `X` on `V(X)`.

*Conclusion.*  A bijection `e` from `ℙ(V(X))` to the flat sections is at each point of Teichmüller
space the projectivisation of a linear isomorphism onto the fibre, so an isomorphism of projective
spaces, and it carries the action of each mapping class on `V(X)` to its action on flat sections.

Catalogue: qt-thm-w-andersenueno-wrt-spaces-are-the-geometric-quanti
First proved or stated (we believe): Andersen, Ueno (2011), Construction of the Witten-Reshetikhin-Turaev TQFT from conformal field theory (published 2015).
See more: andersen-ueno-rt-from-cft p.4
Convention: `p` serves only to mark `X`; with `-*`, `M` at `h` is bundles on the conjugate of `ℍ/h(π)` (`IsThetaIdentification`), so `h` reverses `X`, `C_σ` keeps it, as the twist needs: a right twist of `X` is `e^(2πih)` on both sides; cylinders take `f` incoming; weights, `D` immaterial projectively. -/
theorem exists_projectiveEquiv_skeinTheory (N g : ℕ) (k : ℕ+) (hN : 2 ≤ N) (hg : 2 ≤ g)
    (X : ExtendedSurface) (hX : Surface.IsOfType X.surface.carrier g 0 0)
    (p : X.surface.carrier) (q : ({p}ᶜ : Set X.surface.carrier))
    (x s : ℂˣ)
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I / (N + (k : ℕ))))
    (hx : (x : ℂ) = Complex.exp (-(Real.pi * Complex.I) / (N * (N + (k : ℕ))))) :
    let H := TensorCat.additiveCompletion (Homfly.SUNSkeinCategory ℂ N x s)
    let θ : 𝟭 H ≅ 𝟭 H := TensorCat.additiveTwist (Homfly.SUNSkeinCategory.twist x s)
    let Sg : Surface.ClosedOriented X.surface.carrier g := ⟨-X.surface.orientation, hX⟩
    let S₀ : DecoratedSurface H := ⟨X, ∅, Set.finite_empty, Set.injOn_empty _⟩
    (∃ μ : Surface.PuncturedExtension p q ≃* SurfaceGroupExtension g,
      MarkingPreservesOrientation Sg.orientation μ) ∧
    TensorCat.IsModular ℂ θ ∧ (∃ Q : QuantumModuli g N 0, Q.IsAmple) ∧
    ∀ (μ : Surface.PuncturedExtension p q ≃* SurfaceGroupExtension g)
      (hμ : MarkingPreservesOrientation Sg.orientation μ)
      (Q : QuantumModuli g N 0), Q.IsAmple →
      (∀ h hh, FiniteDimensional ℂ (Q.verlindeFibre k h hh)) ∧
      (∃ (u : (SurfaceGroupExtension g →* Matrix.SpecialLinearGroup (Fin 2) ℝ) →
            (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
              ({p : Q.Total // Q.proj p ∈ irreducibleModuli g N 0} → ℂ) →ₗ[ℂ]
                ({p : Q.Total // Q.proj p ∈ irreducibleModuli g N 0} → ℂ))
          (hu : Q.IsProjectiveHitchinConnection k u) (ρ : _),
        Q.IsQuantumRepresentation k u Sg μ hg (le_trans one_le_two hN) hμ hu ρ
          (Set.empty_subset _)) ∧
      ∀ (u : (SurfaceGroupExtension g →* Matrix.SpecialLinearGroup (Fin 2) ℝ) →
            (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
              ({p : Q.Total // Q.proj p ∈ irreducibleModuli g N 0} → ℂ) →ₗ[ℂ]
                ({p : Q.Total // Q.proj p ∈ irreducibleModuli g N 0} → ℂ))
          (hu : Q.IsProjectiveHitchinConnection k u) (ρ : _),
        Q.IsQuantumRepresentation k u Sg μ hg (le_trans one_le_two hN) hμ hu ρ
            (Set.empty_subset _) →
        ∀ D : ℂ, D ^ 2 = TensorCat.premodularDim ℂ θ →
          (∃ (obj : DecoratedSurface H → ModuleCat.{0} ℂ)
            (map : ∀ {S T : DecoratedSurface H}, DecoratedCobordism S T → (obj S ⟶ obj T))
            (m : ∀ S T : DecoratedSurface H, obj S ⊗ obj T ≅ obj (S.sum T))
            (η : 𝟙_ (ModuleCat.{0} ℂ) ≅ obj DecoratedSurface.empty),
            ReshetikhinTuraev.IsGraphTQFT ℂ θ D obj map m η) ∧
          ∀ (obj : DecoratedSurface H → ModuleCat.{0} ℂ)
            (map : ∀ {S T : DecoratedSurface H}, DecoratedCobordism S T → (obj S ⟶ obj T))
            (m : ∀ S T : DecoratedSurface H, obj S ⊗ obj T ≅ obj (S.sum T))
            (η : 𝟙_ (ModuleCat.{0} ℂ) ≅ obj DecoratedSurface.empty),
            ReshetikhinTuraev.IsGraphTQFT ℂ θ D obj map m η →
            FiniteDimensional ℂ (obj S₀) ∧
            ∃ a : Surface.Mod Sg.orientation (∅ : Set X.surface.carrier) →*
                LinearEquiv.ProjGenLinGroup ℂ (obj S₀),
              (∀ (f : X.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ X.surface.carrier)
                (hf : f.toHomeomorph ∈
                  Surface.diffeoGroup Sg.orientation (∅ : Set X.surface.carrier)),
                (∃ M : DecoratedCobordism S₀ S₀, M.IsMappingCylinder f) ∧
                ∀ M : DecoratedCobordism S₀ S₀, M.IsMappingCylinder f →
                  ∃ A : obj S₀ ≃ₗ[ℂ] obj S₀, A.toLinearMap = (map M).hom ∧
                    a (QuotientGroup.mk ⟨f.toHomeomorph, hf⟩) = QuotientGroup.mk A) ∧
              ∃ e : ℙ ℂ (obj S₀) ≃ Q.FlatProjectiveSection k u hu, ∀ h hh,
                IsEquivariantProjectiveIso
                  (fun y (w : Q.verlindeFibre k h hh) => Q.IsValueAt k u hu h y w) a ρ e :=
  sorry

end QuantumRep.SUn

end
