/-
Sutured Floer homology: invariance, surface decomposition, tautness and products.
-/
import Canon.FurtherNotions.InducedSystem
import Canon.StatementNotions.SuturedFloerHomology
import Canon.Sutured.DecomposingSurface
import Canon.Sutured.DiagramMove
import Canon.Sutured.Floer.Coefficients
import Canon.Sutured.Floer.DecomposedDiagram
import Mathlib.Algebra.DirectSum.Module

/-!
# Theorems on sutured Floer homology

* `Sutured.isSFH_invariance`: existence of admissible diagrams, their connection by moves and
  independence of the group from all choices.
* `Sutured.isSFH_surfaceDecomposition`: Juhász's decomposition theorem.
* `Sutured.isTaut_iff_nontrivial_of_isSFH`, `Sutured.isProduct_iff_of_isSFH`: detection theorems.
-/

open scoped Manifold ContDiff DirectSum
open FurtherNotions (DecomposedDiagram)
open StatementNotions (IsSuturedFloerHomology)

namespace Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡∂ 3) M}

/-- Invariance of sutured Floer homology.  Every balanced sutured manifold `(M, γ)` has an
admissible balanced diagram.  Any two admissible diagrams are connected by isotopies, handleslides,
stabilisations and destabilisations through admissible diagrams, followed by a diffeomorphism of
diagrams that is compatible up to isotopy with the identifications.

Every diagram has data for nearly symmetric structures.  On all admissible diagrams, with any data,
there are coherent systems of orientations for which the homology, along a generic path of
structures, is one group `SFH(M, γ)` up to isomorphism.  These systems can be chosen to extend any
one given on an admissible diagram whose surface is connected or has no component with just one
lower circle.  Over the field with two elements no system is needed: along a generic path all
systems give the same group, and it is the same for all admissible diagrams and data.

The clauses about data are for diagrams with non-empty surface, as the empty one, that of the empty
manifold, has none to choose.  The same claim for the summands of single `Spin^c` structures is not
part of this statement.

Convention: a given system is carried where Σ is connected or no component has just one lower circle (d>1, p.15), else false for disconnected M; as in OS 7.3 the systems of all diagrams correspond, with isomorphic groups; empty Σ: no data; carried means extended to systems on all diagrams, with all data, whose groups are isomorphic for admissible diagrams; homology is along a generic path of structures; over Z/2 all systems give one group.

Catalogue: qt-thm-w-invariance-of-sutured-floer-homology
First proved or stated (we believe): Juhász (2006), Holomorphic discs and sutured manifolds. -/
theorem isSFH_invariance (γ : SuturedManifold o) (hγ : γ.IsBalanced) :
    (∃ D : BalancedDiagram γ, D.IsAdmissible ∧ (Nonempty M → Nonempty D.Surface)) ∧
    (∀ D D' : BalancedDiagram γ, D.IsAdmissible → D'.IsAdmissible →
      ∃ D'' : BalancedDiagram γ, Relation.ReflTransGen BalancedDiagram.IsAdmissibleMove D D'' ∧
        D''.AreDiffeomorphic D') ∧
    (∀ (D : BalancedDiagram γ) [Nonempty D.Surface],
      Nonempty (SurfaceFloerData (Set.range ∘ D.lower) (Set.range ∘ D.upper)) ∧
      ∀ T : SurfaceFloerData (Set.range ∘ D.lower) (Set.range ∘ D.upper),
        Nonempty T.Orientations) ∧
    (∃ A : ModuleCat.{0} ℤ, ∀ (D : BalancedDiagram γ) [Nonempty D.Surface], D.IsAdmissible →
      ∀ T : SurfaceFloerData (Set.range ∘ D.lower) (Set.range ∘ D.upper), ∃ or : T.Orientations,
        T.HoldsForGenericPath fun J => Nonempty (T.homology J or Set.univ ≃+ A)) ∧
    (∀ (D₀ : BalancedDiagram γ) [Nonempty D₀.Surface], D₀.IsAdmissible →
      (ConnectedSpace D₀.Surface ∨
        ∀ i, ∃ j, j ≠ i ∧ D₀.lower j 1 ∈ connectedComponent (D₀.lower i 1)) →
      ∀ (T₀ : SurfaceFloerData (Set.range ∘ D₀.lower) (Set.range ∘ D₀.upper))
        (or₀ : T₀.Orientations),
      ∃ (or : ∀ (D : BalancedDiagram γ) [Nonempty D.Surface]
          (T : SurfaceFloerData (Set.range ∘ D.lower) (Set.range ∘ D.upper)), T.Orientations)
        (A : ModuleCat.{0} ℤ), or D₀ T₀ = or₀ ∧
        ∀ (D : BalancedDiagram γ) [Nonempty D.Surface], D.IsAdmissible →
          ∀ T : SurfaceFloerData (Set.range ∘ D.lower) (Set.range ∘ D.upper),
            T.HoldsForGenericPath fun J => Nonempty (T.homology J (or D T) Set.univ ≃+ A)) ∧
    ∃ A : ModuleCat.{0} ℤ, ∀ (D : BalancedDiagram γ) [Nonempty D.Surface], D.IsAdmissible →
      ∀ T : SurfaceFloerData (Set.range ∘ D.lower) (Set.range ∘ D.upper),
        T.HoldsForGenericPath fun J => ∀ or : T.Orientations,
          Nonempty (FurtherNotions.suturedFloerHomology (ZMod 2) J or ≃+ A) :=
  sorry

/-- Juhász's surface decomposition theorem: let a balanced sutured manifold `(M, γ)` be decomposed
into a balanced one `(M', γ')` along a nice surface.  With the system of orientations that the
decomposition induces on `(M', γ')`, the group `SFH(M', γ')` is the sum of `SFH(M, γ, s)` over the
outer structures `s`, and `SFH(M, γ)` is the direct sum of `SFH(M', γ')` and a further group.

The system on `(M, γ)` is given on an admissible diagram whose surface is connected or has no
component with just one lower circle; there is one of the latter kind.  The given system extends to
systems on all diagrams, with any data, for which all admissible diagrams have the same groups
`SFH(M, γ)`, which is finitely generated, and `SFH(M, γ, s)`.  It induces systems through a surface
diagram of the decomposition: an admissible diagram of `(M, γ)` with a region off which lie exactly
the generators of outer structure, and whose decomposed diagram is an admissible diagram of
`(M', γ')`.  Induced systems exist there and all have the group `SFH(M', γ')`, and every other
admissible diagram of `(M', γ')` has systems with this group.  Over the field with two elements all
systems on admissible diagrams of `(M, γ)` give one group.

First proved or stated (we believe): Juhász (2006), Floer homology and surface decompositions.
See more: juhasz-holomorphic-discs-sutured p.18
Convention: the system of (M,γ) is given where Σ is connected or no component has just one lower circle (p.18: d>1; OS Def. 3.12), else false for disconnected M; systems are induced on the decomposed diagram of one surface diagram, others have systems with the same groups; empty Σ: no data; systems are invariant under sums with spheres by definition; the given one extends to all diagrams of (M,γ), with the same groups if admissible.

Catalogue: qt-thm-w-juhasz-surface-decomposition-theorem-for-sutured -/
theorem isSFH_surfaceDecomposition {M' : Type} [TopologicalSpace M']
    [ChartedSpace (EuclideanHalfSpace 3) M'] [IsManifold (𝓡∂ 3) ∞ M'] [CompactSpace M']
    [T2Space M'] {o' : Manifold.Orientation (𝓡∂ 3) M'}
    (γ : SuturedManifold o) (γ' : SuturedManifold o') (S : DecomposingSurface γ)
    (hγ : γ.IsBalanced) (hγ' : γ'.IsBalanced) (hS : S.IsNice) (h : S.IsDecomposition γ') :
    (∃ D : BalancedDiagram γ, D.IsAdmissible ∧ (Nonempty M → Nonempty D.Surface) ∧
      ∀ i, ∃ j, j ≠ i ∧ D.lower j 1 ∈ connectedComponent (D.lower i 1)) ∧
    (∀ (D : BalancedDiagram γ) [Nonempty D.Surface],
      Nonempty (SurfaceFloerData (Set.range ∘ D.lower) (Set.range ∘ D.upper)) ∧
      ∀ T : SurfaceFloerData (Set.range ∘ D.lower) (Set.range ∘ D.upper),
        Nonempty T.Orientations) ∧
    (∀ (D' : BalancedDiagram γ') [Nonempty D'.Surface],
      Nonempty (SurfaceFloerData (Set.range ∘ D'.lower) (Set.range ∘ D'.upper)) ∧
      ∀ T' : SurfaceFloerData (Set.range ∘ D'.lower) (Set.range ∘ D'.upper),
        Nonempty T'.Orientations) ∧
    (Nonempty M → ∃ (D : BalancedDiagram γ) (_ : Nonempty D.Surface) (D' : BalancedDiagram γ')
        (_ : Nonempty D'.Surface) (Q : DecomposedDiagram (Set.range ∘ D.lower)
          (Set.range ∘ D.upper) (Set.range ∘ D'.lower) (Set.range ∘ D'.upper)),
      D.IsAdmissible ∧ D'.IsAdmissible ∧
      (∀ (x : D.Generator) (s : γ.Spinc), D.IsGeneratorSpinc x s →
        (S.IsOuter s ↔ (x : D.SymProduct) ∈ HeegaardFloer.torus fun _ => Q.regionᶜ)) ∧
      ∀ (D₀ : BalancedDiagram γ) [Nonempty D₀.Surface], D₀.IsAdmissible →
        (ConnectedSpace D₀.Surface ∨
          ∀ i, ∃ j, j ≠ i ∧ D₀.lower j 1 ∈ connectedComponent (D₀.lower i 1)) →
        ∀ (T₀ : SurfaceFloerData (Set.range ∘ D₀.lower) (Set.range ∘ D₀.upper))
          (or₀ : T₀.Orientations),
        ∃ (or : ∀ (D₁ : BalancedDiagram γ) [Nonempty D₁.Surface]
            (T₁ : SurfaceFloerData (Set.range ∘ D₁.lower) (Set.range ∘ D₁.upper)), T₁.Orientations)
          (A : ModuleCat.{0} ℤ) (B : γ.Spinc → ModuleCat.{0} ℤ) (A' : ModuleCat.{0} ℤ),
          or D₀ T₀ = or₀ ∧
          (∀ (D₁ : BalancedDiagram γ) [Nonempty D₁.Surface], D₁.IsAdmissible →
            ∀ T₁ : SurfaceFloerData (Set.range ∘ D₁.lower) (Set.range ∘ D₁.upper),
              IsSuturedFloerHomology (or D₁ T₁) A B) ∧
          (∀ (T : SurfaceFloerData (Set.range ∘ D.lower) (Set.range ∘ D.upper))
            (T' : SurfaceFloerData (Set.range ∘ D'.lower) (Set.range ∘ D'.upper)),
            (∃ or' : T'.Orientations, Q.IsInducedSystem (or D T) or') ∧
            ∀ or' : T'.Orientations, Q.IsInducedSystem (or D T) or' →
              T'.HoldsForGenericPath fun J => Nonempty (T'.homology J or' Set.univ ≃+ A')) ∧
          (∀ (D₁' : BalancedDiagram γ') [Nonempty D₁'.Surface], D₁'.IsAdmissible →
            ∀ T₁' : SurfaceFloerData (Set.range ∘ D₁'.lower) (Set.range ∘ D₁'.upper),
              ∃ or₁' : T₁'.Orientations,
                T₁'.HoldsForGenericPath fun J => Nonempty (T₁'.homology J or₁' Set.univ ≃+ A')) ∧
          Module.Finite ℤ A ∧
          Nonempty (A' ≃+ ⨁ s : {s : γ.Spinc // S.IsOuter s}, B s) ∧
          ∃ C : ModuleCat.{0} ℤ, Nonempty (A ≃+ A' × C)) ∧
    ∃ A : ModuleCat.{0} ℤ, ∀ (D : BalancedDiagram γ) [Nonempty D.Surface], D.IsAdmissible →
      ∀ T : SurfaceFloerData (Set.range ∘ D.lower) (Set.range ∘ D.upper),
        T.HoldsForGenericPath fun J => ∀ or : T.Orientations,
          Nonempty (FurtherNotions.suturedFloerHomology (ZMod 2) J or ≃+ A) :=
  sorry

/-- Sutured Floer homology detects tautness: a balanced sutured manifold with irreducible
underlying manifold is taut exactly when its sutured Floer homology is non-zero.  There is an
admissible diagram, and the claim holds for the homology of each one: with any of the data and
coherent systems of orientations that it has, and for a generic path of structures.  The diagram of
the empty manifold has empty surface, so it has no disks, and its homology is free on its
generators.

Convention: SFH(M, γ) is the homology of any admissible diagram, for every choice in its definition; for the empty surface, which takes no data and has no disks, it is the free group on the generators.

Catalogue: qt-thm-w-sutured-floer-homology-detects-tautness
First proved or stated (we believe): Juhász (2006), Holomorphic discs and sutured manifolds (vanishing if non-taut, proved by Ni); Juhász (2006), Floer homology and surface decompositions (non-vanishing if taut). -/
theorem isTaut_iff_nontrivial_of_isSFH (γ : SuturedManifold o) (hγ : γ.IsBalanced)
    (hM : Manifold3.IsIrreducible M) :
    (∃ D : BalancedDiagram γ, D.IsAdmissible) ∧
    (∀ (D : BalancedDiagram γ) [IsEmpty D.Surface], D.IsAdmissible →
      (γ.IsTaut ↔ Nontrivial (D.Generator →₀ ℤ))) ∧
    ∀ (D : BalancedDiagram γ) [Nonempty D.Surface], D.IsAdmissible →
      (∃ T : SurfaceFloerData (Set.range ∘ D.lower) (Set.range ∘ D.upper),
        Nonempty T.Orientations) ∧
      ∀ (T : SurfaceFloerData (Set.range ∘ D.lower) (Set.range ∘ D.upper)) (or : T.Orientations),
        T.HoldsForGenericPath fun J => (γ.IsTaut ↔ Nontrivial (T.homology J or Set.univ)) :=
  sorry

/-- Sutured Floer homology detects products: for a balanced sutured manifold with irreducible
underlying manifold, sutured Floer homology is isomorphic to the integers exactly for product
sutured manifolds.  There is an admissible diagram, and the claim holds for the homology of each
one: with any of the data and coherent systems of orientations that it has, and for a generic path
of structures.  The diagram of the empty manifold has empty surface, so it has no disks, and its
homology is free on its generators.

Convention: SFH(M, γ) is the homology of any admissible diagram, for every choice in its definition; for the empty surface, which takes no data and has no disks, it is the free group on the generators.

Catalogue: qt-thm-w-sutured-floer-homology-detects-product-sutured-m
First proved or stated (we believe): Juhász (2006), Holomorphic discs and sutured manifolds [product case; non-taut vanishing by Ni]; Juhász (2006), Floer homology and surface decompositions [lower bound for taut non-products]; Ni (2008), Corrigendum to "Knot Floer homology detects fibred knots" [final step of lower bound]. -/
theorem isProduct_iff_of_isSFH (γ : SuturedManifold o) (hγ : γ.IsBalanced)
    (hM : Manifold3.IsIrreducible M) :
    (∃ D : BalancedDiagram γ, D.IsAdmissible) ∧
    (∀ (D : BalancedDiagram γ) [IsEmpty D.Surface], D.IsAdmissible →
      (Nonempty ((D.Generator →₀ ℤ) ≃+ ℤ) ↔ γ.IsProduct)) ∧
    ∀ (D : BalancedDiagram γ) [Nonempty D.Surface], D.IsAdmissible →
      (∃ T : SurfaceFloerData (Set.range ∘ D.lower) (Set.range ∘ D.upper),
        Nonempty T.Orientations) ∧
      ∀ (T : SurfaceFloerData (Set.range ∘ D.lower) (Set.range ∘ D.upper)) (or : T.Orientations),
        T.HoldsForGenericPath fun J => (Nonempty (T.homology J or Set.univ ≃+ ℤ) ↔ γ.IsProduct) :=
  sorry

end Sutured
