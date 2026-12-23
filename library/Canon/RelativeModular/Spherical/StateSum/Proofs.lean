/-
Proof of the invariance of the state sum of modified 6j-symbols.
-/
import Canon.Lemmas.Knot.AmbientIsotopic
import Canon.Lemmas.TopManifold.Closed
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.FaceBases
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.Independence
import Canon.RelativeModular.Spherical.StateSum.Proofs.TameLink
import Canon.RelativeModular.Spherical.StateSum.Proofs.Topology
import Canon.RelativeModular.Spherical.StateSum.Proofs.Transport.StateSum
import Canon.RelativeModular.Spherical.StateSum.Statements
import Canon.SpineCalculus.HMoves.Proofs

/-!
# Triangulation independence of the modified 6j state sum: proof

Any two H-triangulations of a link are joined by H-moves, and along such a chain the state sum of
a class is constant; homeomorphisms carry state sums to state sums.

## Main results

* `RelativeModular.stateSum_independent_proved`
-/

open CategoryTheory MonoidalCategory
open scoped Manifold

universe w₁ w v u

namespace RelativeModular

open AlgebraicTopology TuraevViro SpineCalculus

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {G : Type w₁} [AddCommGroup G]

attribute [local instance 1100] CategoryStruct.toQuiver

/-- Triangulation independence of the modified 6j state sum: proof of `stateSum_independent`.

Route: that of Geer, Patureau-Mirand and Turaev. The proposition of Baseilhac and Benedetti on
moves is `hTriangulations_connected_by_hMoves_proved`. The Biedenharn–Elliott identity and the
orthonormality relation are `fiveTerm_categorySixJ` and `orthonormality_categorySixJ`, with the
fusion law `fusion_baseCard`; the bubble identity is deduced from the latter two inside
`TetComplex.Bubble.rankedSum_eq`. They give invariance under the moves
(`TetComplex.TwoThree.rankedSum_eq`, `TetComplex.Lune.rankedSum_eq`,
`TetComplex.Bubble.rankedSum_eq`). The lemma on admissible colourings at a move is carried by
`exists_toClass_eq_forall_isAdmissible`, `exists_admissible_of_luneHMove` and
`exists_admissible_of_bubbleHMove` (across a crushing by `exists_gauge_isAdmissible_comap`); with
them each step keeps the sum for some admissible colourings (`exists_rankedSum_eq_of_isHStep`).
The tetrahedral symmetry is used in the form of freedom from the ranking of the vertices and from
the numberings (`isRankFree_symbolSystem`, `rankedSum_eq_of_numberings`), and nondegeneracy of the
pairings gives the bases at the faces (`exists_stateSumData`). A change at one vertex keeps the
sum (`TetComplex.rankedSum_shift_single`), so the sum depends only on the class
(`rankedSum_eq_of_represents`, by the induction `reflTransGen_isAdmissible`), and the induction on
the moves is `stateSum_eq_of_isHMoveConnected`. Departures: scalar symbols in chosen bases replace
symbols in multiplicity modules (`SpineCalculus.stateSum_eq_rankedSum`); the colourings of the two
sides of a step come from one gauged cocycle on paths, where the source restricts that of the larger
side; isotopies are steps of the chain, along which the cocycle is carried
(`exists_rankedSum_eq_of_isIsotopic`); the change at a vertex sweeps its star by a bubble and 2–3
moves on complexes (`TetComplex.IsStarSphere.sweep_induction`, on the sphere `vertexSphere`) in
place of the dual skeleton; the tame link asked by the moves is
`SpineCalculus.HTriangulation.isTameLink`; homeomorphisms are treated by transport
(`SpineCalculus.stateSum_eq_of_homeomorph`); the class is read on loops, which commutes with
pullback (`onLoops_map`). -/
theorem stateSum_independent_proved (𝒞 : G → ObjectProperty C) (X : Set G) (d b : C → k)
    (hC : IsRelativeSpherical k 𝒞 X d)
    (hd : ∃ (I : ObjectProperty C) (t : ∀ V : C, (V ⟶ V) →ₗ[k] k), ModifiedTrace.IsIdeal I ∧
      FurtherTheory.IsAmbidextrousTrace k I t ∧
        ∀ V, IsGenericSimple k 𝒞 X V → I V ∧ t V (𝟙 V) = d V)
    (hb : IsStateSumWeight k 𝒞 X b)
    {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
    (o : Manifold.Orientation (𝓡 3) M) (L : Set M) (φ : singularCohomologyB ℤ M G 1) :
    (∀ (H : HTriangulation M L) (Φ : H.Colouring G),
      Φ.IsAdmissible X → Φ.Represents (onLoops φ) →
        Nonempty H.EdgeDirection ∧ Nonempty (RepresentativeSystem k 𝒞 X) ∧
        (∃ π, H.tri.IsPositiveNumbering o π) ∧
        ∀ (ε : H.EdgeDirection) (π : H.tri.Tet → Equiv.Perm (Fin 4))
          (A : RepresentativeSystem k 𝒞 X), H.tri.IsPositiveNumbering o π →
            (H.states Φ ε A).Finite ∧
              ∀ c ∈ H.states Φ ε A, Nonempty (H.FaceBases k 𝒞 X d c ε π)) ∧
    ∀ {M' : Type} [TopologicalSpace M'] [T2Space M'] [SecondCountableTopology M'] [CompactSpace M']
      [ConnectedSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) 1 M']
      (o' : Manifold.Orientation (𝓡 3) M') (L' : Set M') (φ' : singularCohomologyB ℤ M' G 1)
      (e : M ≃ₜ M'), o.HomeomorphPreserves o' e → e '' L = L' →
      singularCohomologyB.map ℤ G 1 (e : C(M, M')) φ' = φ →
      ∀ (H : HTriangulation M L) (Φ : H.Colouring G) (hΦ : Φ.IsAdmissible X)
        (ε : H.EdgeDirection) (π : H.tri.Tet → Equiv.Perm (Fin 4))
        (hπ : H.tri.IsPositiveNumbering o π) (A : RepresentativeSystem k 𝒞 X)
        (B : ∀ c ∈ H.states Φ ε A, H.FaceBases k 𝒞 X d c ε π)
        (H' : HTriangulation M' L') (Φ' : H'.Colouring G) (hΦ' : Φ'.IsAdmissible X)
        (ε' : H'.EdgeDirection) (π' : H'.tri.Tet → Equiv.Perm (Fin 4))
        (hπ' : H'.tri.IsPositiveNumbering o' π') (A' : RepresentativeSystem k 𝒞 X)
        (B' : ∀ c ∈ H'.states Φ' ε' A', H'.FaceBases k 𝒞 X d c ε' π'),
        Φ.Represents (onLoops φ) → Φ'.Represents (onLoops φ') →
          H.stateSum o d b Φ hΦ ε π hπ A B = H'.stateSum o' d b Φ' hΦ' ε' π' hπ' A' B' := by
  classical
  obtain ⟨I, t, -, ht, hd⟩ := hd
  have hC := hC.isAmbidextrousSpherical ⟨t, ⟨fun V W hV hW => ht.left V W (hd V hV).1 (hd W hW).1,
    fun V W hV hW => ht.right V W (hd V hV).1 (hd W hW).1⟩, fun V hV => (hd V hV).2⟩
  refine ⟨fun H Φ hΦ _ => exists_stateSumData o hC Φ hΦ, ?_⟩
  intro M' _ _ _ _ _ _ _ o' L' φ' e he hL hφ H Φ hΦ ε π hπ A B H' Φ' hΦ' ε' π' hπ' A' B' hr hr'
  refine stateSum_eq_of_homeomorph
    (fun H₁ Φ₁ hΦ₁ ε₁ π₁ hπ₁ A₁ B₁ H₂ Φ₂ hΦ₂ ε₂ π₂ hπ₂ A₂ B₂ r₁ r₂ => ?_)
    e he hL ((onLoops_map _ φ').symm.trans (congrArg onLoops hφ)) hΦ hπ B hΦ' hπ' B' hr hr'
  obtain ⟨μ⟩ := nonempty_rOrientation o'
  exact stateSum_eq_of_isHMoveConnected hC hb (onLoops φ') H₁ Φ₁ hΦ₁ ε₁ π₁ hπ₁ A₁ B₁ H₂ Φ₂ hΦ₂
    ε₂ π₂ hπ₂ A₂ B₂ r₁ r₂ ((hTriangulations_connected_by_hMoves_proved
      TopManifold.IsClosedManifold.of_chartedSpace μ (SpineCalculus.HTriangulation.isTameLink μ H₁)
      (HTriangulation.nonempty_set H₁)).2 _ _ H₁ H₂ (.refl _) (.refl _))

end RelativeModular
