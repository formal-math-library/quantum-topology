/-
The rings and strands of the picture present the level model joined to a sphere.
-/
import Canon.Trisection.Proofs.ChainMail.Picture.BlockPictures
import Canon.Trisection.Proofs.ChainMail.Picture.Join
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.Picture.Tubes
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Existence
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.PairValue

/-!
# The picture of a level model

The row of blocks of a combinatorial 4-manifold has a link with tubes along which its level set is
pictured in stars.  Surgery on the rings of the tetrahedra with the strands of the triangles,
framed by their tubes, is then the level model with the cores of its tori, joined to the sphere
along one pair of discs for each 4-simplex.

## Main results

* `HandleCalculus.ChainMail.exists_pairPresentation_isSphereJoin`
* `HandleCalculus.ChainMail.exists_levelModel_picture`
-/

open Set Metric Function Topology
open scoped Manifold ContDiff
open Canon (ClosedOrientedManifold OrientedCombinatorialFourManifold SphereThree toSphereThree)
open Canon.CraneYetter Canon.Link Canon.Link.IsOpenTubeFamily Canon.OrderedSimplicialComplex

noncomputable section

namespace HandleCalculus.ChainMail

attribute [local instance high] instBEqOfDecidableEq

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {V : Type} [DecidableEq V] [Fintype V] {W : OrientedCombinatorialFourManifold V}
  {A : Bool → BlockArcs} {Y : ClosedOrientedManifold 3}
  {β : levelSet W.toAbstractSimplicialComplex level → Y.carrier}
  {torus : W.Simplex 2 → Circle × ℂ → Y.carrier}

/-- **The rings and the strands of a picture present the joined level.** For block pictures with
the quarter turn as map of angles, the rings in the blackboard framing and the strands framed by
their tubes are a pair presentation of a join of the level model with the sphere. -/
theorem exists_pairPresentation_isSphereJoin (h : IsLevelModel W Y β torus)
    (hend : ∀ b, (A b).endAt = arcEnd b) {H : (Fin 4 → ℝ) → ℂ × ℝ}
    (P : ∀ b, BlockPicture (A b) (blockExterior (ι := Fin 5) level corner) (blockFaceSet b)
      (fun k y => if fingerSign b k then H (y ∘ (fingerFace b k).succAbove)
        else fingerMirror (H (y ∘ (fingerFace b k).succAbove)))
      blockRim fun j y => quarterTurn (meridian (arcTriangle j) y))
    {K₀ : Canon.Link} {tube : Fin K₀.numComponents → ℝ × ℂ → E}
    {ring : W.Simplex 3 → Fin K₀.numComponents}
    {comp : (W.Simplex 3 × Bool) × Fin 4 → Fin K₀.numComponents}
    (T : IsPicturedTubes (blockRow W) (capRow W) strandUp (simplexPlace W)
      (fun ξ => A (isPositive W ξ)) (fingerSide W) K₀ tube ring comp)
    (hK : (isBlockRow_level W hend).rowArcs.IsRowLink K₀)
    (himm : ∀ i t, deriv (K₀.shadow i) t ≠ 0)
    (hframe : K₀.HasTubeFramings tube (K₀.blackboard himm).framingNumber) :
    ∃ strand : W.Simplex 2 ↪ Fin K₀.numComponents,
      (∀ z, strand (strandTriangle W z.1 z.2) = comp z) ∧ range strand = (range ring)ᶜ ∧
      ∀ {m n : ℕ} (e₂ : Fin m ≃ W.Simplex 2) (e₃ : Fin n ≃ W.Simplex 3),
        ∃ (N : ClosedOrientedManifold 3) (T' : Fin m → ℝ → TangentBundle (𝓡 3) N.carrier),
          IsPairPresentation N T'
            ((K₀.blackboard himm).selectComponents
              (e₃.toEmbedding.trans ⟨ring, T.injective_ring⟩))
            ((tubeLink T.isOpenTubeFamily).selectComponents (e₂.toEmbedding.trans strand))
            (Equiv.refl _) ∧
          IsSphereJoin (W.Simplex 4) Y (fun i => torusBand W torus (e₂ i)) N T' := by
  have R := isBlockRow_level W hend
  obtain ⟨Q₀, -, hQ₀⟩ := exists_levelPicture W hend P T _
    (fun ξ a => by simp [IsBlockRow.rowArcs, blockEnd, hend])
    (fun ξ a => by simp [IsBlockRow.rowArcs, blockEnd, hend]) hK
  obtain ⟨t, S⟩ := exists_isPicturedSpace W quarterTurn
  obtain ⟨Q, hregion, hface, htorus, hs⟩ := S.exists_starPicture R T
    (fun ξ => (nonempty_levelBlockPicture ξ (P (isPositive W ξ))).some)
    (strand := Q₀.strand) Q₀.injective_strand Q₀.range_strand fun ξ a => by
      rw [hend, ← strandTriangle_arcEnd ξ a false]
      exact hQ₀ (_, _)
  have hrange : range Q.strand = (range ring)ᶜ := Q.range_strand
  refine ⟨⟨Q.strand, Q.injective_strand⟩, fun z => by rw [← hQ₀ z]; exact congrFun hs _, hrange,
    fun {m n} e₂ e₃ => ?_⟩
  have hA : (K₀.blackboard himm).toLink.IsOpenTubeFamily tube := T.isOpenTubeFamily
  let A₀ : ArchSystem (K₀.blackboard himm).toLink (W.Simplex 3) := T.archSystem R.paired
  obtain ⟨N, ψ, σ, g⟩ := (isOpenTubeFamily_select hA (ringEmbedding A₀ e₃)).exists_isSurgeryGluing
  refine ⟨N, fun i u => tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree)
    ⟨K₀.curve (Q.strand (e₂ i)) u, normalField tube Complex.I (Q.strand (e₂ i)) u⟩,
    ⟨?_, _, ψ, σ, ⟨isOpenTubeFamily_select hA (ringEmbedding A₀ e₃),
      fun i => hframe.2 (ring (e₃ i))⟩, g, fun i u => rfl⟩,
    isSphereJoin_of_picture (L := K₀.blackboard himm) (T := T) hend h S Q hregion hface htorus
      (fun z => by rw [hs, hQ₀])
      (fun ξ a => hK.runsAlong_arc (ξ, a)) e₃ g e₂⟩
  refine disjoint_left.2 ?_
  rintro x ⟨p, hp, rfl⟩ ⟨q, hq, hqx⟩
  obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hp
  obtain ⟨j, u, rfl⟩ := mem_iUnion.1 hq
  have hm : Q.strand (e₂ i) ∈ (range ring)ᶜ := hrange ▸ mem_range_self _
  exact hm ⟨e₃ j, (K₀.eq_imp _ _ _ _ hqx).1⟩

/-- **The picture of a level model.** Some row of traced blocks has a link, immersed in the plane
and with tubes of the blackboard framing, whose rings and strands present the level model joined
to the sphere. -/
theorem exists_levelModel_picture (h : IsLevelModel W Y β torus) :
    ∃ (A : Bool → BlockArcs) (hend : ∀ b, (A b).endAt = arcEnd b) (K₀ : Canon.Link)
      (tube : Fin K₀.numComponents → ℝ × ℂ → E) (ring : W.Simplex 3 → Fin K₀.numComponents)
      (comp : (W.Simplex 3 × Bool) × Fin 4 → Fin K₀.numComponents)
      (T : IsPicturedTubes (blockRow W) (capRow W) strandUp (simplexPlace W)
        (fun ξ => A (isPositive W ξ)) (fingerSide W) K₀ tube ring comp)
      (himm : ∀ i t, deriv (K₀.shadow i) t ≠ 0) (strand : W.Simplex 2 ↪ Fin K₀.numComponents),
      (∀ b, HasBlockShadow b (A b)) ∧ (isBlockRow_level W hend).rowArcs.IsRowLink K₀ ∧
      K₀.HasTubeFramings tube (K₀.blackboard himm).framingNumber ∧
      (∀ z, strand (strandTriangle W z.1 z.2) = comp z) ∧ range strand = (range ring)ᶜ ∧
      ∀ {m n : ℕ} (e₂ : Fin m ≃ W.Simplex 2) (e₃ : Fin n ≃ W.Simplex 3),
        ∃ (N : ClosedOrientedManifold 3) (T' : Fin m → ℝ → TangentBundle (𝓡 3) N.carrier),
          IsPairPresentation N T'
            ((K₀.blackboard himm).selectComponents
              (e₃.toEmbedding.trans ⟨ring, T.injective_ring⟩))
            ((tubeLink T.isOpenTubeFamily).selectComponents (e₂.toEmbedding.trans strand))
            (Equiv.refl _) ∧
          IsSphereJoin (W.Simplex 4) Y (fun i => torusBand W torus (e₂ i)) N T' := by
  obtain ⟨H, hH⟩ := exists_blockPictures_quarterTurn
  choose A hend hA P using hH
  obtain ⟨K₀, tube, ring, comp, hK, -, T, himm, hframe⟩ :=
    exists_picturedTubes (isBlockRow_level W hend)
  obtain ⟨strand, h1, h2, h3⟩ := exists_pairPresentation_isSphereJoin h hend
    (fun b => (P b).some) T hK himm hframe
  exact ⟨A, hend, K₀, tube, ring, comp, T, himm, strand, hA, hK, hframe, h1, h2, h3⟩

end HandleCalculus.ChainMail

end
