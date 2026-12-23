import Canon.Other.Proofs.Lemmas.TQFT.Handlebody.Gates
import Canon.Other.Proofs.Lemmas.Topology.SmallLoops
import Canon.Other.Proofs.Lemmas.Topology.UniversalCover
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PantsLevel
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SpineLifts
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SpineRegions

/-!
# Admissible colourings read in the pieces of the surface

A spine of a handlebody dual to the discs of a pants decomposition has, with multiplicity, the
same triples of edges at its vertices as the decomposition has of curves round its pieces. So the
colourings of the spine are admissible exactly when they are admissible round every piece.

## Main results

* `Canon.EmbeddedTrivalentGraph.isEvenAdmissibleColouring_iff_sides`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon.EmbeddedTrivalentGraph

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [T2Space F] [CompactSpace F]

/-- A colouring of a spine dual to the discs of a pants decomposition is admissible exactly when
the colours of the three curves round each piece of the surface are. -/
theorem isEvenAdmissibleColouring_iff_sides {g : ℕ} (hg : 2 ≤ g)
    (o : ManifoldOrientation (𝓡 2) F)
    {oP : ManifoldOrientation ((𝓡 2).prod 𝓘(ℝ)) (F × openUnitInterval)}
    {c : F × openUnitInterval → standardHandlebodyUnion [g]}
    (hc : IsBoundaryCollar oP (standardHandlebodyOrientation [g]) c)
    {P : SimpleDiagram (𝓡 2) F} (hP : P.IsPantsDecomposition)
    {d : Fin P.numComponents → openUnitDisc → standardHandlebodyUnion [g]}
    (hd : ∀ i, IsMeridianDisc hc (P.component i) (d i))
    (Γ : EmbeddedTrivalentGraph (standardHandlebodyUnion [g]))
    (hΓ : IsDeformationRetract Γ.carrier) (φ : Fin P.numComponents ≃ Fin Γ.numEdges)
    (hdual : Γ.IsDualTo d φ) {b : Fin P.numComponents → ℝ × ℝ → F}
    (hb : ∀ i, IsAnnularBand (𝓡 2) (b i) ∧ ∀ t, b i (t, 0) = P.component i t)
    (hbd : Pairwise (Disjoint on fun i => Set.range (b i))) (p : ℕ)
    (σ : Fin Γ.numEdges → ℕ) :
    Γ.IsEvenAdmissibleColouring p σ ↔ (3 ≤ p ∧ Odd p) ∧ (∀ e, Even (σ e) ∧ σ e ≤ p - 2) ∧
      ∀ q : Fin 3 → Fin P.numComponents × Bool, Injective q →
        (∀ k, P.sideRegion b (q k) = P.sideRegion b (q 0)) →
          IsAdmissibleTriple p (σ (φ (q 0).1)) (σ (φ (q 1).1)) (σ (φ (q 2).1)) := by
  have hno := Γ.ends_ne_none_of_two_le hΓ hg
  have hV := Γ.numVertices_add_two hΓ hg
  have hn : 1 < P.numComponents := by
    have := Γ.numEdges_add_one hΓ hg
    have : P.numComponents = Γ.numEdges := by simpa using Fintype.card_congr φ
    omega
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) F
  have : Nonempty F := ⟨P.component ⟨0, by omega⟩ 0⟩
  have := BHMVPlanar.pathConnectedSpace_of_collar hc
  obtain ⟨D, hdisc, -, hreg⟩ := PantsLevel.exists_levelPieces o hc hP hn hd hb hbd
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3))
    ↥(standardHandlebodyUnion [g])
  obtain ⟨E, _, π, hπ, hsurj, _, _⟩ :=
    exists_simplyConnected_covering (X := ↥(standardHandlebodyUnion [g])) fun x =>
      (exists_nhds_loops_nullhomotopic (EuclideanSpace ℝ (Fin 3))
        (standardHandlebodyUnion [g]).isOpen x).imp fun V hV =>
          ⟨hV.1, fun a l hl => hV.2 a l fun t => hl ⟨t, rfl⟩⟩
  let S : RegionLifts.SpineData D π :=
    { graph := Γ
      dual := φ
      ends_ne_none := hno
      nonempty_vertex := ⟨⟨0, by omega⟩⟩
      meets := fun i => (hdisc i).symm ▸ hdual.1 i
      misses := fun i j hij => (hdisc j).symm ▸ hdual.2 i j hij
      connected := Γ.reflTransGen_lift hπ hΓ hno }
  have hside : ∀ s t, D.sideRegion s = D.sideRegion t ↔ P.sideRegion b s = P.sideRegion b t :=
    fun s t => by
      refine ⟨fun h => by rw [← hreg, h, hreg], fun h => ?_⟩
      exact D.eq_of_mem_region (D.side_mem s.1 s.2)
        (((hreg t).trans h.symm).ge ((hreg s).le (D.side_mem s.1 s.2)))
  unfold IsEvenAdmissibleColouring
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h q hq hqs => ?_,
    fun h v k hk hkv => ?_⟩
  · obtain ⟨v, β, hβ⟩ := S.exists_vertex_of_region hπ hsurj (D.sideRegion (q 0))
    let s : Fin 3 → {s // D.sideRegion s = D.sideRegion (q 0)} := fun j =>
      ⟨q j, (hside _ _).2 (hqs j)⟩
    have := h v (fun j => (β (s j)).1) (fun i j hij => hq (congrArg Subtype.val
      (β.injective (Subtype.ext hij)))) fun j => (β (s j)).2
    rw [hβ, hβ, hβ] at this
    exact this
  · obtain ⟨r, β, hβ⟩ := S.exists_region_of_vertex hπ hsurj v
    let s : Fin 3 → {s // D.sideRegion s = r} := fun j => β.symm ⟨k j, hkv j⟩
    have hs : ∀ j, (k j).1 = φ (s j).1.1 := fun j => by
      rw [← hβ (s j), β.apply_symm_apply]
    rw [hs 0, hs 1, hs 2]
    exact h (fun j => (s j).1) (fun i j hij => hk (congrArg Subtype.val
      (β.symm.injective (Subtype.ext hij)))) fun j => (hside _ _).1 ((s j).2.trans (s 0).2.symm)

end Canon.EmbeddedTrivalentGraph
