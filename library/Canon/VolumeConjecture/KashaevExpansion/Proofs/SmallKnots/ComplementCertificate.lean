/-
The complement of a braid closure from a grid diagram and a table of ideal tetrahedra.
-/
import Canon.Bridge.Proofs.Braid.Closure
import Canon.Bridge.Proofs.Hyperbolic.Knot
import Canon.Lemmas.Knot.SphereReflection
import Canon.Other.Proofs.Lemmas.Knot.GridJoin.Drilling
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.Complement
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.GluingCertificate

/-!
# The complement of a braid closure from certificates

A grid diagram with the word of a braid as its closed word puts a closure of the braid in a join
of two cycles.  Checked moves lead from the join less the grid to a table of tetrahedra; when
the table is that of certified gluing data, the complement of the closure is the glued space, so it
is hyperbolic, and its volume is the sum of the values of the Bloch–Wigner function at the shapes.
The mirror image of a knot has a homeomorphic complement, so one grid diagram serves both.

## Main results

* `VolumeConjecture.Expansion.SmallKnots.nonempty_homeomorph_gluing_of_grid`
* `VolumeConjecture.Expansion.SmallKnots.nonempty_homeomorph_complement_mirror`
* `VolumeConjecture.Expansion.SmallKnots.isHyperbolic_and_volume_of_gluing`
-/

noncomputable section

open scoped Manifold
open Canon (GridDiagram)
open Canon.FacetComplex (realization)
open Canon (blochWigner)

namespace VolumeConjecture.Expansion.SmallKnots

variable {n m : ℕ} {G : GluingData n} {u : ℂ} {L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}

/-- The complements of a knot and of its mirror image are homeomorphic. -/
theorem nonempty_homeomorph_complement_mirror
    (L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    Nonempty (↥L₀.toSphere.complement ≃ₜ ↥L₀.mirror.toSphere.complement) := by
  obtain ⟨φ, -⟩ := exists_complement_diffeomorph (L := L₀.toSphere) (L' := L₀.mirror.toSphere)
    Braid.reflectDiffeomorph
    (by rw [Braid.mirror_toSphere_eq_mapDiffeo, Knot.Link.carrier_mapDiffeo])
  exact ⟨φ.toHomeomorph⟩

/-- **The complement of a closure is the glued space**, by a grid diagram and a table. -/
theorem nonempty_homeomorph_gluing_of_grid {k : ℕ} {grid : GridDiagram k}
    {w : List (Fin (m - 1) × Bool)} (hm : grid.numStrands = m)
    (hgrid : grid.closureWord.map (Prod.map Fin.val id) = w.map (Prod.map Fin.val id))
    {T : Canon.GluedTetrahedra.Table} (hT : Nonempty (↥(realization (2 * (k + 1))
        (Canon.FacetComplex.joinFacets k) \ realization (2 * (k + 1)) grid.joinEdges) ≃ₜ
      Canon.GluedTetrahedra.Space T))
    (hG : G.matchesTable T = true)
    (hw : Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) L₀) (u : ℂ) :
    Nonempty (↥L₀.toSphere.complement ≃ₜ Quot (G.gluing u).Glue) := by
  obtain ⟨a⟩ := Knot.Link.nonempty_homeomorph_complement_toSphere L₀
  have hD : grid.closureWord.closureDiagram = Canon.BraidWord.closureDiagram w := by
    have key : ∀ {s : ℕ} (v : Canon.BraidWord s), s = m →
        v.map (Prod.map Fin.val id) = w.map (Prod.map Fin.val id) →
        v.closureDiagram = Canon.BraidWord.closureDiagram w := by
      rintro s v rfl h
      rw [List.map_injective_iff.2 (Fin.val_injective.prodMap Function.injective_id) h]
    exact key _ hm hgrid
  obtain ⟨b⟩ := grid.nonempty_homeomorph_compl_of_represents (hD ▸ .refl _)
    hw.closureDiagram_represents
  obtain ⟨c⟩ := hT
  obtain ⟨d⟩ := GluingData.nonempty_homeomorph_space hG u
  exact ⟨a.symm.trans ((b.trans c).trans d)⟩

/-- **Hyperbolicity and volume** of a complement homeomorphic to a certified gluing. -/
theorem isHyperbolic_and_volume_of_gluing [Nonempty (Fin n)] (hV : G.IsValid)
    (hu : G.root.IsRoot u) (e : ↥L₀.toSphere.complement ≃ₜ Quot (G.gluing u).Glue) :
    L₀.toSphere.IsHyperbolic ∧ (Hyperbolic.volume ↥L₀.toSphere.complement).toReal =
      ∑ i, blochWigner (G.shape u i) := by
  obtain ⟨a⟩ := Knot.Link.nonempty_homeomorph_complement_toSphere L₀
  obtain ⟨h, hv⟩ := Knot.Link.isHyperbolic_and_volume_of_toPeriodOne
    (Knot.Link.IsotopicB.refl _) ((hV.hasHyperbolicVolume hu).congr (a.trans e).symm)
  exact ⟨h, by rw [hv, ENNReal.toReal_ofReal (hV.hasHyperbolicVolume hu).1]⟩

end VolumeConjecture.Expansion.SmallKnots

end
