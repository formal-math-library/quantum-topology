/-
The expansions of knots presented by one braid word or by its mirror word.
-/
import Canon.Lemmas.Braid.BraidedClosure
import Canon.Lemmas.Braid.ClosedBraid.WellDefined
import Canon.Lemmas.Knot.ConnectedSum
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.Assembly

/-!
# From one braid word to the knots that it presents

If the closures of a braid word are hyperbolic and have the expansion, so is and has every knot
that is, run either way, a closure of the word or of the word with all crossings changed.

## Main results

* `VolumeConjecture.Expansion.isHyperbolic_and_hasKashaevExpansion_of_closure`
-/

noncomputable section

open scoped Manifold
open Metric

namespace VolumeConjecture.Expansion

/-- A closure of the word with all crossings changed is the mirror of a closure of the word. -/
theorem isClosure_mirror {m : ℕ} {w : List (Fin (m - 1) × Bool)}
    {L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk (w.map fun x => (x.1, !x.2)))) L₀) :
    Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) L₀.mirror := by
  obtain ⟨u, L, heq, hL, hiso⟩ := h
  obtain ⟨L', hL', hiso'⟩ := hL.exists_isotopic_of_mk_eq heq
  refine ⟨w, L'.mirror, rfl, ?_, (hiso'.symm.trans hiso).map _ _ _ _⟩
  have := hL'.mirror
  simpa [List.map_map, Function.comp_def] using this

/-- **One word serves its mirror and both directions.** -/
theorem isHyperbolic_and_hasKashaevExpansion_of_closure
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {m : ℕ} {w : List (Fin (m - 1) × Bool)}
    (hw : ∀ L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) L₀ →
        L₀.toSphere.IsHyperbolic ∧ ∀ oU : Manifold.Orientation (𝓡 3) ↥L₀.toSphere.complement,
          oU.Preserves (Manifold.sphereOrientation 3) Subtype.val →
            HasKashaevExpansion L₀.toSphere oU)
    {L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) L₀ ∨
      Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk (w.map fun x => (x.1, !x.2)))) L₀)
    (hiso : L₀.toSphere.IsotopicB K ∨ L₀.toSphere.reverse.IsotopicB K)
    {oU : Manifold.Orientation (𝓡 3) ↥K.complement}
    (hU : oU.Preserves (Manifold.sphereOrientation 3) Subtype.val) :
    K.IsHyperbolic ∧ HasKashaevExpansion K oU := by
  obtain ⟨hh, he⟩ : L₀.toSphere.IsHyperbolic ∧
      ∀ oU : Manifold.Orientation (𝓡 3) ↥L₀.toSphere.complement,
        oU.Preserves (Manifold.sphereOrientation 3) Subtype.val →
          HasKashaevExpansion L₀.toSphere oU := by
    rcases h with h | h
    · exact hw _ h
    · obtain ⟨hh, he⟩ := hw _ (isClosure_mirror h)
      rw [← Knot.Link.mirror_mirror L₀]
      exact ⟨isHyperbolic_mirror hh, fun oU hU => hasKashaevExpansion_mirror he hU⟩
  rcases hiso with hiso | hiso
  · obtain ⟨g, -, hg⟩ := exists_diffeomorph_of_isotopicB hiso
    obtain ⟨φ, -⟩ := exists_complement_diffeomorph g hg
    exact ⟨isHyperbolic_of_homeomorph φ.toHomeomorph hh,
      hasKashaevExpansion_of_isotopicB hiso he hU⟩
  · obtain ⟨g, -, hg⟩ := exists_diffeomorph_of_isotopicB hiso
    rw [Knot.Link.carrier_reverse] at hg
    obtain ⟨φ, -⟩ := exists_complement_diffeomorph (L := L₀.toSphere) g hg
    rw [← Knot.Link.toSphere_reverse] at hiso
    exact ⟨isHyperbolic_of_homeomorph φ.toHomeomorph hh,
      hasKashaevExpansion_of_isotopicB hiso (fun oU hU => hasKashaevExpansion_reverse he hU) hU⟩

end VolumeConjecture.Expansion

end
