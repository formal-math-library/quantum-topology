import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Invariance
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.MiddleLinear
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.CommonSurroundings

/-!
# Substitution in a cube

Closed graphs in space that agree off the cube, show diagrams there and go straight on below and
above it, with a boundary end of projective colour, have values that depend linearly on the
evaluations of the diagrams.

## Main results

* `Canon.SpaceRibbonGraph.sum_mul_value_eq_zero_of_substitution`
* `Canon.SpaceRibbonGraph.sum_mul_value_eq_zero_of_substitution_of_id`
-/

noncomputable section

open CategoryTheory Set
open scoped Manifold ContDiff

namespace Canon

open UnrolledWeightModule RenormalizedInvariant ModifiedTraceConstruction Skein

variable {r : ℕ} [r.AtLeastTwo]

namespace SpaceRibbonGraph

/-- A straight row with a projective colour gives the graph a projective strand. -/
lemma hasProjectiveStrand_of_isStraightRow {G : SpaceRibbonGraph r}
    {s : List (TangleEnd (UnrolledWeightModule r))} {x : Fin s.length → ℝ} {A B : ℝ} (hAB : A ≤ B)
    (h : IsStraightRow (RibbonPicture.ofGraph G.1) s x A B) (hP : ∃ e ∈ s, Projective e.1) :
    G.HasProjectiveStrand := by
  obtain ⟨e, he, hproj⟩ := hP
  obtain ⟨j, rfl⟩ := List.get_of_mem he
  obtain ⟨d, hd, hdz⟩ := h.covered j A ⟨le_rfl, hAB⟩
  have hend := (h.isEnd ⟨le_rfl, hAB⟩ hd hdz).1
  obtain ⟨i, u, -, q, -, rfl⟩ := hd
  exact ⟨i, by rwa [show G.1.strandColour i = (s.get j).1 from hend]⟩

/-- **Substitution in a cube.** If graphs agree off the cube, show drawings of the diagrams `d i`
in it, go straight on below and above it and some end there has a projective colour, then a
vanishing combination of the evaluations of the diagrams gives one of the values. -/
theorem sum_mul_value_eq_zero_of_substitution {n : ℕ} (G : Fin n → SpaceRibbonGraph r)
    (a : Fin n → ℂ) {s t : List (TangleEnd (UnrolledWeightModule r))}
    (d : Fin n →
      SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) s t)
    (hout : ∀ i j, (RibbonPicture.ofGraph (G i).1).restrict {z | ∀ k, |z k| ≤ 1}ᶜ =
      (RibbonPicture.ofGraph (G j).1).restrict {z | ∀ k, |z k| ≤ 1}ᶜ)
    (hin : ∀ i, IsDrawing ((RibbonPicture.ofGraph (G i).1).restrict {z | ∀ k, |z k| ≤ 1}) (d i))
    {δ : ℝ} (hδ : 0 < δ) {x : Fin s.length → ℝ} {x' : Fin t.length → ℝ}
    (hrow : ∀ i, IsStraightRow (RibbonPicture.ofGraph (G i).1) s x (-(1 + δ)) (-1) ∧
      IsStraightRow (RibbonPicture.ofGraph (G i).1) t x' 1 (1 + δ))
    (hP : ∃ e ∈ s ++ t, Projective e.1)
    (h : ∑ i, a i • (d i).eval id (fun _ _ f => f) = 0) : ∑ i, a i * (G i).value = 0 := by
  rcases isEmpty_or_nonempty (Fin n) with hn | hn
  · exact Finset.sum_eq_zero fun i _ => hn.elim i
  obtain ⟨b, c, hb, hc, hD⟩ := exists_common_surroundings G d hout hin hδ hrow
  choose T D hiso hdraw hslices using hD
  refine sum_mul_eq_zero_of_middle (l := []) (k := turnEnds s) hb hc d D hslices hP h fun i => ?_
  have hstrand : (G i).HasProjectiveStrand := by
    obtain ⟨e, he, hproj⟩ := hP
    rcases List.mem_append.1 he with he | he
    · exact hasProjectiveStrand_of_isStraightRow (by linarith) (hrow i).1 ⟨e, he, hproj⟩
    · exact hasProjectiveStrand_of_isStraightRow (by linarith) (hrow i).2 ⟨e, he, hproj⟩
  obtain ⟨e, he⟩ := (hasProjectiveStrand_iff_of_isIsotopic (hiso i)).1 hstrand
  obtain ⟨y, hy, p, hp, hpc⟩ := RibbonLevel.exists_end_of_isDrawing (hdraw i) e
  obtain ⟨v, hv⟩ := exists_isProjectiveRenormalizedValue (D i) ⟨y, hy, p, hp, by rwa [hpc]⟩
  rwa [HasValue.value_eq ⟨T i, D i, hiso i, hdraw i, hv⟩]

/-- **Substitution in a cube beside a projective strand.** If graphs agree off the cube, show
drawings of the diagrams `d i` in it and go straight on below and above it, one diagram being
empty of slices in a graph with a projective strand, then a vanishing combination of the
evaluations of the diagrams gives one of the values, whatever the colours at the ends. -/
theorem sum_mul_value_eq_zero_of_substitution_of_id {n : ℕ} (G : Fin n → SpaceRibbonGraph r)
    (a : Fin n → ℂ) {s t : List (TangleEnd (UnrolledWeightModule r))}
    (d : Fin n →
      SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) s t)
    (hout : ∀ i j, (RibbonPicture.ofGraph (G i).1).restrict {z | ∀ k, |z k| ≤ 1}ᶜ =
      (RibbonPicture.ofGraph (G j).1).restrict {z | ∀ k, |z k| ≤ 1}ᶜ)
    (hin : ∀ i, IsDrawing ((RibbonPicture.ofGraph (G i).1).restrict {z | ∀ k, |z k| ≤ 1}) (d i))
    {δ : ℝ} (hδ : 0 < δ) {x : Fin s.length → ℝ} {x' : Fin t.length → ℝ}
    (hrow : ∀ i, IsStraightRow (RibbonPicture.ofGraph (G i).1) s x (-(1 + δ)) (-1) ∧
      IsStraightRow (RibbonPicture.ofGraph (G i).1) t x' 1 (1 + δ))
    {i₀ : Fin n} (hid : (d i₀).slices = []) (hP : (G i₀).HasProjectiveStrand)
    (h : ∑ i, a i • (d i).eval id (fun _ _ f => f) = 0) : ∑ i, a i * (G i).value = 0 := by
  have : Nonempty (Fin n) := ⟨i₀⟩
  obtain ⟨b, c, hb, hc, hD⟩ := exists_common_surroundings G d hout hin hδ hrow
  choose T D hiso hdraw hslices using hD
  obtain ⟨e, he⟩ := (hasProjectiveStrand_iff_of_isIsotopic (hiso i₀)).1 hP
  obtain ⟨y, hy, p, hp, hpc⟩ := RibbonLevel.exists_end_of_isDrawing (hdraw i₀) e
  have hedge : HasEdgeColouredIn (D i₀) fun P => Projective P := ⟨y, hy, p, hp, by rwa [hpc]⟩
  refine sum_mul_eq_zero_of_middle_of_id (l := []) (k := turnEnds s) hb hc d D hslices hid hedge h
    fun i => ?_
  have hy' : y ∈ (D i).slices := by
    rw [hslices i₀, hid, List.map_nil, List.nil_append] at hy
    rw [hslices i]
    rcases List.mem_append.1 hy with hy | hy
    · exact List.mem_append_left _ hy
    · exact List.mem_append_right _ (List.mem_append_right _ hy)
  obtain ⟨v, hv⟩ := exists_isProjectiveRenormalizedValue (D i) ⟨y, hy', p, hp, by rwa [hpc]⟩
  rwa [HasValue.value_eq ⟨T i, D i, hiso i, hdraw i, hv⟩]

end SpaceRibbonGraph

end Canon

end
