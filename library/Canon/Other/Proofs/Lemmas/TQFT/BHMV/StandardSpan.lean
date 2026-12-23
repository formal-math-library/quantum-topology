import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SeamRemoval
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.StandardPosition
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.StandardReduction

/-!
# Every transversal diagram is a combination of standard ones

In the state space of a handlebody whose curves bound meridian discs, a flat diagram transversal to
the curves is a combination of diagrams in standard position with the same winding signs and the
same numbers of crossings.

## Main results

* `Canon.collarVector_mem_span_standard`
* `Canon.collarVector_mem_of_standard`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  [CompactSpace F] {genera : List ℕ} {o : ManifoldOrientation I F}
  {c : F × openUnitInterval → standardHandlebodyUnion genera}
  {hc : IsBoundaryCollar (Skein.thickeningOrientation o) (standardHandlebodyOrientation genera) c}
  {R : Type*} [CommRing R] {A : Rˣ} {P : SimpleDiagram I F}
  {b : Fin P.numComponents → ℝ × ℝ → F} {K : ℕ} {S : Fin K → Seam P b}
  {d : Fin P.numComponents → openUnitDisc → standardHandlebodyUnion genera}
  {m : Fin P.numComponents → ℕ} {L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)}

variable (hE : Module.finrank ℝ E = 2) (hb : ∀ i, IsAnnularBand I (b i))
  (hcore : ∀ i t, b i (t, 0) = P.component i t)
  (hdisj : Pairwise fun i j => Disjoint (range (b i)) (range (b j)))
  (hd : ∀ i, IsMeridianDisc hc (P.component i) (d i)) (hS : IsSeamFamily S)
  (hL : L.IsTransverseFlat P) (hm : crossingNumbers P L = m)
include hE hb hcore hdisj hd hS hL hm

/-- **Standard diagrams span.** A transversal diagram is a combination of diagrams in standard
position with its winding signs and numbers of crossings. -/
theorem collarVector_mem_span_standard :
    collarVector hc R A (SkeinModule.mk _ R A L) ∈ Submodule.span R
      ((fun L => collarVector hc R A (SkeinModule.mk _ R A L)) ''
        {L' | L'.IsStandardAt P b (fun i => rowPositions (m i)) S ∧
          collarSigns c L' = collarSigns c L}) := by
  subst hm
  obtain ⟨L₁, hiso, hL₁, hn, hst, hT⟩ := hL.exists_seamPosition hb hcore hdisj hS
  rw [SkeinModule.mk_eq_mk_of_isIsotopic hiso, collarSigns_eq_of_isIsotopic hc hiso]
  refine Submodule.span_mono (image_mono fun L' h => ?_)
    (collarVector_mem_span_seamFree hE hb hcore hdisj hd hS
      (fun i j => abs_rowPositions_lt j (by norm_num)) hL₁ hst hT)
  exact ⟨⟨h.1, h.2.2.2.1, h.2.2.2.2⟩, h.2.1⟩

/-- What holds for the diagrams in standard position holds for all transversal diagrams with the
same numbers of crossings and signs. -/
theorem collarVector_mem_of_standard {Z : Submodule R (bhmvStateSpace R A genera)}
    (h : ∀ L' : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval),
      L'.IsStandardAt P b (fun i => rowPositions (m i)) S → collarSigns c L' = collarSigns c L →
      collarVector hc R A (SkeinModule.mk _ R A L') ∈ Z) :
    collarVector hc R A (SkeinModule.mk _ R A L) ∈ Z :=
  Submodule.span_le.2 (image_subset_iff.2 fun L' hL' => h L' hL'.1 hL'.2)
    (collarVector_mem_span_standard hE hb hcore hdisj hd hS hL hm)

end Canon

end
