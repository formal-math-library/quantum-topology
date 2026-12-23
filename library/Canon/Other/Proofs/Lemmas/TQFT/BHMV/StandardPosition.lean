import Canon.Other.Proofs.Lemmas.TQFT.BHMV.LevelSlide
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.Seam
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.TransversalDiagram

/-!
# Standard position

A flat diagram is in standard position when it runs straight through the bands at given positions
and misses the axes of the seams. If a diagram is straight near every other curve and has fewer
straight strands at some level of the band of one curve, it has fewer crossings.

## Main definitions

* `Canon.FramedLink.IsStandardAt`

## Main results

* `Canon.collarVector_mk_mem_crossingSpan_of_level`: fewer straight strands at a level of a band
  give fewer crossings.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

open BHMVPlanar (Hole)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]

omit [FiniteDimensional ℝ E] in
/-- A transversal flat diagram that runs straight through the bands at the positions `x` and
misses the axes of the seams. -/
structure FramedLink.IsStandardAt (L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval))
    (P : SimpleDiagram I F) (b : Fin P.numComponents → ℝ × ℝ → F)
    {m : Fin P.numComponents → ℕ} (x : (i : Fin P.numComponents) → Fin (m i) → ℝ)
    {n : ℕ} (S : Fin n → Seam P b) : Prop where
  isTransverseFlat : L.IsTransverseFlat P
  isStraightAt : ∀ i, L.IsStraightAt (b i) (x i)
  disjoint_axis : ∀ k, Disjoint L.shadow (S k).axis

variable [T2Space F] {genera : List ℕ} {o : ManifoldOrientation I F}
  {c : F × openUnitInterval → standardHandlebodyUnion genera}
  (hc : IsBoundaryCollar (Skein.thickeningOrientation o) (standardHandlebodyOrientation genera) c)
  {R : Type*} [CommRing R] {A : Rˣ} {P : SimpleDiagram I F}
  {b : Fin P.numComponents → ℝ × ℝ → F} {m : Fin P.numComponents → ℕ}
  {x : (i : Fin P.numComponents) → Fin (m i) → ℝ}

/-- A diagram straight near the other curves that has near some level of the band of one curve
fewer straight strands has fewer crossings. -/
theorem collarVector_mk_mem_crossingSpan_of_level [I.Boundaryless]
    (hb : ∀ j, IsAnnularBand I (b j)) (hcore : ∀ j t, b j (t, 0) = P.component j t)
    (hdisj : Pairwise (Disjoint on fun j => range (b j)))
    (hx : ∀ j l, |x j l| < 1 / 2) (hxi : ∀ j, Injective (x j))
    {L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)} (hL : L.IsFlat)
    {i : Fin P.numComponents} {δ : ℝ} (hδ : 0 < δ)
    (hstr : ∀ j ≠ i, ∀ t s, |s| ≤ δ → (b j (t, s) ∈ L.shadow ↔ ∃ l, ∃ q : ℤ, t = x j l + q))
    {l w : ℝ} (hw : 0 < w) (hlw : |l| + w ≤ 1) {k : ℕ} (hk : k < m i) {y : Fin k → ℝ}
    (hy : ∀ j, |y j| < 1 / 2) (hyi : Injective y)
    (h : ∀ t s, |s - l| < w → (b i (t, s) ∈ L.shadow ↔ ∃ j, ∃ q : ℤ, t = y j + q)) :
    collarVector hc R A (SkeinModule.mk _ R A L) ∈
      crossingSpan hc R A P (collarSigns c L) (· < m) := by
  obtain ⟨L', hiso, hflat, hst, hout⟩ := hL.exists_isStraightAt_of_level (hb i) hw hlw h
  have hst' : ∀ j ≠ i, ∀ t s, |s| ≤ δ →
      (b j (t, s) ∈ L'.shadow ↔ ∃ l, ∃ q : ℤ, t = x j l + q) := fun j hj t s hs => by
    rw [hout _ fun hr => disjoint_left.1 (hdisj hj) (mem_range_self (t, s)) hr]
    exact hstr j hj t s hs
  have hn : ∀ j, crossingNumbers P L' j ≤ m j ∧ (j = i → crossingNumbers P L' j < m j) :=
    fun j => by
      rcases eq_or_ne j i with rfl | hj
      · rw [crossingNumbers, hst.ncard_inter (hb j) (hcore j) hy hyi]
        exact ⟨hk.le, fun _ => hk⟩
      · rw [crossingNumbers, FramedLink.ncard_inter_of_core
          (fun t => hst' j hj t 0 (by simpa using hδ.le)) (hb j) (hcore j) (hx j) (hxi j)]
        exact ⟨le_rfl, fun e => absurd e hj⟩
  rw [SkeinModule.mk_eq_mk_of_isIsotopic hiso]
  refine collarVector_mk_mem_crossingSpan hc ⟨hflat, fun j => ?_⟩
    (collarSigns_eq_of_isIsotopic hc hiso).symm
    (Pi.lt_def.2 ⟨fun j => (hn j).1, i, (hn i).2 rfl⟩)
  rcases eq_or_ne j i with rfl | hj
  · exact hflat.isShadowTransverse_of_isStraightAt (hb j) (hcore j) hst
  · exact hflat.isShadowTransverse_of_straight (hb j) (hcore j) hδ fun t s hs =>
      (hst' j hj t s hs).1

end Canon

end
