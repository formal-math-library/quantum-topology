import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.CurveIsotopy
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.AnnulusStrands
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.FlatPosition
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SeamPosition
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SeamRemoval

/-!
# One class for each crossing number of a single curve

For a pants decomposition with one curve, every transversal flat link is, up to isotopy and up to
links with fewer crossings with the curve, a multiple of one vector for each crossing number: it is
straightened at the curve, made transversal to the seam and taken off the seam.

## Main results

* `Canon.SimpleDiagram.IsPantsDecomposition.exists_vector_span`,
  `Canon.SimpleDiagram.IsPantsDecomposition.exists_vector_span_of_isPrimitiveRoot`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

/-- At a primitive root of odd order at least `3` the value of a circle is not zero. -/
lemma neg_sq_sub_inv_sq_ne_zero {K : Type*} [Field K] {A : Kˣ} {N : ℕ} (hN : Odd N) (hN3 : 3 ≤ N)
    (hA : IsPrimitiveRoot (A : K) N) : -(A : K) ^ 2 - (↑A⁻¹ : K) ^ 2 ≠ 0 := fun h => by
  rw [Units.val_inv_eq_inv_val] at h
  have h4 : (A : K) ^ 4 = -1 := by
    field_simp at h
    linear_combination -h
  have h8 : (A : K) ^ 8 = 1 := by linear_combination ((A : K) ^ 4 - 1) * h4
  have hd8 := (Nat.Coprime.pow_right 3 hN.coprime_two_right).eq_one_of_dvd
    (hA.dvd_of_pow_eq_one _ h8)
  omega

open Skein (thickeningOrientation)

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [T2Space F] [CompactSpace F] [ConnectedSpace F]
  {genera : List ℕ} {o : ManifoldOrientation (𝓡 2) F}
  {c : F × openUnitInterval → standardHandlebodyUnion genera} {P : SimpleDiagram (𝓡 2) F}

/-- **One class for each crossing number.** For one curve with a meridian disc, the transversal
flat links with given crossing number are multiples of one vector modulo fewer crossings. -/
theorem SimpleDiagram.IsPantsDecomposition.exists_vector_span (hP : P.IsPantsDecomposition)
    (hn : P.numComponents = 1)
    (hc : IsBoundaryCollar (thickeningOrientation o) (standardHandlebodyOrientation genera) c)
    {d : Fin P.numComponents → openUnitDisc → standardHandlebodyUnion genera}
    (hd : ∀ i, IsMeridianDisc hc (P.component i) (d i))
    {R : Type*} [CommRing R] {A : Rˣ} (hA : IsUnit (-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2))
    (m : Fin P.numComponents → ℕ) :
    ∃ w, ∀ L : FramedLink ((𝓡 2).prod 𝓘(ℝ)) (F × openUnitInterval), L.IsTransverseFlat P →
      crossingNumbers P L = m → collarVector hc R A (SkeinModule.mk _ R A L) ∈
        (R ∙ w) ⊔ crossingSpan hc R A P (collarSigns c L) (· < m) := by
  set i₀ : Fin P.numComponents := ⟨0, by omega⟩
  have hi : ∀ i, i = i₀ := fun i => Fin.ext (by have := i.2; simp [i₀]; omega)
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) F
  obtain ⟨b, hb, hbc⟩ := exists_annularBand o (P.component i₀)
  obtain ⟨K, hK, ε, hε, hKb⟩ := hP.exists_torusChart o hn hb hbc
  have hcore : ∀ i t, P.component i t = K (t, 0) := fun i t => by
    rw [hi i, hKb t 0 (by simpa using hε), hbc]
  have hb' : ∀ _i : Fin P.numComponents, IsAnnularBand (𝓡 2) (IsTorusChart.band K) :=
    fun _ => hK.isAnnularBand_band
  have hcore' : ∀ i t, IsTorusChart.band K (t, 0) = P.component i t := fun i t => by
    rw [IsTorusChart.band_zero, hcore]
  have hdisj : Pairwise fun _ _ : Fin P.numComponents =>
      Disjoint (range (IsTorusChart.band K)) (range (IsTorusChart.band K)) :=
    fun i j h => absurd ((hi i).trans (hi j).symm) h
  obtain ⟨S, hS, hax⟩ := hK.exists_seam hn (b := fun _ => IsTorusChart.band K) (fun _ => rfl) hcore
  obtain ⟨w, hw⟩ := hK.exists_vector_span hn hcore hc hA (m i₀)
  have hm : (fun _ => m i₀) = m := funext fun i => by rw [hi i]
  rw [hm] at hw
  refine ⟨w, fun L hL hLm => ?_⟩
  have hx : ∀ i j, |centredPosition (m i) j| < 1 / 8 := fun i j => abs_centredPosition j
  obtain ⟨L₁, hiso₁, hL₁, hn₁, hst₁⟩ := hL.exists_isStraightAt hb' hcore' hdisj
    (fun i => centredPosition (crossingNumbers P L i)) (fun i => strictMono_centredPosition _)
    fun i j => (abs_centredPosition j).trans (by norm_num)
  rw [hLm] at hn₁ hst₁
  obtain ⟨L₂, hiso₂, hL₂, hst₂, hn₂, hT⟩ := exists_isSeamTransverse hb' hcore' hS hx hL₁ hst₁
  have hiso : L.IsIsotopic L₂ := .trans _ _ _ hiso₁ hiso₂
  rw [SkeinModule.mk_eq_mk_of_isIsotopic hiso, collarSigns_eq_of_isIsotopic hc hiso]
  refine Submodule.span_le.2 ?_
    (collarVector_mem_span_seamFree finrank_euclideanSpace_fin hb' hcore' hdisj hd hS hx hL₂ hst₂
      hT (R := R) (A := A))
  rintro _ ⟨L', ⟨hL', hσ, -, hst', hfree⟩, rfl⟩
  rw [← hσ]
  exact hw L' hL'.1 (hst' i₀) ((hax 0).1 ▸ hfree 0)

/-- At a primitive root of odd order the classes with fewer crossings leave one vector for each
crossing number of a single curve. -/
theorem SimpleDiagram.IsPantsDecomposition.exists_vector_span_of_isPrimitiveRoot
    (hP : P.IsPantsDecomposition) (hn : P.numComponents = 1)
    (hc : IsBoundaryCollar (thickeningOrientation o) (standardHandlebodyOrientation genera) c)
    {d : Fin P.numComponents → openUnitDisc → standardHandlebodyUnion genera}
    (hd : ∀ i, IsMeridianDisc hc (P.component i) (d i)) {K : Type*} [Field K] {A : Kˣ} {N : ℕ}
    (hN : Odd N) (hN3 : 3 ≤ N) (hA : IsPrimitiveRoot (A : K) N) (m : Fin P.numComponents → ℕ) :
    ∃ w, ∀ L : FramedLink ((𝓡 2).prod 𝓘(ℝ)) (F × openUnitInterval), L.IsTransverseFlat P →
      collarSigns c L = 1 → crossingNumbers P L = m →
        collarVector hc K A (SkeinModule.mk _ K A L) ∈
          (K ∙ w) ⊔ crossingSpan hc K A P 1 (· < m) := by
  have hunit := isUnit_iff_ne_zero.2 (neg_sq_sub_inv_sq_ne_zero hN hN3 hA)
  obtain ⟨w, hw⟩ := hP.exists_vector_span hn hc hd hunit m
  exact ⟨w, fun L hL hσ hLm => hσ ▸ hw L hL hLm⟩

end Canon

end
