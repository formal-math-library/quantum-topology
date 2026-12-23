import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.FillingVolume
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.TruncationFamily
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.NaturalMap.CoreFillingLift
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.NaturalMap.FilledTubes
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.NaturalMap.VolumeDrop
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.ParabolicCusp
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.ThickThin
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FillingTopology
import Canon.Other.Proofs.Manifold.Hyperbolic.CuspTruncation
import Canon.Other.Proofs.Manifold.Hyperbolic.Cusped
import Canon.Other.Proofs.Manifold.Tube

/-!
# Hyperbolic Dehn surgery: proofs
-/

noncomputable section

namespace Canon

open UpperHalfSpace3 Topology MeasureTheory Set
open scoped MatrixGroups

/-- A hyperbolic manifold of finite volume has less volume than the hyperbolic manifold that is left
when the cores of a non-empty finite family of its tubes are removed.

Route: a departure from Thurston, who applies the proof of Gromov's theorem (straightened
simplices) to a map collapsing cusps. On the orientation-preserving elements, of equal index in both
groups, the thick–thin decomposition gives a cusp cover
(`IsUniformizingGroup.exists_cuspCover_of_measure_ne_top`), and the inclusion lifts with a kernel
(`exists_coreFillingLift`); the natural map of Besson, Courtois and Gallot of its homomorphism has
Jacobian less than one and covers the target up to sets of small measure
(`CuspCover.measure_lt_of_lift`). -/
theorem volume_lt_of_homeomorph_compl_tubeCores_proved {ι : Type} [Finite ι] [Nonempty ι]
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (τ : ι → SolidTorus → Y)
    (hτ : IsTubeFamily τ) (hX : Nonempty (X ≃ₜ ((⋃ i, tubeCore (τ i))ᶜ : Set Y)))
    (v₁ v₂ : ℝ) (h₁ : HasHyperbolicVolume X v₁) (h₂ : HasHyperbolicVolume Y v₂) : v₂ < v₁ := by
  obtain ⟨-, Γ, hΓ, s, hs, hsv⟩ := h₁
  obtain ⟨-, Δ, hΔ, D, hD, hDv⟩ := h₂
  obtain ⟨Φ⟩ := hX
  have hsf : hyperbolicMeasure s ≠ ⊤ := hsv ▸ ENNReal.ofReal_ne_top
  have hDf : hyperbolicMeasure D ≠ ⊤ := hDv ▸ ENNReal.ofReal_ne_top
  have hΓ' := hΓ.of_le (inf_le_left : Γ ⊓ toIsometryEquiv.range ≤ Γ)
  have hΔ' := hΔ.of_le (inf_le_left : Δ ⊓ toIsometryEquiv.range ≤ Δ)
  obtain ⟨s', -, hs'⟩ := hΓ'.exists_isFundamentalDomain
  obtain ⟨D', -, hD'⟩ := hΔ'.exists_isFundamentalDomain
  have hs'f := hΓ.measure_inf_range_ne_top hs hsf hs'
  obtain ⟨κ, hκ, ⟨C⟩⟩ := hΓ'.exists_cuspCover_of_measure_ne_top (fun γ => γ.2.2) hs' hs'f
  obtain ⟨φ, F₀, U, hφ, h₀, he₀, hfib, hdense, hcore, hK, hiff, k, m, n, hmn, hker⟩ :=
    exists_coreFillingLift τ hτ Φ hΓ hΔ C
  have hlt := C.measure_lt_of_lift hΓ' hΔ' φ hφ h₀ he₀ hfib hdense U hcore hK (fun hinj => by
    obtain ⟨rfl, rfl⟩ := C.eq_zero_of_translation_eq_one (hinj (hker.trans (map_one φ).symm))
    exact hmn rfl) hs' hs'f hD' (hΔ.measure_inf_range_ne_top hD hDf hD')
  suffices hyperbolicMeasure D < hyperbolicMeasure s by
    rw [hsv, hDv] at this
    exact ((ENNReal.ofReal_lt_ofReal_iff').1 this).1
  by_cases h : Γ ≤ toIsometryEquiv.range
  · rw [inf_eq_left.2 h] at hs'
    rw [inf_eq_left.2 (hiff.1 h)] at hD'
    rwa [hΔ.measure_eq hD hD', hΓ.measure_eq hs hs']
  · obtain ⟨r, hr, hr'⟩ := SetLike.not_le_iff_exists.1 h
    obtain ⟨q, hq, hq'⟩ := SetLike.not_le_iff_exists.1 (mt hiff.2 h)
    rw [hΓ.measure_inf_range_eq_two_mul hr hr' hs hs',
      hΔ.measure_inf_range_eq_two_mul hq hq' hD hD'] at hlt
    exact (ENNReal.mul_lt_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 hlt

/-- Thurston's hyperbolic Dehn surgery theorem for one cusp.

Route: fillings avoiding finitely many coefficients are hyperbolic with volume near that of the
cusped manifold (`IsHoroballTruncationBy.exists_finset_volume_sub_lt`), by deforming the complete
structure and by smearing; a filling is the cusped manifold with the core of a tube put back
(`IsHoroballTruncationBy.exists_tubeFamily_filling`), so has smaller volume by
`volume_lt_of_homeomorph_compl_tubeCores_proved`. Departure: there the natural map of Besson,
Courtois and Gallot replaces Thurston's straightened simplices. -/
theorem exists_finite_exceptional_slopes_and_volume_lt_and_tendsto_proved {M : Type}
    [TopologicalSpace M] (e : Torus → M) (hM : IsCuspTruncation fun _ : Unit => e) :
    (∃ E : Finset (ℤ × ℤ), ∀ pq : {pq : ℤ × ℤ // IsCoprime pq.1 pq.2}, pq.1 ∉ E →
        ∀ (N : Type) [TopologicalSpace N],
          IsDehnFillingWithPrimitiveCoefficients (fun _ : Unit => e) (fun _ => some pq) N →
          IsHyperbolicThreeManifold N) ∧
      (∀ (pq : {pq : ℤ × ℤ // IsCoprime pq.1 pq.2}) (N : Type) [TopologicalSpace N],
          IsDehnFillingWithPrimitiveCoefficients (fun _ : Unit => e) (fun _ => some pq) N →
          IsHyperbolicThreeManifold N →
          (∃ v, HasHyperbolicVolume N v) ∧
            ∀ v w, HasHyperbolicVolume N v → HasHyperbolicVolume (manifoldInterior 3 M) w →
              v < w) ∧
      (∃ w, HasHyperbolicVolume (manifoldInterior 3 M) w) ∧
      ∀ w, HasHyperbolicVolume (manifoldInterior 3 M) w → ∀ ε > (0 : ℝ), ∃ R : ℤ,
        ∀ pq : {pq : ℤ × ℤ // IsCoprime pq.1 pq.2}, R ≤ pq.1.1 ^ 2 + pq.1.2 ^ 2 →
          ∀ (N : Type) [TopologicalSpace N],
            IsDehnFillingWithPrimitiveCoefficients (fun _ : Unit => e) (fun _ => some pq) N →
            (∃ v, HasHyperbolicVolume N v) ∧ ∀ v, HasHyperbolicVolume N v → |v - w| < ε := by
  obtain ⟨Γ, g, h, a, b, j, hT, hA⟩ := hM
  have hlift : ∀ γ : Γ, ∃ A : SL(2, ℂ), toIsometryEquiv A = γ.1 := fun γ =>
    (hA γ).imp fun A hA => IsometryEquiv.ext fun p =>
      (toIsometryEquiv_apply p A).trans (hA p).symm
  obtain ⟨-, s, -, hs, hsf, hw, huniq⟩ := hT.exists_interior_volume hlift
  -- a filling of the one cusp has no boundary
  have hclosed : ∀ (pq : {pq : ℤ × ℤ // IsCoprime pq.1 pq.2}) (N : Type) [TopologicalSpace N],
      IsDehnFillingWithPrimitiveCoefficients (fun _ : Unit => e) (fun _ => some pq) N →
      Nonempty (manifoldInterior 3 N ≃ₜ N) := by
    intro pq N _ hN
    have := hT.isUniformizingGroup.properlyDiscontinuous
    have : T2Space M := hT.isEmbedding.t2Space
    have : Nonempty M := ⟨e (1, 1)⟩
    obtain ⟨η, E, hE⟩ := hT.exists_cuspEnds
    obtain ⟨_, _, _, _, _, _, hm, -⟩ := hE.exists_isFilledModel hT.isEmbedding hT.linearIndependent
      (fun i => hT.isEmbedding_torus.continuous.comp (continuous_sigmaMk (i := i))) hN
    exact ⟨(Homeomorph.setCongr ((hm.manifoldInterior_eq hT).trans (by simp))).trans
      (Homeomorph.Set.univ N)⟩
  have hnear : ∀ w, HasHyperbolicVolume (manifoldInterior 3 M) w → ∀ ε > (0 : ℝ),
      ∃ E : Finset (ℤ × ℤ), ∀ pq : {pq : ℤ × ℤ // IsCoprime pq.1 pq.2}, pq.1 ∉ E →
        ∀ (N : Type) [TopologicalSpace N],
          IsDehnFillingWithPrimitiveCoefficients (fun _ : Unit => e) (fun _ => some pq) N →
          IsHyperbolicThreeManifold N ∧
            (∃ v, HasHyperbolicVolume N v) ∧ ∀ v, HasHyperbolicVolume N v → |v - w| < ε := by
    intro w hw ε hε
    obtain ⟨E, hE⟩ := hT.exists_finset_volume_sub_lt hlift hw hε
    refine ⟨E (), fun pq hpq N _ hN => ?_⟩
    obtain ⟨hh, ⟨v, hv⟩, hall⟩ := hE (fun _ => some pq) (fun i pq' hi => by
      obtain rfl := Option.some.inj hi
      exact hpq) N hN
    obtain ⟨φ⟩ := hclosed pq N hN
    exact ⟨hh.congr φ, ⟨v, hv.congr φ⟩, fun v hv => hall v (hv.congr φ.symm)⟩
  refine ⟨?_, fun pq N _ hN hhyp => ?_, ⟨_, hw⟩, fun w hw ε hε => ?_⟩
  · obtain ⟨E, hE⟩ := hnear _ hw 1 one_pos
    exact ⟨E, fun pq hpq N _ hN => (hE pq hpq N hN).1⟩
  · obtain ⟨Δ, hΔ⟩ := hhyp
    refine ⟨?_, fun v w hv hw' => ?_⟩
    · obtain ⟨D, -, hD⟩ := hΔ.exists_isFundamentalDomain
      have := hT.compactSpace
      have : CompactSpace N := by
        obtain ⟨_, _, hf⟩ := hN
        exact hf.compactSpace_of_compactSpace
      obtain ⟨L, hL, hcov⟩ := hΔ.exists_isCompact_cover
      exact ⟨_, ENNReal.toReal_nonneg, Δ, hΔ, D, hD, (ENNReal.ofReal_toReal (ne_top_of_le_ne_top
        (hyperbolicMeasure_ne_top_of_isCompact hL) (hΔ.measure_le hD hcov))).symm⟩
    · have : Nonempty M := ⟨e (1, 1)⟩
      obtain ⟨τ, hτ, hΦ⟩ :=
        hT.exists_tubeFamily_filling (fun _ => rfl) hN hΔ.manifoldInterior_eq_univ
      rw [huniq w hw']
      exact volume_lt_of_homeomorph_compl_tubeCores_proved τ hτ hΦ _ v
        ⟨ENNReal.toReal_nonneg, Γ, hT.isUniformizingGroup, s, hs,
          (ENNReal.ofReal_toReal hsf).symm⟩ hv
  · obtain ⟨E, hE⟩ := hnear w hw ε hε
    obtain ⟨R, hR⟩ := (E.finite_toSet.image fun x : ℤ × ℤ => x.1 ^ 2 + x.2 ^ 2).bddAbove
    refine ⟨R + 1, fun pq hpq N _ hN => (hE pq (fun hmem => ?_) N hN).2⟩
    have : pq.1.1 ^ 2 + pq.1.2 ^ 2 ≤ R := hR (Set.mem_image_of_mem _ hmem)
    omega

/-- All but finitely many coefficients on each cusp give hyperbolic fillings.

Route: the hyperbolic Dehn surgery theorem near `(∞, …, ∞)`
(`IsHoroballTruncationBy.exists_nhds_forall_isCompletedBy`, for the homeomorphism of
`IsHoroballTruncationBy.exists_interior_homeomorph`): a neighbourhood of this point misses only
finitely many primitive pairs at each torus (`exists_finset_forall_toReal_mem`), and the completion
of a deformed structure with primitive coefficients is a hyperbolic structure on every filling with
them. -/
theorem exists_finite_exceptional_coefficients_proved {ι : Type} [Finite ι] [Nonempty ι] {M : Type}
    [TopologicalSpace M] (e : ι → Torus → M) (hM : IsCuspTruncation e) :
    ∃ E : ι → Finset (ℤ × ℤ), ∀ d : ι → PrimitiveSurgeryCoefficient,
      (∀ i pq, d i = some pq → pq.1 ∉ E i) →
      ∀ (N : Type) [TopologicalSpace N], IsDehnFillingWithPrimitiveCoefficients e d N →
        IsHyperbolicThreeManifold (manifoldInterior 3 N) := by
  obtain ⟨Γ, g, h, a, b, j, hT, -⟩ := hM
  obtain ⟨φ, hφ⟩ := hT.exists_interior_homeomorph
  obtain ⟨W, hW, hd⟩ := hT.exists_nhds_forall_isCompletedBy φ hφ
  obtain ⟨E, hE⟩ := exists_finset_forall_toReal_mem hW
  refine ⟨E, fun d hdE N _ hN => ?_⟩
  obtain ⟨_, _, Γ', _, hΓ', -⟩ := (hd _ (hE d hdE)).2 d (fun _ => rfl) N hN
  exact ⟨Γ', hΓ'⟩

end Canon

end
