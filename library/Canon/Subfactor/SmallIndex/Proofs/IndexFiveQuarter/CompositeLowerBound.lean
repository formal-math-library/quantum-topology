import Canon.Lemmas.TopologicalTheories.Subfactor.Quotient.ProjectionCount
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.FreeComposition.Rank
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.FreeCompositionModel

/-!
# The fourth level of a composite is large

An irreducible inclusion with a projection beside the Jones projection in its second level, in
particular each free composition with loop values above one, has at least twenty-seven dimensions
in the fourth level of its standard invariant. This separates it from that of the `4442` subfactor,
whose fourth level has dimension at most fourteen.

## Main results

* `FarTopology.Subfactor.le_finrank_alg_four_of_orthogonalProjection`
* `FarTopology.Subfactor.FreeComposition.IsFreeComposition.le_finrank_alg_four`
-/

open Module Subfactor Subfactor.Tower SmallIndexSubfactors

universe u v w x

namespace FarTopology.Subfactor

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {B : Type w} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}

/-- A projection of the second relative commutant orthogonal to the Jones projection and of trace
neither zero nor that of the complement gives twenty-seven dimensions in the fourth level. -/
theorem le_finrank_alg_four_of_orthogonalProjection (hJ : IsJonesTower N M T e tr)
    (hirr : IsIrreducible N M) {p : B} (hp : p ∈ relativeCommutant (T 0) (T 2))
    (hpp : IsStarProjection p) (hep : e 1 * p = 0) (htp : tr p ≠ 0)
    (htp' : tr p ≠ 1 - tr (e 1)) {𝔄 : Type x} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄]
    [StarModule ℂ 𝔄] {G : CommutingSquareLattice 𝔄} (hG : IsStandardInvariant N M G) :
    27 ≤ finrank ℂ (G.alg 0 4) := by
  have h := hJ.isAlgebraic
  obtain ⟨a, ha, has, haa, hat⟩ := exists_threeProjections h hp hpp hep htp htp'
  obtain ⟨ι, hι, -⟩ := hJ.exists_equiv
  obtain ⟨v, hv, hind⟩ := exists_linearIndependent_of_threeProjections h (fun z hz => by
    obtain ⟨hz1, hcomm⟩ := mem_relativeCommutant_iff.1 hz
    obtain ⟨y, hy⟩ : ∃ y, ι y = ⟨z, hz1⟩ := ⟨ι.symm _, ι.apply_symm_apply _⟩
    obtain ⟨c, hc⟩ := hirr.2 _ y.2 (VonNeumannAlgebra.mem_commutant_iff.2 fun n hn => by
      have hk := hcomm _ ((hι ⟨n, hirr.1 hn⟩).2 hn)
      refine congrArg Subtype.val (EquivLike.injective ι (a₁ := ⟨n, hirr.1 hn⟩ * y)
        (a₂ := y * ⟨n, hirr.1 hn⟩) (Subtype.ext ?_))
      simpa [map_mul, hy] using hk)
    refine ⟨c, ?_⟩
    rw [(Subtype.ext hc : y = c • 1), map_smul, map_one] at hy
    exact (congrArg Subtype.val hy).symm) ha has haa hat
  have := hJ.finite_relativeCommutant 4
  rw [← FreeComposition.finrank_relativeCommutant_eq hJ hG]
  have hle := (LinearIndependent.of_comp
    ((relativeCommutant (T 0) (T 4)).subtype : _ →⋆ₐ[ℂ] B).toAlgHom.toLinearMap
    (v := fun i => (⟨v i, hv i⟩ : relativeCommutant (T 0) (T 4))) hind).fintype_card_le_finrank
  simpa using hle

/-- **A free composition** with loop values above one has at least twenty-seven dimensions in the
fourth level. -/
theorem FreeComposition.IsFreeComposition.le_finrank_alg_four {K : Type v}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {N' M' : VonNeumannAlgebra K} {a b : ℝ}
    (hF : FreeComposition.IsFreeComposition a b N' M') (ha : 1 < a) (hb : 1 < b) {𝔄 : Type x}
    [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {G : CommutingSquareLattice 𝔄}
    (hG : IsStandardInvariant N' M' G) : 27 ≤ finrank ℂ (G.alg 0 4) := by
  have ha0 : (0 : ℝ) < a := one_pos.trans ha
  have hb0 : (0 : ℝ) < b := one_pos.trans hb
  obtain ⟨B, _, _, _, _, T, e, tr, g, hJ, hg, hgp, heg, hte, htg, -⟩ :=
    hF.exists_orthogonal_projection ha0 hb0
  have ha2 : (1 : ℝ) < a ^ 2 := one_lt_pow₀ ha two_ne_zero
  have hb2 : (1 : ℝ) < b ^ 2 := one_lt_pow₀ hb two_ne_zero
  refine le_finrank_alg_four_of_orthogonalProjection hJ (hF.isIrreducible ha0 hb0) hg hgp heg
    ?_ ?_ hG
  all_goals
    rw [htg]
    try rw [hte]
    rw [mul_pow, mul_inv]
    norm_cast
  · nlinarith [inv_pos.2 (pow_pos ha0 2), inv_lt_one_of_one_lt₀ hb2]
  · nlinarith [inv_pos.2 (pow_pos hb0 2), inv_lt_one_of_one_lt₀ ha2]

end FarTopology.Subfactor
