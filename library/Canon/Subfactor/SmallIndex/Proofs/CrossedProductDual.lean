import Canon.Subfactor.SmallIndex.Proofs.CrossedProduct
import Canon.Lemmas.Subfactor.Normalizer.DualAction
import Canon.Subfactor.Witnesses.DualStandardInvariant

/-!
# Index five with an invertible bimodule: the dual is a cyclic fixed point inclusion

If a standard invariant of an irreducible inclusion of index `5` has a projection of `A 0 2` of
trace `1 / 5` other than the Jones projection, the dual invariant is that of the inclusion
`R ^ (ℤ/5) ⊆ R` of an outer action on a factor `R` of type II₁.

## Main result

* `Subfactor.exists_outerCyclicFive_dual_of_projection`
-/

open scoped ENNReal

universe u v

namespace Subfactor

open VonNeumannAlgebra Tower Normalizer StandardInvariantSanity

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {𝔄 : Type v} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]

/-- **The dual of the crossed product case.** In an irreducible inclusion of index `5`, a
projection of `A 0 2` of trace `1 / 5` other than `e 1` makes the dual standard invariant that of
the fixed points of an outer action of the group of order `5` on a factor of type II₁. -/
theorem exists_outerCyclicFive_dual_of_projection {G : CommutingSquareLattice 𝔄}
    (hG : IsStandardInvariant N M G) (hirr : IsIrreducible N M)
    (hidx : jonesIndex N M = 5) {p : 𝔄} (hp : p ∈ G.alg 0 (1 + 1)) (hpp : IsStarProjection p)
    (htp : (G.condR 0 1 ⟨p, hp⟩ : 𝔄) = (5 : ℂ)⁻¹ • 1) (hne : p ≠ G.e 1) :
    ∃ (R P : VonNeumannAlgebra H)
      (α : Multiplicative (ZMod 5) →* (R.toStarSubalgebra ≃⋆ₐ[ℂ] R.toStarSubalgebra)),
      R.IsIIOneFactor ∧ IsOuterAction R α ∧ IsFixedPointAlgebra R α Set.univ P ∧
        IsFixedPointAlgebra R α
          ((⊥ : Subgroup (Multiplicative (ZMod 5))) : Set (Multiplicative (ZMod 5))) R ∧
        HaveDualStandardInvariants N M P R := by
  obtain ⟨hN, hM, hNM, hfin⟩ := isIIOneFactor_and_index_ne_top hG
  obtain ⟨L, e, tr, hJ, hL0, hL1, hfac, htr⟩ :=
    exists_isJonesTower_toStarSubalgebra_of_jonesIndex_ne_top hN hM hNM hfin
  obtain ⟨ψ, hψalg, hψe, hψR, -⟩ := isomorphic hG (isStandardInvariant_lattice.{u, u} hJ)
  have hτ : tr (e 1) = ((1 / 5 : ℝ) : ℂ) := by
    obtain ⟨r, hr, hr'⟩ := hJ.isAlgebraic.exists_tau_pos
    have h1 := hJ.jonesIndex_eq
    rw [hidx, hr', Complex.ofReal_re, show (5 : ℝ≥0∞) = ENNReal.ofReal 5 by norm_num,
      ENNReal.ofReal_eq_ofReal_iff (by norm_num) (inv_nonneg.2 hr.le)] at h1
    rw [hr', h1, one_div, inv_inv]
  -- the projection in the tower
  have hxm := (hψalg 0 (1 + 1) p).1 hp
  set q : H →L[ℂ] H :=
    ((ψ p : relativeCommutantUnion fun k => (L k).toStarSubalgebra) : H →L[ℂ] H) with hq
  have hqmem : q ∈ relativeCommutant (L 0).toStarSubalgebra (L 2).toStarSubalgebra := hxm
  have hqp : IsStarProjection q := by
    refine ⟨?_, ?_⟩
    · show q * q = q
      rw [hq, ← MulMemClass.coe_mul, ← map_mul, hpp.isIdempotentElem.eq]
    · show star q = q
      rw [hq, ← StarMemClass.coe_star, ← map_star, hpp.isSelfAdjoint.star_eq]
  have hqtr : tr q = tr (e 1) := by
    have h1 := Tower.tr_lattice_condR_mul hJ 0 1 ⟨ψ p, hxm⟩ (z := (1 : H →L[ℂ] H)) (one_mem _)
    rw [mul_one, mul_one, ← hψR 0 1 ⟨p, hp⟩ ⟨ψ p, hxm⟩ rfl, htp, map_smul, map_one] at h1
    change tr ((5 : ℂ)⁻¹ • (1 : H →L[ℂ] H)) = tr q at h1
    rw [← h1, map_smul, hJ.isAlgebraic.tr_one, hτ, smul_eq_mul, mul_one]
    push_cast
    ring
  have hqne : q ≠ e 1 := fun h1 => by
    refine hne (EquivLike.injective ψ (Subtype.ext ?_))
    show q = ((ψ (G.e 1) : relativeCommutantUnion fun k => (L k).toStarSubalgebra) : H →L[ℂ] H)
    rw [hψe, Tower.lattice_e]
    exact h1
  have hirr' : IsIrreducible (L 0) (L 1) := by rwa [hL0, hL1]
  have hidx' : jonesIndex (L 0) (L 1) = 5 := by rw [hL0, hL1, hidx]
  obtain ⟨m, hm, -, hm5, -, horth, hsum, -⟩ := exists_crossedProduct_of_index_five hJ.isAlgebraic
    hfac htr hirr' hidx' hτ hqmem hqp hqtr hqne
  obtain ⟨α, hα, hfix, hbot, -⟩ := exists_isOuterAction_fixedPoints hJ.isAlgebraic hirr' hm hm5
    horth hsum
  rw [hL1] at hfix
  obtain ⟨hJ', 𝔅, ℭ, i₁, i₂, i₃, i₄, j₁, j₂, j₃, j₄, G₁, G₂, hG₁, hG₂, hd, -, -⟩ :=
    exists_isDual_of_isJonesTower hJ hL1 hfac htr
  exact ⟨L 2, M, α, hfac 2, hα, hfix, hbot, 𝔅, ℭ, i₁, i₂, i₃, i₄, j₁, j₂, j₃, j₄, G₁, G₂, hG₁,
    hG₂, hd⟩

end Subfactor
