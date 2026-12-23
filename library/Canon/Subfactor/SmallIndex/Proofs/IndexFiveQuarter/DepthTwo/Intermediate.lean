import Canon.Lemmas.TopologicalTheories.Subfactor.DepthTwo.Levels
import Canon.Lemmas.LambdaLattice.ToCommutingSquares
import Canon.Lemmas.SmallIndexSubfactors.StandardInvariantClass
import Canon.Lemmas.Subfactor.Normalizer.OnSpace
import Canon.Lemmas.LambdaLattice.DualShift
import Canon.Subfactor.SmallIndex.Proofs.Izumi2221Duality
import Canon.Subfactor.Witnesses.DualStandardInvariant

/-!
# The intermediate factor of a single vertex of weight one at depth two

Let `N ⊆ M` have a standard λ-lattice with scalar `A 0 1`, squared modulus in `(5, 21 / 4]` and a
single vertex of weight `1` at depth `2`. Its projection comes from a unitary of `M` that
normalises `N` and has its square in `N`, the projections of trace `d⁻²` of `A 0 2` being `e 1`
and this one alone. So there is an intermediate factor of index `2` over `N`, and the index of `M`
over it is the square `(3 + √5) / 2` of the golden ratio.

## Main results

* `FarTopology.Subfactor.tr_eq_of_isomorphism`: the traces of `A 0 2` read in a tower.
* `FarTopology.Subfactor.exists_intermediate_of_hasSingleInvertible`: the intermediate factor.
-/

open LambdaLattice SmallIndexSubfactors Subfactor Subfactor.Tower
open scoped ENNReal

universe u

namespace FarTopology.Subfactor

open _root_.Subfactor.Gap
open VonNeumannAlgebra (jonesIndex)

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {L : LambdaLattice 𝔄}

/-- An isomorphism onto the lattice of a tower that carries the expectations onto `A 0 1 = ℂ` to
those of the tower carries the trace of `A 0 2` to that of the tower. -/
theorem tr_eq_of_isomorphism {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ} (hJ : IsJonesTower N M T e tr)
    (h01 : L.alg 0 1 = ⊥) (ψ : 𝔄 ≃⋆ₐ[ℂ] relativeCommutantUnion T)
    (hψR : ∀ (i j : ℕ) (x : L.toCommutingSquareLattice.alg i (j + 1))
      (y : (Tower.lattice hJ).alg i (j + 1)), ψ x = y →
        ψ (L.toCommutingSquareLattice.condR i j x) = (Tower.lattice hJ).condR i j y)
    (hψalg : ∀ i j x, x ∈ L.toCommutingSquareLattice.alg i j ↔ ψ x ∈ (Tower.lattice hJ).alg i j)
    {x : 𝔄} (hx : x ∈ L.alg 0 2) : tr (ψ x : B) = L.tr x := by
  obtain ⟨c, hc⟩ : ∃ c : ℂ, L.cond 0 1 x = c • (1 : 𝔄) := by
    have h := L.cond_mem 0 1 x
    rw [h01, StarSubalgebra.mem_bot] at h
    obtain ⟨c, hc⟩ := h
    exact ⟨c, by rw [← hc, Algebra.algebraMap_eq_smul_one]⟩
  have hLc : L.tr x = c := by
    rw [← L.tr_cond 0 1 x, hc, map_smul, L.tr_one, smul_eq_mul, mul_one]
  have hxm := (hψalg 0 (1 + 1) x).1 hx
  have h1 := Tower.tr_lattice_condR_mul hJ 0 1 ⟨ψ x, hxm⟩ (z := (1 : B)) (one_mem _)
  have h2 := hψR 0 1 ⟨x, hx⟩ ⟨ψ x, hxm⟩ rfl
  rw [show (L.toCommutingSquareLattice.condR 0 1 ⟨x, hx⟩ : 𝔄) = c • 1 from hc, map_smul,
    map_one] at h2
  rw [mul_one, mul_one, ← h2] at h1
  change tr (c • (1 : B)) = tr (ψ x : B) at h1
  rw [← h1, hLc, map_smul, hJ.isAlgebraic.tr_one, smul_eq_mul, mul_one]

/-- **Two projections of trace `τ` give an intermediate factor of index two.** In a Jones tower
of factors of an irreducible inclusion let `e 1` and `p` be the only projections of trace `τ` of
`N' ∩ M₁`. Then there is a factor `Q` between `N` and `M` with `[M : N] = [M : Q] * 2`. -/
theorem exists_intermediate_of_two_projections {T : ℕ → VonNeumannAlgebra H}
    {e : ℕ → H →L[ℂ] H} {tr : (H →L[ℂ] H) →ₗ[ℂ] ℂ}
    (hJ : IsAlgebraicJonesTower (fun k => (T k).toStarSubalgebra) e tr)
    (hfac : ∀ k, (T k).IsIIOneFactor) (htr : ∀ k, (T k).IsTrace fun x => tr x)
    (hirr : IsIrreducible (T 0) (T 1)) {p : H →L[ℂ] H}
    (hpmem : p ∈ relativeCommutant (T 0).toStarSubalgebra (T 2).toStarSubalgebra)
    (hpp : IsStarProjection p) (hpt : tr p = tr (e 1)) (hne : p ≠ e 1)
    (honly : ∀ q ∈ relativeCommutant (T 0).toStarSubalgebra (T 2).toStarSubalgebra,
      IsStarProjection q → tr q = tr (e 1) → q = e 1 ∨ q = p) :
    ∃ Q : VonNeumannAlgebra H, Q.IsIIOneFactor ∧ T 0 ≤ Q ∧ Q ≤ T 1 ∧
      jonesIndex (T 0) (T 1) = jonesIndex Q (T 1) * (2 : ℕ) := by
  obtain ⟨m, hm, hmp⟩ := Normalizer.exists_isNormalizing_of_tr_eq hJ (hfac 2).1
    (htr 2) hirr hpmem hpp hpt
  classical
  have hex := hm.exists_pow_mem hJ (Normalizer.exists_eq_smul_one_of_commute hirr)
  obtain ⟨k, hk1, hmk, hmin⟩ : ∃ k, 1 ≤ k ∧ m ^ k ∈ T 0 ∧ ∀ i, 1 ≤ i → i < k → m ^ i ∉ T 0 :=
    ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2,
      fun i hi hik hmem => Nat.find_min hex hik ⟨hi, hmem⟩⟩
  obtain ⟨horth, Q, hQ, hQ0, hQM, -, -, hQidx⟩ :=
    Normalizer.exists_intermediate hJ (hfac 0) (hfac 1) (htr 1) hirr hm hk1 hmk hmin
  have hproj0 : Normalizer.proj e (m ^ 0) = e 1 := by
    rw [Normalizer.proj, pow_zero, star_one, one_mul, mul_one]
  have hk : k = 2 := by
    rcases Nat.lt_or_ge k 2 with hlt | hge
    · exfalso
      obtain rfl : k = 1 := by omega
      rw [pow_one] at hmk
      refine hne ?_
      rw [← hmp, Normalizer.proj, ← hJ.e_commute 0 hmk, mul_assoc, hm.coisometry,
        mul_one]
    by_contra hk2
    have h3 : 2 < k := by omega
    have h20 := horth 2 h3 0 (by omega) (by omega)
    have h21 := horth 2 h3 1 (by omega) (by omega)
    rw [hproj0] at h20
    rw [pow_one, hmp] at h21
    have hm2 := hm.pow 2
    generalize m ^ 2 = w at h20 h21 hm2
    have hq := hm2.isStarProjection_proj hJ
    have htp := hm2.tr_proj hJ
    have hmem := hm2.proj_mem_relativeCommutant hJ
    generalize Normalizer.proj e w = q at h20 h21 hq htp hmem
    have hq0 : q ≠ 0 := fun h0 => by
      obtain ⟨r, hr, hr'⟩ := hJ.exists_tau_pos
      rw [h0, map_zero, hr'] at htp
      exact hr.ne' (Complex.ofReal_eq_zero.1 htp.symm)
    rcases honly q hmem hq htp with h1 | h1
    · rw [← h1, hq.isIdempotentElem.eq] at h20
      exact hq0 h20
    · rw [← h1, hq.isIdempotentElem.eq] at h21
      exact hq0 h21
  subst hk
  exact ⟨Q, hQ, hQ0, hQM, hQidx⟩

/-- **The intermediate factor of a single vertex of weight one.** -/
theorem exists_intermediate_of_hasSingleInvertible
    (hL : IsStandardInvariant N M L.toCommutingSquareLattice) (hst : L.IsStandard)
    (h01 : L.alg 0 1 = ⊥) (h5 : 5 < L.modulus ^ 2) (h21 : L.modulus ^ 2 ≤ 21 / 4)
    (h : HasSingleInvertible L) :
    ∃ P : VonNeumannAlgebra H, P.IsIIOneFactor ∧ N ≤ P ∧ P ≤ M ∧ jonesIndex N P = 2 ∧
      jonesIndex P M = ENNReal.ofReal ((3 + √5) / 2) := by
  obtain ⟨c, hc⟩ := isChain_two_wgraph_of_alg_eq_bot hst h01
  have hx := modulus_sq_eq_of_hasSingleInvertible hst h01 h5 h21 hc h
  obtain ⟨V, hV, hwV, huniq⟩ := h
  have hadj := adj_level_two_eq_one hst h01 h5 h21 hc hV
  obtain ⟨hN, hM, hNM, hfin⟩ := isIIOneFactor_of_standardInvariant hL
  obtain ⟨T, e, tr, hJ, hT0, hT1, hfac, htr⟩ :=
    exists_isJonesTower_toStarSubalgebra_of_jonesIndex_ne_top hN hM hNM hfin
  obtain ⟨ψ, hψalg, hψe, hψR, -⟩ := standardInvariant_isomorphic hL
    (StandardInvariantSanity.isStandardInvariant_lattice.{u, u} hJ)
  have hψtr := fun {x : 𝔄} (hx : x ∈ L.alg 0 2) =>
    tr_eq_of_isomorphism hJ h01 ψ hψR hψalg hx
  have hτ : tr (e 1) = (L.modulus : ℂ)⁻¹ ^ 2 := by
    rw [← L.tr_e le_rfl, ← hψtr (L.e_mem 1 le_rfl)]
    congr 1
    rw [show L.e 1 = L.toCommutingSquareLattice.e 1 from rfl, hψe, Tower.lattice_e]
  have hirr : IsIrreducible (T 0) (T 1) := by
    rw [hT0, hT1]
    exact (isIrreducible_iff hL).2 h01
  -- the only projections of trace `d⁻²`
  have honly : ∀ q ∈ relativeCommutant (T 0).toStarSubalgebra (T 2).toStarSubalgebra,
      IsStarProjection q → tr q = tr (e 1) →
      q = e 1 ∨ q = ((ψ V.2.out.1 : relativeCommutantUnion fun k => (T k).toStarSubalgebra) :
        H →L[ℂ] H) := by
    intro q hq hqq hqt
    have hqU : q ∈ relativeCommutantUnion fun k => (T k).toStarSubalgebra :=
      relativeCommutant_le_iSup hJ.isAlgebraic 0 2 hq
    obtain ⟨x, hx⟩ := EquivLike.surjective ψ ⟨q, hqU⟩
    have hxm : x ∈ L.alg 0 2 := (hψalg 0 2 x).2 (by rw [hx]; exact hq)
    have hxp : IsStarProjection x := by
      refine ⟨EquivLike.injective ψ (Subtype.ext ?_), EquivLike.injective ψ (Subtype.ext ?_)⟩
      · rw [map_mul, hx]
        exact hqq.isIdempotentElem.eq
      · rw [map_star, hx]
        exact hqq.isSelfAdjoint.star_eq
    have hxt : L.tr x = (L.modulus : ℂ)⁻¹ ^ 2 := by
      rw [← hψtr hxm, hx, ← hτ]
      exact hqt
    rcases eq_or_eq_of_tr_eq hst h01 hc hV hadj huniq hxm hxp hxt with rfl | rfl
    · left
      rw [show q = ((⟨q, hqU⟩ : relativeCommutantUnion fun k => (T k).toStarSubalgebra) :
        H →L[ℂ] H) from rfl, ← hx, show L.e 1 = L.toCommutingSquareLattice.e 1 from rfl, hψe,
        Tower.lattice_e]
    · exact Or.inr (by rw [hx])
  obtain ⟨⟨hvA, hvp, -, -⟩, hvI⟩ := L.isMinimalProjection_out V hV
  set p : H →L[ℂ] H :=
    ((ψ V.2.out.1 : relativeCommutantUnion fun k => (T k).toStarSubalgebra) : H →L[ℂ] H) with hp
  have hpmem : p ∈ relativeCommutant (T 0).toStarSubalgebra (T 2).toStarSubalgebra :=
    (hψalg 0 2 _).1 hvA
  have hpp : IsStarProjection p := by
    refine ⟨?_, ?_⟩
    · change p * p = p
      rw [hp, ← MulMemClass.coe_mul, ← map_mul, hvp.isIdempotentElem.eq]
    · change star p = p
      rw [hp, ← StarMemClass.coe_star, ← map_star, hvp.isSelfAdjoint.star_eq]
  have hpt : tr p = tr (e 1) := by
    rw [hτ, hp, hψtr hvA, tr_out_depth_two hV, hwV, mul_one, ← L.inv_modulus_sq_eq_ofReal]
  have hne : p ≠ e 1 := fun h1 => by
    refine hvI ?_
    rw [show V.2.out.1 = L.e 1 from EquivLike.injective ψ (Subtype.ext ?_)]
    · exact e_one_mem_basicIdeal L
    · rw [show L.e 1 = L.toCommutingSquareLattice.e 1 from rfl, hψe, Tower.lattice_e]
      exact h1
  obtain ⟨Q, hQ, hQ0, hQM, hQidx⟩ := exists_intermediate_of_two_projections hJ.isAlgebraic hfac
    htr hirr hpmem hpp hpt hne honly
  rw [hT0] at hQ0
  rw [hT1] at hQM
  rw [hT0, hT1] at hQidx
  have hidx : jonesIndex N M = ENNReal.ofReal (3 + √5) :=
    (jonesIndex_eq_modulus_sq hL).trans (congrArg ENNReal.ofReal hx)
  have hmul := jonesIndex_mul_of_basis
    (fun _ _ _ _ hM' hle hτ' hne =>
      VonNeumannAlgebra.exists_isQuasiBasis_of_jonesIndex_ne_top hM' hle hτ' hne)
    hN.1 hQ.1 hM.1 hQ0 hQM (hT1 ▸ htr 1)
  have hQM' : jonesIndex Q M = ENNReal.ofReal ((3 + √5) / 2) := by
    rw [hidx] at hQidx
    rw [show (3 + √5) / 2 = (3 + √5) * (2 : ℝ)⁻¹ by ring,
      ENNReal.ofReal_mul (by positivity), hQidx, ENNReal.ofReal_inv_of_pos two_pos,
      ENNReal.ofReal_ofNat, mul_assoc, Nat.cast_ofNat,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]
  refine ⟨Q, hQ, hQ0, hQM, ?_, hQM'⟩
  rw [hQidx] at hmul
  have h2 := (ENNReal.mul_right_inj (by rw [hQM']; positivity)
    (by rw [hQM']; exact ENNReal.ofReal_ne_top)).1 hmul
  exact h2.symm.trans Nat.cast_ofNat

/-- An inclusion with standard invariant dual to that of a realisation of `L` realises the dual
lattice. -/
theorem isStandardInvariant_dual_of_haveDual {𝔅 : Type} [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅]
    [StarModule ℂ 𝔅] {L : LambdaLattice 𝔅} {P Q : VonNeumannAlgebra H}
    (hL : IsStandardInvariant N M L.toCommutingSquareLattice)
    (h : HaveDualStandardInvariants N M P Q) :
    IsStandardInvariant P Q L.dual.toCommutingSquareLattice := by
  obtain ⟨ℭ, 𝔇, _, _, _, _, _, _, _, _, G, G', hG, hG', hd⟩ := h
  exact StandardInvariantSanity.of_isomorphic hG'
    ((hd.congr (standardInvariant_isomorphic hG hL)
        (standardInvariant_isomorphic hG' hG')).isomorphic
      (isDual_toCommutingSquareLattice_dual L))

/-- **The same on the basic construction.** When the dual lattice has the single vertex of
weight one, the basic construction `M ⊆ M₁` realises the dual lattice and has a factor of index `2`
over `M`. -/
theorem exists_intermediate_basicConstruction_of_hasSingleInvertible {𝔅 : Type} [Ring 𝔅]
    [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅] {L : LambdaLattice 𝔅}
    (hL : IsStandardInvariant N M L.toCommutingSquareLattice) (hst : L.IsStandard)
    (h01 : L.alg 0 1 = ⊥) (h5 : 5 < L.modulus ^ 2) (h21 : L.modulus ^ 2 ≤ 21 / 4)
    (h : HasSingleInvertible L.dual) :
    ∃ M₁ Q : VonNeumannAlgebra H, M₁.IsIIOneFactor ∧ Q.IsIIOneFactor ∧ M ≤ Q ∧ Q ≤ M₁ ∧
      IsStandardInvariant M M₁ L.dual.toCommutingSquareLattice ∧ jonesIndex M Q = 2 ∧
      jonesIndex Q M₁ = ENNReal.ofReal ((3 + √5) / 2) := by
  obtain ⟨hN, hM, hNM, hfin⟩ := isIIOneFactor_of_standardInvariant hL
  obtain ⟨M₁, p, tr, hM₁, -, -, -, -, hd⟩ :=
    exists_haveDualStandardInvariants_basicConstruction hN hM hNM hfin
  have hD := isStandardInvariant_dual_of_haveDual hL hd
  obtain ⟨Q, hQ, h1, h2, h3, h4⟩ := exists_intermediate_of_hasSingleInvertible hD
    (L.dual_isStandard hst) (alg_zero_one_dual_eq_bot h01) (by rwa [L.dual_modulus])
    (by rwa [L.dual_modulus]) h
  exact ⟨M₁, Q, hM₁, hQ, h1, h2, hD, h3, h4⟩

end FarTopology.Subfactor
