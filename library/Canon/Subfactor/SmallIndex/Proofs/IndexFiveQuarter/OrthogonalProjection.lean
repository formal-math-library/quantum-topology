/-
A second projection of least trace at depth two gives an intermediate factor of index two.
-/
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.DepthTwo.Intermediate
import Canon.Lemmas.LambdaLattice.Basic
import Canon.Lemmas.Subfactor.TowerRelativeCommutantIso
import Canon.Subfactor.Witnesses.RelativeCommutantLattice

/-!
# An orthogonal projection of trace `τ` at depth two

If the second relative commutant of an irreducible inclusion of index `s > 3` has dimension at
most three and holds a projection orthogonal to the Jones projection `e` with the trace of `e`,
these are its only projections of that trace, and the inclusion has an intermediate factor of
index two over the smaller factor.

## Main results

* `FarTopology.Subfactor.eq_or_eq_of_orthogonal`
* `FarTopology.Subfactor.exists_intermediate_of_orthogonal`
-/

open Module Subfactor Subfactor.Tower
open scoped ENNReal

universe u w

namespace FarTopology.Subfactor

open VonNeumannAlgebra (jonesIndex)

/-- In a subspace of dimension at most three with two orthogonal idempotents `e`, `g` and `1`,
where a functional takes the value `τ` at both and `1` at `1`, these are the only idempotents
with value `τ`, unless `τ` is `0`, `1`, `1 / 2` or `1 / 3`. -/
theorem eq_or_eq_of_orthogonal {B : Type w} [Ring B] [Algebra ℂ B] {S : Submodule ℂ B}
    [Module.Finite ℂ S] (hS : finrank ℂ S ≤ 3) (φ : B →ₗ[ℂ] ℂ) {τ : ℂ} {e g q : B} (he : e ∈ S)
    (hg : g ∈ S) (h1 : (1 : B) ∈ S) (hee : e * e = e) (hgg : g * g = g) (heg : e * g = 0)
    (hge : g * e = 0) (hφ1 : φ 1 = 1) (hφe : φ e = τ) (hφg : φ g = τ) (hτ : τ ≠ 0)
    (hτ1 : τ ≠ 1) (hτ2 : 2 * τ ≠ 1) (hτ3 : 3 * τ ≠ 1) (hq : q ∈ S) (hqq : q * q = q)
    (hφq : φ q = τ) : q = e ∨ q = g := by
  set r : B := 1 - e - g with hr
  have her : e * r = 0 := by rw [hr, mul_sub, mul_sub, mul_one, hee, heg]; simp
  have hre : r * e = 0 := by rw [hr, sub_mul, sub_mul, one_mul, hee, hge]; simp
  have hgr : g * r = 0 := by rw [hr, mul_sub, mul_sub, mul_one, hgg, hge]; simp
  have hrg : r * g = 0 := by rw [hr, sub_mul, sub_mul, one_mul, hgg, heg]; simp
  have hrr : r * r = r := by
    conv_lhs => rw [hr, sub_mul, sub_mul, one_mul, ← hr, her, hgr, sub_zero, sub_zero]
  have hφr : φ r = 1 - 2 * τ := by rw [hr, map_sub, map_sub, hφ1, hφe, hφg]; ring
  have hne : ∀ x : B, φ x ≠ 0 → x ≠ 0 := fun x hx h => hx (by rw [h, map_zero])
  have hr0 : r ≠ 0 := hne r (by rw [hφr, sub_ne_zero]; exact hτ2.symm)
  have he0 : e ≠ 0 := hne e (hφe ▸ hτ)
  have hg0 : g ≠ 0 := hne g (hφg ▸ hτ)
  have hmul : ∀ α β γ : ℂ, e * (α • e + β • g + γ • r) = α • e ∧
      g * (α • e + β • g + γ • r) = β • g ∧ r * (α • e + β • g + γ • r) = γ • r := fun α β γ => by
    simp [mul_add, hee, hgg, heg, hge, her, hre, hgr, hrg, hrr]
  -- the three idempotents are a basis
  obtain ⟨α, β, γ, hq'⟩ : ∃ α β γ : ℂ, q = α • e + β • g + γ • r := by
    let v : Fin 3 → S := ![⟨e, he⟩, ⟨g, hg⟩, ⟨r, sub_mem (sub_mem h1 he) hg⟩]
    have hv : LinearIndependent ℂ v := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have hc' : c 0 • e + c 1 • g + c 2 • r = 0 := by
        simpa [Fin.sum_univ_three, v] using congrArg Subtype.val hc
      obtain ⟨k1, k2, k3⟩ := hmul (c 0) (c 1) (c 2)
      rw [hc', mul_zero, eq_comm] at k1 k2 k3
      fin_cases i
      · exact (smul_eq_zero.1 k1).resolve_right he0
      · exact (smul_eq_zero.1 k2).resolve_right hg0
      · exact (smul_eq_zero.1 k3).resolve_right hr0
    have htop := hv.span_eq_top_of_card_eq_finrank' (le_antisymm
      (by simpa using hv.fintype_card_le_finrank) (by simpa using hS))
    have hmem : (⟨q, hq⟩ : S) ∈ Submodule.span ℂ (Set.range v) := by rw [htop]; trivial
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hmem
    exact ⟨c 0, c 1, c 2, by simpa [Fin.sum_univ_three, v] using (congrArg Subtype.val hc).symm⟩
  obtain ⟨k1, k2, k3⟩ := hmul α β γ
  have hsq : α * α = α ∧ β * β = β ∧ γ * γ = γ := by
    have h : ∀ x : B, ∀ c : ℂ, x ≠ 0 → x * q = c • x → c * c = c := fun x c hx hxc => by
      refine sub_eq_zero.1 ((smul_eq_zero.1 ?_).resolve_right hx)
      rw [sub_smul, sub_eq_zero, mul_smul, ← hxc, ← smul_mul_assoc, ← hxc, mul_assoc, hqq]
    rw [← hq'] at k1 k2 k3
    exact ⟨h e α he0 k1, h g β hg0 k2, h r γ hr0 k3⟩
  have h01 : ∀ c : ℂ, c * c = c → c = 0 ∨ c = 1 := fun c hc => by
    rcases eq_or_ne c 0 with h | h
    · exact Or.inl h
    · exact Or.inr (mul_left_cancel₀ h (hc.trans (mul_one c).symm))
  rw [hq', map_add, map_add, map_smul, map_smul, map_smul, hφe, hφg, hφr] at hφq
  simp only [smul_eq_mul] at hφq
  rcases h01 α hsq.1 with rfl | rfl <;> rcases h01 β hsq.2.1 with rfl | rfl <;>
    rcases h01 γ hsq.2.2 with rfl | rfl
  · exact absurd (by linear_combination -hφq) hτ
  · exact absurd (by linear_combination -hφq) hτ3
  · right; simp [hq']
  · exact absurd (by linear_combination -hφq) hτ2
  · left; simp [hq']
  · exact absurd (by linear_combination -hφq) hτ2
  · exact absurd (by linear_combination hφq) hτ
  · exact absurd (by linear_combination -hφq) hτ1

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H}

/-- **An intermediate factor of index two.** An irreducible inclusion of index `s > 3` whose second
relative commutant has dimension at most three and contains a projection orthogonal to the Jones
projection, of the same trace, has a factor of index two over the smaller one. -/
theorem exists_intermediate_of_orthogonal {B : Type w} [Ring B] [StarRing B] [Algebra ℂ B]
    [StarModule ℂ B] {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}
    (hJ : IsJonesTower N M T e tr) (hirr : IsIrreducible N M) {g : B}
    (hg : g ∈ relativeCommutant (T 0) (T 2)) (hgp : IsStarProjection g) (heg : e 1 * g = 0)
    (hgt : tr g = tr (e 1)) (hdim : finrank ℂ (relativeCommutant (T 0) (T 2)) ≤ 3) {s : ℝ}
    (hs : 3 < s) (hidx : jonesIndex N M = ENNReal.ofReal s) :
    ∃ Q : VonNeumannAlgebra H, Q.IsIIOneFactor ∧ N ≤ Q ∧ Q ≤ M ∧
      jonesIndex N Q = ENNReal.ofReal 2 ∧ jonesIndex Q M = ENNReal.ofReal (s / 2) := by
  obtain ⟨L, e₀, tr₀, hJ₀, hL0, hL1, hfac, htr⟩ :=
    exists_isJonesTower_toStarSubalgebra_of_jonesIndex_ne_top hJ.isIIOneFactor_fst
      hJ.isIIOneFactor_snd hJ.le hJ.index_ne_top
  have h := hJ.isAlgebraic
  have h₀ := hJ₀.isAlgebraic
  obtain ⟨ψ, hmem, he, hψtr, -, -⟩ := hJ.exists_starAlgEquiv_iSup_relativeCommutant hJ₀
  obtain ⟨p, hp⟩ : ∃ p, p = ψ ⟨g, relativeCommutant_le_iSup h 0 2 hg⟩ := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = ψ ⟨e 1, e_mem_iSup h 1⟩ := ⟨_, rfl⟩
  have hEe : (E : H →L[ℂ] H) = e₀ 1 := hE ▸ he 1 _ rfl
  have hτ : tr₀ (e₀ 1) = ((s⁻¹ : ℝ) : ℂ) := by
    obtain ⟨r, hr, hre⟩ := h₀.exists_tau_pos
    have h1 := hJ₀.jonesIndex_eq
    rw [hidx, hre, Complex.ofReal_re,
      ENNReal.ofReal_eq_ofReal_iff (by linarith) (inv_pos.2 hr).le] at h1
    rw [hre, h1, inv_inv]
  have hpt : tr₀ (p : H →L[ℂ] H) = tr₀ (e₀ 1) := by
    rw [← hEe, hE, hp, hψtr, hψtr]
    exact hgt
  have hpp : IsStarProjection p := hp ▸ IsStarProjection.map
    (⟨Subtype.ext hgp.isIdempotentElem.eq, Subtype.ext hgp.isSelfAdjoint.star_eq⟩ :
      IsStarProjection (⟨g, relativeCommutant_le_iSup h 0 2 hg⟩ :
        Tower.relativeCommutantUnion T)) ψ
  have hpp' : IsStarProjection (p : H →L[ℂ] H) :=
    ⟨congrArg Subtype.val hpp.isIdempotentElem.eq, congrArg Subtype.val hpp.isSelfAdjoint.star_eq⟩
  have hep : e₀ 1 * (p : H →L[ℂ] H) = 0 := by
    rw [← hEe, ← MulMemClass.coe_mul, hE, hp, ← map_mul]
    rw [show (⟨e 1, e_mem_iSup h 1⟩ * ⟨g, relativeCommutant_le_iSup h 0 2 hg⟩ :
      Tower.relativeCommutantUnion T) = 0 from Subtype.ext heg, map_zero]
    rfl
  have hpe : (p : H →L[ℂ] H) * e₀ 1 = 0 := by
    simpa [(h₀.e_isStarProjection 0).isSelfAdjoint.star_eq, hpp'.isSelfAdjoint.star_eq]
      using congrArg star hep
  have hpm : (p : H →L[ℂ] H) ∈
      relativeCommutant (L 0).toStarSubalgebra (L 2).toStarSubalgebra := hp ▸ (hmem 0 2 _).2 hg
  -- the dimension of the level of the new tower
  set R := relativeCommutant (L 0).toStarSubalgebra (L 2).toStarSubalgebra with hR
  have := hJ.finite_relativeCommutant 2
  have : Module.Finite ℂ R := hJ₀.finite_relativeCommutant 2
  have hmap : ((Tower.lattice hJ).alg 0 2).map (ψ : Tower.relativeCommutantUnion T →⋆ₐ[ℂ] _) =
      (Tower.lattice hJ₀).alg 0 2 := by
    ext y
    refine ⟨?_, fun hy => ⟨ψ.symm y, (hmem 0 2 _).1 (by rw [ψ.apply_symm_apply]; exact hy),
      ψ.apply_symm_apply y⟩⟩
    rintro ⟨x, hx, rfl⟩
    exact (hmem 0 2 x).2 hx
  have hdim₀ : finrank ℂ R ≤ 3 := by
    rw [hR, ← (Tower.latticeAlgEquiv h₀ 0 2).finrank_eq]
    refine Eq.trans_le ?_ hdim
    rw [← (Tower.latticeAlgEquiv h 0 2).finrank_eq]
    show finrank ℂ ((Tower.lattice hJ₀).alg 0 2) = finrank ℂ ((Tower.lattice hJ).alg 0 2)
    rw [← hmap, LambdaLattice.finrank_map_starAlgEquiv]
  have he₀m : e₀ 1 ∈ R := Tower.mem_relativeCommutant_iff.2
    ⟨h₀.e_mem 0, fun _ hs => (h₀.e_commute 0 hs).symm⟩
  have honly : ∀ q ∈ R, IsStarProjection q → tr₀ q = tr₀ (e₀ 1) →
      q = e₀ 1 ∨ q = (p : H →L[ℂ] H) := fun q hq hqq hqt => by
    have hcast : ∀ x : ℝ, x ≠ s⁻¹ → (x : ℂ) ≠ tr₀ (e₀ 1) := fun x hx h' =>
      hx (Complex.ofReal_inj.1 (h'.trans hτ))
    have hs0 : (0 : ℝ) < s⁻¹ := by positivity
    have hs3 : s⁻¹ < 3⁻¹ := inv_strictAnti₀ (by norm_num) hs
    refine eq_or_eq_of_orthogonal (S := R.toSubalgebra.toSubmodule) hdim₀ tr₀ he₀m hpm (one_mem R)
      (h₀.e_mul_self 0) hpp'.isIdempotentElem.eq hep hpe h₀.tr_one rfl hpt ?_ ?_ ?_ ?_ hq
      hqq.isIdempotentElem.eq hqt
    · simpa using (hcast 0 hs0.ne).symm
    · simpa using (hcast 1 (by linarith)).symm
    · intro h2
      refine hcast (1 / 2) (by linarith) ?_
      push_cast
      linear_combination -(1 / 2) * h2
    · intro h3
      refine hcast (1 / 3) (by linarith) ?_
      push_cast
      linear_combination -(1 / 3) * h3
  have hne : (p : H →L[ℂ] H) ≠ e₀ 1 := fun h1 => h₀.e_ne_zero 0 (by
    rw [← h₀.e_mul_self 0]
    nth_rewrite 2 [← h1]
    exact hep)
  obtain ⟨Q, hQ, hQ0, hQM, hQidx⟩ := exists_intermediate_of_two_projections h₀ hfac htr
    (by rw [hL0, hL1]; exact hirr) hpm hpp' hpt hne honly
  subst hL0 hL1
  have hQM' : jonesIndex Q (L 1) = ENNReal.ofReal (s / 2) := by
    rw [hidx] at hQidx
    rw [div_eq_mul_inv, ENNReal.ofReal_mul (by linarith), hQidx, ENNReal.ofReal_inv_of_pos two_pos,
      ENNReal.ofReal_ofNat, mul_assoc, Nat.cast_ofNat,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]
  refine ⟨Q, hQ, hQ0, hQM, ?_, hQM'⟩
  have hmul := jonesIndex_mul_of_basis
    (fun _ _ _ _ hM' hle hτ' hne =>
      VonNeumannAlgebra.exists_isQuasiBasis_of_jonesIndex_ne_top hM' hle hτ' hne)
    hJ₀.isIIOneFactor_fst.1 hQ.1 hJ₀.isIIOneFactor_snd.1 hQ0 hQM (htr 1)
  rw [hQidx] at hmul
  have hpos : (0 : ℝ) < s / 2 := by linarith
  have h2 := (ENNReal.mul_right_inj (by rw [hQM']; simpa using hpos)
    (by rw [hQM']; exact ENNReal.ofReal_ne_top)).1 hmul
  exact h2.symm.trans (Nat.cast_ofNat.trans (ENNReal.ofReal_ofNat 2).symm)

end FarTopology.Subfactor
