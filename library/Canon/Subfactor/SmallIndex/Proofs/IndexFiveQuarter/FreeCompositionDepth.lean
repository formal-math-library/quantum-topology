/-
Free compositions have infinite depth.
-/
import Canon.Subfactor.SmallIndex.Proofs.Foundations.PrincipalGraph.Tower
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.FreeComposition

/-!
# Free compositions have infinite depth

On every level the product of the complements of the one-arc generators is a projection with
positive trace that meets the level in scalar multiples and kills every Jones projection. So the
principal graph of a free composition with loop values above one has a vertex at every depth.

## Main results

* `FarTopology.Subfactor.FreeComposition.IsFreeComposition.infinite_of_isPrincipalGraph`
-/

open PlanarAlgebraB TemperleyLiebB
open LambdaLattice (IsMinimalProjection)

namespace FarTopology.Subfactor.FreeComposition

open _root_.Subfactor
open _root_.Subfactor.Intermediate (normE normF blockRho)

universe u v

/-- **The new projection of a level.** A self-adjoint idempotent of non-zero trace that is killed
by all one-arc generators and meets the algebra in scalar multiples. -/
theorem exists_newProjection {a b : ℝ} (ha : 1 < a) (hb : 1 < b) (n : ℕ) :
    ∃ P : FussCatalan ℂ ![(b : ℂ), (a : ℂ)] n,
      P * P = P ∧ FussCatalan.adjoint ![(b : ℂ), (a : ℂ)] n P = P ∧
        FussCatalan.markovTrace ![(b : ℂ), (a : ℂ)] n P ≠ 0 ∧
        (∀ j < n - 1, P * normE a b n j = 0) ∧ ∀ x, ∃ c : ℂ, P * x = c • P := by
  have ha0 : 0 < a := one_pos.trans ha
  have hb0 : 0 < b := one_pos.trans hb
  have hR := Intermediate.blockRelations ha0 hb0
  have hfam := hR.family n
  have hcomm : ∀ i < n - 1, ∀ j < n - 1, Commute (normF a b n i) (normF a b n j) := by
    intro i hi j hj
    rcases Nat.lt_trichotomy i j with h | rfl | h
    · rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt h) with rfl | h'
      · exact hfam.f_comm i (by omega)
      · exact (hfam.far i j h' hj _ (.inr rfl)).2
    · exact Commute.refl _
    · rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt h) with rfl | h'
      · exact (hfam.f_comm j (by omega)).symm
      · exact (hfam.far j i h' hi _ (.inr rfl)).2.symm
  have hρ : ∀ k, (1 : ℂ) - blockRho a b k ≠ 0 := fun k h => by
    have h1 : blockRho a b k = 1 := (sub_eq_zero.1 h).symm
    unfold blockRho at h1
    split_ifs at h1 <;> rw [← Complex.ofReal_one, Complex.ofReal_inj, inv_eq_one] at h1 <;>
      nlinarith
  have key : ∀ m ≤ n - 1, ∃ P : FussCatalan ℂ ![(b : ℂ), (a : ℂ)] n,
      P ∈ FussCatalanWords.wordAlg ℂ (normE a b n) (normF a b n) m ∧ P * P = P ∧
        FussCatalan.adjoint ![(b : ℂ), (a : ℂ)] n P = P ∧
        FussCatalan.markovTrace ![(b : ℂ), (a : ℂ)] n P ≠ 0 ∧
        (∀ j < n - 1, Commute P (normF a b n j)) ∧ ∀ j < m, P * normF a b n j = 0 := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨1, one_mem _, one_mul 1, ?_, ?_, fun j _ => Commute.one_left _,
        fun j hj => absurd hj j.not_lt_zero⟩
      · have h := hR.adjoint_mul n (FussCatalan.adjoint ![(b : ℂ), (a : ℂ)] n 1) 1
        rw [mul_one, hR.adjoint_adjoint, mul_one] at h
        exact h.symm
      · rw [hR.trace_one n]
        exact pow_ne_zero _ (Complex.ofReal_ne_zero.2 (mul_pos ha0 hb0).ne')
    | succ m ih =>
      intro hm
      obtain ⟨P, hPm, hPP, hPs, hPt, hPc, hP0⟩ := ih (by omega)
      set F := normF a b n m with hF
      have hPF : Commute P F := hPc m (by omega)
      have hFF : F * F = F := hfam.f_mul_f m (by omega)
      refine ⟨P * (1 - F), ?_, ?_, ?_, ?_, fun j hj => ?_, fun j hj => ?_⟩
      · exact mul_mem (FussCatalanWords.wordAlg_mono _ _ m.le_succ hPm)
          (sub_mem (one_mem _) (FussCatalanWords.mem_wordAlg m.lt_succ_self).2)
      · rw [((Commute.one_left P).sub_left hPF.symm).mul_mul_mul_comm, hPP,
          (IsIdempotentElem.one_sub hFF).eq]
      · rw [hR.adjoint_mul, hPs, map_sub, (hR.adjoint_gen n m (by omega)).2]
        have h := hR.adjoint_mul n (FussCatalan.adjoint ![(b : ℂ), (a : ℂ)] n 1) 1
        rw [mul_one, hR.adjoint_adjoint, mul_one] at h
        rw [← h, sub_mul, one_mul, mul_sub, mul_one, hPF.eq]
      · have h := (hR.markov n).markov_f m (by omega) P hPm
        rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
          mul_left_comm] at h
        have h' := mul_left_cancel₀ (inv_ne_zero (pow_ne_zero n
          (Complex.ofReal_ne_zero.2 (mul_pos ha0 hb0).ne'))) h
        rw [mul_sub, mul_one, map_sub, h', ← one_sub_mul]
        exact mul_ne_zero (hρ m) hPt
      · exact (hPc j hj).mul_left ((Commute.one_left _).sub_left (hcomm m (by omega) j hj))
      · rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hj'
        · rw [mul_assoc, sub_mul, one_mul, hFF, sub_self, mul_zero]
        · rw [mul_assoc, ((Commute.one_left _).sub_left (hcomm m (by omega) j (by omega))).eq,
            ← mul_assoc, hP0 j hj', zero_mul]
  obtain ⟨P, -, hPP, hPs, hPt, -, hP0⟩ := key (n - 1) le_rfl
  have hE : ∀ j < n - 1, P * normE a b n j = 0 := fun j hj => by
    rw [← hfam.f_mul_e j hj, ← mul_assoc, hP0 j hj, zero_mul]
  refine ⟨P, hPP, hPs, hPt, hE, fun x => ?_⟩
  have hx : x ∈ FussCatalanWords.wordAlg ℂ (normE a b n) (normF a b n) (n - 1) := by
    rw [hR.generate n]; exact Algebra.mem_top
  induction hx using Algebra.adjoin_induction with
  | mem g hg =>
    obtain ⟨j, hj, rfl | rfl⟩ := hg
    exacts [⟨0, by rw [hE j hj, zero_smul]⟩, ⟨0, by rw [hP0 j hj, zero_smul]⟩]
  | algebraMap r => exact ⟨r, by rw [← Algebra.commutes, ← Algebra.smul_def]⟩
  | add y w _ _ hy hw =>
    obtain ⟨c, hy⟩ := hy
    obtain ⟨d, hw⟩ := hw
    exact ⟨c + d, by rw [mul_add, hy, hw, add_smul]⟩
  | mul y w _ _ hy hw =>
    obtain ⟨c, hy⟩ := hy
    obtain ⟨d, hw⟩ := hw
    exact ⟨c * d, by rw [← mul_assoc, hy, smul_mul_assoc, hw, smul_smul]⟩

/-- **Free compositions have infinite depth**: every principal graph has infinitely many
vertices. -/
theorem IsFreeComposition.infinite_of_isPrincipalGraph {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {a b : ℝ} {N M : VonNeumannAlgebra H}
    (h : IsFreeComposition a b N M) (ha : 1 < a) (hb : 1 < b) {V : Type v} {Γ : PointedGraph V}
    (hΓ : N.IsPrincipalGraph M Γ) : Infinite V := by
  obtain ⟨B, _, _, _, _, T, e, tr, incl, Φ, Ψ, hI⟩ := h
  have hJ := hI.planar.1.1
  obtain ⟨φ, -⟩ := (SmallIndexSubfactors.isPrincipalGraph_iff_isomorphic_tower hJ Γ).1 hΓ
  have hvertex : ∀ k, ∃ p : B, IsMinimalProjection (relativeCommutant (T 0) (T k)) p ∧
      p ∉ projectionIdeal (fun k => relativeCommutant (T 0) (T k)) e k := by
    intro k
    obtain ⟨P, hPP, hPs, hPt, hPE, hPx⟩ := exists_newProjection ha hb k
    have hpp : (Ψ k P : B) * Ψ k P = Ψ k P := by rw [← MulMemClass.coe_mul, ← hI.map_mul, hPP]
    have hp0 : (Ψ k P : B) ≠ 0 := fun h0 => hPt <| by
      have h1 := (hI.map_eq_zero_iff k P).1 (Subtype.ext h0) P
      rwa [hPs, hPP] at h1
    have hscal : ∀ z ∈ relativeCommutant (T 0) (T k), ∃ c : ℂ,
        (Ψ k P : B) * z = c • (Ψ k P : B) := by
      intro z hz
      obtain ⟨x, rfl⟩ := hI.exists_map_eq hz
      obtain ⟨c, hc⟩ := hPx x
      exact ⟨c, by rw [← MulMemClass.coe_mul, ← hI.map_mul, hc, map_smul]; rfl⟩
    refine ⟨Ψ k P, ⟨(Ψ k P).2, ⟨hpp, ?_⟩, hp0, fun z hz => ?_⟩, fun hmem => hp0 ?_⟩
    · exact congrArg Subtype.val ((hI.map_adjoint k P).symm.trans (by rw [hPs]))
    · obtain ⟨c, hc⟩ := hscal z hz
      exact ⟨c, by rw [hc, smul_mul_assoc, hpp]⟩
    -- the projection kills the ideal of the last Jones projection
    have hpe : (Ψ k P : B) * e (k - 1) = 0 := by
      rcases Nat.lt_or_ge k 2 with hk | hk
      · rw [show k - 1 = 0 by omega, hJ.isAlgebraic.e_zero, mul_zero]
      · obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
        have h1 : (Ψ (j + 2) (normE a b (j + 2) j) : B) = e (j + 1) := by
          rw [normE, dif_pos (Nat.lt_succ_self (j + 1) : j + 1 < j + 2), map_smul,
            ← FussCatalan.tangleMap_jonesE _ j.succ_pos (Nat.lt_succ_self (j + 1))]
          show _ • (Ψ (j + 2) _ : B) = _
          rw [hI.coe_map_jonesE j.succ_pos (Nat.lt_succ_self (j + 1)),
            inv_smul_smul₀ (Complex.ofReal_ne_zero.2 hI.planar.1.2.2.1.ne')]
        rw [show j + 2 - 1 = j + 1 from rfl, ← h1, ← MulMemClass.coe_mul, ← hI.map_mul,
          hPE j (by omega), map_zero]
        rfl
    have hkill : ∀ y ∈ projectionIdeal (fun k => relativeCommutant (T 0) (T k)) e k,
        (Ψ k P : B) * y = 0 := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨x, hx, z, -, rfl⟩ := hy
        obtain ⟨c, hc⟩ := hscal x hx
        rw [← mul_assoc, ← mul_assoc, hc, smul_mul_assoc, hpe, smul_zero, zero_mul]
      | zero => exact mul_zero _
      | add y z _ _ hy hz => rw [mul_add, hy, hz, add_zero]
      | smul c y _ hy => rw [mul_smul_comm, hy, smul_zero]
    exact hpp.symm.trans (hkill _ hmem)
  choose p hp using hvertex
  exact Infinite.of_injective
    (fun k => φ.symm (⟨k, Quot.mk _ ⟨p k, hp k⟩⟩ :
      ProjectionVertex (fun k => relativeCommutant (T 0) (T k)) e))
    fun k l h => congrArg Sigma.fst (φ.symm.injective h)

end FarTopology.Subfactor.FreeComposition
