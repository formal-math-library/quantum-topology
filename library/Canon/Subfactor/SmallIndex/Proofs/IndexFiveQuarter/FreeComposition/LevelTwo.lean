/-
The second level of a free composition.
-/
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.FreeComposition.Universality

/-!
# The second level of a free composition

The second relative commutant of a free composition with loop values `b`, `a` is spanned by the
identity, the Jones projection `e` and one projection `f` above it, of trace `a⁻²`. So an
idempotent of this level that absorbs `e` has the trace of `1`, `e`, `f` or `e + 1 - f`.

## Main results

* `FarTopology.Subfactor.FreeComposition.IsFussCatalanImage.tr_map_normF`
* `FarTopology.Subfactor.FreeComposition.IsFussCatalanImage.tr_mem_of_idempotent`
-/

open PlanarAlgebraB TemperleyLiebB

namespace FarTopology.Subfactor.FreeComposition.IsFussCatalanImage

open _root_.Subfactor
open _root_.Subfactor.Intermediate (normE normF)

universe u w

variable {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {B : Type u} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {a b : ℝ} {N M : VonNeumannAlgebra H} {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B}
  {tr : B →ₗ[ℂ] ℂ}
  {incl : ∀ k, relativeCommutant (T 0) (T k) →ₐ[ℂ] relativeCommutant (T 0) (T (k + 1))}
  {Φ : Presentation ℂ (fun k => relativeCommutant (T 0) (T k))
    (fun k => relativeCommutant (T 0) (T k)) incl}
  {Ψ : ∀ k, FussCatalan ℂ ![(b : ℂ), (a : ℂ)] k →ₗ[ℂ] relativeCommutant (T 0) (T k)}
  (h : IsFussCatalanImage a b N M T e tr Φ Ψ) (ha : 0 < a) (hb : 0 < b)

include h ha hb

/-- The generator with two arcs goes to the Jones projection. -/
theorem map_normE : (Ψ 2 (normE a b 2 0) : B) = e 1 := by
  rw [normE, dif_pos (Nat.lt_succ_self (0 + 1) : 0 + 1 < 2), map_smul,
    ← FussCatalan.tangleMap_jonesE _ le_rfl one_lt_two]
  show _ • (Ψ 2 _ : B) = _
  rw [h.coe_map_jonesE le_rfl one_lt_two,
    inv_smul_smul₀ (Complex.ofReal_ne_zero.2 (mul_pos ha hb).ne')]

/-- The generator with one arc has trace `a⁻²`. -/
theorem tr_map_normF : tr (Ψ 2 (normF a b 2 0) : B) = (((a ^ 2)⁻¹ : ℝ) : ℂ) := by
  obtain ⟨hJ, hext, -, -⟩ := h.planar.1
  have hδ : ((a * b : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (mul_pos ha hb).ne'
  have h1 := h.coe_map_capLeft 1
    (FussCatalan.blockGen ![(b : ℂ), (a : ℂ)] 2 1 1 le_rfl one_lt_two one_le_two)
  rw [FussCatalan.tangleMap_capLeft_blockGen _ le_rfl one_le_two, FussCatalan.prod_inside_one,
    if_neg Nat.not_even_one, map_smul, h.map_one] at h1
  have h2 := congrArg tr h1
  rw [map_smul tr, Tower.tr_lexp_zero_of_isExtremal hJ hext (Ψ 2 _).2, smul_eq_mul] at h2
  change tr ((b : ℂ) • (1 : B)) = _ at h2
  rw [map_smul, hJ.isAlgebraic.tr_one, smul_eq_mul, mul_one] at h2
  rw [normF, dif_pos (Nat.lt_succ_self (0 + 1) : 0 + 1 < 2), map_smul,
    if_pos (by decide : Odd (0 + 1))]
  show tr ((a : ℂ)⁻¹ • (Ψ 2 _ : B)) = _
  rw [map_smul, smul_eq_mul, ← mul_right_inj' hδ, mul_left_comm, ← h2]
  push_cast
  field_simp

/-- The trace of an idempotent of the second level that absorbs the Jones projection. -/
theorem tr_mem_of_idempotent {p : B} (hp : p ∈ relativeCommutant (T 0) (T 2)) (hpp : p * p = p)
    (hpe : p * e 1 = e 1) :
    tr p = 1 ∨ tr p = ((((a * b) ^ 2)⁻¹ : ℝ) : ℂ) ∨ tr p = (((a ^ 2)⁻¹ : ℝ) : ℂ) ∨
      tr p = ((((a * b) ^ 2)⁻¹ : ℝ) : ℂ) + 1 - (((a ^ 2)⁻¹ : ℝ) : ℂ) := by
  have hR := Intermediate.blockRelations ha hb
  have hJ := h.planar.1.1.isAlgebraic
  set f : B := (Ψ 2 (normF a b 2 0) : B)
  have he : e 1 * e 1 = e 1 := hJ.e_mul_self 0
  have hE := h.map_normE ha hb
  have hff : f * f = f := by
    rw [← MulMemClass.coe_mul, ← h.map_mul, (hR.family 2).f_mul_f 0 one_pos]
  have hef : e 1 * f = e 1 := by
    rw [← hE, ← MulMemClass.coe_mul, ← h.map_mul, (hR.family 2).e_mul_f 0 one_pos]
  have hfe : f * e 1 = e 1 := by
    rw [← hE, ← MulMemClass.coe_mul, ← h.map_mul, (hR.family 2).f_mul_e 0 one_pos]
  obtain ⟨x, rfl⟩ := h.exists_map_eq hp
  obtain ⟨u, v, w, hx⟩ : ∃ u v w : ℂ,
      (Ψ 2 x : B) = u • e 1 + v • (f - e 1) + w • (1 - f) := by
    clear hp hpp hpe
    have hx : x ∈ FussCatalanWords.wordAlg ℂ (normE a b 2) (normF a b 2) (2 - 1) := by
      rw [hR.generate 2]; exact Algebra.mem_top
    induction hx using Algebra.adjoin_induction with
    | mem g hg =>
      obtain ⟨j, hj, hg⟩ := hg
      obtain rfl : j = 0 := by omega
      rcases hg with rfl | rfl
      · exact ⟨1, 0, 0, by rw [hE]; module⟩
      · exact ⟨1, 1, 0, by module⟩
    | algebraMap r =>
      refine ⟨r, r, r, ?_⟩
      rw [Algebra.algebraMap_eq_smul_one, map_smul, h.map_one]
      show r • (1 : B) = _
      module
    | add y z _ _ hy hz =>
      obtain ⟨u, v, w, hy⟩ := hy
      obtain ⟨u', v', w', hz⟩ := hz
      refine ⟨u + u', v + v', w + w', ?_⟩
      rw [map_add, AddMemClass.coe_add, hy, hz]
      module
    | mul y z _ _ hy hz =>
      obtain ⟨u, v, w, hy⟩ := hy
      obtain ⟨u', v', w', hz⟩ := hz
      refine ⟨u * u', v * v', w * w', ?_⟩
      rw [h.map_mul, MulMemClass.coe_mul, hy, hz]
      simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub,
        smul_add, smul_smul, one_mul, mul_one, he, hff, hef, hfe]
      module
  rw [hx] at hpp hpe ⊢
  have htf : tr f = (((a ^ 2)⁻¹ : ℝ) : ℂ) := h.tr_map_normF ha hb
  have hte : tr (e 1) = ((((a * b) ^ 2)⁻¹ : ℝ) : ℂ) := by
    obtain ⟨r, hr, hre⟩ := hJ.exists_tau_pos
    have h1 := h.planar.1.1.jonesIndex_eq
    rw [h.planar.1.2.2.2, hre, Complex.ofReal_re,
      ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (inv_pos.2 hr).le] at h1
    rw [hre, h1, inv_inv]
  simp only [map_add, map_smul, map_sub, hJ.tr_one, htf, hte, smul_eq_mul]
  -- the coefficient of the Jones projection is one
  have hu : u = 1 := by
    have h0 : (u - 1) • e 1 = 0 := by
      rw [sub_smul, one_smul, sub_eq_zero]
      refine (Eq.symm ?_).trans hpe
      simp only [add_mul, sub_mul, smul_mul_assoc, one_mul, he, hfe]
      module
    exact sub_eq_zero.1 ((smul_eq_zero.1 h0).resolve_right (hJ.e_ne_zero 0))
  subst hu
  -- the other two coefficients are zero or one, or belong to a vanishing projection
  have h0 : (v * v - v) • (f - e 1) + (w * w - w) • (1 - f) = 0 := by
    rw [← sub_eq_zero] at hpp
    rw [← hpp]
    simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub,
      smul_add, smul_smul, one_mul, mul_one, he, hff, hef, hfe]
    module
  have hvv : (v * v - v) • (f - e 1) = 0 := by
    have := congrArg (f * ·) h0
    simpa [mul_add, mul_sub, mul_smul_comm, hff, hfe] using this
  have hww : (w * w - w) • (1 - f) = 0 := by rwa [hvv, zero_add] at h0
  have hscal : ∀ (v d : ℂ), (v * v - v) * d = 0 → v * d = 0 ∨ v * d = d := fun v d h => by
    rcases eq_or_ne v 0 with rfl | hv0
    · exact Or.inl (zero_mul d)
    · refine Or.inr (mul_left_cancel₀ hv0 ?_)
      linear_combination h
  have hv := hscal v (tr f - tr (e 1)) (by simpa using congrArg tr hvv)
  have hw := hscal w (1 - tr f) (by simpa [hJ.tr_one] using congrArg tr hww)
  rw [htf, hte] at hv
  rw [htf] at hw
  rcases hv with hv | hv <;> rcases hw with hw | hw <;> rw [hv, hw]
  · right; left; ring
  · right; right; right; ring
  · right; right; left; ring
  · left; ring

end FarTopology.Subfactor.FreeComposition.IsFussCatalanImage
