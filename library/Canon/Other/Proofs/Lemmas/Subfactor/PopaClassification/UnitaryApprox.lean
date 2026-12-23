import Canon.Other.Proofs.Lemmas.Subfactor.PopaClassification.Gluing
import Canon.Other.Proofs.Lemmas.Subfactor.PopaClassification.Piece

/-!
# Unitaries carrying finite sets into relative commutants

The pieces of a finite set at a positive even level of an amenable tunnel are glued to a unitary
of the next level.

## Main results

* `Canon.Subfactor.PopaClassification.IsAmenableTunnel.exists_unitary_approx`
-/

noncomputable section

universe u

namespace Canon.Subfactor.PopaClassification

open FiniteVonNeumannAlgebra

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M] [IIOneFactor M]

/-- At a positive even level a finite set is carried almost into a relative commutant by a unitary
of the next level. -/
theorem IsAmenableTunnel.exists_unitary_approx {S : ℕ → Subfactor M} {e : ℕ → M} {lam : ℝ}
    (h : IsAmenableTunnel S e lam) {i : ℕ} (hi : Even i) (hi2 : 2 ≤ i) (F : Finset M)
    (hF : ∀ u ∈ F, u ∈ S i) {ε : ℝ} (hε : 0 < ε) :
    ∃ U ∈ S (i + 1), U ∈ unitary M ∧ ∃ n, i + 1 ≤ n ∧
      ∀ x ∈ F, ∃ a ∈ relComm S i n, twoNorm (U * x * star U - a) < ε := by
  classical
  set δ : ℝ := (ε / 8) ^ 2 with hδdef
  have hδ : 0 < δ := by positivity
  set B : ℝ := ∑ x ∈ F, ‖x‖ + 1 with hB
  have hB0 : 0 < B := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ => norm_nonneg _) one_pos
  set η : ℝ := (ε / (8 * B)) ^ 2 with hηdef
  have hη : 0 < η := by positivity
  have hzero : ∀ R : M, IsPiece S i (F.image fun x => R * x * R) δ 0 := fun R => by
    refine ⟨zero_mem (S (i + 1)), i + 1, le_rfl, ?_, ?_, fun x _ => ⟨?_, 0, zero_mem _, ?_⟩⟩ <;>
      simp [twoNorm, zero_mem, IsStarProjection.zero]
  obtain ⟨r, V, R, hV, hR, horth, hVQ, hlow, hhigh⟩ := exists_exhaustion
    (S (i + 1)).toStarSubalgebra (fun R v => IsPiece S i (F.image fun x => R * x * R) δ v)
    (fun R v hv => ⟨hv.1, by obtain ⟨-, n, -, -, hp, -⟩ := hv; exact hp⟩) hzero
    (exists_projection_tendsto (S (i + 1))) (fun R hR hRp hR0 => by
    obtain ⟨v, hv, hvR, hv0⟩ := h.exists_piece hi hi2 (F.image fun x => R * x * R)
      (Finset.forall_mem_image.2 fun x hx =>
        mul_mem (mul_mem (h.antitone i hR) (hF x hx)) (h.antitone i hR)) R hR hRp hR0
      (Finset.forall_mem_image.2 fun x _ => by
        simp [← mul_assoc, hRp.isIdempotentElem.eq, mul_assoc (R * x)]) (δ := δ / 8) (by positivity)
    obtain ⟨hvS, n, hn, hvP, hvproj, hvF⟩ := hv
    exact ⟨v, hv0, hvR, exists_radius_isPiece hvS hn hvP hvproj hRp hvR hv0 hδ hvF⟩)
    (half_pos hη)
  choose hVS m hm hVP hVproj hVF using hV
  choose! a ha hclose using fun k x hx =>
    (hVF k (R k * x * R k) (Finset.mem_image_of_mem _ hx)).2
  set n := i + 1 + ∑ k, m k with hn
  have hmn : ∀ k, m k ≤ n := fun k =>
    (Finset.single_le_sum (fun j _ => Nat.zero_le (m j)) (Finset.mem_univ k)).trans
      (Nat.le_add_left _ _)
  set ρ : ℝ := η / 2 / (r + 1) with hρdef
  obtain ⟨N, hN, w, hw, hw'⟩ := h.packing i hi hi2 n (Nat.le_add_right _ _) r
    (fun k => V k * star (V k))
    (fun k => ⟨relComm_le_relComm h.antitone le_rfl (hmn k) (hVP k),
        hVproj k⟩) hhigh ρ (by positivity)
  set W := ∑ k, w k * V k with hW
  have hWS : W ∈ S (i + 1) := sum_mem fun k _ =>
    mul_mem (mem_relComm_iff.1 (hw k).1).1 (hVS k)
  have hest : ∀ x ∈ F, ∀ k,
      twoNorm ((R k - star (V k) * V k) * x * (star (V k) * V k)) ^ 2 ≤
          δ * (tr (V k * star (V k))).re ∧
        twoNorm (star (V k) * V k * x * (R k - star (V k) * V k)) ^ 2 ≤
          δ * (tr (V k * star (V k))).re ∧
        twoNorm (V k * x * star (V k) - a k x) ^ 2 ≤ δ * (tr (V k * star (V k))).re :=
    fun x hx k => by
      have hRV : R k * star (V k) = star (V k) := by
        simpa [(hR k).2.1.isSelfAdjoint.star_eq] using congrArg star (hR k).2.2
      obtain ⟨hl, hr⟩ := twoNorm_corner_le (hR k).2.2
        (isStarProjection_star_mul_self (hVproj k)) hRV x
      refine ⟨(pow_le_pow_left₀ (Real.sqrt_nonneg _) hl 2).trans
          (hVF k _ (Finset.mem_image_of_mem _ hx)).1,
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) hr 2).trans
          (hVF k _ (Finset.mem_image_of_mem _ hx)).1, ?_⟩
      have := hclose k x hx
      rwa [show V k * (R k * x * R k) * star (V k) = V k * R k * x * (R k * star (V k)) by
        noncomm_ring, (hR k).2.2, hRV] at this
  have hpack : ∀ k, IsStarProjection (star (w k) * w k) ∧
      V k * star (V k) * (star (w k) * w k) = star (w k) * w k :=
    fun k => ⟨(hw k).2.1, (hw k).2.2.1⟩
  obtain ⟨hWp, hWtr⟩ := isStarProjection_gluing horth hpack hw'
  obtain ⟨U, hU, hUu, -, hUW⟩ := exists_unitary_extends (S (i + 1)) hWS hWp
  have hgap : twoNorm (U - W) ≤ ε / (8 * B) := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [hUW, hWtr, Complex.re_sum, ← hηdef]
    have h1 : ∀ k ∈ Finset.univ, (tr (V k * star (V k))).re ≤
        (tr (star (w k) * w k)).re + ρ := fun k _ => by linarith [(hw k).2.2.2]
    have h2 := Finset.sum_le_sum h1
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at h2
    have h3 : (r : ℝ) * ρ ≤ η / 2 := by
      rw [hρdef, mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  refine ⟨U, hU, hUu, N, (Nat.le_add_right _ _).trans hN, fun x hx =>
    ⟨∑ k, w k * a k x * star (w k), sum_mem fun k _ => ?_, ?_⟩⟩
  · have hwi : w k ∈ relComm S i N :=
      relComm_le_relComm h.antitone (Nat.le_succ i) le_rfl (hw k).1
    exact mul_mem (mul_mem hwi
        (relComm_le_relComm h.antitone le_rfl ((hmn k).trans hN) (ha k x hx)))
      (star_mem hwi)
  · have hWx := twoNorm_conj_le hδ.le horth hVproj (Q := fun k => R k - star (V k) * V k)
      (fun k => by
        rw [star_sub, (hR k).2.1.isSelfAdjoint.star_eq,
            (IsSelfAdjoint.star_mul_self (V k)).star_eq])
      hVQ hhigh hpack hw' (a := fun k => a k x) (hest x hx)
    have hxB : ‖x‖ ≤ B :=
      (Finset.single_le_sum (fun y _ => norm_nonneg y) hx).trans (le_add_of_nonneg_right
          zero_le_one)
    have hnW : ‖W‖ ≤ 1 :=
      norm_le_one_of_isStarProjection_star_mul_self (isStarProjection_star_mul_self hWp)
    have hnU : ‖star U‖ ≤ 1 := by
      rw [norm_star]
      refine norm_le_one_of_isStarProjection_star_mul_self ?_
      rw [Unitary.star_mul_self_of_mem hUu]
      exact IsStarProjection.one M
    rw [← norm_toL2] at hgap hWx ⊢
    rw [Real.sqrt_sq (by positivity)] at hWx
    rw [show U * x * star U - ∑ k, w k * a k x * star (w k) =
      (U - W) * (x * star U) + W * x * star (U - W) +
        (W * x * star W - ∑ k, w k * a k x * star (w k)) by
      rw [star_sub]; noncomm_ring, map_add, map_add]
    have hB1 : B * (ε / (8 * B)) = ε / 8 := by field_simp
    have h1 : ‖toL2 ((U - W) * (x * star U))‖ ≤ ε / 8 := by
      refine (norm_toL2_mul_le' _ _).trans ?_
      calc ‖toL2 (U - W)‖ * ‖x * star U‖ ≤ ε / (8 * B) * (B * 1) := by
            gcongr
            exact (norm_mul_le _ _).trans (by gcongr)
        _ = ε / 8 := by rw [mul_one, mul_comm, hB1]
    have h2 : ‖toL2 (W * x * star (U - W))‖ ≤ ε / 8 := by
      refine (norm_toL2_mul_le _ _).trans ?_
      calc ‖W * x‖ * ‖toL2 (star (U - W))‖ ≤ 1 * B * (ε / (8 * B)) := by
            rw [norm_toL2_star]
            gcongr
            exact (norm_mul_le _ _).trans (by gcongr)
        _ = ε / 8 := by rw [one_mul, hB1]
    refine lt_of_le_of_lt ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add h1 h2)) hWx)) ?_
    linarith

end Canon.Subfactor.PopaClassification

end
