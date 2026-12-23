/-
The Turaev–Viro invariants at all odd levels of two complements of zero simplicial volume.
-/
import Canon.Lemmas.TuraevViro.FoldedTetrahedron.SixJ
import Canon.TuraevViro.InvariantOdd.Sanity
import Canon.TuraevViro.Models.HopfLinkComplement
import Canon.TuraevViro.Models.UnknotComplement

/-!
# The complements of the unknot and of the Hopf link at every odd level

On both ideal triangulations one tetrahedron is folded along an edge.  Summing over the colour of
that edge is the orthogonality of the symbols, which leaves only the colour `0` on the eleven-fold
edge.  So the state sum of the unknot complement, a solid torus, is `1` and that of the Hopf link
complement, a thickened torus, is the number `(r - 1)/2` of the colours.

## Main results

* `TuraevViro.unknotComplement.invariantOdd_eq`: `TV_r = TV_3` for every odd `r ≥ 3`.
* `TuraevViro.hopfLinkComplement.invariantOdd_eq`: `TV_r = TV_3 (r - 1)/2` for every odd `r ≥ 3`.
-/

open QuantumGroup Finset

noncomputable section

namespace TuraevViro

/-- The range of the colour of a folded edge: `(a, a, 2t)` is admissible exactly for
`t ≤ min a (r - 2 - a)`. -/
theorem admissible_self_self_two_mul_iff (r a t : ℕ) :
    Admissible r a a (2 * t) ↔ t ≤ a ∧ a + t + 2 ≤ r := by
  unfold Admissible
  refine ⟨fun h => by omega, fun h => ⟨by omega, by omega, by omega, by omega, by omega, by omega,
    ⟨a + t, by ring⟩, by omega⟩⟩

/-- The triangle coefficient of `(0, c, c)` is `[c + 1]^(-1/2)`, in each order. -/
theorem triangleCoefficient_zero_self_self {r d : ℕ} (hr : Odd r) (hd : d + d + 2 ≤ r) :
    let P := (balancedInt (turaevViroRoot r) ((d : ℤ) + d + 1))⁻¹ ^ (1 / 2 : ℂ)
    let Δ := fun a b e : ℕ =>
      triangleCoefficient (turaevViroRoot r) ((a : ℚ) / 2) ((b : ℚ) / 2) ((e : ℚ) / 2)
    Δ 0 (d + d) (d + d) = P ∧ Δ (d + d) 0 (d + d) = P ∧ Δ (d + d) (d + d) 0 = P := by
  intro P Δ
  have h : Δ 0 (d + d) (d + d) = P := by
    have hf := balancedFactorial_turaevViroRoot_ne_zero hr (n := d + d) (by omega)
    simp only [Δ, P, triangleCoefficient_turaevViroRoot]
    rw [show (0 + (d + d) - (d + d)) / 2 = 0 by omega,
      show (d + d + (d + d) - 0) / 2 = d + d by omega,
      show (0 + (d + d) + (d + d)) / 2 + 1 = d + d + 1 by omega,
      FoldedTetrahedron.balancedFactorial_succ, balancedFactorial_zero]
    congr 1
    push_cast
    field_simp
  refine ⟨h, (triangleCoefficient_turaevViroRoot_comm r _ _ _).trans h, ?_⟩
  exact (triangleCoefficient_turaevViroRoot_rotate r _ _ _).trans
    ((triangleCoefficient_turaevViroRoot_rotate r _ _ _).trans h)

/-- The two symbols of an edge of colour `c` between two ends with colours `0` multiply with the
weight of that edge to `1`. -/
theorem balancedInt_mul_sixJ_zero_mul {r c : ℕ} (hr : Odd r) (hr3 : 3 ≤ r) (hc : Even c)
    (hc2 : c + 2 ≤ r) :
    balancedInt (turaevViroRoot r) ((c : ℤ) + 1) *
        (turaevViroSixJSymbol r 0 0 0 c c c * turaevViroSixJSymbol r 0 c c c 0 0) = 1 := by
  obtain ⟨d, rfl⟩ := hc
  obtain ⟨e1, -, e3⟩ := triangleCoefficient_zero_self_self hr hc2
  have hΔ₀ := triangleCoefficient_turaevViroRoot_zero r
  set B := balancedInt (turaevViroRoot r) ((d : ℤ) + d + 1) with hB
  set P := B⁻¹ ^ (1 / 2 : ℂ)
  have hζ := turaevViroZeta_ne_zero hr3
  have hf := balancedFactorial_turaevViroRoot_ne_zero hr (n := d + d) (by omega)
  have hb : B ≠ 0 := by
    have := balancedInt_turaevViroRoot_ne_zero hr (n := d + d + 1) (by omega) (by omega)
    push_cast at this
    exact this
  have hdd : (d + d + (d + d)) / 2 = d + d := by omega
  set F : ℕ → ℂ := fun n => (turaevViroZeta r : ℂ) ^ n * balancedFactorial (turaevViroRoot r) n
    with hF
  have hsum : racahSum F 0 0 0 (d + d) (d + d) (d + d) = turaevViroZeta r * B ∧
      racahSum F 0 (d + d) (d + d) (d + d) 0 0 = turaevViroZeta r * B := by
    constructor <;>
      (simp [racahSum, racahFaceSum, racahQuadSum, Fin.prod_univ_four, Fin.prod_univ_three, hdd, hF,
        FoldedTetrahedron.balancedFactorial_succ, balancedFactorial_zero, hB,
        (Even.add_self d).neg_one_pow, pow_succ]
       field_simp)
  have hI : Complex.I ^ (0 + 0 + 0 + (d + d) + (d + d) + (d + d)) *
      Complex.I ^ (0 + (d + d) + (d + d) + (d + d) + 0 + 0) = 1 := by
    rw [← pow_add, show 0 + 0 + 0 + (d + d) + (d + d) + (d + d) +
      (0 + (d + d) + (d + d) + (d + d) + 0 + 0) = 4 * (3 * d) by ring, pow_mul, Complex.I_pow_four,
      one_pow]
  have hP : P ^ 2 = B⁻¹ := by
    simp only [P, one_div]
    exact Complex.cpow_nat_inv_pow B⁻¹ two_ne_zero
  simp only [Nat.cast_zero, zero_div] at e1 e3 hΔ₀
  simp only [turaevViroSixJSymbol, ← hF, hsum, Nat.cast_zero, zero_div, hΔ₀, e1, e3]
  rw [show (((d + d : ℕ) : ℤ) + 1) = (d : ℤ) + d + 1 by push_cast; ring, ← hB]
  calc _ = B ^ 3 * (P ^ 2) ^ 3 * (Complex.I ^ (0 + 0 + 0 + (d + d) + (d + d) + (d + d)) *
        Complex.I ^ (0 + (d + d) + (d + d) + (d + d) + 0 + 0)) := by
        field_simp
    _ = 1 := by rw [hI, hP, mul_one, inv_pow, mul_inv_cancel₀ (pow_ne_zero 3 hb)]

namespace unknotComplement

/-- **The solid torus.** On the ideal triangulation of the complement of the unknot
`TV_r = TV_3` for every odd `r ≥ 3`: the state sum is `1`. -/
theorem invariantOdd_eq {r : ℕ} (hr : Odd r) (hr3 : 3 ≤ r) :
    unknotComplement.invariantOdd r = unknotComplement.invariantOdd 3 := by
  classical
  rw [InvariantOddSanity.invariantOdd_three, GluedTetrahedra.invariantOdd, card_vertex, mul_zero,
    pow_zero, mul_one]
  conv_rhs => rw [← mul_one ((2 : ℂ) ^ _)]
  congr 1
  rw [sum_filter, sum_admissibleColourings]
  set g : ℕ → ℕ → ℂ := fun a b => balancedInt (turaevViroRoot r) ((a : ℤ) + 1) *
    turaevViroSixJSymbol r a a a a a a *
      (balancedInt (turaevViroRoot r) ((b : ℤ) + 1) * turaevViroSixJSymbol r a a a b a a) with hg
  have hterm : ∀ a b : ℕ, Even a → Even b →
      ((∏ e : unknotComplement.Edge, (-1 : ℂ) ^ colouring a b e *
          QuantumGroup.qInt (turaevViroRoot r) (colouring a b e + 1)) *
        ∏ t : unknotComplement.Tet, turaevViroSixJSymbol r
          (unknotComplement.colour (colouring a b) t 0 1 (by decide))
          (unknotComplement.colour (colouring a b) t 0 2 (by decide))
          (unknotComplement.colour (colouring a b) t 1 2 (by decide))
          (unknotComplement.colour (colouring a b) t 2 3 (by decide))
          (unknotComplement.colour (colouring a b) t 1 3 (by decide))
          (unknotComplement.colour (colouring a b) t 0 3 (by decide))) = g a b := by
    intro a b ha hb
    have c23 : unknotComplement.colour (colouring a b) false 2 3 (by decide) = b := rfl
    have c01 : unknotComplement.colour (colouring a b) false 0 1 (by decide) = a := rfl
    have c02 : unknotComplement.colour (colouring a b) false 0 2 (by decide) = a := rfl
    have c12 : unknotComplement.colour (colouring a b) false 1 2 (by decide) = a := rfl
    have c13 : unknotComplement.colour (colouring a b) false 1 3 (by decide) = a := rfl
    have c03 : unknotComplement.colour (colouring a b) false 0 3 (by decide) = a := rfl
    have ct : ∀ (i j : Fin 4) (h : i ≠ j),
        unknotComplement.colour (colouring a b) true i j h = a := fun _ _ _ => rfl
    simp only [prod_edge, prod_tet, colouring_symm_false, colouring_symm_true, c23, c01, c02, c12,
      c13, c03, ct, ha.neg_one_pow, hb.neg_one_pow, one_mul, ← balancedInt_eq_qInt, hg]
    ring
  calc _ = ∑ a ∈ range (r - 1), ∑ b ∈ range (r - 1),
        if (Admissible r a a b ∧ Admissible r a a a) ∧ Even a ∧ Even b then g a b else 0 := by
        refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
        by_cases h : Even a ∧ Even b
        · simp only [forall_even_colouring, h, and_true, if_true, hterm a b h.1 h.2]
        · simp [forall_even_colouring, h]
    _ = ∑ a ∈ range (r - 1), if a = 0 then 1 else 0 := by
        refine sum_congr rfl fun a _ => ?_
        by_cases h : Admissible r a a a ∧ Even a
        · obtain ⟨hadm, s, rfl⟩ := h
          have hA : s + s + 2 ≤ r ∧ 3 * s + 2 ≤ r := by unfold Admissible at hadm; omega
          have ho := FoldedTetrahedron.sum_balancedInt_mul_sixJ (s := s) hr hr3 (c := s + s)
            hA.1 (Even.add_self s) (by omega)
          rw [two_mul] at ho
          calc _ = ∑ t ∈ range (min (s + s) (r - 2 - (s + s)) + 1), g (s + s) (2 * t) := by
                rw [← sum_filter]
                refine sum_nbij' (fun b => b / 2) (fun t => 2 * t) ?_ ?_ ?_ ?_ ?_
                · intro b hb
                  simp only [mem_filter, mem_range] at hb
                  obtain ⟨-, ⟨hab, -⟩, -, t, rfl⟩ := hb
                  rw [← two_mul t, admissible_self_self_two_mul_iff] at hab
                  simp only [mem_range]
                  omega
                · intro t ht
                  simp only [mem_range] at ht
                  simp only [mem_filter, mem_range]
                  refine ⟨by omega, ⟨?_, hadm⟩, Even.add_self s, even_two_mul t⟩
                  rw [admissible_self_self_two_mul_iff]
                  omega
                · intro b hb
                  simp only [mem_filter] at hb
                  obtain ⟨t, rfl⟩ := hb.2.2.2
                  omega
                · intro t _
                  omega
                · intro b hb
                  simp only [mem_filter] at hb
                  obtain ⟨t, rfl⟩ := hb.2.2.2
                  rw [show 2 * ((t + t) / 2) = t + t by omega]
            _ = balancedInt (turaevViroRoot r) (((s + s : ℕ) : ℤ) + 1) *
                turaevViroSixJSymbol r (s + s) (s + s) (s + s) (s + s) (s + s) (s + s) *
                  if s = 0 then balancedInt (turaevViroRoot r) (((s + s : ℕ) : ℤ) + 1) else 0 := by
                rw [← ho, mul_sum]
                refine sum_congr rfl fun t _ => ?_
                simp only [hg]
                push_cast
                ring
            _ = _ := by
                rcases eq_or_ne s 0 with rfl | hs
                · simp [turaevViroSixJSymbol_zero hr3, FoldedTetrahedron.balancedInt_one]
                · simp [hs]
        · rw [if_neg, sum_eq_zero fun b _ => if_neg fun hb => h ⟨hb.1.2, hb.2.1⟩]
          rintro rfl
          exact h ⟨by unfold Admissible; simp; omega, Even.zero⟩
    _ = 1 := by rw [sum_ite_eq' _ 0 (fun _ => (1 : ℂ)), if_pos (mem_range.2 (by omega))]

end unknotComplement

namespace hopfLinkComplement

/-- **The thickened torus.** On the ideal triangulation of the complement of the Hopf link
`TV_r = TV_3 (r - 1)/2` for every odd `r ≥ 3`: one colour is summed freely. -/
theorem invariantOdd_eq {r : ℕ} (hr : Odd r) (hr3 : 3 ≤ r) :
    hopfLinkComplement.invariantOdd r =
      hopfLinkComplement.invariantOdd 3 * (((r - 1) / 2 : ℕ) : ℂ) := by
  classical
  obtain ⟨n, rfl⟩ := hr
  have hodd : Odd (2 * n + 1) := odd_two_mul_add_one n
  rw [InvariantOddSanity.invariantOdd_three, GluedTetrahedra.invariantOdd, card_vertex, mul_zero,
    pow_zero, mul_one]
  congr 1
  set q : ℕ → ℂ := fun a => balancedInt (turaevViroRoot (2 * n + 1)) ((a : ℤ) + 1) with hq
  set σ : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℂ := turaevViroSixJSymbol (2 * n + 1) with hσ
  set g : ℕ × ℕ × ℕ → ℂ := fun p => q p.1 * q p.2.2 *
    (σ p.1 p.1 p.1 p.2.2 p.2.2 p.2.2 * σ p.1 p.2.2 p.2.2 p.2.2 p.1 p.1) *
      (q p.2.1 * σ p.1 p.1 p.1 p.2.1 p.1 p.1) with hg
  set S : Finset (ℕ × ℕ × ℕ) := (range (2 * n) ×ˢ range (2 * n) ×ˢ range (2 * n)).filter
    fun p => (Admissible (2 * n + 1) p.1 p.1 p.2.1 ∧ Admissible (2 * n + 1) p.1 p.1 p.1 ∧
      Admissible (2 * n + 1) p.1 p.2.2 p.2.2) ∧ Even p.1 ∧ Even p.2.1 ∧ Even p.2.2 with hS
  calc _ = ∑ p ∈ S, g p := by
        refine sum_nbij' (fun c => (c (edgeEquiv.symm 0), c (edgeEquiv.symm 1),
          c (edgeEquiv.symm 2))) (fun p => colouring p.1 p.2.1 p.2.2) ?_ ?_ ?_ ?_ ?_
        · intro c hc
          rw [mem_filter, eq_colouring c, colouring_mem_admissibleColourings,
            forall_even_colouring] at hc
          obtain ⟨⟨h1, h2, h3⟩, he⟩ := hc
          simp only [hS, mem_filter, mem_product, mem_range]
          refine ⟨⟨?_, ?_, ?_⟩, ⟨h1, h2, h3⟩, he⟩
          · have := h1.1; omega
          · have := h1.2.2.1; omega
          · have := h3.2.1; omega
        · intro p hp
          simp only [hS, mem_filter] at hp
          rw [mem_filter, colouring_mem_admissibleColourings, forall_even_colouring]
          exact hp.2
        · intro c _
          exact (eq_colouring c).symm
        · intro p _
          simp [colouring_symm_zero, colouring_symm_one, colouring_symm_two]
        · intro c hc
          rw [mem_filter] at hc
          have he := hc.2
          conv_lhs => rw [eq_colouring c]
          set a := c (edgeEquiv.symm 0) with ha
          set b := c (edgeEquiv.symm 1) with hb
          set e := c (edgeEquiv.symm 2) with he'
          have k0 : ∀ (i j : Fin 4) (h : i ≠ j), hopfLinkComplement.colour (colouring a b e)
              (0 : Fin 3) i j h = if ({i, j} : Finset (Fin 4)) = {2, 3} then b else a := by
            intro i j h
            fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | rfl
          have k1 : ∀ (i j : Fin 4) (h : i ≠ j), hopfLinkComplement.colour (colouring a b e)
              (1 : Fin 3) i j h = if i = 3 ∨ j = 3 then e else a := by
            intro i j h
            fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | rfl
          have k2 : ∀ (i j : Fin 4) (h : i ≠ j), hopfLinkComplement.colour (colouring a b e)
              (2 : Fin 3) i j h = if i = 2 ∨ j = 2 then e else a := by
            intro i j h
            fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | rfl
          simp +decide only [prod_edge, prod_tet, colouring_symm_zero, colouring_symm_one,
            colouring_symm_two, k0, k1, k2, ha ▸ (he _).neg_one_pow, hb ▸ (he _).neg_one_pow,
            he' ▸ (he _).neg_one_pow, one_mul, ← balancedInt_eq_qInt, hg, hq, hσ, if_true, if_false]
          ring
    _ = ∑ d ∈ range n, ∑ a ∈ range (2 * n), if a = 0 then (1 : ℂ) else 0 := by
        rw [show ∑ d ∈ range n, ∑ a ∈ range (2 * n), (if a = 0 then (1 : ℂ) else 0) =
          ∑ p ∈ range n ×ˢ range (2 * n), if p.2 = 0 then (1 : ℂ) else 0 by rw [sum_product]]
        rw [← sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ × ℕ => (p.2.2 / 2, p.1))
          (t := range n ×ˢ range (2 * n)) (fun p hp => by
            simp only [hS, mem_filter, mem_product, mem_range] at hp ⊢
            omega)]
        refine sum_congr rfl fun ⟨d, a⟩ hda => ?_
        simp only [mem_product, mem_range] at hda
        by_cases h : Admissible (2 * n + 1) a a a ∧ Admissible (2 * n + 1) a (2 * d) (2 * d) ∧
            Even a
        · obtain ⟨hadm, hadc, s, rfl⟩ := h
          have hA : s + s + 2 ≤ 2 * n + 1 ∧ 3 * s + 2 ≤ 2 * n + 1 := by
            unfold Admissible at hadm; omega
          have ho := FoldedTetrahedron.sum_balancedInt_mul_sixJ (s := s) hodd (by omega)
            (c := s + s) hA.1 (Even.add_self s) (by omega)
          rw [two_mul s] at ho
          calc _ = ∑ t ∈ range (min (s + s) (2 * n + 1 - 2 - (s + s)) + 1),
                g (s + s, 2 * t, 2 * d) := by
                refine sum_nbij' (fun p => p.2.1 / 2) (fun t => (s + s, 2 * t, 2 * d)) ?_ ?_ ?_ ?_ ?_
                · intro p hp
                  simp only [hS, mem_filter, mem_product, mem_range, Prod.mk.injEq] at hp
                  obtain ⟨⟨-, ⟨hab, -⟩, -, ⟨t, ht⟩, -⟩, -, hpa⟩ := hp
                  rw [hpa, ht, ← two_mul t, admissible_self_self_two_mul_iff] at hab
                  simp only [mem_range]
                  omega
                · intro t ht
                  simp only [mem_range] at ht
                  simp only [hS, mem_filter, mem_product, mem_range]
                  refine ⟨⟨⟨by omega, by omega, by omega⟩, ⟨?_, hadm, hadc⟩, Even.add_self s,
                    even_two_mul t, even_two_mul d⟩, Prod.ext (by simp) rfl⟩
                  rw [admissible_self_self_two_mul_iff]
                  omega
                · rintro ⟨p1, p2, p3⟩ hp
                  simp only [hS, mem_filter, Prod.mk.injEq] at hp
                  obtain ⟨⟨-, -, -, ⟨t, rfl⟩, ⟨e, rfl⟩⟩, hpd, rfl⟩ := hp
                  simp only [Prod.mk.injEq]
                  exact ⟨trivial, by omega, by omega⟩
                · intro t _
                  simp
                · rintro ⟨p1, p2, p3⟩ hp
                  simp only [hS, mem_filter, Prod.mk.injEq] at hp
                  obtain ⟨⟨-, -, -, ⟨t, rfl⟩, ⟨e, rfl⟩⟩, hpd, rfl⟩ := hp
                  congr 2
                  simp only [Prod.mk.injEq]
                  omega
            _ = q (s + s) * q (2 * d) * (σ (s + s) (s + s) (s + s) (2 * d) (2 * d) (2 * d) *
                  σ (s + s) (2 * d) (2 * d) (2 * d) (s + s) (s + s)) *
                if s = 0 then q (s + s) else 0 := by
                simp only [hq]
                rw [← ho, mul_sum]
                refine sum_congr rfl fun t _ => ?_
                simp only [hg, hq, hσ]
                push_cast
                ring
            _ = _ := by
                rcases eq_or_ne s 0 with rfl | hs
                · have := balancedInt_mul_sixJ_zero_mul hodd (by omega) (even_two_mul d) (by omega)
                  simpa [hq, hσ, FoldedTetrahedron.balancedInt_one, mul_assoc] using this
                · simp [hs]
        · rw [if_neg, sum_eq_zero]
          · intro p hp
            simp only [hS, mem_filter, Prod.mk.injEq] at hp
            obtain ⟨⟨-, ⟨-, hp2, hp3⟩, hpe, -, e, he⟩, hpd, rfl⟩ := hp
            exact absurd ⟨hp2, (by rw [show 2 * d = p.2.2 by omega]; exact hp3), hpe⟩ h
          · rintro rfl
            exact h ⟨by unfold Admissible; simp; omega,
              by unfold Admissible; simp [two_mul]; omega, Even.zero⟩
    _ = _ := by
        rw [sum_congr rfl fun d hd => by
          rw [sum_ite_eq' _ 0 (fun _ => (1 : ℂ)), if_pos (mem_range.2 (by
            have := mem_range.1 hd
            omega))]]
        simp

end hopfLinkComplement

end TuraevViro

end
