import Canon.Topology.Knot.Kontsevich.QTangle

namespace QTangleAgreement

open Set

/-- The printed `X_n` against `StringConfiguration`. The print (Le–Murakami, *… Vassiliev–Kontsevich
invariant for framed oriented links*, §1, p. 42) takes the set of `n` vertical
lines `x = a₁, …, x = aₙ`, `a₁ < ⋯ < aₙ`, between the horizontal lines `t = b₁` and `t = b₂`,
`b₁ < b₂`, all oriented downwards. The record `C` holds `(aᵢ)`, `b₁`, `b₂` and `C.string`
parametrises the set: it is injective, its image is the set of `(x, t)` with `x = C.pos i` for
some `i` and `C.bottom ≤ t ≤ C.top`, and on each string `t` strictly decreases in the parameter,
from `C.top` at `0` to `C.bottom` at `1` (the downward orientation). -/
theorem stringConfiguration_printed {n : ℕ} (C : StringConfiguration n) :
    Function.Injective C.string ∧
      range C.string = {q : ℝ × ℝ | ∃ i, q.1 = C.pos i ∧ C.bottom ≤ q.2 ∧ q.2 ≤ C.top} ∧
      ∀ i, StrictAnti (fun s : unitInterval => (C.string (i, s)).2) ∧
        (C.string (i, 0)).2 = C.top ∧ (C.string (i, 1)).2 = C.bottom := by
  have hd : 0 < C.top - C.bottom := sub_pos.2 C.bottom_lt_top
  refine ⟨?_, ?_, fun i => ⟨?_, ?_, ?_⟩⟩
  · rintro ⟨i, s⟩ ⟨j, s'⟩ h
    simp only [StringConfiguration.string, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have hs : (s : ℝ) * (C.top - C.bottom) = s' * (C.top - C.bottom) := by linarith
    exact Prod.ext (C.pos_strictMono.injective h1) (Subtype.ext (mul_right_cancel₀ hd.ne' hs))
  · ext q
    simp only [mem_range, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨i, s⟩, rfl⟩
      have h0 : (0 : ℝ) ≤ s := s.2.1
      have h1 : (s : ℝ) ≤ 1 := s.2.2
      refine ⟨i, rfl, ?_, ?_⟩
      · show C.bottom ≤ C.top - (s : ℝ) * (C.top - C.bottom)
        nlinarith
      · show C.top - (s : ℝ) * (C.top - C.bottom) ≤ C.top
        nlinarith
    · rintro ⟨i, h1, h2, h3⟩
      refine ⟨(i, ⟨(C.top - q.2) / (C.top - C.bottom), div_nonneg (by linarith) hd.le,
        (div_le_one hd).2 (by linarith)⟩), ?_⟩
      show (C.pos i, C.top - (C.top - q.2) / (C.top - C.bottom) * (C.top - C.bottom)) = q
      rw [div_mul_cancel₀ _ hd.ne']
      exact Prod.ext h1.symm (by ring)
  · intro a b hab
    have h : (a : ℝ) < b := hab
    show C.top - (b : ℝ) * (C.top - C.bottom) < C.top - (a : ℝ) * (C.top - C.bottom)
    nlinarith
  · show C.top - ((0 : unitInterval) : ℝ) * (C.top - C.bottom) = C.top
    rw [Set.Icc.coe_zero, zero_mul, sub_zero]
  · show C.top - ((1 : unitInterval) : ℝ) * (C.top - C.bottom) = C.bottom
    rw [Set.Icc.coe_one, one_mul, sub_sub_cancel]

/-- The printed strings of `X_n` against `StringConfiguration.string`. The print (Le–Murakami,
*… Vassiliev–Kontsevich invariant for framed oriented links*, §1, p. 42) numbers the
lines `x = aᵢ` from left to right, orients them downwards between `t = b₁` and `t = b₂`, and calls
a component of `X_n` a string. `C.string` parametrises all of `X_n` at once, string `i` on
`{i} × [0, 1]` (the print's string `i + 1`): it is injective; its image is the union over `i` of
the segments `{C.pos i} × [C.bottom, C.top]`, that is the set of `(x, t)` with `x = C.pos i` for
some `i` and `C.bottom ≤ t ≤ C.top`; and on each string `t` strictly decreases in the parameter,
with value `C.top` at `0` and `C.bottom` at `1`. -/
theorem string_printed {n : ℕ} (C : StringConfiguration n) :
    Function.Injective C.string ∧
      range C.string = ⋃ i, {C.pos i} ×ˢ Icc C.bottom C.top ∧
      range C.string = {q : ℝ × ℝ | ∃ i, q.1 = C.pos i ∧ C.bottom ≤ q.2 ∧ q.2 ≤ C.top} ∧
      ∀ i, StrictAnti (fun s : unitInterval => (C.string (i, s)).2) ∧
        (C.string (i, 0)).2 = C.top ∧ (C.string (i, 1)).2 = C.bottom := by
  obtain ⟨hinj, hrange, hanti⟩ := stringConfiguration_printed C
  refine ⟨hinj, ?_, hrange, hanti⟩
  rw [hrange]
  ext q
  simp only [mem_ofPred_eq, mem_iUnion, mem_prod, mem_singleton_iff, mem_Icc]

end QTangleAgreement
