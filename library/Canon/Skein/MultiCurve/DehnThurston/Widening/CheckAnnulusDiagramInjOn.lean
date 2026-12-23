import Canon.Skein.MultiCurve.DehnThurston
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

namespace DehnThurston.AnnulusDiagramSanity

open Set Real

/-- The map `(n, t) ↦ T(n, t)` is injective on the pairs with `n > 0` or `t ≥ 0`. For `n > 0` the
ends on `S¹ × {-1}` fix `n`, and the turning of the arcs fixes `t` (not only `t` modulo `n`); for
`n = 0` the loops avoid the heights `±1`, so they are never confused with arcs, and their number
is `t`. Off this set `T(0, t) = ∅` for every `t ≤ 0`.
Catalogue: qt-def-dehn-thurston-coordinates-2. -/
theorem annulusDiagram_injOn :
    InjOn (fun p : ℕ × ℤ ↦ annulusDiagram p.1 p.2) {p | 0 < p.1 ∨ 0 ≤ p.2} := by
  have hodd : ∀ a : ℤ, (1 : ℝ) ≠ 2 * a := by
    intro a h
    have : (1 : ℤ) = 2 * a := by exact_mod_cast h
    omega
  have harc : ∀ {n : ℕ} {t : ℤ} {x : Circle × ℝ}, n ≠ 0 → x ∈ annulusDiagram n t →
      ∃ k : ℕ, k < n ∧ x.2 ∈ Icc (-1 : ℝ) 1 ∧
        x.1 = Circle.exp (2 * π * ((k : ℝ) + 1 / 2 + (t : ℝ) * (x.2 + 1) / 2) / n) := by
    intro n t x hn hx
    rw [annulusDiagram, if_neg hn] at hx
    obtain ⟨k, hk⟩ := mem_iUnion.1 hx
    obtain ⟨h, hh, rfl⟩ := hk
    exact ⟨k, k.2, hh, rfl⟩
  have harc' : ∀ {n : ℕ} (t : ℤ) (k : ℕ) {h : ℝ}, k < n → h ∈ Icc (-1 : ℝ) 1 →
      (Circle.exp (2 * π * ((k : ℝ) + 1 / 2 + (t : ℝ) * (h + 1) / 2) / n), h) ∈
        annulusDiagram n t := by
    intro n t k h hk hh
    rw [annulusDiagram, if_neg (by omega)]
    exact mem_iUnion.2 ⟨⟨k, hk⟩, h, hh, rfl⟩
  have hloop : ∀ {t : ℤ} {x : Circle × ℝ}, x ∈ annulusDiagram 0 t →
      ∃ k : ℕ, k < t.toNat ∧ x.2 = -1 + 2 * ((k : ℝ) + 1) / (t.toNat + 1) := by
    intro t x hx
    rw [annulusDiagram, if_pos rfl] at hx
    obtain ⟨k, hk⟩ := mem_iUnion.1 hx
    exact ⟨k, k.2, hk.2⟩
  have hloop' : ∀ (t : ℤ) (k : ℕ) (z : Circle), k < t.toNat →
      (z, -1 + 2 * ((k : ℝ) + 1) / (t.toNat + 1)) ∈ annulusDiagram 0 t := by
    intro t k z hk
    rw [annulusDiagram, if_pos rfl]
    exact mem_iUnion.2 ⟨⟨k, hk⟩, trivial, rfl⟩
  have hgt : ∀ {t : ℤ} {x : Circle × ℝ}, x ∈ annulusDiagram 0 t → -1 < x.2 := by
    intro t x hx
    obtain ⟨k, -, hk⟩ := hloop hx
    rw [hk]
    have : 0 < 2 * ((k : ℝ) + 1) / (t.toNat + 1) := by positivity
    linarith
  have hfoot : ∀ {n : ℕ} (t : ℤ), n ≠ 0 → (Circle.exp (π / n), (-1 : ℝ)) ∈ annulusDiagram n t := by
    intro n t hn
    have h := harc' (n := n) t 0 (h := -1) (Nat.pos_of_ne_zero hn) ⟨le_rfl, by norm_num⟩
    rwa [show 2 * π * (((0 : ℕ) : ℝ) + 1 / 2 + (t : ℝ) * (-1 + 1) / 2) / n = π / n by
      push_cast; ring] at h
  have hdvd : ∀ {n n' : ℕ} {t t' : ℤ}, n ≠ 0 → n' ≠ 0 →
      annulusDiagram n t = annulusDiagram n' t' → n ∣ n' := by
    intro n n' t t' hn hn' he
    have hx := he ▸ hfoot t hn
    obtain ⟨k, -, -, hx1⟩ := harc hn' hx
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hx1
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    have hn'R : (n' : ℝ) ≠ 0 := by exact_mod_cast hn'
    have e : π * n' = π * (n * (2 * k + 1 + 2 * m * n')) := by
      linear_combination (norm := skip) ((n : ℝ) * n') * hm
      field_simp
      ring
    have e' : (n' : ℝ) = n * (2 * k + 1 + 2 * m * n') := mul_left_cancel₀ pi_ne_zero e
    have e'' : (n' : ℤ) = n * (2 * k + 1 + 2 * m * n') := by exact_mod_cast e'
    exact Int.natCast_dvd_natCast.1 ⟨_, e''⟩
  have htw : ∀ {n : ℕ} {t t' : ℤ}, n ≠ 0 → t' < t → annulusDiagram n t ≠ annulusDiagram n t' := by
    intro n t t' hn hlt he
    have hd : (0 : ℝ) < t - t' := by exact_mod_cast sub_pos.2 hlt
    have hd1 : (1 : ℝ) ≤ t - t' := by exact_mod_cast (show (1 : ℤ) ≤ t - t' by omega)
    have hmem : -1 + 1 / ((t : ℝ) - t') ∈ Icc (-1 : ℝ) 1 := by
      have h0 : 0 ≤ 1 / ((t : ℝ) - t') := by positivity
      have h1 : 1 / ((t : ℝ) - t') ≤ 1 := (div_le_one hd).2 hd1
      constructor <;> linarith
    have hx := he ▸ harc' t 0 (Nat.pos_of_ne_zero hn) hmem
    obtain ⟨k, -, -, hx1⟩ := harc hn hx
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hx1
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    have hdR : (t : ℝ) - t' ≠ 0 := hd.ne'
    have e : π * 1 = π * (2 * ((k : ℤ) + m * n : ℤ)) := by
      push_cast at hm ⊢
      linear_combination (norm := skip) (n : ℝ) * hm
      field_simp
      ring
    exact hodd _ (mul_left_cancel₀ pi_ne_zero e)
  have hloopN : ∀ {t t' : ℤ}, annulusDiagram 0 t ⊆ annulusDiagram 0 t' → t.toNat ≤ t'.toNat := by
    intro t t' hs
    rcases Nat.eq_zero_or_pos t.toNat with h0 | hpos
    · rw [h0]
      exact Nat.zero_le _
    obtain ⟨k, -, hx⟩ := hloop (hs (hloop' t 0 1 hpos))
    have hx' : 2 * (((0 : ℕ) : ℝ) + 1) / (t.toNat + 1) = 2 * ((k : ℝ) + 1) / (t'.toNat + 1) := by
      simp only at hx
      linarith
    rw [div_eq_div_iff (by positivity) (by positivity)] at hx'
    have h1 : ((t'.toNat : ℝ) + 1) = (k + 1) * (t.toNat + 1) := by
      push_cast at hx'
      linarith
    have h2 : t'.toNat + 1 = (k + 1) * (t.toNat + 1) := by exact_mod_cast h1
    nlinarith
  rintro ⟨n, t⟩ hp ⟨n', t'⟩ hp' he
  simp only [mem_ofPred_eq] at hp hp'
  simp only at he
  rcases Nat.eq_zero_or_pos n with rfl | hn <;> rcases Nat.eq_zero_or_pos n' with rfl | hn'
  · have ht : 0 ≤ t := hp.resolve_left (lt_irrefl 0)
    have ht' : 0 ≤ t' := hp'.resolve_left (lt_irrefl 0)
    have h : t.toNat = t'.toNat := le_antisymm (hloopN he.subset) (hloopN he.symm.subset)
    refine Prod.ext rfl ?_
    rw [← Int.toNat_of_nonneg ht, ← Int.toNat_of_nonneg ht', h]
  · have hx := he ▸ hfoot t' hn'.ne'
    exact absurd (hgt hx) (lt_irrefl _)
  · have hx := he.symm ▸ hfoot t hn.ne'
    exact absurd (hgt hx) (lt_irrefl _)
  · have hnn : n = n' :=
      Nat.dvd_antisymm (hdvd hn.ne' hn'.ne' he) (hdvd hn'.ne' hn.ne' he.symm)
    subst hnn
    refine Prod.ext rfl ?_
    rcases lt_trichotomy t t' with h | h | h
    · exact absurd he.symm (htw hn.ne' h)
    · exact h
    · exact absurd he (htw hn.ne' h)

end DehnThurston.AnnulusDiagramSanity
