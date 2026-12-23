/-
Kashaev's sum of a word of the knot 7₇ in free residues.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.KashaevSum.TwistShape
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenSeven.Complement

/-!
# Kashaev's sum of a word of `7₇` in free residues

In the sum of the word `σ₁⁻¹ σ₂ σ₁⁻¹ σ₂ σ₃⁻¹ σ₂ σ₃⁻¹` the closing conditions and the ranges of
the crossings force the jumps of the first strand to vanish.  Its two crossings are constants, two
jumps of the second strand vanish and the other residues and jumps are sums of nine free ones,
two of which occur at a single crossing only.

## Main definitions

* `VolumeConjecture.Expansion.SevenSeven.positiveSum`: the sum over the crossing with two free
  residues.

## Main results

* `VolumeConjecture.Expansion.SevenSeven.openSum_word`: the sum of the word.
-/

noncomputable section

open Finset
open Canon (qPochhammer)
open Canon.QuantumDilog (root isPrimitiveRoot_root)

namespace VolumeConjecture.Expansion.SevenSeven

/-- The sum over the residue and one jump of a positive crossing with the other jump `D`. -/
def positiveSum (N D : ℕ) : ℂ :=
  ∑ C ∈ range N, ∑ B ∈ range N, kashaevWeight N true C B D

/-- The residues and jumps that the closed word forces, in integers. -/
theorem forced_jumps {n C₁ B₁ D₁ C₂ B₂ D₂ C₃ B₃ D₃ C₄ B₄ D₄ C₅ B₅ D₅ C₆ B₆ D₆ C₇ B₇ D₇ : ℤ}
    (hn : 0 < n) (hC₁ : 0 ≤ C₁) (hB₁ : 0 ≤ B₁) (hD₁ : 0 ≤ D₁) (hC₂ : 0 ≤ C₂) (hB₂ : 0 ≤ B₂)
    (hD₂ : 0 ≤ D₂) (hC₃ : 0 ≤ C₃) (hB₃ : 0 ≤ B₃) (hD₃ : 0 ≤ D₃) (hC₄ : 0 ≤ C₄) (hB₄ : 0 ≤ B₄)
    (hD₄ : 0 ≤ D₄) (hC₅ : 0 ≤ C₅) (hB₅ : 0 ≤ B₅) (hD₅ : 0 ≤ D₅) (hC₆ : 0 ≤ C₆) (hB₆ : 0 ≤ B₆)
    (hD₆ : 0 ≤ D₆) (hC₇ : 0 ≤ C₇) (hB₇ : 0 ≤ B₇) (hD₇ : 0 ≤ D₇)
    (h₁ : C₁ + B₁ + D₁ < n) (h₂ : C₂ + B₂ + D₂ < n) (h₃ : C₃ + B₃ + D₃ < n)
    (h₄ : C₄ + B₄ + D₄ < n) (h₅ : C₅ + B₅ + D₅ < n) (h₆ : C₆ + B₆ + D₆ < n)
    (h₇ : C₇ + B₇ + D₇ < n) (e₁ : n ∣ D₅ + D₇ + 1) (e₂ : n ∣ D₆ + C₇ - C₅ - B₅ - D₅)
    (e₃ : n ∣ C₆ + B₅ - C₄ - B₄ - D₄) (e₄ : n ∣ D₂ + 1 + D₄ + D₆ - B₅ - B₇)
    (e₅ : n ∣ C₄ + D₃ - C₂ - B₂ - D₂) (e₆ : n ∣ D₁ + D₃ + 1 - B₂ - B₄ - B₆)
    (e₇ : n ∣ C₃ + B₂ - C₁ - B₁ - D₁) :
    (C₁ = 0 ∧ B₁ = 0 ∧ B₃ = 0 ∧ B₄ = 0 ∧ B₆ = 0) ∧ D₅ + D₇ + 1 = n ∧
      C₇ + D₆ = C₅ + B₅ + D₅ ∧ C₆ + B₅ = C₄ + D₄ ∧ D₂ + 1 + D₄ + D₆ = n + B₅ + B₇ ∧
      C₄ + D₃ = C₂ + B₂ + D₂ ∧ D₁ + D₃ + 1 = n + B₂ ∧ C₇ + B₇ ≤ D₅ := by
  have a₁ : D₅ + D₇ + 1 = n := by
    have := eq_or_of_dvd e₁ hn (by omega) (by omega)
    omega
  have a₂ : C₇ + D₆ = C₅ + B₅ + D₅ := by
    have := eq_or_of_dvd e₂ hn (by omega) (by omega)
    omega
  have a₃ : C₆ + B₅ = C₄ + B₄ + D₄ := by
    have := eq_or_of_dvd e₃ hn (by omega) (by omega)
    omega
  have a₄ : D₂ + 1 + D₄ + D₆ = n + B₅ + B₇ := by
    have := eq_or_of_dvd e₄ hn (by omega) (by omega)
    omega
  have a₅ : C₄ + D₃ = C₂ + B₂ + D₂ := by
    have := eq_or_of_dvd e₅ hn (by omega) (by omega)
    omega
  have a₆ : D₁ + D₃ + 1 = n + B₂ + B₄ + B₆ := by
    have := eq_or_of_dvd e₆ hn (by omega) (by omega)
    omega
  have := eq_or_of_dvd e₇ hn (by omega) (by omega)
  omega

variable {N : ℕ} [NeZero N]

/-- The summand of the sum of the word at the labels of the closed strands and seven pairs of
jumps. -/
def configTerm (b₀ b₁ b₂ : Fin N) (j₁ j₂ j₃ j₄ j₅ j₆ j₇ : Fin N × Fin N) : ℂ :=
  kashaevWeight N false (-b₀ : Fin N) j₁.1 j₁.2 *
    (kashaevWeight N true (b₀ - j₁.2 - b₁ : Fin N) j₂.1 j₂.2 *
    (kashaevWeight N false (j₁.1 - (b₀ - j₁.2 + j₂.1) : Fin N) j₃.1 j₃.2 *
    (kashaevWeight N true (b₀ - j₁.2 + j₂.1 - j₃.2 - (b₁ - j₂.2) : Fin N) j₄.1 j₄.2 *
    (kashaevWeight N false (b₁ - j₂.2 - j₄.2 - b₂ : Fin N) j₅.1 j₅.2 *
    (kashaevWeight N true
      (b₀ - j₁.2 + j₂.1 - j₃.2 + j₄.1 - (b₁ - j₂.2 - j₄.2 + j₅.1) : Fin N) j₆.1 j₆.2 *
    (kashaevWeight N false (b₁ - j₂.2 - j₄.2 + j₅.1 - j₆.2 - (b₂ - j₅.2) : Fin N) j₇.1 j₇.2 *
    if j₁.1 + j₃.1 = 0 ∧ b₀ - j₁.2 + j₂.1 - j₃.2 + j₄.1 + j₆.1 = b₀ + 1 ∧
        b₁ - j₂.2 - j₄.2 + j₅.1 - j₆.2 + j₇.1 = b₁ + 1 ∧ b₂ - j₅.2 - j₇.2 = b₂ + 1
      then 1 else 0))))))

/-- The sum of the word over all labels and jumps. -/
theorem openSum_word_eq_sum :
    openSum (n := 3) N word = ∑ x : (Fin N × Fin N × Fin N) × (Fin N × Fin N) ×
        (Fin N × Fin N) × (Fin N × Fin N) × (Fin N × Fin N) × (Fin N × Fin N) × (Fin N × Fin N) ×
        (Fin N × Fin N),
      configTerm x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1
        x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2 := by
  have e₀ : ∀ (s : Bool) (j : Fin N × Fin N) (w x y z : Fin N),
      nextLabels (m := 4) (0, s) j ![w, x, y, z] = ![w + j.1, x - j.2, y, z] :=
    fun s j w x y z => funext fun i => by fin_cases i <;> simp [nextLabels]
  have e₁ : ∀ (s : Bool) (j : Fin N × Fin N) (w x y z : Fin N),
      nextLabels (m := 4) (1, s) j ![w, x, y, z] = ![w, x + j.1, y - j.2, z] :=
    fun s j w x y z => funext fun i => by fin_cases i <;> simp [nextLabels]
  have e₂ : ∀ (s : Bool) (j : Fin N × Fin N) (w x y z : Fin N),
      nextLabels (m := 4) (2, s) j ![w, x, y, z] = ![w, x, y + j.1, z - j.2] :=
    fun s j w x y z => funext fun i => by fin_cases i <;> simp [nextLabels]
  have hcons : ∀ b : Fin 3 → Fin N, (Fin.cons 0 b : Fin 4 → Fin N) = ![0, b 0, b 1, b 2] :=
    fun b => funext fun i => by fin_cases i <;> rfl
  calc openSum (n := 3) N word
      = ∑ b : Fin 3 → Fin N, ∑ j₁, ∑ j₂, ∑ j₃, ∑ j₄, ∑ j₅, ∑ j₆, ∑ j₇,
          configTerm (b 0) (b 1) (b 2) j₁ j₂ j₃ j₄ j₅ j₆ j₇ := by
        simp only [openSum, word, hcons, jumpSum, letterWeight, e₀, e₁, e₂, mul_sum]
        repeat refine sum_congr rfl fun _ _ => ?_
        simp only [configTerm, Fin.forall_fin_succ, funext_iff, IsEmpty.forall_iff, and_true]
        simp
    _ = _ := by
        simp only [← Fintype.sum_prod_type']
        refine Fintype.sum_equiv ((⟨fun f => (f 0, f 1, f 2), fun t => ![t.1, t.2.1, t.2.2],
          fun f => funext fun i => by fin_cases i <;> rfl, fun t => rfl⟩ :
          (Fin 3 → Fin N) ≃ Fin N × Fin N × Fin N).prodCongr (Equiv.refl _)) _ _ fun x => ?_
        simp only [Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.coe_refl, id_eq]
        rfl

/-- A label as a residue class is its value. -/
theorem finEquiv_eq_natCast (a : Fin N) : ZMod.finEquiv N a = ((a : ℕ) : ZMod N) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  exact (ZMod.natCast_zmod_val (n := n + 1) a).symm

/-- A sum of natural numbers as a label. -/
theorem ofNat_add (a b : ℕ) :
    (Fin.ofNat N (a + b) : Fin N) = Fin.ofNat N a + Fin.ofNat N b := by
  ext
  simp [Fin.val_add, Nat.add_mod]

/-- The range of a configuration of the closed word and the configuration in nine residues. -/
theorem forced_config {b₀ b₁ b₂ : Fin N} {j₁ j₂ j₃ j₄ j₅ j₆ j₇ : Fin N × Fin N}
    (h : configTerm b₀ b₁ b₂ j₁ j₂ j₃ j₄ j₅ j₆ j₇ ≠ 0) :
    ∃ g B C r k c l C' B' : ℕ, B ≤ g ∧ g + C + r < N ∧ k + (C + B + r) < N ∧ c ≤ g ∧ l ≤ r ∧
      C' + B' + c + l ≤ g + C + r ∧ b₀ = 0 ∧ b₁ = -(j₁.2 + Fin.ofNat N C') ∧
      b₂ = b₁ - j₂.2 - j₄.2 - Fin.ofNat N C ∧ j₁.1 = 0 ∧ (j₁.2 : ℕ) = g + C + r - l - C' ∧
      (j₂.1 : ℕ) = B' ∧ (j₂.2 : ℕ) = N - 1 - (g + C + r - c - l) ∧ j₃.1 = 0 ∧
      (j₃.2 : ℕ) = N - 1 - (g + C + r - l - C' - B') ∧ j₄.1 = 0 ∧ (j₄.2 : ℕ) = g - c ∧
      (j₅.1 : ℕ) = B ∧ (j₅.2 : ℕ) = r + k ∧ j₆.1 = 0 ∧ (j₆.2 : ℕ) = C + B + r ∧
      (j₇.1 : ℕ) = l ∧ (j₇.2 : ℕ) = N - 1 - (r + k) := by
  have hrange : ∀ {pos : Bool} {C B D : ℕ}, kashaevWeight N pos C B D ≠ 0 → C + B + D < N :=
    fun hw => by_contra fun h' => hw (kashaevWeight_eq_zero h')
  simp only [configTerm, mul_ne_zero_iff, ne_eq, ite_eq_right_iff, not_forall] at h
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, ⟨t₀, t₁, t₂, t₃⟩, -⟩ := h
  replace h₁ := hrange h₁
  replace h₂ := hrange h₂
  replace h₃ := hrange h₃
  replace h₄ := hrange h₄
  replace h₅ := hrange h₅
  replace h₆ := hrange h₆
  replace h₇ := hrange h₇
  replace t₀ := congrArg (ZMod.finEquiv N) t₀
  replace t₁ := congrArg (ZMod.finEquiv N) t₁
  replace t₂ := congrArg (ZMod.finEquiv N) t₂
  replace t₃ := congrArg (ZMod.finEquiv N) t₃
  simp only [map_add, map_sub, map_one] at t₀ t₁ t₂ t₃
  set C₁ : Fin N := -b₀ with hC₁
  set C₂ : Fin N := b₀ - j₁.2 - b₁ with hC₂
  set C₃ : Fin N := j₁.1 - (b₀ - j₁.2 + j₂.1) with hC₃
  set C₄ : Fin N := b₀ - j₁.2 + j₂.1 - j₃.2 - (b₁ - j₂.2) with hC₄
  set C₅ : Fin N := b₁ - j₂.2 - j₄.2 - b₂ with hC₅
  set C₆ : Fin N := b₀ - j₁.2 + j₂.1 - j₃.2 + j₄.1 - (b₁ - j₂.2 - j₄.2 + j₅.1) with hC₆
  set C₇ : Fin N := b₁ - j₂.2 - j₄.2 + j₅.1 - j₆.2 - (b₂ - j₅.2) with hC₇
  have c₁ := congrArg (ZMod.finEquiv N) hC₁
  have c₂ := congrArg (ZMod.finEquiv N) hC₂
  have c₃ := congrArg (ZMod.finEquiv N) hC₃
  have c₄ := congrArg (ZMod.finEquiv N) hC₄
  have c₅ := congrArg (ZMod.finEquiv N) hC₅
  have c₆ := congrArg (ZMod.finEquiv N) hC₆
  have c₇ := congrArg (ZMod.finEquiv N) hC₇
  simp only [map_add, map_sub, map_neg] at c₁ c₂ c₃ c₄ c₅ c₆ c₇
  have hdvd : ∀ x : ℤ, (x : ZMod N) = 0 → (N : ℤ) ∣ x := fun x hx =>
    (ZMod.intCast_zmod_eq_zero_iff_dvd x N).1 hx
  have hN : (0 : ℤ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  simp only [finEquiv_eq_natCast] at t₀ t₁ t₂ t₃ c₁ c₂ c₃ c₄ c₅ c₆ c₇
  obtain ⟨⟨a₁, a₂, a₃, a₄, a₅⟩, a₆, a₇, a₈, a₉, a₁₀, a₁₁, a₁₂⟩ := forced_jumps (n := (N : ℤ))
    (C₁ := (C₁ : ℕ)) (B₁ := (j₁.1 : ℕ)) (D₁ := (j₁.2 : ℕ))
    (C₂ := (C₂ : ℕ)) (B₂ := (j₂.1 : ℕ)) (D₂ := (j₂.2 : ℕ))
    (C₃ := (C₃ : ℕ)) (B₃ := (j₃.1 : ℕ)) (D₃ := (j₃.2 : ℕ))
    (C₄ := (C₄ : ℕ)) (B₄ := (j₄.1 : ℕ)) (D₄ := (j₄.2 : ℕ))
    (C₅ := (C₅ : ℕ)) (B₅ := (j₅.1 : ℕ)) (D₅ := (j₅.2 : ℕ))
    (C₆ := (C₆ : ℕ)) (B₆ := (j₆.1 : ℕ)) (D₆ := (j₆.2 : ℕ))
    (C₇ := (C₇ : ℕ)) (B₇ := (j₇.1 : ℕ)) (D₇ := (j₇.2 : ℕ)) hN
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
    (hdvd _ (by push_cast; linear_combination -t₃))
    (hdvd _ (by push_cast; linear_combination c₇ - c₅))
    (hdvd _ (by push_cast; linear_combination c₆ - c₄))
    (hdvd _ (by push_cast; linear_combination -t₂))
    (hdvd _ (by push_cast; linear_combination c₄ - c₂))
    (hdvd _ (by push_cast; linear_combination -t₁))
    (hdvd _ (by push_cast; linear_combination c₃ - c₁))
  have hid : ∀ a : Fin N, (Fin.ofNat N (a : ℕ) : Fin N) = a := fun a =>
    Fin.ext (Nat.mod_eq_of_lt a.isLt)
  simp only [Fin.val_zero] at *
  have hb₀ : b₀ = 0 := neg_eq_zero.1 (show C₁ = 0 from Fin.ext (by rw [Fin.val_zero]; omega))
  have hzero : ∀ a : Fin N, ((a : ℕ) : ℤ) = 0 → a = 0 := fun a ha =>
    Fin.ext (by rw [Fin.val_zero]; omega)
  refine ⟨(C₄ : ℕ) + j₄.2, j₅.1, C₅, (j₅.2 : ℕ) - C₇, C₇, C₄, j₇.1, C₂, j₂.1,
    by omega, by omega, by omega, by omega, by omega, by omega, hb₀, ?_, ?_, hzero _ a₂,
    by omega, rfl, by omega, hzero _ a₃, by omega, hzero _ a₄, by omega, rfl, by omega,
    hzero _ a₅, by omega, rfl, by omega⟩
  · rw [hid, hC₂, hb₀]
    abel
  · rw [hid, hC₅]
    abel

/-- The configuration of nine residues `(g, B, C, r, k, c, l, C', B')`. -/
def config (N : ℕ) [NeZero N] (g B C r k c l C' B' : ℕ) :
    (Fin N × Fin N × Fin N) × (Fin N × Fin N) × (Fin N × Fin N) × (Fin N × Fin N) ×
      (Fin N × Fin N) × (Fin N × Fin N) × (Fin N × Fin N) × (Fin N × Fin N) :=
  let D₁ : Fin N := Fin.ofNat N (g + C + r - l - C')
  let D₂ : Fin N := Fin.ofNat N (N - 1 - (g + C + r - c - l))
  let D₄ : Fin N := Fin.ofNat N (g - c)
  let b₁ : Fin N := -(D₁ + Fin.ofNat N C')
  ((0, b₁, b₁ - D₂ - D₄ - Fin.ofNat N C), (0, D₁), (Fin.ofNat N B', D₂),
    (0, Fin.ofNat N (N - 1 - (g + C + r - l - C' - B'))), (0, D₄),
    (Fin.ofNat N B, Fin.ofNat N (r + k)), (0, Fin.ofNat N (C + B + r)),
    (Fin.ofNat N l, Fin.ofNat N (N - 1 - (r + k))))

/-- Distinct nine residues in the range give distinct configurations. -/
theorem config_injective {g B C r k c l C' B' g₂ B₂ C₂ r₂ k₂ c₂ l₂ C₂' B₂' : ℕ}
    (hB : B ≤ g) (hgC : g + C + r < N) (hk : k + (C + B + r) < N) (hc : c ≤ g)
    (hX : C' + B' + c + l ≤ g + C + r) (hB₂ : B₂ ≤ g₂) (hgC₂ : g₂ + C₂ + r₂ < N)
    (hk₂ : k₂ + (C₂ + B₂ + r₂) < N) (hc₂ : c₂ ≤ g₂) (hl₂ : l₂ ≤ r₂)
    (hX₂ : C₂' + B₂' + c₂ + l₂ ≤ g₂ + C₂ + r₂)
    (he : config N g B C r k c l C' B' = config N g₂ B₂ C₂ r₂ k₂ c₂ l₂ C₂' B₂') :
    g = g₂ ∧ B = B₂ ∧ C = C₂ ∧ r = r₂ ∧ k = k₂ ∧ c = c₂ ∧ l = l₂ ∧ C' = C₂' ∧ B' = B₂' := by
  simp only [config, Prod.mk.injEq, true_and] at he
  obtain ⟨⟨eb₁, eb₂⟩, eD₁, ⟨eB', eD₂⟩, eD₃, eD₄, ⟨eB, eD₅⟩, eD₆, el, eD₇⟩ := he
  rw [eD₁, neg_inj, add_right_inj] at eb₁
  rw [eD₁, eb₁, eD₂, eD₄, sub_right_inj] at eb₂
  simp only [Fin.ext_iff, Fin.val_ofNat] at eb₁ eb₂ eD₁ eB' eD₂ eD₃ eD₄ eB eD₅ eD₆ el eD₇
  simp (disch := omega) only [Nat.mod_eq_of_lt] at eb₁ eb₂ eD₁ eB' eD₂ eD₃ eD₄ eB eD₅ eD₆ el eD₇
  omega

/-- A configuration with a nonzero summand is one of nine residues in the range. -/
theorem exists_config {b₀ b₁ b₂ : Fin N} {j₁ j₂ j₃ j₄ j₅ j₆ j₇ : Fin N × Fin N}
    (h : configTerm b₀ b₁ b₂ j₁ j₂ j₃ j₄ j₅ j₆ j₇ ≠ 0) :
    ∃ g B C r k c l C' B' : ℕ, B ≤ g ∧ g + C + r < N ∧ k + (C + B + r) < N ∧ c ≤ g ∧ l ≤ r ∧
      C' + B' + c + l ≤ g + C + r ∧
      config N g B C r k c l C' B' = ((b₀, b₁, b₂), j₁, j₂, j₃, j₄, j₅, j₆, j₇) := by
  obtain ⟨g, B, C, r, k, c, l, C', B', hB, hgC, hk, hc, hl, hX, e₀, e₁, e₂, q₁, q₂, q₃, q₄,
    q₅, q₆, q₇, q₈, q₉, q₁₀, q₁₁, q₁₂, q₁₃, q₁₄⟩ := forced_config h
  have hid : ∀ (a : Fin N) (n : ℕ), (a : ℕ) = n → (Fin.ofNat N n : Fin N) = a := fun a n e =>
    e ▸ Fin.ext (Nat.mod_eq_of_lt a.isLt)
  refine ⟨g, B, C, r, k, c, l, C', B', hB, hgC, hk, hc, hl, hX, ?_⟩
  subst e₀ e₂
  subst e₁
  simp only [config, hid _ _ q₂, hid _ _ q₃, hid _ _ q₄, hid _ _ q₆, hid _ _ q₈, hid _ _ q₉,
    hid _ _ q₁₀, hid _ _ q₁₂, hid _ _ q₁₃, hid _ _ q₁₄]
  obtain ⟨j₁a, j₁b⟩ := j₁
  obtain ⟨j₃a, j₃b⟩ := j₃
  obtain ⟨j₄a, j₄b⟩ := j₄
  obtain ⟨j₆a, j₆b⟩ := j₆
  simp only at q₁ q₅ q₇ q₁₁
  rw [q₁, q₅, q₇, q₁₁]

/-- The summand at a configuration of nine residues. -/
theorem configTerm_config {g B C r k c l C' B' : ℕ} (hB : B ≤ g) (hgC : g + C + r < N)
    (hk : k + (C + B + r) < N) (hc : c ≤ g) (hl : l ≤ r)
    (hX : C' + B' + c + l ≤ g + C + r) :
    let x := config N g B C r k c l C' B'
    configTerm x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1
        x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2 =
      (root N)⁻¹ * (root N)⁻¹ * (kashaevWeight N true c 0 (g - c) *
        (kashaevWeight N false C B (r + k) *
          (kashaevWeight N true (g - B) 0 (g + C + r - (g - B)) *
            (kashaevWeight N false k l (N - 1 - (r + k)) *
              kashaevWeight N true C' B' (N - 1 - (g + C + r - c - l)))))) := by
  set F : ℕ → Fin N := fun n => Fin.ofNat N n with hF
  have hv : ∀ n, n < N → ((F n : Fin N) : ℕ) = n := fun n hn => Nat.mod_eq_of_lt hn
  have hadd : ∀ a b, F (a + b) = F a + F b := ofNat_add
  have h0 : F 0 = 0 := Fin.ext (by simp [hF])
  have hFN : F N = 0 := Fin.ext (by simp [hF])
  set D₁ := g + C + r - l - C' with hD₁
  set D₂ := N - 1 - (g + C + r - c - l) with hD₂
  set D₃ := N - 1 - (g + C + r - l - C' - B') with hD₃
  set D₇ := N - 1 - (r + k) with hD₇
  have h1 : F 1 = 1 := Fin.ext (by simp [hF])
  have k₁ : F C' + F B' + F D₂ = F c + F D₃ := by
    rw [← hadd, ← hadd, ← hadd]; congr 1; omega
  have k₂ : F D₁ + F D₃ + F 1 = F B' := by
    rw [← hadd, ← hadd, show D₁ + D₃ + 1 = N + B' by omega, hadd, hFN, zero_add]
  have k₃ : F c + F (g - c) = F g := by rw [← hadd]; congr 1; omega
  have k₄ : F (g - B) + F B = F g := by rw [← hadd]; congr 1; omega
  have k₅ : F k + F (C + B + r) = F C + F B + F (r + k) := by
    rw [← hadd, ← hadd, ← hadd]; congr 1; omega
  have k₆ : F D₂ + F (g - c) + F (C + B + r) + F 1 = F B + F l := by
    rw [← hadd, ← hadd, ← hadd, ← hadd, show D₂ + (g - c) + (C + B + r) + 1 = N + (B + l) by omega,
      hadd, hFN, zero_add]
  have k₇ : F (r + k) + F D₇ + F 1 = 0 := by
    rw [← hadd, ← hadd, show r + k + D₇ + 1 = N by omega, hFN]
  rw [h1] at k₂ k₆ k₇
  simp only [config, configTerm, zero_sub, zero_add, add_zero, neg_zero, Fin.val_zero]
  simp only [show ∀ n, (Fin.ofNat N n : Fin N) = F n from fun n => rfl, ← hD₁, ← hD₂,
    ← hD₇]
  have s₂ : -F D₁ - -(F D₁ + F C') = F C' := by abel
  have s₃ : -(-F D₁ + F B') = F (N - 1 - D₃) := by
    have : F (N - 1 - D₃) + F B' = F D₁ := by rw [← hadd]; congr 1; omega
    rw [← this]; abel
  have s₄ : -F D₁ + F B' - F D₃ - (-(F D₁ + F C') - F D₂) = F c := by
    rw [← sub_eq_zero]
    calc _ = F C' + F B' + F D₂ - (F c + F D₃) := by abel
      _ = 0 := sub_eq_zero.2 k₁
  have s₅ : -(F D₁ + F C') - F D₂ - F (g - c) -
      (-(F D₁ + F C') - F D₂ - F (g - c) - F C) = F C := by abel
  have s₆ : -F D₁ + F B' - F D₃ - (-(F D₁ + F C') - F D₂ - F (g - c) + F B) = F (g - B) := by
    rw [← sub_eq_zero]
    calc _ = F C' + F B' + F D₂ - (F c + F D₃) +
          (F c + F (g - c) - (F (g - B) + F B)) := by abel
      _ = 0 := by rw [k₁, k₃, k₄, sub_self, sub_self, add_zero]
  have s₇ : -(F D₁ + F C') - F D₂ - F (g - c) + F B - F (C + B + r) -
      (-(F D₁ + F C') - F D₂ - F (g - c) - F C - F (r + k)) = F k := by
    rw [← sub_eq_zero]
    calc _ = F C + F B + F (r + k) - (F k + F (C + B + r)) := by abel
      _ = 0 := sub_eq_zero.2 k₅.symm
  rw [s₂, s₃, s₄, s₅, s₆, s₇]
  rw [if_pos ?closing]
  · simp (disch := omega) only [hv]
    rw [kashaevWeight_false_zero (by omega), kashaevWeight_false_last (by omega),
      show g + C + r - (g - B) = C + B + r by omega]
    ring
  refine ⟨trivial, ?_, ?_, ?_⟩
  · rw [← sub_eq_zero]
    calc _ = F B' - (F D₁ + F D₃ + 1) := by abel
      _ = 0 := sub_eq_zero.2 k₂.symm
  · rw [← sub_eq_zero]
    calc _ = F B + F l - (F D₂ + F (g - c) + F (C + B + r) + 1) := by abel
      _ = 0 := sub_eq_zero.2 k₆.symm
  · rw [← sub_eq_zero]
    calc _ = 0 - (F (r + k) + F D₇ + 1) := by abel
      _ = 0 := by rw [k₇, sub_zero]

/-- **The sum of the word in free residues.** -/
theorem openSum_word :
    openSum (n := 3) N word = root N ^ (-2 : ℤ) *
      ∑ g ∈ range N, ∑ B ∈ range (g + 1), ∑ C ∈ range N, ∑ r ∈ range (N - g - C),
        ∑ k ∈ range (N - (C + B + r)), ∑ c ∈ range (g + 1), ∑ l ∈ range (r + 1),
          kashaevWeight N true c 0 (g - c) *
            (kashaevWeight N false C B (r + k) *
              (kashaevWeight N true (g - B) 0 (g + C + r - (g - B)) *
                (kashaevWeight N false k l (N - 1 - (r + k)) *
                  positiveSum N (N - 1 - (g + C + r - c - l))))) := by
  have hinner : ∀ X < N, positiveSum N (N - 1 - X) =
      ∑ C' ∈ range (X + 1), ∑ B' ∈ range (X + 1 - C'), kashaevWeight N true C' B' (N - 1 - X) := by
    intro X hX
    rw [positiveSum, ← sum_subset (range_mono (show X + 1 ≤ N by omega)) fun C' _ hC' =>
      sum_eq_zero fun B' _ => kashaevWeight_eq_zero (by simp at hC'; omega)]
    refine sum_congr rfl fun C' hC' => (sum_subset (range_mono (by omega)) fun B' _ hB' =>
      kashaevWeight_eq_zero ?_).symm
    simp at hC' hB'
    omega
  rw [openSum_word_eq_sum, show root N ^ (-2 : ℤ) = (root N)⁻¹ * (root N)⁻¹ by
    rw [zpow_neg, zpow_ofNat, sq, mul_inv]]
  simp only [mul_sum]
  symm
  trans ∑ g ∈ range N, ∑ B ∈ range (g + 1), ∑ C ∈ range N, ∑ r ∈ range (N - g - C),
      ∑ k ∈ range (N - (C + B + r)), ∑ c ∈ range (g + 1), ∑ l ∈ range (r + 1),
      ∑ C' ∈ range (g + C + r - c - l + 1), ∑ B' ∈ range (g + C + r - c - l + 1 - C'),
        (root N)⁻¹ * (root N)⁻¹ * (kashaevWeight N true c 0 (g - c) *
          (kashaevWeight N false C B (r + k) *
            (kashaevWeight N true (g - B) 0 (g + C + r - (g - B)) *
              (kashaevWeight N false k l (N - 1 - (r + k)) *
                kashaevWeight N true C' B' (N - 1 - (g + C + r - c - l))))))
  · refine sum_congr rfl fun g hg => sum_congr rfl fun B _ => sum_congr rfl fun C _ =>
      sum_congr rfl fun r hr => sum_congr rfl fun k _ => sum_congr rfl fun c hc =>
      sum_congr rfl fun l hl => ?_
    rw [mem_range] at hg hr hl hc
    simp only [hinner _ (show g + C + r - c - l < N by omega), mul_sum]
  simp only [sum_sigma']
  refine Finset.sum_of_injOn (fun p => config N p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1
    p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2) ?_
    (fun p _ => mem_univ _) (fun x _ hx => ?_) fun p hp => ?_
  · rintro ⟨g, B, C, r, k, c, l, C', B'⟩ hp ⟨g₂, B₂, C₂, r₂, k₂, c₂, l₂, C₂', B₂'⟩ hp₂ he
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_range] at hp hp₂
    dsimp only at he
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := config_injective (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) he
    rfl
  · obtain ⟨⟨b₀, b₁, b₂⟩, j₁, j₂, j₃, j₄, j₅, j₆, j₇⟩ := x
    by_contra hne
    obtain ⟨g, B, C, r, k, c, l, C', B', hB, hgC, hk, hc, hl, hX, he⟩ := exists_config hne
    refine hx ⟨⟨g, B, C, r, k, c, l, C', B'⟩, ?_, he⟩
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_range]
    omega
  · simp only [mem_sigma, mem_range] at hp
    exact (configTerm_config (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).symm

end VolumeConjecture.Expansion.SevenSeven

end
