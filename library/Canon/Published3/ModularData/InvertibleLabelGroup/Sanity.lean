import Canon.Published3.ModularData.InvertibleLabelGroup
import Canon.Lemmas.Links3.ModularData.CyclicThree
import Canon.Lemmas.Links3.ModularData.Fibonacci
import Canon.Lemmas.Links3.ModularData.Semion
import Canon.Models.ToricCodeDatum

/-!
# Tests of the group of invertible labels

The group law is the product in the fusion ring; the groups of the toric code and of the Fibonacci
category; the characters of the group; and the criterion of Gelaki and Nikshych for a label to be
invertible.
-/

namespace Published3.ModularData.InvertibleLabelGroupSanity

open Matrix

variable {L : Type*} [Fintype L] [DecidableEq L] {Λ : LabelSet L} {M : ModularSymbol Λ}

/-! ### The group law -/

/-- The product in the group is the product in the fusion ring. -/
theorem N_eq_ite_mul (g h : InvertibleLabel M) (l : L) :
    M.N g.1 h.1 l = if l = (g * h).1 then 1 else 0 :=
  N_eq_ite M g.2 h.1 l

/-- The identity is the unit label. -/
theorem one_val : (1 : InvertibleLabel M).1 = Λ.unit :=
  rfl

/-- The inverse is the dual label. -/
theorem inv_val (g : InvertibleLabel M) : (g⁻¹).1 = Λ.dual g.1 :=
  rfl

/-- A label underlies an element of the group if and only if it is invertible. -/
theorem exists_val_eq_iff (g : L) :
    (∃ x : InvertibleLabel M, x.1 = g) ↔ IsInvertibleLabel Λ M.N g :=
  ⟨fun ⟨x, hx⟩ => hx ▸ x.2, fun h => ⟨⟨g, h⟩, rfl⟩⟩

/-- All labels of the toric code are invertible. -/
theorem isInvertibleLabel_toricCode (g : Fin 4) :
    IsInvertibleLabel ToricCodeDatum.toricLabels ToricCodeDatum.toricSymbol.N g := by
  change IsInvertibleLabel ToricCodeDatum.toricLabels
    (fun i j k => if k = ToricCodeDatum.fAdd i j then (1 : ℚ) else 0) g
  unfold IsInvertibleLabel
  revert g
  decide

/-- The group of the toric code is `ℤ/2 × ℤ/2`: it has four elements, and every element is its own
inverse. -/
theorem toricCode_card_and_mul_self :
    Nat.card (InvertibleLabel ToricCodeDatum.toricSymbol) = 4 ∧
      ∀ g : InvertibleLabel ToricCodeDatum.toricSymbol, g * g = 1 := by
  constructor
  · rw [InvertibleLabel, Nat.card_congr (Equiv.subtypeUnivEquiv isInvertibleLabel_toricCode),
      Nat.card_eq_fintype_card, Fintype.card_fin]
  · intro g
    exact mul_eq_one_iff_eq_inv.2 (Subtype.ext rfl)

/-- The Fibonacci category has no invertible label but the unit. -/
theorem subsingleton_fibonacci : Subsingleton (InvertibleLabel Fibonacci.symbol) := by
  have h : ∀ g : InvertibleLabel Fibonacci.symbol, g.1 = 0 := fun g => by
    have h1 := g.2.2 1 (by decide)
    have h2 : g.1 = 0 ∨ g.1 = 1 := by omega
    refine h2.resolve_right fun h3 => ?_
    rw [h3] at h1
    simp [Fibonacci.symbol, Fibonacci.rule, Fibonacci.labels, FusionRules.fibonacci] at h1
  exact ⟨fun g g' => Subtype.ext ((h g).trans (h g').symm)⟩

/-- The semion category has two labels, the unit and the semion, and both are invertible. -/
theorem card_semion : Nat.card (InvertibleLabel Semion.symbol) = 2 := by
  have h (g : Fin 2) : IsInvertibleLabel Semion.labels Semion.symbol.N g := by
    change IsInvertibleLabel Semion.labels (fun i j k => if k = i + j then (1 : ℚ) else 0) g
    unfold IsInvertibleLabel
    revert g
    decide
  exact (Nat.card_congr (Equiv.subtypeUnivEquiv h)).trans (Nat.card_fin 2)

/-- With the fusion rules of the cyclic group of order `3` all three labels are invertible. -/
theorem card_cyclicThree : Nat.card (InvertibleLabel CyclicThree.symbol) = 3 := by
  have h (g : Fin 3) : IsInvertibleLabel CyclicThree.labels CyclicThree.symbol.N g := by
    change IsInvertibleLabel CyclicThree.labels (fun i j k => if k = i + j then (1 : ℚ) else 0) g
    unfold IsInvertibleLabel
    revert g
    decide
  exact (Nat.card_congr (Equiv.subtypeUnivEquiv h)).trans (Nat.card_fin 3)

/-! ### Characters -/

/-- The values of the character of a label are its charges. -/
theorem monodromyCharacter_val (i : L) (g : InvertibleLabel M) :
    (monodromyCharacter M i g : ℂ) = monodromyCharge M.toModularFusionRule g.1 i :=
  rfl

/-- The charge with respect to the product of two invertible labels is the product of the
charges. -/
theorem monodromyCharge_mul (i : L) (g h : InvertibleLabel M) :
    monodromyCharge M.toModularFusionRule (g * h).1 i =
      monodromyCharge M.toModularFusionRule g.1 i *
        monodromyCharge M.toModularFusionRule h.1 i :=
  congrArg Units.val ((monodromyCharacter M i).map_mul g h)

/-- The character of the semion is `-1` at the semion. -/
theorem monodromyCharacter_semion (g : InvertibleLabel Semion.symbol) (hg : g.1 = 1) :
    (monodromyCharacter Semion.symbol 1 g : ℂ) = -1 := by
  change monodromyCharge Semion.rule g.1 1 = -1
  rw [hg]
  simp [monodromyCharge, ModularFusionRule.quantumDim, Semion.rule, Semion.sSem, Semion.labels]

/-- With the fusion rules of the cyclic group of order `3`, the character of the label `1` takes
the value `ω = exp (2 π i / 3)` at the label `1`. -/
theorem monodromyCharacter_cyclicThree (g : InvertibleLabel CyclicThree.symbol) (hg : g.1 = 1) :
    (monodromyCharacter CyclicThree.symbol 1 g : ℂ) = CyclicThree.omega := by
  change monodromyCharge CyclicThree.rule g.1 1 = _
  rw [hg]
  simp [monodromyCharge, ModularFusionRule.quantumDim, CyclicThree.rule, CyclicThree.sCyc,
    CyclicThree.labels]

/-- All three labels of these modular data are invertible. -/
theorem isInvertibleLabel_cyclicThree (g : Fin 3) :
    IsInvertibleLabel CyclicThree.labels CyclicThree.symbol.N g := by
  change IsInvertibleLabel CyclicThree.labels (fun i j k => if k = i + j then (1 : ℚ) else 0) g
  unfold IsInvertibleLabel
  revert g
  decide

/-- Every character of the group of invertible labels is the character of a label. -/
theorem monodromyCharacter_surjective : Function.Surjective (monodromyCharacter M) := by
  intro χ
  by_contra! hχ
  have : Finite (InvertibleLabel M) := Subtype.finite
  have := Fintype.ofFinite (InvertibleLabel M)
  let c (g : InvertibleLabel M) : ℂ := (χ⁻¹ g : ℂˣ) * (M.quantumDim g.1)⁻¹
  have h1 : (fun l => ∑ g : InvertibleLabel M, if g.1 = l then c g else 0) = 0 := by
    refine eq_zero_of_vecMul_sTilde M.toModularFusionRule (funext fun i => ?_)
    have h2 : ∑ g : InvertibleLabel M, ((χ⁻¹ * monodromyCharacter M i) g : ℂ) = 0 :=
      sum_hom_units_eq_zero ((Units.coeHom ℂ).comp (χ⁻¹ * monodromyCharacter M i)) fun h =>
        hχ i (inv_mul_eq_one.1 (MonoidHom.ext fun g => Units.ext (DFunLike.congr_fun h g))).symm
    have h3 (g : InvertibleLabel M) :
        c g * M.sTilde g.1 i = M.quantumDim i * ((χ⁻¹ * monodromyCharacter M i) g : ℂ) := by
      have hg : M.quantumDim g.1 ≠ 0 := M.sTilde_ne_zero g.1
      have hi : M.quantumDim i ≠ 0 := M.sTilde_ne_zero i
      rw [MonoidHom.mul_apply, Units.val_mul, monodromyCharacter_val, monodromyCharge]
      simp only [c]
      field_simp
    rw [vecMul, dotProduct]
    simp only [Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, h3]
    rw [← Finset.mul_sum, h2, mul_zero]
    rfl
  have h2 : ∑ g : InvertibleLabel M, (if g.1 = Λ.unit then c g else 0) = c 1 :=
    (Finset.sum_eq_single (1 : InvertibleLabel M)
      (fun g _ hg => if_neg fun h => hg (Subtype.ext h))
      fun h => absurd (Finset.mem_univ _) h).trans (if_pos rfl)
  exact mul_ne_zero (Units.ne_zero _) (inv_ne_zero (M.sTilde_ne_zero _))
    (h2.symm.trans (congrFun h1 Λ.unit))

/-- The semion is invertible. -/
theorem isInvertibleLabel_semion : IsInvertibleLabel Semion.labels Semion.symbol.N 1 := by
  change IsInvertibleLabel Semion.labels (fun i j k => if k = i + j then (1 : ℚ) else 0) 1
  unfold IsInvertibleLabel
  decide

/-- A label is invertible if and only if all its charges have absolute value `1`. -/
theorem isInvertibleLabel_iff_norm (F : ModularFusionRule Λ) (g : L) :
    IsInvertibleLabel Λ F.N g ↔ ∀ i, ‖monodromyCharge F g i‖ = 1 := by
  have hnorm : ∀ z : ℂ, z * star z = 1 ↔ ‖z‖ = 1 := fun z => by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_one,
      Complex.ofReal_inj, pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero]
  rw [isInvertibleLabel_iff]
  simp only [hnorm, monodromyCharge_eq, norm_div]
  constructor
  · intro h i
    rw [h, h, div_one]
  · intro h
    set c : ℂ := (Real.sqrt (∑ i, F.sTilde i Λ.unit ^ 2).re : ℂ)⁻¹
    have hrow : ∀ b, ∑ a, (c * F.sTilde b a) * star (c * F.sTilde b a) = 1 := fun b => by
      have h1 := congrFun (congrFun (mem_unitaryGroup_iff.1 F.unitary) b) b
      rwa [mul_apply, one_apply_eq] at h1
    have hval : ∀ a, fusionCharacter F a g * star (fusionCharacter F a g) =
        fusionCharacter F Λ.unit g * star (fusionCharacter F Λ.unit g) := fun a => by
      have h0 : ‖fusionCharacter F Λ.unit g‖ ≠ 0 := fun h0 => by
        have h1 := h a
        rw [h0, div_zero] at h1
        exact zero_ne_one h1
      have h1 := (div_eq_one_iff_eq h0).1 (h a)
      simp only [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, h1]
    have h1 : fusionCharacter F Λ.unit g * star (fusionCharacter F Λ.unit g) = 1 := by
      rw [← hrow g, ← mul_one (fusionCharacter F Λ.unit g * _), ← hrow Λ.unit, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← hval a, sTilde_eq_mul_fusionCharacter F g a]
      simp only [star_mul']
      ring
    exact fun a => (hnorm _).1 ((hval a).trans h1)

end Published3.ModularData.InvertibleLabelGroupSanity
