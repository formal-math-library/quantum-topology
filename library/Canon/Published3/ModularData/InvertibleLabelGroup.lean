import Canon.Published3.ModularData.InvertibleLabel
import Mathlib.Algebra.Group.MinimalAxioms

/-!
# The group of invertible labels and its characters

The invertible labels of modular data form a finite abelian group, in which the product of two
labels is their product in the fusion ring. A label `i` gives a character of this group: it sends
an invertible label `g` to the charge `S̃_{gi} / (d_g d_i)`.

## Main definitions

* `Published3.ModularData.InvertibleLabel`: the group of the invertible labels of modular data.
* `Published3.ModularData.monodromyCharacter`: the character of this group given by a label.
-/

open Matrix

namespace Published3.ModularData

universe w

variable {L : Type w} [Fintype L] [DecidableEq L] {Λ : LabelSet L}

section Character

variable (F : ModularFusionRule Λ) {g h : L}

/-- The value at the label `i` of the character of the fusion ring given by the label `a`. -/
noncomputable def fusionCharacter (a i : L) : ℂ :=
  F.sTilde i a / F.sTilde Λ.unit a

theorem sTilde_unit_left_ne_zero (a : L) : F.sTilde Λ.unit a ≠ 0 := by
  rw [← F.isSymm.apply]
  exact F.sTilde_ne_zero a

theorem sTilde_eq_mul_fusionCharacter (i a : L) :
    F.sTilde i a = F.sTilde Λ.unit a * fusionCharacter F a i :=
  (mul_div_cancel₀ _ (sTilde_unit_left_ne_zero F a)).symm

theorem fusionCharacter_unit (a : L) : fusionCharacter F a Λ.unit = 1 :=
  div_self (sTilde_unit_left_ne_zero F a)

/-- The character of a dual label is the conjugate. -/
theorem fusionCharacter_dual (a i : L) :
    fusionCharacter F a (Λ.dual i) = star (fusionCharacter F a i) := by
  have h : star (F.sTilde Λ.unit a) = F.sTilde Λ.unit a := by
    rw [← F.isSymm.apply, ← F.sTilde_dual, Λ.dual_unit]
  rw [fusionCharacter, fusionCharacter, star_div₀, h, ← F.isSymm.apply, F.sTilde_dual,
    F.isSymm.apply]

theorem sum_N_mul_sTilde (i j a : L) :
    ∑ k, (F.N i j k : ℂ) * F.sTilde k a = F.sTilde j a * fusionCharacter F a i := by
  have h := congrFun (congrFun (F.verlinde i) j) a
  rwa [mul_diagonal, mul_apply] at h

/-- A vector that is orthogonal to all columns of the `S`-matrix is zero. -/
theorem eq_zero_of_vecMul_sTilde {v : L → ℂ} (hv : v ᵥ* F.sTilde = 0) : v = 0 := by
  have h := mem_unitaryGroup_iff.1 F.unitary
  rw [← vecMul_one v, ← h, ← vecMul_vecMul, vecMul_smul, hv, smul_zero, zero_vecMul]

/-- Two labels with the same row of the `S`-matrix are equal. -/
theorem eq_of_sTilde_eq (hgh : ∀ a, F.sTilde g a = F.sTilde h a) : g = h := by
  have h1 := eq_zero_of_vecMul_sTilde F (v := Pi.single g 1 - Pi.single h 1) (by
    rw [sub_vecMul, single_one_vecMul, single_one_vecMul]
    exact sub_eq_zero.2 (funext hgh))
  by_contra hne
  have h2 := congrFun h1 g
  simp [Pi.single_eq_of_ne hne] at h2

/-- A label is invertible if and only if all characters have absolute value `1` on it. -/
theorem isInvertibleLabel_iff : IsInvertibleLabel Λ F.N g ↔
    ∀ a, fusionCharacter F a g * star (fusionCharacter F a g) = 1 := by
  have hsum : ∀ a, ∑ k, (F.N g (Λ.dual g) k : ℂ) * F.sTilde k a =
      F.sTilde Λ.unit a * (fusionCharacter F a g * star (fusionCharacter F a g)) := fun a => by
    rw [sum_N_mul_sTilde, sTilde_eq_mul_fusionCharacter, fusionCharacter_dual]
    ring
  constructor
  · intro hg a
    have h1 := hsum a
    rw [Finset.sum_eq_single Λ.unit (fun k _ hk => by rw [hg.2 k hk, Rat.cast_zero, zero_mul])
      (fun hn => absurd (Finset.mem_univ _) hn), hg.1, Rat.cast_one, one_mul] at h1
    exact (mul_eq_left₀ (sTilde_unit_left_ne_zero F a)).1 h1.symm
  · intro hg
    have h1 := eq_zero_of_vecMul_sTilde F
      (v := (fun k => (F.N g (Λ.dual g) k : ℂ)) - Pi.single Λ.unit 1) (by
        rw [sub_vecMul, single_one_vecMul]
        refine sub_eq_zero.2 (funext fun a => ?_)
        exact (hsum a).trans (by rw [hg a, mul_one]; rfl))
    rw [sub_eq_zero] at h1
    refine ⟨?_, fun k hk => ?_⟩
    · have h2 := congrFun h1 Λ.unit
      rw [Pi.single_eq_same] at h2
      exact_mod_cast h2
    · have h2 := congrFun h1 k
      rw [Pi.single_eq_of_ne hk] at h2
      exact_mod_cast h2

/-- The fusion matrix of an invertible label is unitary. -/
theorem map_N_mem_unitaryGroup (hg : IsInvertibleLabel Λ F.N g) :
    (F.N g).map ((↑) : ℚ → ℂ) ∈ unitaryGroup L ℂ := by
  have hD : diagonal (fun a => fusionCharacter F a g) ∈ unitaryGroup L ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose,
      diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext ((isInvertibleLabel_iff F).1 hg))
  have h1 : (F.N g).map ((↑) : ℚ → ℂ) *
      ((Real.sqrt (∑ i, F.sTilde i Λ.unit ^ 2).re : ℂ)⁻¹ • F.sTilde) =
      ((Real.sqrt (∑ i, F.sTilde i Λ.unit ^ 2).re : ℂ)⁻¹ • F.sTilde) *
        diagonal fun a => fusionCharacter F a g := by
    rw [Matrix.mul_smul, F.verlinde, Matrix.smul_mul]
    rfl
  have h2 := congrArg (· * star ((Real.sqrt (∑ i, F.sTilde i Λ.unit ^ 2).re : ℂ)⁻¹ • F.sTilde)) h1
  simp only [Matrix.mul_assoc, mem_unitaryGroup_iff.1 F.unitary, Matrix.mul_one] at h2
  rw [h2]
  exact mul_mem F.unitary (mul_mem hD (Unitary.star_mem F.unitary))

end Character

variable (M : ModularSymbol Λ)

/-- The product of an invertible label and any label is a single label. -/
theorem exists_N_eq_ite {g : L} (hg : IsInvertibleLabel Λ M.N g) (h : L) :
    ∃ k, ∀ l, M.N g h l = if l = k then 1 else 0 := by
  choose n hn using M.N_nat g h
  have h1 := congrFun (congrFun (mem_unitaryGroup_iff.1
    (map_N_mem_unitaryGroup M.toModularFusionRule hg)) h) h
  have h2 : ∑ l, n l * n l = 1 := by
    rw [mul_apply, one_apply_eq] at h1
    have h3 : ∀ l, ((M.N g).map ((↑) : ℚ → ℂ)) h l * star ((M.N g).map ((↑) : ℚ → ℂ)) l h =
        ((n l * n l : ℕ) : ℂ) := fun l => by
      rw [star_apply, map_apply, hn l]
      simp
    rw [Finset.sum_congr rfl fun l _ => h3 l] at h1
    exact_mod_cast h1
  obtain ⟨k, hk⟩ : ∃ k, n k ≠ 0 := by
    by_contra hall
    push Not at hall
    simp [hall] at h2
  have h4 := Finset.add_sum_erase Finset.univ (fun l => n l * n l) (Finset.mem_univ k)
  have h5 : 0 < n k * n k := Nat.mul_pos (Nat.pos_of_ne_zero hk) (Nat.pos_of_ne_zero hk)
  have h6 : n k * n k = 1 := by omega
  have h7 : ∑ l ∈ Finset.univ.erase k, n l * n l = 0 := by omega
  refine ⟨k, fun l => ?_⟩
  rw [hn l]
  split_ifs with hl
  · rw [hl, Nat.eq_one_of_mul_eq_one_left h6, Nat.cast_one]
  · have h8 := Finset.sum_eq_zero_iff.1 h7 l (Finset.mem_erase.2 ⟨hl, Finset.mem_univ l⟩)
    rw [mul_self_eq_zero.1 h8, Nat.cast_zero]

/-- The product `g ⊗ h` of an invertible label `g` and a label `h`, which is a single label. -/
noncomputable def invertibleProduct {g : L} (hg : IsInvertibleLabel Λ M.N g) (h : L) : L :=
  (exists_N_eq_ite M hg h).choose

theorem N_eq_ite {g : L} (hg : IsInvertibleLabel Λ M.N g) (h l : L) :
    M.N g h l = if l = invertibleProduct M hg h then 1 else 0 :=
  (exists_N_eq_ite M hg h).choose_spec l

theorem fusionCharacter_invertibleProduct {g : L} (hg : IsInvertibleLabel Λ M.N g) (h a : L) :
    fusionCharacter M.toModularFusionRule a (invertibleProduct M hg h) =
      fusionCharacter M.toModularFusionRule a g * fusionCharacter M.toModularFusionRule a h := by
  have h1 := sum_N_mul_sTilde M.toModularFusionRule g h a
  rw [Finset.sum_eq_single (invertibleProduct M hg h)
    (fun l _ hl => by rw [N_eq_ite M hg, if_neg hl, Rat.cast_zero, zero_mul])
    (fun hn => absurd (Finset.mem_univ _) hn), N_eq_ite M hg, if_pos rfl, Rat.cast_one,
    one_mul] at h1
  rw [fusionCharacter, h1, mul_div_right_comm, mul_comm]
  rfl

/-- The group of the **invertible labels** of modular data: the labels whose product with the dual
label is the unit label. The product of `g` and `h` in the group is the label `g ⊗ h`.

See more: gelaki-nikshych-nilpotent-fusion-categories p.16 -/
def InvertibleLabel : Type w :=
  {g : L // IsInvertibleLabel Λ M.N g}

namespace InvertibleLabel

variable {M}

theorem ext_fusionCharacter {g h : InvertibleLabel M}
    (hgh : ∀ a, fusionCharacter M.toModularFusionRule a g.1 =
      fusionCharacter M.toModularFusionRule a h.1) : g = h :=
  Subtype.ext (eq_of_sTilde_eq M.toModularFusionRule fun a => by
    rw [sTilde_eq_mul_fusionCharacter, hgh, ← sTilde_eq_mul_fusionCharacter])

/-- The product of two invertible labels is their product in the fusion ring. -/
noncomputable instance : Mul (InvertibleLabel M) :=
  ⟨fun g h => ⟨invertibleProduct M g.2 h.1, (isInvertibleLabel_iff _).2 fun a => by
    have hg := (isInvertibleLabel_iff _).1 g.2 a
    have hh := (isInvertibleLabel_iff _).1 h.2 a
    rw [fusionCharacter_invertibleProduct, star_mul']
    linear_combination hg * fusionCharacter M.toModularFusionRule a h.1 *
      star (fusionCharacter M.toModularFusionRule a h.1) + hh⟩⟩

/-- The identity of the group is the unit label. -/
instance : One (InvertibleLabel M) :=
  ⟨⟨Λ.unit, (isInvertibleLabel_iff _).2 fun a => by
    rw [fusionCharacter_unit, star_one, one_mul]⟩⟩

/-- The inverse of an invertible label is its dual. -/
instance : Inv (InvertibleLabel M) :=
  ⟨fun g => ⟨Λ.dual g.1, (isInvertibleLabel_iff _).2 fun a => by
    rw [fusionCharacter_dual, star_star, mul_comm]
    exact (isInvertibleLabel_iff _).1 g.2 a⟩⟩

theorem fusionCharacter_mul (g h : InvertibleLabel M) (a : L) :
    fusionCharacter M.toModularFusionRule a (g * h).1 =
      fusionCharacter M.toModularFusionRule a g.1 * fusionCharacter M.toModularFusionRule a h.1 :=
  fusionCharacter_invertibleProduct M g.2 h.1 a

theorem fusionCharacter_one (a : L) :
    fusionCharacter M.toModularFusionRule a (1 : InvertibleLabel M).1 = 1 :=
  fusionCharacter_unit _ a

/-- The invertible labels form an abelian group. -/
noncomputable instance : CommGroup (InvertibleLabel M) where
  __ := Group.ofLeftAxioms (G := InvertibleLabel M)
    (fun g h k => ext_fusionCharacter fun a => by simp only [fusionCharacter_mul, mul_assoc])
    (fun g => ext_fusionCharacter fun a => by
      rw [fusionCharacter_mul, fusionCharacter_one, one_mul])
    (fun g => ext_fusionCharacter fun a => by
      rw [fusionCharacter_mul, fusionCharacter_one, mul_comm]
      refine (congrArg (_ * ·) (fusionCharacter_dual _ a g.1)).trans ?_
      exact (isInvertibleLabel_iff _).1 g.2 a)
  mul_comm g h := ext_fusionCharacter fun a => by
    rw [fusionCharacter_mul, fusionCharacter_mul, mul_comm]

end InvertibleLabel

theorem monodromyCharge_eq (F : ModularFusionRule Λ) (g i : L) :
    monodromyCharge F g i = fusionCharacter F i g / fusionCharacter F Λ.unit g := by
  have h : F.quantumDim i = F.sTilde Λ.unit i := (F.isSymm.apply _ _).symm
  rw [monodromyCharge, fusionCharacter, fusionCharacter, F.sTilde_unit_unit, div_one, h,
    div_div, mul_comm]
  rfl

/-- The character of the group of invertible labels given by the label `i`: the homomorphism to
`ℂˣ` that sends `g` to the charge `S̃_{gi} / (d_g d_i)` of `i` with respect to `g`.

See more: gelaki-nikshych-nilpotent-fusion-categories p.17 -/
noncomputable def monodromyCharacter (i : L) : InvertibleLabel M →* ℂˣ :=
  MonoidHom.toHomUnits
    { toFun := fun g => monodromyCharge M.toModularFusionRule g.1 i
      map_one' := by
        rw [monodromyCharge_eq, InvertibleLabel.fusionCharacter_one,
          InvertibleLabel.fusionCharacter_one, div_one]
      map_mul' := fun g h => by
        rw [monodromyCharge_eq, monodromyCharge_eq, monodromyCharge_eq,
          InvertibleLabel.fusionCharacter_mul, InvertibleLabel.fusionCharacter_mul,
          mul_div_mul_comm] }

end Published3.ModularData
