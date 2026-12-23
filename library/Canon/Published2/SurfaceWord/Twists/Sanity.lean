import Canon.Lemmas.Links2.SurfaceWord.BoundaryAut
import Canon.Lemmas.Links2.SurfaceWord.Twists
import Canon.Published2.SurfaceWord.Twists
import Canon.Published3.Surface.LickorishTwists
import Canon.Surface.HumphriesSystem
import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# Tests for the Dehn twists that fix the surface word

The twists in genus two are written out on the generators. Two of Humphries' twists in genus two
satisfy the braid relation when their curves cross and commute when they do not, and the chain
relation of the torus holds: the sixth power of the product of the twists about `a` and `b` is the
twist about the boundary. The exchange of two handles carries the twists of the one to those of the
other, and its square is the twist about the curve round both, up to the twists about the curves
round each. With other names for the generators they are the twists of `Published3.BoundaryAut`.
-/

namespace Published2.SurfaceTwistSanity

open FreeGroup (of map)
open SurfaceWord

section Values

/-- Value. The twist about the curve `c = b₀ a₀⁻¹ b₀⁻¹ a₁` in genus two. -/
theorem twistC_two {c : FreeGroup (Fin 2 ⊕ Fin 2)} (hc : c = b 0 * (a 0)⁻¹ * (b 0)⁻¹ * a 1) :
    (twistC (g := 2) (i := 0) le_rfl).1 (a 0) = a 0 ∧
    (twistC (g := 2) (i := 0) le_rfl).1 (b 0) = c * b 0 ∧
    (twistC (g := 2) (i := 0) le_rfl).1 (a 1) = c * a 1 * c⁻¹ ∧
    (twistC (g := 2) (i := 0) le_rfl).1 (b 1) = b 1 * c⁻¹ := by
  subst hc
  exact ⟨twistC_fst_a (i := (0 : Fin 2)) le_rfl, twistC_fst_b (i := (0 : Fin 2)) le_rfl rfl,
    twistC_snd_a (i := (0 : Fin 2)) le_rfl rfl, twistC_snd_b (i := (0 : Fin 2)) le_rfl rfl⟩

/-- Value. The twist about the curve round the second handle in genus two, with
`r = a₁ b₁ a₁⁻¹ b₁⁻¹`. -/
theorem boundingTwist_two {r : FreeGroup (Fin 2 ⊕ Fin 2)}
    (hr : r = a 1 * b 1 * (a 1)⁻¹ * (b 1)⁻¹) :
    (boundingTwist (show 1 + 1 ≤ 2 from le_rfl)).1 (a 0) = a 0 ∧
    (boundingTwist (show 1 + 1 ≤ 2 from le_rfl)).1 (b 0) = b 0 ∧
    (boundingTwist (show 1 + 1 ≤ 2 from le_rfl)).1 (a 1) = r * a 1 * r⁻¹ ∧
    (boundingTwist (show 1 + 1 ≤ 2 from le_rfl)).1 (b 1) = r * b 1 * r⁻¹ := by
  subst hr
  have h := boundingTwist_of_outside (show 1 + 1 ≤ 2 from le_rfl) (i := 0) (by decide)
  exact ⟨h.1, h.2, boundingTwist_of (show 1 + 1 ≤ 2 from le_rfl) (.inl 0),
    boundingTwist_of (show 1 + 1 ≤ 2 from le_rfl) (.inr 0)⟩

/-- Value. The generators of Humphries in genus two. -/
theorem humphriesTwist_two :
    humphriesTwist 2 0 = twistA 1 ∧ humphriesTwist 2 1 = twistA 0 ∧
    humphriesTwist 2 2 = twist 0 ∧ humphriesTwist 2 3 = twistC (i := 0) le_rfl ∧
    humphriesTwist 2 4 = twist 1 := by
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩ <;> simp [humphriesTwist, Nat.even_iff]

/-- Property. The twists with the labels of Humphries' curves are not trivial, and at other labels
the value is `1`. -/
theorem humphriesTwist_ne_one_iff (g n : ℕ) :
    humphriesTwist g n ≠ 1 ↔ n ∈ Surface.humphriesIndices g := by
  have hA (i : Fin g) : twistA i ≠ 1 := fun h => by
    have h1 := twistA_b i i
    rw [if_pos rfl, h] at h1
    exact FreeGroup.of_ne_one _ (inv_eq_one.1 (mul_eq_left.1 h1.symm))
  have hB (i : Fin g) : twist i ≠ 1 := fun h => by
    have h1 := twist_a i i
    rw [if_pos rfl, h] at h1
    exact FreeGroup.of_ne_one _ (mul_eq_left.1 h1.symm)
  have hC (i : ℕ) (hi : i + 2 ≤ g) : twistC hi ≠ 1 := fun h => by
    have h1 := twistC_fst_b (i := ⟨i, by omega⟩) (j := ⟨i + 1, by omega⟩) hi rfl
    rw [h] at h1
    have h2 : joiningCurve (⟨i, by omega⟩ : Fin g) ⟨i + 1, by omega⟩ = 1 := mul_eq_right.1 h1.symm
    have h3 := congrArg (FreeGroup.lift fun x : Fin g ⊕ Fin g =>
      Multiplicative.ofAdd (if x = .inl ⟨i + 1, by omega⟩ then (1 : ℤ) else 0)) h2
    simp [joiningCurve] at h3
  rcases n with _ | _ | n
  · by_cases h : 2 ≤ g
    · simp [humphriesTwist, Surface.humphriesIndices, h, show 1 < g from h, hA]
    · simp [humphriesTwist, Surface.humphriesIndices, h, show ¬ 1 < g from h]
  · by_cases h : 0 < g
    · simp only [humphriesTwist, h, dif_pos, hA, ne_eq, not_false_eq_true, true_iff,
        Surface.humphriesIndices]
      split_ifs <;> simp <;> omega
    · simp [humphriesTwist, Surface.humphriesIndices, show g = 0 by omega]
  · have hm : n + 1 + 1 ∈ Surface.humphriesIndices g ↔ n + 2 ≤ 2 * g := by
      unfold Surface.humphriesIndices
      split_ifs <;> simp <;> omega
    rw [hm]
    rcases Nat.even_or_odd n with h | h
    · by_cases h' : n / 2 < g
      · simp only [humphriesTwist, h, if_true, h', dif_pos, hB, ne_eq, not_false_eq_true, true_iff]
        obtain ⟨m, rfl⟩ := h
        omega
      · simp only [humphriesTwist, h, if_true, h', dif_neg, not_false_eq_true, ne_eq,
          not_true_eq_false, false_iff]
        omega
    · have h0 : ¬ Even n := Nat.not_even_iff_odd.2 h
      by_cases h' : n / 2 + 2 ≤ g
      · simp only [humphriesTwist, h0, if_false, h', dif_pos, hC, ne_eq, not_false_eq_true,
          true_iff]
        omega
      · simp only [humphriesTwist, h0, if_false, h', dif_neg, not_false_eq_true, ne_eq,
          not_true_eq_false, false_iff]
        obtain ⟨m, rfl⟩ := h
        omega

end Values

section Relations

/-- Property. The chain relation on a torus with one boundary circle. -/
theorem chain_relation :
    (twistA (0 : Fin 1) * twist 0) ^ 6 = boundingTwist (show 0 + 1 ≤ 1 from le_rfl) := by
  let x : FreeGroup (Fin 1 ⊕ Fin 1) := a 0
  let y : FreeGroup (Fin 1 ⊕ Fin 1) := b 0
  have hA : (twistA (0 : Fin 1)).1 x = x ∧ (twistA (0 : Fin 1)).1 y = y * x⁻¹ :=
    ⟨twistA_a 0 0, twistA_b 0 0⟩
  have hB : (twist (0 : Fin 1)).1 x = x * y ∧ (twist (0 : Fin 1)).1 y = y :=
    ⟨twist_a 0 0, twist_b 0 0⟩
  have h3 : ((twistA (0 : Fin 1) * twist 0) ^ 3).1 x = x * y * x⁻¹ * y⁻¹ * x⁻¹ ∧
      ((twistA (0 : Fin 1) * twist 0) ^ 3).1 y = x * y⁻¹ * x⁻¹ := by
    constructor <;> simp [pow_succ, hA, hB, mul_assoc]
  have h6 (z : FreeGroup (Fin 1 ⊕ Fin 1)) : ((twistA (0 : Fin 1) * twist 0) ^ 6).1 z =
      ((twistA (0 : Fin 1) * twist 0) ^ 3).1 (((twistA (0 : Fin 1) * twist 0) ^ 3).1 z) := by
    rw [← MulAut.mul_apply, ← Subgroup.coe_mul, ← pow_add]
  have hd (z : Fin 1 ⊕ Fin 1) : (boundingTwist (show 0 + 1 ≤ 1 from le_rfl)).1 (of z) =
      x * y * x⁻¹ * y⁻¹ * of z * (x * y * x⁻¹ * y⁻¹)⁻¹ := by
    rcases z with i | i
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      exact boundingTwist_of (show 0 + 1 ≤ 1 from le_rfl) (.inl 0)
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      exact boundingTwist_of (show 0 + 1 ≤ 1 from le_rfl) (.inr 0)
  refine stabilizer_ext (fun i => ?_) fun i => ?_
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [h6, hd, h3.1]
    simp only [map_mul, map_inv, h3]
    simp [x, mul_assoc]
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [h6, hd, h3.2]
    simp only [map_mul, map_inv, h3]
    simp [y, mul_assoc]

/-- Property. In genus two the twists about two of Humphries' curves satisfy the braid relation if
the curves cross, and commute if they do not. -/
theorem humphries_relation {i j : ℕ} (hi : i ∈ Surface.humphriesIndices 2)
    (hj : j ∈ Surface.humphriesIndices 2) :
    (Surface.humphriesMeets i j → humphriesTwist 2 i * humphriesTwist 2 j * humphriesTwist 2 i =
      humphriesTwist 2 j * humphriesTwist 2 i * humphriesTwist 2 j) ∧
    (¬ Surface.humphriesMeets i j → humphriesTwist 2 i * humphriesTwist 2 j =
      humphriesTwist 2 j * humphriesTwist 2 i) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := humphriesTwist_two
  obtain ⟨c1, c2, c3, c4⟩ := twistC_two rfl
  simp only [Surface.humphriesIndices, if_true, le_refl, Finset.mem_range] at hi hj
  interval_cases i <;> interval_cases j <;>
    simp only [Surface.humphriesMeets, h0, h1, h2, h3, h4] <;>
    refine ⟨fun h => ?_, fun h => ?_⟩ <;>
    first
    | trivial
    | exact absurd h (by decide)
    | (refine stabilizer_ext ?_ ?_ <;>
       simp [Fin.forall_fin_two, twistA_a, twistA_b, twist_a, twist_b, c1, c2, c3, c4, mul_assoc])

/-- The exchange of the two handles in genus two, with `r = a₀ b₀ a₀⁻¹ b₀⁻¹`. -/
private theorem exchange_two {r : FreeGroup (Fin 2 ⊕ Fin 2)}
    (hr : r = a 0 * b 0 * (a 0)⁻¹ * (b 0)⁻¹) :
    (exchange (0 : Fin 1)).1 (a 0) = r * a 1 * r⁻¹ ∧
    (exchange (0 : Fin 1)).1 (b 0) = r * b 1 * r⁻¹ ∧
    (exchange (0 : Fin 1)).1 (a 1) = a 0 ∧ (exchange (0 : Fin 1)).1 (b 1) = b 0 := by
  subst hr
  exact ⟨exchange_a 0 0, exchange_b 0 0, exchange_a 0 1, exchange_b 0 1⟩

/-- Property. The exchange of two handles carries the twists about the curves of the second handle
to those about the curves of the first. -/
theorem exchange_conj :
    exchange (0 : Fin 1) * twistA 1 = twistA 0 * exchange 0 ∧
    exchange (0 : Fin 1) * twist 1 = twist 0 * exchange 0 := by
  have he := exchange_two rfl
  constructor <;> refine stabilizer_ext ?_ ?_ <;>
    simp [Fin.forall_fin_two, twistA_a, twistA_b, twist_a, twist_b, he, mul_assoc]

/-- Property. The square of the exchange of two handles is the twist about the curve round both of
them, up to the twists about the curves round each. -/
theorem exchange_sq :
    exchange (0 : Fin 1) * exchange 0 *
        (boundingTwist (show 0 + 1 ≤ 2 by decide) * boundingTwist (show 1 + 1 ≤ 2 from le_rfl)) =
      boundingTwist (show 0 + 2 ≤ 2 from le_rfl) := by
  have he := exchange_two rfl
  have h1 := boundingTwist_two rfl
  let r : FreeGroup (Fin 2 ⊕ Fin 2) := a 0 * b 0 * (a 0)⁻¹ * (b 0)⁻¹
  let s : FreeGroup (Fin 2 ⊕ Fin 2) := r * (a 1 * b 1 * (a 1)⁻¹ * (b 1)⁻¹)
  have h0 : (boundingTwist (show 0 + 1 ≤ 2 by decide)).1 (a 0) = r * a 0 * r⁻¹ ∧
      (boundingTwist (show 0 + 1 ≤ 2 by decide)).1 (b 0) = r * b 0 * r⁻¹ :=
    ⟨boundingTwist_of (show 0 + 1 ≤ 2 by decide) (.inl 0),
      boundingTwist_of (show 0 + 1 ≤ 2 by decide) (.inr 0)⟩
  have h0' := boundingTwist_of_outside (show 0 + 1 ≤ 2 by decide) (i := 1) (by decide)
  have h2 : (∀ i, (boundingTwist (show 0 + 2 ≤ 2 from le_rfl)).1 (a i) = s * a i * s⁻¹) ∧
      ∀ i, (boundingTwist (show 0 + 2 ≤ 2 from le_rfl)).1 (b i) = s * b i * s⁻¹ := by
    simp only [Fin.forall_fin_two]
    exact ⟨⟨boundingTwist_of (show 0 + 2 ≤ 2 from le_rfl) (.inl 0),
      boundingTwist_of (show 0 + 2 ≤ 2 from le_rfl) (.inl 1)⟩,
      boundingTwist_of (show 0 + 2 ≤ 2 from le_rfl) (.inr 0),
      boundingTwist_of (show 0 + 2 ≤ 2 from le_rfl) (.inr 1)⟩
  refine stabilizer_ext ?_ ?_ <;>
    simp [Fin.forall_fin_two, he, h0, h0', h1, h2, r, s, mul_assoc]

end Relations

/-! ### The other notation -/

section Neighbour

open Published3 (BoundaryAut)
open Published3.BoundaryAut (letter)

variable {g : ℕ}

/-- Neighbour. With the names of the generators in `Published3.BoundaryAut` the twist about `a i` is
`Published3.BoundaryAut.twistA i`. -/
theorem toBoundaryAut_twistA (i : Fin g) : toBoundaryAut g (twistA i) = BoundaryAut.twistA i := by
  refine toBoundaryAut_eq fun k => ⟨?_, ?_⟩
  · rw [BoundaryAut.twistA, BoundaryAut.ofImages_of, twistA_a]
    simp [letter]
  · rw [BoundaryAut.twistA, BoundaryAut.ofImages_of, twistA_b]
    by_cases h : k = i <;> simp [h, letter]

/-- Neighbour. The twist about the curve that joins the handles `i` and `i + 1` is
`Published3.BoundaryAut.twistC i`. -/
theorem toBoundaryAut_twistC {i : ℕ} (h : i + 2 ≤ g) :
    toBoundaryAut g (twistC h) = BoundaryAut.twistC ⟨i, by omega⟩ := by
  have hc : map letter (joiningCurve (⟨i, by omega⟩ : Fin g) ⟨i + 1, by omega⟩) =
      BoundaryAut.chainLoop ⟨i, by omega⟩ := by
    simp [joiningCurve, BoundaryAut.chainLoop, letter]
  have e (x) : (BoundaryAut.twistC (⟨i, by omega⟩ : Fin (g - 1))).1 (of x) =
      BoundaryAut.chainImage ⟨i, by omega⟩ (BoundaryAut.chainLoop ⟨i, by omega⟩) x :=
    FreeGroup.lift_apply_of
  refine toBoundaryAut_eq fun k => ?_
  rw [e, e, BoundaryAut.chainImage, BoundaryAut.chainImage, ← hc]
  have hne : (⟨i, by omega⟩ : Fin g) ≠ ⟨i + 1, by omega⟩ := by simp
  by_cases h1 : k = ⟨i, by omega⟩
  · subst h1
    rw [twistC_fst_a (i := ⟨i, by omega⟩) h,
      twistC_fst_b (i := ⟨i, by omega⟩) (j := ⟨i + 1, by omega⟩) h rfl]
    simp [letter]
  · by_cases h2 : k = ⟨i + 1, by omega⟩
    · subst h2
      rw [twistC_snd_a (i := ⟨i, by omega⟩) h rfl, twistC_snd_b (i := ⟨i, by omega⟩) h rfl]
      simp [letter]
    · obtain ⟨h3, h4⟩ := twistC_of_ne (i := ⟨i, by omega⟩) (j := ⟨i + 1, by omega⟩) h rfl h1 h2
      rw [h3, h4]
      simp [letter, h1, h2]

/-- Neighbour. The twist about the curve round the handles `p, …, p + k - 1` is
`Published3.BoundaryAut.subsurfaceTwist` for these handles. -/
theorem toBoundaryAut_boundingTwist {p k : ℕ} (h : p + k ≤ g) :
    (toBoundaryAut g (boundingTwist h)).1 = BoundaryAut.subsurfaceTwist (consecutive h) := by
  refine (toBoundaryAut_subsurface h _).trans (congrArg _ ?_)
  refine MulEquiv.toMonoidHom_injective (FreeGroup.ext_hom _ _ fun x => ?_)
  obtain ⟨x, rfl⟩ := letter_bijective.2 x
  rw [← FreeGroup.map.of (f := letter), ← map_letter_relator]
  exact (toBoundaryAut_map _ _).trans (by simp)

end Neighbour

end Published2.SurfaceTwistSanity
