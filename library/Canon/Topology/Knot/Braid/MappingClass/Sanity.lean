import Canon.Topology.Knot.Braid.MappingClass
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

noncomputable section

namespace Braid.MappingClassChecks

open Set Real Braid Braid.DiscMappingClass

/-- Multiplying by `exp(i a)` keeps the norm. -/
theorem norm_mul_exp (z : ℂ) (a : ℝ) : ‖z * Complex.exp (a * Complex.I)‖ = ‖z‖ := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- The radial twist of the disc with angle profile `ρ`: `z ↦ z · exp(iπ ρ(‖z‖))`. -/
def radialTwist (ρ : ℝ → ℝ) (hρ : Continuous ρ) : Disc ≃ₜ Disc where
  toFun z := ⟨z * Complex.exp ((π * ρ ‖(z : ℂ)‖ : ℝ) * Complex.I), by
    rw [Metric.mem_closedBall, dist_zero_right, norm_mul_exp]
    exact mem_closedBall_zero_iff.1 z.2⟩
  invFun z := ⟨z * Complex.exp ((-(π * ρ ‖(z : ℂ)‖) : ℝ) * Complex.I), by
    rw [Metric.mem_closedBall, dist_zero_right, norm_mul_exp]
    exact mem_closedBall_zero_iff.1 z.2⟩
  left_inv z := by
    apply Subtype.ext
    simp only [norm_mul_exp]
    rw [mul_assoc, ← Complex.exp_add]
    simp [Complex.ofReal_neg]
  right_inv z := by
    apply Subtype.ext
    simp only [norm_mul_exp]
    rw [mul_assoc, ← Complex.exp_add]
    simp [Complex.ofReal_neg]
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _
  continuous_invFun := Continuous.subtype_mk (by fun_prop) _

/-- The profile of the half twist: `1` for `r ≤ 1/2`, falling linearly to `0` at `r = 1`. -/
def halfProfile (r : ℝ) : ℝ := min 1 (max 0 (2 - 2 * r))

/-- The half twist `z ↦ z · exp(iπ ρ(‖z‖))` with the profile `halfProfile`. -/
def halfTwist : Disc ≃ₜ Disc :=
  radialTwist halfProfile (continuous_const.min (continuous_const.max (by fun_prop)))

/-- The rotation `z ↦ -z` of the disc (the radial twist with constant profile `1`). -/
def rotation : Disc ≃ₜ Disc := radialTwist (fun _ => 1) continuous_const

/-- On the disc of radius `1/2` the half twist is `z ↦ -z`. -/
theorem halfTwist_apply_of_le (z : Disc) (hz : ‖(z : ℂ)‖ ≤ 1 / 2) :
    ((halfTwist z : Disc) : ℂ) = -z := by
  have h : halfProfile ‖(z : ℂ)‖ = 1 := by
    unfold halfProfile
    rw [min_eq_left]
    exact le_max_of_le_right (by linarith)
  change (z : ℂ) * Complex.exp ((π * halfProfile ‖(z : ℂ)‖ : ℝ) * Complex.I) = -z
  rw [h, mul_one, Complex.exp_pi_mul_I]
  ring

/-- On the boundary circle the half twist is the identity. -/
theorem halfTwist_apply_of_norm_eq_one (z : Disc) (hz : ‖(z : ℂ)‖ = 1) : halfTwist z = z := by
  have h : halfProfile ‖(z : ℂ)‖ = 0 := by
    unfold halfProfile
    rw [hz]
    norm_num
  apply Subtype.ext
  change (z : ℂ) * Complex.exp ((π * halfProfile ‖(z : ℂ)‖ : ℝ) * Complex.I) = z
  rw [h]
  simp

/-- The standard points have norm at most `1/2`. -/
theorem norm_standardPoint_le (n : ℕ) (k : Fin n) : ‖((standardPoint n k : Disc) : ℂ)‖ ≤ 1 / 2 := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Fin.pos k)
  have hk : (k : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  change ‖(((2 * (k : ℝ) - n + 1) / (2 * n) : ℝ) : ℂ)‖ ≤ 1 / 2
  rw [Complex.norm_real, Real.norm_eq_abs, abs_div,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * n), div_le_iff₀ (by positivity), abs_le]
  constructor <;> linarith

/-- The reversed standard point is the negated one. -/
theorem standardPoint_rev (n : ℕ) (k : Fin n) :
    ((standardPoint n k.rev : Disc) : ℂ) = -((standardPoint n k : Disc) : ℂ) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Fin.pos k)
  change (((2 * ((k.rev : ℕ) : ℝ) - n + 1) / (2 * n) : ℝ) : ℂ) =
    -(((2 * (k : ℝ) - n + 1) / (2 * n) : ℝ) : ℂ)
  rw [← Complex.ofReal_neg]
  congr 1
  rw [Fin.val_rev, Nat.cast_sub (by omega : (k : ℕ) + 1 ≤ n)]
  field_simp
  push_cast
  ring

/-- The half twist sends each standard point to the reversed one. -/
theorem halfTwist_standardPoint (n : ℕ) (k : Fin n) :
    halfTwist (standardPoint n k) = standardPoint n k.rev := by
  apply Subtype.ext
  rw [halfTwist_apply_of_le _ (norm_standardPoint_le n k), standardPoint_rev]

/-- The standard points, as a set, are the range of `standardPoint`. -/
theorem coe_standardPoints (n : ℕ) :
    ((standardPoints n : Finset Disc) : Set Disc) = range (standardPoint n) := by
  classical
  unfold standardPoints
  rw [Finset.coe_image, Finset.coe_univ, image_univ]

/-- The half twist lies in `H(D, P)` at the standard points, for every `n`. -/
theorem halfTwist_mem (n : ℕ) : halfTwist ∈ discHomeo (standardPoints n) := by
  refine ⟨?_, halfTwist_apply_of_norm_eq_one⟩
  rw [coe_standardPoints, ← range_comp]
  have : (halfTwist ∘ standardPoint n) = standardPoint n ∘ Fin.revPerm := by
    funext k
    exact halfTwist_standardPoint n k
  rw [this, range_comp, Fin.revPerm.range_eq_univ, image_univ]

/-- The identity lies in `H(D, P)`. -/
theorem one_mem (P : Finset Disc) : (1 : Disc ≃ₜ Disc) ∈ discHomeo P := (discHomeo P).one_mem

/-- The half twist is a member of `H(D, ∅)` other than the identity. -/
theorem halfTwist_mem_empty : halfTwist ∈ discHomeo ∅ ∧ halfTwist ≠ 1 := by
  refine ⟨⟨by simp, halfTwist_apply_of_norm_eq_one⟩, fun h => ?_⟩
  have := congrArg (fun f : Disc ≃ₜ Disc => ((f ⟨1 / 2, by norm_num⟩ : Disc) : ℂ)) h
  rw [halfTwist_apply_of_le _ (by norm_num)] at this
  change -(1 / 2 : ℂ) = 1 / 2 at this
  norm_num at this

/-- The rotation `z ↦ -z` moves the boundary, so it lies in no `H(D, P)`. -/
theorem rotation_not_mem (P : Finset Disc) : rotation ∉ discHomeo P := by
  rintro ⟨-, h⟩
  have := congrArg Subtype.val (h ⟨1, by norm_num⟩ (by norm_num))
  change (1 : ℂ) * Complex.exp ((π * 1 : ℝ) * Complex.I) = 1 at this
  rw [mul_one, Complex.exp_pi_mul_I] at this
  norm_num at this

/-- The half twist as a member of `H(D, P)` at the two standard points. -/
def halfTwistTwo : discHomeo (standardPoints 2) := ⟨halfTwist, halfTwist_mem 2⟩

/-- The class of the half twist in the braid group on two strands is not the identity: it swaps
the two standard points. -/
theorem halfTwistTwo_ne_one :
    (QuotientGroup.mk halfTwistTwo : MappingClassBraidGroup 2) ≠ 1 := by
  classical
  intro h
  have hx : standardPoint 2 0 ∈ standardPoints 2 := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have := congrArg (fun g => ((perm _ g ⟨_, hx⟩ : standardPoints 2) : ℂ)) h
  simp only [perm_mk, map_one, Equiv.Perm.one_apply] at this
  change ((halfTwist (standardPoint 2 0) : Disc) : ℂ) = _ at this
  rw [halfTwist_standardPoint] at this
  change (((2 * (((1 : Fin 2) : ℕ) : ℝ) - 2 + 1) / (2 * 2) : ℝ) : ℂ) =
    (((2 * (((0 : Fin 2) : ℕ) : ℝ) - 2 + 1) / (2 * 2) : ℝ) : ℂ) at this
  norm_num at this

/-- With no strand the permutation of the points is trivial. -/
theorem perm_zero (g : MappingClassBraidGroup 0) : perm _ g = 1 := by
  classical
  refine Equiv.ext fun x => ?_
  obtain ⟨k, -, -⟩ := Finset.mem_image.1 x.2
  exact k.elim0

/-- With one strand the permutation of the point is trivial. -/
theorem perm_one (g : MappingClassBraidGroup 1) : perm _ g = 1 := by
  classical
  have key : ∀ y : standardPoints 1, (y : Disc) = standardPoint 1 0 := by
    intro y
    obtain ⟨k, -, hk⟩ := Finset.mem_image.1 y.2
    rw [← hk, Subsingleton.elim k 0]
  exact Equiv.ext fun x => Subtype.ext ((key _).trans (key x).symm)

/-- The standard points lie in `‖z‖ ≤ 3/4`, inside the collar of the full twist. -/
theorem standardPoints_le (n : ℕ) : ∀ z ∈ standardPoints n, ‖(z : ℂ)‖ ≤ 3 / 4 := by
  classical
  intro z hz
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hz
  linarith [norm_standardPoint_le n k]

/-- The full twist on `n` strands induces the trivial permutation of the standard points. -/
theorem perm_fullTwist (n : ℕ) :
    perm _ (fullTwist (standardPoints n) (standardPoints_le n)) = 1 := by
  refine Equiv.ext fun x => Subtype.ext ?_
  exact dehnTwist_collar_apply x fun h => absurd (standardPoints_le n x x.2) (not_le.2 h.1)

/-- A member of `H(D, P)` maps `P` into `P`. -/
theorem apply_mem {P : Finset Disc} (h : discHomeo P) {z : Disc} (hz : z ∈ P) :
    (h : Disc ≃ₜ Disc) z ∈ P :=
  Finset.mem_coe.1 (h.2.1 ▸ mem_image_of_mem (h : Disc ≃ₜ Disc) (Finset.mem_coe.2 hz))

/-- The product of two members isotopic to the identity relative to `P ∪ ∂D` is one. -/
theorem isotopicRel_mul {P : Finset Disc} {f g : discHomeo P} (hf : IsotopicRel P f)
    (hg : IsotopicRel P g) : IsotopicRel P (f * g) := by
  obtain ⟨H, hH, hHP⟩ := hf
  obtain ⟨G, hG, hGP⟩ := hg
  refine ⟨{ toFun := fun p => H (p.1, G p)
            continuous_toFun := H.continuous.comp (continuous_fst.prodMk G.continuous)
            map_zero_left := fun x => by rw [G.apply_zero, H.apply_zero]; rfl
            map_one_left := fun x => by rw [G.apply_one, H.apply_one]; rfl },
    fun t => (hH t).comp (hG t),
    fun t z hz => ?_⟩
  change H (t, G (t, z)) = z
  rw [hGP t z hz, hHP t z hz]

/-- The conjugate of a member isotopic to the identity relative to `P ∪ ∂D` by any member of
`H(D, P)` is one. -/
theorem isotopicRel_conj {P : Finset Disc} (k : discHomeo P) {f : discHomeo P}
    (hf : IsotopicRel P f) : IsotopicRel P (k * f * k⁻¹) := by
  obtain ⟨H, hH, hHP⟩ := hf
  have hk : ∀ z : Disc, (z ∈ P ∨ ‖(z : ℂ)‖ = 1) →
      ((k⁻¹ : discHomeo P) : Disc ≃ₜ Disc) z ∈ P ∨
        ‖(((k⁻¹ : discHomeo P) : Disc ≃ₜ Disc) z : ℂ)‖ = 1 := by
    rintro z (hz | hz)
    · exact Or.inl (apply_mem _ hz)
    · exact Or.inr (by rw [(k⁻¹ : discHomeo P).2.2 z hz]; exact hz)
  refine ⟨{ toFun := fun p => (k : Disc ≃ₜ Disc) (H (p.1, ((k⁻¹ : discHomeo P) : Disc ≃ₜ Disc) p.2))
            continuous_toFun := (k : Disc ≃ₜ Disc).continuous.comp (H.continuous.comp
              (continuous_fst.prodMk
                (((k⁻¹ : discHomeo P) : Disc ≃ₜ Disc).continuous.comp continuous_snd)))
            map_zero_left := fun x => by
              rw [H.apply_zero]
              exact (k : Disc ≃ₜ Disc).apply_symm_apply x
            map_one_left := fun x => by rw [H.apply_one]; rfl },
    fun t => (k : Disc ≃ₜ Disc).isHomeomorph.comp
      ((hH t).comp ((k⁻¹ : discHomeo P) : Disc ≃ₜ Disc).isHomeomorph), fun t z hz => ?_⟩
  change (k : Disc ≃ₜ Disc) (H (t, ((k⁻¹ : discHomeo P) : Disc ≃ₜ Disc) z)) = z
  rw [hHP t _ (hk z hz)]
  exact (k : Disc ≃ₜ Disc).apply_symm_apply z

end Braid.MappingClassChecks

#print axioms Braid.MappingClassChecks.one_mem
#print axioms Braid.MappingClassChecks.halfTwist_mem_empty
#print axioms Braid.MappingClassChecks.rotation_not_mem
#print axioms Braid.MappingClassChecks.halfTwist_mem
#print axioms Braid.MappingClassChecks.halfTwistTwo_ne_one
#print axioms Braid.MappingClassChecks.perm_zero
#print axioms Braid.MappingClassChecks.perm_one
#print axioms Braid.MappingClassChecks.perm_fullTwist
#print axioms Braid.MappingClassChecks.isotopicRel_mul
#print axioms Braid.MappingClassChecks.isotopicRel_conj
