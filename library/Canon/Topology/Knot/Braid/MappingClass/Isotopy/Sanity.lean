import Canon.Topology.Knot.Braid.MappingClass.Isotopy
import Canon.Topology.Knot.Braid.Permutation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

noncomputable section

namespace Braid.IsotopyChecks

open Set Real Braid Braid.DiscMappingClass

/-- Multiplying by `exp(i a)` keeps the norm.

See more: Bigelow, Braid groups are linear, §1.1, pdf p. 1.
Catalogue: qt-def-braid-group. -/
theorem norm_mul_exp (z : ℂ) (a : ℝ) : ‖z * Complex.exp (a * Complex.I)‖ = ‖z‖ := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- The radial twist of the disc with angle profile `ρ`: `z ↦ z · exp(iπ ρ(‖z‖))`.

See more: Bigelow, Braid groups are linear, §1.1, pdf p. 1.
Catalogue: qt-def-braid-group. -/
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

/-- The profile of the half twist: `1` for `r ≤ 1/2`, falling linearly to `0` at `r = 1`.

See more: Bigelow, Braid groups are linear, §1.1, pdf p. 1.
Catalogue: qt-def-braid-group. -/
def halfProfile (r : ℝ) : ℝ := min 1 (max 0 (2 - 2 * r))

/-- The profile of the half twist is continuous.

See more: Bigelow, Braid groups are linear, §1.1, pdf p. 1.
Catalogue: qt-def-braid-group. -/
theorem continuous_halfProfile : Continuous halfProfile :=
  continuous_const.min (continuous_const.max (by fun_prop))

/-- The half twist `z ↦ z · exp(iπ ρ(‖z‖))` with the profile `halfProfile`.

See more: Bigelow, Braid groups are linear, §1.1, pdf p. 1.
Catalogue: qt-def-braid-group. -/
def halfTwist : Disc ≃ₜ Disc := radialTwist halfProfile continuous_halfProfile

/-- On the disc of radius `1/2` the half twist is the rotation by `π`, that is `z ↦ -z`.

See more: Bigelow, Braid groups are linear, §1.1, pdf p. 1.
Catalogue: qt-def-braid-group. -/
theorem halfTwist_apply_of_le (z : Disc) (hz : ‖(z : ℂ)‖ ≤ 1 / 2) :
    ((halfTwist z : Disc) : ℂ) = -z := by
  have h : halfProfile ‖(z : ℂ)‖ = 1 := by
    unfold halfProfile
    rw [min_eq_left]
    exact le_max_of_le_right (by linarith)
  change (z : ℂ) * Complex.exp ((π * halfProfile ‖(z : ℂ)‖ : ℝ) * Complex.I) = -z
  rw [h, mul_one, Complex.exp_pi_mul_I]
  ring

/-- On the boundary circle the half twist is the identity.

See more: Bigelow, Braid groups are linear, §1.1, pdf p. 1.
Catalogue: qt-def-braid-group. -/
theorem halfTwist_apply_of_norm_eq_one (z : Disc) (hz : ‖(z : ℂ)‖ = 1) : halfTwist z = z := by
  have h : halfProfile ‖(z : ℂ)‖ = 0 := by
    unfold halfProfile
    rw [hz]
    norm_num
  apply Subtype.ext
  change (z : ℂ) * Complex.exp ((π * halfProfile ‖(z : ℂ)‖ : ℝ) * Complex.I) = z
  rw [h]
  simp

/-- The standard points have norm at most `1/2`.

See more: Bigelow, Braid groups are linear, §1.1, pdf p. 1.
Catalogue: qt-def-braid-group. -/
theorem norm_standardPoint_le (n : ℕ) (k : Fin n) :
    ‖((standardPoint n k : Disc) : ℂ)‖ ≤ 1 / 2 := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Fin.pos k)
  have hk : (k : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  change ‖(((2 * (k : ℝ) - n + 1) / (2 * n) : ℝ) : ℂ)‖ ≤ 1 / 2
  rw [Complex.norm_real, Real.norm_eq_abs, abs_div,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * n), div_le_iff₀ (by positivity), abs_le]
  constructor <;> linarith

/-- The standard points lie in the interior of the disc: every `z ∈ standardPoints n` has
`‖z‖ < 1`.
Catalogue: qt-def-braid-group. -/
theorem standardPoints_interior (n : ℕ) : ∀ z ∈ standardPoints n, ‖(z : ℂ)‖ < 1 := by
  classical
  intro z hz
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hz
  linarith [norm_standardPoint_le n k]

/-- Distinct indices give distinct standard points.

See more: Bigelow, Braid groups are linear, §1.1, pdf p. 1.
Catalogue: qt-def-braid-group. -/
theorem standardPoint_injective (n : ℕ) : Function.Injective (standardPoint n) := by
  intro a b h
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Fin.pos a)
  have h' : ((2 * (a : ℝ) - n + 1) / (2 * n) : ℝ) = (2 * (b : ℝ) - n + 1) / (2 * n) := by
    have := congrArg (fun z : Disc => (z : ℂ)) h
    change (((2 * (a : ℝ) - n + 1) / (2 * n) : ℝ) : ℂ) =
      (((2 * (b : ℝ) - n + 1) / (2 * n) : ℝ) : ℂ) at this
    exact Complex.ofReal_injective this
  rw [div_left_inj' (by positivity)] at h'
  have hab : (a : ℝ) = b := by linarith
  exact Fin.ext (by exact_mod_cast hab)

/-- There are exactly `n` standard points: `(standardPoints n).card = n`.
Catalogue: qt-def-braid-group. -/
theorem card_standardPoints (n : ℕ) : (standardPoints n).card = n := by
  classical
  unfold standardPoints
  rw [Finset.card_image_of_injective _ (standardPoint_injective n), Finset.card_univ,
    Fintype.card_fin]

/-- The reversed standard point is the negated one.

See more: Bigelow, Braid groups are linear, §1.1, pdf p. 1.
Catalogue: qt-def-braid-group. -/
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

/-- The half twist sends each standard point to the reversed one.

See more: Bigelow, Braid groups are linear, §1.1, pdf p. 1.
Catalogue: qt-def-braid-group. -/
theorem halfTwist_standardPoint (n : ℕ) (k : Fin n) :
    halfTwist (standardPoint n k) = standardPoint n k.rev := by
  apply Subtype.ext
  rw [halfTwist_apply_of_le _ (norm_standardPoint_le n k), standardPoint_rev]

/-- The half twist lies in `H(D, P)` at the standard points, for every `n`.

See more: Bigelow, Braid groups are linear, §1.1, pdf p. 1.
Catalogue: qt-def-braid-group. -/
theorem halfTwist_mem (n : ℕ) : halfTwist ∈ discHomeo (standardPoints n) := by
  classical
  refine ⟨?_, halfTwist_apply_of_norm_eq_one⟩
  have hP : ((standardPoints n : Finset Disc) : Set Disc) = range (standardPoint n) := by
    unfold standardPoints
    rw [Finset.coe_image, Finset.coe_univ, image_univ]
  rw [hP, ← range_comp]
  have : (halfTwist ∘ standardPoint n) = standardPoint n ∘ Fin.revPerm := by
    funext k
    exact halfTwist_standardPoint n k
  rw [this, range_comp, Fin.revPerm.range_eq_univ, image_univ]

/-- The isotopy `(t, z) ↦ z · exp(iπ t ρ(‖z‖))` from the identity to the half twist; every
stage fixes the boundary circle.

See more: Bigelow, Braid groups are linear, §1.1, pdf p. 1.
Catalogue: qt-def-braid-group. -/
def halfTwistIsotopy :
    ContinuousMap.Homotopy ((Homeomorph.refl Disc : Disc ≃ₜ Disc) : C(Disc, Disc))
      (halfTwist : C(Disc, Disc)) where
  toFun p := ⟨(p.2 : ℂ) *
      Complex.exp ((π * ((p.1 : ℝ) * halfProfile ‖(p.2 : ℂ)‖) : ℝ) * Complex.I), by
    rw [Metric.mem_closedBall, dist_zero_right, norm_mul_exp]
    exact mem_closedBall_zero_iff.1 p.2.2⟩
  continuous_toFun := by
    have h := continuous_halfProfile
    exact Continuous.subtype_mk (by fun_prop) _
  map_zero_left z := by
    apply Subtype.ext
    simp
  map_one_left z := by
    apply Subtype.ext
    change (z : ℂ) * Complex.exp ((π * ((1 : ℝ) * halfProfile ‖(z : ℂ)‖) : ℝ) * Complex.I) =
      (z : ℂ) * Complex.exp ((π * halfProfile ‖(z : ℂ)‖ : ℝ) * Complex.I)
    rw [one_mul]

/-- The half twist as a member of `H(D, ∅)`.

See more: Bigelow, Braid groups are linear, §1.1, pdf p. 1.
Catalogue: qt-def-braid-group. -/
def halfTwistEmpty : discHomeo ∅ :=
  ⟨halfTwist, by simp, halfTwist_apply_of_norm_eq_one⟩

/-- With no punctures the half twist, which is not the identity, lies in `I(D, ∅)`: the isotopy
`halfTwistIsotopy` shrinks its angle to `0`. So `I(D, ∅)` is not the trivial group.
See more: Bigelow, Braid groups are linear, §1.1, pdf p. 1.
Catalogue: qt-def-braid-group. -/
theorem halfTwistEmpty_mem_isotopyRel :
    halfTwistEmpty ∈ isotopyRel ∅ ∧ halfTwistEmpty ≠ 1 := by
  refine ⟨⟨halfTwistIsotopy, fun t => ?_, fun t z hz => ?_⟩, fun h => ?_⟩
  · exact (radialTwist (fun r => (t : ℝ) * halfProfile r)
      (continuous_const.mul continuous_halfProfile)).isHomeomorph
  · rcases hz with hz | hz
    · simp at hz
    · have h0 : halfProfile ‖(z : ℂ)‖ = 0 := by
        unfold halfProfile
        rw [hz]
        norm_num
      apply Subtype.ext
      change (z : ℂ) * Complex.exp ((π * ((t : ℝ) * halfProfile ‖(z : ℂ)‖) : ℝ) *
        Complex.I) = z
      rw [h0]
      simp
  · have := congrArg (fun f : discHomeo ∅ => (((f : Disc ≃ₜ Disc) ⟨1 / 2, by norm_num⟩ :
      Disc) : ℂ)) h
    change ((halfTwist ⟨1 / 2, _⟩ : Disc) : ℂ) = 1 / 2 at this
    rw [halfTwist_apply_of_le _ (by norm_num)] at this
    change -(1 / 2 : ℂ) = 1 / 2 at this
    norm_num at this

/-- The half twist as a member of `H(D, P)` at the two standard points.

See more: Bigelow, Braid groups are linear, §1.1, pdf p. 1.
Catalogue: qt-def-braid-group. -/
def halfTwistTwo : discHomeo (standardPoints 2) := ⟨halfTwist, halfTwist_mem 2⟩

/-- A near-miss refused: at the two standard points the half twist lies in `H(D, P)` and fixes
`∂D`, but it is NOT in `I(D, P)`, since an isotopy relative to `P` would fix the first point while
the half twist moves it to the second. (Relative to `∂D` alone it is isotopic to the identity,
as with no punctures above: the relative set `P` matters.)
See more: Bigelow, Braid groups are linear, §1.1, pdf p. 1.
Catalogue: qt-def-braid-group. -/
theorem halfTwistTwo_not_mem_isotopyRel : halfTwistTwo ∉ isotopyRel (standardPoints 2) := by
  classical
  rintro ⟨H, -, hHP⟩
  have hx : standardPoint 2 0 ∈ standardPoints 2 := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have h1 := (H.apply_one (standardPoint 2 0)).symm.trans (hHP 1 _ (Or.inl hx))
  change halfTwist (standardPoint 2 0) = standardPoint 2 0 at h1
  rw [halfTwist_standardPoint] at h1
  exact absurd (standardPoint_injective 2 h1) (by decide)

/-- The class of the half twist in `H(D, P) / I(D, P)` at two standard points is not trivial,
through `quotientEquiv`; with no punctures the class of the same homeomorphism is trivial.
See more: Bigelow, Braid groups are linear, §1.1, pdf p. 1.
Catalogue: qt-def-braid-group. -/
theorem quotientEquiv_halfTwist :
    quotientEquiv _ (QuotientGroup.mk halfTwistTwo : MappingClassBraidGroup 2) ≠ 1 ∧
      quotientEquiv _ (QuotientGroup.mk halfTwistEmpty : DiscMappingClass ∅) = 1 := by
  refine ⟨?_, ?_⟩
  · rw [quotientEquiv_mk, Ne, QuotientGroup.eq_one_iff]
    exact halfTwistTwo_not_mem_isotopyRel
  · rw [quotientEquiv_mk, QuotientGroup.eq_one_iff]
    exact halfTwistEmpty_mem_isotopyRel.1

/-- The homomorphism from the presented group `BraidGroup 2` (one generator, no relation) to the
mapping class group of the disc with two standard points, `σ_1 ↦` the class of the half twist.

See more: Bigelow, Braid groups are linear, §1.1, pdf p. 1.
Catalogue: qt-def-braid-group. -/
def twoStrand : BraidGroup 2 →* MappingClassBraidGroup 2 :=
  PresentedGroup.toGroup (f := fun _ : Fin (2 - 1) => QuotientGroup.mk halfTwistTwo) <| by
    rintro _ ⟨⟨i, j⟩, rfl⟩
    obtain rfl : i = j := Fin.ext (by have := i.isLt; have := j.isLt; omega)
    simp [CoxeterMatrix.braidRelation]

/-- The standard points of the disc indexed by `Fin n`.

See more: Bigelow, Braid groups are linear, §1.1, pdf p. 1.
Catalogue: qt-def-braid-group. -/
def standardIndex (n : ℕ) : Fin n ≃ standardPoints n :=
  Equiv.ofBijective (fun k => ⟨standardPoint n k, by
      classical exact Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)
    ⟨fun a b h => standardPoint_injective n (congrArg Subtype.val h), fun y => by
      classical
      obtain ⟨k, -, hk⟩ := Finset.mem_image.1 y.2
      exact ⟨k, Subtype.ext hk⟩⟩

/-- The tie: the permutation of the two standard points induced by the image of a braid of the
presented group `BraidGroup 2` is that braid's `BraidGroup.toPerm`, carried to the points. In
particular `σ_1` goes to a class that swaps the points, hence to a non-trivial class.
See more: Bigelow, Braid groups are linear, §1.1, pdf p. 1.
Catalogue: qt-def-braid-group. -/
theorem perm_twoStrand :
    (perm _).comp twoStrand =
      (standardIndex 2).permCongrHom.toMonoidHom.comp (BraidGroup.toPerm 2) := by
  refine PresentedGroup.ext fun x => Equiv.ext fun y => ?_
  obtain ⟨k, rfl⟩ := (standardIndex 2).surjective y
  obtain ⟨xv, hxv⟩ := x
  obtain rfl : xv = 0 := by omega
  have hR : (((standardIndex 2).permCongrHom.toMonoidHom.comp
      (BraidGroup.toPerm 2)) (PresentedGroup.of ⟨0, hxv⟩)) (standardIndex 2 k) =
      standardIndex 2 (BraidGroup.toPerm 2 (PresentedGroup.of ⟨0, hxv⟩) k) := by
    change (standardIndex 2) ((BraidGroup.toPerm 2 (PresentedGroup.of ⟨0, hxv⟩))
      ((standardIndex 2).symm (standardIndex 2 k))) = _
    rw [Equiv.symm_apply_apply]
  refine Eq.trans ?_ hR.symm
  have hT : BraidGroup.toPerm 2 (PresentedGroup.of ⟨0, hxv⟩) =
      Equiv.swap (⟨0, by omega⟩ : Fin 2) ⟨0 + 1, by omega⟩ :=
    PresentedGroup.toGroup.of _
  rw [hT]
  apply Subtype.ext
  change halfTwist (standardPoint 2 k) = standardPoint 2 _
  rw [halfTwist_standardPoint]
  congr 1
  fin_cases k <;> decide

/-- The image of Artin's generator `σ_1` of `BraidGroup 2` is not trivial.
See more: Bigelow, Braid groups are linear, §1.1, pdf p. 1.
Catalogue: qt-def-braid-group. -/
theorem twoStrand_sigma_ne_one : twoStrand (BraidGroup.sigma ⟨0, by decide⟩) ≠ 1 := by
  intro h
  have hσ : twoStrand (BraidGroup.sigma ⟨0, by decide⟩) = QuotientGroup.mk halfTwistTwo :=
    PresentedGroup.toGroup.of _
  rw [hσ] at h
  have := congrArg (fun g => quotientEquiv _ g) h
  simp only [map_one] at this
  exact quotientEquiv_halfTwist.1 this

end Braid.IsotopyChecks
