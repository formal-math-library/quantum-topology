/-
Tests of the standard pair of pants and of its three boundary circles.
-/
import Canon.Skein.Surface.Pants
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Norm

noncomputable section

namespace StandardPantsSanity

open Metric Complex

/-! ### The standard pair of pants -/

/-- A complex number lies in the standard pair of pants exactly when it lies in the closed unit
disk and at distance at least `1 / 4` from each of the two points `1 / 2` and `-1 / 2`. -/
theorem mem_standardPants_iff (z : ℂ) :
    z ∈ standardPants ↔ ‖z‖ ≤ 1 ∧ 1 / 4 ≤ ‖z - 1 / 2‖ ∧ 1 / 4 ≤ ‖z + 1 / 2‖ := by
  simp only [standardPants, Set.mem_sdiff, Set.mem_union, mem_closedBall, mem_ball, dist_eq_norm,
    sub_zero, sub_neg_eq_add, not_or, not_lt]
  tauto

/-- A real number `r` lies in the standard pair of pants exactly when `|r| ≤ 1` and `r` is at
distance at least `1 / 4` from `1 / 2` and from `-1 / 2`. -/
theorem ofReal_mem_standardPants_iff (r : ℝ) :
    (r : ℂ) ∈ standardPants ↔ |r| ≤ 1 ∧ 1 / 4 ≤ |r - 1 / 2| ∧ 1 / 4 ≤ |r + 1 / 2| := by
  rw [mem_standardPants_iff]
  have h1 : (r : ℂ) - 1 / 2 = ((r - 1 / 2 : ℝ) : ℂ) := by push_cast; ring
  have h2 : (r : ℂ) + 1 / 2 = ((r + 1 / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [h1, h2, Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, Real.norm_eq_abs]

/-- The centre of the disk lies in the pair of pants. -/
theorem zero_mem_standardPants : (0 : ℂ) ∈ standardPants := by
  have h := (ofReal_mem_standardPants_iff 0).2 (by norm_num [abs_of_pos, abs_of_neg])
  simpa using h

/-- The marked point `p₁ = 1 / 4` of the inner circle about `1 / 2` lies in the pair of pants: the
inner circles belong to it. -/
theorem quarter_mem_standardPants : (1 / 4 : ℂ) ∈ standardPants := by
  have h := (ofReal_mem_standardPants_iff (1 / 4)).2 (by norm_num [abs_of_pos, abs_of_neg])
  simpa using h

/-- The marked point `p₂ = -1 / 4` of the inner circle about `-1 / 2` lies in the pair of pants. -/
theorem neg_quarter_mem_standardPants : (-(1 / 4) : ℂ) ∈ standardPants := by
  have h := (ofReal_mem_standardPants_iff (-(1 / 4))).2 (by norm_num [abs_of_pos, abs_of_neg])
  simpa using h

/-- The point `1` of the outer circle lies in the pair of pants. -/
theorem one_mem_standardPants : (1 : ℂ) ∈ standardPants := by
  have h := (ofReal_mem_standardPants_iff 1).2 (by norm_num [abs_of_pos, abs_of_neg])
  simpa using h

/-- The marked point `p₃ = i` of the outer circle lies in the pair of pants. -/
theorem I_mem_standardPants : Complex.I ∈ standardPants := by
  rw [mem_standardPants_iff]
  have h1 : (1 : ℝ) ≤ ‖Complex.I - 1 / 2‖ := by
    have := Complex.abs_im_le_norm (Complex.I - 1 / 2)
    simpa using this
  have h2 : (1 : ℝ) ≤ ‖Complex.I + 1 / 2‖ := by
    have := Complex.abs_im_le_norm (Complex.I + 1 / 2)
    simpa using this
  refine ⟨by simp, by linarith, by linarith⟩

/-- The centre `1 / 2` of a removed disk does not lie in the pair of pants. -/
theorem half_notMem_standardPants : (1 / 2 : ℂ) ∉ standardPants := by
  intro h
  have h' : ((1 / 2 : ℝ) : ℂ) ∈ standardPants := by simpa using h
  rw [ofReal_mem_standardPants_iff] at h'
  norm_num at h'

/-- The centre `-1 / 2` of the other removed disk does not lie in the pair of pants. -/
theorem neg_half_notMem_standardPants : (-(1 / 2) : ℂ) ∉ standardPants := by
  intro h
  have h' : ((-(1 / 2) : ℝ) : ℂ) ∈ standardPants := by simpa using h
  rw [ofReal_mem_standardPants_iff] at h'
  norm_num at h'

/-- The point `3 / 8`, at distance `1 / 8` from `1 / 2`, does not lie in the pair of pants. -/
theorem three_eighths_notMem_standardPants : (3 / 8 : ℂ) ∉ standardPants := by
  intro h
  have h' : ((3 / 8 : ℝ) : ℂ) ∈ standardPants := by simpa using h
  rw [ofReal_mem_standardPants_iff] at h'
  norm_num [abs_of_neg] at h'

/-- The point `2`, outside the unit disk, does not lie in the pair of pants. -/
theorem two_notMem_standardPants : (2 : ℂ) ∉ standardPants := by
  intro h
  have h' : ((2 : ℝ) : ℂ) ∈ standardPants := by simpa using h
  rw [ofReal_mem_standardPants_iff] at h'
  norm_num at h'

/-- On the real axis the pair of pants consists of the three segments `[-1, -3/4]`,
`[-1/4, 1/4]` and `[3/4, 1]`. -/
theorem ofReal_mem_standardPants_iff_segments (r : ℝ) :
    (r : ℂ) ∈ standardPants ↔
      (-1 ≤ r ∧ r ≤ -(3 / 4)) ∨ (-(1 / 4) ≤ r ∧ r ≤ 1 / 4) ∨ (3 / 4 ≤ r ∧ r ≤ 1) := by
  rw [ofReal_mem_standardPants_iff, abs_le, le_abs, le_abs]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3 | h3, h4 | h4⟩
    · exact Or.inr (Or.inr ⟨by linarith, h2⟩)
    · exact Or.inr (Or.inr ⟨by linarith, h2⟩)
    · exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
    · exact Or.inl ⟨h1, by linarith⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨⟨h1, by linarith⟩, Or.inr (by linarith), Or.inr (by linarith)⟩
    · exact ⟨⟨by linarith, by linarith⟩, Or.inr (by linarith), Or.inl (by linarith)⟩
    · exact ⟨⟨by linarith, h2⟩, Or.inl (by linarith), Or.inl (by linarith)⟩

/-- The pair of pants is compact. -/
theorem isCompact_standardPants : IsCompact standardPants := by
  refine (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset ?_ Set.sdiff_subset
  exact isClosed_closedBall.sdiff (isOpen_ball.union isOpen_ball)

/-- The pair of pants is symmetric under `z ↦ -z`, which exchanges the two removed disks. -/
theorem neg_mem_standardPants_iff (z : ℂ) : -z ∈ standardPants ↔ z ∈ standardPants := by
  rw [mem_standardPants_iff, mem_standardPants_iff, norm_neg,
    show -z - 1 / 2 = -(z + 1 / 2) by ring, show -z + 1 / 2 = -(z - 1 / 2) by ring, norm_neg,
    norm_neg]
  tauto

/-! ### The three boundary circles -/

/-- The boundary parametrisations at `1`: the marked points `p₁ = 1 / 4` on the circle about
`1 / 2`, `p₂ = -1 / 4` on the circle about `-1 / 2`, and `p₃ = i` on the unit circle. -/
theorem standardPantsBoundary_one :
    standardPantsBoundary 0 1 = 1 / 4 ∧ standardPantsBoundary 1 1 = -(1 / 4) ∧
      standardPantsBoundary 2 1 = Complex.I := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [standardPantsBoundary] <;> norm_num

/-- The first parametrisation runs over the circle of radius `1 / 4` about `1 / 2`. -/
theorem range_standardPantsBoundary_zero :
    Set.range (standardPantsBoundary 0) = sphere (1 / 2 : ℂ) (1 / 4) := by
  ext z
  simp only [Set.mem_range, mem_sphere, dist_eq_norm]
  constructor
  · rintro ⟨θ, rfl⟩
    simp [standardPantsBoundary, Circle.norm_coe]
  · intro hz
    have h : ‖2 - 4 * z‖ = 1 := by
      rw [show 2 - 4 * z = -(4 * (z - 1 / 2)) by ring, norm_neg, norm_mul, hz]
      norm_num
    refine ⟨⟨2 - 4 * z, mem_sphere_zero_iff_norm.2 h⟩, ?_⟩
    simp only [standardPantsBoundary, Matrix.cons_val_zero]
    ring

/-- The second parametrisation runs over the circle of radius `1 / 4` about `-1 / 2`. -/
theorem range_standardPantsBoundary_one :
    Set.range (standardPantsBoundary 1) = sphere (-(1 / 2) : ℂ) (1 / 4) := by
  ext z
  simp only [Set.mem_range, mem_sphere, dist_eq_norm]
  constructor
  · rintro ⟨θ, rfl⟩
    simp [standardPantsBoundary, Circle.norm_coe]
  · intro hz
    have h : ‖2 + 4 * z‖ = 1 := by
      rw [show 2 + 4 * z = 4 * (z - -(1 / 2)) by ring, norm_mul, hz]
      norm_num
    refine ⟨⟨2 + 4 * z, mem_sphere_zero_iff_norm.2 h⟩, ?_⟩
    simp only [standardPantsBoundary, Matrix.cons_val_one, Matrix.cons_val_zero]
    ring

/-- The third parametrisation runs over the unit circle. -/
theorem range_standardPantsBoundary_two :
    Set.range (standardPantsBoundary 2) = sphere (0 : ℂ) 1 := by
  ext z
  simp only [Set.mem_range, mem_sphere, dist_eq_norm, sub_zero]
  constructor
  · rintro ⟨θ, rfl⟩
    simp [standardPantsBoundary, Circle.norm_coe]
  · intro hz
    have h : ‖-Complex.I * z‖ = 1 := by simp [hz]
    refine ⟨⟨-Complex.I * z, mem_sphere_zero_iff_norm.2 h⟩, ?_⟩
    simp only [standardPantsBoundary, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]

/-- Each boundary circle lies in the pair of pants. -/
theorem standardPantsBoundary_mem (k : Fin 3) (θ : Circle) :
    standardPantsBoundary k θ ∈ standardPants := by
  rw [mem_standardPants_iff]
  have hθ : ‖(θ : ℂ) / 4‖ = 1 / 4 := by simp [Circle.norm_coe]
  have hI : ‖Complex.I * (θ : ℂ)‖ = 1 := by simp [Circle.norm_coe]
  fin_cases k
  · have e : standardPantsBoundary 0 θ = 1 / 2 - (θ : ℂ) / 4 := rfl
    show ‖standardPantsBoundary 0 θ‖ ≤ 1 ∧ 1 / 4 ≤ ‖standardPantsBoundary 0 θ - 1 / 2‖ ∧
      1 / 4 ≤ ‖standardPantsBoundary 0 θ + 1 / 2‖
    rw [e]
    have h1 : ‖(1 / 2 : ℂ) - (θ : ℂ) / 4‖ ≤ ‖(1 / 2 : ℂ)‖ + ‖(θ : ℂ) / 4‖ := norm_sub_le _ _
    have h2 : ‖(1 / 2 : ℂ) - (θ : ℂ) / 4 - 1 / 2‖ = 1 / 4 := by
      rw [show (1 / 2 : ℂ) - (θ : ℂ) / 4 - 1 / 2 = -((θ : ℂ) / 4) by ring, norm_neg, hθ]
    have h3 : ‖(1 : ℂ)‖ - ‖(θ : ℂ) / 4‖ ≤ ‖(1 / 2 : ℂ) - (θ : ℂ) / 4 + 1 / 2‖ := by
      rw [show (1 / 2 : ℂ) - (θ : ℂ) / 4 + 1 / 2 = 1 - (θ : ℂ) / 4 by ring]
      exact norm_sub_norm_le _ _
    have h4 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [hθ, h4] at h1
    rw [hθ, norm_one] at h3
    exact ⟨by linarith, h2.ge, by linarith⟩
  · have e : standardPantsBoundary 1 θ = -(1 / 2) + (θ : ℂ) / 4 := rfl
    show ‖standardPantsBoundary 1 θ‖ ≤ 1 ∧ 1 / 4 ≤ ‖standardPantsBoundary 1 θ - 1 / 2‖ ∧
      1 / 4 ≤ ‖standardPantsBoundary 1 θ + 1 / 2‖
    rw [e]
    have h1 : ‖-(1 / 2 : ℂ) + (θ : ℂ) / 4‖ ≤ ‖-(1 / 2 : ℂ)‖ + ‖(θ : ℂ) / 4‖ := norm_add_le _ _
    have h2 : ‖-(1 / 2 : ℂ) + (θ : ℂ) / 4 + 1 / 2‖ = 1 / 4 := by
      rw [show -(1 / 2 : ℂ) + (θ : ℂ) / 4 + 1 / 2 = (θ : ℂ) / 4 by ring, hθ]
    have h3 : ‖(1 : ℂ)‖ - ‖(θ : ℂ) / 4‖ ≤ ‖-(1 / 2 : ℂ) + (θ : ℂ) / 4 - 1 / 2‖ := by
      rw [show -(1 / 2 : ℂ) + (θ : ℂ) / 4 - 1 / 2 = -(1 - (θ : ℂ) / 4) by ring, norm_neg]
      exact norm_sub_norm_le _ _
    have h4 : ‖-(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [hθ, h4] at h1
    rw [hθ, norm_one] at h3
    exact ⟨by linarith, by linarith, h2.ge⟩
  · have e : standardPantsBoundary 2 θ = Complex.I * (θ : ℂ) := rfl
    show ‖standardPantsBoundary 2 θ‖ ≤ 1 ∧ 1 / 4 ≤ ‖standardPantsBoundary 2 θ - 1 / 2‖ ∧
      1 / 4 ≤ ‖standardPantsBoundary 2 θ + 1 / 2‖
    rw [e]
    have h4 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    have h2 : ‖Complex.I * (θ : ℂ)‖ - ‖(1 / 2 : ℂ)‖ ≤ ‖Complex.I * (θ : ℂ) - 1 / 2‖ :=
      norm_sub_norm_le _ _
    have h3 : ‖Complex.I * (θ : ℂ)‖ - ‖-(1 / 2 : ℂ)‖ ≤ ‖Complex.I * (θ : ℂ) - -(1 / 2)‖ :=
      norm_sub_norm_le _ _
    rw [sub_neg_eq_add, norm_neg] at h3
    rw [hI, h4] at h2 h3
    exact ⟨hI.le, by linarith, by linarith⟩

/-- Each boundary parametrisation is injective. -/
theorem standardPantsBoundary_injective (k : Fin 3) :
    Function.Injective (standardPantsBoundary k) := by
  intro θ θ' h
  apply Circle.ext
  fin_cases k
  · have h' : (1 / 2 : ℂ) - (θ : ℂ) / 4 = 1 / 2 - (θ' : ℂ) / 4 := h
    linear_combination (-4 : ℂ) * h'
  · have h' : -(1 / 2 : ℂ) + (θ : ℂ) / 4 = -(1 / 2) + (θ' : ℂ) / 4 := h
    linear_combination (4 : ℂ) * h'
  · have h' : Complex.I * (θ : ℂ) = Complex.I * (θ' : ℂ) := h
    exact mul_left_cancel₀ Complex.I_ne_zero h'

/-- Each boundary parametrisation is a closed embedding of the circle in the plane, hence a
homeomorphism of the circle onto its boundary circle. -/
theorem isClosedEmbedding_standardPantsBoundary (k : Fin 3) :
    Topology.IsClosedEmbedding (standardPantsBoundary k) := by
  refine Continuous.isClosedEmbedding ?_ (standardPantsBoundary_injective k)
  fin_cases k
  · show Continuous fun θ : Circle => (1 / 2 : ℂ) - (θ : ℂ) / 4
    fun_prop
  · show Continuous fun θ : Circle => -(1 / 2 : ℂ) + (θ : ℂ) / 4
    fun_prop
  · show Continuous fun θ : Circle => Complex.I * (θ : ℂ)
    fun_prop

/-- The three boundary circles are pairwise disjoint. -/
theorem disjoint_range_standardPantsBoundary :
    Disjoint (Set.range (standardPantsBoundary 0)) (Set.range (standardPantsBoundary 1)) ∧
      Disjoint (Set.range (standardPantsBoundary 0)) (Set.range (standardPantsBoundary 2)) ∧
      Disjoint (Set.range (standardPantsBoundary 1)) (Set.range (standardPantsBoundary 2)) := by
  rw [range_standardPantsBoundary_zero, range_standardPantsBoundary_one,
    range_standardPantsBoundary_two]
  refine ⟨?_, ?_, ?_⟩ <;> rw [Set.disjoint_left] <;> intro z hz hz' <;>
    rw [mem_sphere, dist_eq_norm] at hz hz'
  · have h := norm_sub_le (z - -(1 / 2)) (z - 1 / 2)
    rw [hz, hz', show z - -(1 / 2) - (z - 1 / 2) = 1 by ring, norm_one] at h
    norm_num at h
  · have h := norm_sub_norm_le z (1 / 2)
    rw [sub_zero] at hz'
    rw [hz, hz'] at h
    norm_num at h
  · have h := norm_sub_norm_le z (-(1 / 2))
    rw [sub_zero] at hz'
    rw [hz, hz', norm_neg] at h
    norm_num at h

end StandardPantsSanity

namespace PantsGluingSanity

open Set

/-- The gluing pattern of the closed surface of genus two: two pairs of pants and three
annuli, the `k`-th boundary circle of the `i`-th pair of pants glued to the `i`-th end of the
`k`-th annulus. -/
def genusTwo : PantsGluing where
  Pants := Fin 2
  Annuli := Fin 3
  glue p := (p.2, p.1)
  glue_injective := fun _ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)

/-- One pair of pants with an annulus (a collar) glued to each of its three boundary
circles along the end `S¹ × {0}`. -/
def collaredPants : PantsGluing where
  Pants := Unit
  Annuli := Fin 3
  glue p := (p.2, 0)
  glue_injective := fun _ _ h => Prod.ext rfl (congrArg Prod.fst h)

/-- Every boundary circle of every pair of pants is glued to an end of an annulus, and no end is
used twice: three times the number of pants is at most twice the number of annuli. -/
theorem three_mul_card_pants_le (G : PantsGluing) :
    3 * Nat.card G.Pants ≤ 2 * Nat.card G.Annuli := by
  have := G.finite_pants
  have := G.finite_annuli
  have h := Nat.card_le_card_of_injective G.glue G.glue_injective
  rwa [Nat.card_prod, Nat.card_prod, Nat.card_fin, Nat.card_fin, mul_comm, mul_comm _ 2] at h

/-- Value (closed surfaces): when both ends of every annulus are glued, three times the number
of pants is twice the number of annuli, as for the `2g - 2` pants and `3g - 3` curves of a closed
surface of genus `g`. -/
theorem three_mul_card_pants_eq (G : PantsGluing) (h : ∀ j, G.IsInternalEdge j) :
    3 * Nat.card G.Pants = 2 * Nat.card G.Annuli := by
  have := G.finite_pants
  have := G.finite_annuli
  have hs : Function.Surjective G.glue := fun s => h s.1 s.2
  have hc := Nat.card_congr (Equiv.ofBijective G.glue ⟨G.glue_injective, hs⟩)
  rwa [Nat.card_prod, Nat.card_prod, Nat.card_fin, Nat.card_fin, mul_comm, mul_comm _ 2] at hc

/-- Example (genus two): two pairs of pants, three annuli, every annulus glued at both ends. -/
theorem genusTwo_card :
    Nat.card genusTwo.Pants = 2 ∧ Nat.card genusTwo.Annuli = 3 ∧
      ∀ j, genusTwo.IsInternalEdge j :=
  ⟨Nat.card_fin 2, Nat.card_fin 3, fun j e => ⟨(e, j), rfl⟩⟩

/-- Example (a surface with boundary): in the collared pair of pants no annulus is glued at both
ends; the three free ends are the boundary of the surface. -/
theorem collaredPants_not_isInternalEdge (j : Fin 3) : ¬ collaredPants.IsInternalEdge j := by
  intro h
  obtain ⟨p, hp⟩ := h 1
  have h01 : (0 : Fin 2) = 1 := congrArg Prod.snd hp
  exact absurd h01 (by decide)

/-- Exclusion: a single pair of pants cannot be glued to a single annulus: its three boundary
circles need three different ends. -/
theorem not_exists_card_pants_eq_one_card_annuli_eq_one :
    ¬ ∃ G : PantsGluing, Nat.card G.Pants = 1 ∧ Nat.card G.Annuli = 1 := by
  rintro ⟨G, h₁, h₂⟩
  have h := three_mul_card_pants_le G
  rw [h₁, h₂] at h
  exact absurd h (by norm_num)

/-- The gluing maps: the boundary circle `k` of a pair of pants is glued to its end of the
annulus by the identity of `S¹` or by complex conjugation, in the parametrisations of the
standard pair of pants. In the collared pair of pants the circles `0` and `1` are glued by
conjugation and the outer circle `2` by the identity. -/
theorem collaredPants_mk_boundary (θ : Circle)
    (h₀ : standardPantsBoundary 0 θ ∈ standardPants)
    (h₂ : standardPantsBoundary 2 θ ∈ standardPants) :
    (Quot.mk _ (.inl ⟨(), ⟨standardPantsBoundary 0 θ, h₀⟩⟩) : collaredPants.Surface) =
      Quot.mk _ (.inr ⟨(0 : Fin 3), (θ⁻¹, 0)⟩) ∧
    (Quot.mk _ (.inl ⟨(), ⟨standardPantsBoundary 2 θ, h₂⟩⟩) : collaredPants.Surface) =
      Quot.mk _ (.inr ⟨(2 : Fin 3), (θ, 0)⟩) := by
  constructor
  · exact Quot.sound ⟨0, 0, θ, rfl, rfl, rfl⟩
  · exact Quot.sound ⟨2, 0, θ, rfl, rfl, rfl⟩

/-- A point of a pair of pants that lies on none of the three boundary circles is
identified with no other point of the pieces. -/
theorem mk_inl_eq_iff (G : PantsGluing) (i : G.Pants) (z : standardPants)
    (hz : ∀ k θ, (z : ℂ) ≠ standardPantsBoundary k θ)
    (y : (Σ _ : G.Pants, standardPants) ⊕ (Σ _ : G.Annuli, Circle × unitInterval)) :
    (Quot.mk G.Rel (.inl ⟨i, z⟩) = Quot.mk G.Rel y) ↔ y = .inl ⟨i, z⟩ := by
  classical
  constructor
  · intro h
    let f : (Σ _ : G.Pants, standardPants) ⊕ (Σ _ : G.Annuli, Circle × unitInterval) → Prop :=
      fun x => x = .inl ⟨i, z⟩
    have hf : ∀ a b, G.Rel a b → f a = f b := by
      rintro (⟨i', z'⟩ | a) (b | ⟨j, q⟩) hab
      · exact hab.elim
      · obtain ⟨k, e, θ, -, hz', -⟩ := hab
        refine propext ⟨fun h' => ?_, fun h' => ?_⟩
        · have h'' : z' = z := by
            have := Sum.inl_injective h'
            exact eq_of_heq (Sigma.mk.inj this).2
          exact absurd (h'' ▸ hz') (hz k θ)
        · exact absurd h' Sum.inr_ne_inl
      · exact hab.elim
      · exact hab.elim
    have hfy : f (.inl ⟨i, z⟩) = f y := congrArg (Quot.lift f hf) h
    exact hfy.mp rfl
  · rintro rfl
    rfl

/-- In the surface of the genus two gluing the centres `0` of the two pairs of pants are
different points: the pieces are glued along their boundary circles only. -/
theorem genusTwo_mk_zero_ne :
    (Quot.mk _ (.inl ⟨(0 : Fin 2), ⟨0, StandardPantsSanity.zero_mem_standardPants⟩⟩) :
        genusTwo.Surface) ≠
      Quot.mk _ (.inl ⟨(1 : Fin 2), ⟨0, StandardPantsSanity.zero_mem_standardPants⟩⟩) := by
  intro h
  have h0 : ∀ (k : Fin 3) (θ : Circle), (0 : ℂ) ≠ standardPantsBoundary k θ := by
    intro k θ h'
    have hθ : ‖(θ : ℂ)‖ = 1 := Circle.norm_coe θ
    fin_cases k
    · have e : (0 : ℂ) = 1 / 2 - (θ : ℂ) / 4 := h'
      have h2 : (θ : ℂ) = 2 := by linear_combination (4 : ℂ) * e
      rw [h2] at hθ
      norm_num at hθ
    · have e : (0 : ℂ) = -(1 / 2) + (θ : ℂ) / 4 := h'
      have h2 : (θ : ℂ) = 2 := by linear_combination (-4 : ℂ) * e
      rw [h2] at hθ
      norm_num at hθ
    · have e : (0 : ℂ) = Complex.I * (θ : ℂ) := h'
      have h1 := congrArg norm e
      rw [norm_zero, norm_mul, Complex.norm_I, hθ] at h1
      norm_num at h1
  have := (mk_inl_eq_iff genusTwo (0 : Fin 2) ⟨0, StandardPantsSanity.zero_mem_standardPants⟩
    h0 _).1 h
  have h01 : (1 : Fin 2) = 0 := congrArg Sigma.fst (Sum.inl_injective this)
  exact absurd h01 (by decide)

/-- The surface of a gluing pattern is compact: it is a quotient of finitely many compact
pieces. -/
theorem compactSpace_surface (G : PantsGluing) : CompactSpace G.Surface := by
  have := G.finite_pants
  have := G.finite_annuli
  have : CompactSpace standardPants :=
    isCompact_iff_compactSpace.1 StandardPantsSanity.isCompact_standardPants
  exact Quot.compactSpace

/-- Example: the surface of a gluing pattern carries a pants decomposition, the identity. -/
def surfaceDecomposition (G : PantsGluing) : GluedPantsDecomposition G.Surface :=
  ⟨G, Homeomorph.refl _⟩

/-- A pants decomposition is a homeomorphism: it is transported along homeomorphisms of the
surface, and its pattern is kept. -/
theorem exists_gluing_eq_of_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (D : GluedPantsDecomposition X) :
    ∃ D' : GluedPantsDecomposition Y, D'.gluing = D.gluing :=
  ⟨⟨D.gluing, e.symm.trans D.homeomorph⟩, rfl⟩

/-- A surface with a pants decomposition is compact and non-empty. -/
theorem compactSpace_and_nonempty {X : Type*} [TopologicalSpace X]
    (D : GluedPantsDecomposition X) : CompactSpace X ∧ Nonempty X := by
  have := compactSpace_surface D.gluing
  have := D.gluing.nonempty_pants
  exact ⟨D.homeomorph.symm.compactSpace,
    ⟨D.homeomorph.symm (Quot.mk _ (.inl ⟨Classical.arbitrary D.gluing.Pants,
      ⟨0, StandardPantsSanity.zero_mem_standardPants⟩⟩))⟩⟩

/-- Exclusion: the real line has no pants decomposition (it is not compact), and neither has the
empty space. -/
theorem isEmpty_gluedPantsDecomposition_real :
    IsEmpty (GluedPantsDecomposition ℝ) ∧ IsEmpty (GluedPantsDecomposition Empty) :=
  ⟨⟨fun D => absurd (compactSpace_and_nonempty D).1 (not_compactSpace_iff.2 inferInstance)⟩,
    ⟨fun D => (compactSpace_and_nonempty D).2.elim Empty.elim⟩⟩

end PantsGluingSanity

end
