/-
Tests of coordinate data, stable coordinates and total intersection functions.
-/
import Canon.Skein.Surface.DehnThurstonCoordinate
import Canon.Lemmas.Skein.PantsDiagramEnds
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Order.IntermediateValue

noncomputable section

open Set Filter Topology DehnThurston

namespace SkeinDehnThurstonCoordinateSanity

/-! ### Coordinate data -/

/-- Two pairs of pants joined along three annuli: the closed surface of genus two with the
theta graph as dual graph. -/
abbrev thetaGluing : PantsGluing where
  Pants := Fin 2
  Annuli := Fin 3
  glue := Prod.swap
  glue_injective := Prod.swap_injective

/-- The genus two surface as its own gluing datum. -/
abbrev thetaDatum : GluedPantsDecomposition thetaGluing.Surface :=
  ⟨thetaGluing, Homeomorph.refl _⟩

/-- The genus two surface with the theta graph is a coordinate datum. -/
theorem isCoordinateDatum_theta : thetaDatum.IsCoordinateDatum :=
  ⟨fun j e ↦ ⟨(e, j), rfl⟩,
    fun _ _ ↦ Relation.ReflTransGen.single ⟨0, 0, rfl⟩,
    fun _ _ _ h ↦ h⟩

/-- One pair of pants with three collars: a surface with boundary. -/
abbrev onePantsGluing : PantsGluing where
  Pants := Unit
  Annuli := Fin 3
  glue p := (p.2, 0)
  glue_injective _ _ h := Prod.ext (Subsingleton.elim _ _) (congrArg Prod.fst h)

/-- A pair of pants with boundary is no coordinate datum. -/
theorem not_isCoordinateDatum_onePants :
    ¬ (⟨onePantsGluing, Homeomorph.refl _⟩ :
      GluedPantsDecomposition onePantsGluing.Surface).IsCoordinateDatum := by
  rintro ⟨h, -, -⟩
  obtain ⟨p, hp⟩ := h 0 1
  exact absurd (congrArg Prod.snd hp) (by decide : (0 : Fin 2) ≠ 1)

/-- Two disjoint copies of the genus two surface. -/
abbrev twoThetaGluing : PantsGluing where
  Pants := Bool × Fin 2
  Annuli := Bool × Fin 3
  glue p := ((p.1.1, p.2), p.1.2)
  glue_injective := by
    rintro ⟨⟨b, i⟩, k⟩ ⟨⟨b', i'⟩, k'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    rfl

/-- A disconnected surface is no coordinate datum. -/
theorem not_isCoordinateDatum_twoTheta :
    ¬ (⟨twoThetaGluing, Homeomorph.refl _⟩ :
      GluedPantsDecomposition twoThetaGluing.Surface).IsCoordinateDatum := by
  rintro ⟨-, h, -⟩
  have key : ∀ p, Relation.ReflTransGen (fun a b : Bool × Fin 2 ↦
      ∃ k l, (twoThetaGluing.glue (a, k)).1 = (twoThetaGluing.glue (b, l)).1) (false, 0) p →
      p.1 = false := by
    intro p hp
    induction hp with
    | refl => rfl
    | tail _ hab ih =>
      obtain ⟨k, l, hkl⟩ := hab
      exact (congrArg Prod.fst hkl).symm.trans ih
  exact absurd (key (true, 0) (h (false, 0) (true, 0))) (by decide)

/-- The dumbbell: each of two pairs of pants has two boundary circles glued to one annulus. -/
abbrev dumbbellGluing : PantsGluing where
  Pants := Fin 2
  Annuli := Fin 3
  glue p := (![![0, 0, 2], ![1, 1, 2]] p.1 p.2, ![![0, 1, 0], ![0, 1, 1]] p.1 p.2)
  glue_injective := by decide

/-- A dual graph with a loop at a vertex is no coordinate datum. -/
theorem not_isCoordinateDatum_dumbbell :
    ¬ (⟨dumbbellGluing, Homeomorph.refl _⟩ :
      GluedPantsDecomposition dumbbellGluing.Surface).IsCoordinateDatum := by
  rintro ⟨-, -, h⟩
  exact absurd (@h 0 0 1 rfl) (by decide)

/-! ### Weighted sums and affine tails -/

/-- Two components with the intersection numbers `2` and `5` and the coordinates `3` and `7`
have the weighted sum `41`. -/
theorem isWeightedSum_two :
    IsWeightedSum (univ : Set Bool) (fun b ↦ cond b 2 5)
      (fun b (x : ℤ) ↦ x = cond b 3 7) 41 := by
  refine ⟨fun b ↦ cond b 2 5, fun b ↦ cond b 3 7, fun b _ ↦ ⟨by cases b <;> rfl, fun _ ↦ rfl⟩, ?_⟩
  rw [finsum_mem_univ, finsum_eq_sum_of_fintype]
  rfl

/-- Two components with the intersection numbers `2` and `5` and the coordinates `3` and `7`
have no other weighted sum. -/
theorem eq_of_isWeightedSum_two {μ : ℤ}
    (h : IsWeightedSum (univ : Set Bool) (fun b ↦ cond b 2 5)
      (fun b (x : ℤ) ↦ x = cond b 3 7) μ) : μ = 41 := by
  obtain ⟨m, w, hmw, rfl⟩ := h
  have ht := hmw true (mem_univ _)
  have hf := hmw false (mem_univ _)
  have hmt : m true = 2 := by
    have : ((2 : ℕ) : ℕ∞) = (m true : ℕ∞) := ht.1
    exact_mod_cast this.symm
  have hmf : m false = 5 := by
    have : ((5 : ℕ) : ℕ∞) = (m false : ℕ∞) := hf.1
    exact_mod_cast this.symm
  have hwt : w true = 3 := ht.2 (by omega)
  have hwf : w false = 7 := hf.2 (by omega)
  rw [finsum_mem_univ, finsum_eq_sum_of_fintype, Fintype.sum_bool, hmt, hmf, hwt, hwf]
  norm_num

/-- An infinite intersection number has no weighted sum. -/
theorem not_isWeightedSum_top (μ : ℤ) :
    ¬ IsWeightedSum (univ : Set Unit) (fun _ ↦ ⊤) (fun _ (_ : ℤ) ↦ True) μ := by
  rintro ⟨m, w, h, -⟩
  exact (ENat.natCast_ne_top _) (h () trivial).1.symm

/-- The sequence `6 k + 5`, which is exceptional for `k < 4`, has slope `6` and intercept `5`. -/
theorem isAffineTail_six_five :
    IsAffineTail (fun k (x : ℤ) ↦ 4 ≤ k → x = 6 * k + 5) 6 5 :=
  eventually_atTop.2 ⟨0, fun k _ _ ↦ by simp [mul_comm]⟩

/-- The slope and the intercept of an affine sequence are not interchanged. -/
theorem not_isAffineTail_five_six :
    ¬ IsAffineTail (fun k (x : ℤ) ↦ x = 6 * k + 5) 5 6 := by
  intro h
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  have h1 := hN (N + 2) (by omega)
  simp only [nsmul_eq_mul] at h1
  push_cast at h1
  omega

/-- A condition which holds only for even `k` gives no affine tail. -/
theorem not_isAffineTail_even :
    ¬ IsAffineTail (fun k (x : ℤ) ↦ Even k ∧ x = 0) 0 0 := by
  intro h
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  have h1 := (hN N le_rfl).1
  have h2 := (hN (N + 1) (by omega)).1
  exact Nat.even_add_one.1 h2 h1

/-! ### The handedness of a family of twists -/

/-- The annulus as a space. -/
abbrev Band : Type := Circle × unitInterval

/-- The full twist of the annulus. -/
def bandTwist : Band ≃ₜ Band where
  toFun p := (p.1 * Circle.exp (2 * Real.pi * (p.2 : ℝ)), p.2)
  invFun p := (p.1 * (Circle.exp (2 * Real.pi * (p.2 : ℝ)))⁻¹, p.2)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- A chart around the point `(1, 1/2)` of the annulus, positively oriented when read as angle
then height: the height runs along the circle and the angle against the segment. -/
def bandPoint (_ : Unit) (θ s : ℝ) : Band :=
  if |θ| < 1 / 12 then (Circle.exp (s - 1 / 2), Set.projIcc 0 1 zero_le_one (1 / 2 - θ))
  else (1, 0)

/-- The core of the annulus. -/
def bandCore : Set Band := {p | (p.2 : ℝ) = 1 / 2}

/-- The right-handed twist of the annulus is a twist family. -/
theorem isTwistFamily_bandTwist : IsTwistFamily {bandCore} bandPoint bandTwist := by
  refine ⟨fun _ ↦ id, fun _ ↦ IsEmbedding.id, fun o o' h ↦
    absurd (Subsingleton.elim o o') h, fun o ↦ ?_, fun o ↦ ⟨(), 1, 0, 1 / 12, by norm_num,
      fun u _ τ hτ ↦ ?_⟩, fun _ _ _ ↦ rfl, fun x hx ↦ absurd (hx ⟨bandCore, rfl⟩)
      (not_not_intro ⟨x, rfl⟩)⟩
  · rw [image_id]
    exact o.2.symm
  · have : |0 - τ| < 1 / 12 := by rw [zero_sub, abs_neg, abs_lt]; exact ⟨hτ.1, hτ.2⟩
    rw [bandPoint, if_pos this]
    simp

/-- The left-handed twist of the annulus is no twist family for the same chart. -/
theorem not_isTwistFamily_bandTwist_symm :
    ¬ IsTwistFamily {bandCore} bandPoint bandTwist.symm := by
  rintro ⟨e, he, -, hcore, hn, htw, -⟩
  obtain ⟨j, c, φ, ε, hε, hchart⟩ := hn ⟨bandCore, rfl⟩
  have hφ : |φ| < 1 / 12 := by
    by_contra hφ
    set δ := min ε 1 / 2 with hδ
    have hδ0 : 0 < δ := by positivity
    have hδε : δ < ε := by have := min_le_left ε 1; linarith
    have h0 := hchart 0 ⟨by linarith, hε⟩ 0 ⟨by linarith, hε⟩
    have h1 := hchart δ ⟨by linarith, hδε⟩ 0 ⟨by linarith, hε⟩
    simp only [bandPoint, sub_zero, if_neg hφ] at h0 h1
    have h2 := congrArg Prod.fst ((he _).injective (h1.trans h0.symm))
    simp only [Circle.exp_zero, mul_one] at h2
    have h3 : Circle.exp δ = Circle.exp 0 := by
      rw [Circle.exp_zero]
      exact mul_left_cancel (a := c) (h2.trans (mul_one c).symm)
    have hδ1 : δ ≤ 1 / 2 := by have := min_le_right ε 1; linarith
    have := Circle.exp_injOn_Icc (a := 0) (b := 1) (by linarith [Real.pi_gt_three])
      ⟨hδ0.le, by linarith⟩ ⟨le_rfl, zero_le_one⟩ h3
    linarith
  have hφ0 : φ = 0 := by
    have h0 := hchart 0 ⟨by linarith, hε⟩ 0 ⟨by linarith, hε⟩
    have hmem : e ⟨bandCore, rfl⟩ (c * Circle.exp 0, Set.projIcc 0 1 zero_le_one (1 / 2 + 0)) ∈
        bandCore := by
      refine (hcore ⟨bandCore, rfl⟩).subset ⟨_, ?_, rfl⟩
      rw [add_zero, mem_ofPred_eq, Set.projIcc_of_mem _ (by norm_num)]
    rw [h0] at hmem
    simp only [bandPoint, sub_zero, if_pos hφ, bandCore, mem_ofPred_eq] at hmem
    rw [Set.projIcc_of_mem _ (by constructor <;> linarith [abs_lt.1 hφ |>.1, abs_lt.1 hφ |>.2])]
      at hmem
    linarith
  subst hφ0
  set τ := min (ε / 16) (1 / 256) with hτdef
  have hτ0 : 0 < τ := by positivity
  have hτε : τ ≤ ε / 16 := min_le_left _ _
  have hτ1 : τ ≤ 1 / 256 := min_le_right _ _
  have hπ : Real.pi < 4 := Real.pi_lt_four
  have hπ0 := Real.pi_pos
  have hu : 4 * Real.pi * τ ∈ Ioo (-ε) ε := ⟨by nlinarith, by nlinarith⟩
  have hτm : τ ∈ Ioo (-ε) ε := ⟨by linarith, by linarith⟩
  have hval : ∀ u ∈ Ioo (-ε) ε,
      e ⟨bandCore, rfl⟩ (c * Circle.exp u, Set.projIcc 0 1 zero_le_one (1 / 2 + τ)) =
        (Circle.exp u, Set.projIcc 0 1 zero_le_one (1 / 2 + τ)) := by
    intro u hu
    have h12 : |(0 : ℝ) - τ| < 1 / 12 := by rw [zero_sub, abs_neg, abs_of_pos hτ0]; linarith
    rw [hchart u hu τ hτm, bandPoint, if_pos h12]
    simp
  set t := Set.projIcc 0 1 zero_le_one (1 / 2 + τ) with htdef
  have ht : (t : ℝ) = 1 / 2 + τ := by
    rw [htdef, Set.projIcc_of_mem _ ⟨by linarith, by linarith⟩]
  have hz : ∀ z, bandTwist.symm (bandTwist.symm (e ⟨bandCore, rfl⟩ (z, t))) =
      e ⟨bandCore, rfl⟩ (z * Circle.exp (4 * Real.pi * τ), t) := by
    intro z
    rw [htw, htw]
    congr 2
    rw [mul_assoc, ← Circle.exp_add, ht, show 2 * Real.pi * (1 / 2 + τ) + 2 * Real.pi * (1 / 2 + τ)
      = 4 * Real.pi * τ + 2 * Real.pi by ring, Circle.exp_add, Circle.exp_two_pi, mul_one]
  have h1 := hz c
  rw [show c = c * Circle.exp 0 by simp, hval 0 ⟨by linarith, hε⟩,
    mul_assoc, ← Circle.exp_add, zero_add, hval _ hu] at h1
  have h2 := congrArg Prod.fst h1
  change Circle.exp 0 * (Circle.exp (2 * Real.pi * (t : ℝ)))⁻¹ *
    (Circle.exp (2 * Real.pi * (t : ℝ)))⁻¹ = Circle.exp (4 * Real.pi * τ) at h2
  rw [Circle.exp_zero, one_mul, ← mul_inv_rev, ← Circle.exp_add, ← Circle.exp_neg, ht,
    show -(2 * Real.pi * (1 / 2 + τ) + 2 * Real.pi * (1 / 2 + τ))
      = -(4 * Real.pi * τ) + -(2 * Real.pi) by ring, Circle.exp_add, Circle.exp_neg (2 * Real.pi),
    Circle.exp_two_pi, inv_one, mul_one] at h2
  have := Circle.exp_injOn_Icc (a := -(1 : ℝ)) (b := 1) (by linarith [Real.pi_gt_three])
    ⟨by nlinarith, by nlinarith⟩ ⟨by nlinarith, by nlinarith⟩ h2
  nlinarith

/-- The threshold of a sublevel of the sector is `1`, and the value `1` is allowed. -/
theorem mem_sectorSublevel_length_one :
    ((fun _ ↦ 1, fun _ ↦ 0) : (Unit → ℝ) × (Unit → ℝ)) ∈
        sectorSublevel (fun x : (Unit → ℝ) × (Unit → ℝ) ↦ x.1 ()) ∧
      ((fun _ ↦ 2, fun _ ↦ 0) : (Unit → ℝ) × (Unit → ℝ)) ∉
        sectorSublevel (fun x : (Unit → ℝ) × (Unit → ℝ) ↦ x.1 ()) := by
  refine ⟨⟨⟨fun _ ↦ zero_le_one, fun _ _ ↦ le_rfl⟩, le_rfl⟩, ?_⟩
  rintro ⟨-, h⟩
  norm_num at h

/-- A point with a negative length lies in no sublevel of the sector. -/
theorem notMem_sectorSublevel_neg :
    ((fun _ ↦ -1, fun _ ↦ 0) : (Unit → ℝ) × (Unit → ℝ)) ∉
      sectorSublevel (fun x : (Unit → ℝ) × (Unit → ℝ) ↦ x.1 ()) :=
  fun hx ↦ absurd (hx.1.1 ()) (by norm_num)

/-! ### Coordinates and stable coordinates -/

variable {X : Type*} [TopologicalSpace X] {D : GluedPantsDecomposition X}

/-- The elementary multicurve of `v` has the coordinates `v`. -/
theorem hasCoordinates_dehnMulticurve {v : (D.gluing.Annuli → ℕ) × (D.gluing.Annuli → ℤ)}
    (hv : v ∈ D.gluing.dehnParameters) :
    D.HasCoordinates (D.dehnMulticurve v) (D.toIntCoordinate v) :=
  ⟨v, hv, rfl, fun _ ↦ Homeomorph.refl X, continuous_snd, rfl,
    ⟨∅, isCompact_empty, fun _ _ _ ↦ rfl⟩, image_id _⟩

/-- The pants diagram of lengths zero is empty. -/
theorem pantsDiagram_zero : pantsDiagram (0 : Fin 3 → ℕ) = ∅ := by
  unfold pantsDiagram
  dsimp only
  rw [if_neg, if_pos]
  · simp
  all_goals decide

/-- The elementary multicurve of length and twist zero is empty. -/
theorem dehnMulticurve_zero : D.dehnMulticurve 0 = ∅ := by
  have hG : D.gluing.dehnMulticurve 0 = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro _ ⟨x, hx, -⟩
    rcases x with ⟨i, z⟩ | ⟨j, a⟩
    · have hx' : (z : ℂ) ∈ elementaryPantsMulticurve (0 : Fin 3 → ℕ) := hx
      obtain ⟨_, ⟨y, hy, -⟩, -⟩ := hx'
      have he : (![(0 : Fin 3 → ℕ) 2, (0 : Fin 3 → ℕ) 1, (0 : Fin 3 → ℕ) 0]) = 0 := by decide
      rw [he, pantsDiagram_zero] at hy
      exact hy
    · have hx' : a ∈ elementaryAnnulusMulticurve 0 0 := hx
      simp [elementaryAnnulusMulticurve] at hx'
  rw [GluedPantsDecomposition.dehnMulticurve, hG, preimage_empty]

/-- Zero lengths and twists are admissible. -/
theorem zero_mem_dehnParameters : 0 ∈ D.gluing.dehnParameters :=
  ⟨fun _ ↦ ⟨0, rfl⟩, fun _ _ ↦ le_rfl, fun _ _ ↦ rfl⟩

/-- The empty diagram has the coordinates zero. -/
theorem hasCoordinates_empty : D.HasCoordinates ∅ 0 := by
  have h := hasCoordinates_dehnMulticurve (D := D) zero_mem_dehnParameters
  rwa [dehnMulticurve_zero] at h

/-- No other coordinates describe the empty diagram. -/
theorem eq_zero_of_hasCoordinates_empty
    {x : (D.gluing.Annuli → ℤ) × (D.gluing.Annuli → ℤ)} (h : D.HasCoordinates ∅ x) : x = 0 := by
  obtain ⟨v, hv, rfl, g, -, -, -, hg⟩ := h
  rw [image_empty] at hg
  have key : ∀ j, v.1 j = 0 ∧ v.2 j = 0 := by
    intro j
    by_contra hj
    have hne : (elementaryAnnulusMulticurve (v.1 j) (v.2 j)).Nonempty := by
      rw [elementaryAnnulusMulticurve]
      split_ifs with h0
      · have ht : 0 < (v.2 j).toNat := by
          have h1 := hv.2.1 j h0
          have h2 : v.2 j ≠ 0 := fun h2 ↦ hj ⟨h0, h2⟩
          omega
        refine ⟨((1 : Circle), ⟨((0 : ℕ) + 1 : ℝ) / ((v.2 j).toNat + 1), by positivity, ?_⟩),
          mem_iUnion.2 ⟨⟨0, ht⟩, trivial, rfl⟩⟩
        rw [div_le_one (by positivity)]
        simp
      · exact ⟨_, mem_iUnion.2 ⟨⟨0, Nat.pos_of_ne_zero h0⟩, ⟨0, rfl⟩⟩⟩
    obtain ⟨a, ha⟩ := hne
    have hmem : D.homeomorph.symm (Quot.mk _ (.inr ⟨j, a⟩)) ∈ D.dehnMulticurve v := by
      show D.homeomorph (D.homeomorph.symm _) ∈ D.gluing.dehnMulticurve v
      rw [Homeomorph.apply_symm_apply]
      exact ⟨_, ha, rfl⟩
    rw [← hg] at hmem
    exact hmem
  exact Prod.ext (funext fun j ↦ by simp [GluedPantsDecomposition.toIntCoordinate, (key j).1])
    (funext fun j ↦ by simp [GluedPantsDecomposition.toIntCoordinate, (key j).2])

/-- The intersection number of the empty set with anything is zero. -/
theorem geometricIntersection_empty (o : Set X) :
    Surface.geometricIntersection ∅ o = 0 := by
  have hr : ∀ s : Set X, Surface.IsotopicWithCompactSupport s s := fun s ↦
    ⟨fun _ ↦ Homeomorph.refl X, continuous_snd, rfl, ⟨∅, isCompact_empty, fun _ _ _ ↦ rfl⟩,
      image_id _⟩
  rw [← nonpos_iff_eq_zero]
  exact iInf_le_of_le ∅ (iInf_le_of_le o (iInf_le_of_le (hr ∅) (iInf_le_of_le (hr o) (by simp))))

/-! ### The model multicurves -/

section Model

open scoped Real

/-- The gluing identifies no interior point of an annulus with another point. -/
theorem mk_mem_image_mk_iff {G : PantsGluing}
    {S : Set ((Σ _ : G.Pants, standardPants) ⊕ (Σ _ : G.Annuli, Circle × unitInterval))}
    {j : G.Annuli} {z : Circle} {s : unitInterval} (h0 : s ≠ 0) (h1 : s ≠ 1) :
    Quot.mk G.Rel (.inr ⟨j, z, s⟩) ∈ Quot.mk G.Rel '' S ↔ .inr ⟨j, z, s⟩ ∈ S := by
  refine ⟨?_, fun h ↦ ⟨_, h, rfl⟩⟩
  rintro ⟨x, hx, he⟩
  have key : ∀ a b, Relation.EqvGen G.Rel a b →
      (a = .inr ⟨j, z, s⟩ ↔ b = .inr ⟨j, z, s⟩) := by
    intro a b hab
    induction hab with
    | rel a b h =>
      rcases a with ⟨i, w⟩ | a <;> rcases b with b | ⟨i', q⟩ <;> try exact h.elim
      obtain ⟨k, e, θ, -, -, rfl⟩ := h
      refine iff_of_false (by simp) fun hb ↦ ?_
      simp only [Sum.inr.injEq, Sigma.mk.injEq] at hb
      obtain ⟨rfl, hb⟩ := hb
      have hs := congrArg Prod.snd (eq_of_heq hb)
      simp only at hs
      split_ifs at hs
      · exact h0 hs.symm
      · exact h1 hs.symm
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ i₁ i₂ => exact i₁.trans i₂
  exact (key _ _ (Quot.eqvGen_exact he)).2 rfl ▸ hx

/-- The height `1/2` lies in the unit interval. -/
theorem half_mem : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num

/-- A point at height `1/2` of the annulus `j` is on a multicurve exactly when it is on the
piece of the multicurve in that annulus. -/
theorem annulusPoint_mem_dehnMulticurve_iff
    (v : (D.gluing.Annuli → ℕ) × (D.gluing.Annuli → ℤ)) (j : D.gluing.Annuli) (θ : ℝ) :
    D.annulusPoint j θ (1 / 2) ∈ D.dehnMulticurve v ↔
      (Circle.exp θ, (⟨1 / 2, half_mem⟩ : unitInterval)) ∈
        elementaryAnnulusMulticurve (v.1 j) (v.2 j) := by
  show D.homeomorph (D.homeomorph.symm _) ∈ D.gluing.dehnMulticurve v ↔ _
  rw [Homeomorph.apply_symm_apply, projIcc_of_mem _ half_mem]
  exact mk_mem_image_mk_iff (fun h ↦ by simpa using congrArg Subtype.val h)
    fun h ↦ by simpa using congrArg Subtype.val h

/-- The pants curve of an annulus is its middle circle. -/
theorem coreCurve_eq_middle (j : D.gluing.Annuli) :
    D.coreCurve j = range fun θ ↦ D.annulusPoint j θ (1 / 2) := by
  classical
  refine Subset.antisymm (fun x hx ↦ ?_) ?_
  · obtain ⟨p, hp, hpx⟩ := hx
    rcases p with ⟨i, w⟩ | ⟨i, z, s⟩
    · have hw : (w : ℂ) ∈ elementaryPantsMulticurve (0 : Fin 3 → ℕ) := hp
      obtain ⟨_, ⟨y, hy, -⟩, -⟩ := hw
      have he : (![(0 : Fin 3 → ℕ) 2, (0 : Fin 3 → ℕ) 1, (0 : Fin 3 → ℕ) 0]) = 0 := by decide
      rw [he, pantsDiagram_zero] at hy
      exact hy.elim
    · have hp' : (z, s) ∈ elementaryAnnulusMulticurve 0 ((Pi.single j 1 : _ → ℤ) i) := hp
      rcases eq_or_ne i j with rfl | hij
      · simp only [Pi.single_eq_same, elementaryAnnulusMulticurve, if_true, mem_iUnion] at hp'
        obtain ⟨k, -, hk⟩ := hp'
        have hk' : (s : ℝ) = 1 / 2 := by
          have : (k : ℕ) = 0 := by
            have h1 := k.isLt
            simp only [Pi.single_eq_same] at h1
            omega
          rw [hk, this]; norm_num
        refine ⟨Complex.arg z, D.homeomorph.injective ?_⟩
        show D.homeomorph (D.homeomorph.symm _) = _
        rw [Homeomorph.apply_symm_apply, ← hpx,
          Circle.exp_arg, projIcc_of_mem _ half_mem,
          show (⟨1 / 2, half_mem⟩ : unitInterval) = s from Subtype.ext hk'.symm]
      · rw [Pi.single_eq_of_ne hij, elementaryAnnulusMulticurve, if_pos rfl, mem_iUnion] at hp'
        exact hp'.choose.elim0
  · rintro _ ⟨θ, rfl⟩
    refine (annulusPoint_mem_dehnMulticurve_iff _ j θ).2 ?_
    simp only [Pi.zero_apply, Pi.single_eq_same, elementaryAnnulusMulticurve, if_true, mem_iUnion]
    exact ⟨⟨0, by norm_num⟩, trivial, by norm_num⟩

/-- The angles of the marked points are strictly increasing. -/
theorem strictMono_markingAngle {m : ℕ} (hm : m ≠ 0) : StrictMono (markingAngle m) := by
  intro a b hab
  have hmR : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hmZ : (0 : ℤ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hr : ∀ c : ℤ, (0 : ℝ) ≤ ((c % m : ℤ) : ℝ) ∧ ((c % m : ℤ) : ℝ) + 1 ≤ m := fun c ↦ by
    have h1 := Int.emod_nonneg c hmZ.ne'
    have h2 := Int.emod_lt_of_pos c hmZ
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  have hq : a / m ≤ b / m := Int.ediv_le_ediv hmZ hab.le
  simp only [markingAngle]
  rcases hq.eq_or_lt with hq | hq
  · have : a % m < b % m := by
      have ha := Int.emod_add_mul_ediv a m
      have hb := Int.emod_add_mul_ediv b m
      rw [hq] at ha
      omega
    have : ((a % m : ℤ) : ℝ) < ((b % m : ℤ) : ℝ) := by exact_mod_cast this
    rw [hq]
    gcongr
  · have hq' : ((a / m : ℤ) : ℝ) + 1 ≤ ((b / m : ℤ) : ℝ) := by exact_mod_cast hq
    have h1 : π / 8 * (2 * ((a % m : ℤ) : ℝ) + 1 - m) / m ≤ π / 8 := by
      rw [div_le_iff₀ hmR]; nlinarith [(hr a).2, Real.pi_pos]
    have h2 : -(π / 8) ≤ π / 8 * (2 * ((b % m : ℤ) : ℝ) + 1 - m) / m := by
      rw [le_div_iff₀ hmR]; nlinarith [(hr b).1, Real.pi_pos]
    nlinarith [Real.pi_pos]

/-- One full turn of the marked points adds `2π`. -/
theorem markingAngle_add_length {m : ℕ} (hm : m ≠ 0) (a : ℤ) :
    markingAngle m (a + m) = markingAngle m a + 2 * π := by
  have hmZ : (m : ℤ) ≠ 0 := by exact_mod_cast hm
  rw [markingAngle, markingAngle, Int.add_emod_right, Int.add_ediv_of_dvd_right dvd_rfl,
    Int.ediv_self hmZ]
  push_cast; ring

/-- An elementary multicurve of length `m ≠ 0` at the annulus `j` crosses the middle circle of
that annulus in exactly `m` points, whatever its twist. -/
theorem ncard_dehnMulticurve_inter_coreCurve
    (v : (D.gluing.Annuli → ℕ) × (D.gluing.Annuli → ℤ)) {j : D.gluing.Annuli}
    (hj : v.1 j ≠ 0) : (D.dehnMulticurve v ∩ D.coreCurve j).ncard = v.1 j := by
  set m := v.1 j with hm
  set β : ℤ → ℝ := fun k ↦ (markingAngle m k + markingAngle m (k + v.2 j)) / 2 with hβ
  have hmono : StrictMono β := fun a b hab ↦ by
    have h1 := strictMono_markingAngle hj hab
    have h2 := strictMono_markingAngle hj (show a + v.2 j < b + v.2 j by omega)
    simp only [hβ]; linarith
  have hper : ∀ a, β (a + m) = β a + 2 * π := fun a ↦ by
    simp only [hβ, markingAngle_add_length hj, show a + m + v.2 j = a + v.2 j + m by ring]
    ring
  have hset : D.dehnMulticurve v ∩ D.coreCurve j =
      range fun k : Fin m ↦ D.annulusPoint j (β k) (1 / 2) := by
    rw [coreCurve_eq_middle]
    ext x
    refine ⟨?_, ?_⟩
    · rintro ⟨hx, θ, rfl⟩
      rw [annulusPoint_mem_dehnMulticurve_iff, ← hm, elementaryAnnulusMulticurve, if_neg hj,
        mem_iUnion] at hx
      obtain ⟨k, s, hs⟩ := hx
      simp only [Prod.mk.injEq] at hs
      refine ⟨k, ?_⟩
      have he : Circle.exp (β k) = Circle.exp θ := by
        rw [← hs.1, hs.2]
        congr 1
        simp only [hβ]
        ring
      simp only [GluedPantsDecomposition.annulusPoint, he]
    · rintro ⟨k, rfl⟩
      refine ⟨?_, β k, rfl⟩
      rw [annulusPoint_mem_dehnMulticurve_iff, ← hm, elementaryAnnulusMulticurve, if_neg hj,
        mem_iUnion]
      refine ⟨k, ⟨1 / 2, half_mem⟩, ?_⟩
      simp only [Prod.mk.injEq, and_true, hβ]
      congr 1
      ring
  rw [hset, ncard_range_of_injective, Nat.card_eq_fintype_card, Fintype.card_fin]
  intro k l hkl
  have h1 := congrArg D.homeomorph hkl
  simp only [GluedPantsDecomposition.annulusPoint, Homeomorph.apply_symm_apply,
    projIcc_of_mem _ half_mem] at h1
  have h2 := (mk_mem_image_mk_iff (S := {Sum.inr ⟨j, Circle.exp (β l), ⟨1 / 2, half_mem⟩⟩})
    (fun h ↦ by simpa using congrArg Subtype.val h)
    (fun h ↦ by simpa using congrArg Subtype.val h)).1 ⟨_, rfl, h1.symm⟩
  simp only [mem_singleton_iff, Sum.inr.injEq, Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq,
    true_and, and_true] at h2
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 h2
  have hper' : ∀ (n : ℤ) (a : ℤ), β (a + n * m) = β a + n * (2 * π) := by
    intro n
    induction n using Int.induction_on with
    | zero => intro a; simp
    | succ i ih =>
      intro a
      rw [show a + ((i : ℤ) + 1) * m = a + i * m + m by ring, hper, ih]; push_cast; ring
    | pred i ih =>
      intro a
      have h := hper (a + (-(i : ℤ) - 1) * m)
      rw [show a + (-(i : ℤ) - 1) * m + m = a + (-(i : ℤ)) * m by ring, ih] at h
      push_cast at h ⊢; linarith
  have h3 : ((k : ℕ) : ℤ) = (l : ℕ) + n * m := hmono.injective (by rw [hn, hper'])
  have hk := k.isLt
  have hl := l.isLt
  apply Fin.ext
  rcases lt_trichotomy n 0 with hn0 | rfl | hn0
  · nlinarith
  · omega
  · nlinarith

end Model

/-- The stable coordinate of the empty diagram is `(0, 0)`. -/
theorem isStableCoordinate_empty {h : X ≃ₜ X} (hD : D.IsCoordinateDatum)
    (hh : D.IsOmegaTwist h) : D.IsStableCoordinate ∅ (0, 0) := by
  refine ⟨hD, ⟨0, hasCoordinates_empty⟩, ⟨0, 0, fun o _ ↦ ⟨?_, fun h0 ↦ absurd rfl h0⟩, ?_⟩,
    ⟨h, hh⟩, fun _ _ ↦ Eventually.of_forall fun k ↦ ?_⟩
  · simpa using geometricIntersection_empty o
  · simp
  · simpa using hasCoordinates_empty

/-- No other pair is a stable coordinate of the empty diagram. -/
theorem eq_zero_of_isStableCoordinate_empty
    {μη : ((D.gluing.Annuli → ℤ) × (D.gluing.Annuli → ℤ)) ×
      ((D.gluing.Annuli → ℤ) × (D.gluing.Annuli → ℤ))}
    (hst : D.IsStableCoordinate ∅ μη) : μη = (0, 0) := by
  obtain ⟨-, -, -, ⟨h, hh⟩, htail⟩ := hst
  obtain ⟨N, hN⟩ := eventually_atTop.1 (htail h hh)
  have h1 : N • μη.1 + μη.2 = 0 := by
    have := hN N le_rfl
    simp only [image_empty] at this
    exact eq_zero_of_hasCoordinates_empty this
  have h2 : (N + 1) • μη.1 + μη.2 = 0 := by
    have := hN (N + 1) (by omega)
    simp only [image_empty] at this
    exact eq_zero_of_hasCoordinates_empty this
  have h3 : μη.1 = 0 := by
    rw [succ_nsmul, add_right_comm, h1, zero_add] at h2
    exact h2
  refine Prod.ext h3 ?_
  simpa [h3] using h1

/-- A diagram which the twists fix and which misses every component of `Ω` up to isotopy has
slope zero and its own coordinates as intercept. -/
theorem isStableCoordinate_of_disjoint {h : X ≃ₜ X} {α : Set X}
    {x : (D.gluing.Annuli → ℤ) × (D.gluing.Annuli → ℤ)} (hD : D.IsCoordinateDatum)
    (hh : D.IsOmegaTwist h) (hx : D.HasCoordinates α x)
    (hI : ∀ o ∈ D.omegaComponents, Surface.geometricIntersection α o = 0)
    (hfix : ∀ g, D.IsOmegaTwist g → g '' α = α) :
    D.IsStableCoordinate α (0, x) := by
  have hk : ∀ g : X ≃ₜ X, D.IsOmegaTwist g → ∀ k, (⇑g)^[k] '' α = α := by
    intro g hg k
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ', image_comp, ih, hfix g hg]
  refine ⟨hD, ⟨x, hx⟩, ⟨0, 0, fun o ho ↦ ⟨by simpa using hI o ho, fun h0 ↦ absurd rfl h0⟩,
    by simp⟩, ⟨h, hh⟩, fun g hg ↦ Eventually.of_forall fun k ↦ ?_⟩
  simp only [hk g hg k]
  simpa using hx

/-- On every core the twist is half a turn, so it keeps the boundary `Ω` in place. -/
theorem image_omegaCurves {h : X ≃ₜ X} (hh : D.IsOmegaTwist h) :
    h '' D.omegaCurves = D.omegaCurves := by
  obtain ⟨e, -, -, hcore, -, htw, -⟩ := hh
  have hsub : ∀ o : D.omegaComponents, o.1 ⊆ D.omegaCurves := fun o ↦ by
    obtain ⟨y, -, hy⟩ := o.2
    rw [← hy]
    exact connectedComponentIn_subset _ _
  have hcov : ∀ x ∈ D.omegaCurves, ∃ o : D.omegaComponents, x ∈ o.1 := fun x hx ↦
    ⟨⟨_, mem_image_of_mem _ hx⟩, mem_connectedComponentIn hx⟩
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨o, ho⟩ := hcov x hx
    rw [← hcore o] at ho
    obtain ⟨⟨z, t⟩, ht, rfl⟩ := ho
    refine hsub o ?_
    rw [← hcore o, htw]
    exact ⟨(z * Circle.exp (2 * Real.pi * (t : ℝ)), t), ht, rfl⟩
  · intro x hx
    obtain ⟨o, ho⟩ := hcov x hx
    rw [← hcore o] at ho
    obtain ⟨⟨z, t⟩, ht, rfl⟩ := ho
    refine ⟨e o (z * (Circle.exp (2 * Real.pi * (t : ℝ)))⁻¹, t), hsub o ?_, ?_⟩
    · rw [← hcore o]
      exact ⟨(z * (Circle.exp (2 * Real.pi * (t : ℝ)))⁻¹, t), ht, rfl⟩
    · rw [htw, inv_mul_cancel_right]

/-- The boundary `Ω` consists of admissible elementary curves of length `2`. -/
theorem omega_mem_dehnParameters (hD : D.IsCoordinateDatum) :
    (fun _ ↦ 2, 0) ∈ D.gluing.dehnParameters :=
  ⟨fun _ ↦ ⟨3, rfl⟩, fun _ _ ↦ le_rfl, fun j hj ↦ absurd (hD.1 j) hj⟩

/-- The stable coordinate of `Ω` has slope zero and intercept lengths `2` and twists `0`. -/
theorem isStableCoordinate_omegaCurves {h : X ≃ₜ X} (hD : D.IsCoordinateDatum)
    (hh : D.IsOmegaTwist h)
    (hI : ∀ o ∈ D.omegaComponents, Surface.geometricIntersection D.omegaCurves o = 0) :
    D.IsStableCoordinate D.omegaCurves (0, (fun _ ↦ 2, 0)) :=
  isStableCoordinate_of_disjoint hD hh
    (hasCoordinates_dehnMulticurve (omega_mem_dehnParameters hD)) hI fun _ ↦ image_omegaCurves

/-- The identity is no twist about `Ω` when `Ω` is not empty. -/
theorem not_isOmegaTwist_refl (hΩ : D.omegaCurves.Nonempty) :
    ¬ D.IsOmegaTwist (Homeomorph.refl X) := by
  rintro ⟨e, he, -, -, -, htw, -⟩
  obtain ⟨x, hx⟩ := hΩ
  have h1 := congrArg Prod.fst ((he ⟨_, mem_image_of_mem _ hx⟩).injective
    (htw ⟨_, mem_image_of_mem _ hx⟩ 1 ⟨1 / 2, by norm_num, by norm_num⟩))
  simp only [one_mul] at h1
  have h2 := congrArg (fun z : Circle ↦ (z : ℂ)) h1.symm
  simp [Circle.coe_exp] at h2
  rw [show (2 * (Real.pi : ℂ) * 2⁻¹ * Complex.I) = Real.pi * Complex.I by ring,
    Complex.exp_pi_mul_I] at h2
  norm_num at h2

/-- On every annulus `Ω` crosses the middle at the angle `π / 16`, inside the window, and at
that height its two strands are vertical. -/
theorem annulusPoint_mem_omegaCurves (j : D.gluing.Annuli) (s : ℝ) :
    D.annulusPoint j (Real.pi / 16) s ∈ D.omegaCurves := by
  show D.homeomorph (D.homeomorph.symm _) ∈ D.gluing.dehnMulticurve _
  rw [Homeomorph.apply_symm_apply]
  refine ⟨_, ?_, rfl⟩
  show (Circle.exp (Real.pi / 16), Set.projIcc 0 1 zero_le_one s) ∈ elementaryAnnulusMulticurve 2 0
  simp only [elementaryAnnulusMulticurve, two_ne_zero, if_false, mem_iUnion]
  refine ⟨1, Set.projIcc 0 1 zero_le_one s, ?_⟩
  have ha : markingAngle 2 (1 : ℤ) = Real.pi / 16 := by
    norm_num [markingAngle]
    ring
  simp only [Fin.val_one, Nat.cast_one, add_zero, ha]
  congr 2
  ring

/-- The identity is no twist about `Ω` on the genus two surface. -/
theorem not_isOmegaTwist_refl_theta :
    ¬ thetaDatum.IsOmegaTwist (Homeomorph.refl _) :=
  not_isOmegaTwist_refl ⟨_, annulusPoint_mem_omegaCurves (0 : Fin 3) 0⟩

/-! ### The pieces of the elementary multicurves -/

/-- The elementary multicurve of `v` meets every pair of pants in the elementary multicurve of the
three lengths there: the arcs in the pairs of pants and in the annuli match along the seams. -/
theorem pants_mem_dehnMulticurve_iff {v : (D.gluing.Annuli → ℕ) × (D.gluing.Annuli → ℤ)}
    (hv : v ∈ D.gluing.dehnParameters) (i : D.gluing.Pants) (z : standardPants) :
    D.homeomorph.symm (Quot.mk _ (.inl ⟨i, z⟩)) ∈ D.dehnMulticurve v ↔
      (z : ℂ) ∈ elementaryPantsMulticurve fun k ↦ v.1 (D.gluing.glue (i, k)).1 := by
  show D.homeomorph (D.homeomorph.symm _) ∈ D.gluing.dehnMulticurve v ↔ _
  rw [Homeomorph.apply_symm_apply]
  exact PantsGluing.mk_mem_dehnMulticurve_iff hv _

/-- The elementary multicurve of `v` crosses the boundary circle `k` of the pair of pants `i` in
the marked points, as many as the length of the annulus glued there. -/
theorem boundary_mem_dehnMulticurve_iff {v : (D.gluing.Annuli → ℕ) × (D.gluing.Annuli → ℤ)}
    (hv : v ∈ D.gluing.dehnParameters) (i : D.gluing.Pants) (k : Fin 3) (z : standardPants)
    (θ : Circle) (hz : (z : ℂ) = standardPantsBoundary k θ) :
    D.homeomorph.symm (Quot.mk _ (.inl ⟨i, z⟩)) ∈ D.dehnMulticurve v ↔
      θ ∈ markingSet (v.1 (D.gluing.glue (i, k)).1) := by
  rw [pants_mem_dehnMulticurve_iff hv, hz]
  exact standardPantsBoundary_mem_elementaryPantsMulticurve_iff (hv.1 i) k θ

/-- The arc of the lengths `1, 1, 0` joins the end on the outer circle with the end on the left
circle, and the diagram has no end on the right circle. -/
theorem pantsDiagram_one_one_zero :
    JoinedIn (pantsDiagram ![1, 1, 0]) (pantsEnd ![1, 1, 0] 0 0) (pantsEnd ![1, 1, 0] 1 0) ∧
      ∀ z, ‖z - 2‖ = 1 → z ∉ pantsDiagram ![1, 1, 0] := by
  refine ⟨(joinedIn_pantsDiagram (n := ![1, 1, 0]) (by decide) (by decide) (by decide)
    (by decide)).1 0 (by decide), fun z hz h ↦ ?_⟩
  obtain ⟨m, hm, -⟩ := (hasEnds_pantsDiagram (n := ![1, 1, 0]) (by decide) 2 z hz).1 h
  exact absurd hm (Nat.not_lt_zero m)

/-! ### Uniqueness and translation of stable coordinates -/

/-- Where coordinates are unique, a diagram has at most one stable coordinate. -/
theorem eq_of_isStableCoordinate {α : Set X}
    (hν : ∀ β x y, D.HasCoordinates β x → D.HasCoordinates β y → x = y)
    {μη μη' : ((D.gluing.Annuli → ℤ) × (D.gluing.Annuli → ℤ)) ×
      ((D.gluing.Annuli → ℤ) × (D.gluing.Annuli → ℤ))}
    (hst : D.IsStableCoordinate α μη) (hst' : D.IsStableCoordinate α μη') : μη = μη' := by
  obtain ⟨-, -, ⟨m, w, hmw, hμ⟩, ⟨h, hh⟩, htail⟩ := hst
  obtain ⟨-, -, ⟨m', w', hmw', hμ'⟩, -, htail'⟩ := hst'
  have h1 : μη.1 = μη'.1 := by
    rw [hμ, hμ']
    refine finsum_mem_congr rfl fun o ho ↦ ?_
    have hm : m o = m' o := by exact_mod_cast (hmw o ho).1.symm.trans (hmw' o ho).1
    rw [← hm]
    by_cases h0 : m o = 0
    · simp [h0]
    · rw [hν o _ _ ((hmw o ho).2 h0) ((hmw' o ho).2 (hm ▸ h0))]
  obtain ⟨k, hk, hk'⟩ := ((htail h hh).and (htail' h hh)).exists
  refine Prod.ext h1 (add_left_cancel (a := k • μη.1) ?_)
  rw [hν _ _ _ hk hk', h1]

/-- A diagram which meets a single component `o` of `Ω` has the slope `I(α, o)` times the
coordinates of `o`, so the slope vanishes only with one of the two. -/
theorem slope_eq_smul {α o : Set X}
    (hν : ∀ β x y, D.HasCoordinates β x → D.HasCoordinates β y → x = y)
    {μ η ω : (D.gluing.Annuli → ℤ) × (D.gluing.Annuli → ℤ)} {n : ℕ}
    (hst : D.IsStableCoordinate α (μ, η)) (ho : o ∈ D.omegaComponents)
    (hω : D.HasCoordinates o ω) (hn : Surface.geometricIntersection α o = n)
    (h0 : ∀ o' ∈ D.omegaComponents, o' ≠ o → Surface.geometricIntersection α o' = 0) :
    μ = n • ω := by
  classical
  obtain ⟨-, -, ⟨m, w, hmw, hμ⟩, -⟩ := hst
  rw [show μ = ∑ᶠ o' ∈ D.omegaComponents, m o' • w o' from hμ,
    finsum_eq_single _ o fun o' hne ↦ ?_, finsum_eq_if, if_pos ho]
  · have hm : m o = n := by exact_mod_cast (hmw o ho).1.symm.trans hn
    rw [hm]
    by_cases hn0 : n = 0
    · simp [hn0]
    · rw [hν o _ _ ((hmw o ho).2 (hm.symm ▸ hn0)) hω]
  · rw [finsum_eq_if]
    refine ite_eq_right_iff.2 fun ho' ↦ ?_
    have hm : m o' = 0 := by exact_mod_cast (hmw o' ho').1.symm.trans (h0 o' ho' hne)
    simp [hm]

/-- One application of the twist raises the intercept by the slope: the iterates which define
the stable coordinate are those of the twist, not of its inverse. -/
theorem isAffineTail_image {h : X ≃ₜ X} {α : Set X}
    {μ η : (D.gluing.Annuli → ℤ) × (D.gluing.Annuli → ℤ)}
    (hst : D.IsStableCoordinate α (μ, η)) (hh : D.IsOmegaTwist h) :
    IsAffineTail (fun k ↦ D.HasCoordinates ((⇑h)^[k] '' (h '' α))) μ (μ + η) := by
  obtain ⟨-, -, -, -, htail⟩ := hst
  refine ((tendsto_add_atTop_nat 1).eventually (htail h hh)).mono fun k hk ↦ ?_
  show D.HasCoordinates ((⇑h)^[k] '' (h '' α)) (k • μ + (μ + η))
  rw [← image_comp, ← Function.iterate_succ, ← add_assoc, ← succ_nsmul]
  exact hk

/-- The stable coordinate does not depend on the choice of the twist: every composite of
right-handed twists about the components of `Ω` gives the coordinates `k • μ + η`. -/
theorem isAffineTail_of_isOmegaTwist {h h' : X ≃ₜ X} {α : Set X}
    {μ η : (D.gluing.Annuli → ℤ) × (D.gluing.Annuli → ℤ)}
    (hst : D.IsStableCoordinate α (μ, η)) (hh : D.IsOmegaTwist h) (hh' : D.IsOmegaTwist h') :
    ∀ᶠ k in atTop, D.HasCoordinates ((⇑h)^[k] '' α) (k • μ + η) ∧
      D.HasCoordinates ((⇑h')^[k] '' α) (k • μ + η) :=
  (hst.2.2.2.2 h hh).and (hst.2.2.2.2 h' hh')

/-! ### Piecewise rational linear functions -/

/-- The value of a linear form in one pair of variables. -/
theorem rationalForm_unit (c : (Unit → ℚ) × (Unit → ℚ)) (x : (Unit → ℝ) × (Unit → ℝ)) :
    rationalForm c x = c.1 () * x.1 () + c.2 () * x.2 () := by
  simp [rationalForm, finsum_unique]

/-- The sum of the twist's absolute value and the length is piecewise rational linear. -/
theorem isPiecewiseRationalLinear_add_abs :
    IsPiecewiseRationalLinear fun x : (Unit → ℝ) × (Unit → ℝ) ↦ x.1 () + |x.2 ()| := by
  refine ⟨by fun_prop, 1, fun _ ↦ (0, 1), fun _ h ↦ ?_, fun x hx ↦ ?_⟩
  · have := congrFun (congrArg Prod.snd h) ()
    simp at this
  · set S := {y : (Unit → ℝ) × (Unit → ℝ) | ∀ i : Fin 1,
      rationalForm ((fun _ : Fin 1 ↦ ((0, 1) : (Unit → ℚ) × (Unit → ℚ))) i) y ≠ 0}
    have hne : ∀ y ∈ S, y.2 () ≠ 0 := fun y hy ↦ by
      have := hy 0
      simpa [rationalForm_unit] using this
    have hc : IsPreconnected ((fun y : (Unit → ℝ) × (Unit → ℝ) ↦ y.2 ()) ''
        connectedComponentIn S x) :=
      isPreconnected_connectedComponentIn.image _ (by fun_prop : Continuous _).continuousOn
    have hxm : x ∈ connectedComponentIn S x := mem_connectedComponentIn hx
    have hz : ∀ y ∈ connectedComponentIn S x, ¬ (y.2 () < 0 ∧ 0 < x.2 ()) ∧
        ¬ (0 < y.2 () ∧ x.2 () < 0) := by
      refine fun y hy ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · obtain ⟨z, hz, hz0⟩ := hc.ordConnected.out ⟨y, hy, rfl⟩ ⟨x, hxm, rfl⟩
          ⟨h.1.le, h.2.le⟩
        exact hne z (connectedComponentIn_subset _ _ hz) hz0
      · obtain ⟨z, hz, hz0⟩ := hc.ordConnected.out ⟨x, hxm, rfl⟩ ⟨y, hy, rfl⟩
          ⟨h.2.le, h.1.le⟩
        exact hne z (connectedComponentIn_subset _ _ hz) hz0
    rcases (hne x hx).lt_or_gt with hlt | hlt
    · refine ⟨(1, -1), fun y hy ↦ ?_⟩
      have hy0 : y.2 () ≤ 0 := not_lt.1 fun h ↦ (hz y hy).2 ⟨h, hlt⟩
      simp [rationalForm_unit, abs_of_nonpos hy0]
    · refine ⟨(1, 1), fun y hy ↦ ?_⟩
      have hy0 : 0 ≤ y.2 () := not_lt.1 fun h ↦ (hz y hy).1 ⟨h, hlt⟩
      simp [rationalForm_unit, abs_of_nonneg hy0]

/-- Multiplication of the length by `√2` is linear and not rational, so it is not piecewise
rational linear. -/
theorem not_isPiecewiseRationalLinear_sqrt_two :
    ¬ IsPiecewiseRationalLinear fun x : (Unit → ℝ) × (Unit → ℝ) ↦ √2 * x.1 () := by
  rintro ⟨-, N, c, hc, hcomp⟩
  obtain ⟨q, hq⟩ := Set.Infinite.exists_notMem_finset (Set.infinite_univ (α := ℚ))
      (Finset.univ.image fun i ↦ -(c i).1 () / (c i).2 ())
  have hx : ((fun _ ↦ 1, fun _ ↦ (q : ℝ)) : (Unit → ℝ) × (Unit → ℝ)) ∈
      {y | ∀ i, rationalForm (c i) y ≠ 0} := by
    intro i h
    rw [rationalForm_unit] at h
    have h' : (c i).1 () + (c i).2 () * q = 0 := by
      have : (((c i).1 () + (c i).2 () * q : ℚ) : ℝ) = 0 := by push_cast; linarith
      exact_mod_cast this
    by_cases h2 : (c i).2 () = 0
    · refine hc i (Prod.ext (funext fun _ ↦ ?_) (funext fun _ ↦ h2))
      simpa [h2] using h'
    · exact hq.2 (Finset.mem_image.2 ⟨i, Finset.mem_univ _, by field_simp; linarith⟩)
  obtain ⟨a, ha⟩ := hcomp _ hx
  have h := ha _ (mem_connectedComponentIn hx)
  simp only [rationalForm_unit, mul_one] at h
  exact irrational_sqrt_two ⟨a.1 () + a.2 () * q, by push_cast; linarith⟩

/-- A function which jumps across the line of twist zero is not piecewise rational linear,
although it is linear on either side. -/
theorem not_isPiecewiseRationalLinear_jump :
    ¬ IsPiecewiseRationalLinear fun x : (Unit → ℝ) × (Unit → ℝ) ↦
      if 0 < x.2 () then x.1 () else 0 := by
  rintro ⟨hc, -⟩
  have h : Continuous fun t : ℝ ↦ if 0 < t then (1 : ℝ) else 0 :=
    hc.comp (f := fun t : ℝ ↦ (((fun _ : Unit ↦ (1 : ℝ)), fun _ : Unit ↦ t) :
      (Unit → ℝ) × (Unit → ℝ))) (by fun_prop)
  obtain ⟨t, ht⟩ := intermediate_value_univ (0 : ℝ) 1 h
    (show (1 / 2 : ℝ) ∈ Icc _ _ by norm_num)
  simp only at ht
  split_ifs at ht <;> norm_num at ht

/-! ### Total intersection functions and their regions -/

variable {P : D.gluing.Annuli × Fin 3 → Set X}
  {h : (D.gluing.Annuli → ℝ) × (D.gluing.Annuli → ℝ) → ℝ}

/-- A total intersection function vanishes at the empty diagram. -/
theorem apply_zero (hh : D.IsTotalIntersectionFunction P h) : h (0, 0) = 0 := by
  obtain ⟨m, hm, hs⟩ := hh.2.2 0 zero_mem_dehnParameters
  rw [dehnMulticurve_zero] at hs
  simp only [geometricIntersection_empty, finsum_zero] at hs
  have h0 : m = 0 := by exact_mod_cast hs.symm
  have he : h (0, 0) = (m : ℝ) := by
    rw [← hm]
    congr 1
    exact Prod.ext (funext fun _ ↦ by simp) (funext fun _ ↦ by simp)
  rw [he, h0, Nat.cast_zero]

/-- The constant `1` is no total intersection function. -/
theorem not_isTotalIntersectionFunction_one :
    ¬ D.IsTotalIntersectionFunction P fun _ ↦ 1 :=
  fun hh ↦ one_ne_zero (apply_zero hh)

/-- Two total intersection functions of one family agree at the coordinates of every diagram. -/
theorem eq_on_dehnParameters {h' : (D.gluing.Annuli → ℝ) × (D.gluing.Annuli → ℝ) → ℝ}
    (hh : D.IsTotalIntersectionFunction P h) (hh' : D.IsTotalIntersectionFunction P h')
    {v : (D.gluing.Annuli → ℕ) × (D.gluing.Annuli → ℤ)} (hv : v ∈ D.gluing.dehnParameters) :
    h (fun j ↦ (v.1 j : ℝ), fun j ↦ (v.2 j : ℝ)) =
      h' (fun j ↦ (v.1 j : ℝ), fun j ↦ (v.2 j : ℝ)) := by
  obtain ⟨m, hm, hs⟩ := hh.2.2 v hv
  obtain ⟨m', hm', hs'⟩ := hh'.2.2 v hv
  rw [hm, hm', show m = m' by exact_mod_cast hs.symm.trans hs']

/-- The origin lies in the region. -/
theorem zero_mem_intersectionRegion (hh : D.IsTotalIntersectionFunction P h) :
    ((0, 0) : (D.gluing.Annuli → ℝ) × (D.gluing.Annuli → ℝ)) ∈ intersectionRegion hh :=
  ⟨⟨le_rfl, fun _ _ ↦ le_rfl⟩, by rw [apply_zero hh]; norm_num⟩

/-- The region lies in the infinite sector. -/
theorem intersectionRegion_subset (hh : D.IsTotalIntersectionFunction P h) :
    intersectionRegion hh ⊆ infiniteSector D.gluing.Annuli := fun _ hx ↦ hx.1

/-- A point with a negative length is outside the region, whatever the value of `h` there. -/
theorem notMem_intersectionRegion_neg (hh : D.IsTotalIntersectionFunction P h)
    (j : D.gluing.Annuli) :
    ((fun _ ↦ -1, 0) : (D.gluing.Annuli → ℝ) × (D.gluing.Annuli → ℝ)) ∉ intersectionRegion hh :=
  fun hx ↦ absurd (hx.1.1 j) (by norm_num)

/-- A diagram lies in the region exactly when its intersection numbers with the family add up
to at most `1`. -/
theorem coordinates_mem_intersectionRegion_iff (hh : D.IsTotalIntersectionFunction P h)
    {v : (D.gluing.Annuli → ℕ) × (D.gluing.Annuli → ℤ)} (hv : v ∈ D.gluing.dehnParameters) :
    ((fun j ↦ (v.1 j : ℝ)), fun j ↦ (v.2 j : ℝ)) ∈ intersectionRegion hh ↔
      ∑ᶠ i, Surface.geometricIntersection (D.dehnMulticurve v) (P i) ≤ 1 := by
  obtain ⟨m, hm, hs⟩ := hh.2.2 v hv
  have hQ : ((fun j ↦ (v.1 j : ℝ)), fun j ↦ (v.2 j : ℝ)) ∈ infiniteSector D.gluing.Annuli :=
    ⟨fun j ↦ Nat.cast_nonneg _, fun j hj ↦ by
      show (0 : ℝ) ≤ (v.2 j : ℝ)
      exact_mod_cast hv.2.1 j (Nat.cast_eq_zero.1 hj)⟩
  rw [hs]
  simp only [intersectionRegion, sectorSublevel, mem_ofPred_eq, hm, hQ, true_and, Nat.cast_le_one]

/-- A linear form is homogeneous. -/
theorem rationalForm_smul {ι : Type*} [Finite ι] (c : (ι → ℚ) × (ι → ℚ)) (t : ℝ)
    (x : (ι → ℝ) × (ι → ℝ)) : rationalForm c (t • x) = t * rationalForm c x := by
  have := Fintype.ofFinite ι
  simp only [rationalForm, finsum_eq_sum_of_fintype, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
    smul_eq_mul, mul_add, Finset.mul_sum]
  exact congrArg₂ _ (Finset.sum_congr rfl fun i _ ↦ by ring)
    (Finset.sum_congr rfl fun i _ ↦ by ring)

/-- Finitely many nonzero linear forms are simultaneously nonzero near every point. -/
theorem dense_rationalForm_ne_zero {ι : Type*} [Finite ι] {N : ℕ}
    (c : Fin N → (ι → ℚ) × (ι → ℚ)) (hc : ∀ i, c i ≠ 0) :
    Dense {y : (ι → ℝ) × (ι → ℝ) | ∀ i, rationalForm (c i) y ≠ 0} := by
  have := Fintype.ofFinite ι
  classical
  induction N with
  | zero => convert dense_univ; simp
  | succ N ih =>
    have hsplit : {y : (ι → ℝ) × (ι → ℝ) | ∀ i, rationalForm (c i) y ≠ 0} =
        {y | ∀ i : Fin N, rationalForm (c i.succ) y ≠ 0} ∩ {y | rationalForm (c 0) y ≠ 0} := by
      ext y
      simp [Fin.forall_fin_succ, and_comm]
    rw [hsplit]
    have hcont : Continuous fun y : (ι → ℝ) × (ι → ℝ) ↦ rationalForm (c 0) y := by
      simp only [rationalForm, finsum_eq_sum_of_fintype]
      fun_prop
    refine (ih _ fun i ↦ hc i.succ).inter_of_isOpen_right (fun y ↦ ?_)
      (isOpen_ne.preimage hcont)
    obtain ⟨d, hd⟩ : ∃ d, rationalForm (c 0) d ≠ 0 := by
      refine ⟨(fun i ↦ ((c 0).1 i : ℝ), fun i ↦ ((c 0).2 i : ℝ)), fun h ↦ hc 0 ?_⟩
      simp only [rationalForm, finsum_eq_sum_of_fintype] at h
      rw [add_eq_zero_iff_of_nonneg (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)
        (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _),
        Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_self_nonneg _,
        Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_self_nonneg _] at h
      exact Prod.ext (funext fun i ↦ by simpa using h.1 i) (funext fun i ↦ by simpa using h.2 i)
    by_cases hy : rationalForm (c 0) y = 0
    · have hlim : Tendsto (fun t : ℝ ↦ y + t • d) (𝓝[≠] 0) (𝓝 y) :=
        (Continuous.tendsto' (by fun_prop) 0 y (by simp)).mono_left nhdsWithin_le_nhds
      refine mem_closure_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun t ht ↦ ?_)
      have : rationalForm (c 0) (y + t • d) = t * rationalForm (c 0) d := by
        rw [← rationalForm_smul]
        simp only [rationalForm, finsum_eq_sum_of_fintype] at hy ⊢
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
        linarith
      show rationalForm (c 0) (y + t • d) ≠ 0
      rw [this]
      exact mul_ne_zero ht hd
    · exact subset_closure hy

/-- A piecewise rational linear function is linear along every ray from the origin. -/
theorem apply_smul_of_pos {ι : Type*} [Finite ι] {f : (ι → ℝ) × (ι → ℝ) → ℝ}
    (hf : IsPiecewiseRationalLinear f) {t : ℝ} (ht : 0 < t) (x : (ι → ℝ) × (ι → ℝ)) :
    f (t • x) = t * f x := by
  obtain ⟨hcont, N, c, hc, hlin⟩ := hf
  refine congrFun (Continuous.ext_on (dense_rationalForm_ne_zero c hc)
    (f := fun y ↦ f (t • y)) (g := fun y ↦ t * f y) (by fun_prop) (by fun_prop)
    fun y hy ↦ ?_) x
  obtain ⟨a, ha⟩ := hlin y hy
  have hsub : (fun s : ℝ ↦ s • y) '' Ioi 0 ⊆
      connectedComponentIn {z | ∀ i, rationalForm (c i) z ≠ 0} y := by
    refine (isPreconnected_Ioi.image _ (by fun_prop : Continuous _).continuousOn)
      |>.subset_connectedComponentIn ⟨1, mem_Ioi.2 one_pos, one_smul ℝ y⟩ ?_
    rintro _ ⟨s, hs, rfl⟩ i
    rw [rationalForm_smul]
    exact mul_ne_zero (ne_of_gt hs) (hy i)
  show f (t • y) = t * f y
  rw [ha _ (hsub ⟨t, ht, rfl⟩), ha y (mem_connectedComponentIn hy), rationalForm_smul]

/-- For every `k ≥ 0` only finitely many diagrams have coordinates in the `k`-fold dilate of the
region: the family determines each of them by intersection numbers which are at most `k`. -/
theorem finite_coordinates_inter_smul (hh : D.IsTotalIntersectionFunction P h) {k : ℝ}
    (hk : 0 ≤ k) :
    {v | v ∈ D.gluing.dehnParameters ∧
      ((fun j ↦ (v.1 j : ℝ)), fun j ↦ (v.2 j : ℝ)) ∈
        (fun x ↦ k • x) '' intersectionRegion hh}.Finite := by
  have := D.gluing.finite_annuli
  rcases hk.eq_or_lt with rfl | hk
  · refine (Set.finite_singleton 0).subset ?_
    rintro v ⟨-, x, -, hx⟩
    simp only [zero_smul] at hx
    refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)
    · simpa using (congrFun (congrArg Prod.fst hx) j).symm
    · simpa using (congrFun (congrArg Prod.snd hx) j).symm
  refine Set.Finite.of_finite_image ?_ (hh.1.2.2.2.mono fun v hv ↦ hv.1)
  refine (Set.Finite.pi' fun _ : D.gluing.Annuli × Fin 3 ↦
    (Set.finite_Iic ⌊k⌋₊).image (Nat.cast : ℕ → ℕ∞)).subset ?_
  rintro _ ⟨v, ⟨hv, x, hxQ, hx⟩, rfl⟩ i
  obtain ⟨m, hm, hsum⟩ := hh.2.2 v hv
  have hle : (m : ℝ) ≤ k := by
    have hxk : k • x = ((fun j ↦ (v.1 j : ℝ)), fun j ↦ (v.2 j : ℝ)) := hx
    rw [← hm, ← hxk, apply_smul_of_pos hh.2.1 hk]
    exact mul_le_of_le_one_right hk.le hxQ.2
  have hi : Surface.geometricIntersection (D.dehnMulticurve v) (P i) ≤ (m : ℕ∞) := by
    have := Fintype.ofFinite (D.gluing.Annuli × Fin 3)
    rw [← hsum, finsum_eq_sum_of_fintype]
    exact Finset.single_le_sum
      (f := fun i' ↦ Surface.geometricIntersection (D.dehnMulticurve v) (P i'))
      (fun _ _ ↦ bot_le) (Finset.mem_univ i)
  obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.natCast_ne_top m) hi)
  refine ⟨a, Nat.le_floor ?_, ha⟩
  have : a ≤ m := by rw [← ha] at hi; exact_mod_cast hi
  exact le_trans (by exact_mod_cast this) hle

/-! ### The parts of the two notions in models -/

/-- The twist of a stable coordinate is right-handed about `Ω`, in the sense in which the twist
of the model annulus is right-handed and its inverse is not. -/
theorem isStableCoordinate_rightHanded :
    (∀ {X : Type} [TopologicalSpace X] {D : GluedPantsDecomposition X} {α : Set X}
        {μη : ((D.gluing.Annuli → ℤ) × (D.gluing.Annuli → ℤ)) ×
          ((D.gluing.Annuli → ℤ) × (D.gluing.Annuli → ℤ))},
        D.IsStableCoordinate α μη → ∃ h, IsTwistFamily D.omegaComponents D.annulusPoint h) ∧
      IsTwistFamily {bandCore} bandPoint bandTwist ∧
      ¬ IsTwistFamily {bandCore} bandPoint bandTwist.symm :=
  ⟨fun hst ↦ hst.2.2.2.1, isTwistFamily_bandTwist, not_isTwistFamily_bandTwist_symm⟩

/-- The dumbbell, whose dual graph has loops, is no coordinate datum and so has no stable
coordinates. -/
theorem not_isStableCoordinate_dumbbell :
    ¬ (⟨dumbbellGluing, Homeomorph.refl _⟩ :
        GluedPantsDecomposition dumbbellGluing.Surface).IsCoordinateDatum ∧
      ∀ α μη, ¬ (⟨dumbbellGluing, Homeomorph.refl _⟩ :
        GluedPantsDecomposition dumbbellGluing.Surface).IsStableCoordinate α μη :=
  ⟨not_isCoordinateDatum_dumbbell, fun _ _ hst ↦ not_isCoordinateDatum_dumbbell hst.1⟩

/-- The slope of a stable coordinate is weighted by the intersection numbers: with the numbers
`2`, `5` and the coordinates `3`, `7` such a slope is `41`. -/
theorem isStableCoordinate_slope_weighted :
    (∀ {X : Type} [TopologicalSpace X] {D : GluedPantsDecomposition X} {α : Set X}
        {μη : ((D.gluing.Annuli → ℤ) × (D.gluing.Annuli → ℤ)) ×
          ((D.gluing.Annuli → ℤ) × (D.gluing.Annuli → ℤ))},
        D.IsStableCoordinate α μη →
          IsWeightedSum D.omegaComponents (Surface.geometricIntersection α) D.HasCoordinates
            μη.1) ∧
      IsWeightedSum (univ : Set Bool) (fun b ↦ cond b 2 5)
        (fun b (x : ℤ) ↦ x = cond b 3 7) 41 :=
  ⟨fun hst ↦ hst.2.2.1, isWeightedSum_two⟩

/-- A total intersection function is continuous on its region, and a function which jumps across
the line of twist zero is not piecewise rational linear. -/
theorem continuousOn_intersectionRegion :
    (∀ {X : Type} [TopologicalSpace X] {D : GluedPantsDecomposition X}
        {P : D.gluing.Annuli × Fin 3 → Set X}
        {h : (D.gluing.Annuli → ℝ) × (D.gluing.Annuli → ℝ) → ℝ}
        (hh : D.IsTotalIntersectionFunction P h), ContinuousOn h (intersectionRegion hh)) ∧
      ¬ IsPiecewiseRationalLinear fun x : (Unit → ℝ) × (Unit → ℝ) ↦
        if 0 < x.2 () then x.1 () else 0 :=
  ⟨fun hh ↦ hh.2.1.1.continuousOn, not_isPiecewiseRationalLinear_jump⟩

/-- The value of a total intersection function on its region is at most `1`; in the model with
one length this allows the length `1` and excludes the length `2`. -/
theorem intersectionRegion_threshold :
    (∀ {X : Type} [TopologicalSpace X] {D : GluedPantsDecomposition X}
        {P : D.gluing.Annuli × Fin 3 → Set X}
        {h : (D.gluing.Annuli → ℝ) × (D.gluing.Annuli → ℝ) → ℝ}
        (hh : D.IsTotalIntersectionFunction P h), ∀ x ∈ intersectionRegion hh, h x ≤ 1) ∧
      ((fun _ ↦ 1, fun _ ↦ 0) : (Unit → ℝ) × (Unit → ℝ)) ∈
        sectorSublevel (fun x : (Unit → ℝ) × (Unit → ℝ) ↦ x.1 ()) ∧
      ((fun _ ↦ 2, fun _ ↦ 0) : (Unit → ℝ) × (Unit → ℝ)) ∉
        sectorSublevel (fun x : (Unit → ℝ) × (Unit → ℝ) ↦ x.1 ()) :=
  ⟨fun _ _ hx ↦ hx.2, mem_sectorSublevel_length_one⟩

/-- The pants curves of a determining family are the middle circles of the annuli, so a diagram
with coordinates in the region meets each middle circle at most once up to isotopy. -/
theorem intersectionRegion_middle_circles :
    (∀ {X : Type} [TopologicalSpace X] {D : GluedPantsDecomposition X} (j : D.gluing.Annuli),
        D.coreCurve j = range fun θ ↦ D.annulusPoint j θ (1 / 2)) ∧
      ∀ {X : Type} [TopologicalSpace X] {D : GluedPantsDecomposition X}
        {P : D.gluing.Annuli × Fin 3 → Set X}
        {h : (D.gluing.Annuli → ℝ) × (D.gluing.Annuli → ℝ) → ℝ}
        (hh : D.IsTotalIntersectionFunction P h)
        {v : (D.gluing.Annuli → ℕ) × (D.gluing.Annuli → ℤ)}, v ∈ D.gluing.dehnParameters →
        ((fun j ↦ (v.1 j : ℝ)), fun j ↦ (v.2 j : ℝ)) ∈ intersectionRegion hh → ∀ j,
          Surface.geometricIntersection (D.dehnMulticurve v)
            (range fun θ ↦ D.annulusPoint j θ (1 / 2)) ≤ 1 := by
  refine ⟨fun j ↦ coreCurve_eq_middle j, fun {X} _ {D P h} hh {v} hv hQ j ↦ ?_⟩
  have := D.gluing.finite_annuli
  have := Fintype.ofFinite (D.gluing.Annuli × Fin 3)
  have hle := (coordinates_mem_intersectionRegion_iff hh hv).1 hQ
  rw [finsum_eq_sum_of_fintype] at hle
  rw [← coreCurve_eq_middle, ← hh.1.2.1 j]
  exact le_trans (Finset.single_le_sum
    (f := fun i ↦ Surface.geometricIntersection (D.dehnMulticurve v) (P i))
    (fun _ _ ↦ bot_le) (Finset.mem_univ (j, (0 : Fin 3)))) hle

end SkeinDehnThurstonCoordinateSanity
end
