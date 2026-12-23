import Canon.Braid.Homological.HalfTwist
import Canon.Topology.ConfigurationSpace.Maps
import Mathlib.Topology.Homotopy.Path

/-!
# The mapping class of a motion of the punctures of the disc

A braid in the open unit disc is a path of ordered configurations of `n` points that starts and ends
at the same set of punctures. An isotopy of the disc that carries the punctures along the path ends
at a homeomorphism of the punctured disc, whose mapping class depends only on the homotopy class of
the path. This identifies the braid group with the mapping class group of the punctured disc.

## Main definitions

* `Published3.halfTurn i b σ`: two neighbouring punctures exchange places by half a turn.
* `Published3.IsMotionClass γ φ`: `φ` is the mapping class of the motion `γ`.
* `Published3.motionClass q`: the mapping class of a homotopy class of motions of the standard
  punctures.
-/

open Metric

namespace Published3

variable {n : ℕ}

/-- The standard punctures have different coordinates. -/
theorem standardCoord_injective (n : ℕ) : Function.Injective (Braid.standardCoord n) :=
  fun j k h => by
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [Braid.standardCoord, Braid.standardCoord, div_left_inj' hn] at h
    exact_mod_cast (by linarith : (j : ℝ) = k)

/-- The `n` standard punctures of the unit disc in the order `σ`: the point with the label `k` is
the puncture `σ k`. -/
noncomputable def standardConfig (σ : Equiv.Perm (Fin n)) :
    TopCat.configurationSpace (Fin n) (ball (0 : ℂ) 1) :=
  ⟨fun k => ⟨(Braid.standardCoord n (σ k) : ℂ), by
      rw [mem_ball_zero_iff, Complex.norm_real]
      exact Braid.abs_standardCoord_lt (σ k).isLt⟩,
    fun _ _ h => σ.injective (Fin.ext (standardCoord_injective n
      (Complex.ofReal_injective (congrArg Subtype.val h))))⟩

/-- The standard puncture `j` after a turn of the punctures `i` and `i + 1` by the angle `θ` about
their midpoint; the other punctures rest. -/
noncomputable def turned (i : Fin (n - 1)) (θ : ℝ) (j : Fin n) : ℂ :=
  if j.val = i ∨ j.val = i + 1 then
    Braid.standardMid n i +
      Complex.exp (θ * Complex.I) * (Braid.standardCoord n j - Braid.standardMid n i)
  else Braid.standardCoord n j

/-- The distance of a turned puncture to the centre of the turn does not change. -/
theorem norm_turned_sub (i : Fin (n - 1)) (θ : ℝ) (j : Fin n) :
    ‖turned i θ j - Braid.standardMid n i‖ = |2 * ((j : ℝ) - i) - 1| / (n + 1) := by
  rw [← Braid.norm_standardCoord_sub_standardMid, turned]
  split_ifs
  · rw [add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  · rfl

/-- The turned punctures are different points. -/
theorem turned_injective (i : Fin (n - 1)) (θ : ℝ) : Function.Injective (turned i θ) :=
  fun j k h => by
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    have hd := congrArg (fun z : ℂ => ‖z - Braid.standardMid n i‖) h
    simp only [norm_turned_sub, div_left_inj' hn, abs_eq_abs] at hd
    have hjk : j.val = k ∨ j.val + k = 2 * i + 1 := hd.imp
      (fun e => by exact_mod_cast (by linarith : (j : ℝ) = k))
      fun e => by exact_mod_cast (by linarith : (j : ℝ) + k = 2 * i + 1)
    have he := Complex.exp_ne_zero (θ * Complex.I)
    unfold turned at h
    split_ifs at h
    · exact Fin.ext (standardCoord_injective n (by simpa [he] using h))
    · omega
    · omega
    · exact Fin.ext (standardCoord_injective n (Complex.ofReal_injective h))

/-- The turned punctures lie in the open unit disc. -/
theorem turned_mem_ball (i : Fin (n - 1)) (θ : ℝ) (j : Fin n) : turned i θ j ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff]
  by_cases h : j.val = i ∨ j.val = i + 1
  · have h1 : |2 * ((j : ℝ) - i) - 1| = 1 := by
      rcases h with h | h <;> rw [h] <;> norm_num
    have h2 := Braid.norm_standardMid_add_le i.isLt (Braid.two_div_le_three_div n)
    have h3 := norm_add_le (turned i θ j - Braid.standardMid n i) (Braid.standardMid n i)
    have h4 : 1 / ((n : ℝ) + 1) < 2 / (n + 1) :=
      div_lt_div_of_pos_right (by norm_num) (by positivity)
    rw [sub_add_cancel, norm_turned_sub, h1] at h3
    linarith
  · rw [turned, if_neg h, Complex.norm_real]
    exact Braid.abs_standardCoord_lt j.isLt

/-- The **half turn** of two neighbouring punctures: the path of configurations along which the
standard punctures `i` and `i + 1` of the unit disc exchange places by half a turn about their
midpoint, counterclockwise if `b` is true and clockwise if it is false, and the other punctures
rest. The labels start in the order `σ`. It represents the generator `σ_{i+1}` of the braid group,
or the inverse of the generator.

See more: egno-tensor-categories p.214
See more: paris-braid-groups-artin p.9
Convention: the punctures are numbered from 0 and lie on the real axis; the counterclockwise turn is the positive generator. -/
noncomputable def halfTurn (i : Fin (n - 1)) (b : Bool) (σ : Equiv.Perm (Fin n)) :
    Path (standardConfig σ)
      (standardConfig (Equiv.swap ⟨i, by omega⟩ ⟨i + 1, by omega⟩ * σ)) where
  toFun t := ⟨fun k => ⟨turned i ((if b then 1 else -1) * Real.pi * t) (σ k), turned_mem_ball ..⟩,
    fun _ _ h => σ.injective (turned_injective i _ (congrArg Subtype.val h))⟩
  continuous_toFun := continuous_induced_rng.2 (continuous_pi fun k =>
    Continuous.subtype_mk (by unfold turned; split_ifs <;> fun_prop) _)
  source' := by
    refine Subtype.ext (funext fun k => Subtype.ext ?_)
    simp [turned, standardConfig]
  target' := by
    have he : Complex.exp (((if b then 1 else -1) * Real.pi * (1 : ℝ) : ℝ) * Complex.I) = -1 := by
      cases b <;> simp [Complex.exp_neg]
    refine Subtype.ext (funext fun k => Subtype.ext ?_)
    simp only [turned, standardConfig, Set.Icc.coe_one, he, Equiv.Perm.mul_apply,
      Equiv.swap_apply_def, Fin.ext_iff]
    have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
    split_ifs with h h₁ h₂ h₁ h₂
    all_goals first
      | omega
      | rfl
      | simp only [Braid.standardCoord, Braid.standardMid, *]
        push_cast
        field_simp
        ring

/-- The element `φ` of the mapping class group of the disc with the punctures `P` is the **mapping
class of the motion** `γ` of the punctures, a path of configurations `x` and `y` of the points of
`P`: some isotopy `F` of the disc, which starts at the identity and fixes the boundary circle,
carries the punctures along `γ`, and `φ` is the class of its end `F 1`.

See more: paris-braid-groups-artin p.10
Convention: the class belongs to the end of the isotopy, so the motion `γ` followed by `γ'` has the class `φ' * φ`. -/
def IsMotionClass {P : Finset (ball (0 : ℂ) 1)}
    {x y : TopCat.configurationSpace (Fin n) (ball (0 : ℂ) 1)} (γ : Path x y)
    (φ : Braid.DiscBraidGroup P) : Prop :=
  Set.range x.1 = P ∧ ∃ (F : unitInterval → Braid.discHomeoGroup ∅) (h : Braid.discHomeoGroup P),
    Continuous (fun p : unitInterval × closedBall (0 : ℂ) 1 => (F p.1).1 p.2) ∧ F 0 = 1 ∧
    (∀ t k, ((F t).1 (Set.inclusion ball_subset_closedBall (x.1 k)) : ℂ) = (γ t).1 k) ∧
    (F 1).1 = h.1 ∧ QuotientGroup.mk h = φ

/-- The **mapping class of a braid** in the disc with the standard punctures, the braid being given
as a homotopy class `q` of paths of configurations between two orders of the punctures: the class of
the end of any isotopy of the disc that carries the punctures along a path in `q`.

See more: paris-braid-groups-artin p.10
Convention: the class of `q` followed by `q'` is the class of `q'` times that of `q`. -/
noncomputable def motionClass {σ τ : Equiv.Perm (Fin n)}
    (q : Path.Homotopic.Quotient (standardConfig σ) (standardConfig τ)) :
    Braid.DiscBraidGroup (Braid.standardPunctures n) :=
  Classical.epsilon fun φ => ∃ γ, Path.Homotopic.Quotient.mk γ = q ∧ IsMotionClass γ φ

end Published3
