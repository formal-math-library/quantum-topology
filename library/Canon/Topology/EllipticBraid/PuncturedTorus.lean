/-
The braid groups of the torus, closed or once punctured, and their standard loops.
-/
import Canon.AlgebraicTopology.Operad.LittleCubes
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Braid groups of the torus and of the once-punctured torus

For a proposition `punctured` the surface is the torus `(ℝ/ℤ)²`, without its point `(0, 0)` if
`punctured` holds: `punctured = False` is the closed torus, whose braid group is the elliptic
braid group, and `punctured = True` the once-punctured torus. The braid group on `n` strands is
the fundamental group of the space of unordered configurations of `n` distinct points on the
surface, based at `n` points of the antidiagonal. The standard loops are the half turns of
neighbouring points and the translations of every point around the two cycles of the torus.

## Main definitions

* `EllipticBraid.PuncturedTorus`, `EllipticBraid.basepoint`, `EllipticBraid.PuncturedTorusBraidGroup`.
* `EllipticBraid.exchange`, `EllipticBraid.horizontalLoop`, `EllipticBraid.verticalLoop`.
-/

open unitInterval

noncomputable section

namespace EllipticBraid

/-- The torus `(ℝ/ℤ)²`, without its point `(0, 0)` if `punctured` holds. -/
abbrev PuncturedTorus (punctured : Prop) : Type :=
  {p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) // punctured → p ≠ 0}

variable {n : ℕ}

/-- The point of the torus with given real coordinates. -/
def torusPoint (p : ℝ × ℝ) : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) :=
  ((p.1 : AddCircle (1 : ℝ)), (p.2 : AddCircle (1 : ℝ)))

/-- Real coordinates of `n` points with distinct images in the punctured torus. -/
def IsAdmissible (f : Fin n → ℝ × ℝ) : Prop :=
  (∀ i, torusPoint (f i) ≠ 0) ∧ Function.Injective fun i => torusPoint (f i)

/-- The unordered configuration with given admissible real coordinates. -/
def config (punctured : Prop) (f : Fin n → ℝ × ℝ) (h : IsAdmissible f) :
    UnorderedConfigurationSpace (Fin n) (PuncturedTorus punctured) :=
  Quot.mk _ ⟨fun i => ⟨torusPoint (f i), fun _ => h.1 i⟩, fun _ _ e => h.2 (congrArg Subtype.val e)⟩

/-- Half the horizontal distance of two neighbouring base points, `1 / (2 (n + 1))`. -/
def step (n : ℕ) : ℝ :=
  1 / (2 * (n + 1))

theorem step_pos (n : ℕ) : 0 < step n := by
  unfold step; positivity

theorem step_mul (n : ℕ) : step n * (2 * n + 2) = 1 := by
  unfold step; field_simp

/-- The coordinates of the base points: the point `j + 1` is at
`(1 - (j + 1) / (n + 1), (j + 1) / (n + 1))`, so that the point `n` is the upper left one. -/
def basePoints (n : ℕ) (j : Fin n) : ℝ × ℝ :=
  (1 - (2 * (j : ℕ) + 2 : ℝ) * step n, (2 * (j : ℕ) + 2 : ℝ) * step n)

theorem coe_ne_coe {x y : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1)
    (h : x ≠ y) : (x : AddCircle (1 : ℝ)) ≠ (y : AddCircle (1 : ℝ)) := fun e =>
  h ((AddCircle.coe_eq_coe_iff_of_mem_Ico (a := (0 : ℝ)) ⟨hx.1.le, by linarith [hx.2]⟩
    ⟨hy.1.le, by linarith [hy.2]⟩).1 e)

theorem coe_ne_zero {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) : (x : AddCircle (1 : ℝ)) ≠ 0 := by
  rw [← AddCircle.coe_zero]
  exact fun e => hx.1.ne' ((AddCircle.coe_eq_coe_iff_of_mem_Ico (a := (0 : ℝ))
    ⟨hx.1.le, by linarith [hx.2]⟩ ⟨le_rfl, by norm_num⟩).1 e)

theorem basePoints_mem (j : Fin n) :
    (basePoints n j).1 ∈ Set.Ioo (0 : ℝ) 1 ∧ (basePoints n j).2 ∈ Set.Ioo (0 : ℝ) 1 := by
  have h := step_mul n
  have hs := step_pos n
  have hj : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
  simp only [basePoints, Set.mem_Ioo]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith [(Nat.cast_nonneg (j : ℕ) : (0 : ℝ) ≤ (j : ℕ))]

theorem basePoints_ne {i j : Fin n} (h : i ≠ j) :
    (basePoints n i).1 ≠ (basePoints n j).1 ∧ (basePoints n i).2 ≠ (basePoints n j).2 := by
  have hij : (2 * (i : ℕ) + 2 : ℝ) * step n ≠ (2 * (j : ℕ) + 2 : ℝ) * step n := fun e => by
    have := mul_right_cancel₀ (step_pos n).ne' e
    exact h (Fin.ext (by exact_mod_cast (by linarith : ((i : ℕ) : ℝ) = (j : ℕ))))
  exact ⟨fun e => hij (by simpa [basePoints] using e), hij⟩

theorem isAdmissible_base (n : ℕ) : IsAdmissible (basePoints n) :=
  ⟨fun i e => coe_ne_zero (basePoints_mem i).1 (congrArg Prod.fst e), fun i j e => by
    by_contra hne
    exact coe_ne_coe (basePoints_mem i).1 (basePoints_mem j).1 (basePoints_ne hne).1
      (congrArg Prod.fst e)⟩

/-- The base point of the configuration space: the `n` points
`(1 - j / (n + 1), j / (n + 1))`, `1 ≤ j ≤ n`, of the antidiagonal. -/
def basepoint (punctured : Prop) (n : ℕ) :
    UnorderedConfigurationSpace (Fin n) (PuncturedTorus punctured) :=
  config punctured (basePoints n) (isAdmissible_base n)

/-- The braid group of the torus on `n` strands: the fundamental group of the space of
configurations of `n` unordered distinct points on the torus, from which the point `(0, 0)` is
removed if `punctured` holds. So `PuncturedTorusBraidGroup False n` is the elliptic braid group
of the closed torus, whose standard loops satisfy the relations of the presented group
`EllipticBraid.TorusBraidGroup`, and `PuncturedTorusBraidGroup True n` is the braid group
`B_(1,n)` of the once-punctured torus.

See more: jordan-quantum-d-modules p.4
See more: bzbj-integrating-quantum-groups p.46
Convention: punctured = False is the page's surface, the closed torus; punctured = True removes (0, 0), as in the theorem's B_(1,n); the base configuration lies on the antidiagonal, the page's diagonal mirrored; in a product f * g the loop g runs first, as in Mathlib. -/
abbrev PuncturedTorusBraidGroup (punctured : Prop) (n : ℕ) : Type :=
  FundamentalGroup (UnorderedConfigurationSpace (Fin n) (PuncturedTorus punctured))
    (basepoint punctured n)

instance (punctured : Prop) (n : ℕ) : Group (PuncturedTorusBraidGroup punctured n) :=
  inferInstanceAs (Group (FundamentalGroup
    (UnorderedConfigurationSpace (Fin n) (PuncturedTorus punctured)) (basepoint punctured n)))

instance (punctured : Prop) (n : ℕ) : Monoid (PuncturedTorusBraidGroup punctured n) :=
  inferInstanceAs (Monoid (FundamentalGroup
    (UnorderedConfigurationSpace (Fin n) (PuncturedTorus punctured)) (basepoint punctured n)))

/-- A continuous family of admissible coordinates that starts at the base points and ends at a
renumbering of them modulo `ℤ²`, as a loop of configurations. -/
def loopOfFamily (punctured : Prop) (f : I → Fin n → ℝ × ℝ) (hc : Continuous f) (h : ∀ t, IsAdmissible (f t))
    (p : Equiv.Perm (Fin n)) (h₀ : f 0 = basePoints n)
    (h₁ : ∀ i, torusPoint (f 1 i) = torusPoint (basePoints n (p i))) :
    PuncturedTorusBraidGroup punctured n :=
  FundamentalGroup.fromPath <| .mk
    { toFun := fun t => config punctured (f t) (h t)
      continuous_toFun := by
        refine continuous_quot_mk.comp (continuous_induced_rng.2 ?_)
        exact continuous_pi fun i => Continuous.subtype_mk
          (((AddCircle.continuous_mk' 1).comp
              (continuous_fst.comp ((continuous_apply i).comp hc))).prodMk
            ((AddCircle.continuous_mk' 1).comp
              (continuous_snd.comp ((continuous_apply i).comp hc)))) _
      source' := by
        refine congrArg (Quot.mk _) (Subtype.ext (funext fun i => Subtype.ext ?_))
        exact congrArg torusPoint (congrFun h₀ i)
      target' := by
        refine Quot.sound ⟨p.symm, funext fun i => Subtype.ext ?_⟩
        show torusPoint (basePoints n i) = torusPoint (f 1 (p.symm i))
        rw [h₁, Equiv.apply_symm_apply] }

/-- The displacement at time `t` of the second of two exchanged points from their midpoint:
`(-r, r)` turned counter-clockwise by the angle `π t`, where `r` is `step n`. -/
def turn (n : ℕ) (t : ℝ) : ℝ × ℝ :=
  (-(step n * (Real.cos (Real.pi * t) + Real.sin (Real.pi * t))),
    step n * (Real.cos (Real.pi * t) - Real.sin (Real.pi * t)))

theorem abs_turn (n : ℕ) (t : ℝ) :
    |(turn n t).1| ≤ 3 / 2 * step n ∧ |(turn n t).2| ≤ 3 / 2 * step n := by
  have hs := step_pos n
  have h := Real.cos_sq_add_sin_sq (Real.pi * t)
  set c := Real.cos (Real.pi * t)
  set s := Real.sin (Real.pi * t)
  simp only [turn, abs_le]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
    nlinarith [mul_nonneg hs.le (sq_nonneg (c - 1 / 2)), mul_nonneg hs.le (sq_nonneg (c + 1 / 2)),
      mul_nonneg hs.le (sq_nonneg (s - 1 / 2)), mul_nonneg hs.le (sq_nonneg (s + 1 / 2))]

theorem turn_ne_zero (n : ℕ) (t : ℝ) : (turn n t).1 ≠ 0 ∨ (turn n t).2 ≠ 0 := by
  by_contra h
  simp only [turn, ne_eq, not_or, not_not, neg_eq_zero, mul_eq_zero, (step_pos n).ne',
    false_or] at h
  nlinarith [Real.cos_sq_add_sin_sq (Real.pi * t), h.1, h.2]

/-- The coordinates at time `t` of the counter-clockwise half turn of the points `i + 1` and
`i + 2` about their midpoint. -/
def exchangePoints (n i : ℕ) (t : ℝ) (j : Fin n) : ℝ × ℝ :=
  if (j : ℕ) = i then
    (1 - (2 * i + 3 : ℝ) * step n - (turn n t).1, (2 * i + 3 : ℝ) * step n - (turn n t).2)
  else if (j : ℕ) = i + 1 then
    (1 - (2 * i + 3 : ℝ) * step n + (turn n t).1, (2 * i + 3 : ℝ) * step n + (turn n t).2)
  else basePoints n j

theorem exchangePoints_mem {i : ℕ} (hi : i + 1 < n) (t : ℝ) (j : Fin n) :
    (exchangePoints n i t j).1 ∈ Set.Ioo (0 : ℝ) 1 ∧
      (exchangePoints n i t j).2 ∈ Set.Ioo (0 : ℝ) 1 := by
  have h := step_mul n
  have hs := step_pos n
  have hi' : (i : ℝ) + 2 ≤ n := by exact_mod_cast hi
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  obtain ⟨ha, hb⟩ := abs_turn n t
  rw [abs_le] at ha hb
  unfold exchangePoints
  split_ifs
  · simp only [Set.mem_Ioo]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith
  · simp only [Set.mem_Ioo]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith
  · exact basePoints_mem j

theorem isAdmissible_exchange {i : ℕ} (hi : i + 1 < n) (t : ℝ) :
    IsAdmissible (exchangePoints n i t) := by
  refine ⟨fun j e => coe_ne_zero (exchangePoints_mem hi t j).1 (congrArg Prod.fst e),
    fun j l e => ?_⟩
  have e₁ : (exchangePoints n i t j).1 = (exchangePoints n i t l).1 := by
    by_contra hne
    exact coe_ne_coe (exchangePoints_mem hi t j).1 (exchangePoints_mem hi t l).1 hne
      (congrArg Prod.fst e)
  have e₂ : (exchangePoints n i t j).2 = (exchangePoints n i t l).2 := by
    by_contra hne
    exact coe_ne_coe (exchangePoints_mem hi t j).2 (exchangePoints_mem hi t l).2 hne
      (congrArg Prod.snd e)
  have hs := step_pos n
  obtain ⟨ha, -⟩ := abs_turn n t
  rw [abs_le] at ha
  have key : ∀ a : Fin n, (a : ℕ) ≠ i → (a : ℕ) ≠ i + 1 →
      3 * step n ≤ |1 - (2 * i + 3 : ℝ) * step n - (basePoints n a).1| := by
    intro a h₁ h₂
    rcases lt_or_gt_of_ne h₁ with hlt | hgt
    · have : ((a : ℕ) : ℝ) + 1 ≤ i := by exact_mod_cast hlt
      exact le_trans (by simp only [basePoints]; nlinarith) (neg_le_abs _)
    · have : (i : ℝ) + 2 ≤ (a : ℕ) := by exact_mod_cast (by omega : i + 2 ≤ (a : ℕ))
      exact le_trans (by simp only [basePoints]; nlinarith) (le_abs_self _)
  unfold exchangePoints at e₁ e₂
  rcases turn_ne_zero n t with hx | hx <;> apply Fin.ext <;> by_contra hne <;>
    split_ifs at e₁ e₂ with h₁ h₂ h₃ h₄ h₅ h₆ <;>
    first
      | omega
      | exact hx (by linarith)
      | exact (basePoints_ne (fun e => hne (congrArg Fin.val e))).1 e₁
      | (have := key l (by omega) (by omega)
         rw [le_abs] at this
         rcases this with this | this <;> linarith)
      | (have := key j (by omega) (by omega)
         rw [le_abs] at this
         rcases this with this | this <;> linarith)

theorem continuous_exchange (n i : ℕ) :
    Continuous fun t : I => exchangePoints n i t := by
  refine continuous_pi fun j => ?_
  have ht : Continuous fun t : I => turn n t := by unfold turn; fun_prop
  unfold exchangePoints
  split_ifs <;> fun_prop

theorem exchangePoints_zero (n i : ℕ) : exchangePoints n i 0 = basePoints n := by
  funext j
  unfold exchangePoints turn basePoints
  split_ifs with h₁ h₂ <;> simp_all <;> constructor <;> ring

theorem exchangePoints_one {n i : ℕ} (hi : i + 1 < n) :
    exchangePoints n i 1 =
      basePoints n ∘ Equiv.swap (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin n) ⟨i + 1, hi⟩ := by
  funext j
  unfold exchangePoints turn
  rw [Function.comp_apply]
  split_ifs with h₁ h₂
  · rw [show j = ⟨i, Nat.lt_of_succ_lt hi⟩ from Fin.ext h₁, Equiv.swap_apply_left]
    simp [basePoints]; constructor <;> ring
  · rw [show j = ⟨i + 1, hi⟩ from Fin.ext h₂, Equiv.swap_apply_right]
    simp [basePoints]; constructor <;> ring
  · rw [Equiv.swap_apply_of_ne_of_ne (fun e => h₁ (congrArg Fin.val e))
      (fun e => h₂ (congrArg Fin.val e))]

/-- The generator `T_{i+1}` of the braid group of the torus, closed or punctured: the loop in
which the points `i + 1` and `i + 2` change places by a counter-clockwise half turn about their
midpoint, the others resting.

See more: jordan-quantum-d-modules p.4
Convention: punctured = False is the page's group, True the theorem's B_(1,n); points are numbered in reverse, so with i counted from 0 this is the page's T_(n-1-i) and its T_i X_i T_i = X_(i+1) reads T_i X_(i+1) T_i = X_i; the half turn is counter-clockwise, first coordinate horizontal. -/
def exchange (punctured : Prop) (i : Fin (n - 1)) : PuncturedTorusBraidGroup punctured n :=
  loopOfFamily punctured (fun t : I => exchangePoints n i t) (continuous_exchange n i)
    (fun _ => isAdmissible_exchange (by omega) _)
    (Equiv.swap (⟨i, by omega⟩ : Fin n) ⟨i + 1, by omega⟩)
    (exchangePoints_zero n i)
    fun j => congrArg torusPoint (congrFun (exchangePoints_one (n := n) (by omega)) j)

/-- The coordinates at time `t` of the horizontal (`v = (1, 0)`) or vertical (`v = (0, 1)`)
translation of the point `i` once around the torus. -/
def translatePoints (i : Fin n) (v : ℝ × ℝ) (t : ℝ) (j : Fin n) : ℝ × ℝ :=
  if j = i then basePoints n j + t • v else basePoints n j

theorem isAdmissible_translate (k : Fin n) (v : ℝ × ℝ) (hv : v.1 = 0 ∨ v.2 = 0) (t : ℝ) :
    IsAdmissible (translatePoints k v t) := by
  rcases hv with hv | hv
  · have e : ∀ j, (translatePoints k v t j).1 = (basePoints n j).1 := fun j => by
      unfold translatePoints; split_ifs <;> simp [hv]
    refine ⟨fun i h => coe_ne_zero (basePoints_mem i).1 ?_, fun i j h => ?_⟩
    · rw [← e]; exact congrArg Prod.fst h
    · by_contra hne
      refine coe_ne_coe (basePoints_mem i).1 (basePoints_mem j).1 (basePoints_ne hne).1 ?_
      rw [← e, ← e]; exact congrArg Prod.fst h
  · have e : ∀ j, (translatePoints k v t j).2 = (basePoints n j).2 := fun j => by
      unfold translatePoints; split_ifs <;> simp [hv]
    refine ⟨fun i h => coe_ne_zero (basePoints_mem i).2 ?_, fun i j h => ?_⟩
    · rw [← e]; exact congrArg Prod.snd h
    · by_contra hne
      refine coe_ne_coe (basePoints_mem i).2 (basePoints_mem j).2 (basePoints_ne hne).2 ?_
      rw [← e, ← e]; exact congrArg Prod.snd h

theorem continuous_translate (k : Fin n) (v : ℝ × ℝ) :
    Continuous fun t : I => translatePoints k v t := by
  refine continuous_pi fun j => ?_
  unfold translatePoints
  split_ifs <;> fun_prop

theorem translatePoints_zero (k : Fin n) (v : ℝ × ℝ) :
    translatePoints k v ((0 : I) : ℝ) = basePoints n := by
  funext j
  unfold translatePoints
  split_ifs <;> simp

theorem translatePoints_one (k : Fin n) (v : ℝ × ℝ) (h₁ : (v.1 : AddCircle (1 : ℝ)) = 0)
    (h₂ : (v.2 : AddCircle (1 : ℝ)) = 0) (j : Fin n) :
    torusPoint (translatePoints k v ((1 : I) : ℝ) j) =
      torusPoint (basePoints n ((1 : Equiv.Perm (Fin n)) j)) := by
  unfold translatePoints
  split_ifs <;> simp [torusPoint, h₁, h₂]

/-- The generator `X` at the point `j` of the braid group of the torus, closed or punctured: the
point `j` (counted from `0`) goes once round the horizontal cycle, along a straight line, the
others resting.

See more: jordan-quantum-d-modules p.4
Convention: punctured = False is the page's group, True the theorem's B_(1,n); points are numbered in reverse, so for j counted from 0 this is the page's X_(n-j), the last point giving its X_1; the point moves in the positive direction of the first coordinate. -/
def horizontalLoop (punctured : Prop) (j : Fin n) : PuncturedTorusBraidGroup punctured n :=
  loopOfFamily punctured (fun t : I => translatePoints j (1, 0) t) (continuous_translate j (1, 0))
    (fun t => isAdmissible_translate j (1, 0) (Or.inr rfl) t) 1 (translatePoints_zero j (1, 0))
    (translatePoints_one j (1, 0) (by simp) (by simp))

/-- The generator `Y` at the point `j` of the braid group of the torus, closed or punctured: the
point `j` (counted from `0`) goes once round the vertical cycle, along a straight line, the others
resting.

See more: jordan-quantum-d-modules p.4
Convention: punctured = False is the page's group, True the theorem's B_(1,n); points are numbered in reverse, so for j counted from 0 this is the page's Y_(n-j), the last point giving its Y_1; the point moves in the positive direction of the second coordinate. -/
def verticalLoop (punctured : Prop) (j : Fin n) : PuncturedTorusBraidGroup punctured n :=
  loopOfFamily punctured (fun t : I => translatePoints j (0, 1) t) (continuous_translate j (0, 1))
    (fun t => isAdmissible_translate j (0, 1) (Or.inl rfl) t) 1 (translatePoints_zero j (0, 1))
    (translatePoints_one j (0, 1) (by simp) (by simp))

end EllipticBraid

end
