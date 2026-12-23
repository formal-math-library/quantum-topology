import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.GroupTheory.Perm.Sign

/-!
# Symmetries of the cube and generalised loops

A self-map of the cube that preserves the boundary acts on generalised loops. Turning a coordinate
square through a quarter turn shows that exchanging two coordinates has, up to homotopy, the
effect of reversing one of them; so every permutation of the coordinates acts on homotopy classes
either trivially or as the reversal of any chosen coordinate.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open scoped unitInterval Topology
open Topology.Homotopy unitInterval

variable {X : Type} [TopologicalSpace X] {x : X} {N : Type}

/-- Equal loops are homotopic. -/
theorem homotopic_of_eq {f g : Ω^ N X x} (h : f = g) : GenLoop.Homotopic f g :=
  h ▸ GenLoop.Homotopic.refl f

/-- A loop composed with a self-map of the cube preserving the boundary. -/
def reparam (g : C(I^N, I^N)) (hg : Set.MapsTo g (Cube.boundary N) (Cube.boundary N))
    (f : Ω^ N X x) : Ω^ N X x :=
  ⟨f.1.comp g, fun y hy => f.2 (g y) (hg hy)⟩

@[simp]
theorem reparam_apply (g : C(I^N, I^N)) (hg) (f : Ω^ N X x) (y : I^N) :
    reparam g hg f y = f (g y) := rfl

theorem homotopic_reparam (g : C(I^N, I^N))
    (hg : Set.MapsTo g (Cube.boundary N) (Cube.boundary N)) {f f' : Ω^ N X x}
    (h : GenLoop.Homotopic f f') : GenLoop.Homotopic (reparam g hg f) (reparam g hg f') := by
  obtain ⟨H⟩ := h
  exact ⟨⟨⟨⟨fun p => H (p.1, g p.2), (map_continuous H).comp
    (continuous_fst.prodMk ((map_continuous g).comp continuous_snd))⟩,
    fun y => H.apply_zero _, fun y => H.apply_one _⟩, fun t y hy => H.eq_fst t (hg hy)⟩⟩

variable [DecidableEq N]

/-- The reversal of one coordinate. -/
def flipCoord (i : N) : C(I^N, I^N) :=
  ⟨fun y => Function.update y i (σ (y i)),
    continuous_id.update i (continuous_symm.comp (continuous_apply i))⟩

theorem flipCoord_mapsTo (i : N) :
    Set.MapsTo (flipCoord i) (Cube.boundary N) (Cube.boundary N) := by
  rintro y ⟨k, hk⟩
  refine ⟨k, ?_⟩
  by_cases h : k = i
  · subst h
    rcases hk with hk | hk <;> simp [flipCoord, hk]
  · simpa [flipCoord, h] using hk

/-- A loop with one coordinate reversed. -/
abbrev flipLoop (i : N) (f : Ω^ N X x) : Ω^ N X x :=
  reparam (flipCoord i) (flipCoord_mapsTo i) f

theorem flipLoop_flipLoop (i : N) (f : Ω^ N X x) : flipLoop i (flipLoop i f) = f :=
  GenLoop.ext _ _ fun y => congrArg f (by simp [flipCoord])

/-- The point of the boundary of the square with radius `max |u| |v|` in the direction of the
point `(u, v)` turned by the angle `θ`. -/
def squareTurn (θ u v : ℝ) : ℝ × ℝ :=
  let u' := Real.cos θ * u - Real.sin θ * v
  let v' := Real.sin θ * u + Real.cos θ * v
  (max |u| |v| / max |u'| |v'| * u', max |u| |v| / max |u'| |v'| * v')

private theorem abs_squareTurn_le (θ u v : ℝ) :
    |(squareTurn θ u v).1| ≤ max |u| |v| ∧ |(squareTurn θ u v).2| ≤ max |u| |v| := by
  have h0 : 0 ≤ max |u| |v| := (abs_nonneg u).trans (le_max_left _ _)
  have key : ∀ a b : ℝ, |a| ≤ b → |max |u| |v| / b * a| ≤ max |u| |v| := fun a b hab => by
    rcases (abs_nonneg a |>.trans hab).eq_or_lt with hb | hb
    · simp [← hb, h0]
    · rw [abs_mul, abs_of_nonneg (div_nonneg h0 hb.le), div_mul_eq_mul_div,
        div_le_iff₀ hb]
      exact mul_le_mul_of_nonneg_left hab h0
  exact ⟨key _ _ (le_max_left _ _), key _ _ (le_max_right _ _)⟩

private theorem turn_ne_zero {θ u v : ℝ} (h : u ≠ 0 ∨ v ≠ 0) :
    0 < max |Real.cos θ * u - Real.sin θ * v| |Real.sin θ * u + Real.cos θ * v| := by
  by_contra hle
  simp only [not_lt, max_le_iff, abs_nonpos_iff] at hle
  have hu : u = 0 := by
    linear_combination Real.cos θ * hle.1 + Real.sin θ * hle.2 - u * Real.sin_sq_add_cos_sq θ
  have hv : v = 0 := by
    linear_combination -Real.sin θ * hle.1 + Real.cos θ * hle.2 - v * Real.sin_sq_add_cos_sq θ
  exact h.elim (· hu) (· hv)

theorem continuous_squareTurn :
    Continuous fun p : ℝ × ℝ × ℝ => squareTurn p.1 p.2.1 p.2.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨θ, u, v⟩ => ?_
  by_cases h : u = 0 ∧ v = 0
  · obtain ⟨rfl, rfl⟩ := h
    have h0 : squareTurn θ 0 0 = (0, 0) := by simp [squareTurn]
    have hM : Filter.Tendsto (fun p : ℝ × ℝ × ℝ => max |p.2.1| |p.2.2|) (𝓝 (θ, 0, 0)) (𝓝 0) := by
      have hc : Continuous fun p : ℝ × ℝ × ℝ => max |p.2.1| |p.2.2| := by fun_prop
      simpa using hc.tendsto (θ, 0, 0)
    have h1 := squeeze_zero_norm (a := fun p : ℝ × ℝ × ℝ => max |p.2.1| |p.2.2|)
      (f := fun p : ℝ × ℝ × ℝ => (squareTurn p.1 p.2.1 p.2.2).1)
      (fun p => (abs_squareTurn_le _ _ _).1) hM
    have h2 := squeeze_zero_norm (a := fun p : ℝ × ℝ × ℝ => max |p.2.1| |p.2.2|)
      (f := fun p : ℝ × ℝ × ℝ => (squareTurn p.1 p.2.1 p.2.2).2)
      (fun p => (abs_squareTurn_le _ _ _).2) hM
    simpa [ContinuousAt, h0] using h1.prodMk_nhds h2
  · have hd := (turn_ne_zero (θ := θ) (not_and_or.1 h)).ne'
    simp only [squareTurn]
    fun_prop (disch := exact hd)

theorem max_abs_squareTurn (θ u v : ℝ) :
    max |(squareTurn θ u v).1| |(squareTurn θ u v).2| = max |u| |v| := by
  by_cases h : u = 0 ∧ v = 0
  · simp [squareTurn, h.1, h.2]
  · have hd := turn_ne_zero (θ := θ) (not_and_or.1 h)
    have h0 : 0 ≤ max |u| |v| := (abs_nonneg u).trans (le_max_left _ _)
    simp only [squareTurn, abs_mul, abs_of_nonneg (div_nonneg h0 hd.le)]
    rw [← mul_max_of_nonneg _ _ (div_nonneg h0 hd.le), div_mul_cancel₀ _ hd.ne']

theorem squareTurn_zero (u v : ℝ) : squareTurn 0 u v = (u, v) := by
  by_cases h : u = 0 ∧ v = 0
  · simp [squareTurn, h.1, h.2]
  · have hd := turn_ne_zero (θ := 0) (not_and_or.1 h)
    simp only [Real.cos_zero, Real.sin_zero, one_mul, zero_mul, sub_zero, zero_add] at hd
    simp [squareTurn, hd.ne']

theorem squareTurn_quarter (u v : ℝ) : squareTurn (Real.pi / 2) u v = (-v, u) := by
  by_cases h : u = 0 ∧ v = 0
  · simp [squareTurn, h.1, h.2]
  · have hd := turn_ne_zero (θ := Real.pi / 2) (not_and_or.1 h)
    simp only [Real.cos_pi_div_two, Real.sin_pi_div_two, one_mul, zero_mul, zero_sub,
      add_zero, abs_neg, max_comm |v| |u|] at hd
    simp [squareTurn, max_comm |v| |u|, hd.ne']

theorem squareTurn_pi (u v : ℝ) : squareTurn Real.pi u v = (-u, -v) := by
  by_cases h : u = 0 ∧ v = 0
  · simp [squareTurn, h.1, h.2]
  · have hd := turn_ne_zero (θ := Real.pi) (not_and_or.1 h)
    simp only [Real.cos_pi, Real.sin_pi, neg_one_mul, zero_mul, sub_zero, zero_add, abs_neg] at hd
    simp [squareTurn, hd.ne']

/-- The cube with the square of the coordinates `i` and `j` turned by the angle `θ` about its
centre. -/
def turnPlane (i j : N) (θ : ℝ) (y : I^N) : I^N :=
  Function.update
    (Function.update y i (Set.projIcc 0 1 zero_le_one
      (((squareTurn θ (2 * y i - 1) (2 * y j - 1)).1 + 1) / 2)))
    j (Set.projIcc 0 1 zero_le_one (((squareTurn θ (2 * y i - 1) (2 * y j - 1)).2 + 1) / 2))

theorem continuous_turnPlane (i j : N) :
    Continuous fun p : ℝ × (I^N) => turnPlane i j p.1 p.2 := by
  have hc : ∀ k : N, Continuous fun p : ℝ × (I^N) => 2 * (p.2 k : ℝ) - 1 := fun k =>
    (continuous_const.mul
      (continuous_subtype_val.comp ((continuous_apply k).comp continuous_snd))).sub continuous_const
  have h : Continuous fun p : ℝ × (I^N) =>
      squareTurn p.1 (2 * (p.2 i : ℝ) - 1) (2 * (p.2 j : ℝ) - 1) :=
    continuous_squareTurn.comp (continuous_fst.prodMk ((hc i).prodMk (hc j)))
  exact (continuous_snd.update i
    (continuous_projIcc.comp ((h.fst.add continuous_const).div_const 2))).update j
    (continuous_projIcc.comp ((h.snd.add continuous_const).div_const 2))

theorem turnPlane_mapsTo {i j : N} (hij : i ≠ j) (θ : ℝ) :
    Set.MapsTo (turnPlane i j θ) (Cube.boundary N) (Cube.boundary N) := by
  rintro y ⟨k, hk⟩
  by_cases hk' : k = i ∨ k = j
  · have hM : max |(2 * (y i : ℝ) - 1)| |(2 * (y j : ℝ) - 1)| = 1 := by
      refine le_antisymm (max_le ?_ ?_) ?_
      · exact abs_le.2 ⟨by linarith [(y i).2.1], by linarith [(y i).2.2]⟩
      · exact abs_le.2 ⟨by linarith [(y j).2.1], by linarith [(y j).2.2]⟩
      · rcases hk' with rfl | rfl <;> rcases hk with hk | hk <;> simp [hk] <;> norm_num
    have hmax := max_abs_squareTurn θ (2 * (y i : ℝ) - 1) (2 * y j - 1)
    rw [hM] at hmax
    have key : ∀ a : ℝ, |a| = 1 → Set.projIcc (0 : ℝ) 1 zero_le_one ((a + 1) / 2) = 0 ∨
        Set.projIcc (0 : ℝ) 1 zero_le_one ((a + 1) / 2) = 1 := fun a ha => by
      rcases abs_eq zero_le_one |>.1 ha with rfl | rfl
      · exact Or.inr (Subtype.ext (by norm_num))
      · exact Or.inl (Subtype.ext (by norm_num))
    rcases max_choice |(squareTurn θ (2 * (y i : ℝ) - 1) (2 * y j - 1)).1|
      |(squareTurn θ (2 * (y i : ℝ) - 1) (2 * y j - 1)).2| with h | h <;> rw [h] at hmax
    · exact ⟨i, by simpa [turnPlane, hij] using key _ hmax⟩
    · exact ⟨j, by simpa [turnPlane] using key _ hmax⟩
  · simp only [not_or] at hk'
    exact ⟨k, by simpa [turnPlane, hk'.1, hk'.2] using hk⟩

theorem turnPlane_zero (i j : N) (y : I^N) : turnPlane i j 0 y = y := by
  funext k
  simp only [turnPlane, squareTurn_zero]
  by_cases hj : k = j
  · subst hj
    simp [Set.projIcc_of_mem _ (y k).2]
  · by_cases hi : k = i
    · subst hi
      simp [hj, Set.projIcc_of_mem _ (y k).2]
    · simp [hj]

/-- Turning the square through any angle does not change the homotopy class. -/
theorem homotopic_turnPlane {i j : N} (hij : i ≠ j) (θ : ℝ) (g : C(I^N, I^N))
    (hg : Set.MapsTo g (Cube.boundary N) (Cube.boundary N))
    (hθ : ∀ y, turnPlane i j θ y = g y) (f : Ω^ N X x) :
    GenLoop.Homotopic f (reparam g hg f) := by
  have hc : Continuous fun p : I × (I^N) => turnPlane i j ((p.1 : ℝ) * θ) p.2 :=
    (continuous_turnPlane i j).comp (f := fun p : I × (I^N) => ((p.1 : ℝ) * θ, p.2))
      (((continuous_subtype_val.comp continuous_fst).mul continuous_const).prodMk continuous_snd)
  refine ⟨⟨⟨⟨fun p => f (turnPlane i j ((p.1 : ℝ) * θ) p.2), (map_continuous f.1).comp hc⟩,
    fun y => ?_, fun y => ?_⟩, fun t y hy => ?_⟩⟩
  · change f (turnPlane i j (((0 : I) : ℝ) * θ) y) = f y
    rw [Set.Icc.coe_zero, zero_mul, turnPlane_zero]
  · change f (turnPlane i j (((1 : I) : ℝ) * θ) y) = f (g y)
    rw [Set.Icc.coe_one, one_mul, hθ]
  · exact (f.2 _ (turnPlane_mapsTo hij _ hy)).trans (f.2 y hy).symm

private theorem projIcc_symm (a : I) :
    Set.projIcc (0 : ℝ) 1 zero_le_one ((-(2 * (a : ℝ) - 1) + 1) / 2) = σ a := by
  rw [show (-(2 * (a : ℝ) - 1) + 1) / 2 = ((σ a : I) : ℝ) by rw [coe_symm_eq]; ring]
  exact Set.projIcc_of_mem _ (σ a).2

/-- Reversing two coordinates does nothing up to homotopy, so reversing either has one effect. -/
theorem homotopic_flipLoop (i j : N) (f : Ω^ N X x) :
    GenLoop.Homotopic (flipLoop i f) (flipLoop j f) := by
  by_cases hij : i = j
  · subst hij; exact GenLoop.Homotopic.refl _
  · refine (homotopic_turnPlane hij Real.pi ((flipCoord i).comp (flipCoord j))
      ((flipCoord_mapsTo i).comp (flipCoord_mapsTo j)) (fun y => ?_) (flipLoop i f)).trans ?_
    · funext k
      simp only [turnPlane, squareTurn_pi, projIcc_symm, ContinuousMap.comp_apply, flipCoord,
        ContinuousMap.coe_mk]
      by_cases hi : k = i
      · subst hi; simp [hij]
      · by_cases hj : k = j
        · subst hj; simp [hi]
        · simp [hi, hj]
    · exact homotopic_of_eq (GenLoop.ext _ _ fun y => congrArg f (by simp [flipCoord]))

/-- The exchange of coordinates along a permutation. -/
def permCoord (π : Equiv.Perm N) : C(I^N, I^N) :=
  ⟨fun y => y ∘ π, continuous_pi fun _ => continuous_apply _⟩

omit [DecidableEq N] in
theorem permCoord_mapsTo (π : Equiv.Perm N) :
    Set.MapsTo (permCoord π) (Cube.boundary N) (Cube.boundary N) :=
  fun _ ⟨k, hk⟩ => ⟨π.symm k, by simpa [permCoord] using hk⟩

/-- A loop with the coordinates permuted. -/
abbrev permLoop (π : Equiv.Perm N) (f : Ω^ N X x) : Ω^ N X x :=
  reparam (permCoord π) (permCoord_mapsTo π) f

/-- Exchanging two coordinates is reversing one of them, up to homotopy. -/
theorem homotopic_permLoop_swap {i j : N} (hij : i ≠ j) (f : Ω^ N X x) :
    GenLoop.Homotopic (permLoop (Equiv.swap i j) f) (flipLoop i f) := by
  refine ((homotopic_turnPlane hij (Real.pi / 2)
    ((flipCoord i).comp (permCoord (Equiv.swap i j)))
    ((flipCoord_mapsTo i).comp (permCoord_mapsTo _)) (fun y => ?_) (flipLoop i f)).trans ?_).symm
  · funext k
    simp only [turnPlane, squareTurn_quarter, projIcc_symm, ContinuousMap.comp_apply, flipCoord,
      permCoord, ContinuousMap.coe_mk]
    by_cases hi : k = i
    · subst hi; simp [hij]
    · by_cases hj : k = j
      · subst hj
        simp [hi, Set.projIcc_of_mem _ (y i).2]
      · simp [hi, hj, Equiv.swap_apply_of_ne_of_ne]
  · exact homotopic_of_eq (GenLoop.ext _ _ fun y => congrArg f (by simp [flipCoord]))

/-- A permutation of the coordinates acts either trivially or as the reversal of any coordinate,
the same for all loops. -/
theorem homotopic_permLoop [Finite N] (i : N) (π : Equiv.Perm N) :
    (∀ f : Ω^ N X x, GenLoop.Homotopic (permLoop π f) f) ∨
      ∀ f : Ω^ N X x, GenLoop.Homotopic (permLoop π f) (flipLoop i f) := by
  induction π using Equiv.Perm.swap_induction_on with
  | one => exact Or.inl fun f => GenLoop.Homotopic.refl _
  | swap_mul π a b hab ih =>
    have hs : ∀ f : Ω^ N X x,
        GenLoop.Homotopic (permLoop (Equiv.swap a b) f) (flipLoop i f) := fun f =>
      (homotopic_permLoop_swap hab f).trans (homotopic_flipLoop a i f)
    have e : ∀ f : Ω^ N X x, permLoop (Equiv.swap a b * π) f =
        permLoop (Equiv.swap a b) (permLoop π f) := fun f => GenLoop.ext _ _ fun y => rfl
    rcases ih with h | h
    · refine Or.inr fun f => ?_
      rw [e]
      exact (homotopic_reparam _ _ (h f)).trans (hs f)
    · refine Or.inl fun f => ?_
      rw [e]
      exact ((homotopic_reparam _ _ (h f)).trans (hs _)).trans
        (homotopic_of_eq (flipLoop_flipLoop i f))

end StableHomotopy

end Canon

end
