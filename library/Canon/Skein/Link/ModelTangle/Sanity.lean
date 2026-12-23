import Canon.Skein.Link.ModelTangle
import Canon.Topology.Knot.ColoredJones.KauffmanBracket
import Mathlib.Analysis.Calculus.Deriv.Abs

noncomputable section

open Set Canon.Skein.ModelTangle
open scoped ContDiff

namespace ModelTangleSanity

/-- Membership in the parameter strip. -/
lemma mem_strip {u : ℝ × ℝ} : u ∈ strip ↔ (0 ≤ u.1 ∧ u.1 ≤ 1) ∧ 0 ≤ u.2 ∧ u.2 ≤ 1 := Iff.rfl

/-- The cube in coordinates. -/
lemma mem_cube {p : ℝ × ℝ × ℝ} :
    p ∈ Icc (-1 : ℝ × ℝ × ℝ) 1 ↔ |p.1| ≤ 1 ∧ |p.2.1| ≤ 1 ∧ |p.2.2| ≤ 1 := by
  simp only [Set.mem_Icc, Prod.le_def, abs_le]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩
    exact ⟨⟨h1, h4⟩, ⟨h2, h5⟩, ⟨h3, h6⟩⟩
  · rintro ⟨⟨h1, h4⟩, ⟨h2, h5⟩, ⟨h3, h6⟩⟩
    exact ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩

/-- The boundary of the cube is the set of its points with a coordinate of absolute
value one. -/
lemma frontier_cube : frontier (Icc (-1 : ℝ × ℝ × ℝ) 1) =
    {p | (|p.1| ≤ 1 ∧ |p.2.1| ≤ 1 ∧ |p.2.2| ≤ 1) ∧ (|p.1| = 1 ∨ |p.2.1| = 1 ∨ |p.2.2| = 1)} := by
  have hI : interior (Icc (-1 : ℝ × ℝ × ℝ) 1) = {p | |p.1| < 1 ∧ |p.2.1| < 1 ∧ |p.2.2| < 1} := by
    have e : Icc (-1 : ℝ × ℝ × ℝ) 1 = Icc (-1 : ℝ) 1 ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
      rw [Set.Icc_prod_eq, Set.Icc_prod_eq]
      rfl
    rw [e, interior_prod_eq, interior_prod_eq, interior_Icc]
    ext p
    constructor
    · rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩, c1, c2⟩
      exact ⟨abs_lt.2 ⟨a1, a2⟩, abs_lt.2 ⟨b1, b2⟩, abs_lt.2 ⟨c1, c2⟩⟩
    · rintro ⟨a, b, c⟩
      exact ⟨abs_lt.1 a, abs_lt.1 b, abs_lt.1 c⟩
  rw [isClosed_Icc.frontier_eq, hI]
  ext p
  constructor
  · rintro ⟨hc', hn⟩
    have hc := mem_cube.1 hc'
    refine ⟨hc, ?_⟩
    by_contra hcon
    exact hn ⟨lt_of_le_of_ne hc.1 (fun h => hcon (Or.inl h)),
      lt_of_le_of_ne hc.2.1 (fun h => hcon (Or.inr (Or.inl h))),
      lt_of_le_of_ne hc.2.2 (fun h => hcon (Or.inr (Or.inr h)))⟩
  · rintro ⟨hc, h⟩
    refine ⟨mem_cube.2 hc, fun hn => ?_⟩
    rcases h with h | h | h
    · exact absurd h (ne_of_lt hn.1)
    · exact absurd h (ne_of_lt hn.2.1)
    · exact absurd h (ne_of_lt hn.2.2)

/-- The collar of width `1 - a` about the boundary of the cube: the points of `ℝ³` with a
coordinate of absolute value greater than `a`. -/
def collar (a : ℝ) : Set (ℝ × ℝ × ℝ) := {p | a < |p.1| ∨ a < |p.2.1| ∨ a < |p.2.2|}

/-- The collar is open. -/
lemma isOpen_collar (a : ℝ) : IsOpen (collar a) := by
  have h1 : IsOpen {p : ℝ × ℝ × ℝ | a < |p.1|} := isOpen_lt continuous_const continuous_fst.abs
  have h2 : IsOpen {p : ℝ × ℝ × ℝ | a < |p.2.1|} :=
    isOpen_lt continuous_const (continuous_fst.comp continuous_snd).abs
  have h3 : IsOpen {p : ℝ × ℝ × ℝ | a < |p.2.2|} :=
    isOpen_lt continuous_const (continuous_snd.comp continuous_snd).abs
  exact h1.union (h2.union h3)

/-- For `a < 1` the collar contains the boundary of the cube: it is a neighbourhood of the
boundary. -/
lemma frontier_subset_collar {a : ℝ} (ha : a < 1) :
    frontier (Icc (-1 : ℝ × ℝ × ℝ) 1) ⊆ collar a := by
  rw [frontier_cube]
  rintro p ⟨-, h | h | h⟩
  · exact Or.inl (by rw [h]; exact ha)
  · exact Or.inr (Or.inl (by rw [h]; exact ha))
  · exact Or.inr (Or.inr (by rw [h]; exact ha))

/-- The smooth step after a smooth map is smooth. -/
lemma contDiff_sigma {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : E → ℝ}
    (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (fun x => Real.smoothTransition (g x)) :=
  (Real.smoothTransition.contDiff : ContDiff ℝ ∞ Real.smoothTransition).comp hg

/-- A smooth map is differentiable at every point. -/
lemma diffAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : E → F} (hf : ContDiff ℝ ∞ f) (x : E) : DifferentiableAt ℝ f x :=
  hf.contDiffAt.differentiableAt (by simp)

/-- `shift x = -1/2` for `x ≤ -1/2`: the over-strand is straight near the west face. -/
lemma shift_of_le {x : ℝ} (hx : x ≤ -1 / 2) : shift x = -1 / 2 := by
  have h1 : Real.smoothTransition (4 * x - 1) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have h2 : Real.smoothTransition (-4 * x - 1) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  unfold shift
  rw [h1, h2]
  ring

/-- `shift x = 1/2` for `1/2 ≤ x`: the over-strand is straight near the east face. -/
lemma shift_of_ge {x : ℝ} (hx : 1 / 2 ≤ x) : shift x = 1 / 2 := by
  have h1 : Real.smoothTransition (4 * x - 1) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  have h2 : Real.smoothTransition (-4 * x - 1) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  unfold shift
  rw [h1, h2]
  ring

/-- `shift x = x` for `|x| ≤ 1/4`: the over-strand crosses the centre along the diagonal. -/
lemma shift_of_mid {x : ℝ} (h : -1 / 4 ≤ x) (h' : x ≤ 1 / 4) : shift x = x := by
  have h1 : Real.smoothTransition (4 * x - 1) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have h2 : Real.smoothTransition (-4 * x - 1) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  unfold shift
  rw [h1, h2]
  ring

/-- `shift` takes its values in `[-1/2, 1/2]`. -/
lemma shift_bounds (x : ℝ) : -1 / 2 ≤ shift x ∧ shift x ≤ 1 / 2 := by
  rcases le_total x 0 with hx | hx
  · have h1 : Real.smoothTransition (4 * x - 1) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    have a0 := Real.smoothTransition.nonneg (-4 * x - 1)
    have a1 := Real.smoothTransition.le_one (-4 * x - 1)
    rcases le_total x (-1 / 2) with hx2 | hx2
    · rw [shift_of_le hx2]
      constructor <;> norm_num
    · have m1 := mul_nonneg a0 (by linarith : (0 : ℝ) ≤ 1 / 2 + x)
      have m2 := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - Real.smoothTransition (-4 * x - 1))
        (by linarith : (0 : ℝ) ≤ 1 / 2 + x)
      unfold shift
      rw [h1]
      constructor <;> nlinarith
  · have h2 : Real.smoothTransition (-4 * x - 1) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    have a0 := Real.smoothTransition.nonneg (4 * x - 1)
    have a1 := Real.smoothTransition.le_one (4 * x - 1)
    rcases le_total x (1 / 2) with hx2 | hx2
    · have m1 := mul_nonneg a0 (by linarith : (0 : ℝ) ≤ 1 / 2 - x)
      have m2 := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - Real.smoothTransition (4 * x - 1))
        (by linarith : (0 : ℝ) ≤ 1 / 2 - x)
      unfold shift
      rw [h2]
      constructor <;> nlinarith
    · rw [shift_of_ge hx2]
      constructor <;> norm_num

/-- `shift` is positive on the positive reals. -/
lemma shift_pos {x : ℝ} (hx : 0 < x) : 0 < shift x := by
  have h2 : Real.smoothTransition (-4 * x - 1) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have a0 := Real.smoothTransition.nonneg (4 * x - 1)
  rcases le_total x (1 / 2) with h | h
  · have m1 := mul_nonneg a0 (by linarith : (0 : ℝ) ≤ 1 / 2 - x)
    unfold shift
    rw [h2]
    nlinarith
  · rw [shift_of_ge h]
    norm_num

/-- `shift` is negative on the negative reals. -/
lemma shift_neg {x : ℝ} (hx : x < 0) : shift x < 0 := by
  have h1 : Real.smoothTransition (4 * x - 1) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have a0 := Real.smoothTransition.nonneg (-4 * x - 1)
  rcases le_total x (-1 / 2) with h | h
  · rw [shift_of_le h]
    norm_num
  · have m1 := mul_nonneg a0 (by linarith : (0 : ℝ) ≤ 1 / 2 + x)
    unfold shift
    rw [h1]
    nlinarith

/-- `shift` is smooth. -/
lemma contDiff_shift : ContDiff ℝ ∞ shift := by
  have h1 : ContDiff ℝ ∞ (fun x : ℝ => Real.smoothTransition (4 * x - 1)) :=
    contDiff_sigma (by fun_prop)
  have h2 : ContDiff ℝ ∞ (fun x : ℝ => Real.smoothTransition (-4 * x - 1)) :=
    contDiff_sigma (by fun_prop)
  have h3 : ContDiff ℝ ∞ (fun x : ℝ => 1 / 2 - x) := by fun_prop
  have h4 : ContDiff ℝ ∞ (fun x : ℝ => 1 / 2 + x) := by fun_prop
  exact (contDiff_id.add (h1.mul h3)).sub (h2.mul h4)

/-- `lift` is non-negative. -/
lemma lift_nonneg (x : ℝ) : 0 ≤ lift x := by
  have m := mul_nonneg (Real.smoothTransition.nonneg (4 * x + 3))
    (Real.smoothTransition.nonneg (3 - 4 * x))
  unfold lift
  linarith

/-- `lift` is at most `1/2`. -/
lemma lift_le (x : ℝ) : lift x ≤ 1 / 2 := by
  have a1 := Real.smoothTransition.le_one (4 * x + 3)
  have b0 := Real.smoothTransition.nonneg (3 - 4 * x)
  have b1 := Real.smoothTransition.le_one (3 - 4 * x)
  have m := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - Real.smoothTransition (4 * x + 3)) b0
  unfold lift
  nlinarith

/-- `lift x = 0` for `x ≤ -3/4`. -/
lemma lift_of_le {x : ℝ} (h : x ≤ -3 / 4) : lift x = 0 := by
  have h1 : Real.smoothTransition (4 * x + 3) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  unfold lift
  rw [h1]
  ring

/-- `lift x = 0` for `3/4 ≤ x`. -/
lemma lift_of_ge {x : ℝ} (h : 3 / 4 ≤ x) : lift x = 0 := by
  have h1 : Real.smoothTransition (3 - 4 * x) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  unfold lift
  rw [h1]
  ring

/-- `lift x = 1/2` for `|x| ≤ 1/2`. -/
lemma lift_of_mid {x : ℝ} (h : -1 / 2 ≤ x) (h' : x ≤ 1 / 2) : lift x = 1 / 2 := by
  have h1 : Real.smoothTransition (4 * x + 3) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  have h2 : Real.smoothTransition (3 - 4 * x) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  unfold lift
  rw [h1, h2]
  ring

/-- `lift` is positive for `|x| < 3/4`. -/
lemma lift_pos {x : ℝ} (h : -3 / 4 < x) (h' : x < 3 / 4) : 0 < lift x := by
  have a := Real.smoothTransition.pos_of_pos (by linarith : (0 : ℝ) < 4 * x + 3)
  have b := Real.smoothTransition.pos_of_pos (by linarith : (0 : ℝ) < 3 - 4 * x)
  have m := mul_pos a b
  unfold lift
  linarith

/-- `lift` vanishes only for `3/4 ≤ |x|`. -/
lemma lift_eq_zero {x : ℝ} (h : lift x = 0) : x ≤ -3 / 4 ∨ 3 / 4 ≤ x := by
  by_contra hcon
  have h1 : -3 / 4 < x := not_le.1 (fun h' => hcon (Or.inl h'))
  have h2 : x < 3 / 4 := not_le.1 (fun h' => hcon (Or.inr h'))
  linarith [lift_pos h1 h2]

/-- `lift` is smooth. -/
lemma contDiff_lift : ContDiff ℝ ∞ lift := by
  have h1 : ContDiff ℝ ∞ (fun x : ℝ => Real.smoothTransition (4 * x + 3)) :=
    contDiff_sigma (by fun_prop)
  have h2 : ContDiff ℝ ∞ (fun x : ℝ => Real.smoothTransition (3 - 4 * x)) :=
    contDiff_sigma (by fun_prop)
  exact contDiff_const.mul (h1.mul h2)

/-- `roundedAbs τ = τ` for `3/4 ≤ τ`. -/
lemma ra_of_ge {τ : ℝ} (h : 3 / 4 ≤ τ) : roundedAbs τ = τ := by
  have h1 : Real.smoothTransition (4 * τ - 2) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  have h2 : Real.smoothTransition (-4 * τ - 2) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  unfold roundedAbs
  rw [h1, h2]
  ring

/-- `roundedAbs τ = -τ` for `τ ≤ -3/4`. -/
lemma ra_of_le {τ : ℝ} (h : τ ≤ -3 / 4) : roundedAbs τ = -τ := by
  have h1 : Real.smoothTransition (4 * τ - 2) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have h2 : Real.smoothTransition (-4 * τ - 2) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  unfold roundedAbs
  rw [h1, h2]
  ring

/-- `roundedAbs τ = 3/4` for `|τ| ≤ 1/2`. -/
lemma ra_of_mid {τ : ℝ} (h : -1 / 2 ≤ τ) (h' : τ ≤ 1 / 2) : roundedAbs τ = 3 / 4 := by
  have h1 : Real.smoothTransition (4 * τ - 2) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have h2 : Real.smoothTransition (-4 * τ - 2) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  unfold roundedAbs
  rw [h1, h2]
  ring

/-- `max |τ| (1/2) ≤ roundedAbs τ`. -/
lemma ra_ge (τ : ℝ) : 1 / 2 ≤ roundedAbs τ ∧ |τ| ≤ roundedAbs τ := by
  rcases le_total τ 0 with h | h
  · rw [abs_of_nonpos h]
    have h1 : Real.smoothTransition (4 * τ - 2) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    have a1 := Real.smoothTransition.le_one (-4 * τ - 2)
    rcases le_total τ (-3 / 4) with h' | h'
    · rw [ra_of_le h']
      constructor <;> linarith
    · rcases le_total τ (-1 / 2) with h'' | h''
      · have m := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - Real.smoothTransition (-4 * τ - 2))
          (by linarith : (0 : ℝ) ≤ τ + 3 / 4)
        unfold roundedAbs
        rw [h1]
        constructor <;> nlinarith
      · rw [ra_of_mid h'' (by linarith)]
        constructor <;> linarith
  · rw [abs_of_nonneg h]
    have h2 : Real.smoothTransition (-4 * τ - 2) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    have a1 := Real.smoothTransition.le_one (4 * τ - 2)
    rcases le_total τ (3 / 4) with h' | h'
    · rcases le_total τ (1 / 2) with h'' | h''
      · rw [ra_of_mid (by linarith) h'']
        constructor <;> linarith
      · have m := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - Real.smoothTransition (4 * τ - 2))
          (by linarith : (0 : ℝ) ≤ 3 / 4 - τ)
        unfold roundedAbs
        rw [h2]
        constructor <;> nlinarith
    · rw [ra_of_ge h']
      constructor <;> linarith

/-- `roundedAbs` is positive. -/
lemma ra_pos (τ : ℝ) : 0 < roundedAbs τ := by linarith [(ra_ge τ).1]

/-- `roundedAbs τ ≤ 3/4` for `|τ| ≤ 3/4`. -/
lemma ra_le {τ : ℝ} (h : -3 / 4 ≤ τ) (h' : τ ≤ 3 / 4) : roundedAbs τ ≤ 3 / 4 := by
  rcases le_total τ 0 with h0 | h0
  · have h1 : Real.smoothTransition (4 * τ - 2) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    have m := mul_nonneg (Real.smoothTransition.nonneg (-4 * τ - 2))
      (by linarith : (0 : ℝ) ≤ τ + 3 / 4)
    unfold roundedAbs
    rw [h1]
    nlinarith
  · have h2 : Real.smoothTransition (-4 * τ - 2) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    have m := mul_nonneg (Real.smoothTransition.nonneg (4 * τ - 2))
      (by linarith : (0 : ℝ) ≤ 3 / 4 - τ)
    unfold roundedAbs
    rw [h2]
    nlinarith

/-- `roundedAbs` is smooth. -/
lemma contDiff_roundedAbs : ContDiff ℝ ∞ roundedAbs := by
  have h1 : ContDiff ℝ ∞ (fun x : ℝ => Real.smoothTransition (4 * x - 2)) :=
    contDiff_sigma (by fun_prop)
  have h2 : ContDiff ℝ ∞ (fun x : ℝ => Real.smoothTransition (-4 * x - 2)) :=
    contDiff_sigma (by fun_prop)
  have h3 : ContDiff ℝ ∞ (fun x : ℝ => x - 3 / 4) := by fun_prop
  have h4 : ContDiff ℝ ∞ (fun x : ℝ => -x - 3 / 4) := by fun_prop
  exact (contDiff_const.add (h1.mul h3)).add (h2.mul h4)

lemma shift_quarter : shift (1 / 4) = 1 / 4 := shift_of_mid (by norm_num) (by norm_num)

lemma shift_neg_quarter : shift (-(1 / 4)) = -(1 / 4) :=
  shift_of_mid (by norm_num) (by norm_num)

lemma lift_quarter : lift (1 / 4) = 1 / 2 := lift_of_mid (by norm_num) (by norm_num)

lemma lift_neg_quarter : lift (-(1 / 4)) = 1 / 2 := lift_of_mid (by norm_num) (by norm_num)

lemma lift_half : lift (1 / 2) = 1 / 2 := lift_of_mid (by norm_num) (by norm_num)

/-- `radius (1 - t) = 1 - radius t`. -/
lemma radius_one_sub (t : ℝ) : radius (1 - t) = 1 - radius t := by
  unfold radius
  ring

/-- If `g ∘ f` is the identity near a point `u` of the strip, with `f` differentiable at
`u` and `g` at `f u`, the derivative of `f` within the strip at `u` is one-to-one. -/
lemma injective_fderivWithin_strip {f : ℝ × ℝ → ℝ × ℝ × ℝ} {g : ℝ × ℝ × ℝ → ℝ × ℝ} {u : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f u) (hg : DifferentiableAt ℝ g (f u))
    (h : ∀ᶠ v in nhds u, g (f v) = v) (hu : u ∈ strip) :
    Function.Injective (fderivWithin ℝ f strip u) := by
  have hud : UniqueDiffWithinAt ℝ strip u :=
    ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one)) u hu
  rw [hf.fderivWithin hud]
  have hc : (fderiv ℝ g (f u)).comp (fderiv ℝ f u) = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
    rw [← fderiv_comp u hg hf]
    have h' : (g ∘ f) =ᶠ[nhds u] id := h
    rw [h'.fderiv_eq]
    exact fderiv_id
  intro a b hab
  have ha : (fderiv ℝ g (f u)) (fderiv ℝ f u a) = a := by
    have := congrArg (fun L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) => L a) hc
    simpa using this
  have hb : (fderiv ℝ g (f u)) (fderiv ℝ f u b) = b := by
    have := congrArg (fun L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) => L b) hc
    simpa using this
  rw [← ha, ← hb, hab]

/-- The straight band of half-width `1/8` displaced by `c` and lifted by `h`. -/
def gband (c h : ℝ → ℝ) (u : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (2 * u.1 - 1, c (2 * u.1 - 1) + (radius u.2 - 1 / 2), h (2 * u.1 - 1))

lemma crossingOver_eq : crossingOver = gband shift lift := rfl

lemma crossingUnder_eq : crossingUnder = gband (fun x => -shift x) (fun x => -lift x) := rfl

lemma bBottom_eq : bBottom = gband (fun _ => -1 / 2) (fun _ => 0) := rfl

lemma bTop_eq : bTop = gband (fun _ => 1 / 2) (fun _ => 0) := rfl

/-- The image under a graph band of the part `[0,1] × K` of the strip. -/
lemma gband_image (c h : ℝ → ℝ) (K : Set ℝ) :
    gband c h '' (Icc (0 : ℝ) 1 ×ˢ K) =
      {p | |p.1| ≤ 1 ∧ (∃ t ∈ K, p.2.1 = c p.1 + (radius t - 1 / 2)) ∧ p.2.2 = h p.1} := by
  ext p
  constructor
  · rintro ⟨u, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
    refine ⟨?_, ⟨u.2, h3, rfl⟩, rfl⟩
    show |2 * u.1 - 1| ≤ 1
    rw [abs_le]
    constructor <;> linarith
  · rintro ⟨hx, ⟨t, ht, hy⟩, hz⟩
    rw [abs_le] at hx
    have hs0 : (0 : ℝ) ≤ (p.1 + 1) / 2 := by linarith [hx.1]
    have hs1 : (p.1 + 1) / 2 ≤ 1 := by linarith [hx.2]
    have e : 2 * ((p.1 + 1) / 2) - 1 = p.1 := by ring
    refine ⟨((p.1 + 1) / 2, t), Set.mk_mem_prod ⟨hs0, hs1⟩ ht, ?_⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · exact e
    · show c (2 * ((p.1 + 1) / 2) - 1) + (radius t - 1 / 2) = p.2.1
      rw [e, hy]
    · show h (2 * ((p.1 + 1) / 2) - 1) = p.2.2
      rw [e, hz]

/-- A graph band with smooth bounded `c`, `h` is a smooth embedded band in the cube. -/
lemma gband_isSmoothBand {c h : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) (hh : ContDiff ℝ ∞ h)
    (hcb : ∀ x, |c x| ≤ 1 / 2) (hhb : ∀ x, |h x| ≤ 1) : IsSmoothBand (gband c h) := by
  have hX : ContDiff ℝ ∞ (fun u : ℝ × ℝ => 2 * u.1 - 1) := by fun_prop
  have hR : ContDiff ℝ ∞ (fun u : ℝ × ℝ => radius u.2 - 1 / 2) := by
    unfold radius
    fun_prop
  have hf : ContDiff ℝ ∞ (gband c h) := hX.prodMk (((hc.comp hX).add hR).prodMk (hh.comp hX))
  have hg : ContDiff ℝ ∞
      (fun p : ℝ × ℝ × ℝ => ((p.1 + 1) / 2, 4 * (p.2.1 - c p.1) + 1 / 2)) := by
    have h1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => c p.1) := hc.comp contDiff_fst
    have h2 : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => p.2.1) := contDiff_fst.comp contDiff_snd
    have h3 : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => (p.1 + 1) / 2) := by fun_prop
    exact h3.prodMk ((contDiff_const.mul (h2.sub h1)).add contDiff_const)
  refine ⟨hf.contDiffOn, ?_, ?_, ?_⟩
  · intro u _ v _ huv
    have h1 : 2 * u.1 - 1 = 2 * v.1 - 1 := congrArg Prod.fst huv
    have h2 : c (2 * u.1 - 1) + (radius u.2 - 1 / 2) = c (2 * v.1 - 1) + (radius v.2 - 1 / 2) :=
      congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) huv
    rw [h1] at h2
    unfold radius at h2
    exact Prod.ext (by linarith) (by linarith)
  · intro u hu
    refine injective_fderivWithin_strip (diffAt hf u) (diffAt hg _)
      (Filter.Eventually.of_forall fun v => ?_) hu
    refine Prod.ext ?_ ?_
    · show (2 * v.1 - 1 + 1) / 2 = v.1
      ring
    · show 4 * (c (2 * v.1 - 1) + (radius v.2 - 1 / 2) - c (2 * v.1 - 1)) + 1 / 2 = v.2
      unfold radius
      ring
  · intro u hu
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := mem_strip.1 hu
    refine mem_cube.2 ⟨?_, ?_, hhb _⟩
    · show |2 * u.1 - 1| ≤ 1
      rw [abs_le]
      constructor <;> linarith
    · show |c (2 * u.1 - 1) + (radius u.2 - 1 / 2)| ≤ 1
      have hcb' := abs_le.1 (hcb (2 * u.1 - 1))
      unfold radius
      rw [abs_le]
      constructor <;> linarith [hcb'.1, hcb'.2]

/-- The first coordinate of a cap, measured from its face. -/
def capX (τ r : ℝ) : ℝ := r * (1 - τ ^ 2) / (2 * roundedAbs τ)

/-- The second coordinate of a cap. -/
def capY (τ r : ℝ) : ℝ := r * τ / roundedAbs τ

lemma aLeft_eq (u : ℝ × ℝ) : aLeft u =
    (-1 + capX (2 * u.1 - 1) (radius u.2), capY (2 * u.1 - 1) (radius u.2), 0) := rfl

lemma aRight_eq (u : ℝ × ℝ) : aRight u =
    (1 - capX (2 * u.1 - 1) (radius u.2), capY (2 * u.1 - 1) (radius u.2), 0) := rfl

lemma capX_nonneg {τ r : ℝ} (h1 : -1 ≤ τ) (h2 : τ ≤ 1) (hr : 0 ≤ r) : 0 ≤ capX τ r := by
  have m := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - τ) (by linarith : (0 : ℝ) ≤ 1 + τ)
  have hq : (0 : ℝ) ≤ 1 - τ ^ 2 := by nlinarith
  exact div_nonneg (mul_nonneg hr hq) (by linarith [ra_pos τ])

lemma capX_le {τ r : ℝ} (hr : 0 ≤ r) : capX τ r ≤ r := by
  have ha := (ra_ge τ).1
  have m1 := mul_nonneg hr (sq_nonneg τ)
  have m2 := mul_nonneg hr (by linarith : (0 : ℝ) ≤ 2 * roundedAbs τ - 1)
  unfold capX
  rw [div_le_iff₀ (by linarith)]
  nlinarith

lemma capY_abs_le {τ r : ℝ} (hr : 0 ≤ r) : |capY τ r| ≤ r := by
  have ha := abs_le.1 (ra_ge τ).2
  have hp := ra_pos τ
  have m1 := mul_nonneg hr (by linarith [ha.1] : (0 : ℝ) ≤ τ + roundedAbs τ)
  have m2 := mul_nonneg hr (by linarith [ha.2] : (0 : ℝ) ≤ roundedAbs τ - τ)
  unfold capY
  rw [abs_le]
  constructor
  · rw [le_div_iff₀ hp]
    nlinarith
  · rw [div_le_iff₀ hp]
    nlinarith

lemma capX_ge_of_mid {τ r : ℝ} (h1 : -3 / 4 ≤ τ) (h2 : τ ≤ 3 / 4) (hr : 3 / 8 ≤ r) :
    7 / 64 ≤ capX τ r := by
  have ha := ra_le h1 h2
  have hp := ra_pos τ
  have hq : (7 : ℝ) / 16 ≤ 1 - τ ^ 2 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 3 / 4 + τ) (by linarith : (0 : ℝ) ≤ 3 / 4 - τ)]
  have m := mul_nonneg (by linarith : (0 : ℝ) ≤ r - 3 / 8)
    (by linarith : (0 : ℝ) ≤ 1 - τ ^ 2 - 7 / 16)
  unfold capX
  rw [le_div_iff₀ (by linarith)]
  nlinarith

lemma capY_of_le {τ r : ℝ} (h : τ ≤ -3 / 4) : capY τ r = -r := by
  have hne : -τ ≠ 0 := ne_of_gt (by linarith)
  unfold capY
  rw [ra_of_le h, div_eq_iff hne]
  ring

lemma capY_of_ge {τ r : ℝ} (h : 3 / 4 ≤ τ) : capY τ r = r := by
  have hne : τ ≠ 0 := ne_of_gt (by linarith)
  unfold capY
  rw [ra_of_ge h, div_eq_iff hne]

/-- Near its face a cap is the two straight stubs. -/
lemma cap_near_fwd {τ r : ℝ} (hr1 : 3 / 8 ≤ r) (hX : capX τ r < 1 / 16) :
    capY τ r = r ∨ capY τ r = -r := by
  rcases le_total τ (-3 / 4) with h | h
  · exact Or.inr (capY_of_le h)
  · rcases le_total τ (3 / 4) with h' | h'
    · linarith [capX_ge_of_mid h h' hr1]
    · exact Or.inl (capY_of_ge h')

/-- Every point of a straight stub near the face is on the cap. -/
lemma cap_solve {A r : ℝ} (hA0 : 0 ≤ A) (hA : A ≤ 1 / 16) (hr : 3 / 8 ≤ r) :
    (∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ capX (2 * s - 1) r = A ∧ capY (2 * s - 1) r = -r) ∧
      ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ capX (2 * s - 1) r = A ∧ capY (2 * s - 1) r = r := by
  have hnum : Continuous (fun τ : ℝ => r * (1 - τ ^ 2)) := by fun_prop
  have hden : Continuous (fun τ : ℝ => 2 * -τ) := by fun_prop
  have hcont : ContinuousOn (fun τ : ℝ => r * (1 - τ ^ 2) / (2 * -τ)) (Icc (-1) (-3 / 4)) :=
    hnum.continuousOn.div hden.continuousOn (fun τ hτ => ne_of_gt (by linarith [hτ.2]))
  have key := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ -3 / 4) hcont
  have e1 : r * (1 - (-1 : ℝ) ^ 2) / (2 * -(-1 : ℝ)) = 0 := by ring
  have e2 : r * (1 - (-3 / 4 : ℝ) ^ 2) / (2 * -(-3 / 4 : ℝ)) = 7 * r / 24 := by ring
  have hmem : A ∈ Icc ((fun τ : ℝ => r * (1 - τ ^ 2) / (2 * -τ)) (-1))
      ((fun τ : ℝ => r * (1 - τ ^ 2) / (2 * -τ)) (-3 / 4)) := by
    constructor
    · show r * (1 - (-1 : ℝ) ^ 2) / (2 * -(-1 : ℝ)) ≤ A
      rw [e1]
      exact hA0
    · show A ≤ r * (1 - (-3 / 4 : ℝ) ^ 2) / (2 * -(-3 / 4 : ℝ))
      rw [e2]
      linarith
  obtain ⟨τ, ⟨hτ1, hτ2⟩, hτ3⟩ := key hmem
  have hτ3' : r * (1 - τ ^ 2) / (2 * -τ) = A := hτ3
  constructor
  · refine ⟨(τ + 1) / 2, by linarith, by linarith, ?_, ?_⟩
    · have e : 2 * ((τ + 1) / 2) - 1 = τ := by ring
      rw [e]
      unfold capX
      rw [ra_of_le hτ2]
      exact hτ3'
    · have e : 2 * ((τ + 1) / 2) - 1 = τ := by ring
      rw [e]
      exact capY_of_le hτ2
  · refine ⟨(-τ + 1) / 2, by linarith, by linarith, ?_, ?_⟩
    · have e : 2 * ((-τ + 1) / 2) - 1 = -τ := by ring
      rw [e]
      unfold capX
      rw [ra_of_ge (τ := -τ) (by linarith), neg_sq]
      exact hτ3'
    · have e : 2 * ((-τ + 1) / 2) - 1 = -τ := by ring
      rw [e]
      exact capY_of_ge (by linarith)

/-- The parameters of a point of the strip. -/
lemma strip_params {u : ℝ × ℝ} (hu : u ∈ strip) :
    (-1 ≤ 2 * u.1 - 1 ∧ 2 * u.1 - 1 ≤ 1) ∧ 3 / 8 ≤ radius u.2 ∧ radius u.2 ≤ 5 / 8 := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := mem_strip.1 hu
  unfold radius
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- The cap coordinates determine the parameters. -/
lemma cap_param_inj {τ τ' r r' : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (hX : capX τ r = capX τ' r') (hY : capY τ r = capY τ' r') : τ = τ' ∧ r = r' := by
  have ha := ra_pos τ
  have ha' := ra_pos τ'
  unfold capX at hX
  unfold capY at hY
  rw [div_eq_div_iff (mul_ne_zero two_ne_zero (ne_of_gt ha))
    (mul_ne_zero two_ne_zero (ne_of_gt ha'))] at hX
  rw [div_eq_div_iff (ne_of_gt ha) (ne_of_gt ha')] at hY
  have hP : 0 < r * roundedAbs τ' := mul_pos hr ha'
  have hQ : 0 < r' * roundedAbs τ := mul_pos hr' ha
  have key : (r' * roundedAbs τ) * ((τ - τ') * (1 + τ * τ')) = 0 := by
    linear_combination (-τ / 2) * hX + (1 - τ ^ 2) * hY
  have hmul : (τ - τ') * (1 + τ * τ') = 0 := by
    rcases mul_eq_zero.1 key with h | h
    · exact absurd h (ne_of_gt hQ)
    · exact h
  have hττ : τ = τ' := by
    rcases mul_eq_zero.1 hmul with h | h
    · linarith
    · exfalso
      have h5 : r * roundedAbs τ' * τ ^ 2 + r' * roundedAbs τ = 0 := by
        linear_combination τ * hY + r' * roundedAbs τ * h
      nlinarith [mul_nonneg hP.le (sq_nonneg τ)]
  refine ⟨hττ, ?_⟩
  rw [← hττ] at hX hY
  have e1 : (r - r') * (1 - τ ^ 2) = 0 := by
    have h6 : roundedAbs τ * ((r - r') * (1 - τ ^ 2)) = 0 := by linear_combination hX / 2
    rcases mul_eq_zero.1 h6 with h | h
    · exact absurd h (ne_of_gt ha)
    · exact h
  have e2 : (r - r') * τ = 0 := by
    have h7 : roundedAbs τ * ((r - r') * τ) = 0 := by linear_combination hY
    rcases mul_eq_zero.1 h7 with h | h
    · exact absurd h (ne_of_gt ha)
    · exact h
  have h8 : r - r' = 0 := by linear_combination e1 + τ * e2
  linarith

lemma aLeft_injOn : InjOn aLeft strip := by
  intro u hu v hv huv
  obtain ⟨-, hr, -⟩ := strip_params hu
  obtain ⟨-, hr', -⟩ := strip_params hv
  have hX : capX (2 * u.1 - 1) (radius u.2) = capX (2 * v.1 - 1) (radius v.2) := by
    have h' : -1 + capX (2 * u.1 - 1) (radius u.2) = -1 + capX (2 * v.1 - 1) (radius v.2) :=
      congrArg Prod.fst huv
    linarith
  have hY : capY (2 * u.1 - 1) (radius u.2) = capY (2 * v.1 - 1) (radius v.2) :=
    congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) huv
  obtain ⟨h1, h2⟩ := cap_param_inj (by linarith) (by linarith) hX hY
  unfold radius at h2
  exact Prod.ext (by linarith) (by linarith)

lemma aRight_injOn : InjOn aRight strip := by
  intro u hu v hv huv
  obtain ⟨-, hr, -⟩ := strip_params hu
  obtain ⟨-, hr', -⟩ := strip_params hv
  have hX : capX (2 * u.1 - 1) (radius u.2) = capX (2 * v.1 - 1) (radius v.2) := by
    have h' : 1 - capX (2 * u.1 - 1) (radius u.2) = 1 - capX (2 * v.1 - 1) (radius v.2) :=
      congrArg Prod.fst huv
    linarith
  have hY : capY (2 * u.1 - 1) (radius u.2) = capY (2 * v.1 - 1) (radius v.2) :=
    congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) huv
  obtain ⟨h1, h2⟩ := cap_param_inj (by linarith) (by linarith) hX hY
  unfold radius at h2
  exact Prod.ext (by linarith) (by linarith)

lemma contDiff_capX : ContDiff ℝ ∞
    (fun u : ℝ × ℝ => capX (2 * u.1 - 1) (radius u.2)) := by
  have hτ : ContDiff ℝ ∞ (fun u : ℝ × ℝ => 2 * u.1 - 1) := by fun_prop
  have hr : ContDiff ℝ ∞ (fun u : ℝ × ℝ => radius u.2) := by
    unfold radius
    fun_prop
  have ha : ContDiff ℝ ∞ (fun u : ℝ × ℝ => roundedAbs (2 * u.1 - 1)) :=
    contDiff_roundedAbs.comp hτ
  exact (hr.mul (contDiff_const.sub (hτ.pow 2))).div (contDiff_const.mul ha)
    (fun u => mul_ne_zero two_ne_zero (ne_of_gt (ra_pos _)))

lemma contDiff_capY : ContDiff ℝ ∞
    (fun u : ℝ × ℝ => capY (2 * u.1 - 1) (radius u.2)) := by
  have hτ : ContDiff ℝ ∞ (fun u : ℝ × ℝ => 2 * u.1 - 1) := by fun_prop
  have hr : ContDiff ℝ ∞ (fun u : ℝ × ℝ => radius u.2) := by
    unfold radius
    fun_prop
  have ha : ContDiff ℝ ∞ (fun u : ℝ × ℝ => roundedAbs (2 * u.1 - 1)) :=
    contDiff_roundedAbs.comp hτ
  exact (hr.mul hτ).div ha (fun u => ne_of_gt (ra_pos _))

lemma contDiff_aLeft : ContDiff ℝ ∞ aLeft :=
  (contDiff_const.add contDiff_capX).prodMk (contDiff_capY.prodMk contDiff_const)

lemma contDiff_aRight : ContDiff ℝ ∞ aRight :=
  (contDiff_const.sub contDiff_capX).prodMk (contDiff_capY.prodMk contDiff_const)

lemma aLeft_mapsTo : MapsTo aLeft strip (Icc (-1 : ℝ × ℝ × ℝ) 1) := by
  intro u hu
  obtain ⟨⟨h1, h2⟩, hr1, hr2⟩ := strip_params hu
  have x0 := capX_nonneg h1 h2 (by linarith : (0 : ℝ) ≤ radius u.2)
  have x1 := capX_le (τ := 2 * u.1 - 1) (by linarith : (0 : ℝ) ≤ radius u.2)
  have y1 := abs_le.1 (capY_abs_le (τ := 2 * u.1 - 1) (by linarith : (0 : ℝ) ≤ radius u.2))
  refine mem_cube.2 ⟨?_, ?_, ?_⟩
  · show |-1 + capX (2 * u.1 - 1) (radius u.2)| ≤ 1
    rw [abs_le]
    constructor <;> linarith
  · show |capY (2 * u.1 - 1) (radius u.2)| ≤ 1
    rw [abs_le]
    constructor <;> linarith [y1.1, y1.2]
  · show |(0 : ℝ)| ≤ 1
    simp

lemma aRight_mapsTo : MapsTo aRight strip (Icc (-1 : ℝ × ℝ × ℝ) 1) := by
  intro u hu
  obtain ⟨⟨h1, h2⟩, hr1, hr2⟩ := strip_params hu
  have x0 := capX_nonneg h1 h2 (by linarith : (0 : ℝ) ≤ radius u.2)
  have x1 := capX_le (τ := 2 * u.1 - 1) (by linarith : (0 : ℝ) ≤ radius u.2)
  have y1 := abs_le.1 (capY_abs_le (τ := 2 * u.1 - 1) (by linarith : (0 : ℝ) ≤ radius u.2))
  refine mem_cube.2 ⟨?_, ?_, ?_⟩
  · show |1 - capX (2 * u.1 - 1) (radius u.2)| ≤ 1
    rw [abs_le]
    constructor <;> linarith
  · show |capY (2 * u.1 - 1) (radius u.2)| ≤ 1
    rw [abs_le]
    constructor <;> linarith [y1.1, y1.2]
  · show |(0 : ℝ)| ≤ 1
    simp

/-- The length of the vector `(capX, capY)`. -/
lemma cap_sqrt {τ r : ℝ} (hr : 0 < r) :
    Real.sqrt ((capX τ r) ^ 2 + (capY τ r) ^ 2) = r * (1 + τ ^ 2) / (2 * roundedAbs τ) := by
  have ha := ra_pos τ
  have h : (capX τ r) ^ 2 + (capY τ r) ^ 2 = (r * (1 + τ ^ 2) / (2 * roundedAbs τ)) ^ 2 := by
    unfold capX capY
    ring
  rw [h]
  exact Real.sqrt_sq (div_nonneg (mul_nonneg hr.le (by positivity)) (by linarith))

/-- The left inverse of the cap map, as a function of the two cap coordinates. -/
def capInv (A y : ℝ) : ℝ × ℝ :=
  ((y / (Real.sqrt (A ^ 2 + y ^ 2) + A) + 1) / 2,
    4 * (2 * roundedAbs (y / (Real.sqrt (A ^ 2 + y ^ 2) + A)) * Real.sqrt (A ^ 2 + y ^ 2) /
      (1 + (y / (Real.sqrt (A ^ 2 + y ^ 2) + A)) ^ 2) - 3 / 8))

lemma capInv_cap {τ r : ℝ} (hr : 0 < r) :
    capInv (capX τ r) (capY τ r) = ((τ + 1) / 2, 4 * (r - 3 / 8)) := by
  have ha := ra_pos τ
  have ha0 : roundedAbs τ ≠ 0 := ne_of_gt ha
  have hr0 : r ≠ 0 := ne_of_gt hr
  have hq : (1 + τ ^ 2) ≠ 0 := by positivity
  have h1 : r * (1 + τ ^ 2) / (2 * roundedAbs τ) + capX τ r = r / roundedAbs τ := by
    unfold capX
    ring
  have h2 : capY τ r / (r / roundedAbs τ) = τ := by
    unfold capY
    rw [div_eq_iff (div_ne_zero hr0 ha0)]
    ring
  have hi := mul_inv_cancel₀ (mul_ne_zero (two_ne_zero : (2 : ℝ) ≠ 0) ha0)
  have h3 : 2 * roundedAbs τ * (r * (1 + τ ^ 2) / (2 * roundedAbs τ)) / (1 + τ ^ 2) = r := by
    rw [div_eq_iff hq]
    linear_combination (r * (1 + τ ^ 2)) * hi
  unfold capInv
  rw [cap_sqrt hr, h1, h2, h3]

/-- MEMBER. The over-strand of the crossing model is a smooth embedded band in the cube. -/
theorem crossingOver_isSmoothBand : IsSmoothBand crossingOver :=
  gband_isSmoothBand (c := shift) (h := lift) contDiff_shift contDiff_lift
    (fun x => abs_le.2 ⟨by linarith [(shift_bounds x).1], (shift_bounds x).2⟩)
    (fun x => abs_le.2 ⟨by linarith [lift_nonneg x], by linarith [lift_le x]⟩)

/-- MEMBER. The under-strand of the crossing model is a smooth embedded band in the cube. -/
theorem crossingUnder_isSmoothBand : IsSmoothBand crossingUnder :=
  gband_isSmoothBand (c := fun x => -shift x) (h := fun x => -lift x) contDiff_shift.neg
    contDiff_lift.neg
    (fun x => abs_le.2 ⟨by linarith [(shift_bounds x).2], by linarith [(shift_bounds x).1]⟩)
    (fun x => abs_le.2 ⟨by linarith [lift_le x], by linarith [lift_nonneg x]⟩)

/-- MEMBER. The bottom strand of the B-smoothing model is a smooth embedded band in the cube. -/
theorem bBottom_isSmoothBand : IsSmoothBand bBottom :=
  gband_isSmoothBand (c := fun _ => -1 / 2) (h := fun _ => 0) contDiff_const contDiff_const
    (fun _ => abs_le.2 ⟨by norm_num, by norm_num⟩) (fun _ => abs_le.2 ⟨by norm_num, by norm_num⟩)

/-- MEMBER. The top strand of the B-smoothing model is a smooth embedded band in the cube. -/
theorem bTop_isSmoothBand : IsSmoothBand bTop :=
  gband_isSmoothBand (c := fun _ => 1 / 2) (h := fun _ => 0) contDiff_const contDiff_const
    (fun _ => abs_le.2 ⟨by norm_num, by norm_num⟩) (fun _ => abs_le.2 ⟨by norm_num, by norm_num⟩)

/-- The shape of the left inverse `capInv` in three differentiable functions. -/
lemma differentiableAt_capInv_shape {T R A : ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ}
    (hT : DifferentiableAt ℝ T p) (hR : DifferentiableAt ℝ R p) (hA : DifferentiableAt ℝ A p) :
    DifferentiableAt ℝ
      (fun q : ℝ × ℝ × ℝ => ((T q + 1) / 2, 4 * (2 * A q * R q / (1 + T q ^ 2) - 3 / 8))) p := by
  fun_prop (disch := positivity)

/-- The left inverse `capInv` is differentiable where the cap coordinates are those of a
point of the cap. -/
lemma differentiableAt_capInv {f : ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ} (hf : DifferentiableAt ℝ f p)
    (h1 : (f p) ^ 2 + p.2.1 ^ 2 ≠ 0) (h2 : Real.sqrt ((f p) ^ 2 + p.2.1 ^ 2) + f p ≠ 0) :
    DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ => capInv (f q) q.2.1) p := by
  have hy : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ => q.2.1) p :=
    differentiableAt_fst.comp p differentiableAt_snd
  have hρ : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ => Real.sqrt ((f q) ^ 2 + q.2.1 ^ 2)) p :=
    ((hf.pow 2).add (hy.pow 2)).sqrt h1
  have hτ : DifferentiableAt ℝ
      (fun q : ℝ × ℝ × ℝ => q.2.1 / (Real.sqrt ((f q) ^ 2 + q.2.1 ^ 2) + f q)) p := by
    fun_prop (disch := assumption)
  have hra : DifferentiableAt ℝ
      (fun q : ℝ × ℝ × ℝ => roundedAbs (q.2.1 / (Real.sqrt ((f q) ^ 2 + q.2.1 ^ 2) + f q))) p :=
    (diffAt contDiff_roundedAbs _).comp p hτ
  exact differentiableAt_capInv_shape hτ hρ hra

/-- The cap coordinates of a point of the strip satisfy the side conditions of
`differentiableAt_capInv`. -/
lemma cap_side {u : ℝ × ℝ} (hu : u ∈ strip) :
    (capX (2 * u.1 - 1) (radius u.2)) ^ 2 + (capY (2 * u.1 - 1) (radius u.2)) ^ 2 ≠ 0 ∧
      Real.sqrt ((capX (2 * u.1 - 1) (radius u.2)) ^ 2 + (capY (2 * u.1 - 1) (radius u.2)) ^ 2) +
        capX (2 * u.1 - 1) (radius u.2) ≠ 0 := by
  obtain ⟨⟨h1, h2⟩, hr1, hr2⟩ := strip_params hu
  have hr : 0 < radius u.2 := by linarith
  have ha := ra_pos (2 * u.1 - 1)
  have hs := cap_sqrt (τ := 2 * u.1 - 1) hr
  have hpos : 0 < radius u.2 * (1 + (2 * u.1 - 1) ^ 2) / (2 * roundedAbs (2 * u.1 - 1)) :=
    div_pos (mul_pos hr (by positivity)) (by linarith)
  have x0 := capX_nonneg h1 h2 hr.le
  constructor
  · intro h0
    rw [h0, Real.sqrt_zero] at hs
    linarith
  · rw [hs]
    exact ne_of_gt (by linarith)

/-- MEMBER. The left cap of the A-smoothing model is a smooth embedded band in the cube. -/
theorem aLeft_isSmoothBand : IsSmoothBand aLeft := by
  refine ⟨contDiff_aLeft.contDiffOn, aLeft_injOn, fun u hu => ?_, aLeft_mapsTo⟩
  obtain ⟨-, hr1, -⟩ := strip_params hu
  have hc : Continuous (fun v : ℝ × ℝ => radius v.2) := by
    unfold radius
    fun_prop
  have hnh : {v : ℝ × ℝ | 0 < radius v.2} ∈ nhds u :=
    (isOpen_lt continuous_const hc).mem_nhds (by show 0 < radius u.2; linarith)
  have hev : ∀ᶠ v in nhds u, capInv ((aLeft v).1 + 1) (aLeft v).2.1 = v := by
    refine Filter.eventually_of_mem hnh (fun v hv => ?_)
    have hv' : 0 < radius v.2 := hv
    show capInv (-1 + capX (2 * v.1 - 1) (radius v.2) + 1) (capY (2 * v.1 - 1) (radius v.2)) = v
    have e : -1 + capX (2 * v.1 - 1) (radius v.2) + 1 = capX (2 * v.1 - 1) (radius v.2) := by ring
    rw [e, capInv_cap hv']
    refine Prod.ext ?_ ?_
    · show (2 * v.1 - 1 + 1) / 2 = v.1
      ring
    · show 4 * (radius v.2 - 3 / 8) = v.2
      unfold radius
      ring
  have hside := cap_side hu
  have e : (aLeft u).1 + 1 = capX (2 * u.1 - 1) (radius u.2) := by
    show -1 + capX (2 * u.1 - 1) (radius u.2) + 1 = capX (2 * u.1 - 1) (radius u.2)
    ring
  have hf : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ => q.1 + 1) (aLeft u) :=
    differentiableAt_fst.add_const 1
  refine injective_fderivWithin_strip (g := fun q : ℝ × ℝ × ℝ => capInv (q.1 + 1) q.2.1)
    (diffAt contDiff_aLeft u) (differentiableAt_capInv hf ?_ ?_) hev hu
  · show ((aLeft u).1 + 1) ^ 2 + (capY (2 * u.1 - 1) (radius u.2)) ^ 2 ≠ 0
    rw [e]
    exact hside.1
  · show Real.sqrt (((aLeft u).1 + 1) ^ 2 + (capY (2 * u.1 - 1) (radius u.2)) ^ 2) +
      ((aLeft u).1 + 1) ≠ 0
    rw [e]
    exact hside.2

/-- MEMBER. The right cap of the A-smoothing model is a smooth embedded band in the cube. -/
theorem aRight_isSmoothBand : IsSmoothBand aRight := by
  refine ⟨contDiff_aRight.contDiffOn, aRight_injOn, fun u hu => ?_, aRight_mapsTo⟩
  obtain ⟨-, hr1, -⟩ := strip_params hu
  have hc : Continuous (fun v : ℝ × ℝ => radius v.2) := by
    unfold radius
    fun_prop
  have hnh : {v : ℝ × ℝ | 0 < radius v.2} ∈ nhds u :=
    (isOpen_lt continuous_const hc).mem_nhds (by show 0 < radius u.2; linarith)
  have hev : ∀ᶠ v in nhds u, capInv (1 - (aRight v).1) (aRight v).2.1 = v := by
    refine Filter.eventually_of_mem hnh (fun v hv => ?_)
    have hv' : 0 < radius v.2 := hv
    show capInv (1 - (1 - capX (2 * v.1 - 1) (radius v.2))) (capY (2 * v.1 - 1) (radius v.2)) = v
    have e : 1 - (1 - capX (2 * v.1 - 1) (radius v.2)) = capX (2 * v.1 - 1) (radius v.2) := by
      ring
    rw [e, capInv_cap hv']
    refine Prod.ext ?_ ?_
    · show (2 * v.1 - 1 + 1) / 2 = v.1
      ring
    · show 4 * (radius v.2 - 3 / 8) = v.2
      unfold radius
      ring
  have hside := cap_side hu
  have e : 1 - (aRight u).1 = capX (2 * u.1 - 1) (radius u.2) := by
    show 1 - (1 - capX (2 * u.1 - 1) (radius u.2)) = capX (2 * u.1 - 1) (radius u.2)
    ring
  have hf : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ => 1 - q.1) (aRight u) :=
    differentiableAt_fst.const_sub 1
  refine injective_fderivWithin_strip (g := fun q : ℝ × ℝ × ℝ => capInv (1 - q.1) q.2.1)
    (diffAt contDiff_aRight u) (differentiableAt_capInv hf ?_ ?_) hev hu
  · show (1 - (aRight u).1) ^ 2 + (capY (2 * u.1 - 1) (radius u.2)) ^ 2 ≠ 0
    rw [e]
    exact hside.1
  · show Real.sqrt ((1 - (aRight u).1) ^ 2 + (capY (2 * u.1 - 1) (radius u.2)) ^ 2) +
      (1 - (aRight u).1) ≠ 0
    rw [e]
    exact hside.2

/-- The set swept by two strip maps over the part `[0,1] × K` of the strip. The band of
`CubeTangle.ofStrips f g` is `sweep f g (Icc 0 1)`, its core `sweep f g {1/2}`. -/
def sweep (f g : ℝ × ℝ → ℝ × ℝ × ℝ) (K : Set ℝ) : Set (ℝ × ℝ × ℝ) :=
  f '' (Icc (0 : ℝ) 1 ×ˢ K) ∪ g '' (Icc (0 : ℝ) 1 ×ˢ K)

lemma band_eq_sweep (f g : ℝ × ℝ → ℝ × ℝ × ℝ) :
    (CubeTangle.ofStrips f g).band = sweep f g (Icc (0 : ℝ) 1) := rfl

lemma core_eq_sweep (f g : ℝ × ℝ → ℝ × ℝ × ℝ) :
    (CubeTangle.ofStrips f g).core = sweep f g {(1 / 2 : ℝ)} := rfl

/-- The second coordinates met by a model over a set `K` of transverse parameters, where
its strands are straight: the distances `radius t`, `t ∈ K`, on either side of the axis. -/
def Q (K : Set ℝ) (y : ℝ) : Prop := (∃ t ∈ K, y = radius t) ∨ ∃ t ∈ K, y = -radius t

/-- The second coordinates of the four straight stubs: within `1/8` of `1/2` or of `-1/2`. -/
def inBand (y : ℝ) : Prop := |y - 1 / 2| ≤ 1 / 8 ∨ |y + 1 / 2| ≤ 1 / 8

/-- The second coordinates of the core lines of the four straight stubs: `1/2` or `-1/2`. -/
def onCore (y : ℝ) : Prop := y = 1 / 2 ∨ y = -1 / 2

lemma Q_Icc (y : ℝ) : Q (Icc (0 : ℝ) 1) y ↔ inBand y := by
  unfold Q inBand radius
  constructor
  · rintro (⟨t, ⟨h0, h1⟩, rfl⟩ | ⟨t, ⟨h0, h1⟩, rfl⟩)
    · left
      rw [abs_le]
      constructor <;> linarith
    · right
      rw [abs_le]
      constructor <;> linarith
  · rintro (h | h)
    · rw [abs_le] at h
      exact Or.inl ⟨4 * (y - 3 / 8), ⟨by linarith [h.1], by linarith [h.2]⟩, by ring⟩
    · rw [abs_le] at h
      exact Or.inr ⟨4 * (-y - 3 / 8), ⟨by linarith [h.1], by linarith [h.2]⟩, by ring⟩

lemma Q_half (y : ℝ) : Q {(1 / 2 : ℝ)} y ↔ onCore y := by
  unfold Q onCore radius
  constructor
  · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · left
      rw [mem_singleton_iff.1 ht]
      norm_num
    · right
      rw [mem_singleton_iff.1 ht]
      norm_num
  · rintro (h | h)
    · exact Or.inl ⟨1 / 2, mem_singleton _, by rw [h]; norm_num⟩
    · exact Or.inr ⟨1 / 2, mem_singleton _, by rw [h]; norm_num⟩

/-- A set of transverse parameters in `[0,1]`, symmetric about `1/2`. -/
structure SymK (K : Set ℝ) : Prop where
  sub : K ⊆ Icc (0 : ℝ) 1
  symm : ∀ t ∈ K, 1 - t ∈ K

lemma sym_Icc : SymK (Icc (0 : ℝ) 1) :=
  ⟨fun _ h => h, fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩

lemma sym_half : SymK {(1 / 2 : ℝ)} :=
  ⟨fun t ht => by rw [mem_singleton_iff.1 ht]; exact ⟨by norm_num, by norm_num⟩,
    fun t ht => by rw [mem_singleton_iff.1 ht, mem_singleton_iff]; norm_num⟩

lemma radius_bounds {K : Set ℝ} (hK : SymK K) {t : ℝ} (ht : t ∈ K) :
    3 / 8 ≤ radius t ∧ radius t ≤ 5 / 8 := by
  have h := hK.sub ht
  unfold radius
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- Bounds for the points of a set described by `Q`. -/
lemma Q_bounds {K : Set ℝ} (hK : SymK K) {y : ℝ} (h : Q K y) : |y| ≤ 5 / 8 := by
  rcases h with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
  · have hb := radius_bounds hK ht
    rw [abs_le]
    constructor <;> linarith [hb.1, hb.2]
  · have hb := radius_bounds hK ht
    rw [abs_le]
    constructor <;> linarith [hb.1, hb.2]

/-- The B-smoothing model over `K`, everywhere. -/
lemma b_mem {K : Set ℝ} (hK : SymK K) {p : ℝ × ℝ × ℝ} :
    p ∈ sweep bBottom bTop K ↔ |p.1| ≤ 1 ∧ Q K p.2.1 ∧ p.2.2 = 0 := by
  unfold sweep
  rw [bBottom_eq, bTop_eq, gband_image, gband_image]
  constructor
  · rintro (⟨hx, ⟨t, ht, hy⟩, hz⟩ | ⟨hx, ⟨t, ht, hy⟩, hz⟩)
    · refine ⟨hx, Or.inr ⟨1 - t, hK.symm t ht, ?_⟩, hz⟩
      rw [radius_one_sub, hy]
      ring
    · refine ⟨hx, Or.inl ⟨t, ht, ?_⟩, hz⟩
      rw [hy]
      ring
  · rintro ⟨hx, ⟨t, ht, hy⟩ | ⟨t, ht, hy⟩, hz⟩
    · refine Or.inr ⟨hx, ⟨t, ht, ?_⟩, hz⟩
      rw [hy]
      ring
    · refine Or.inl ⟨hx, ⟨1 - t, hK.symm t ht, ?_⟩, hz⟩
      rw [radius_one_sub, hy]
      ring

/-- The crossing model over `K`, in coordinates. -/
lemma crossing_mem (K : Set ℝ) {p : ℝ × ℝ × ℝ} :
    p ∈ sweep crossingOver crossingUnder K ↔
      (|p.1| ≤ 1 ∧ (∃ t ∈ K, p.2.1 = shift p.1 + (radius t - 1 / 2)) ∧ p.2.2 = lift p.1) ∨
        (|p.1| ≤ 1 ∧ (∃ t ∈ K, p.2.1 = -shift p.1 + (radius t - 1 / 2)) ∧ p.2.2 = -lift p.1) := by
  unfold sweep
  rw [crossingOver_eq, crossingUnder_eq, gband_image, gband_image]
  exact Iff.rfl

/-- The crossing model over `K` where `15/16 < |x|`. -/
lemma crossing_near {K : Set ℝ} (hK : SymK K) {p : ℝ × ℝ × ℝ} (hx : 15 / 16 < |p.1|) :
    p ∈ sweep crossingOver crossingUnder K ↔ |p.1| ≤ 1 ∧ Q K p.2.1 ∧ p.2.2 = 0 := by
  rw [crossing_mem]
  rcases lt_abs.1 hx with h | h
  · have hs : shift p.1 = 1 / 2 := shift_of_ge (by linarith)
    have hl : lift p.1 = 0 := lift_of_ge (by linarith)
    rw [hs, hl]
    constructor
    · rintro (⟨a, ⟨t, ht, hy⟩, c⟩ | ⟨a, ⟨t, ht, hy⟩, c⟩)
      · exact ⟨a, Or.inl ⟨t, ht, by rw [hy]; ring⟩, c⟩
      · refine ⟨a, Or.inr ⟨1 - t, hK.symm t ht, ?_⟩, by rw [c]; ring⟩
        rw [radius_one_sub, hy]
        ring
    · rintro ⟨a, ⟨t, ht, hy⟩ | ⟨t, ht, hy⟩, c⟩
      · exact Or.inl ⟨a, ⟨t, ht, by rw [hy]; ring⟩, c⟩
      · refine Or.inr ⟨a, ⟨1 - t, hK.symm t ht, ?_⟩, by rw [c]; ring⟩
        rw [radius_one_sub, hy]
        ring
  · have hs : shift p.1 = -1 / 2 := shift_of_le (by linarith)
    have hl : lift p.1 = 0 := lift_of_le (by linarith)
    rw [hs, hl]
    constructor
    · rintro (⟨a, ⟨t, ht, hy⟩, c⟩ | ⟨a, ⟨t, ht, hy⟩, c⟩)
      · refine ⟨a, Or.inr ⟨1 - t, hK.symm t ht, ?_⟩, c⟩
        rw [radius_one_sub, hy]
        ring
      · exact ⟨a, Or.inl ⟨t, ht, by rw [hy]; ring⟩, by rw [c]; ring⟩
    · rintro ⟨a, ⟨t, ht, hy⟩ | ⟨t, ht, hy⟩, c⟩
      · exact Or.inr ⟨a, ⟨t, ht, by rw [hy]; ring⟩, by rw [c]; ring⟩
      · refine Or.inl ⟨a, ⟨1 - t, hK.symm t ht, ?_⟩, c⟩
        rw [radius_one_sub, hy]
        ring

/-- Bounds for the crossing model over `K`. -/
lemma crossing_bounds {K : Set ℝ} (hK : SymK K) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ sweep crossingOver crossingUnder K) :
    |p.1| ≤ 1 ∧ |p.2.1| ≤ 5 / 8 ∧ |p.2.2| ≤ 1 / 2 := by
  have hs := shift_bounds p.1
  have l0 := lift_nonneg p.1
  have l1 := lift_le p.1
  rcases (crossing_mem K).1 hp with ⟨a, ⟨t, ht, hy⟩, c⟩ | ⟨a, ⟨t, ht, hy⟩, c⟩
  · have hb := radius_bounds hK ht
    exact ⟨a, abs_le.2 ⟨by linarith [hs.1, hb.1], by linarith [hs.2, hb.2]⟩,
      abs_le.2 ⟨by linarith, by linarith⟩⟩
  · have hb := radius_bounds hK ht
    exact ⟨a, abs_le.2 ⟨by linarith [hs.2, hb.1], by linarith [hs.1, hb.2]⟩,
      abs_le.2 ⟨by linarith, by linarith⟩⟩

/-- Bounds for the B-smoothing model over `K`. -/
lemma b_bounds {K : Set ℝ} (hK : SymK K) {p : ℝ × ℝ × ℝ} (hp : p ∈ sweep bBottom bTop K) :
    |p.1| ≤ 1 ∧ |p.2.1| ≤ 5 / 8 ∧ |p.2.2| ≤ 1 / 2 := by
  obtain ⟨a, b, c⟩ := (b_mem hK).1 hp
  exact ⟨a, Q_bounds hK b, by rw [c]; norm_num⟩

/-- The first coordinate of a point of the A-smoothing model over `K`: a left cap or a
right cap. -/
lemma a_x {K : Set ℝ} (hK : SymK K) {p : ℝ × ℝ × ℝ} (hp : p ∈ sweep aLeft aRight K) :
    ((-1 ≤ p.1 ∧ p.1 ≤ -3 / 8) ∨ (3 / 8 ≤ p.1 ∧ p.1 ≤ 1)) ∧ |p.2.1| ≤ 5 / 8 ∧ p.2.2 = 0 := by
  have hp' : p ∈ aLeft '' (Icc (0 : ℝ) 1 ×ˢ K) ∪ aRight '' (Icc (0 : ℝ) 1 ×ˢ K) := hp
  rcases hp' with ⟨u, ⟨⟨h1, h2⟩, h3⟩, rfl⟩ | ⟨u, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
  · have hb := radius_bounds hK h3
    have x0 := capX_nonneg (τ := 2 * u.1 - 1) (by linarith) (by linarith)
      (by linarith [hb.1] : (0 : ℝ) ≤ radius u.2)
    have x1 := capX_le (τ := 2 * u.1 - 1) (by linarith [hb.1] : (0 : ℝ) ≤ radius u.2)
    have y1 := abs_le.1 (capY_abs_le (τ := 2 * u.1 - 1) (by linarith [hb.1] : (0 : ℝ) ≤ radius u.2))
    refine ⟨Or.inl ⟨?_, ?_⟩, ?_, rfl⟩
    · show -1 ≤ -1 + capX (2 * u.1 - 1) (radius u.2)
      linarith
    · show -1 + capX (2 * u.1 - 1) (radius u.2) ≤ -3 / 8
      linarith [hb.2]
    · show |capY (2 * u.1 - 1) (radius u.2)| ≤ 5 / 8
      rw [abs_le]
      constructor <;> linarith [y1.1, y1.2, hb.2]
  · have hb := radius_bounds hK h3
    have x0 := capX_nonneg (τ := 2 * u.1 - 1) (by linarith) (by linarith)
      (by linarith [hb.1] : (0 : ℝ) ≤ radius u.2)
    have x1 := capX_le (τ := 2 * u.1 - 1) (by linarith [hb.1] : (0 : ℝ) ≤ radius u.2)
    have y1 := abs_le.1 (capY_abs_le (τ := 2 * u.1 - 1) (by linarith [hb.1] : (0 : ℝ) ≤ radius u.2))
    refine ⟨Or.inr ⟨?_, ?_⟩, ?_, rfl⟩
    · show 3 / 8 ≤ 1 - capX (2 * u.1 - 1) (radius u.2)
      linarith [hb.2]
    · show 1 - capX (2 * u.1 - 1) (radius u.2) ≤ 1
      linarith
    · show |capY (2 * u.1 - 1) (radius u.2)| ≤ 5 / 8
      rw [abs_le]
      constructor <;> linarith [y1.1, y1.2, hb.2]

/-- Bounds for the A-smoothing model over `K`. -/
lemma a_bounds {K : Set ℝ} (hK : SymK K) {p : ℝ × ℝ × ℝ} (hp : p ∈ sweep aLeft aRight K) :
    |p.1| ≤ 1 ∧ |p.2.1| ≤ 5 / 8 ∧ |p.2.2| ≤ 1 / 2 := by
  obtain ⟨hx, hy, hz⟩ := a_x hK hp
  refine ⟨?_, hy, by rw [hz]; norm_num⟩
  rw [abs_le]
  rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · constructor <;> linarith
  · constructor <;> linarith

/-- The A-smoothing model over `K` where `15/16 < |x|`. -/
lemma a_near {K : Set ℝ} (hK : SymK K) {p : ℝ × ℝ × ℝ} (hx : 15 / 16 < |p.1|) :
    p ∈ sweep aLeft aRight K ↔ |p.1| ≤ 1 ∧ Q K p.2.1 ∧ p.2.2 = 0 := by
  constructor
  · intro hp
    have hb := a_bounds hK hp
    refine ⟨hb.1, ?_, (a_x hK hp).2.2⟩
    have hp' : p ∈ aLeft '' (Icc (0 : ℝ) 1 ×ˢ K) ∪ aRight '' (Icc (0 : ℝ) 1 ×ˢ K) := hp
    rcases hp' with ⟨u, ⟨⟨h1, h2⟩, h3⟩, rfl⟩ | ⟨u, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
    · have hr := radius_bounds hK h3
      have x1 := capX_le (τ := 2 * u.1 - 1) (by linarith [hr.1] : (0 : ℝ) ≤ radius u.2)
      have hx' : 15 / 16 < |-1 + capX (2 * u.1 - 1) (radius u.2)| := hx
      have hX : capX (2 * u.1 - 1) (radius u.2) < 1 / 16 := by
        rcases lt_abs.1 hx' with h | h
        · linarith [hr.2]
        · linarith
      rcases cap_near_fwd hr.1 hX with h | h
      · exact Or.inl ⟨u.2, h3, h⟩
      · exact Or.inr ⟨u.2, h3, h⟩
    · have hr := radius_bounds hK h3
      have x1 := capX_le (τ := 2 * u.1 - 1) (by linarith [hr.1] : (0 : ℝ) ≤ radius u.2)
      have hx' : 15 / 16 < |1 - capX (2 * u.1 - 1) (radius u.2)| := hx
      have hX : capX (2 * u.1 - 1) (radius u.2) < 1 / 16 := by
        rcases lt_abs.1 hx' with h | h
        · linarith
        · linarith [hr.2]
      rcases cap_near_fwd hr.1 hX with h | h
      · exact Or.inl ⟨u.2, h3, h⟩
      · exact Or.inr ⟨u.2, h3, h⟩
  · rintro ⟨hx1, hq, hz⟩
    rw [abs_le] at hx1
    rcases lt_abs.1 hx with h | h
    ·
      rcases hq with ⟨t, ht, hy⟩ | ⟨t, ht, hy⟩
      · have hr := radius_bounds hK ht
        obtain ⟨-, s, hs0, hs1, hX, hY⟩ := cap_solve (A := 1 - p.1) (r := radius t)
          (by linarith [hx1.2]) (by linarith) hr.1
        refine Or.inr ⟨(s, t), Set.mk_mem_prod ⟨hs0, hs1⟩ ht, ?_⟩
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · show 1 - capX (2 * s - 1) (radius t) = p.1
          rw [hX]
          ring
        · show capY (2 * s - 1) (radius t) = p.2.1
          rw [hY, hy]
        · show (0 : ℝ) = p.2.2
          rw [hz]
      · have hr := radius_bounds hK ht
        obtain ⟨⟨s, hs0, hs1, hX, hY⟩, -⟩ := cap_solve (A := 1 - p.1) (r := radius t)
          (by linarith [hx1.2]) (by linarith) hr.1
        refine Or.inr ⟨(s, t), Set.mk_mem_prod ⟨hs0, hs1⟩ ht, ?_⟩
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · show 1 - capX (2 * s - 1) (radius t) = p.1
          rw [hX]
          ring
        · show capY (2 * s - 1) (radius t) = p.2.1
          rw [hY, hy]
        · show (0 : ℝ) = p.2.2
          rw [hz]
    ·
      rcases hq with ⟨t, ht, hy⟩ | ⟨t, ht, hy⟩
      · have hr := radius_bounds hK ht
        obtain ⟨-, s, hs0, hs1, hX, hY⟩ := cap_solve (A := p.1 + 1) (r := radius t)
          (by linarith [hx1.1]) (by linarith) hr.1
        refine Or.inl ⟨(s, t), Set.mk_mem_prod ⟨hs0, hs1⟩ ht, ?_⟩
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · show -1 + capX (2 * s - 1) (radius t) = p.1
          rw [hX]
          ring
        · show capY (2 * s - 1) (radius t) = p.2.1
          rw [hY, hy]
        · show (0 : ℝ) = p.2.2
          rw [hz]
      · have hr := radius_bounds hK ht
        obtain ⟨⟨s, hs0, hs1, hX, hY⟩, -⟩ := cap_solve (A := p.1 + 1) (r := radius t)
          (by linarith [hx1.1]) (by linarith) hr.1
        refine Or.inl ⟨(s, t), Set.mk_mem_prod ⟨hs0, hs1⟩ ht, ?_⟩
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · show -1 + capX (2 * s - 1) (radius t) = p.1
          rw [hX]
          ring
        · show capY (2 * s - 1) (radius t) = p.2.1
          rw [hY, hy]
        · show (0 : ℝ) = p.2.2
          rw [hz]

/-- A set that is described by `Q K` where `15/16 < |x|` and stays away from the other
faces meets the collar in the four stubs over `K`. -/
lemma inter_collar {B : Set (ℝ × ℝ × ℝ)} {K : Set ℝ}
    (hN : ∀ p ∈ B, |p.1| ≤ 1 ∧ |p.2.1| ≤ 5 / 8 ∧ |p.2.2| ≤ 1 / 2)
    (hS : ∀ p, 15 / 16 < |p.1| → (p ∈ B ↔ |p.1| ≤ 1 ∧ Q K p.2.1 ∧ p.2.2 = 0)) :
    B ∩ collar (15 / 16) = {p | 15 / 16 < |p.1| ∧ |p.1| ≤ 1 ∧ Q K p.2.1 ∧ p.2.2 = 0} := by
  ext p
  constructor
  · rintro ⟨hb, hc⟩
    obtain ⟨n1, n2, n3⟩ := hN p hb
    have hx : 15 / 16 < |p.1| := by
      rcases hc with h | h | h
      · exact h
      · linarith
      · linarith
    exact ⟨hx, (hS p hx).1 hb⟩
  · rintro ⟨hx, hrest⟩
    exact ⟨(hS p hx).2 hrest, Or.inl hx⟩

/-- Such a set meets the boundary of the cube in the four end pieces over `K`. -/
lemma inter_frontier {B : Set (ℝ × ℝ × ℝ)} {K : Set ℝ}
    (hN : ∀ p ∈ B, |p.1| ≤ 1 ∧ |p.2.1| ≤ 5 / 8 ∧ |p.2.2| ≤ 1 / 2)
    (hS : ∀ p, 15 / 16 < |p.1| → (p ∈ B ↔ |p.1| ≤ 1 ∧ Q K p.2.1 ∧ p.2.2 = 0)) :
    B ∩ frontier (Icc (-1 : ℝ × ℝ × ℝ) 1) = {p | |p.1| = 1 ∧ Q K p.2.1 ∧ p.2.2 = 0} := by
  rw [frontier_cube]
  ext p
  constructor
  · rintro ⟨hb, -, hf⟩
    obtain ⟨n1, n2, n3⟩ := hN p hb
    have hx : |p.1| = 1 := by
      rcases hf with h | h | h
      · exact h
      · linarith
      · linarith
    have hx' : 15 / 16 < |p.1| := by rw [hx]; norm_num
    obtain ⟨-, h2, h3⟩ := (hS p hx').1 hb
    exact ⟨hx, h2, h3⟩
  · rintro ⟨hx, h2, h3⟩
    have hx' : 15 / 16 < |p.1| := by rw [hx]; norm_num
    have hb := (hS p hx').2 ⟨le_of_eq hx, h2, h3⟩
    obtain ⟨n1, n2, n3⟩ := hN p hb
    exact ⟨hb, ⟨n1, by linarith, by linarith⟩, Or.inl hx⟩

/-- The four straight stubs on the collar, with second coordinates in `P`. -/
def stubs (P : ℝ → Prop) : Set (ℝ × ℝ × ℝ) :=
  {p | 15 / 16 < |p.1| ∧ |p.1| ≤ 1 ∧ P p.2.1 ∧ p.2.2 = 0}

/-- The four end pieces on the faces `x = ±1`, with second coordinates in `P`. -/
def ends (P : ℝ → Prop) : Set (ℝ × ℝ × ℝ) := {p | |p.1| = 1 ∧ P p.2.1 ∧ p.2.2 = 0}

lemma stubs_Q_Icc : {p : ℝ × ℝ × ℝ | 15 / 16 < |p.1| ∧ |p.1| ≤ 1 ∧ Q (Icc (0 : ℝ) 1) p.2.1 ∧
    p.2.2 = 0} = stubs inBand := by
  ext p
  exact ⟨fun h => ⟨h.1, h.2.1, (Q_Icc _).1 h.2.2.1, h.2.2.2⟩,
    fun h => ⟨h.1, h.2.1, (Q_Icc _).2 h.2.2.1, h.2.2.2⟩⟩

lemma stubs_Q_half : {p : ℝ × ℝ × ℝ | 15 / 16 < |p.1| ∧ |p.1| ≤ 1 ∧ Q {(1 / 2 : ℝ)} p.2.1 ∧
    p.2.2 = 0} = stubs onCore := by
  ext p
  exact ⟨fun h => ⟨h.1, h.2.1, (Q_half _).1 h.2.2.1, h.2.2.2⟩,
    fun h => ⟨h.1, h.2.1, (Q_half _).2 h.2.2.1, h.2.2.2⟩⟩

lemma ends_Q_Icc : {p : ℝ × ℝ × ℝ | |p.1| = 1 ∧ Q (Icc (0 : ℝ) 1) p.2.1 ∧ p.2.2 = 0} =
    ends inBand := by
  ext p
  exact ⟨fun h => ⟨h.1, (Q_Icc _).1 h.2.1, h.2.2⟩, fun h => ⟨h.1, (Q_Icc _).2 h.2.1, h.2.2⟩⟩

lemma ends_Q_half : {p : ℝ × ℝ × ℝ | |p.1| = 1 ∧ Q {(1 / 2 : ℝ)} p.2.1 ∧ p.2.2 = 0} =
    ends onCore := by
  ext p
  exact ⟨fun h => ⟨h.1, (Q_half _).1 h.2.1, h.2.2⟩, fun h => ⟨h.1, (Q_half _).2 h.2.1, h.2.2⟩⟩

/-- MEMBER. On the collar the band of the crossing model is the four straight stubs
`15/16 < |x| ≤ 1`, `|y ∓ 1/2| ≤ 1/8`, `z = 0`. -/
theorem crossing_band_inter_collar : crossing.band ∩ collar (15 / 16) = stubs inBand := by
  rw [← stubs_Q_Icc]
  exact inter_collar (fun p hp => crossing_bounds sym_Icc hp) (fun p hx => crossing_near sym_Icc hx)

/-- MEMBER. On the collar the core of the crossing model is the four core lines `y = ±1/2`,
`z = 0` of the stubs. -/
theorem crossing_core_inter_collar : crossing.core ∩ collar (15 / 16) = stubs onCore := by
  rw [← stubs_Q_half]
  exact inter_collar (fun p hp => crossing_bounds sym_half hp)
    (fun p hx => crossing_near sym_half hx)

/-- MEMBER. On the collar the band of the A-smoothing model is the same four stubs. -/
theorem aSmoothing_band_inter_collar : aSmoothing.band ∩ collar (15 / 16) = stubs inBand := by
  rw [← stubs_Q_Icc]
  exact inter_collar (fun p hp => a_bounds sym_Icc hp) (fun p hx => a_near sym_Icc hx)

/-- MEMBER. On the collar the core of the A-smoothing model is the same four core lines. -/
theorem aSmoothing_core_inter_collar : aSmoothing.core ∩ collar (15 / 16) = stubs onCore := by
  rw [← stubs_Q_half]
  exact inter_collar (fun p hp => a_bounds sym_half hp) (fun p hx => a_near sym_half hx)

/-- MEMBER. On the collar the band of the B-smoothing model is the same four stubs. -/
theorem bSmoothing_band_inter_collar : bSmoothing.band ∩ collar (15 / 16) = stubs inBand := by
  rw [← stubs_Q_Icc]
  exact inter_collar (fun p hp => b_bounds sym_Icc hp) (fun p _ => b_mem sym_Icc)

/-- MEMBER. On the collar the core of the B-smoothing model is the same four core lines. -/
theorem bSmoothing_core_inter_collar : bSmoothing.core ∩ collar (15 / 16) = stubs onCore := by
  rw [← stubs_Q_half]
  exact inter_collar (fun p hp => b_bounds sym_half hp) (fun p _ => b_mem sym_half)

/-- MEMBER. The three models coincide, bands and cores, on an open set that contains the boundary
of the cube: the collar `collar (15 / 16)`. -/
theorem models_agree_near_boundary :
    IsOpen (collar (15 / 16)) ∧ frontier (Icc (-1 : ℝ × ℝ × ℝ) 1) ⊆ collar (15 / 16) ∧
      crossing.band ∩ collar (15 / 16) = aSmoothing.band ∩ collar (15 / 16) ∧
      aSmoothing.band ∩ collar (15 / 16) = bSmoothing.band ∩ collar (15 / 16) ∧
      crossing.core ∩ collar (15 / 16) = aSmoothing.core ∩ collar (15 / 16) ∧
      aSmoothing.core ∩ collar (15 / 16) = bSmoothing.core ∩ collar (15 / 16) :=
  ⟨isOpen_collar _, frontier_subset_collar (by norm_num),
    crossing_band_inter_collar.trans aSmoothing_band_inter_collar.symm,
    aSmoothing_band_inter_collar.trans bSmoothing_band_inter_collar.symm,
    crossing_core_inter_collar.trans aSmoothing_core_inter_collar.symm,
    aSmoothing_core_inter_collar.trans bSmoothing_core_inter_collar.symm⟩

/-- MEMBER. The band of the crossing model meets the boundary of the cube exactly in the four
end segments `x = ±1`, `|y ∓ 1/2| ≤ 1/8`, `z = 0`. -/
theorem crossing_band_inter_frontier :
    crossing.band ∩ frontier (Icc (-1 : ℝ × ℝ × ℝ) 1) = ends inBand := by
  rw [← ends_Q_Icc]
  exact inter_frontier (fun p hp => crossing_bounds sym_Icc hp)
    (fun p hx => crossing_near sym_Icc hx)

/-- MEMBER. The core of the crossing model meets the boundary of the cube exactly in the four
mid-points `(±1, ±1/2, 0)` of the end segments. -/
theorem crossing_core_inter_frontier :
    crossing.core ∩ frontier (Icc (-1 : ℝ × ℝ × ℝ) 1) = ends onCore := by
  rw [← ends_Q_half]
  exact inter_frontier (fun p hp => crossing_bounds sym_half hp)
    (fun p hx => crossing_near sym_half hx)

/-- MEMBER. The band of the A-smoothing model meets the boundary of the cube exactly in the four
end segments. -/
theorem aSmoothing_band_inter_frontier :
    aSmoothing.band ∩ frontier (Icc (-1 : ℝ × ℝ × ℝ) 1) = ends inBand := by
  rw [← ends_Q_Icc]
  exact inter_frontier (fun p hp => a_bounds sym_Icc hp) (fun p hx => a_near sym_Icc hx)

/-- MEMBER. The core of the A-smoothing model meets the boundary of the cube exactly in the four
mid-points of the end segments. -/
theorem aSmoothing_core_inter_frontier :
    aSmoothing.core ∩ frontier (Icc (-1 : ℝ × ℝ × ℝ) 1) = ends onCore := by
  rw [← ends_Q_half]
  exact inter_frontier (fun p hp => a_bounds sym_half hp) (fun p hx => a_near sym_half hx)

/-- MEMBER. The band of the B-smoothing model meets the boundary of the cube exactly in the four
end segments. -/
theorem bSmoothing_band_inter_frontier :
    bSmoothing.band ∩ frontier (Icc (-1 : ℝ × ℝ × ℝ) 1) = ends inBand := by
  rw [← ends_Q_Icc]
  exact inter_frontier (fun p hp => b_bounds sym_Icc hp) (fun p _ => b_mem sym_Icc)

/-- MEMBER. The core of the B-smoothing model meets the boundary of the cube exactly in the four
mid-points of the end segments. -/
theorem bSmoothing_core_inter_frontier :
    bSmoothing.core ∩ frontier (Icc (-1 : ℝ × ℝ × ℝ) 1) = ends onCore := by
  rw [← ends_Q_half]
  exact inter_frontier (fun p hp => b_bounds sym_half hp) (fun p _ => b_mem sym_half)

/-- BRIDGE. The four end segments of the models are the four end segments of the library's
present pictures (`Kauffman.endSW`, `endNW`, `endSE`, `endNE`), read in `ℝ³`. -/
theorem ends_eq_present_ends : ends inBand = Subtype.val ''
    (_root_.Kauffman.endSW ∪ _root_.Kauffman.endNW ∪ _root_.Kauffman.endSE ∪
      _root_.Kauffman.endNE) := by
  ext p
  constructor
  · rintro ⟨hx, hb, hz⟩
    have hcube : p ∈ Icc (-1 : ℝ × ℝ × ℝ) 1 := by
      refine mem_cube.2 ⟨le_of_eq hx, ?_, by rw [hz]; norm_num⟩
      rcases hb with h | h
      · rw [abs_le] at h ⊢
        constructor <;> linarith [h.1, h.2]
      · rw [abs_le] at h ⊢
        constructor <;> linarith [h.1, h.2]
    refine ⟨⟨p, hcube⟩, ?_, rfl⟩
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.1 hx with h1 | h1
    · rcases hb with h | h
      · exact Or.inr ⟨h1, h, hz⟩
      · refine Or.inl (Or.inr ⟨h1, ?_, hz⟩)
        rw [abs_le] at h ⊢
        constructor <;> linarith [h.1, h.2]
    · rcases hb with h | h
      · exact Or.inl (Or.inl (Or.inr ⟨h1, h, hz⟩))
      · refine Or.inl (Or.inl (Or.inl ⟨h1, ?_, hz⟩))
        rw [abs_le] at h ⊢
        constructor <;> linarith [h.1, h.2]
  · rintro ⟨q, hq, rfl⟩
    rcases hq with ((⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) | ⟨h1, h2, h3⟩) | ⟨h1, h2, h3⟩
    · refine ⟨by rw [h1]; norm_num, Or.inr ?_, h3⟩
      rw [abs_le] at h2 ⊢
      constructor <;> linarith [h2.1, h2.2]
    · exact ⟨by rw [h1]; norm_num, Or.inl h2, h3⟩
    · refine ⟨by rw [h1]; norm_num, Or.inr ?_, h3⟩
      rw [abs_le] at h2 ⊢
      constructor <;> linarith [h2.1, h2.2]
    · exact ⟨by rw [h1]; norm_num, Or.inl h2, h3⟩

/-- The mid-point of the core of the left cap. -/
lemma aLeft_mid : aLeft (1 / 2, 1 / 2) = (-2 / 3, 0, 0) := by
  have e : 2 * (1 / 2 : ℝ) - 1 = 0 := by norm_num
  have hra : roundedAbs 0 = 3 / 4 := ra_of_mid (by norm_num) (by norm_num)
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · show -1 + radius (1 / 2) * (1 - (2 * (1 / 2 : ℝ) - 1) ^ 2) /
      (2 * roundedAbs (2 * (1 / 2 : ℝ) - 1)) = -2 / 3
    rw [e, hra]
    unfold radius
    norm_num
  · show radius (1 / 2) * (2 * (1 / 2 : ℝ) - 1) / roundedAbs (2 * (1 / 2 : ℝ) - 1) = 0
    rw [e, hra]
    unfold radius
    norm_num

/-- MEMBER (which smoothing is which). Kauffman's rule in the models: the over-strand of the
crossing runs from south-west to north-east (its core passes through `(1/4, 1/4)` at height
`1/2`); the A-smoothing joins the north and the south regions, so its band misses the line
`x = 0` and its core passes through `(-2/3, 0, 0)`; the B-smoothing joins the west and the east
regions, so its band misses the line `y = 0` and its core passes through `(0, 1/2, 0)`, which is
not on the A-smoothing. This is the reading of the row `smoothing_conventions` of the library's
present pictures. -/
theorem kauffman_rule :
    ((1 / 4 : ℝ), (1 / 4 : ℝ), (1 / 2 : ℝ)) ∈ crossing.core ∧
      ((-2 / 3 : ℝ), (0 : ℝ), (0 : ℝ)) ∈ aSmoothing.core ∧
      (∀ p ∈ aSmoothing.band, p.1 ≠ 0) ∧
      ((0 : ℝ), (1 / 2 : ℝ), (0 : ℝ)) ∈ bSmoothing.core ∧
      (∀ p ∈ bSmoothing.band, p.2.1 ≠ 0) ∧
      ((0 : ℝ), (1 / 2 : ℝ), (0 : ℝ)) ∉ aSmoothing.band := by
  have hA : ∀ p ∈ aSmoothing.band, p.1 ≠ 0 := by
    intro p hp h0
    rcases (a_x sym_Icc hp).1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · linarith
    · linarith
  refine ⟨?_, ?_, hA, ?_, ?_, fun h => hA _ h rfl⟩
  · refine (crossing_mem {(1 / 2 : ℝ)}).2 (Or.inl ⟨?_, ⟨1 / 2, mem_singleton _, ?_⟩, ?_⟩)
    · show |(1 / 4 : ℝ)| ≤ 1
      rw [abs_le]
      constructor <;> norm_num
    · show (1 / 4 : ℝ) = shift (1 / 4) + (radius (1 / 2) - 1 / 2)
      rw [shift_quarter]
      unfold radius
      norm_num
    · show (1 / 2 : ℝ) = lift (1 / 4)
      rw [lift_quarter]
  · exact Or.inl ⟨(1 / 2, 1 / 2), Set.mk_mem_prod ⟨by norm_num, by norm_num⟩ (mem_singleton _),
      aLeft_mid⟩
  · refine (b_mem sym_half).2 ⟨?_, Or.inl ⟨1 / 2, mem_singleton _, ?_⟩, rfl⟩
    · show |(0 : ℝ)| ≤ 1
      simp
    · show (1 / 2 : ℝ) = radius (1 / 2)
      unfold radius
      norm_num
  · intro p hp h0
    obtain ⟨-, hq, -⟩ := (b_mem sym_Icc).1 hp
    rcases hq with ⟨t, ht, hy⟩ | ⟨t, ht, hy⟩
    · have hb := radius_bounds sym_Icc ht
      linarith [hb.1]
    · have hb := radius_bounds sym_Icc ht
      linarith [hb.1]

/-- REFUSAL. The two smoothings are different sets. -/
theorem aSmoothing_ne_bSmoothing : aSmoothing.band ≠ bSmoothing.band := by
  intro h
  have h1 : ((0 : ℝ), (1 / 2 : ℝ), (0 : ℝ)) ∈ bSmoothing.band := by
    refine (b_mem sym_Icc).2 ⟨?_, Or.inl ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩, rfl⟩
    · show |(0 : ℝ)| ≤ 1
      simp
    · show (1 / 2 : ℝ) = radius (1 / 2)
      unfold radius
      norm_num
  rw [← h] at h1
  exact kauffman_rule.2.2.2.2.2 h1

/-- REFUSAL. The two strands of the crossing model are disjoint. -/
theorem crossing_strands_disjoint :
    Disjoint (crossingOver '' strip) (crossingUnder '' strip) := by
  rw [Set.disjoint_left]
  intro p h1 h2
  have h1' : p ∈ gband shift lift '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := h1
  have h2' : p ∈ gband (fun x => -shift x) (fun x => -lift x) ''
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := h2
  rw [gband_image] at h1' h2'
  obtain ⟨-, ⟨t, ht, hy⟩, hz⟩ := h1'
  obtain ⟨-, ⟨t', ht', hy'⟩, hz'⟩ := h2'
  have hy'' : p.2.1 = -shift p.1 + (radius t' - 1 / 2) := hy'
  have hz'' : p.2.2 = -lift p.1 := hz'
  have hb := radius_bounds sym_Icc ht
  have hb' := radius_bounds sym_Icc ht'
  have hl : lift p.1 = 0 := by linarith
  rcases lift_eq_zero hl with h | h
  · have hs : shift p.1 = -1 / 2 := shift_of_le (by linarith)
    rw [hs] at hy hy''
    linarith [hb.1, hb.2, hb'.1, hb'.2]
  · have hs : shift p.1 = 1 / 2 := shift_of_ge (by linarith)
    rw [hs] at hy hy''
    linarith [hb.1, hb.2, hb'.1, hb'.2]

/-- REFUSAL. The plans of the two cores of the crossing model meet only over the origin, and
there the over-strand is at height `1/2`, the under-strand at height `-1/2`: the strand from
south-west to north-east is the upper one. -/
theorem crossing_over_above_under (p q : ℝ × ℝ × ℝ) (hp : p ∈ crossingOver '' stripCore)
    (hq : q ∈ crossingUnder '' stripCore) (h1 : p.1 = q.1) (h2 : p.2.1 = q.2.1) :
    p.1 = 0 ∧ p.2.1 = 0 ∧ p.2.2 = 1 / 2 ∧ q.2.2 = -1 / 2 := by
  have hp' : p ∈ gband shift lift '' (Icc (0 : ℝ) 1 ×ˢ {(1 / 2 : ℝ)}) := hp
  have hq' : q ∈ gband (fun x => -shift x) (fun x => -lift x) ''
      (Icc (0 : ℝ) 1 ×ˢ {(1 / 2 : ℝ)}) := hq
  rw [gband_image] at hp' hq'
  obtain ⟨-, ⟨t, ht, hy⟩, hz⟩ := hp'
  obtain ⟨-, ⟨t', ht', hy'⟩, hz'⟩ := hq'
  have hy'' : q.2.1 = -shift q.1 + (radius t' - 1 / 2) := hy'
  have hz'' : q.2.2 = -lift q.1 := hz'
  rw [mem_singleton_iff.1 ht] at hy
  rw [mem_singleton_iff.1 ht'] at hy''
  have hr : radius (1 / 2) = 1 / 2 := by
    unfold radius
    norm_num
  rw [hr] at hy hy''
  rw [← h1] at hy'' hz''
  have hs : shift p.1 = 0 := by linarith
  have hx : p.1 = 0 := by
    rcases lt_trichotomy p.1 0 with h | h | h
    · linarith [shift_neg h]
    · exact h
    · linarith [shift_pos h]
  have hl : lift p.1 = 1 / 2 := by
    rw [hx]
    exact lift_of_mid (by norm_num) (by norm_num)
  exact ⟨hx, by linarith, by linarith, by linarith⟩

/-- REFUSAL. The mirror image of the crossing model in the plane of the picture is not the
crossing model, as a set. -/
theorem mirror_crossing_ne :
    (fun p : ℝ × ℝ × ℝ => (p.1, p.2.1, -p.2.2)) '' crossing.band ≠ crossing.band := by
  intro h
  have h1 : ((1 / 4 : ℝ), (1 / 4 : ℝ), (1 / 2 : ℝ)) ∈ crossing.band := by
    refine (crossing_mem (Icc (0 : ℝ) 1)).2
      (Or.inl ⟨?_, ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩, ?_⟩)
    · show |(1 / 4 : ℝ)| ≤ 1
      rw [abs_le]
      constructor <;> norm_num
    · show (1 / 4 : ℝ) = shift (1 / 4) + (radius (1 / 2) - 1 / 2)
      rw [shift_quarter]
      unfold radius
      norm_num
    · show (1 / 2 : ℝ) = lift (1 / 4)
      rw [lift_quarter]
  have h2 : ((1 / 4 : ℝ), (1 / 4 : ℝ), (-(1 / 2) : ℝ)) ∈ crossing.band := by
    rw [← h]
    exact ⟨_, h1, rfl⟩
  rcases (crossing_mem (Icc (0 : ℝ) 1)).1 h2 with ⟨-, -, c⟩ | ⟨-, ⟨t, ht, hy⟩, -⟩
  · have c' : (-(1 / 2) : ℝ) = lift (1 / 4) := c
    rw [lift_quarter] at c'
    norm_num at c'
  · have hy' : (1 / 4 : ℝ) = -shift (1 / 4) + (radius t - 1 / 2) := hy
    rw [shift_quarter] at hy'
    have hb := radius_bounds sym_Icc ht
    linarith [hb.2]

/-- REFUSAL (a flap). A pair whose core does not reach the south-west end segment is none of the
three models, whatever its band: a band of a link that enters the ball and turns back, filling a
model's band as a set, is refused by the core. -/
theorem flap_refused (S : CubeTangle) (h : ((-1 : ℝ), (-1 / 2 : ℝ), (0 : ℝ)) ∉ S.core) :
    S ≠ crossing ∧ S ≠ aSmoothing ∧ S ≠ bSmoothing := by
  have hm : ((-1 : ℝ), (-1 / 2 : ℝ), (0 : ℝ)) ∈ ends onCore :=
    ⟨by show |(-1 : ℝ)| = 1; norm_num, Or.inr rfl, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    rw [← crossing_core_inter_frontier] at hm
    exact h hm.1
  · rintro rfl
    rw [← aSmoothing_core_inter_frontier] at hm
    exact h hm.1
  · rintro rfl
    rw [← bSmoothing_core_inter_frontier] at hm
    exact h hm.1

/-- REFUSAL (a flap, the example). The band of the crossing model with an empty core is not the
crossing model. -/
theorem crossing_band_without_core_ne : CubeTangle.mk crossing.band ∅ ≠ crossing :=
  (flap_refused _ (Set.notMem_empty _)).1

/-- BRIDGE. The library's present B-smoothing picture, read in `ℝ³`, is the band of the
B-smoothing model. -/
theorem present_bSmoothing_eq :
    Subtype.val '' _root_.Kauffman.bSmoothingRibbon = bSmoothing.band := by
  ext p
  show p ∈ Subtype.val '' _root_.Kauffman.bSmoothingRibbon ↔
    p ∈ sweep bBottom bTop (Icc (0 : ℝ) 1)
  rw [b_mem sym_Icc, Q_Icc]
  constructor
  · rintro ⟨q, ⟨hz, hy⟩, rfl⟩
    exact ⟨(mem_cube.1 q.2).1, hy, hz⟩
  · rintro ⟨hx, hb, hz⟩
    have hcube : p ∈ Icc (-1 : ℝ × ℝ × ℝ) 1 := by
      refine mem_cube.2 ⟨hx, ?_, by rw [hz]; norm_num⟩
      rcases hb with h | h
      · rw [abs_le] at h ⊢
        constructor <;> linarith [h.1, h.2]
      · rw [abs_le] at h ⊢
        constructor <;> linarith [h.1, h.2]
    exact ⟨⟨p, hcube⟩, ⟨hz, hb⟩, rfl⟩

/-- REFUSAL. The library's present crossing picture, read in `ℝ³`, is not the band of the
crossing model: the point `(1/2, 1/4, 1/4)` of the present picture (the row
`smoothing_conventions`) is not on the model. -/
theorem present_crossing_ne :
    Subtype.val '' _root_.Kauffman.crossingRibbon ≠ crossing.band := by
  intro h
  have hcube : ((1 / 2 : ℝ), (1 / 4 : ℝ), (1 / 4 : ℝ)) ∈ Icc (-1 : ℝ × ℝ × ℝ) 1 := by
    refine mem_cube.2 ⟨?_, ?_, ?_⟩
    · show |(1 / 2 : ℝ)| ≤ 1
      rw [abs_le]
      constructor <;> norm_num
    · show |(1 / 4 : ℝ)| ≤ 1
      rw [abs_le]
      constructor <;> norm_num
    · show |(1 / 4 : ℝ)| ≤ 1
      rw [abs_le]
      constructor <;> norm_num
  have h1 : ((1 / 2 : ℝ), (1 / 4 : ℝ), (1 / 4 : ℝ)) ∈
      Subtype.val '' _root_.Kauffman.crossingRibbon := by
    refine ⟨⟨_, hcube⟩, Or.inl ⟨?_, ?_⟩, rfl⟩
    · show |(1 / 4 : ℝ) - 1 / 2 / 2| ≤ 1 / 8
      rw [abs_le]
      constructor <;> norm_num
    · show (1 / 4 : ℝ) = (1 - |(1 / 2 : ℝ)|) / 2
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      norm_num
  rw [h] at h1
  rcases (crossing_mem (Icc (0 : ℝ) 1)).1 h1 with ⟨-, -, c⟩ | ⟨-, -, c⟩
  · have c' : (1 / 4 : ℝ) = lift (1 / 2) := c
    rw [lift_half] at c'
    norm_num at c'
  · have c' : (1 / 4 : ℝ) = -lift (1 / 2) := c
    rw [lift_half] at c'
    norm_num at c'

/-- REFUSAL (why the present crossing picture is not reused). The over-strip of the library's
present crossing picture lies at the height `(1 - |x|) / 2`, which has a ridge along `x = 0`: it
is not differentiable there. -/
theorem present_crossing_ridge :
    (∀ q : SkeinCube, q ∈ _root_.Kauffman.overStrip → q.1.2.2 = (1 - |q.1.1|) / 2) ∧
      ¬ DifferentiableAt ℝ (fun x : ℝ => (1 - |x|) / 2) 0 := by
  refine ⟨fun q hq => hq.2, fun h => ?_⟩
  have h2 : DifferentiableAt ℝ (fun x : ℝ => 1 - 2 * ((1 - |x|) / 2)) 0 :=
    (differentiableAt_const (1 : ℝ)).sub (h.const_mul 2)
  have e : (fun x : ℝ => 1 - 2 * ((1 - |x|) / 2)) = fun x : ℝ => |x| := by
    funext x
    ring
  rw [e] at h2
  exact not_differentiableAt_abs_zero h2

/-- MEMBER. The constant family at the identity is an isotopy of the cube that is the identity
near its boundary. -/
theorem isCubeIsotopy_id : IsCubeIsotopy (fun _ p => p) :=
  ⟨contDiff_snd.contDiffOn, fun _ _ => rfl,
    fun _ _ => ⟨fun _ hp => hp, id, contDiff_id.contDiffOn, fun _ hp => hp, fun _ _ => rfl,
      fun _ _ => rfl⟩,
    univ, isOpen_univ, subset_univ _, fun _ _ _ _ => rfl⟩

/-- MEMBER. Every tangle is carried onto itself by an isotopy of the cube fixing its boundary. -/
theorem isotopicRelBoundary_refl (T : CubeTangle) : T.IsotopicRelBoundary T :=
  ⟨fun _ p => p, isCubeIsotopy_id, (image_id' _).symm, (image_id' _).symm⟩

/-- The angle of the twist: `π/2` times a smooth bump that is `1` for `x² + y² ≤ 1/4`,
`|z| ≤ 1/2` and `0` for `1/2 ≤ x² + y²` or `3/4 ≤ |z|`. -/
def twistAngle (p : ℝ × ℝ × ℝ) : ℝ :=
  Real.pi / 2 * (Real.smoothTransition (2 - 4 * (p.1 ^ 2 + p.2.1 ^ 2)) *
    (Real.smoothTransition (3 - 4 * p.2.2) * Real.smoothTransition (3 + 4 * p.2.2)))

/-- The twist about the third axis by the angle `t * twistAngle p`. -/
def twist (t : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1 * Real.cos (t * twistAngle p) - p.2.1 * Real.sin (t * twistAngle p),
    p.1 * Real.sin (t * twistAngle p) + p.2.1 * Real.cos (t * twistAngle p), p.2.2)

lemma twist_sq (t : ℝ) (p : ℝ × ℝ × ℝ) :
    (twist t p).1 ^ 2 + (twist t p).2.1 ^ 2 = p.1 ^ 2 + p.2.1 ^ 2 := by
  have h := Real.cos_sq_add_sin_sq (t * twistAngle p)
  show (p.1 * Real.cos (t * twistAngle p) - p.2.1 * Real.sin (t * twistAngle p)) ^ 2 +
    (p.1 * Real.sin (t * twistAngle p) + p.2.1 * Real.cos (t * twistAngle p)) ^ 2 =
      p.1 ^ 2 + p.2.1 ^ 2
  linear_combination (p.1 ^ 2 + p.2.1 ^ 2) * h

lemma twistAngle_twist (t : ℝ) (p : ℝ × ℝ × ℝ) : twistAngle (twist t p) = twistAngle p := by
  show Real.pi / 2 * (Real.smoothTransition (2 - 4 * ((twist t p).1 ^ 2 + (twist t p).2.1 ^ 2)) *
    (Real.smoothTransition (3 - 4 * p.2.2) * Real.smoothTransition (3 + 4 * p.2.2))) = twistAngle p
  rw [twist_sq]
  rfl

lemma twist_neg_twist (t : ℝ) (p : ℝ × ℝ × ℝ) : twist (-t) (twist t p) = p := by
  have h := Real.cos_sq_add_sin_sq (t * twistAngle p)
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · show (twist t p).1 * Real.cos (-t * twistAngle (twist t p)) -
      (twist t p).2.1 * Real.sin (-t * twistAngle (twist t p)) = p.1
    rw [twistAngle_twist, neg_mul, Real.cos_neg, Real.sin_neg]
    show (p.1 * Real.cos (t * twistAngle p) - p.2.1 * Real.sin (t * twistAngle p)) *
      Real.cos (t * twistAngle p) -
      (p.1 * Real.sin (t * twistAngle p) + p.2.1 * Real.cos (t * twistAngle p)) *
        -Real.sin (t * twistAngle p) = p.1
    linear_combination p.1 * h
  · show (twist t p).1 * Real.sin (-t * twistAngle (twist t p)) +
      (twist t p).2.1 * Real.cos (-t * twistAngle (twist t p)) = p.2.1
    rw [twistAngle_twist, neg_mul, Real.cos_neg, Real.sin_neg]
    show (p.1 * Real.cos (t * twistAngle p) - p.2.1 * Real.sin (t * twistAngle p)) *
      -Real.sin (t * twistAngle p) +
      (p.1 * Real.sin (t * twistAngle p) + p.2.1 * Real.cos (t * twistAngle p)) *
        Real.cos (t * twistAngle p) = p.2.1
    linear_combination p.2.1 * h

lemma twist_of_angle_zero (t : ℝ) {p : ℝ × ℝ × ℝ} (h : twistAngle p = 0) : twist t p = p := by
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · show p.1 * Real.cos (t * twistAngle p) - p.2.1 * Real.sin (t * twistAngle p) = p.1
    rw [h]
    simp
  · show p.1 * Real.sin (t * twistAngle p) + p.2.1 * Real.cos (t * twistAngle p) = p.2.1
    rw [h]
    simp

lemma twistAngle_zero_of_far {p : ℝ × ℝ × ℝ} (h : 1 / 2 ≤ p.1 ^ 2 + p.2.1 ^ 2) :
    twistAngle p = 0 := by
  have h1 : Real.smoothTransition (2 - 4 * (p.1 ^ 2 + p.2.1 ^ 2)) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  unfold twistAngle
  rw [h1]
  ring

lemma twistAngle_zero_of_high {p : ℝ × ℝ × ℝ} (h : 3 / 4 ≤ |p.2.2|) : twistAngle p = 0 := by
  rcases le_abs.1 h with h' | h'
  · have h1 : Real.smoothTransition (3 - 4 * p.2.2) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    unfold twistAngle
    rw [h1]
    ring
  · have h1 : Real.smoothTransition (3 + 4 * p.2.2) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    unfold twistAngle
    rw [h1]
    ring

lemma twist_mapsTo (t : ℝ) :
    MapsTo (twist t) (Icc (-1 : ℝ × ℝ × ℝ) 1) (Icc (-1 : ℝ × ℝ × ℝ) 1) := by
  intro p hp
  rcases le_total (1 / 2) (p.1 ^ 2 + p.2.1 ^ 2) with h | h
  · rw [twist_of_angle_zero t (twistAngle_zero_of_far h)]
    exact hp
  · have hs := twist_sq t p
    obtain ⟨-, -, hz⟩ := mem_cube.1 hp
    refine mem_cube.2 ⟨?_, ?_, hz⟩
    · exact abs_le.2 ⟨by nlinarith [sq_nonneg ((twist t p).1 + 1), sq_nonneg (twist t p).2.1],
        by nlinarith [sq_nonneg ((twist t p).1 - 1), sq_nonneg (twist t p).2.1]⟩
    · exact abs_le.2 ⟨by nlinarith [sq_nonneg ((twist t p).2.1 + 1), sq_nonneg (twist t p).1],
        by nlinarith [sq_nonneg ((twist t p).2.1 - 1), sq_nonneg (twist t p).1]⟩

lemma contDiff_twist : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ × ℝ => twist p.1 p.2) := by
  have hx : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ × ℝ => p.2.1) := by fun_prop
  have hy : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ × ℝ => p.2.2.1) := by fun_prop
  have hz : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ × ℝ => p.2.2.2) := by fun_prop
  have h1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ × ℝ =>
      Real.smoothTransition (2 - 4 * (p.2.1 ^ 2 + p.2.2.1 ^ 2))) := contDiff_sigma (by fun_prop)
  have h2 : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ × ℝ => Real.smoothTransition (3 - 4 * p.2.2.2)) :=
    contDiff_sigma (by fun_prop)
  have h3 : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ × ℝ => Real.smoothTransition (3 + 4 * p.2.2.2)) :=
    contDiff_sigma (by fun_prop)
  have ha : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ × ℝ => p.1 * twistAngle p.2) :=
    contDiff_fst.mul (contDiff_const.mul (h1.mul (h2.mul h3)))
  have hc : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ × ℝ => Real.cos (p.1 * twistAngle p.2)) := ha.cos
  have hs : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ × ℝ => Real.sin (p.1 * twistAngle p.2)) := ha.sin
  exact ((hx.mul hc).sub (hy.mul hs)).prodMk (((hx.mul hs).add (hy.mul hc)).prodMk hz)

/-- MEMBER. The twist is an isotopy of the cube that is the identity on the collar
`collar (3 / 4)`, an open set containing the boundary of the cube. -/
theorem twist_isCubeIsotopy : IsCubeIsotopy twist := by
  refine ⟨contDiff_twist.contDiffOn, fun p _ => ?_, fun t _ => ⟨twist_mapsTo t, twist (-t), ?_,
    twist_mapsTo (-t), fun p _ => twist_neg_twist t p, fun p _ => ?_⟩,
    collar (3 / 4), isOpen_collar _, frontier_subset_collar (by norm_num), fun t _ p hp => ?_⟩
  · refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · show p.1 * Real.cos (0 * twistAngle p) - p.2.1 * Real.sin (0 * twistAngle p) = p.1
      simp
    · show p.1 * Real.sin (0 * twistAngle p) + p.2.1 * Real.cos (0 * twistAngle p) = p.2.1
      simp
  · have hj : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => ((-t, p) : ℝ × ℝ × ℝ × ℝ)) :=
      contDiff_const.prodMk contDiff_id
    exact (contDiff_twist.comp hj).contDiffOn
  · have h := twist_neg_twist (-t) p
    rw [neg_neg] at h
    exact h
  · apply twist_of_angle_zero
    rcases hp.1 with h | h | h
    · apply twistAngle_zero_of_far
      have h' : (9 : ℝ) / 16 < p.1 ^ 2 := by
        have h0 := abs_nonneg p.1
        rw [← sq_abs]
        nlinarith
      nlinarith [sq_nonneg p.2.1]
    · apply twistAngle_zero_of_far
      have h' : (9 : ℝ) / 16 < p.2.1 ^ 2 := by
        have h0 := abs_nonneg p.2.1
        rw [← sq_abs]
        nlinarith
      nlinarith [sq_nonneg p.1]
    · exact twistAngle_zero_of_high h.le

/-- The twist moves the crossing model: the image of the crossing band under `twist 1` is not
the crossing band, so isotopy relative to the boundary is wider than equality of sets. -/
theorem twist_moves_crossing : twist 1 '' crossing.band ≠ crossing.band := by
  intro h
  have h1 : ((1 / 4 : ℝ), (1 / 4 : ℝ), (1 / 2 : ℝ)) ∈ crossing.band := by
    refine (crossing_mem (Icc (0 : ℝ) 1)).2
      (Or.inl ⟨?_, ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩, ?_⟩)
    · show |(1 / 4 : ℝ)| ≤ 1
      rw [abs_le]
      constructor <;> norm_num
    · show (1 / 4 : ℝ) = shift (1 / 4) + (radius (1 / 2) - 1 / 2)
      rw [shift_quarter]
      unfold radius
      norm_num
    · show (1 / 2 : ℝ) = lift (1 / 4)
      rw [lift_quarter]
  have ha : twistAngle ((1 / 4 : ℝ), (1 / 4 : ℝ), (1 / 2 : ℝ)) = Real.pi / 2 := by
    have s1 : Real.smoothTransition (2 - 4 * ((1 / 4 : ℝ) ^ 2 + (1 / 4 : ℝ) ^ 2)) = 1 :=
      Real.smoothTransition.one_of_one_le (by norm_num)
    have s2 : Real.smoothTransition (3 - 4 * (1 / 2 : ℝ)) = 1 :=
      Real.smoothTransition.one_of_one_le (by norm_num)
    have s3 : Real.smoothTransition (3 + 4 * (1 / 2 : ℝ)) = 1 :=
      Real.smoothTransition.one_of_one_le (by norm_num)
    show Real.pi / 2 * (Real.smoothTransition (2 - 4 * ((1 / 4 : ℝ) ^ 2 + (1 / 4 : ℝ) ^ 2)) *
      (Real.smoothTransition (3 - 4 * (1 / 2 : ℝ)) * Real.smoothTransition (3 + 4 * (1 / 2 : ℝ)))) =
        Real.pi / 2
    rw [s1, s2, s3]
    ring
  have h2 : twist 1 ((1 / 4 : ℝ), (1 / 4 : ℝ), (1 / 2 : ℝ)) =
      ((-(1 / 4) : ℝ), (1 / 4 : ℝ), (1 / 2 : ℝ)) := by
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · show (1 / 4 : ℝ) * Real.cos (1 * twistAngle ((1 / 4 : ℝ), (1 / 4 : ℝ), (1 / 2 : ℝ))) -
        (1 / 4 : ℝ) * Real.sin (1 * twistAngle ((1 / 4 : ℝ), (1 / 4 : ℝ), (1 / 2 : ℝ))) = -(1 / 4)
      rw [ha, one_mul, Real.cos_pi_div_two, Real.sin_pi_div_two]
      ring
    · show (1 / 4 : ℝ) * Real.sin (1 * twistAngle ((1 / 4 : ℝ), (1 / 4 : ℝ), (1 / 2 : ℝ))) +
        (1 / 4 : ℝ) * Real.cos (1 * twistAngle ((1 / 4 : ℝ), (1 / 4 : ℝ), (1 / 2 : ℝ))) = 1 / 4
      rw [ha, one_mul, Real.cos_pi_div_two, Real.sin_pi_div_two]
      ring
  have h3 : ((-(1 / 4) : ℝ), (1 / 4 : ℝ), (1 / 2 : ℝ)) ∈ crossing.band := by
    rw [← h, ← h2]
    exact ⟨_, h1, rfl⟩
  rcases (crossing_mem (Icc (0 : ℝ) 1)).1 h3 with ⟨-, ⟨t, ht, hy⟩, -⟩ | ⟨-, -, c⟩
  · have hy' : (1 / 4 : ℝ) = shift (-(1 / 4)) + (radius t - 1 / 2) := hy
    rw [shift_neg_quarter] at hy'
    have hb := radius_bounds sym_Icc ht
    linarith [hb.2]
  · have c' : (1 / 2 : ℝ) = -lift (-(1 / 4)) := c
    rw [lift_neg_quarter] at c'
    norm_num at c'

/-- The twisted crossing model is isotopic to the crossing model relative to the boundary of the
cube (by `twist`), and is not the crossing model. -/
theorem twisted_crossing_isotopic :
    (CubeTangle.mk (twist 1 '' crossing.band) (twist 1 '' crossing.core)).IsotopicRelBoundary
      crossing ∧ CubeTangle.mk (twist 1 '' crossing.band) (twist 1 '' crossing.core) ≠ crossing :=
  ⟨⟨twist, twist_isCubeIsotopy, rfl, rfl⟩,
    fun h => twist_moves_crossing (congrArg CubeTangle.band h)⟩

/-- The push of the refusal `push_not_isCubeIsotopy`: a smooth family from the identity that
fixes every point of the boundary of the cube and moves points arbitrarily near it. -/
def push (t : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1, p.2.1, p.2.2 + t * ((1 - p.1 ^ 2) * (1 - p.2.1 ^ 2) * (1 - p.2.2 ^ 2)) / 4)

/-- The push fixes the boundary of the cube point by point. -/
theorem push_fixes_frontier (t : ℝ) (p : ℝ × ℝ × ℝ) (hp : p ∈ frontier (Icc (-1 : ℝ × ℝ × ℝ) 1)) :
    push t p = p := by
  rw [frontier_cube] at hp
  have hz : (1 - p.1 ^ 2) * (1 - p.2.1 ^ 2) * (1 - p.2.2 ^ 2) = 0 := by
    rcases hp.2 with h | h | h
    · have h' : p.1 ^ 2 = 1 := by rw [← sq_abs, h]; norm_num
      rw [h']
      ring
    · have h' : p.2.1 ^ 2 = 1 := by rw [← sq_abs, h]; norm_num
      rw [h']
      ring
    · have h' : p.2.2 ^ 2 = 1 := by rw [← sq_abs, h]; norm_num
      rw [h']
      ring
  refine Prod.ext rfl (Prod.ext rfl ?_)
  show p.2.2 + t * ((1 - p.1 ^ 2) * (1 - p.2.1 ^ 2) * (1 - p.2.2 ^ 2)) / 4 = p.2.2
  rw [hz]
  ring

/-- REFUSAL. The push fixes the boundary of the cube point by point but is not the identity on
any neighbourhood of it: it is not an isotopy of the cube in the sense of `IsCubeIsotopy`. -/
theorem push_not_isCubeIsotopy : ¬ IsCubeIsotopy push := by
  rintro ⟨-, -, -, V, hV, hfr, hfix⟩
  have h1 : ((0 : ℝ), (0 : ℝ), (1 : ℝ)) ∈ V := by
    apply hfr
    rw [frontier_cube]
    refine ⟨⟨?_, ?_, ?_⟩, Or.inr (Or.inr ?_)⟩
    · show |(0 : ℝ)| ≤ 1
      simp
    · show |(0 : ℝ)| ≤ 1
      simp
    · show |(1 : ℝ)| ≤ 1
      simp
    · show |(1 : ℝ)| = 1
      simp
  have hγ : Continuous (fun s : ℝ => ((0 : ℝ), (0 : ℝ), s)) := by fun_prop
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hV.preimage hγ) 1 h1
  have hδ0 : 0 < min (ε / 2) (1 / 2) := lt_min (by linarith) (by norm_num)
  have hδ1 : min (ε / 2) (1 / 2) ≤ ε / 2 := min_le_left _ _
  have hδ2 : min (ε / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
  have hs : 1 - min (ε / 2) (1 / 2) ∈ Metric.ball (1 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hmemV : ((0 : ℝ), (0 : ℝ), 1 - min (ε / 2) (1 / 2)) ∈ V := hball hs
  have hcube : ((0 : ℝ), (0 : ℝ), 1 - min (ε / 2) (1 / 2)) ∈ Icc (-1 : ℝ × ℝ × ℝ) 1 := by
    refine mem_cube.2 ⟨?_, ?_, ?_⟩
    · show |(0 : ℝ)| ≤ 1
      simp
    · show |(0 : ℝ)| ≤ 1
      simp
    · show |1 - min (ε / 2) (1 / 2)| ≤ 1
      rw [abs_le]
      constructor <;> linarith
  have h2 := hfix 1 ⟨by norm_num, le_refl _⟩ _ ⟨hmemV, hcube⟩
  have h3 : 1 - min (ε / 2) (1 / 2) + 1 * ((1 - (0 : ℝ) ^ 2) * (1 - (0 : ℝ) ^ 2) *
      (1 - (1 - min (ε / 2) (1 / 2)) ^ 2)) / 4 = 1 - min (ε / 2) (1 / 2) :=
    congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h2
  nlinarith [mul_pos hδ0 (by linarith : (0 : ℝ) < 2 - min (ε / 2) (1 / 2))]

end ModelTangleSanity
