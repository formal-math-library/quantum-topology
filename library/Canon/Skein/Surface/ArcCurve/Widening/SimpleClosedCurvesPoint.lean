import Canon.Skein.Surface.ArcCurve

noncomputable section

namespace SimpleClosedCurvesWidening

open Set

local notation "D²" => Metric.closedBall (0 : ℂ) 1

/-- Two points of the disc model of `F̄_g` with the same image are equal when one of them is inside
the open disc: the gluing only touches the boundary circle.
See more: hiatt-quantum-traces, §8, unnumbered (p. 14, prose).
Catalogue: qt-def-s-the-set-of-simple-closed-unoriented-curves-in-s. -/
theorem eq_of_mk_eq {g : ℕ} {z w : D²} (hw : ‖(w : ℂ)‖ < 1)
    (h : (Quotient.mk _ z : ClosedSurface g) = Quotient.mk _ w) : z = w := by
  have h' := Setoid.ker_def.1 (Quotient.exact h)
  unfold Canon.Skein.polygonCode at h'
  by_cases hz : ‖(z : ℂ)‖ < 1
  · rw [if_pos hz, if_pos hw] at h'
    exact Subtype.ext (Sum.inl_injective h')
  · rw [if_neg hz, if_pos hw] at h'
    cases h'

/-- The point `x ∈ [-1, 1] ⊆ D²` of the polygon model `F̄_g`.
See more: hiatt-quantum-traces, §8, unnumbered (p. 14, prose).
Catalogue: qt-def-s-the-set-of-simple-closed-unoriented-curves-in-s. -/
def pt (g : ℕ) (x : ℝ) (hx : |x| ≤ 1) : ClosedSurface g :=
  Quotient.mk _ ⟨(x : ℂ), by simpa using hx⟩

/-- Distinct real points of the open disc give distinct points of `F̄_g`.
See more: hiatt-quantum-traces, §8, unnumbered (p. 14, prose).
Catalogue: qt-def-s-the-set-of-simple-closed-unoriented-curves-in-s. -/
theorem pt_ne {g : ℕ} {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| < 1) (hxy : x ≠ y) :
    pt g x hx ≠ pt g y hy.le := fun h =>
  hxy (Complex.ofReal_injective (congrArg Subtype.val
    (eq_of_mk_eq (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hy) h)))

/-- A real point `x` with `1/2 < x < 1` lies in every torus with a wide hole: it is outside the
hole and is not one of the punctures `(2z)^p = 1` of its rim.
See more: hiatt-quantum-traces, §8, unnumbered (p. 14, prose).
Catalogue: qt-def-s-the-set-of-simple-closed-unoriented-curves-in-s. -/
theorem pt_mem_torusWithWideHole (p : ℕ) [NeZero p] {x : ℝ} (h0 : 1 / 2 < x) (h1 : x < 1) :
    pt 1 x (by rw [abs_le]; constructor <;> linarith) ∈ torusWithWideHole p := by
  rintro ⟨z, hz, hzx⟩
  obtain rfl := eq_of_mk_eq
    (by rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]; constructor <;> linarith) hzx
  rcases hz with h | h
  · rw [Complex.norm_real, Real.norm_eq_abs] at h
    have := le_abs_self x
    linarith
  · have h' : (((2 * x) ^ p : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by push_cast; exact h
    have h2 := Complex.ofReal_injective h'
    have h3 := one_lt_pow₀ (show (1 : ℝ) < 2 * x by linarith) (NeZero.ne p)
    linarith

/-- A space homeomorphic to the one-point space has no two distinct points.
See more: hiatt-quantum-traces, §8, unnumbered (p. 14, prose).
Catalogue: qt-def-s-the-set-of-simple-closed-unoriented-curves-in-s. -/
theorem eq_of_homeomorph_unit {X : Type*} [TopologicalSpace X] (e : Unit ≃ₜ X) (x y : X) :
    x = y :=
  e.symm.injective (Subsingleton.elim _ _)

/-- `Σ(Unit) = ∅`: no circle embeds in a point. The value of `simpleClosedCurves` at the one-point
space (a degenerate instance).
See more: hiatt-quantum-traces, §8, unnumbered (p. 14, prose).
Catalogue: qt-def-s-the-set-of-simple-closed-unoriented-curves-in-s. -/
theorem simpleClosedCurves_unit : simpleClosedCurves Unit = ∅ := by
  ext C
  simp only [mem_empty_iff_false, iff_false]
  rintro ⟨γ, hγ, -⟩
  exact Circle.exp_pi_ne_one (hγ.injective (Subsingleton.elim _ _))

/-- The one-point space is neither a once-punctured torus nor a torus with a wide hole: it is
homeomorphic neither to a once-punctured
torus `F̄_1 ∖ V` with `#V = 1` nor to a torus with a wide hole and `p ≥ 1` punctures.
See more: hiatt-quantum-traces, §8, unnumbered (p. 14, prose).
Catalogue: qt-def-s-the-set-of-simple-closed-unoriented-curves-in-s. -/
theorem unit_not_hiatt :
    ¬ ((∃ V : Finset (ClosedSurface 1), V.card = 1 ∧
        Nonempty (Unit ≃ₜ FiniteTypeSurface 1 V)) ∨
      ∃ (p : ℕ) (_ : NeZero p), Nonempty (Unit ≃ₜ torusWithWideHole p)) := by
  rintro (⟨V, hV, ⟨e⟩⟩ | ⟨p, _, ⟨e⟩⟩)
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 hV
    have a01 := pt_ne (g := 1) (x := 0) (y := 1 / 4) (by norm_num) (by norm_num) (by norm_num)
    have a02 := pt_ne (g := 1) (x := 0) (y := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    have a12 := pt_ne (g := 1) (x := 1 / 4) (y := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    have key : ∀ a b : ClosedSurface 1, a ≠ v → b ≠ v → a ≠ b → False := fun a b ha hb hab =>
      hab (congrArg Subtype.val (eq_of_homeomorph_unit e ⟨a, by simpa using ha⟩
        ⟨b, by simpa using hb⟩))
    by_cases h0 : pt 1 0 (by norm_num) = v
    · subst h0
      exact key _ _ (Ne.symm a01) (Ne.symm a02) a12
    · by_cases h1 : pt 1 (1 / 4) (by norm_num) = v
      · subst h1
        exact key _ _ a01 (Ne.symm a12) a02
      · exact key _ _ h0 h1 a01
  · have hx := pt_mem_torusWithWideHole p (x := 3 / 4) (by norm_num) (by norm_num)
    have hy := pt_mem_torusWithWideHole p (x := 7 / 8) (by norm_num) (by norm_num)
    have hne := pt_ne (g := 1) (x := 3 / 4) (y := 7 / 8) (by norm_num) (by norm_num) (by norm_num)
    exact hne (congrArg Subtype.val (eq_of_homeomorph_unit e ⟨_, hx⟩ ⟨_, hy⟩))

/-- The witness together: `Σ` is evaluated at the one-point space (its value is `∅`), and that
space is neither a once-punctured torus nor a torus with a wide hole.
See more: hiatt-quantum-traces, §8, unnumbered (p. 14, prose).
Catalogue: qt-def-s-the-set-of-simple-closed-unoriented-curves-in-s. -/
theorem simpleClosedCurves_unit_outside_range :
    simpleClosedCurves Unit = ∅ ∧
      ¬ ((∃ V : Finset (ClosedSurface 1), V.card = 1 ∧
          Nonempty (Unit ≃ₜ FiniteTypeSurface 1 V)) ∨
        ∃ (p : ℕ) (_ : NeZero p), Nonempty (Unit ≃ₜ torusWithWideHole p)) :=
  ⟨simpleClosedCurves_unit, unit_not_hiatt⟩

end SimpleClosedCurvesWidening
