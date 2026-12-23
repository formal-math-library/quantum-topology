/-
Tubular neighbourhoods of concordances, and the change of their framing by full turns.
-/
import Canon.Lemmas.Manifold3.OrientedSurgeryTwist
import Canon.Manifold3.OrientedSurgery

/-!
# Tubular neighbourhoods of a concordance

A concordance from the link `L` to the link `L'` in a 3-manifold `M` consists of disjoint annuli in
`M × [0, 1]`. Each annulus has a tubular neighbourhood, a product of the annulus and a disc. At the
two ends these are tubular neighbourhoods of the components of `L` and of `L'`, so a choice of
them carries the framings of `L` to framings of `L'`.

## Main definitions

* `Published3.ConcordanceTube oM L L'`: positively oriented tubular neighbourhoods of the annuli of
  a concordance from `L` to `L'` in the oriented 3-manifold `(M, oM)`.
* `Published3.ConcordanceTube.twist T k`: the same neighbourhoods with the discs over the `i`-th
  annulus turned `k i` times along the component.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published3

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}

/-- A *tubular neighbourhood of a concordance* from the link `L` to the link `L'` in the oriented
3-manifold `(M, oM)`: for each number `i` a product `S¹ × ℝ × ℂ` of an annulus and a plane,
embedded in `M × ℝ`, the products of distinct numbers being disjoint. At heights near `0` and below
it is the product of `ℝ` and a tubular neighbourhood of the `i`-th component of `L`, near `1` and
above the product of `ℝ` and one of the `i`-th component of `L'`, and between them it lies at
heights between `0` and `1`. So the cores `S¹ × [0, 1] × {0}` are the annuli of a concordance, and
`S¹ × [0, 1] × D²` are solid tubes around them.

See more: standard textbooks
Convention: circles are `ℝ` modulo `2π`, as for links; the neighbourhoods are products near both ends, and there they preserve the orientation, that of `S¹ × ℂ` being the direction of the component followed by the counterclockwise orientation of the plane. -/
structure ConcordanceTube [IsManifold (𝓡 3) ∞ M] (oM : Manifold.Orientation (𝓡 3) M)
    (L L' : Knot.Link (𝓡 3) M n) where
  /-- The neighbourhood of the `i`-th annulus. -/
  toFun (i : Fin n) : ℝ × ℝ × ℂ → M × ℝ
  /-- The neighbourhoods are smooth. -/
  contMDiff' (i : Fin n) : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℂ) ((𝓡 3).prod 𝓘(ℝ, ℝ)) ∞ (toFun i)
  /-- They have period `2π` in the first variable. -/
  periodic' (i : Fin n) (t u : ℝ) (w : ℂ) : toFun i (t + 2 * Real.pi, u, w) = toFun i (t, u, w)
  /-- They are immersions. -/
  mfderiv_injective' (i : Fin n) (p : ℝ × ℝ × ℂ) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℂ) ((𝓡 3).prod 𝓘(ℝ, ℝ)) (toFun i) p)
  /-- Distinct points have distinct images. -/
  injective' (i j : Fin n) (s t u v : ℝ) (w z : ℂ) (h : toFun i (s, u, w) = toFun j (t, v, z)) :
    i = j ∧ u = v ∧ w = z ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)
  /-- The tubular neighbourhood of `L` at the lower end. -/
  bottom : Knot.Tube L
  /-- The tubular neighbourhood of `L'` at the upper end. -/
  top : Knot.Tube L'
  /-- The lower end is a product. -/
  apply_bottom (i : Fin n) : ∃ ε > 0, ∀ t u w, u < ε → toFun i (t, u, w) = (bottom i (t, w), u)
  /-- The upper end is a product. -/
  apply_top (i : Fin n) : ∃ ε > 0, ∀ t u w, 1 - ε < u → toFun i (t, u, w) = (top i (t, w), u)
  /-- Between the ends the neighbourhoods lie at heights between `0` and `1`. -/
  height_mem (i : Fin n) (t u : ℝ) (w : ℂ) (h0 : 0 < u) (h1 : u < 1) :
    (toFun i (t, u, w)).2 ∈ Set.Ioo (0 : ℝ) 1
  /-- The lower end is positively oriented. -/
  bottom_preserves : bottom.PreservesOrientation oM
  /-- The upper end is positively oriented. -/
  top_preserves : top.PreservesOrientation oM

namespace ConcordanceTube

variable [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M} {L L' : Knot.Link (𝓡 3) M n}

instance : CoeFun (ConcordanceTube oM L L') fun _ => Fin n → ℝ × ℝ × ℂ → M × ℝ := ⟨toFun⟩

/-- The map that turns the plane over the point `(t, u)` of the annulus by the angle `k t`. -/
def turn (k : ℤ) (p : ℝ × ℝ × ℂ) : ℝ × ℝ × ℂ :=
  (p.1, p.2.1, (Knot.Tube.twistMap k (p.1, p.2.2)).2)

private theorem contDiff_turn (k : ℤ) : ContDiff ℝ ∞ (turn k) :=
  contDiff_fst.prodMk (contDiff_snd.fst.prodMk
    ((Knot.Tube.contDiff_twistMap k).comp (contDiff_fst.prodMk contDiff_snd.snd)).snd)

private theorem turn_neg_turn (k : ℤ) (p : ℝ × ℝ × ℂ) : turn (-k) (turn k p) = p := by
  have h := congrArg Prod.snd (Knot.Tube.twistMap_neg_twistMap k (p.1, p.2.2))
  exact Prod.ext rfl (Prod.ext rfl h)

private theorem exp_add_int_mul (k m : ℤ) (t : ℝ) :
    Complex.exp (k * ((t + m * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (k * (t : ℂ) * Complex.I) := by
  rw [show (k : ℂ) * ((t + m * (2 * Real.pi) : ℝ) : ℂ) * Complex.I =
      k * (t : ℂ) * Complex.I + (k * m : ℤ) * (2 * Real.pi * Complex.I) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private theorem mfderiv_turn_injective (k : ℤ) (p : ℝ × ℝ × ℂ) :
    Function.Injective (fderiv ℝ (turn k) p) := by
  have h1 := ((contDiff_turn k).differentiable (by simp) p).hasFDerivAt
  have h2 := ((contDiff_turn (-k)).differentiable (by simp) (turn k p)).hasFDerivAt
  have h3 := h2.comp p h1
  rw [show turn (-k) ∘ turn k = id from funext (turn_neg_turn k)] at h3
  have h4 := h3.unique (hasFDerivAt_id p)
  intro v w hvw
  have := congrArg (fderiv ℝ (turn (-k)) (turn k p)) hvw
  rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, h4] at this
  exact this

/-- The tubular neighbourhoods of a concordance with another *framing*: over the `i`-th annulus
the discs are turned `k i` times, counterclockwise, while the component is run through once. The
annuli and the solid tubes stay the same, and the framings at both ends change by `k i` full turns.

See more: standard textbooks
Convention: a positive number of turns is counterclockwise in the disc coordinate, so the parallels at the ends link the components `k i` more times. -/
def twist (T : ConcordanceTube oM L L') (k : Fin n → ℤ) : ConcordanceTube oM L L' where
  toFun i p := T i (turn (k i) p)
  contMDiff' i := (T.contMDiff' i).comp (contDiff_turn (k i)).contMDiff
  periodic' i t u w := by
    have h := exp_add_int_mul (k i) 1 t
    rw [Int.cast_one, one_mul] at h
    change T.toFun i (t + 2 * Real.pi, u,
      Complex.exp (k i * ((t + 2 * Real.pi : ℝ) : ℂ) * Complex.I) * w) = _
    rw [h, T.periodic']
    rfl
  mfderiv_injective' i p := by
    have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℂ) 𝓘(ℝ, ℝ × ℝ × ℂ) (turn (k i)) p :=
      ((contDiff_turn (k i)).differentiable (by simp) p).mdifferentiableAt
    have hcomp := mfderiv_comp p
      ((T.contMDiff' i).mdifferentiable (by simp) (turn (k i) p)) hd
    intro v₁ v₂ hv
    have h1 : mfderiv 𝓘(ℝ, ℝ × ℝ × ℂ) ((𝓡 3).prod 𝓘(ℝ, ℝ)) (T.toFun i ∘ turn (k i)) p v₁ =
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℂ) ((𝓡 3).prod 𝓘(ℝ, ℝ)) (T.toFun i ∘ turn (k i)) p v₂ := hv
    rw [hcomp] at h1
    have h2 := T.mfderiv_injective' i _ h1
    rw [mfderiv_eq_fderiv] at h2
    exact mfderiv_turn_injective (k i) p h2
  injective' i j s t u v w z h := by
    change T.toFun i (s, u, Complex.exp (k i * (s : ℂ) * Complex.I) * w) =
      T.toFun j (t, v, Complex.exp (k j * (t : ℂ) * Complex.I) * z) at h
    obtain ⟨rfl, rfl, hw, m, hm⟩ := T.injective' i j _ _ _ _ _ _ h
    refine ⟨rfl, rfl, ?_, m, hm⟩
    rw [show s = t + m * (2 * Real.pi) by linarith, exp_add_int_mul] at hw
    exact mul_left_cancel₀ (Complex.exp_ne_zero _) hw
  bottom := T.bottom.twist k
  top := T.top.twist k
  apply_bottom i := (T.apply_bottom i).imp fun ε h => ⟨h.1, fun t u w hu => h.2 t u _ hu⟩
  apply_top i := (T.apply_top i).imp fun ε h => ⟨h.1, fun t u w hu => h.2 t u _ hu⟩
  height_mem i t u w h0 h1 := T.height_mem i t u _ h0 h1
  bottom_preserves i := Knot.Tube.twist_preserves k (T.bottom_preserves i)
  top_preserves i := Knot.Tube.twist_preserves k (T.top_preserves i)

end ConcordanceTube

end Published3

end
