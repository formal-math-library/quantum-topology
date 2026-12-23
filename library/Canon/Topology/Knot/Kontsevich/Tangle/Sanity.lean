import Canon.Topology.Knot.Kontsevich.Tangle
import Canon.Topology.Knot.Kontsevich.Tangle.Widening.FurtherChecks
import Canon.Topology.Knot.Kontsevich.Tangle.Widening.FurtherChecks2
import Canon.Lemmas.TangleSkeleton.MorseModels
import Canon.Lemmas.TangleSkeleton.CircleLink
import Canon.Knot.Morse

/-!
# Tests for Morse links and Morse tangles

Euclidean 3-space is `ℂ × ℝ`; the height `t` is the third coordinate.

* Families of curves (`IsMorseCurveFamily`): the vertical circle `(cos θ, 0, sin θ)` and the
  parabola `(s, 0, s²)` are Morse; the plane circle `(cos θ, sin θ, 0)` is not; the cubic
  `(s, 0, s³)` is Morse exactly on the parameter sets that miss its inflection point `s = 0`.
  The condition bears on each curve by itself, reads only the height, is inherited by smaller
  parameter sets, and for periodic curves one period is enough.
* Links (`ParametrizedLink.IsMorse`, `ParametrizedLink.IsStrictMorse`): a link is Morse exactly
  when each component is a Morse knot (`ParametrizedKnot.IsMorse`), and exactly when the link of
  periodic curves that it defines is a Morse link (`Knot.Link.IsMorse`).  A chain of
  vertical circles is Morse; the Hopf link with one horizontal circle is not.  A chain of two
  vertical circles of slope `c` is strict Morse exactly for `c ≠ 0` (two tops at one height) and
  `c ≠ 2` (a top at the height of a bottom).  In a strict Morse link two critical points at one
  height lie on the same component at the same point of the circle.
* Parametrization of a tangle (`Tangle.curve`): the curves, on the parameter sets of the
  skeleton, sweep out the tangle and meet each of its points exactly once; circles are run
  through by the angle, arcs by their own parameter.
* Tangles (`Tangle.IsMorse`, `Tangle.IsStrictMorse`): the circles may be tested at all angles;
  a tangle without arcs is Morse, or strict Morse, exactly when its link is.  The caps over
  `4 s (1 - s)` and over `1 + (2 s - 1)² - 2 (2 s - 1)⁴` are Morse, the first strict and the
  second not (two maxima at the height `9 / 8`); the cap over `1 - (2 s - 1)⁴` is not Morse.
  A tangle is strict Morse exactly when it is Morse and the height is injective on its critical
  points.
* Short chords (`FramedTangle.IsShortChord`): for a horizontal framing they join a point to its own
  shift.  A circle framed straight up has them too: the chord from a point of the circle ends at the
  point of the lifted circle next to it at the same height, not at the one on the other side.
-/

noncomputable section

open Set Real
open scoped ContDiff Manifold

namespace MorseTangleSanity

/-! ### Families of curves -/

/-- The Morse condition reads only the height: if `z c` is the third coordinate of the curve
`γ c`, the family is Morse exactly when every critical point of every `z c` in its parameter
set is non-degenerate. -/
theorem isMorseCurveFamily_iff_height {ι : Type*} (S : ι → Set ℝ)
    (γ : ι → ℝ → EuclideanSpace ℝ (Fin 3)) (z : ι → ℝ → ℝ) (hz : ∀ c s, γ c s 2 = z c s) :
    IsMorseCurveFamily S γ ↔
      ∀ c, ∀ s ∈ S c, deriv (z c) s = 0 → deriv (deriv (z c)) s ≠ 0 := by
  have e : ∀ c, (fun s => γ c s 2) = z c := fun c => funext (hz c)
  unfold IsMorseCurveFamily
  simp only [e]

/-- The strict Morse condition in terms of the heights `z c` of the curves: every critical point
is non-degenerate, and two critical points at the same height are the same point of space. -/
theorem isStrictMorseCurveFamily_iff_height {ι : Type*} (S : ι → Set ℝ)
    (γ : ι → ℝ → EuclideanSpace ℝ (Fin 3)) (z : ι → ℝ → ℝ) (hz : ∀ c s, γ c s 2 = z c s) :
    IsStrictMorseCurveFamily S γ ↔
      (∀ c, ∀ s ∈ S c, deriv (z c) s = 0 → deriv (deriv (z c)) s ≠ 0) ∧
        ∀ c, ∀ s ∈ S c, ∀ c', ∀ s' ∈ S c', deriv (z c) s = 0 → deriv (z c') s' = 0 →
          z c s = z c' s' → γ c s = γ c' s' := by
  unfold IsStrictMorseCurveFamily IsMorseCurveFamily
  simp only [hz]

/-- Example. The vertical circle `(cos θ, 0, sin θ)` is Morse: the critical points of its height
`sin θ` are the top and the bottom, where the second derivative `-sin θ` is `∓1`. -/
theorem isMorseCurveFamily_verticalCircle :
    IsMorseCurveFamily (fun _ : Unit => univ)
      fun _ θ => (!₂[cos θ, 0, sin θ] : EuclideanSpace ℝ (Fin 3)) := by
  rw [isMorseCurveFamily_iff_height _ _ (fun _ θ => 0 + sin θ) fun _ θ => (zero_add _).symm]
  intro _ θ _ h
  rw [Tangle.deriv_const_add_sin] at h
  rw [Tangle.deriv_deriv_const_add_sin]
  show -sin θ ≠ 0
  rcases Tangle.sin_eq_one_or_neg_one h with e | e <;> rw [e] <;> norm_num

/-- Non-example. The plane circle `(cos θ, sin θ, 0)` is not Morse: its height is constant, so
every point is a degenerate critical point. -/
theorem not_isMorseCurveFamily_planeCircle :
    ¬ IsMorseCurveFamily (fun _ : Unit => univ)
      fun _ θ => (!₂[cos θ, sin θ, 0] : EuclideanSpace ℝ (Fin 3)) := by
  rw [isMorseCurveFamily_iff_height _ _ (fun _ _ => 0) fun _ _ => rfl]
  intro h
  exact h () 0 (mem_univ _) (by simp) (by simp)

/-- Example. The parabola `(s, 0, s²)` is Morse: its only critical point, the minimum `s = 0`,
is non-degenerate. -/
theorem isMorseCurveFamily_parabola :
    IsMorseCurveFamily (fun _ : Unit => univ)
      fun _ s => (!₂[s, 0, s ^ 2] : EuclideanSpace ℝ (Fin 3)) := by
  rw [isMorseCurveFamily_iff_height _ _ (fun _ s => s ^ 2) fun _ _ => rfl]
  intro _ s _ _
  have d1 : deriv (fun s : ℝ => s ^ 2) = fun s => 2 * s := by
    funext s
    simp
  have d2 : deriv (fun s : ℝ => 2 * s) = fun _ => 2 := by
    funext s
    simp
  rw [d1, d2]
  norm_num

/-- Values. The cubic `(s, 0, s³)` has one critical point of the height, the inflection point
`s = 0`, which is degenerate: the curve is Morse on a parameter set exactly when the set misses
`0`.  So the parameter sets matter. -/
theorem isMorseCurveFamily_cubic_iff (S : Set ℝ) :
    IsMorseCurveFamily (fun _ : Unit => S)
      (fun _ s => (!₂[s, 0, s ^ 3] : EuclideanSpace ℝ (Fin 3))) ↔ (0 : ℝ) ∉ S := by
  rw [isMorseCurveFamily_iff_height _ _ (fun _ s => s ^ 3) fun _ _ => rfl]
  have d1 : deriv (fun s : ℝ => s ^ 3) = fun s => 3 * s ^ 2 := by
    funext s
    simp
  have d2 : deriv (fun s : ℝ => 3 * s ^ 2) = fun s => 6 * s := by
    funext s
    simp
    ring
  rw [d1, d2]
  constructor
  · intro h h0
    exact h () 0 h0 (by simp) (by simp)
  · intro h0 _ s hs hd
    have hs0 : s = 0 := by simpa using hd
    exact absurd (hs0 ▸ hs) h0

/-- The Morse condition is inherited by smaller parameter sets. -/
theorem isMorseCurveFamily_mono {ι : Type*} {S S' : ι → Set ℝ}
    {γ : ι → ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsMorseCurveFamily S' γ)
    (hS : ∀ c, S c ⊆ S' c) : IsMorseCurveFamily S γ :=
  fun c s hs => h c s (hS c hs)

/-- The Morse condition bears on each curve of the family by itself. -/
theorem isMorseCurveFamily_iff_forall {ι : Type*} (S : ι → Set ℝ)
    (γ : ι → ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsMorseCurveFamily S γ ↔ ∀ c, IsMorseCurveFamily (fun _ : Unit => S c) fun _ => γ c :=
  ⟨fun h c _ => h c, fun h c => h c ()⟩

/-- For curves of period `p` it is enough to test one period. -/
theorem isMorseCurveFamily_univ_iff_Ico {ι : Type*} (γ : ι → ℝ → EuclideanSpace ℝ (Fin 3))
    {p : ℝ} (hp : 0 < p) (hγ : ∀ c, Function.Periodic (γ c) p) :
    IsMorseCurveFamily (fun _ => univ) γ ↔ IsMorseCurveFamily (fun _ => Ico 0 p) γ := by
  refine ⟨fun h => isMorseCurveFamily_mono h fun _ => subset_univ _, fun h c s _ hd => ?_⟩
  have hg : Function.Periodic (fun s => γ c s 2) p := fun x => by
    show γ c (x + p) 2 = γ c x 2
    rw [hγ c x]
  have hg1 := Tangle.periodic_deriv hg
  have hg2 := Tangle.periodic_deriv hg1
  have hs₀ : toIcoMod hp 0 s ∈ Ico 0 p := by
    simpa using toIcoMod_mem_Ico hp 0 s
  rw [← hg2.sub_zsmul_eq (toIcoDiv hp 0 s), self_sub_toIcoDiv_zsmul]
  refine h c _ hs₀ ?_
  rw [← self_sub_toIcoDiv_zsmul, hg1.sub_zsmul_eq]
  exact hd

/-- For curves of period `p` the strict Morse condition, too, may be tested on one period. -/
theorem isStrictMorseCurveFamily_univ_iff_Ico {ι : Type*}
    (γ : ι → ℝ → EuclideanSpace ℝ (Fin 3)) {p : ℝ} (hp : 0 < p)
    (hγ : ∀ c, Function.Periodic (γ c) p) :
    IsStrictMorseCurveFamily (fun _ => univ) γ ↔ IsStrictMorseCurveFamily (fun _ => Ico 0 p) γ := by
  refine ⟨fun h => ⟨isMorseCurveFamily_mono h.1 fun _ => subset_univ _,
    fun c s _ c' s' _ => h.2 c s (mem_univ _) c' s' (mem_univ _)⟩, fun h => ?_⟩
  refine ⟨(isMorseCurveFamily_univ_iff_Ico γ hp hγ).2 h.1, fun c s _ c' s' _ hd hd' hh => ?_⟩
  have hg : ∀ c, Function.Periodic (fun s => γ c s 2) p := fun c x => by
    show γ c (x + p) 2 = γ c x 2
    rw [hγ c x]
  have hg1 := fun c => Tangle.periodic_deriv (hg c)
  have hs₀ : ∀ s, toIcoMod hp 0 s ∈ Ico 0 p := fun s => by
    simpa using toIcoMod_mem_Ico hp 0 s
  have key : ∀ c s, γ c (toIcoMod hp 0 s) = γ c s := fun c s => by
    rw [← self_sub_toIcoDiv_zsmul, (hγ c).sub_zsmul_eq]
  rw [← key c s, ← key c' s']
  refine h.2 c _ (hs₀ s) c' _ (hs₀ s') ?_ ?_ ?_
  · rw [← self_sub_toIcoDiv_zsmul, (hg1 c).sub_zsmul_eq]
    exact hd
  · rw [← self_sub_toIcoDiv_zsmul, (hg1 c').sub_zsmul_eq]
    exact hd'
  · rw [key c s, key c' s']
    exact hh

/-! ### Links -/

/-- The knot made of the component `i` of a link. -/
def component {n : ℕ} (L : ParametrizedLink n) (i : Fin n) : ParametrizedKnot where
  toFun w := L.toFun (i, w)
  injective' _ _ h := (Prod.ext_iff.1 (L.injective' h)).2
  contDiff' := L.contDiff' i
  deriv_ne_zero' := L.deriv_ne_zero' i

/-- The link of periodic curves of a link of circles: its component `i` is
`t ↦ L (i, e^{it})`. -/
def toLink {n : ℕ} (L : ParametrizedLink n) :
    Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n :=
  Knot.Link.ofContDiff (fun i t => L.toFun (i, Circle.exp t)) L.contDiff'
    (fun i t => by simp only [Circle.exp_add_two_pi]) L.deriv_ne_zero'
    (fun i j s t h => by
      obtain ⟨rfl, e⟩ := Prod.mk.inj (L.injective' h)
      obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 e
      exact ⟨rfl, k, by rw [hk]; ring⟩)

/-- A link is Morse exactly when each of its components is a Morse knot. -/
theorem isMorse_iff_forall_component {n : ℕ} (L : ParametrizedLink n) :
    L.IsMorse ↔ ∀ i, (component L i).IsMorse :=
  ⟨fun h i θ => h i θ (mem_univ θ), fun h i θ _ => h i θ⟩

/-- A link is Morse exactly when the link of periodic curves `t ↦ L (i, e^{it})` is a Morse link
in the sense of `Knot.Link.IsMorse`. -/
theorem isMorse_iff_isMorse_toLink {n : ℕ} (L : ParametrizedLink n) :
    (∀ i t, toLink L i t = L.toFun (i, Circle.exp t)) ∧ (L.IsMorse ↔ (toLink L).IsMorse) :=
  ⟨fun _ _ => rfl, fun h i θ => h i θ (mem_univ θ), fun h i θ _ => h i θ⟩

/-- A strict Morse link is a Morse link. -/
theorem isMorse_of_isStrictMorse {n : ℕ} {L : ParametrizedLink n} (h : L.IsStrictMorse) :
    L.IsMorse :=
  h.isMorse

/-- Edge case. The link without components is Morse and strict Morse. -/
theorem isStrictMorse_of_zero (L : ParametrizedLink 0) : L.IsMorse ∧ L.IsStrictMorse :=
  ⟨L.isMorse_of_zero, L.isStrictMorse_of_zero⟩

/-- In a strict Morse link no two distinct critical points of the height lie at the same height:
two critical points at one height lie on the same component, at the same point of the circle. -/
theorem isStrictMorse_iff {n : ℕ} (L : ParametrizedLink n) :
    L.IsStrictMorse ↔ L.IsMorse ∧ ∀ i s j t,
      deriv (fun θ => L.toFun (i, Circle.exp θ) 2) s = 0 →
        deriv (fun θ => L.toFun (j, Circle.exp θ) 2) t = 0 →
        L.toFun (i, Circle.exp s) 2 = L.toFun (j, Circle.exp t) 2 →
        i = j ∧ Circle.exp s = Circle.exp t :=
  ⟨fun h => ⟨h.1, fun i s j t hs ht hh =>
      (L.toFun_exp_eq_toFun_exp_iff i j s t).1 (h.2 i s (mem_univ _) j t (mem_univ _) hs ht hh)⟩,
    fun h => ⟨h.1, fun i s _ j t _ hs ht hh =>
      (L.toFun_exp_eq_toFun_exp_iff i j s t).2 (h.2 i s j t hs ht hh)⟩⟩

/-- The chain of vertical circles, as a family of curves, is Morse on any parameter sets: along
the circle of index `i` the height is `c i + 2 + sin θ`. -/
theorem isMorseCurveFamily_circleChainPoint {n : ℕ} (c : ℝ) (S : Fin n → Set ℝ) :
    IsMorseCurveFamily S fun i θ => Tangle.circleChainPoint c i (Circle.exp θ) := by
  have hz : ∀ (i : Fin n) (θ : ℝ), Tangle.circleChainPoint c i (Circle.exp θ) 2 =
      c * ((i : ℕ) : ℝ) + 2 + sin θ := fun i θ => by
    rw [Tangle.circleChainPoint_exp]
    rfl
  rw [isMorseCurveFamily_iff_height S _ _ hz]
  intro i θ _ h
  rw [Tangle.deriv_const_add_sin] at h
  rw [Tangle.deriv_deriv_const_add_sin]
  show -sin θ ≠ 0
  rcases Tangle.sin_eq_one_or_neg_one h with e | e <;> rw [e] <;> norm_num

/-- The chain of two vertical circles of slope `0 ≤ c ≤ 2`, as a family of curves tested at all
angles, is strict Morse exactly when `c` is neither `0` nor `2`. -/
theorem isStrictMorseCurveFamily_circleChainPoint_iff {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 2) :
    IsStrictMorseCurveFamily (fun _ : Fin 2 => univ)
      (fun i θ => Tangle.circleChainPoint c i (Circle.exp θ)) ↔ c ≠ 0 ∧ c ≠ 2 := by
  have hz : ∀ (i : Fin 2) (θ : ℝ), Tangle.circleChainPoint c i (Circle.exp θ) 2 =
      c * ((i : ℕ) : ℝ) + 2 + sin θ := fun i θ => by
    rw [Tangle.circleChainPoint_exp]
    rfl
  rw [isStrictMorseCurveFamily_iff_height _ _ _ hz, ← Tangle.circleChainPoint_eq_iff_two hc]
  simp only [Tangle.deriv_const_add_sin]
  refine ⟨fun h i s i' s' hs hs' hh => h.2 i s (mem_univ _) i' s' (mem_univ _) hs hs' hh,
    fun h => ⟨fun i θ _ hθ => ?_, fun i s _ i' s' _ hs hs' hh => h i s i' s' hs hs' hh⟩⟩
  rw [Real.deriv_cos]
  rcases Tangle.sin_eq_one_or_neg_one hθ with e | e <;> rw [e] <;> norm_num

/-- The link of a chain of vertical circles: at the angle `θ` the point of the component `i` is
`(3 i + 2 + cos θ, 0, c i + 2 + sin θ)`. -/
theorem toParametrizedLink_circleChain_apply (n : ℕ) (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 2)
    (i : Fin n) (θ : ℝ) :
    (Tangle.circleChain n c hc).toParametrizedLink.toFun (i, Circle.exp θ) =
      !₂[3 * (i : ℕ) + 2 + cos θ, 0, c * (i : ℕ) + 2 + sin θ] :=
  Tangle.circleChain_circ_exp hc i θ

/-- Example. A chain of vertical circles is a Morse link, whatever its slope: the critical points
of the height are the tops and the bottoms of the circles. -/
theorem isMorse_circleChain_link (n : ℕ) (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 2) :
    (Tangle.circleChain n c hc).toParametrizedLink.IsMorse :=
  isMorseCurveFamily_circleChainPoint c _

/-- Values. The chain of two vertical circles of slope `c` is a strict Morse link exactly when
`c ≠ 0` and `c ≠ 2`: for `c = 0` the two tops lie at the same height, for `c = 2` the top of the
first circle lies at the height of the bottom of the second; otherwise the four critical values
`1`, `3`, `c + 1`, `c + 3` are distinct. -/
theorem isStrictMorse_circleChain_link_two_iff (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 2) :
    (Tangle.circleChain 2 c hc).toParametrizedLink.IsStrictMorse ↔ c ≠ 0 ∧ c ≠ 2 :=
  isStrictMorseCurveFamily_circleChainPoint_iff hc

/-- Example. One vertical circle is a strict Morse knot: its two critical points, the top and the
bottom, lie at different heights. -/
theorem isStrictMorse_circleChain_link_one (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 2) :
    (Tangle.circleChain 1 c hc).toParametrizedLink.IsStrictMorse := by
  refine ⟨isMorseCurveFamily_circleChainPoint c _, fun i s _ i' s' _ hs hs' hh => ?_⟩
  have e : ∀ j : Fin 1, (fun θ => (Tangle.circleChain 1 c hc).circ j (Circle.exp θ) 2) =
      fun θ => c * ((j : ℕ) : ℝ) + 2 + sin θ := Tangle.circleChain_height hc
  have hs0 : cos s = 0 := by
    have := hs
    rwa [show (fun θ => (Tangle.circleChain 1 c hc).toParametrizedLink.toFun (i, Circle.exp θ) 2)
      = fun θ => c * ((i : ℕ) : ℝ) + 2 + sin θ from e i, Tangle.deriv_const_add_sin] at this
  have hs0' : cos s' = 0 := by
    have := hs'
    rwa [show (fun θ => (Tangle.circleChain 1 c hc).toParametrizedLink.toFun (i', Circle.exp θ) 2)
      = fun θ => c * ((i' : ℕ) : ℝ) + 2 + sin θ from e i', Tangle.deriv_const_add_sin] at this
  have hsin : sin s = sin s' := by
    have h1 := congrFun (e i) s
    have h2 := congrFun (e i') s'
    have h3 : (Tangle.circleChain 1 c hc).circ i (Circle.exp s) 2 =
        (Tangle.circleChain 1 c hc).circ i' (Circle.exp s') 2 := hh
    rw [h1, h2, Subsingleton.elim i i'] at h3
    linarith
  rw [Subsingleton.elim i i']
  exact Tangle.circleChainPoint_eq_of_sin_eq c _ hs0 hs0' hsin

/-- Non-example. The Hopf link made of the plane circle `(cos θ, sin θ, 0)` and of the vertical
circle `(1 + cos θ, 0, sin θ)` is not a Morse link: the height is constant on the first
component. -/
theorem not_isMorse_hopf :
    (∀ θ, ParametrizedLink.hopf.toFun (0, Circle.exp θ) = !₂[cos θ, sin θ, 0]) ∧
      (∀ θ, ParametrizedLink.hopf.toFun (1, Circle.exp θ) = !₂[1 + cos θ, 0, sin θ]) ∧
      ¬ ParametrizedLink.hopf.IsMorse := by
  refine ⟨fun θ => ?_, fun θ => ?_, fun h => ?_⟩
  · show (!₂[((Circle.exp θ : Circle) : ℂ).re, ((Circle.exp θ : Circle) : ℂ).im, 0] :
      EuclideanSpace ℝ (Fin 3)) = _
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  · show (!₂[1 + ((Circle.exp θ : Circle) : ℂ).re, 0, ((Circle.exp θ : Circle) : ℂ).im] :
      EuclideanSpace ℝ (Fin 3)) = _
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  · have e : (fun θ => ParametrizedLink.hopf.toFun (0, Circle.exp θ) 2) = fun _ => 0 := rfl
    have h0 := h 0 0 (mem_univ _)
    rw [e] at h0
    exact h0 (by simp) (by simp)

/-! ### The parametrization of a tangle -/

variable {X : TangleSkeleton}

/-- Every point of the circle is `e^{iθ}` for an angle `0 ≤ θ < 2π`. -/
theorem exists_mem_Ico_exp_eq (w : Circle) : ∃ θ ∈ Ico 0 (2 * π), Circle.exp θ = w := by
  refine ⟨toIcoMod two_pi_pos 0 (Complex.arg (w : ℂ)), ?_, ?_⟩
  · simpa using toIcoMod_mem_Ico two_pi_pos 0 (Complex.arg (w : ℂ))
  · rw [← self_sub_toIcoDiv_zsmul, Circle.periodic_exp.sub_zsmul_eq, Circle.exp_arg]

/-- Two angles in `[0, 2π)` with the same point `e^{iθ}` are equal. -/
theorem eq_of_exp_eq_of_mem_Ico {a b : ℝ} (ha : a ∈ Ico 0 (2 * π)) (hb : b ∈ Ico 0 (2 * π))
    (h : Circle.exp a = Circle.exp b) : a = b := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  rcases lt_trichotomy m 0 with hlt | rfl | hgt
  · have h1 : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
    nlinarith [pi_pos, ha.1, ha.2, hb.1, hb.2]
  · simpa using hm
  · have h1 : (1 : ℝ) ≤ m := by exact_mod_cast Int.add_one_le_of_lt hgt
    nlinarith [pi_pos, ha.1, ha.2, hb.1, hb.2]

/-- The curves of a tangle are smooth: the value `0` that `deriv` takes where a function is not
differentiable never enters the Morse conditions. -/
theorem contDiff_curve (T : Tangle X) (c : X.Component) : ContDiff ℝ ∞ (T.curve c) := by
  rcases c with i | j
  · exact T.circ_contDiff i
  · exact T.arc_contDiff j

/-- The curve of a circle is periodic in the angle, of period `2π`. -/
theorem curve_add_two_pi (T : Tangle X) (i : Fin X.circles) (θ : ℝ) :
    T.curve (.inl i) (θ + 2 * π) = T.curve (.inl i) θ := by
  show T.circ i (Circle.exp (θ + 2 * π)) = T.circ i (Circle.exp θ)
  rw [Circle.exp_add_two_pi]

/-- The curves of a tangle, each on its parameter set `[0, 2π)` or `[0, 1]`, sweep out exactly
the tangle. -/
theorem iUnion_image_curve (T : Tangle X) : ⋃ c, T.curve c '' X.paramDomain c = T.image := by
  ext x
  simp only [mem_iUnion, mem_image]
  constructor
  · rintro ⟨c, s, hs, rfl⟩
    rcases c with i | j
    · exact ⟨Sum.inl (i, Circle.exp s), rfl⟩
    · exact ⟨Sum.inr (j, ⟨s, hs⟩), rfl⟩
  · rintro ⟨⟨i, w⟩ | ⟨j, s, hs⟩, rfl⟩
    · obtain ⟨θ, hθ, rfl⟩ := exists_mem_Ico_exp_eq w
      exact ⟨.inl i, θ, hθ, rfl⟩
    · exact ⟨.inr j, s, hs, rfl⟩

/-- Every point of a tangle is the point of exactly one parameter of exactly one component: the
parameter sets `[0, 2π)` of the circles and `[0, 1]` of the arcs meet each point once. -/
theorem existsUnique_curve_eq (T : Tangle X) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ T.image) :
    ∃! p : X.Component × ℝ, p.2 ∈ X.paramDomain p.1 ∧ T.curve p.1 p.2 = x := by
  obtain ⟨⟨i, w⟩ | ⟨j, s, hs⟩, rfl⟩ := hx
  · obtain ⟨θ, hθ, rfl⟩ := exists_mem_Ico_exp_eq w
    refine ⟨(.inl i, θ), ⟨hθ, rfl⟩, ?_⟩
    rintro ⟨i' | j', s'⟩ ⟨hs', he⟩
    · have e := T.injective (a₁ := Sum.inl (i', Circle.exp s')) (a₂ := Sum.inl (i, Circle.exp θ)) he
      obtain ⟨rfl, e'⟩ := Prod.mk.inj (Sum.inl.inj e)
      have hs : s' = θ := eq_of_exp_eq_of_mem_Ico hs' hθ e'
      rw [hs]
    · exact absurd (T.injective (a₁ := Sum.inr (j', ⟨s', hs'⟩))
        (a₂ := Sum.inl (i, Circle.exp θ)) he) Sum.inr_ne_inl
  · refine ⟨(.inr j, s), ⟨hs, rfl⟩, ?_⟩
    rintro ⟨i' | j', s'⟩ ⟨hs', he⟩
    · exact absurd (T.injective (a₁ := Sum.inl (i', Circle.exp s'))
        (a₂ := Sum.inr (j, ⟨s, hs⟩)) he) Sum.inl_ne_inr
    · have e := T.injective (a₁ := Sum.inr (j', ⟨s', hs'⟩)) (a₂ := Sum.inr (j, ⟨s, hs⟩)) he
      obtain ⟨rfl, e'⟩ := Prod.mk.inj (Sum.inr.inj e)
      have hs : s' = s := congrArg Subtype.val e'
      rw [hs]

/-- Values. On the chain of vertical circles the curve of the circle of index `i` is
`θ ↦ (3 i + 2 + cos θ, 0, c i + 2 + sin θ)`: a circle is run through by the angle,
counterclockwise from `e^{i0}`. -/
theorem curve_circleChain (n : ℕ) (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 2) (i : Fin n) (θ : ℝ) :
    (Tangle.circleChain n c hc).curve (.inl i) θ =
      !₂[3 * (i : ℕ) + 2 + cos θ, 0, c * (i : ℕ) + 2 + sin θ] :=
  Tangle.circleChain_circ_exp hc i θ

/-- Values. On the cap over the parabola `4 s (1 - s)` the curve of the arc is
`s ↦ (1 + s, 0, 4 s (1 - s))`: an arc is run through by its own parameter, from its first end
`(1, 0, 0)` to its second end `(2, 0, 0)`. -/
theorem curve_parabolaCap (s : ℝ) :
    Tangle.parabolaCap.curve (.inr (0 : Fin 1)) s = !₂[1 + s, 0, 4 * s * (1 - s)] ∧
      Tangle.parabolaCap.curve (.inr (0 : Fin 1)) 0 = !₂[1, 0, 0] ∧
      Tangle.parabolaCap.curve (.inr (0 : Fin 1)) 1 = !₂[2, 0, 0] := by
  refine ⟨rfl, ?_, ?_⟩
  · show (!₂[1 + 0, 0, Tangle.parabolaProfile 0] : EuclideanSpace ℝ (Fin 3)) = _
    norm_num [Tangle.parabolaProfile]
  · show (!₂[1 + 1, 0, Tangle.parabolaProfile 1] : EuclideanSpace ℝ (Fin 3)) = _
    norm_num [Tangle.parabolaProfile]

/-! ### Morse tangles -/

/-- A tangle is Morse exactly when the height has only non-degenerate critical points on its
circles, tested at all angles, and on its arcs, tested on `[0, 1]` with both ends. -/
theorem isMorse_iff (T : Tangle X) :
    T.IsMorse ↔
      (∀ i θ, deriv (fun t => T.circ i (Circle.exp t) 2) θ = 0 →
        deriv (deriv fun t => T.circ i (Circle.exp t) 2) θ ≠ 0) ∧
      ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, deriv (fun s => T.arc j s 2) s = 0 →
        deriv (deriv fun s => T.arc j s 2) s ≠ 0 := by
  have hper : ∀ i, Function.Periodic (fun θ => T.circ i (Circle.exp θ)) (2 * π) := fun i θ => by
    show T.circ i (Circle.exp (θ + 2 * π)) = T.circ i (Circle.exp θ)
    rw [Circle.exp_add_two_pi]
  constructor
  · intro h
    exact ⟨fun i θ => (isMorseCurveFamily_univ_iff_Ico (fun i θ => T.circ i (Circle.exp θ))
      two_pi_pos hper).2 (fun i s hs => h (.inl i) s hs) i θ (mem_univ _),
      fun j s hs => h (.inr j) s hs⟩
  · rintro ⟨h1, h2⟩ (i | j) s hs
    · exact h1 i s
    · exact h2 j s hs

/-- A tangle is Morse exactly when the link of its circles is a Morse link in the sense of
`Knot.Link.IsMorse` and the height has only non-degenerate critical points on its arcs. -/
theorem isMorse_iff_isMorse_circleLink (T : Tangle X) :
    (∀ i t, T.circleLink i t = T.circ i (Circle.exp t)) ∧
      (T.IsMorse ↔ T.circleLink.IsMorse ∧
        ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, deriv (fun s => T.arc j s 2) s = 0 →
          deriv (deriv fun s => T.arc j s 2) s ≠ 0) :=
  ⟨fun _ _ => rfl, isMorse_iff T⟩

/-- A link, read as a tangle without arcs, is a Morse tangle exactly when it is a Morse link. -/
theorem isMorse_toParametrizedLink_iff {n : ℕ} (T : Tangle (TangleSkeleton.ofLink n)) :
    T.toParametrizedLink.IsMorse ↔ T.IsMorse := by
  rw [isMorse_iff]
  exact ⟨fun h => ⟨fun i θ => h i θ (mem_univ _), fun j => j.elim0⟩, fun h i θ _ => h.1 i θ⟩

/-- Example. A chain of vertical circles is a Morse tangle. -/
theorem isMorse_circleChain (n : ℕ) (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 2) :
    (Tangle.circleChain n c hc).IsMorse :=
  (isMorse_toParametrizedLink_iff _).1 (isMorse_circleChain_link n c hc)

/-- Non-example. The tangle of two linked circles of radius `1 / 2`, one in the horizontal plane
`z = 1` and one in the plane `y = 0`, is not Morse: the height is constant on the first circle.
The condition bears on every component. -/
theorem not_isMorse_hopfPair :
    (∀ θ, Tangle.hopfPair.curve (.inl (0 : Fin 2)) θ = !₂[1 + cos θ / 2, sin θ / 2, 1]) ∧
      (∀ θ, Tangle.hopfPair.curve (.inl (1 : Fin 2)) θ =
        !₂[3 / 2 + cos θ / 2, 0, 1 + sin θ / 2]) ∧
      ¬ Tangle.hopfPair.IsMorse := by
  have key : ∀ (i : Fin 2) (θ : ℝ), Tangle.hopfPair.curve (.inl i) θ =
      (1 / 2 : ℝ) • Knot.hopfCurve i θ + !₂[1, 0, 1] := fun i θ => by
    show (Knot.hopfLink.homothety (1 / 2) (by norm_num) !₂[1, 0, 1]) i
      (Complex.arg (Circle.exp θ : ℂ)) = _
    rw [Knot.Link.apply_arg_exp]
    rfl
  have k0 : ∀ θ, Tangle.hopfPair.curve (.inl (0 : Fin 2)) θ =
      !₂[1 + cos θ / 2, sin θ / 2, 1] := fun θ => by
    rw [key]
    ext k
    fin_cases k <;> simp [Knot.hopfCurve] <;> ring
  refine ⟨k0, fun θ => ?_, fun h => ?_⟩
  · rw [key]
    ext k
    fin_cases k <;> simp [Knot.hopfCurve] <;> ring
  · have e : (fun s => Tangle.hopfPair.curve (.inl (0 : Fin 2)) s 2) = fun _ => 1 :=
      funext fun s => by
        rw [k0]
        rfl
    have h0 := h (.inl (0 : Fin 2)) 0 ⟨le_rfl, two_pi_pos⟩
    rw [e] at h0
    exact h0 (by simp) (by simp)

/-- The cap over a profile `z` is Morse exactly when `z` has only non-degenerate critical points
on `[0, 1]`. -/
theorem isMorse_graphCap_iff (z : ℝ → ℝ) (hz : ContDiff ℝ ∞ z) (h0 : z 0 = 0) (h1 : z 1 = 0)
    (hpos : ∀ s ∈ Ioo (0 : ℝ) 1, z s ∈ Ioo (0 : ℝ) 2) :
    (Tangle.graphCap z hz h0 h1 hpos).IsMorse ↔
      ∀ s ∈ Icc (0 : ℝ) 1, deriv z s = 0 → deriv (deriv z) s ≠ 0 :=
  ⟨fun h s hs => h (.inr (0 : Fin 1)) s hs, fun h c s hs => by
    rcases c with i | j
    · exact i.elim0
    · exact h s hs⟩

/-- Example. The cap `s ↦ (1 + s, 0, 4 s (1 - s))` is a Morse tangle: the height has one critical
point, the maximum at `s = 1 / 2`, where its second derivative is `-8`. -/
theorem isMorse_parabolaCap :
    (∀ s, Tangle.parabolaCap.arc (0 : Fin 1) s = !₂[1 + s, 0, 4 * s * (1 - s)]) ∧
      Tangle.parabolaCap.IsMorse := by
  refine ⟨fun _ => rfl, (isMorse_graphCap_iff _ _ _ _ _).2 fun s _ _ => ?_⟩
  rw [Tangle.deriv_deriv_parabolaProfile]
  norm_num

/-- Non-example. The cap `s ↦ (1 + s, 0, 1 - (2 s - 1)⁴)` is not a Morse tangle: its maximum at
`s = 1 / 2` is a degenerate critical point of the height.  So the arcs are tested. -/
theorem not_isMorse_flatCap :
    (∀ s, Tangle.flatCap.arc (0 : Fin 1) s = !₂[1 + s, 0, 1 - (2 * s - 1) ^ 4]) ∧
      ¬ Tangle.flatCap.IsMorse := by
  refine ⟨fun _ => rfl, fun h => ?_⟩
  refine (isMorse_graphCap_iff _ _ _ _ _).1 h (1 / 2) ⟨by norm_num, by norm_num⟩ ?_ ?_
  · rw [Tangle.deriv_flatProfile]
    norm_num
  · rw [Tangle.deriv_deriv_flatProfile]
    norm_num

/-- The readings of the ends of the arcs agree on a tangle that crosses the top and the bottom of
its box transversally: then no end of an arc is a critical point of the height, and the tangle is
Morse exactly when it is Morse with the ends of the arcs left out. -/
theorem isMorse_iff_of_transverse (T : Tangle X)
    (hT : ∀ j, deriv (fun s => T.arc j s 2) 0 ≠ 0 ∧ deriv (fun s => T.arc j s 2) 1 ≠ 0) :
    T.IsMorse ↔
      IsMorseCurveFamily (fun c => Sum.elim (fun _ => Ico 0 (2 * π)) (fun _ => Ioo 0 1) c)
        T.curve :=
  (T.isMorse_readings_agree_of_transverse hT).1

/-! ### Strict Morse tangles -/

/-- A strict Morse tangle is a Morse tangle. -/
theorem isMorse_of_isStrictMorse_tangle {T : Tangle X} (h : T.IsStrictMorse) : T.IsMorse :=
  h.1

/-- A tangle is strict Morse exactly when it is Morse and no two distinct critical points of the
height lie at the same height: the height is injective on the set of critical points. -/
theorem isStrictMorse_iff_injOn_criticalSet (T : Tangle X) :
    T.IsStrictMorse ↔ T.IsMorse ∧ ∀ x ∈ T.criticalSet, ∀ y ∈ T.criticalSet, x 2 = y 2 → x = y := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rintro x ⟨c, s, hs, hd, rfl⟩ y ⟨c', s', hs', hd', rfl⟩ hxy
    exact h2 c s hs c' s' hs' hd hd' hxy
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun c s hs c' s' hs' hd hd' hh =>
      h2 _ ⟨c, s, hs, hd, rfl⟩ _ ⟨c', s', hs', hd', rfl⟩ hh⟩

/-- A link, read as a tangle without arcs, is a strict Morse tangle exactly when it is a strict
Morse link. -/
theorem isStrictMorse_toParametrizedLink_iff {n : ℕ} (T : Tangle (TangleSkeleton.ofLink n)) :
    T.toParametrizedLink.IsStrictMorse ↔ T.IsStrictMorse := by
  have hper : ∀ i, Function.Periodic (fun θ => T.circ i (Circle.exp θ)) (2 * π) := fun i θ => by
    show T.circ i (Circle.exp (θ + 2 * π)) = T.circ i (Circle.exp θ)
    rw [Circle.exp_add_two_pi]
  constructor
  · intro h
    refine ⟨(isMorse_toParametrizedLink_iff T).1 h.1, ?_⟩
    rintro (i | j) s hs (i' | j') s' hs'
    · exact h.2 i s (mem_univ _) i' s' (mem_univ _)
    · exact j'.elim0
    · exact j.elim0
    · exact j.elim0
  · intro h
    exact (isStrictMorseCurveFamily_univ_iff_Ico (fun i θ => T.circ i (Circle.exp θ)) two_pi_pos
      hper).2 ⟨fun i s hs => h.1 (.inl i) s hs,
        fun i s hs i' s' hs' => h.2 (.inl i) s hs (.inl i') s' hs'⟩

/-- Values. The chain of two vertical circles of slope `c` is a strict Morse tangle exactly when
`c ≠ 0` and `c ≠ 2`: for `c = 0` the tops of the two circles lie at the same height, for `c = 2`
the top of the first lies at the height of the bottom of the second. -/
theorem isStrictMorse_circleChain_two_iff (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 2) :
    (Tangle.circleChain 2 c hc).IsStrictMorse ↔ c ≠ 0 ∧ c ≠ 2 :=
  (isStrictMorse_toParametrizedLink_iff _).symm.trans (isStrictMorse_circleChain_link_two_iff c hc)

/-- The cap over a profile `z` is strict Morse exactly when it is Morse and two critical points
of `z` in `[0, 1]` at the same height are equal. -/
theorem isStrictMorse_graphCap_iff (z : ℝ → ℝ) (hz : ContDiff ℝ ∞ z) (h0 : z 0 = 0) (h1 : z 1 = 0)
    (hpos : ∀ s ∈ Ioo (0 : ℝ) 1, z s ∈ Ioo (0 : ℝ) 2) :
    (Tangle.graphCap z hz h0 h1 hpos).IsStrictMorse ↔
      (Tangle.graphCap z hz h0 h1 hpos).IsMorse ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
        deriv z s = 0 → deriv z s' = 0 → z s = z s' → s = s' := by
  constructor
  · rintro ⟨h, h'⟩
    refine ⟨h, fun s hs s' hs' hd hd' hh => ?_⟩
    have e : 1 + s = 1 + s' :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0)
        (h' (.inr (0 : Fin 1)) s hs (.inr (0 : Fin 1)) s' hs' hd hd' hh)
    linarith
  · rintro ⟨h, h'⟩
    refine ⟨h, ?_⟩
    rintro (i | j) s hs (i' | j') s' hs' hd hd' hh
    · exact i.elim0
    · exact i.elim0
    · exact i'.elim0
    · rw [h' s hs s' hs' hd hd' hh]
      rfl

/-- Example. The cap `s ↦ (1 + s, 0, 4 s (1 - s))` is a strict Morse tangle: the height has a
single critical point. -/
theorem isStrictMorse_parabolaCap : Tangle.parabolaCap.IsStrictMorse := by
  refine (isStrictMorse_graphCap_iff _ _ _ _ _).2 ⟨isMorse_parabolaCap.2, ?_⟩
  intro s _ s' _ hd hd' _
  rw [Tangle.deriv_parabolaProfile] at hd hd'
  linarith

/-- A Morse tangle need not be strict Morse, already with one component.  On the cap
`s ↦ (1 + s, 0, 1 + (2 s - 1)² - 2 (2 s - 1)⁴)` the height has three critical points, all
non-degenerate: the maxima at `s = 1 / 4` and `s = 3 / 4`, both at the height `9 / 8`, and the
minimum at `s = 1 / 2`.  The cap is Morse and not strict Morse. -/
theorem isMorse_not_isStrictMorse_doubleCap :
    (∀ s, Tangle.doubleCap.arc (0 : Fin 1) s =
        !₂[1 + s, 0, 1 + (2 * s - 1) ^ 2 - 2 * (2 * s - 1) ^ 4]) ∧
      Tangle.doubleCap.IsMorse ∧ ¬ Tangle.doubleCap.IsStrictMorse := by
  have hM : Tangle.doubleCap.IsMorse := by
    refine (isMorse_graphCap_iff _ _ _ _ _).2 fun s _ hd hd2 => ?_
    rw [Tangle.deriv_doubleProfile] at hd
    rw [Tangle.deriv_deriv_doubleProfile] at hd2
    have h1 : (2 * s - 1) ^ 2 = 1 / 12 := by linarith
    have h2 : (2 * s - 1) * (4 - 16 * (2 * s - 1) ^ 2) = 0 := by
      rw [← hd]
      ring
    rw [h1] at h2
    have h3 : 2 * s - 1 = 0 := by linarith
    rw [h3] at h1
    norm_num at h1
  refine ⟨fun _ => rfl, hM, fun h => ?_⟩
  have e := ((isStrictMorse_graphCap_iff _ _ _ _ _).1 h).2 (1 / 4) ⟨by norm_num, by norm_num⟩
    (3 / 4) ⟨by norm_num, by norm_num⟩ (by rw [Tangle.deriv_doubleProfile]; norm_num)
    (by rw [Tangle.deriv_doubleProfile]; norm_num) (by norm_num [Tangle.doubleProfile])
  norm_num at e

end MorseTangleSanity

/-! ### Short chords -/

namespace ComplementaryLemmas.ShortChord

/-- Between two parameters of a component at which a tangle has the same height, the height has a
critical point. -/
theorem exists_deriv_height_eq_zero {X : TangleSkeleton} (T : Tangle X) (c : X.Component)
    {s s' : ℝ} (h : T.curve c s 2 = T.curve c s' 2) (hs : s ≠ s') :
    ∃ r ∈ uIoo s s', deriv (fun r => T.curve c r 2) r = 0 := by
  have hT : ContDiff ℝ ∞ (T.curve c) := by
    rcases c with i | j
    exacts [T.circ_contDiff i, T.arc_contDiff j]
  have hC : Continuous fun r => T.curve c r 2 := (contDiff_euclidean.1 hT 2).continuous
  rcases lt_or_gt_of_ne hs with hlt | hlt
  · rw [uIoo_of_lt hlt]
    exact exists_deriv_eq_zero hlt hC.continuousOn h
  · rw [uIoo_of_gt hlt]
    exact exists_deriv_eq_zero hlt hC.continuousOn h.symm

/-- If all framing vectors are horizontal, as for a framing by a horizontal shift, a chord is short
exactly when it joins a point of the tangle to the shift of that point. -/
theorem isShortChord_iff_of_horizontal {X : TangleSkeleton} (L : FramedTangle X)
    (hc : ∀ i z, L.circFrame i z 2 = 0) (ha : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, L.arcFrame j s 2 = 0)
    (ε : ℝ) (x y : EuclideanSpace ℝ (Fin 3)) :
    L.IsShortChord ε x y ↔ ∃ p : X.Point,
      let f := Sum.elim (fun q => L.circFrame q.1 q.2) (fun q => L.arcFrame q.1 q.2) p
      x = L.toFun p ∧ y = L.toFun p + ε • f ∨ y = L.toFun p ∧ x = L.toFun p + ε • f := by
  constructor
  · rintro ⟨hxy, i | j, s, hs, s', hs', hr, h⟩
    · have e : s = s' := by
        by_contra hne
        obtain ⟨r, h1, h2⟩ := exists_deriv_height_eq_zero L.toTangle (.inl i) (s := s) (s' := s')
          (by
            rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · simpa [hc] using hxy
            · simpa [hc] using hxy.symm) hne
        exact hr r h1 h2
      subst e
      exact ⟨.inl (i, Circle.exp s), h⟩
    · have e : s = s' := by
        by_contra hne
        obtain ⟨r, h1, h2⟩ := exists_deriv_height_eq_zero L.toTangle (.inr j) (s := s) (s' := s')
          (by
            rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · simpa [ha j s' hs'] using hxy
            · simpa [ha j s' hs'] using hxy.symm) hne
        exact hr r h1 h2
      subst e
      exact ⟨.inr (j, ⟨s, hs⟩), h⟩
  · rintro ⟨⟨i, z⟩ | ⟨j, s⟩, h⟩
    · obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
      refine ⟨?_, .inl i, θ, mem_univ _, θ, mem_univ _, by simp, h⟩
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hc]
    · refine ⟨?_, .inr j, s, s.2, s, s.2, by simp, h⟩
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [ha j s s.2]

/-- The circle of `FramedTangle.beadOnWire` in terms of the angle. -/
theorem curve_beadOnWire (i : Fin TangleSkeleton.beadOnWire.circles) (θ : ℝ) :
    FramedTangle.beadOnWire.curve (.inl i) θ =
      !₂[1 + cos θ / 2, 2 * sin θ / 5, 1 / 2 + 3 * sin θ / 10] := by
  show (!₂[1 + (Circle.exp θ : ℂ).re / 2, 2 * (Circle.exp θ : ℂ).im / 5,
    1 / 2 + 3 * (Circle.exp θ : ℂ).im / 10] : EuclideanSpace ℝ (Fin 3)) = _
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- The critical points of the height on the circle of `FramedTangle.beadOnWire` are the zeros of
the cosine. -/
theorem deriv_height_beadOnWire (i : Fin TangleSkeleton.beadOnWire.circles) (θ : ℝ) :
    deriv (fun θ => FramedTangle.beadOnWire.curve (.inl i) θ 2) θ = 3 * cos θ / 10 := by
  simp only [curve_beadOnWire]
  exact ((((hasDerivAt_sin θ).const_mul 3).div_const 10).const_add (1 / 2)).deriv

/-- Example. The circle `(1 + cos θ / 2, 2 sin θ / 5, 1 / 2 + 3 sin θ / 10)` of
`FramedTangle.beadOnWire` is framed straight up.  After a lift by `9 / 50` there is a short chord
from its point `(3 / 2, 0, 1 / 2)` to the lift `(7 / 5, -6 / 25, 1 / 2)` of the point below it with
`cos θ = 4 / 5` and `sin θ = -3 / 5`. -/
theorem isShortChord_beadOnWire :
    FramedTangle.beadOnWire.IsShortChord (9 / 50) !₂[3 / 2, 0, 1 / 2]
      !₂[7 / 5, -6 / 25, 1 / 2] := by
  have hs : sin (arcsin (-(3 / 5))) = -(3 / 5) := sin_arcsin (by norm_num) (by norm_num)
  have hc : cos (arcsin (-(3 / 5))) = 4 / 5 := by
    rw [cos_arcsin, show (1 : ℝ) - (-(3 / 5)) ^ 2 = (4 / 5) ^ 2 by norm_num]
    exact sqrt_sq (by norm_num)
  obtain ⟨i⟩ : Nonempty (Fin TangleSkeleton.beadOnWire.circles) := ⟨(0 : Fin 1)⟩
  refine ⟨rfl, .inl i, 0, mem_univ _, arcsin (-(3 / 5)), mem_univ _, fun r hr => ?_,
    .inl ⟨?_, ?_⟩⟩
  · rw [deriv_height_beadOnWire]
    have h0 : arcsin (-(3 / 5)) < 0 := arcsin_lt_zero.2 (by norm_num)
    rw [uIoo_of_gt h0] at hr
    have := cos_pos_of_mem_Ioo ⟨(neg_pi_div_two_le_arcsin _).trans_lt hr.1,
      hr.2.trans (by positivity)⟩
    positivity
  · rw [curve_beadOnWire]
    norm_num
  · rw [curve_beadOnWire, hs, hc]
    show _ = _ + (9 / 50 : ℝ) • (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3))
    ext i
    fin_cases i <;> norm_num

/-- Non-example. The lifted circle has a second point at the height `1 / 2`, the lift
`(3 / 5, -6 / 25, 1 / 2)` of the point with `cos θ = -4 / 5` and `sin θ = -3 / 5`.  The chord to it
from `(3 / 2, 0, 1 / 2)` is not short: it leads across the circle, and the way along the circle
passes the bottom or the top. -/
theorem not_isShortChord_beadOnWire :
    ¬ FramedTangle.beadOnWire.IsShortChord (9 / 50) !₂[3 / 2, 0, 1 / 2]
      !₂[3 / 5, -6 / 25, 1 / 2] := by
  rintro ⟨-, i | j, s, -, s', hs', hr, h⟩
  · rcases h with ⟨hx, hy⟩ | ⟨-, hx⟩
    · rw [curve_beadOnWire] at hx hy
      have h1 : (3 / 2 : ℝ) = 1 + cos s / 2 := congrArg (fun v => v 0) hx
      have h2 : (3 / 5 : ℝ) = 1 + cos s' / 2 + 9 / 50 * 0 := congrArg (fun v => v 0) hy
      have h0 : (0 : ℝ) ∈ uIcc (cos s) (cos s') := by
        rw [uIcc_of_ge (by linarith)]
        exact ⟨by linarith, by linarith⟩
      obtain ⟨r, hr', hr0⟩ := intermediate_value_uIcc continuous_cos.continuousOn h0
      refine hr r ?_ (by rw [deriv_height_beadOnWire, hr0]; norm_num)
      rcases le_total s s' with hle | hle
      · rw [uIcc_of_le hle] at hr'
        exact mem_uIoo_of_lt (hr'.1.lt_of_ne fun e => by rw [← e] at hr0; linarith)
          (hr'.2.lt_of_ne fun e => by rw [e] at hr0; linarith)
      · rw [uIcc_of_ge hle] at hr'
        exact mem_uIoo_of_gt (hr'.1.lt_of_ne fun e => by rw [← e] at hr0; linarith)
          (hr'.2.lt_of_ne fun e => by rw [e] at hr0; linarith)
    · rw [curve_beadOnWire] at hx
      have h1 : (3 / 2 : ℝ) = 1 + cos s' / 2 + 9 / 50 * 0 := congrArg (fun v => v 0) hx
      have h2 : (0 : ℝ) = 2 * sin s' / 5 + 9 / 50 * 0 := congrArg (fun v => v 1) hx
      have h3 : (1 / 2 : ℝ) = 1 / 2 + 3 * sin s' / 10 + 9 / 50 * 1 := congrArg (fun v => v 2) hx
      linarith
  · rcases h with ⟨hx, -⟩ | ⟨hy, -⟩
    · have h1 : (3 / 2 : ℝ) = 1 := congrArg (fun v => v 0) hx
      norm_num at h1
    · have h1 : (3 / 5 : ℝ) = 1 := congrArg (fun v => v 0) hy
      norm_num at h1

end ComplementaryLemmas.ShortChord

end
