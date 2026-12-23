import Canon.Topology.Knot.Invariant.Basic
import Canon.Topology.Knot.FiniteType.ForestScheme

open Set Real
open scoped ContDiff

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace BoxedHopfLinkExample

/-- The link `L` scaled by a nonzero factor `a` and moved by the vector `c`:
its component `i` is `z ↦ c + a • L (i, z)`. A link is placed in a box by such a move.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §1.7.3 (unnumbered),
pdf p. 29.

Catalogue: qt-def-a-link-as-a-special-case-of-a-tangle. -/
noncomputable def scaleTranslate {n : ℕ} (L : ParametrizedLink n) (a : ℝ) (ha : a ≠ 0)
    (c : ℝ³) : ParametrizedLink n where
  toFun p := c + a • L.toFun p
  injective' p q h := L.injective' (smul_right_injective ℝ³ ha (add_left_cancel h))
  contDiff' i := contDiff_const.add ((L.contDiff' i).const_smul a)
  deriv_ne_zero' i t := by
    have hd : DifferentiableAt ℝ (fun t => L.toFun (i, Circle.exp t)) t :=
      ((L.contDiff' i).differentiable (WithTop.coe_ne_zero.2 ENat.top_ne_zero)).differentiableAt
    have h : HasDerivAt (fun t => c + a • L.toFun (i, Circle.exp t))
        (a • deriv (fun t => L.toFun (i, Circle.exp t)) t) t :=
      (hd.hasDerivAt.const_smul a).const_add c
    rw [h.deriv]
    exact smul_ne_zero ha (L.deriv_ne_zero' i t)

/-- The vector `(1, 0, 1)` by which the scaled Hopf link is moved into its box.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §1.7.3 (unnumbered),
pdf p. 29.

Catalogue: qt-def-a-link-as-a-special-case-of-a-tangle. -/
noncomputable def shift : ℝ³ := !₂[1, 0, 1]

/-- The Hopf link of the library, `ParametrizedLink.hopf`, scaled by `1/2` and moved by
`(1, 0, 1)`: the circle `(1 + cos t / 2, sin t / 2, 1)` and the circle
`(3/2 + cos t / 2, 0, 1 + sin t / 2)`. It lies in the open box `(0, 3) × (-1, 1) × (0, 2)`.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, 1.2.5 (the Hopf
link, pictured, pdf p. 20) and §1.7.3 (unnumbered), pdf p. 29.

Catalogue: qt-def-a-link-as-a-special-case-of-a-tangle. -/
noncomputable def boxedHopf : ParametrizedLink 2 :=
  scaleTranslate ParametrizedLink.hopf (1 / 2) (by norm_num) shift

/-- Every point of the moved Hopf link lies in the interior of the box of width `3` and
height `2`.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §1.7.3 (unnumbered),
pdf p. 29.

Catalogue: qt-def-a-link-as-a-special-case-of-a-tangle. -/
theorem boxedHopf_mem (i : Fin 2) (z : Circle) :
    boxedHopf.toFun (i, z) ∈ tangleBoxInterior 3 2 := by
  have hz := Circle.normSq_coe z
  rw [Complex.normSq_apply] at hz
  fin_cases i
  · change shift + (1 / 2 : ℝ) • !₂[(z : ℂ).re, (z : ℂ).im, 0] ∈ tangleBoxInterior 3 2
    simp [shift, tangleBoxInterior]
    and_intros <;> nlinarith [sq_nonneg ((z : ℂ).re - 1)]
  · change shift + (1 / 2 : ℝ) • !₂[1 + (z : ℂ).re, 0, (z : ℂ).im] ∈ tangleBoxInterior 3 2
    simp [shift, tangleBoxInterior]
    and_intros <;> nlinarith [sq_nonneg ((z : ℂ).re - 1)]

/-- The Hopf link as a tangle whose skeleton is two circles (`TangleSkeleton.ofLink 2`): the
moved Hopf link `boxedHopf` in the box of width `3` and height `2`, with no arcs and no ends.
This illustrates a link as the special case of a tangle with no arcs.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §1.7.3 (unnumbered),
pdf p. 29.
Catalogue: qt-def-a-link-as-a-special-case-of-a-tangle. -/
noncomputable def hopfTangle : Tangle (TangleSkeleton.ofLink 2) where
  width := 3
  height := 2
  width_pos := by norm_num
  height_pos := by norm_num
  circ i z := boxedHopf.toFun (i, z)
  arc j := j.elim0
  circ_contDiff := boxedHopf.contDiff'
  arc_contDiff j := j.elim0
  circ_deriv_ne_zero := boxedHopf.deriv_ne_zero'
  arc_deriv_ne_zero j := j.elim0
  injective := by
    rintro (p | ⟨j, s⟩) (q | ⟨k, u⟩) hpq
    · exact congrArg Sum.inl (boxedHopf.injective' hpq)
    · exact k.elim0
    · exact j.elim0
    · exact j.elim0
  topX := Fin.elim0
  bottomX := Fin.elim0
  topX_strictMono := fun k => k.elim0
  bottomX_strictMono := fun k => k.elim0
  topX_mem := fun k => k.elim0
  bottomX_mem := fun k => k.elim0
  arc_end := fun j => j.elim0
  circ_mem := boxedHopf_mem
  arc_mem := fun j => j.elim0

/-- The link of the tangle `hopfTangle` is the moved Hopf link: every point of it is
`(1, 0, 1) + ½ • hopf (i, z)`.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §1.7.3 (unnumbered),
pdf p. 29.
Catalogue: qt-def-a-link-as-a-special-case-of-a-tangle. -/
theorem hopfTangle_toParametrizedLink_apply (p : Fin 2 × Circle) :
    hopfTangle.toParametrizedLink.toFun p =
      !₂[1, 0, 1] + (1 / 2 : ℝ) • ParametrizedLink.hopf.toFun p :=
  rfl

/-- Two parametrized links with the same map are equal.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, 1.2.5.

Catalogue: qt-def-a-link-as-a-special-case-of-a-tangle. -/
theorem parametrizedLink_ext {n : ℕ} {L L' : ParametrizedLink n} (h : L.toFun = L'.toFun) :
    L = L' := by
  obtain ⟨f, _, _, _⟩ := L
  obtain ⟨g, _, _, _⟩ := L'
  subst h
  rfl

/-- The link of the tangle `hopfTangle` has the link type of the Hopf link
`ParametrizedLink.hopf`: the family `u ↦ u • (1, 0, 1) + (1 + u²)⁻¹ • hopf` is a smooth family of
links from `hopf` (at `u = 0`) to the moved Hopf link (at `u = 1`).
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §1.7.3 (unnumbered),
pdf p. 29, and p. 21, after 1.2.5 (equivalence of links).
Catalogue: qt-def-a-link-as-a-special-case-of-a-tangle. -/
theorem linkType_hopfTangle :
    LinkType.mk hopfTangle.toParametrizedLink = LinkType.mk ParametrizedLink.hopf := by
  have ha : ∀ u : ℝ, (1 + u ^ 2)⁻¹ ≠ 0 := fun u => by positivity
  let F : ℝ → ParametrizedLink 2 := fun u =>
    scaleTranslate ParametrizedLink.hopf (1 + u ^ 2)⁻¹ (ha u) (u • shift)
  refine Quot.sound ⟨univ, F, fun i => ⟨ordConnected_univ, ?_⟩, 1, mem_univ _, 0, mem_univ _,
    parametrizedLink_ext ?_, parametrizedLink_ext ?_⟩
  · have hg : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
        ParametrizedLink.hopf.toFun (i, Circle.exp p.2) :=
      (ParametrizedLink.hopf.contDiff' i).comp contDiff_snd
    have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => (1 + p.1 ^ 2)⁻¹ :=
      (contDiff_const.add (contDiff_fst.pow 2)).inv fun p => by positivity
    have hc : ContDiff ℝ ∞ fun p : ℝ × ℝ => p.1 • shift := contDiff_fst.smul contDiff_const
    have hsg : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
        (1 + p.1 ^ 2)⁻¹ • ParametrizedLink.hopf.toFun (i, Circle.exp p.2) := hs.smul hg
    exact (hc.add hsg).contDiffOn
  · funext p
    simp only [F, scaleTranslate]
    norm_num
    rfl
  · funext p
    simp [F, scaleTranslate]

/-- The two components of the link of `hopfTangle` are different circles: at `z = 1` the first
passes through `(3/2, 0, 1)` and the second through `(2, 0, 1)`.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §1.7.3 (unnumbered),
pdf p. 29.
Catalogue: qt-def-a-link-as-a-special-case-of-a-tangle. -/
theorem hopfTangle_components :
    hopfTangle.toParametrizedLink.toFun (0, 1) = !₂[3 / 2, 0, 1] ∧
      hopfTangle.toParametrizedLink.toFun (1, 1) = !₂[2, 0, 1] ∧
      hopfTangle.toParametrizedLink.toFun (0, 1) ≠ hopfTangle.toParametrizedLink.toFun (1, 1) := by
  have h0 : hopfTangle.toParametrizedLink.toFun (0, 1) = !₂[3 / 2, 0, 1] := by
    change shift + (1 / 2 : ℝ) • !₂[((1 : Circle) : ℂ).re, ((1 : Circle) : ℂ).im, 0] = _
    ext k
    fin_cases k <;> norm_num [shift]
  have h1 : hopfTangle.toParametrizedLink.toFun (1, 1) = !₂[2, 0, 1] := by
    change shift + (1 / 2 : ℝ) • !₂[1 + ((1 : Circle) : ℂ).re, 0, ((1 : Circle) : ℂ).im] = _
    ext k
    fin_cases k <;> norm_num [shift]
  refine ⟨h0, h1, ?_⟩
  rw [h0, h1]
  intro h
  have := congrArg (· 0) h
  norm_num at this

end BoxedHopfLinkExample
