import Canon.Topology.Knot.ColoredJones.UnframedUnknot

namespace UnframedUnknotTests

open FramedLink
open scoped ContDiff

/-- The plane circle of radius `e^{u/4}`, `z ↦ e^{u/4} (Re z, Im z, 0)`, a parametrized knot.

See more: Chmutov, Duzhin, Mostovoy, Introduction to Vassiliev Knot Invariants, 1.2.4, pdf p. 20.
Catalogue: none; auxiliary to qt-def-core-knot-of-a-framed-knot. -/
noncomputable def expScaledCircle (u : ℝ) : ParametrizedKnot where
  toFun z := Real.exp (u / 4) • ParametrizedKnot.standardCircle.toFun z
  injective' z w h :=
    ParametrizedKnot.standardCircle.injective' (smul_right_injective _ (Real.exp_pos _).ne' h)
  contDiff' := ParametrizedKnot.standardCircle.contDiff'.const_smul _
  deriv_ne_zero' t := by
    have hd : DifferentiableAt ℝ
        (fun t => ParametrizedKnot.standardCircle.toFun (Circle.exp t)) t :=
      (ParametrizedKnot.standardCircle.contDiff'.differentiable (by simp)) t
    have hD : HasDerivAt
        (fun t => Real.exp (u / 4) • ParametrizedKnot.standardCircle.toFun (Circle.exp t))
        (Real.exp (u / 4) •
          deriv (fun t => ParametrizedKnot.standardCircle.toFun (Circle.exp t)) t) t :=
      hd.hasDerivAt.const_smul (Real.exp (u / 4))
    rw [hD.deriv]
    exact smul_ne_zero (Real.exp_pos _).ne' (ParametrizedKnot.standardCircle.deriv_ne_zero' t)

/-- At `u = 0` the scaled circle is the plane circle of Example 1.1.2.

See more: Chmutov, Duzhin, Mostovoy, Introduction to Vassiliev Knot Invariants, 1.2.4, pdf p. 20.
Catalogue: none; auxiliary to qt-def-core-knot-of-a-framed-knot. -/
theorem expScaledCircle_zero : expScaledCircle 0 = ParametrizedKnot.standardCircle :=
  DFunLike.ext _ _ fun z => by
    show Real.exp (0 / 4) • ParametrizedKnot.standardCircle.toFun z = _
    rw [zero_div, Real.exp_zero, one_smul]
    rfl

/-- The circle of radius `e^{1/4}` is a trivial knot: the circles of radius `e^{u/4}`,
`u ∈ [0, 1]`, are a smooth isotopy from it to the plane circle.

See more: Chmutov, Duzhin, Mostovoy, Introduction to Vassiliev Knot Invariants, 1.2.4, pdf p. 20.
Catalogue: none; auxiliary to qt-def-core-knot-of-a-framed-knot. -/
theorem expScaledCircle_one_isUnknot : (expScaledCircle 1).IsUnknot := by
  refine ⟨⟨Set.Icc 0 1, expScaledCircle, ⟨Set.ordConnected_Icc, ?_⟩, 1, ⟨zero_le_one, le_rfl⟩,
    rfl⟩, 0, ⟨le_rfl, zero_le_one⟩, expScaledCircle_zero⟩
  have h : ContDiff ℝ ∞ (fun p : ℝ × ℝ => Real.exp (p.1 / 4) •
      ParametrizedKnot.standardCircle.toFun (Circle.exp p.2)) :=
    (Real.contDiff_exp.comp (contDiff_fst.div_const 4)).smul
      (ParametrizedKnot.standardCircle.contDiff'.comp contDiff_snd)
  exact h.contDiffOn

/-- Computed: the core of the `0`-framed unknot is the plane circle of radius `e^{1/4}`,
`θ ↦ (e^{1/4} Re θ, e^{1/4} Im θ, 0)`.
See more: Chmutov, Duzhin, Mostovoy, Introduction to Vassiliev Knot Invariants, §3.5, pdf p. 82.
Catalogue: qt-def-core-knot-of-a-framed-knot. -/
theorem unknot_hasCore : FramedLink.unknot.HasCore (expScaledCircle 1) := by
  refine ⟨(), fun _ => rfl, fun θ => ?_⟩
  show (Real.exp ((1 / 2 : ℝ) - 1 / 4) * (θ : ℂ).re, Real.exp ((1 / 2 : ℝ) - 1 / 4) * (θ : ℂ).im,
      -(((1 / 2 : ℝ) - 1 / 2) / 4)) =
    ((Real.exp (1 / 4) • ParametrizedKnot.standardCircle.toFun θ) 0,
      (Real.exp (1 / 4) • ParametrizedKnot.standardCircle.toFun θ) 1,
      (Real.exp (1 / 4) • ParametrizedKnot.standardCircle.toFun θ) 2)
  simp [ParametrizedKnot.standardCircle]
  norm_num

/-- Not the plane circle of radius `1`: the core of `FramedLink.unknot` is compared point by
point, and at `θ = 1` its first coordinate is `e^{1/4} ≠ 1`. A reading of `HasCore` up to
isotopy or rescaling would accept this pair.
See more: Chmutov, Duzhin, Mostovoy, Introduction to Vassiliev Knot Invariants, §3.5, pdf p. 82.
Catalogue: qt-def-core-knot-of-a-framed-knot. -/
theorem not_unknot_hasCore_standardCircle :
    ¬ FramedLink.unknot.HasCore ParametrizedKnot.standardCircle := by
  rintro ⟨k, -, h⟩
  have h1 := congrArg Prod.fst (h 1)
  have h2 : (Real.exp ((1 / 2 : ℝ) - 1 / 4) * ((1 : Circle) : ℂ).re) =
      ParametrizedKnot.standardCircle.toFun 1 0 := h1
  have h3 : Real.exp ((1 / 2 : ℝ) - 1 / 4) = 1 := by
    simpa [ParametrizedKnot.standardCircle] using h2
  have h4 : (1 / 2 : ℝ) - 1 / 4 = 0 := Real.exp_eq_one_iff _ |>.1 h3
  norm_num at h4

/-- The `0`-framed unknot is unframed-trivial: its core is the circle of radius `e^{1/4}`,
isotopic to the plane circle.
See more: Chmutov, Duzhin, Mostovoy, Introduction to Vassiliev Knot Invariants, 1.2.4, pdf p. 20.
Catalogue: none; auxiliary to qt-def-core-knot-of-a-framed-knot. -/
theorem unknot_isUnframedUnknot : FramedLink.unknot.IsUnframedUnknot :=
  ⟨expScaledCircle 1, unknot_hasCore, expScaledCircle_one_isUnknot⟩

/-- Only the cores are read: if a bijection of the components of `L` and `L'` matches their
cores, and `L` is unframed-trivial, so is `L'`. The ribbons of `L` and `L'` may differ.
See more: Chmutov, Duzhin, Mostovoy, Introduction to Vassiliev Knot Invariants, §3.5, pdf p. 82.
Catalogue: none; auxiliary to qt-def-core-knot-of-a-framed-knot. -/
theorem isUnframedUnknot_of_core_eq {L L' : FramedLink (ℝ × ℝ × ℝ)} (e : L.ι ≃ L'.ι)
    (h : ∀ k θ, L.core k θ = L'.core (e k) θ) (hL : L.IsUnframedUnknot) :
    L'.IsUnframedUnknot := by
  obtain ⟨f, ⟨k, hk, hc⟩, hu⟩ := hL
  refine ⟨f, ⟨e k, fun j => ?_, fun θ => (h k θ).symm.trans (hc θ)⟩, hu⟩
  rw [← e.apply_symm_apply j, hk (e.symm j)]

/-- The swap `(θ, s, u) ↦ (θ, u, s)` of the thickened annulus: it turns the framing band of a
component upright and keeps its core `(θ, ½, ½)`.

See more: Chmutov, Duzhin, Mostovoy, Introduction to Vassiliev Knot Invariants, §3.5, pdf p. 82.
Catalogue: none; auxiliary to qt-def-core-knot-of-a-framed-knot. -/
def swapBand : C(Circle × unitInterval × unitInterval, Circle × unitInterval × unitInterval) :=
  ⟨fun x => (x.1, x.2.2, x.2.1), by fun_prop⟩

/-- The unknot with its band turned upright: the thickening of `FramedLink.unknot` with the two
coordinates of the annulus swapped. Same core, another framing annulus.

See more: Chmutov, Duzhin, Mostovoy, Introduction to Vassiliev Knot Invariants, §3.5, pdf p. 82.
Catalogue: none; auxiliary to qt-def-core-knot-of-a-framed-knot. -/
noncomputable def uprightUnknot : FramedLink (ℝ × ℝ × ℝ) where
  ι := Unit
  toFun k := (FramedLink.unknot.toFun k).comp swapBand
  injective := by
    rintro ⟨⟨⟩, θ, s, u⟩ ⟨⟨⟩, θ', s', u'⟩ h
    have h' := @FramedLink.unknot.injective ((), (θ, u, s)) ((), (θ', u', s')) h
    injection h' with _ h
    injection h with h1 h2
    injection h2 with h3 h4
    subst h1 h3 h4
    rfl

/-- The upright unknot has another ribbon than `FramedLink.unknot`: its ribbon leaves the plane
`z = 0`, where the ribbon of `FramedLink.unknot` lies.
See more: Chmutov, Duzhin, Mostovoy, Introduction to Vassiliev Knot Invariants, §3.5, pdf p. 82.
Catalogue: none; auxiliary to qt-def-core-knot-of-a-framed-knot. -/
theorem uprightUnknot_ribbon_ne : uprightUnknot.ribbon ≠ FramedLink.unknot.ribbon := by
  intro h
  have hz : ∀ x ∈ FramedLink.unknot.ribbon, x.2.2 = 0 := by
    rintro x ⟨k, θ, s, rfl⟩
    show -((((1 / 2 : ℝ)) - 1 / 2) / 4) = 0
    norm_num
  have hmem : uprightUnknot.toFun () (1, FramedLink.band 1, ⟨1 / 2, by norm_num, by norm_num⟩) ∈
      uprightUnknot.ribbon := ⟨(), 1, 1, rfl⟩
  have h0 := hz _ (h ▸ hmem)
  have h1 : -((((1 + 2 * (1 : ℝ)) / 4) - 1 / 2) / 4) = 0 := h0
  norm_num at h1

/-- The upright unknot is unframed-trivial: it has the core of `FramedLink.unknot`, and its
other framing annulus is not read.
See more: Chmutov, Duzhin, Mostovoy, Introduction to Vassiliev Knot Invariants, §3.5, pdf p. 82.
Catalogue: none; auxiliary to qt-def-core-knot-of-a-framed-knot. -/
theorem uprightUnknot_isUnframedUnknot : uprightUnknot.IsUnframedUnknot :=
  isUnframedUnknot_of_core_eq (Equiv.refl Unit) (fun _ _ => rfl) unknot_isUnframedUnknot

/-- Non-example: the empty link is not unframed-trivial (it has no component). A reading that
asks a condition of every component, which holds vacuously on the empty link, would accept it.
See more: Chmutov, Duzhin, Mostovoy, Introduction to Vassiliev Knot Invariants, 1.2.4, pdf p. 20.
Catalogue: none; auxiliary to qt-def-core-knot-of-a-framed-knot. -/
theorem not_empty_isUnframedUnknot : ¬ (FramedLink.empty (ℝ × ℝ × ℝ)).IsUnframedUnknot := by
  rintro ⟨f, ⟨k, -, -⟩, -⟩
  exact k.elim

/-- Non-example: the `2`-cable of the unknot, two parallel copies of it, is not unframed-trivial,
because it has two components (that each component alone is an unknot is not proved here).
It fails on the count of components alone.
See more: Chmutov, Duzhin, Mostovoy, Introduction to Vassiliev Knot Invariants, 1.2.4, pdf p. 20.
Catalogue: none; auxiliary to qt-def-core-knot-of-a-framed-knot. -/
theorem not_cable_two_isUnframedUnknot :
    ¬ (FramedLink.unknot.cable fun _ => 2).IsUnframedUnknot := by
  rintro ⟨f, ⟨k, hk, -⟩, -⟩
  have h : (⟨(), 0⟩ : Σ _ : Unit, Fin 2) = ⟨(), 1⟩ := (hk ⟨(), 0⟩).trans (hk ⟨(), 1⟩).symm
  simp at h

end UnframedUnknotTests
