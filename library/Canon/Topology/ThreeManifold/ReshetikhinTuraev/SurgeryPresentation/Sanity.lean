import Canon.Topology.ThreeManifold.ReshetikhinTuraev.SurgeryPresentation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

noncomputable section

universe w

open Set CategoryTheory
open scoped unitInterval

namespace PresentationCheck

/-- The radius `¼ + s/2` of the parallel `s` of the closed ribbon.

See more: Walker, On Witten's 3-manifold invariants (1991), §8, unnumbered (printed p. 72;
pdf p. 73).
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
def ribbonRadius (s : I) : ℝ := 1 / 4 + (s : ℝ) / 2

/-- The radius is positive.

See more: Walker, On Witten's 3-manifold invariants (1991), §8, unnumbered (printed p. 72;
pdf p. 73).
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
theorem ribbonRadius_pos (s : I) : 0 < ribbonRadius s := by
  unfold ribbonRadius; linarith [s.2.1]

/-- The radius is at most `¾`.

See more: Walker, On Witten's 3-manifold invariants (1991), §8, unnumbered (printed p. 72;
pdf p. 73).
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
theorem ribbonRadius_le (s : I) : ribbonRadius s ≤ 3 / 4 := by
  unfold ribbonRadius; linarith [s.2.2]

/-- The radius determines the parallel.

See more: Walker, On Witten's 3-manifold invariants (1991), §8, unnumbered (printed p. 72;
pdf p. 73).
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
theorem ribbonRadius_injective : Function.Injective ribbonRadius := fun s s' h => by
  unfold ribbonRadius at h; exact Subtype.ext (by linarith)

/-- The point `(z, s)` of the closed ribbon: the ellipse `x = ½ - r Re z`, `h = ½ - r Im z / 2`,
`r = ¼ + s/2`, in the plane `y = 0`.

See more: Walker, On Witten's 3-manifold invariants (1991), §8, unnumbered (printed p. 72;
pdf p. 73).
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
def ribbonPoint (p : Circle × I) : ℝ × ℝ × ℝ :=
  (1 / 2 - ribbonRadius p.2 * (p.1 : ℂ).re, 0, 1 / 2 - ribbonRadius p.2 * (p.1 : ℂ).im / 2)

/-- The closed ribbon's parametrisation is continuous.

See more: Walker, On Witten's 3-manifold invariants (1991), §8, unnumbered (printed p. 72;
pdf p. 73).
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
theorem continuous_ribbonPoint : Continuous ribbonPoint := by
  have : Continuous ribbonRadius := by unfold ribbonRadius; fun_prop
  have : Continuous fun z : Circle => (z : ℂ) := continuous_subtype_val
  unfold ribbonPoint; fun_prop

/-- A point of the unit circle has `Re² + Im² = 1`.

See more: Walker, On Witten's 3-manifold invariants (1991), §8, unnumbered (printed p. 72;
pdf p. 73).
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
theorem circle_re_sq_add_im_sq (z : Circle) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  have h := Complex.normSq_eq_norm_sq (z : ℂ)
  rw [Circle.norm_coe, Complex.normSq_apply] at h
  nlinarith [h]

/-- Two points `r z`, `r' z'` (`r, r' > 0`, `z, z'` on the unit circle) with equal real and
imaginary parts have `r = r'` and `z = z'`.

See more: Walker, On Witten's 3-manifold invariants (1991), §8, unnumbered (printed p. 72;
pdf p. 73).
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
theorem polar_eq {r r' : ℝ} {z z' : Circle} (hr : 0 < r) (hr' : 0 < r')
    (hc : r * (z : ℂ).re = r' * (z' : ℂ).re) (hs : r * (z : ℂ).im = r' * (z' : ℂ).im) :
    r = r' ∧ z = z' := by
  have h2 : r ^ 2 = r' ^ 2 := by
    have e1 := circle_re_sq_add_im_sq z; have e2 := circle_re_sq_add_im_sq z'
    calc r ^ 2 = (r * (z : ℂ).re) ^ 2 + (r * (z : ℂ).im) ^ 2 := by
          rw [mul_pow, mul_pow, ← mul_add, e1, mul_one]
      _ = (r' * (z' : ℂ).re) ^ 2 + (r' * (z' : ℂ).im) ^ 2 := by rw [hc, hs]
      _ = r' ^ 2 := by rw [mul_pow, mul_pow, ← mul_add, e2, mul_one]
  have hrr : r = r' := by nlinarith
  subst hrr
  exact ⟨rfl, Subtype.ext (Complex.ext (mul_left_cancel₀ hr.ne' hc)
    (mul_left_cancel₀ hr.ne' hs))⟩

/-- The closed ribbon's parametrisation is injective.

See more: Walker, On Witten's 3-manifold invariants (1991), §8, unnumbered (printed p. 72;
pdf p. 73).
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
theorem ribbonPoint_injective : Function.Injective ribbonPoint := by
  rintro ⟨z, s⟩ ⟨z', s'⟩ h
  simp only [ribbonPoint, Prod.mk.injEq] at h
  obtain ⟨hr, hz⟩ := polar_eq (z := z) (z' := z') (ribbonRadius_pos s) (ribbonRadius_pos s')
    (by linarith [h.1]) (by linarith [h.2.2])
  exact Prod.ext hz (ribbonRadius_injective hr)

/-- A single annulus `g : S¹ × I → ℝ³` as the parametrisation of a tangle with one annulus.

See more: Walker, On Witten's 3-manifold invariants (1991), §8, unnumbered (printed p. 72;
pdf p. 73).
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
def singleAnnulus (g : C(Circle × I, ℝ × ℝ × ℝ)) :
    C((Fin 0 × I × I) ⊕ (Fin 1 × Circle × I), ℝ × ℝ × ℝ) :=
  ⟨Sum.elim (fun x => x.1.elim0) fun x => g x.2,
    continuous_sumElim.2 ⟨(Topology.IsEmbedding.of_subsingleton _).continuous,
      g.continuous.comp continuous_snd⟩⟩

/-- The one-annulus parametrisation of an injective map is injective.

See more: Walker, On Witten's 3-manifold invariants (1991), §8, unnumbered (printed p. 72;
pdf p. 73).
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
theorem singleAnnulus_injective {g : C(Circle × I, ℝ × ℝ × ℝ)} (hg : Function.Injective g) :
    Function.Injective (singleAnnulus g) := by
  rintro (⟨j, -⟩ | ⟨b, p⟩) (⟨j', -⟩ | ⟨b', p'⟩) h
  · exact j.elim0
  · exact j.elim0
  · exact j'.elim0
  · have h' : g p = g p' := h
    rw [Subsingleton.elim b b', hg h']

/-- `|Im z| ≤ 1` on the unit circle.

See more: Walker, On Witten's 3-manifold invariants (1991), §8, unnumbered (printed p. 72;
pdf p. 73).
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
theorem circle_abs_im_le_one (z : Circle) : |(z : ℂ).im| ≤ 1 :=
  (Complex.abs_im_le_norm _).trans (Circle.norm_coe z).le

/-- The ellipse of the closed ribbon read in the angle, on all of `ℝ × ℝ`:
`(θ, s) ↦ (½ - r cos θ, 0, ½ - r sin θ / 2)`, `r = ¼ + s/2`.

See more: Walker, On Witten's 3-manifold invariants (1991), §8, unnumbered (printed p. 72;
pdf p. 73).
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
def ellipseMap (p : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 - (1 / 4 + 1 / 2 * p.2) * Real.cos p.1, 0,
    1 / 2 - 1 / 2 * ((1 / 4 + 1 / 2 * p.2) * Real.sin p.1))

/-- The ellipse map is smooth.

See more: Walker, On Witten's 3-manifold invariants (1991), §8, unnumbered (printed p. 72;
pdf p. 73).
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
theorem contDiff_ellipseMap : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ellipseMap := by
  unfold ellipseMap; fun_prop

/-- The ellipse map is an immersion where its radius `¼ + s/2` does not vanish.

See more: Walker, On Witten's 3-manifold invariants (1991), §8, unnumbered (printed p. 72;
pdf p. 73).
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
theorem injective_fderiv_ellipseMap (p : ℝ × ℝ) (hr0 : 1 / 4 + 1 / 2 * p.2 ≠ 0) :
    Function.Injective (fderiv ℝ ellipseMap p) := by
  have hfst : HasFDerivAt (fun q : ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    hasFDerivAt_fst
  have hsnd : HasFDerivAt (fun q : ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    hasFDerivAt_snd
  have hr := (hsnd.const_mul (1 / 2 : ℝ)).const_add (1 / 4 : ℝ)
  have he1 := (hr.mul hfst.cos).const_sub (1 / 2 : ℝ)
  have he3 := ((hr.mul hfst.sin).const_mul (1 / 2 : ℝ)).const_sub (1 / 2 : ℝ)
  have hE : HasFDerivAt ellipseMap _ p := he1.prodMk ((hasFDerivAt_const (0 : ℝ) p).prodMk he3)
  rw [hE.fderiv]
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have e1 : -((1 / 4 + 1 / 2 * p.2) * (-Real.sin p.1 * v.1) +
      Real.cos p.1 * (1 / 2 * v.2)) = 0 := congrArg Prod.fst hv
  have e3 : -(1 / 2 * ((1 / 4 + 1 / 2 * p.2) * (Real.cos p.1 * v.1) +
      Real.sin p.1 * (1 / 2 * v.2))) = 0 := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) hv
  have hsc := Real.sin_sq_add_cos_sq p.1
  have ha : (1 / 4 + 1 / 2 * p.2) * v.1 = 0 := by
    linear_combination Real.sin p.1 * e1 - 2 * Real.cos p.1 * e3 -
      (1 / 4 + 1 / 2 * p.2) * v.1 * hsc
  have hb : v.2 = 0 := by
    linear_combination -2 * Real.cos p.1 * e1 - 4 * Real.sin p.1 * e3 - v.2 * hsc
  exact Prod.ext ((mul_eq_zero.1 ha).resolve_left hr0) hb

/-- On the annulus the ellipse map read in the angle is the closed ribbon's parametrisation.

See more: Walker, On Witten's 3-manifold invariants (1991), §8, unnumbered (printed p. 72;
pdf p. 73).
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
theorem ellipseMap_eq (θ : ℝ) (s : I) :
    ellipseMap (θ, (s : ℝ)) = ribbonPoint (Circle.exp θ, s) := by
  refine Prod.ext ?_ (Prod.ext rfl ?_) <;>
    simp only [ellipseMap, ribbonPoint, ribbonRadius, Circle.coe_exp,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] <;> ring

/-- The closed ribbon (a flat unknot): one annulus, an ellipse about `(½, 0, ½)` in the front
plane, labelled `a`; no band and no ends.

See more: Walker, On Witten's 3-manifold invariants (1991), §8, unnumbered (printed p. 72;
pdf p. 73).
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
def unknotRibbon {Lab : Type w} (a : Lab) : RibbonTangle Lab where
  source := []
  target := []
  bands := 0
  annuli := 1
  toFun := singleAnnulus ⟨ribbonPoint, continuous_ribbonPoint⟩
  isEmbedding := ((singleAnnulus _).continuous.isClosedEmbedding
    (singleAnnulus_injective ribbonPoint_injective)).isEmbedding
  smooth_band b := b.elim0
  smooth_annulus j :=
    ⟨ellipseMap, contDiff_ellipseMap, fun θ s => ellipseMap_eq θ s, fun θ s =>
      injective_fderiv_ellipseMap _ (ne_of_gt (by
        have := s.2.1
        show (0 : ℝ) < 1 / 4 + 1 / 2 * (s : ℝ)
        linarith))⟩
  label _ := a
  slot := Equiv.equivOfIsEmpty (Fin 0 × Bool) (Fin 0 ⊕ Fin 0)
  slot_spec b := b.elim0
  mem_Icc x := by
    rcases x with ⟨j, -⟩ | ⟨b, z, s⟩
    · exact j.elim0
    · show 1 / 2 - ribbonRadius s * (z : ℂ).im / 2 ∈ Icc 0 1
      have := ribbonRadius_pos s; have := ribbonRadius_le s
      have := abs_le.1 (circle_abs_im_le_one z)
      constructor <;> nlinarith
  mem_Ioo x := by
    rcases x with ⟨j, -⟩ | ⟨b, z, s⟩
    · exact j.elim0
    · left
      show 1 / 2 - ribbonRadius s * (z : ℂ).im / 2 ∈ Ioo 0 1
      have := ribbonRadius_pos s; have := ribbonRadius_le s
      have := abs_le.1 (circle_abs_im_le_one z)
      constructor <;> nlinarith
  straight := by
    refine ⟨1 / 16, by norm_num, fun b => b.elim0, fun x hx => ?_⟩
    rcases x with ⟨j, -⟩ | ⟨b, z, s⟩
    · exact j.elim0
    · exfalso
      have hx' : 1 / 2 - ribbonRadius s * (z : ℂ).im / 2 < 1 / 16 ∨
          1 - 1 / 16 < 1 / 2 - ribbonRadius s * (z : ℂ).im / 2 := hx
      have := ribbonRadius_pos s; have := ribbonRadius_le s
      have := abs_le.1 (circle_abs_im_le_one z)
      rcases hx' with h | h <;> nlinarith

/-- The radius `max(u, ⅛ + u/2)` of the level `u` of the solid torus: it is `u` on `[¼, 1]`
(where the framing ribbon lies) and stays positive at `u = 0`.

See more: Detcherry–Kalfagianni–Yang, Turaev-Viro invariants, colored Jones polynomials and volume,
§2.1, unnumbered (pdf p. 5).
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
def tubeRadius (u : ℝ) : ℝ := max u (1 / 8 + u / 2)

/-- The radius of the solid torus is positive on `[0, 1]`.

See more: Detcherry–Kalfagianni–Yang, Turaev-Viro invariants, colored Jones polynomials and volume,
§2.1, unnumbered (pdf p. 5).
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
theorem tubeRadius_pos (u : I) : 0 < tubeRadius u :=
  lt_max_of_lt_right (by linarith [u.2.1])

/-- The radius of the solid torus is strictly increasing.

See more: Detcherry–Kalfagianni–Yang, Turaev-Viro invariants, colored Jones polynomials and volume,
§2.1, unnumbered (pdf p. 5).
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
theorem tubeRadius_strictMono : StrictMono tubeRadius := fun a b h =>
  max_lt (lt_of_lt_of_le h (le_max_left _ _))
    (lt_of_lt_of_le (by linarith) (le_max_right _ _))

/-- On the framing ribbon the radius of the solid torus is the radius of the closed ribbon:
`max(band s, ⅛ + band s / 2) = ¼ + s/2`, with `band s = (1 + 2s)/4`.

See more: Detcherry–Kalfagianni–Yang, Turaev-Viro invariants, colored Jones polynomials and volume,
§2.1, unnumbered (pdf p. 5).
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
theorem tubeRadius_band (s : I) : tubeRadius (FramedLink.band s) = ribbonRadius s := by
  have hb : ((FramedLink.band s : I) : ℝ) = (1 + 2 * (s : ℝ)) / 4 := rfl
  rw [tubeRadius, hb, max_eq_left (by linarith [s.2.1]), ribbonRadius]
  ring

/-- The point `(z, u, v)` of the solid torus of offset `c`: `x = ½ - ρ(u) Re z`, `y = v - c`,
`h = ½ - ρ(u) Im z / 2`, `ρ = tubeRadius`.

See more: Detcherry–Kalfagianni–Yang, Turaev-Viro invariants, colored Jones polynomials and volume,
§2.1, unnumbered (pdf p. 5).
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
def tubePoint (c : ℝ) (p : Circle × I × I) : ℝ × ℝ × ℝ :=
  (1 / 2 - tubeRadius p.2.1 * (p.1 : ℂ).re, (p.2.2 : ℝ) - c,
    1 / 2 - tubeRadius p.2.1 * (p.1 : ℂ).im / 2)

/-- The solid torus's parametrisation is continuous.

See more: Detcherry–Kalfagianni–Yang, Turaev-Viro invariants, colored Jones polynomials and volume,
§2.1, unnumbered (pdf p. 5).
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
theorem continuous_tubePoint (c : ℝ) : Continuous (tubePoint c) := by
  have : Continuous tubeRadius := by unfold tubeRadius; fun_prop
  have : Continuous fun z : Circle => (z : ℂ) := continuous_subtype_val
  unfold tubePoint; fun_prop

/-- The solid torus's parametrisation is injective.

See more: Detcherry–Kalfagianni–Yang, Turaev-Viro invariants, colored Jones polynomials and volume,
§2.1, unnumbered (pdf p. 5).
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
theorem tubePoint_injective (c : ℝ) : Function.Injective (tubePoint c) := by
  rintro ⟨z, u, v⟩ ⟨z', u', v'⟩ h
  simp only [tubePoint, Prod.mk.injEq] at h
  obtain ⟨hr, hz⟩ := polar_eq (z := z) (z' := z') (tubeRadius_pos u) (tubeRadius_pos u')
    (by linarith [h.1]) (by linarith [h.2.2])
  have hu : u = u' := Subtype.ext (tubeRadius_strictMono.injective hr)
  have hv : v = v' := Subtype.ext (by linarith [h.2.1])
  rw [hz, hu, hv]

/-- The solid torus of offset `c` about the closed ribbon, as a framed link with one component.
Its framing ribbon is the level `v = ½`, at `y = ½ - c`.

See more: Detcherry–Kalfagianni–Yang, Turaev-Viro invariants, colored Jones polynomials and volume,
§2.1, unnumbered (pdf p. 5).
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
def tube (c : ℝ) : FramedLink (ℝ × ℝ × ℝ) where
  ι := Unit
  toFun _ := ⟨tubePoint c, continuous_tubePoint c⟩
  injective := by
    rintro ⟨⟨⟩, p⟩ ⟨⟨⟩, q⟩ h
    exact Prod.ext rfl (tubePoint_injective c h)

/-- The one component of the solid torus, matched with the one annulus of the closed ribbon.

See more: Walker, On Witten's 3-manifold invariants (1991), §8, unnumbered (printed p. 78;
pdf p. 79).
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
def tubeEquiv {Lab : Type w} (a : Lab) (c : ℝ) :
    (tube c).ι ≃ (Finset.univ : Finset (Fin (unknotRibbon a).annuli)) where
  toFun _ := ⟨⟨0, Nat.one_pos⟩, Finset.mem_univ _⟩
  invFun _ := ()
  left_inv _ := rfl
  right_inv j := Subtype.ext (Fin.ext (by
    have := j.1.2; change (j.1 : ℕ) < 1 at this; change 0 = (j.1 : ℕ); omega))

/-- The solid torus of offset `½` is a thickening of the closed ribbon, its one annulus a
surgery ribbon: its framing ribbon at `(z, s)` is
`(½ - ρ(band s) Re z, 0, ½ - ρ(band s) Im z / 2)` and `ρ(band s) = ¼ + s/2` is the radius of the
closed ribbon. The clauses on the bands and on the annuli outside `S` hold because there are
none.
See more: Walker, On Witten's 3-manifold invariants (1991), §8, unnumbered (printed p. 78), on
surgery along annuli of a ribbon tangle.
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
theorem isThickening_unknotRibbon {Lab : Type w} (a : Lab) :
    (unknotRibbon a).IsThickening Finset.univ (tube (1 / 2)) (tubeEquiv a (1 / 2)) := by
  refine ⟨fun k p => ?_, fun b => b.elim0, fun j hj => absurd (Finset.mem_univ j) hj⟩
  obtain ⟨z, s⟩ := p
  change tubePoint (1 / 2) (z, FramedLink.band s, ⟨1 / 2, by norm_num, by norm_num⟩) =
    ribbonPoint (z, s)
  simp only [tubePoint, ribbonPoint, tubeRadius_band]
  norm_num

/-- Non-example: the same solid torus moved by half its width (offset `0`) is not a thickening
of the closed ribbon, for any matching of components, although the closed ribbon still lies in
it (on its boundary `v = 0`). Its framing ribbon lies in the plane `y = ½`, the closed ribbon in
`y = 0`. A reading of the relation that only asks the annulus to lie in the solid torus would
accept it.
See more: Walker, On Witten's 3-manifold invariants (1991), §8, unnumbered (printed p. 78).
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
theorem not_isThickening_tube_zero {Lab : Type w} (a : Lab)
    (e : (tube 0).ι ≃ (Finset.univ : Finset (Fin (unknotRibbon a).annuli))) :
    ¬ (unknotRibbon a).IsThickening Finset.univ (tube 0) e := by
  intro h
  have h1 := congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) (h.1 () (1, 0))
  change ((⟨1 / 2, by norm_num, by norm_num⟩ : I) : ℝ) - 0 = (0 : ℝ) at h1
  norm_num at h1

/-- The closed ribbon lies in the solid torus of offset `0`: its point `(z, s)` is the point
`(z, band s, 0)` of that solid torus, on its boundary. So the non-example above is not a matter
of containment.
See more: Walker, On Witten's 3-manifold invariants (1991), §8, unnumbered (printed p. 78;
pdf p. 79).
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
theorem unknotRibbon_mem_tube_zero {Lab : Type w} (a : Lab) (p : Circle × I) :
    (unknotRibbon a).toFun (.inr (⟨0, Nat.one_pos⟩, p)) ∈ range ((tube 0).toFun ()) := by
  obtain ⟨z, s⟩ := p
  refine ⟨(z, FramedLink.band s, 0), ?_⟩
  show tubePoint 0 (z, FramedLink.band s, 0) = ribbonPoint (z, s)
  simp only [tubePoint, ribbonPoint, tubeRadius_band]
  norm_num

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "e₁" => (!₂[1, 0, 0] : ℝ³)
local notation "e₃" => (!₂[0, 0, 1] : ℝ³)
local notation "c₀" => (!₂[1 / 2, 0, 1 / 2] : ℝ³)

/-- The radius `¼ + u/2` of the level `u` of the band, on all of `ℝ`.

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §1.8.1
(unnumbered; printed p. 32; no pdf page is given).
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
def bandRadius (u : ℝ) : ℝ := 1 / 4 + u / 2

/-- The closed ribbon as a band `S¹ × ℝ → ℝ³`: `(z, u) ↦ (½ - r Re z, 0, ½ - r Im z / 2)`,
`r = ¼ + u/2`.

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §1.8.1
(unnumbered; printed p. 32; no pdf page is given).
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
def ellipseBandMap (p : Circle × ℝ) : ℝ³ :=
  c₀ + (-(bandRadius p.2 * (p.1 : ℂ).re)) • e₁ + (-(bandRadius p.2 * (p.1 : ℂ).im / 2)) • e₃

/-- The band map read in the angle.

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §1.8.1
(unnumbered; printed p. 32; no pdf page is given).
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
theorem ellipseBandMap_exp (t u : ℝ) : ellipseBandMap (Circle.exp t, u) =
    c₀ + (-((1 / 4 + u / 2) * Real.cos t)) • e₁ + (-((1 / 4 + u / 2) * Real.sin t / 2)) • e₃ := by
  simp only [ellipseBandMap, bandRadius, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]

/-- The three coordinates of the band map.

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §1.8.1
(unnumbered; printed p. 32; no pdf page is given).
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
theorem ellipseBandMap_coords (p : Circle × ℝ) :
    (ellipseBandMap p 0, ellipseBandMap p 1, ellipseBandMap p 2) =
      (1 / 2 - bandRadius p.2 * (p.1 : ℂ).re, 0, 1 / 2 - bandRadius p.2 * (p.1 : ℂ).im / 2) := by
  simp [ellipseBandMap]
  constructor <;> ring

/-- The band map is injective on the band `S¹ × [0, 1]`.

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §1.8.1
(unnumbered; printed p. 32; no pdf page is given).
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
theorem ellipseBandMap_injOn : InjOn ellipseBandMap (univ ×ˢ Icc 0 1) := by
  rintro ⟨z, u⟩ ⟨-, hu⟩ ⟨z', u'⟩ ⟨-, hu'⟩ h
  have h' := congrArg (fun v => (v 0, v 1, v 2)) h
  simp only [ellipseBandMap_coords, Prod.mk.injEq] at h'
  have hr : 0 < bandRadius u := by unfold bandRadius; linarith [hu.1]
  have hr' : 0 < bandRadius u' := by unfold bandRadius; linarith [hu'.1]
  obtain ⟨hrr, hz⟩ := polar_eq (z := z) (z' := z') hr hr' (by linarith [h'.1])
    (by linarith [h'.2.2])
  have huu : u = u' := by unfold bandRadius at hrr; linarith
  rw [hz, huu]

/-- The two derivatives of the band map are linearly independent at every point of the band.

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §1.8.1
(unnumbered; printed p. 32; no pdf page is given).
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
theorem ellipseBandMap_linearIndependent (t u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
    LinearIndependent ℝ ![deriv (fun t => ellipseBandMap (Circle.exp t, u)) t,
      deriv (fun u => ellipseBandMap (Circle.exp t, u)) u] := by
  have hft : (fun t => ellipseBandMap (Circle.exp t, u)) = fun t =>
      c₀ + (-((1 / 4 + u / 2) * Real.cos t)) • e₁ + (-((1 / 4 + u / 2) * Real.sin t / 2)) • e₃ :=
    funext fun t => ellipseBandMap_exp t u
  have hfu : (fun u => ellipseBandMap (Circle.exp t, u)) = fun u =>
      c₀ + (-((1 / 4 + u / 2) * Real.cos t)) • e₁ + (-((1 / 4 + u / 2) * Real.sin t / 2)) • e₃ :=
    funext fun u => ellipseBandMap_exp t u
  have h1 := ((Real.hasDerivAt_cos t).const_mul (1 / 4 + u / 2)).neg
  have h3 := (((Real.hasDerivAt_sin t).const_mul (1 / 4 + u / 2)).div_const 2).neg
  have hdt := ((hasDerivAt_const t c₀).add (h1.smul_const e₁)).add (h3.smul_const e₃)
  have hr := ((hasDerivAt_id u).div_const 2).const_add (1 / 4 : ℝ)
  have g1 := (hr.mul_const (Real.cos t)).neg
  have g3 := ((hr.mul_const (Real.sin t)).div_const 2).neg
  have hdu := ((hasDerivAt_const u c₀).add (g1.smul_const e₁)).add (g3.smul_const e₃)
  have hdt2 : HasDerivAt (fun t => c₀ + (-((1 / 4 + u / 2) * Real.cos t)) • e₁ +
      (-((1 / 4 + u / 2) * Real.sin t / 2)) • e₃) _ t := hdt
  have hdu2 : HasDerivAt (fun u => c₀ + (-((1 / 4 + u / 2) * Real.cos t)) • e₁ +
      (-((1 / 4 + u / 2) * Real.sin t / 2)) • e₃) _ u := hdu
  rw [hft, hfu, hdt2.deriv, hdu2.deriv, LinearIndependent.pair_iff]
  intro a b hab
  have E0 := congrArg (· 0) hab; have E2 := congrArg (· 2) hab
  simp at E0 E2
  have hsc := Real.sin_sq_add_cos_sq t
  have hr0 : 0 < 1 / 4 + u / 2 := by linarith [hu.1]
  have ha : a * (1 / 4 + u / 2) = 0 := by
    linear_combination Real.sin t * E0 - 2 * Real.cos t * E2 - a * (1 / 4 + u / 2) * hsc
  have hb : b = 0 := by
    linear_combination -2 * Real.cos t * E0 - 4 * Real.sin t * E2 - b * hsc
  exact ⟨(mul_eq_zero.1 ha).resolve_right hr0.ne', hb⟩

/-- The closed ribbon as a knotted band: its core is the ellipse of radius `½`, its push-off
the ellipse of radius `¾`.

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §1.8.1
(unnumbered; printed p. 32; no pdf page is given).
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
def ellipseBand : KnottedBand where
  toFun := ellipseBandMap
  contDiff' := by
    have : (fun p : ℝ × ℝ => ellipseBandMap (Circle.exp p.1, p.2)) = fun p =>
        c₀ + (-((1 / 4 + p.2 / 2) * Real.cos p.1)) • e₁ +
          (-((1 / 4 + p.2 / 2) * Real.sin p.1 / 2)) • e₃ :=
      funext fun p => ellipseBandMap_exp p.1 p.2
    rw [this]
    fun_prop
  injOn' := ellipseBandMap_injOn
  linearIndependent' := ellipseBandMap_linearIndependent

/-- The linear part `w ↦ (-Re w / 2, 0, -Im w / 4)` of the flat disk spanning the core.

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §2.2
(unnumbered; printed pp. 42-43; no pdf page is given).
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
def diskMap : ℂ →L[ℝ] ℝ³ :=
  (-(1 / 2 : ℝ)) • Complex.reCLM.smulRight e₁ + (-(1 / 4 : ℝ)) • Complex.imCLM.smulRight e₃

/-- The coordinates of the flat disk.

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §2.2
(unnumbered; printed pp. 42-43; no pdf page is given).
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
theorem disk_coords (w : ℂ) :
    ((c₀ + diskMap w) 0, (c₀ + diskMap w) 1, (c₀ + diskMap w) 2) =
      (1 / 2 - w.re / 2, 0, 1 / 2 - w.im / 4) := by
  simp [diskMap]
  constructor <;> ring

/-- The flat elliptic disk `w ↦ (½ - Re w / 2, 0, ½ - Im w / 4)` spanning the core of the band.

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §2.2
(unnumbered; printed pp. 42-43; no pdf page is given).
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
def coreDisk : ellipseBand.core.SpanningDisk where
  toFun w := c₀ + diskMap w
  contDiff' := contDiff_const.add diskMap.contDiff
  injective_fderiv' w _ := by
    rw [fderiv_const_add, ContinuousLinearMap.fderiv]
    intro a b hab
    have h := congrArg (fun v => (v 0, v 2)) (congrArg (c₀ + ·) hab)
    have ha := disk_coords a; have hb := disk_coords b
    simp only [Prod.mk.injEq] at h ha hb
    exact Complex.ext (by linarith [h.1, ha.1, hb.1]) (by linarith [h.2, ha.2.2, hb.2.2])
  boundary' z := by
    have h1 := disk_coords z
    have h2 := ellipseBandMap_coords (z, 1 / 2)
    show c₀ + diskMap z = ellipseBandMap (z, 1 / 2)
    ext i
    fin_cases i
    · have := congrArg Prod.fst h1; have := congrArg Prod.fst h2
      simp only [bandRadius] at *
      simp only [Fin.zero_eta, Fin.isValue]
      linarith
    · have := congrArg (fun q => q.2.1) h1; have := congrArg (fun q => q.2.1) h2
      simp only at *
      simp only [Fin.mk_one, Fin.isValue]
      linarith
    · have := congrArg (fun q => q.2.2) h1; have := congrArg (fun q => q.2.2) h2
      simp only [bandRadius] at *
      simp only [Fin.reduceFinMk, Fin.isValue]
      linarith

/-- A point of the closed unit disk has `Re² + Im² ≤ 1`.

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §2.2
(unnumbered; printed pp. 42-43; no pdf page is given).
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
theorem disk_re_sq_add_im_sq {w : ℂ} (hw : w ∈ Metric.closedBall (0 : ℂ) 1) :
    w.re ^ 2 + w.im ^ 2 ≤ 1 := by
  rw [Metric.mem_closedBall, dist_zero_right] at hw
  have h := Complex.normSq_eq_norm_sq w
  rw [Complex.normSq_apply] at h
  nlinarith [norm_nonneg w]

/-- The disk spanning the core misses the push-off: the disk lies inside the ellipse of radius
`½`, the push-off is the ellipse of radius `¾`.

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §2.2
(unnumbered; printed pp. 42-43; no pdf page is given).
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
theorem coreDisk_intersections : coreDisk.intersections ellipseBand.pushoff = ∅ := by
  refine eq_empty_iff_forall_notMem.2 ?_
  rintro w ⟨hw, z, hz⟩
  have hz' : ellipseBandMap (z, 1) = c₀ + diskMap w := hz
  have h := congrArg (fun v => (v 0, v 1, v 2)) hz'
  simp only [ellipseBandMap_coords] at h
  rw [disk_coords] at h
  simp only [Prod.mk.injEq, bandRadius] at h
  have e0 : w.re = 3 / 2 * (z : ℂ).re := by linarith [h.1]
  have e2 : w.im = 3 / 2 * (z : ℂ).im := by linarith [h.2.2]
  have hd := disk_re_sq_add_im_sq hw
  rw [e0, e2] at hd
  nlinarith [circle_re_sq_add_im_sq z]

/-- The band of the closed ribbon has self-linking number `0`: its core and push-off are
disjoint, and the flat disk spanning the core misses the push-off.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §2.2.3
(Definition; printed p. 44; no pdf page is given).
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
theorem isSelfLinkingNumber_ellipseBand : ellipseBand.IsSelfLinkingNumber 0 := by
  refine ⟨Set.disjoint_left.2 ?_, coreDisk, ⟨?_, ?_⟩, ?_⟩
  · rintro _ ⟨z, rfl⟩ ⟨z', hz'⟩
    have hz'' : ellipseBandMap (z', 1) = ellipseBandMap (z, 1 / 2) := hz'
    have := ellipseBandMap_injOn ⟨mem_univ z', ⟨zero_le_one, le_rfl⟩⟩
      ⟨mem_univ z, ⟨by norm_num, by norm_num⟩⟩ hz''
    simp only [Prod.mk.injEq] at this
    norm_num at this
  · rw [coreDisk_intersections]; exact finite_empty
  · rw [coreDisk_intersections]; simp
  · rw [ParametrizedKnot.SpanningDisk.intersectionNumber, coreDisk_intersections,
      finsum_mem_empty]

/-- The framing ribbon of the solid torus of offset `½` at `(z, s)` is the point `(z, s)` of the
band, coordinate by coordinate.

See more: Detcherry–Kalfagianni–Yang, Turaev-Viro invariants, colored Jones polynomials and volume,
§2.1, unnumbered (pdf p. 5).
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
theorem tube_ribbonMap (z : Circle) (s : I) :
    (tube (1 / 2)).ribbonMap ((), z, s) =
      (ellipseBandMap (z, s) 0, ellipseBandMap (z, s) 1, ellipseBandMap (z, s) 2) := by
  rw [ellipseBandMap_coords]
  change tubePoint (1 / 2) (z, FramedLink.band s, ⟨1 / 2, by norm_num, by norm_num⟩) = _
  simp only [tubePoint, tubeRadius_band]
  norm_num [bandRadius, ribbonRadius]

/-- The one component of the solid torus of offset `½` has framing number `0`: its framing
ribbon is the image of the band of the closed ribbon, whose self-linking number is `0`.
See more: Detcherry–Kalfagianni–Yang, Turaev-Viro invariants, colored Jones polynomials and volume,
§2.1, unnumbered (pdf p. 5).
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
theorem isFramingNumber_tube : (tube (1 / 2)).IsFramingNumber () 0 := by
  refine ⟨ellipseBand, isSelfLinkingNumber_ellipseBand, Set.ext fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨⟨θ, s⟩, ⟨-, hs⟩, rfl⟩
    exact ⟨(θ, ⟨s, hs⟩), tube_ribbonMap θ ⟨s, hs⟩⟩
  · rintro ⟨⟨θ, s⟩, rfl⟩
    exact ⟨(θ, (s : ℝ)), ⟨mem_univ _, s.2⟩, (tube_ribbonMap θ s).symm⟩

/-- The closed ribbon, its one annulus a surgery ribbon, has the linking matrix `0` (its one
entry is the framing number `0` of its thickening; there is no pair of distinct annuli). This
reads the signature of the zero-framed unknot from the library's linking matrix.
See more: Walker, On Witten's 3-manifold invariants (1991), §8, unnumbered (printed p. 78;
pdf p. 79), where the zero-framed unknot appears as a surgery presentation; here this is the
statement that the closed ribbon's linking matrix is `0`.
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
theorem isLinkingMatrix_unknotRibbon {Lab : Type w} (a : Lab) :
    (unknotRibbon a).IsLinkingMatrix Finset.univ 0 := by
  refine ⟨tube (1 / 2), tubeEquiv a (1 / 2), isThickening_unknotRibbon a, fun k => ?_,
    fun j k hjk => absurd (by cases j; cases k; rfl) hjk⟩
  cases k
  exact isFramingNumber_tube

/-- The quadratic form of a diagonal matrix is the weighted sum of squares of its diagonal.

See more: Detcherry–Kalfagianni–Yang, Turaev-Viro invariants, colored Jones polynomials and volume,
Definition 2.1 (pdf p. 6).
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
theorem toQuadraticForm'_diagonal {n : Type*} [Fintype n] [DecidableEq n] (v : n → ℚ) :
    (Matrix.diagonal v).toQuadraticForm' = QuadraticMap.weightedSumSquares ℚ v := by
  ext x
  simp only [Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
    Matrix.toLinearMap₂'_apply', dotProduct, Matrix.mulVec_diagonal,
    QuadraticMap.weightedSumSquares_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The zero matrix has signature `0`.

See more: Detcherry–Kalfagianni–Yang, Turaev-Viro invariants, colored Jones polynomials and volume,
Definition 2.1 (pdf p. 6).
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
theorem signature_zero {n : Type*} [Fintype n] [DecidableEq n] :
    (0 : Matrix n n ℤ).intSignature = 0 := by
  have h : (0 : Matrix n n ℤ).map (Int.cast : ℤ → ℚ) = Matrix.diagonal fun _ => 0 := by
    ext i j
    simp [Matrix.diagonal_apply]
  rw [Matrix.intSignature, h, toQuadraticForm'_diagonal, QuadraticForm.sigPos_weightedSumSquares,
    QuadraticForm.sigNeg_weightedSumSquares]
  simp

/-- The extension read from the closed ribbon: its surgery annulus has a linking matrix of
signature `0` (the zero-framed unknot, whose surgery is `S² × S¹`, with the extension `0`).
See more: Walker, On Witten's 3-manifold invariants (1991), §8, unnumbered (printed p. 78;
pdf p. 79), where the extension is read from the signature of the linking matrix.
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
theorem unknotRibbon_signature {Lab : Type w} (a : Lab) :
    ∃ Λ, (unknotRibbon a).IsLinkingMatrix Finset.univ Λ ∧ Λ.intSignature = 0 :=
  ⟨0, isLinkingMatrix_unknotRibbon a, signature_zero⟩

end PresentationCheck
