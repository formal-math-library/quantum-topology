import Canon.Other.Proofs.Lemmas.Skein.Bigon.PairTangle
import Canon.Other.Proofs.Lemmas.Skein.HalfPlaneArch
import Canon.Other.Proofs.Lemmas.Skein.Reduced.CornerArc
import Canon.Other.Proofs.Lemmas.Skein.TangleResolution.VerticalPoint

/-!
# Tangles about a corner from curves in strip coordinates

The map `(x, y) ↦ (e^y sin πx, e^y cos πx)` takes the strip to the half plane without its origin,
the edge `x = 0` to the part of the edge with positive second coordinate and `x = 1` to the other
part. Composed with a corner chart it turns curves in strip coordinates into vertically framed
tangles about the marked point. All ends must differ in height, as the two parts of the edge may
belong to one boundary edge of the surface.

## Main definitions

* `Canon.Skein.IsWedgeTangle`
* `Canon.Skein.IsCornerChart.wedgeStated`

## Main results

* `Canon.Skein.IsCornerChart.isIsotopic_wedgeStated`
-/

noncomputable section

open Set Real
open scoped Manifold ContDiff

namespace Canon.Skein

open Bigon (StripCurve IsStripTangle coordSet endSet)

/-- The first coordinate of the point with strip coordinates `(x, y)` about the origin. -/
def wedgeX (x y : ℝ) : ℝ := exp y * sin (π * x)

/-- The second coordinate of the point with strip coordinates `(x, y)` about the origin. -/
def wedgeY (x y : ℝ) : ℝ := exp y * cos (π * x)

lemma wedgeX_nonneg {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (y : ℝ) : 0 ≤ wedgeX x y :=
  mul_nonneg (exp_pos y).le (sin_nonneg_of_nonneg_of_le_pi (mul_nonneg pi_pos.le hx.1)
    (mul_le_of_le_one_right pi_pos.le hx.2))

lemma wedgeX_pos {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (y : ℝ) : 0 < wedgeX x y :=
  mul_pos (exp_pos y) (sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hx.1)
    (mul_lt_of_lt_one_right pi_pos hx.2))

lemma wedgeX_of_edge {x : ℝ} (hx : x = 0 ∨ x = 1) (y : ℝ) : wedgeX x y = 0 := by
  rcases hx with rfl | rfl <;> simp [wedgeX]

lemma sq_wedge (x y : ℝ) : wedgeX x y ^ 2 + wedgeY x y ^ 2 = exp y ^ 2 := by
  simp only [wedgeX, wedgeY, mul_pow, ← mul_add, sin_sq_add_cos_sq, mul_one]

lemma wedge_inj {x x' y y' : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hx' : x' ∈ Icc (0 : ℝ) 1)
    (h₁ : wedgeX x y = wedgeX x' y') (h₂ : wedgeY x y = wedgeY x' y') : x = x' ∧ y = y' := by
  have he : exp y = exp y' := by
    have h := sq_wedge x y
    rw [h₁, h₂, sq_wedge] at h
    exact ((sq_eq_sq₀ (exp_pos y').le (exp_pos y).le).1 h).symm
  have hy := exp_injective he
  subst hy
  refine ⟨mul_left_cancel₀ pi_ne_zero (injOn_cos ⟨mul_nonneg pi_pos.le hx.1,
    mul_le_of_le_one_right pi_pos.le hx.2⟩ ⟨mul_nonneg pi_pos.le hx'.1,
    mul_le_of_le_one_right pi_pos.le hx'.2⟩ (mul_left_cancel₀ (exp_pos y).ne' h₂)), rfl⟩

lemma hasDerivAt_wedge {x y : ℝ → ℝ} {x' y' t : ℝ} (hx : HasDerivAt x x' t)
    (hy : HasDerivAt y y' t) :
    HasDerivAt (fun s => wedgeX (x s) (y s))
        (exp (y t) * (sin (π * x t) * y' + cos (π * x t) * (π * x'))) t ∧
      HasDerivAt (fun s => wedgeY (x s) (y s))
        (exp (y t) * (cos (π * x t) * y' - sin (π * x t) * (π * x'))) t := by
  constructor
  · exact (hy.exp.mul (hx.const_mul π).sin).congr_deriv (by ring)
  · exact (hy.exp.mul (hx.const_mul π).cos).congr_deriv (by ring)

/-- Curves in strip coordinates that make a tangle without loops and whose ends all differ in
height. -/
structure IsWedgeTangle {m : ℕ} (arc : Fin m → StripCurve) : Prop where
  isStripTangle : IsStripTangle (fun i : Fin 0 => i.elim0) arc
  heights_ne : ∀ p q : Fin m × Bool, p ≠ q →
    (arc p.1).z (endTime p.2) ≠ (arc q.1).z (endTime q.2)

/-- The framed curve in the half plane with the given strip coordinates about the origin. -/
def wedgeBand (c : StripCurve) (r t : ℝ) : FramedPoint (EuclideanHalfSpace 2) :=
  verticalPoint (wedgeX (c.x t) (c.y t)) (wedgeY (c.x t) (c.y t)) (c.z t) r

lemma contDiff_wedge {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {x y : P → ℝ}
    (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y) :
    ContDiff ℝ ∞ (fun t => wedgeX (x t) (y t)) ∧ ContDiff ℝ ∞ (fun t => wedgeY (x t) (y t)) :=
  ⟨(contDiff_exp.comp hy).mul (contDiff_sin.comp (contDiff_const.mul hx)),
    (contDiff_exp.comp hy).mul (contDiff_cos.comp (contDiff_const.mul hx))⟩

lemma IsWedgeTangle.isTangleBand {m : ℕ} {arc : Fin m → StripCurve} (h : IsWedgeTangle arc)
    {r : ℝ} (hr : 0 < r) :
    IsTangleBand (fun i : Fin 0 => i.elim0) (fun i t => wedgeBand (arc i) r t) := by
  have ha := h.isStripTangle.arcs
  have hs : ∀ i, ContDiff ℝ ∞ (fun t => wedgeX ((arc i).x t) ((arc i).y t)) ∧
      ContDiff ℝ ∞ (fun t => wedgeY ((arc i).x t) ((arc i).y t)) := fun i =>
    contDiff_wedge (ha i).smooth.1 (ha i).smooth.2.1
  have h0 : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ wedgeX ((arc i).x t) ((arc i).y t) := fun i t ht =>
    wedgeX_nonneg ((ha i).x_mem ht) _
  have hd := fun i t => hasDerivAt_wedge ((ha i).smooth.1.differentiable (by simp) t).hasDerivAt
    ((ha i).smooth.2.1.differentiable (by simp) t).hasDerivAt
  have vel : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      arcVelocity (fun u => (wedgeBand (arc i) r u).proj) t =
        (!₂[deriv (fun s => wedgeX ((arc i).x s) ((arc i).y s)) t,
            deriv (fun s => wedgeY ((arc i).x s) ((arc i).y s)) t], deriv (arc i).z t) :=
    fun i t ht => arcVelocity_halfPlane ht (h0 i) ((hs i).1.differentiable (by simp) t).hasDerivAt
      ((hs i).2.differentiable (by simp) t).hasDerivAt
      ((ha i).smooth.2.2.differentiable (by simp) t).hasDerivAt r
  have hproj : ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      (wedgeBand (arc i) r s).proj = (wedgeBand (arc j) r t).proj →
        (arc i).coord s = (arc j).coord t := fun i j s hs t ht e => by
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    obtain ⟨f₁, f₂⟩ := halfPlanePoint_inj (by simpa using h0 i s hs) (by simpa using h0 j t ht) e₁
    obtain ⟨g₁, g₂⟩ := wedge_inj ((ha i).x_mem hs) ((ha j).x_mem ht) (by simpa using f₁)
      (by simpa using f₂)
    exact Prod.ext g₁ (Prod.ext g₂ e₂)
  refine ⟨⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩,
    fun i => contMDiffOn_verticalPoint r (hs i).1.contDiffOn (hs i).2.contDiffOn
      (ha i).smooth.2.2.contDiffOn (h0 i),
    fun i j s hs' t ht e => ?_, fun i => i.elim0, fun i => i.elim0,
    fun i t ht => (ha i).height t ht, fun i => i.elim0, fun i t ht => ?_, fun i b => ?_,
    fun i b => ?_, fun i t ht => ?_, fun i b => ⟨r, hr, rfl⟩,
    fun p q hpq _ => h.heights_ne p q hpq⟩
  · have e' := hproj i j s hs' t ht e
    obtain rfl : i = j := by_contra fun hne =>
      (h.isStripTangle.arcs_disjoint i j hne).coord_ne s hs' t ht e'
    exact ⟨rfl, (ha i).injective s hs' t ht e'⟩
  · refine (isInteriorPoint_halfPlane _).2 ?_
    show 0 < (planeCoords _ _).1 0
    rw [planeCoords_zero (h0 i t (Ioo_subset_Icc_self ht))]
    exact wedgeX_pos ((ha i).interior t ht) _
  · refine (isBoundaryPoint_halfPlane _).2 ?_
    show (planeCoords _ _).1 0 = 0
    rw [planeCoords_zero (h0 i _ (endTime_mem b))]
    exact wedgeX_of_edge ((ha i).ends b) _
  · rw [vel i _ (endTime_mem b), (hd i _).1.deriv]
    have := (ha i).transverse b
    rcases (ha i).ends b with e | e <;> simp [e, pi_ne_zero, this]
  · rw [vel i t ht]
    refine linearIndependent_vertical (fun e => ?_) hr.ne'
    have e₀ := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) e
    have e₁ := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) e
    simp [(hd i t).1.deriv, (hd i t).2.deriv, (exp_pos ((arc i).y t)).ne'] at e₀ e₁
    set S := sin (π * (arc i).x t)
    set C := cos (π * (arc i).x t)
    have hu : S ^ 2 + C ^ 2 = 1 := sin_sq_add_cos_sq _
    have hy : deriv (arc i).y t = 0 := by
      linear_combination S * e₀ + C * e₁ - deriv (arc i).y t * hu
    have hx : π * deriv (arc i).x t = 0 := by
      linear_combination C * e₀ - S * e₁ - π * deriv (arc i).x t * hu
    rcases (ha i).regular t ht with h' | h'
    exacts [h' ((mul_eq_zero.1 hx).resolve_left pi_ne_zero), h' hy]

namespace IsCornerChart

variable {S : MarkedSurface} {p : S.carrier} {ψ : EuclideanHalfSpace 2 → S.carrier}
  (hψ : IsCornerChart S p ψ)

include hψ in
lemma ne_marked_of_ne_zero {a b : ℝ} (ha : 0 ≤ a) (h : a ≠ 0 ∨ b ≠ 0) :
    ψ (planeCoords a b) ∈ S.punctured := by
  intro hm
  have e := hψ.chart.1.injective ((hψ.isolated _ hm).trans hψ.origin.symm)
  have e' := congrArg Subtype.val e
  have e₀ := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) e'
  have e₁ := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) e'
  simp [planeCoords_zero ha, planeCoords_one ha, halfPlanePoint] at e₀ e₁
  rcases h with h | h <;> contradiction

include hψ in
lemma wedge_mem_punctured {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (y : ℝ) :
    ψ (planeCoords (wedgeX x y) (wedgeY x y)) ∈ S.punctured := by
  refine hψ.ne_marked_of_ne_zero (wedgeX_nonneg hx y) ?_
  by_contra hn
  push Not at hn
  have := sq_wedge x y
  rw [hn.1, hn.2] at this
  nlinarith [exp_pos y]

/-- The point about the marked point with strip coordinates `(x, y)`; `x` is first brought into
the unit interval. -/
def wedgePoint (x y : ℝ) : S.punctured :=
  ⟨ψ (planeCoords (wedgeX (projIcc 0 1 zero_le_one x) y) (wedgeY (projIcc 0 1 zero_le_one x) y)),
    hψ.wedge_mem_punctured (projIcc 0 1 zero_le_one x).2 y⟩

lemma val_wedgePoint {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (y : ℝ) :
    (hψ.wedgePoint x y : S.carrier) = ψ (planeCoords (wedgeX x y) (wedgeY x y)) := by
  simp [wedgePoint, projIcc_of_mem _ hx]

lemma wedgePoint_inj {x x' y y' : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hx' : x' ∈ Icc (0 : ℝ) 1)
    (h : hψ.wedgePoint x y = hψ.wedgePoint x' y') : x = x' ∧ y = y' := by
  have e := hψ.chart.1.injective
    ((hψ.val_wedgePoint hx y).symm.trans
        ((congrArg Subtype.val h).trans (hψ.val_wedgePoint hx' y')))
  obtain ⟨e₁, e₂⟩ := planeCoords_inj (wedgeX_nonneg hx y) (wedgeX_nonneg hx' y') e
  exact wedge_inj hx hx' e₁ e₂

lemma contMDiffOn_wedgePoint {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {x y : P → ℝ}
    {s : Set P} (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y)
    (h : ∀ t ∈ s, x t ∈ Icc (0 : ℝ) 1) :
    ContMDiffOn 𝓘(ℝ, P) (𝓡∂ 2) ∞ (fun t => hψ.wedgePoint (x t) (y t)) s := by
  have hv : ContMDiffOn 𝓘(ℝ, P) (𝓡∂ 2) ∞
      (fun t => (hψ.wedgePoint (x t) (y t) : S.carrier)) s := by
    obtain ⟨h₁, h₂⟩ := contDiff_wedge hx hy
    exact (hψ.chart.2.1.comp_contMDiffOn (contMDiffOn_planeCoords h₁.contDiffOn h₂.contDiffOn
      fun t ht => wedgeX_nonneg (h t ht) _)).congr fun t ht => hψ.val_wedgePoint (h t ht) _
  exact fun t ht => (ContMDiffWithinAt.subtypeVal_comp_iff S.punctured _ s t).1 (hv t ht)

/-- The framed point over the wedge with the given coordinates and length of the vector. -/
def wedgeFrame (q : ℝ × ℝ × ℝ) (r : ℝ) : FramedPoint S.punctured :=
  vertPoint (hψ.wedgePoint q.1 q.2.1) q.2.2 r

include hψ in
lemma insertPoint_verticalPoint (a b z r : ℝ) :
    insertPoint ψ (1 / 2) (1 / 2) (verticalPoint a b z r) = vertPoint (ψ (planeCoords a b)) z r :=
  framedPoint_ext
    (Prod.ext rfl (show 2 * (1 / 2) * z + (1 / 2 - 1 / 2) = z by ring))
    ((hψ.isFreeColumn.vector_insertPoint _).trans
      (Prod.ext (map_zero _) (show 2 * (1 / 2) * r = r by ring)))

variable {m : ℕ} {arc : Fin m → StripCurve}

lemma isTangleBand_wedge (h : IsWedgeTangle arc) {r : ℝ} (hr : 0 < r) :
    IsTangleBand (fun i : Fin 0 => i.elim0)
      fun i t => hψ.wedgeFrame ((arc i).coord t) r := by
  refine IsTangleBand.of_opensThickening S.punctured ?_
  have hb := hψ.isFreeColumn.isTangleBand_insertPoint (h.isTangleBand hr)
  have e : ∀ x : S.punctured, ∀ z c : ℝ,
      tangentMap thickeningModel thickeningModel (opensThickening S.punctured) (vertPoint x z c) =
        vertPoint (x : S.carrier) z c := fun x z c =>
    tangentMap_restrictOpens S.punctured (vertPoint (x : S.carrier) z c) x.2
  refine IsTangleBand.congr_arc ?_ (fun i t ht => ?_)
    (a := fun i t => insertPoint ψ (1 / 2) (1 / 2) (wedgeBand (arc i) r t))
  · refine Eq.mp ?_ hb
    congr 1
    exact funext fun i => i.elim0
  · rw [wedgeFrame, e, wedgeBand, hψ.insertPoint_verticalPoint]
    simp only [StripCurve.coord, hψ.val_wedgePoint ((h.isStripTangle.arcs i).x_mem ht)]

/-- The stated tangle about the marked point with the given strip coordinates, sign `ν i` at time
`0` and `μ i` at time `1` of arc `i`. -/
@[reducible] def wedgeStated (h : IsWedgeTangle arc) {r : ℝ} (hr : 0 < r) (ν μ : Fin m → ℤˣ) :
    StatedTangle S.punctured :=
  ⟨⟨0, m, _, _, hψ.isTangleBand_wedge h hr⟩, fun p => cond p.2 (μ p.1) (ν p.1)⟩

lemma support_wedgeStated (h : IsWedgeTangle arc) {r : ℝ} (hr : 0 < r) (ν μ : Fin m → ℤˣ) :
    (hψ.wedgeStated h hr ν μ).support =
      (fun q => hψ.wedgeFrame q r) '' coordSet (fun i : Fin 0 => i.elim0) arc := by
  simp only [Tangle.support, coordSet, iUnion_of_empty, empty_union, image_iUnion, image_image]

lemma statedEnds_wedgeStated (h : IsWedgeTangle arc) {r : ℝ} (hr : 0 < r) (ν μ : Fin m → ℤˣ) :
    (hψ.wedgeStated h hr ν μ).statedEnds =
      (fun e : (ℝ × ℝ × ℝ) × ℤˣ => ((hψ.wedgePoint e.1.1 e.1.2.1, e.1.2.2), e.2)) ''
        endSet arc ν μ := by
  simp only [endSet, ← range_comp]
  rfl

/-- A linear family of curves that stay tangles is an isotopy. -/
theorem isIsotopic_wedgeStated {arc' : Fin m → StripCurve} (h : IsWedgeTangle arc)
    (h' : IsWedgeTangle arc') {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') (ν μ : Fin m → ℤˣ)
    (hmix : ∀ s ∈ Ioo (0 : ℝ) 1, IsWedgeTangle fun i => StripCurve.mix s (arc i) (arc' i)) :
    (hψ.wedgeStated h hr ν μ).IsIsotopic (hψ.wedgeStated h' hr' ν μ) := by
  set σ := Real.smoothTransition with hσ
  have hS : ∀ s, IsWedgeTangle fun i => StripCurve.mix (σ s) (arc i) (arc' i) := fun s => by
    rcases (smoothTransition.nonneg s).eq_or_lt with e | h0
    · simpa [hσ, ← e] using h
    rcases (smoothTransition.le_one s).eq_or_lt with e | h1
    · simpa [hσ, e] using h'
    exact hmix _ ⟨h0, h1⟩
  have hlen : ∀ s, 0 < (1 - σ s) * r + σ s * r' := fun s => by
    rcases (smoothTransition.le_one s).eq_or_lt with e | e
    · simpa [hσ, e] using hr'
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 e) hr)
        (mul_nonneg (smoothTransition.nonneg s) hr'.le)
  have ht : ContDiff ℝ ∞ fun p : ℝ × ℝ => σ p.1 := smoothTransition.contDiff.comp contDiff_fst
  have key : ∀ {f g : ℝ → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      (1 - σ p.1) * f p.2 + σ p.1 * g p.2 := fun hf hg =>
    ((contDiff_const.sub ht).mul (hf.comp contDiff_snd)).add (ht.mul (hg.comp contDiff_snd))
  refine .rel _ _ ⟨Equiv.refl _, fun _ => false, ⟨Equiv.refl _, fun _ => false, fun i => i.elim0,
    fun i p => hψ.wedgeFrame ((StripCurve.mix (σ p.1) (arc i) (arc' i)).coord p.2)
      ((1 - σ p.1) * r + σ p.1 * r'),
    fun i => i.elim0, fun i => ?_, fun s => ?_, fun i => i.elim0, fun i t _ => ?_,
    fun i => i.elim0, fun i t _ => ?_⟩, fun i b => ?_⟩
  · exact contMDiffOn_vertPoint
      (hψ.contMDiffOn_wedgePoint (key (h.isStripTangle.arcs i).smooth.1
        (h'.isStripTangle.arcs i).smooth.1)
        (key (h.isStripTangle.arcs i).smooth.2.1 (h'.isStripTangle.arcs i).smooth.2.1)
        fun p hp => ((hS p.1).isStripTangle.arcs i).x_mem hp.2)
      (key (h.isStripTangle.arcs i).smooth.2.2
        (h'.isStripTangle.arcs i).smooth.2.2).contMDiff.contMDiffOn
      (((contDiff_const.sub ht).mul contDiff_const).add
        (ht.mul contDiff_const)).contMDiff.contMDiffOn
  · convert hψ.isTangleBand_wedge (hS s) (hlen s) using 1
  all_goals simp [hσ, smoothTransition.zero, smoothTransition.one]

end IsCornerChart

end Canon.Skein

end
