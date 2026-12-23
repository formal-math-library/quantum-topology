/-
The cylinder over the sphere onto a ball followed by a handle.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Basic
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.WordSphere
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Theory.BallPairing

/-!
# A ball followed by a handle

A ball glued below a handle of a standard sphere is the image of the cylinder over the sphere at
the heights from `-1` to `1`: below `0` the height is the radius, above it the map of the handle.
The map is injective except that the bottom goes to the centre and the paired points of the top
discs are identified.

## Main definitions

* `BordismPresentation.ModularFunctor.wordPoint`: a point of the round sphere in the Riemann
  sphere of the holes.
* `BordismPresentation.ModularFunctor.halfMap`: the map of the cylinder.
* `BordismPresentation.ModularFunctor.halfChart`: the slab of the ball continued into the handle.
* `BordismPresentation.ModularFunctor.trackPlace`: the place in the slab of disc coordinates.

## Main results

* `BordismPresentation.ModularFunctor.continuousOn_halfMap`, `surjOn_halfMap`.
* `BordismPresentation.ModularFunctor.halfMap_eq_iff`.
-/

open scoped Manifold ContDiff Topology
open BordismB BordismB.ParametrizedSurface RibbonGraphB Metric Set
open DGGPR (sqRadius)
open DGGPR.Spanning (spacePoint)

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- The point of the Riemann sphere of the holes at a point of the round sphere. -/
def wordPoint (y : (ClosedOrientedManifold.sphere 2).carrier) : OnePoint ℂ :=
  (wordPlacement 3).planeHomeo.onePointCongr.symm (sphereModel.symm y)

theorem continuous_wordPoint : Continuous wordPoint :=
  (wordPlacement 3).planeHomeo.onePointCongr.symm.continuous.comp sphereModel.symm.continuous

theorem wordPoint_spherePoint (z : ℂ) :
    wordPoint (spherePoint z) = ((wordPlacement 3).planeHomeo.symm z : ℂ) := by
  rw [wordPoint, ← sphereModel_coe, Homeomorph.symm_apply_apply]
  rfl

theorem wordPoint_homeo {S : ParametrizedSurface} (P : StandardSphere S 3)
    (x : S.surface.carrier) : wordPoint ((wordModel P).homeo x) = P.model.symm x := by
  show (wordPlacement 3).planeHomeo.onePointCongr.symm (sphereModel.symm (sphereModel
    ((wordPlacement 3).planeHomeo.onePointCongr (P.model.symm x)))) = _
  rw [Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply]

/-- In the Riemann sphere of the holes the disc of the circle `k` has the radius `1/2` about
`2 k`. -/
theorem wordPoint_disc {S : ParametrizedSurface} (P : StandardSphere S 3) (k : Fin 3) {w : ℂ}
    (hw : ‖w‖ ≤ 1) :
    wordPoint ((wordModel P).disc (P.order k) w) = ((2 * (k : ℕ) + w / 2 : ℂ) : OnePoint ℂ) := by
  rw [SmoothModel.disc, Function.comp_apply, wordPoint_homeo, P.disc_eq k w
    (mem_closedBall_zero_iff.2 hw), P.model.symm_apply_apply]

variable (M : CGP.UnitBall.Model) {A Z : Type}

/-- The cylinder over the sphere from the height `-1` to `1` onto a ball and a handle: below `0`
the radius grows with the height, above it the map `q` is used. -/
def halfMap (jb : M.W.carrier → Z) (jh : A → Z)
    (q : (ClosedOrientedManifold.sphere 2).carrier × ℝ → A)
    (p : (ClosedOrientedManifold.sphere 2).carrier × ℝ) : Z :=
  if p.2 ≤ 0 then jb (M.σ ((1 + p.2) • spacePoint p.1)) else jh (q p)

/-- The slab of the ball continued into the handle: the height `1` is the seam. -/
def halfChart (jb : M.W.carrier → Z) (jh : A → Z)
    (q : (ClosedOrientedManifold.sphere 2).carrier × ℝ → A) (p : ℝ × ℝ × ℝ) : Z :=
  halfMap M jb jh q (spherePoint (faceCoord (p.1, p.2.1)), p.2.2 - 1)

/-- The place in the slab over the face of the coordinates `(w, t)` about the hole `k`. -/
def trackPlace (k : ℕ) (p : ℂ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 - p.1.im,
    (wordPlacement 3).pos k + (wordPlacement 3).slope k / 2 * p.1.re + 1 / 2, p.2)

theorem faceCoord_trackPlace (k : Fin 3) (p : ℂ × ℝ) :
    faceCoord ((trackPlace k p).1, (trackPlace k p).2.1) = (wordPlacement 3).discMap k.2 p.1 := by
  rw [Placement.discMap_apply]
  apply Complex.ext <;> simp [trackPlace, faceCoord]

variable {M}

theorem ι_σ_smul_spacePoint {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (y : (ClosedOrientedManifold.sphere 2).carrier) :
    M.ι (M.σ (s • spacePoint y)) = s • spacePoint y :=
  M.ι_σ ((sqRadius_smul_spacePoint s y).trans_le (pow_le_one₀ hs.1 hs.2))

/-- Two points on rays of the ball agree only at the centre or when they are equal. -/
theorem σ_smul_spacePoint_eq_iff {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1)
    {y y' : (ClosedOrientedManifold.sphere 2).carrier} :
    M.σ (s • spacePoint y) = M.σ (s' • spacePoint y') ↔
      s = s' ∧ y = y' ∨ s = 0 ∧ s' = 0 := by
  refine ⟨fun h => ?_, ?_⟩
  · have e := congrArg M.ι h
    rw [ι_σ_smul_spacePoint hs, ι_σ_smul_spacePoint hs'] at e
    have e2 := congrArg sqRadius e
    rw [sqRadius_smul_spacePoint, sqRadius_smul_spacePoint,
      pow_left_inj₀ hs.1 hs'.1 two_ne_zero] at e2
    subst e2
    rcases eq_or_ne s 0 with h0 | h0
    · exact Or.inr ⟨h0, h0⟩
    · have he := smul_right_injective (ℝ × ℝ × ℝ) h0 e
      refine Or.inl ⟨rfl, Subtype.ext (WithLp.ofLp_injective _ (funext fun i => ?_))⟩
      simp only [spacePoint, Prod.mk.injEq] at he
      fin_cases i
      exacts [he.1, he.2.1, he.2.2]
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp

/-- On the outer sphere of the ball the ray ends at the end of the bordism. -/
theorem σ_spacePoint (y : (ClosedOrientedManifold.sphere 2).carrier) :
    M.σ ((1 : ℝ) • spacePoint y) = M.W.outEnd y := by
  rw [one_smul, show spacePoint y = M.ι (M.W.outEnd y) by rw [M.ι_outEnd]; rfl, M.σ_ι]

/-- Every point of the ball is on a ray. -/
theorem exists_σ_smul_spacePoint (w : M.W.carrier) :
    ∃ s ∈ Icc (0 : ℝ) 1, ∃ y, M.σ (s • spacePoint y) = w := by
  obtain ⟨-, -, hrange, -⟩ := M.isSpaceModel
  have hw : (M.ι w).1 ^ 2 + (M.ι w).2.1 ^ 2 + (M.ι w).2.2 ^ 2 ≤ 1 :=
    (hrange ▸ mem_range_self w :
      M.ι w ∈ {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 1})
  set x : EuclideanSpace ℝ (Fin 3) := !₂[(M.ι w).1, (M.ι w).2.1, (M.ι w).2.2]
  have hx : ‖x‖ ^ 2 = (M.ι w).1 ^ 2 + (M.ι w).2.1 ^ 2 + (M.ι w).2.2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [x]
  obtain ⟨y, hy⟩ : ∃ y : (ClosedOrientedManifold.sphere 2).carrier, ‖x‖ • y.1 = x := by
    rcases eq_or_ne x 0 with h | h
    · exact ⟨spherePole, by simp [h]⟩
    · exact ⟨⟨‖x‖⁻¹ • x, by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]⟩,
        smul_inv_smul₀ (norm_ne_zero_iff.2 h) x⟩
  refine ⟨‖x‖, ⟨norm_nonneg _, by nlinarith [norm_nonneg x]⟩, y, ?_⟩
  have hι : ‖x‖ • spacePoint y = M.ι w := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simpa [spacePoint, x] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hy
    · simpa [spacePoint, x] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hy
    · simpa [spacePoint, x] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hy
  rw [hι, M.σ_ι]

/-- Over the coordinates about a hole the chart is the map on its disc. -/
theorem halfChart_trackPlace {S : ParametrizedSurface} (P : StandardSphere S 3) (k : Fin 3)
    (jb : M.W.carrier → Z) (jh : A → Z)
    (q : (ClosedOrientedManifold.sphere 2).carrier × ℝ → A) {w : ℂ} (hw : ‖w‖ ≤ 1) (t : ℝ) :
    halfChart M jb jh q (trackPlace k (w, t)) =
      halfMap M jb jh q ((wordModel P).disc (P.order k) w, t - 1) := by
  show halfMap M jb jh q (spherePoint
    (faceCoord ((trackPlace k (w, t)).1, (trackPlace k (w, t)).2.1)), t - 1) = _
  rw [faceCoord_trackPlace, ← Placement.model_disc _ P k hw]

section Gluing

variable {S T : ParametrizedSurface} {a b : S.index} {P : StandardSphere S 3}
  {G : Gluing S a b T} {Y : SmoothModel T} {B : BordismB (wordModel P).surface Y.surface}
  {X : BordismB (ClosedOrientedManifold.empty 2) Y.surface} {jb : M.W.carrier → X.carrier}
  {jh : B.carrier → X.carrier} {q : (wordModel P).surface.carrier × ℝ → B.carrier}

theorem halfMap_of_nonneg (hq : IsHandleMap G (wordModel P) Y B q (1 / 4))
    (hg : BordismB.IsGluing M.W B X jb jh) (y : (ClosedOrientedManifold.sphere 2).carrier)
    {t : ℝ} (ht : 0 ≤ t) : halfMap M jb jh q (y, t) = jh (q (y, t)) := by
  rcases ht.eq_or_lt with rfl | h
  · refine (if_pos le_rfl).trans ?_
    show jb (M.σ ((1 + (0 : ℝ)) • spacePoint y)) = _
    rw [add_zero, σ_spacePoint]
    exact (hg.eq_iff _ _).2 ⟨y, rfl, hq.bottom y⟩
  · exact if_neg (not_le.2 h)

theorem halfMap_of_nonpos (y : (ClosedOrientedManifold.sphere 2).carrier) {t : ℝ} (ht : t ≤ 0) :
    halfMap M jb jh q (y, t) = jb (M.σ ((1 + t) • spacePoint y)) :=
  if_pos ht

/-- The map is continuous. -/
theorem continuousOn_halfMap (hq : IsHandleMap G (wordModel P) Y B q (1 / 4))
    (hg : BordismB.IsGluing M.W B X jb jh) :
    ContinuousOn (halfMap M jb jh q) (univ ×ˢ Icc (-1 : ℝ) 1) := by
  have e : (univ : Set (ClosedOrientedManifold.sphere 2).carrier) ×ˢ Icc (-1 : ℝ) 1 =
      univ ×ˢ Icc (-1) 0 ∪ univ ×ˢ Icc 0 1 := by
    rw [← prod_union, Icc_union_Icc_eq_Icc (by norm_num) zero_le_one]
  rw [e]
  refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_univ.prod isClosed_Icc)
    (isClosed_univ.prod isClosed_Icc)
  · refine ContinuousOn.congr ?_ fun p hp => halfMap_of_nonpos p.1 hp.2.2
    refine hg.continuous_left.comp_continuousOn ?_
    have hc : Continuous fun p : (ClosedOrientedManifold.sphere 2).carrier × ℝ =>
        (1 + p.2) • spacePoint p.1 := by
      unfold spacePoint
      fun_prop
    rw [continuousOn_iff_continuous_domRestrict]
    refine M.isSpaceModel.1.continuous.isClosedEmbedding M.isSpaceModel.2.1 |>.isInducing
      |>.continuous_iff.2 ((hc.comp continuous_subtype_val).congr fun p => ?_)
    exact (ι_σ_smul_spacePoint ⟨by linarith [p.2.2.1], by linarith [p.2.2.2]⟩ p.1.1).symm
  · exact (hg.continuous_right.comp_continuousOn hq.continuousOn).congr fun p hp =>
      halfMap_of_nonneg hq hg p.1 hp.2.1

/-- The map is onto. -/
theorem surjOn_halfMap (hq : IsHandleMap G (wordModel P) Y B q (1 / 4))
    (hg : BordismB.IsGluing M.W B X jb jh) :
    SurjOn (halfMap M jb jh q) (univ ×ˢ Icc (-1 : ℝ) 1) univ := by
  intro z _
  rcases (hg.range_union.ge (mem_univ z) : z ∈ range jb ∪ range jh) with ⟨w, rfl⟩ | ⟨w, rfl⟩
  · obtain ⟨s, hs, y, rfl⟩ := exists_σ_smul_spacePoint w
    refine ⟨(y, s - 1), ⟨trivial, by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
    rw [halfMap_of_nonpos y (by linarith [hs.2]), add_sub_cancel]
  · obtain ⟨⟨y, t⟩, ⟨-, ht⟩, rfl⟩ := hq.surjOn (mem_univ w)
    exact ⟨(y, t), ⟨trivial, by linarith [ht.1], ht.2⟩, halfMap_of_nonneg hq hg y ht.1⟩

/-- It collapses the bottom and identifies the paired points of the top. -/
theorem halfMap_eq_iff (hq : IsHandleMap G (wordModel P) Y B q (1 / 4))
    (hg : BordismB.IsGluing M.W B X jb jh) {y y' : (ClosedOrientedManifold.sphere 2).carrier}
    {t t' : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) (ht' : t' ∈ Icc (-1 : ℝ) 1) :
    halfMap M jb jh q (y, t) = halfMap M jb jh q (y', t') ↔
      y = y' ∧ t = t' ∨ t = -1 ∧ t' = -1 ∨
        t = 1 ∧ t' = 1 ∧ (CapPair (wordModel P) a b y y' ∨ CapPair (wordModel P) a b y' y) := by
  have hb : ∀ (y : (ClosedOrientedManifold.sphere 2).carrier) {t : ℝ}, t ∈ Icc (-1 : ℝ) 0 →
      ∀ (y' : (ClosedOrientedManifold.sphere 2).carrier) {t' : ℝ}, t' ∈ Ioc (0 : ℝ) 1 →
        halfMap M jb jh q (y, t) ≠ halfMap M jb jh q (y', t') := by
    intro y t ht y' t' ht' h
    rw [halfMap_of_nonpos y ht.2, halfMap_of_nonneg hq hg y' ht'.1.le] at h
    obtain ⟨z, -, hz⟩ := (hg.eq_iff _ _).1 h
    rcases (hq.eq_iff (y', t') ⟨trivial, Ioc_subset_Icc_self ht'⟩ (z, 0)
      ⟨trivial, le_rfl, zero_le_one⟩).1 (hz.trans (hq.bottom z).symm) with e | ⟨-, e, -⟩
    · exact ht'.1.ne' (congrArg Prod.snd e)
    · exact zero_ne_one e
  by_cases h : t ≤ 0 <;> by_cases h' : t' ≤ 0
  · rw [halfMap_of_nonpos y h, halfMap_of_nonpos y' h', hg.injective_left.eq_iff,
      σ_smul_spacePoint_eq_iff ⟨by linarith [ht.1], by linarith⟩ ⟨by linarith [ht'.1], by linarith⟩]
    constructor
    · rintro (⟨e, e'⟩ | ⟨e, e'⟩)
      · exact Or.inl ⟨e', by linarith⟩
      · exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
    · rintro (⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, -⟩)
      · exact Or.inl ⟨by linarith, e⟩
      · exact Or.inr ⟨by linarith, by linarith⟩
      · linarith
  · refine iff_of_false (hb y ⟨ht.1, h⟩ y' ⟨not_le.1 h', ht'.2⟩) ?_
    rintro (⟨-, e⟩ | ⟨-, e⟩ | ⟨e, -⟩) <;> linarith
  · refine iff_of_false (fun e => hb y' ⟨ht'.1, h'⟩ y ⟨not_le.1 h, ht.2⟩ e.symm) ?_
    rintro (⟨-, e⟩ | ⟨e, -⟩ | ⟨-, e, -⟩) <;> linarith
  · rw [halfMap_of_nonneg hq hg y (not_le.1 h).le, halfMap_of_nonneg hq hg y' (not_le.1 h').le,
      hg.injective_right.eq_iff, hq.eq_iff _ ⟨trivial, (not_le.1 h).le, ht.2⟩ _
        ⟨trivial, (not_le.1 h').le, ht'.2⟩, Prod.ext_iff]
    exact or_congr_right ⟨Or.inr, fun e => e.resolve_left fun e' => h (by linarith [e'.1])⟩

end Gluing

end BordismPresentation.ModularFunctor

end
