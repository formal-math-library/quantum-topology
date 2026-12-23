import Canon.Topology.Knot.FiniteType.SingularKnot
import Canon.Knot.SingularFramedKnot
import Canon.Lemmas.Knot.CircleFields
import Canon.Lemmas.Knot.SingularKnotFields

/-!
# Tests for singular knots, singular framings and singular framed knots

## Singular framings (`SingularFramingSanity`)

The curve is the unit circle of the plane `z = 0`.  The constant vertical field is a singular
framing without zeros, the vertical field `(0, 0, y)` is one with the two simple zeros
`(±1, 0, 0)`.  The tangent field is not normal, the vertical field `(0, 0, y²)` has double zeros
and the zero field vanishes everywhere: none of the three is a singular framing.  Neither is a
vertical field with a jump, which is normal and has no zero.

## Singular knots and their double points (`SingularKnotSanity`)

The maps of singular knots are the smooth maps of the circle with only double points
(`Knot.HasOnlyDoublePoints`), that is, the singular links with one component
(`Knot.MarkedSingularLink`); those with a double point are the ones that are not embeddings.  The
round circle, the figure-eight and the two curves with two double points, met in the orders `1 1 2
2` and `1 2 1 2` along the circle, are singular knots; the circle run through twice, the astroid, a
circle with a kink in its height and the constant maps are not.  A double point has exactly two
preimages with independent velocities, and there are finitely many double points.

## Singular framed knots (`SingularFramedKnotSanity`)

The figure-eight with the constant vertical field, the round circle with the field `(0, 0, y)`
and the figure-eight with the field `(0, 0, x)` are singular framed knots; the figure-eight with
the field `(0, 0, y)`, which vanishes at the double point, is not.  The notion agrees with
`Knot.SingularFramedKnot`, which describes the curve and the field by periodic functions.
-/

namespace SingularFramingSanity

open Knot.CircleField
open scoped InnerProductSpace ContDiff

/-- The zeros of a vector field along the circle. -/
def zeros (v : Circle → EuclideanSpace ℝ (Fin 3)) : Set Circle := {z | v z = 0}

/-- The constant vertical field as a singular framing of the plane circle. -/
noncomputable def upFraming : SingularFraming planeCircle :=
  ⟨up, contDiff_up, inner_up_deriv, Set.finite_empty.subset fun z hz => up_ne_zero z hz,
    fun _ h => absurd h (up_ne_zero _)⟩

/-- The vertical field `(0, 0, y)` as a singular framing of the plane circle. -/
noncomputable def tiltFraming : SingularFraming planeCircle :=
  ⟨tilt, contDiff_tilt, inner_tilt_deriv,
    (Set.toFinite {(1 : Circle), -1}).subset fun z hz => (tilt_eq_zero_iff z).mp hz,
    deriv_tilt_ne_zero⟩

/-- An ordinary framing is a singular framing: the constant vertical field along the plane
circle is one, and it has no zero. -/
theorem exists_singularFraming_up :
    ∃ F : SingularFraming planeCircle, F.toFun = up ∧ zeros F.toFun = ∅ :=
  ⟨upFraming, rfl, Set.eq_empty_of_forall_notMem fun z hz => up_ne_zero z hz⟩

/-- The vertical field `(0, 0, y)` along the plane circle is a singular framing; its zeros are
the two points `(1, 0, 0)` and `(-1, 0, 0)`. -/
theorem exists_singularFraming_tilt :
    ∃ F : SingularFraming planeCircle, F.toFun = tilt ∧ zeros F.toFun = {1, -1} :=
  ⟨tiltFraming, rfl, Set.ext fun z => tilt_eq_zero_iff z⟩

/-- The tangent field of the plane circle is not a singular framing: it is not normal to the
circle. -/
theorem not_singularFraming_tangent : ¬ ∃ F : SingularFraming planeCircle, F.toFun = tangent := by
  rintro ⟨F, hF⟩
  have h := F.normal' 0
  rw [hF, inner_tangent_deriv] at h
  exact one_ne_zero h

/-- The vertical field `(0, 0, y²)` along the plane circle is not a singular framing: its zero at
`(1, 0, 0)` is not simple. -/
theorem not_singularFraming_tiltSq : ¬ ∃ F : SingularFraming planeCircle, F.toFun = tiltSq := by
  rintro ⟨F, hF⟩
  have h := F.simple' 0
  rw [hF] at h
  exact h tiltSq_exp_zero deriv_tiltSq_zero

/-- A vertical field along the plane circle that jumps from `(0, 0, 1)` to `(0, 0, 2)` is not a
singular framing, although it is normal and has no zero: a singular framing is smooth. -/
theorem not_singularFraming_step : ¬ ∃ F : SingularFraming planeCircle, F.toFun = step := by
  rintro ⟨F, hF⟩
  have h := F.contDiff'.continuous
  rw [hF] at h
  exact not_continuous_step h

/-- A singular framing of a curve is not the zero field. -/
theorem exists_ne_zero (f : Circle → EuclideanSpace ℝ (Fin 3)) (F : SingularFraming f) :
    ∃ z, F.toFun z ≠ 0 := by
  by_contra h
  have h0 : ∀ z, F.toFun z = 0 := fun z => not_not.mp fun hz => h ⟨z, hz⟩
  refine F.simple' 0 (h0 _) ?_
  have : (fun t : ℝ => F.toFun (Circle.exp t)) = fun _ => 0 := funext fun t => h0 _
  rw [this, deriv_const]

/-- The zero field is not a singular framing of any curve. -/
theorem not_singularFraming_zero (f : Circle → EuclideanSpace ℝ (Fin 3)) :
    ¬ ∃ F : SingularFraming f, F.toFun = 0 := by
  rintro ⟨F, hF⟩
  obtain ⟨z, hz⟩ := exists_ne_zero f F
  exact hz (by rw [hF]; rfl)

/-- A singular framing vanishes at finitely many points only, and its derivative at each of them
does not vanish. -/
theorem finite_zeros_and_simple (f : Circle → EuclideanSpace ℝ (Fin 3)) (F : SingularFraming f) :
    (zeros F.toFun).Finite ∧
      ∀ t : ℝ, Circle.exp t ∈ zeros F.toFun → deriv (fun s => F.toFun (Circle.exp s)) t ≠ 0 :=
  ⟨F.finite_zeros', F.simple'⟩

/-- A nonzero multiple of a singular framing is a singular framing. -/
theorem exists_singularFraming_smul (f : Circle → EuclideanSpace ℝ (Fin 3))
    (F : SingularFraming f) (c : ℝ) (hc : c ≠ 0) :
    ∃ G : SingularFraming f, G.toFun = fun z => c • F.toFun z := by
  have hd : ∀ t : ℝ, deriv (fun s => c • F.toFun (Circle.exp s)) t =
      c • deriv (fun s => F.toFun (Circle.exp s)) t := fun t =>
    deriv_const_smul c (F.contDiff'.differentiable (by simp)).differentiableAt
  refine ⟨⟨fun z => c • F.toFun z, F.contDiff'.const_smul c, fun t => ?_, ?_, fun t ht => ?_⟩, rfl⟩
  · rw [inner_smul_left, F.normal' t, mul_zero]
  · exact F.finite_zeros'.subset fun z hz => (smul_eq_zero.mp hz).resolve_left hc
  · rw [hd t]
    exact smul_ne_zero hc (F.simple' t ((smul_eq_zero.mp ht).resolve_left hc))

end SingularFramingSanity

namespace SingularKnotSanity

open Knot.CircleField
open Manifold (circleDescent IsDoublePoint)
open scoped Manifold ContDiff

/-- A smooth map of the circle with only double points, as a singular knot (a helper for the
examples below). -/
noncomputable def ofHasOnlyDoublePoints (f : Circle → EuclideanSpace ℝ (Fin 3))
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ f) (h : Knot.HasOnlyDoublePoints f) :
    SingularKnot where
  toFun := f
  contDiff' := Knot.contDiff_comp_circleExp hf
  deriv_ne_zero' := h.deriv_comp_circleExp_ne_zero (hf.mdifferentiable (by simp))
  isDoublePoint' := fun z w hzw hfz => h.2 _ ⟨z, w, hzw, rfl, hfz.symm⟩

/-! ### Singular knots and maps of the circle with only double points -/

/-- The map of a singular knot is a smooth map of the circle, as a map of manifolds. -/
theorem contMDiff_toFun (K : SingularKnot) :
    ContMDiff (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ K.toFun :=
  Manifold.contMDiff_circle_of_contDiff_comp_exp K.contDiff'

/-- The map of a singular knot has only double points: its differential vanishes nowhere and
every point with more than one preimage is a double point. -/
theorem hasOnlyDoublePoints_toFun (K : SingularKnot) : Knot.HasOnlyDoublePoints K.toFun :=
  Knot.hasOnlyDoublePoints_of_comp_circleExp K.contDiff' K.deriv_ne_zero' K.isDoublePoint'

/-- The maps of singular knots are exactly the smooth maps of the circle to `ℝ³` with only
double points. -/
theorem exists_toFun_eq_iff (f : Circle → EuclideanSpace ℝ (Fin 3)) :
    (∃ K : SingularKnot, K.toFun = f) ↔
      ContMDiff (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ f ∧ Knot.HasOnlyDoublePoints f := by
  constructor
  · rintro ⟨K, rfl⟩
    exact ⟨contMDiff_toFun K, hasOnlyDoublePoints_toFun K⟩
  · rintro ⟨hf, h⟩
    exact ⟨ofHasOnlyDoublePoints f hf h, rfl⟩

/-- The maps of singular knots are exactly the maps of the circle that, along `t ↦ exp (i t)`,
are a singular link with one component and some number of double points. -/
theorem exists_toFun_eq_iff_singularLink (f : Circle → EuclideanSpace ℝ (Fin 3)) :
    (∃ K : SingularKnot, K.toFun = f) ↔
      ∃ (k : ℕ) (L : Knot.MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3)) 1 k), ∀ t, L 0 t = f (Circle.exp t) := by
  rw [exists_toFun_eq_iff]
  constructor
  · rintro ⟨hf, h⟩
    exact (Knot.hasOnlyDoublePoints_iff_exists_singularLink hf).1 h
  · rintro ⟨k, L, hL⟩
    have hsm : ContDiff ℝ ∞ fun t => f (Circle.exp t) := by
      have e : (fun t => f (Circle.exp t)) = L 0 := funext fun t => (hL t).symm
      rw [e]
      exact L.contDiff 0
    have hf := Manifold.contMDiff_circle_of_contDiff_comp_exp hsm
    exact ⟨hf, (Knot.hasOnlyDoublePoints_iff_exists_singularLink hf).2 ⟨k, L, hL⟩⟩

/-! ### Double points -/

/-- A point is a double point of a singular knot exactly when two different points of the circle
are sent to it. -/
theorem mem_doublePoints_iff (K : SingularKnot) (p : EuclideanSpace ℝ (Fin 3)) :
    p ∈ K.doublePoints ↔ ∃ z w, z ≠ w ∧ K.toFun z = p ∧ K.toFun w = p := by
  constructor
  · rintro ⟨z, w, hzw, hpre, -⟩
    have hz : z ∈ K.toFun ⁻¹' {p} := hpre ▸ Set.mem_insert z {w}
    have hw : w ∈ K.toFun ⁻¹' {p} := hpre ▸ Set.mem_insert_of_mem z (Set.mem_singleton w)
    exact ⟨z, w, hzw, hz, hw⟩
  · rintro ⟨z, w, hzw, rfl, hw⟩
    exact K.isDoublePoint' z w hzw hw.symm

/-- A double point of a singular knot has exactly two preimages on the circle, and the
velocities of the curve at the two are linearly independent. -/
theorem exists_pair_of_mem_doublePoints (K : SingularKnot) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ K.doublePoints) :
    ∃ s t : ℝ, Circle.exp s ≠ Circle.exp t ∧ K.toFun ⁻¹' {p} = {Circle.exp s, Circle.exp t} ∧
      LinearIndependent ℝ ![deriv (fun u => K.toFun (Circle.exp u)) s,
        deriv (fun u => K.toFun (Circle.exp u)) t] :=
  (Manifold.isDoublePoint_circle_iff ((contMDiff_toFun K).mdifferentiable (by simp)) p).1 hp

/-- A singular knot has finitely many double points. -/
theorem finite_doublePoints (K : SingularKnot) : K.doublePoints.Finite :=
  (hasOnlyDoublePoints_toFun K).finite_doublePoints (contMDiff_toFun K)

/-- A singular knot has no double point exactly when its map is injective: then it is a
knot. -/
theorem doublePoints_eq_empty_iff (K : SingularKnot) :
    K.doublePoints = ∅ ↔ Function.Injective K.toFun := by
  constructor
  · intro h z w hzw
    by_contra hne
    have hm : K.toFun z ∈ K.doublePoints := (mem_doublePoints_iff K _).2 ⟨z, w, hne, rfl, hzw.symm⟩
    rw [h] at hm
    exact hm
  · intro hinj
    refine Set.eq_empty_of_forall_notMem fun p hp => ?_
    obtain ⟨z, w, hzw, hz, hw⟩ := (mem_doublePoints_iff K p).1 hp
    exact hzw (hinj (hz.trans hw.symm))

/-- The singular knots in the sense of the source, smooth maps of the circle that are not
embeddings, with only the simplest singularities are the singular knots with at least one double
point. -/
theorem exists_nonempty_doublePoints_iff (f : Circle → EuclideanSpace ℝ (Fin 3)) :
    (∃ K : SingularKnot, K.toFun = f ∧ K.doublePoints.Nonempty) ↔
      Knot.IsSingularKnot f ∧ Knot.HasOnlyDoublePoints f := by
  constructor
  · rintro ⟨K, rfl, p, hp⟩
    obtain ⟨z, w, hzw, hz, hw⟩ := (mem_doublePoints_iff K p).1 hp
    exact ⟨⟨contMDiff_toFun K, fun hemb => hzw (hemb.1 (hz.trans hw.symm))⟩,
      hasOnlyDoublePoints_toFun K⟩
  · rintro ⟨⟨hf, hne⟩, h⟩
    have hinj : ¬ Function.Injective f := fun hi => hne ⟨hi, h.1⟩
    rw [Function.Injective] at hinj
    push Not at hinj
    obtain ⟨z, w, hfz, hzw⟩ := hinj
    exact ⟨ofHasOnlyDoublePoints f hf h, rfl, f z,
      (mem_doublePoints_iff _ _).2 ⟨z, w, hzw, rfl, hfz.symm⟩⟩

/-- The map of a singular knot fails to be a smooth embedding of the circle, as the source asks
of a singular knot, exactly when the knot has a double point. -/
theorem not_isSmoothEmbedding_iff (K : SingularKnot) :
    ¬ Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ K.toFun ↔
      K.doublePoints.Nonempty := by
  rw [Set.nonempty_iff_ne_empty, Ne, doublePoints_eq_empty_iff]
  constructor
  · intro hne hinj
    exact ((Knot.isSingularKnot_iff_not_isSmoothEmbedding K.toFun).2
      ⟨contMDiff_toFun K, hne⟩).2 ⟨hinj, (hasOnlyDoublePoints_toFun K).1⟩
  · intro hninj hemb
    exact hninj hemb.isEmbedding.injective

/-! ### Examples -/

/-- The round circle `(x, y) ↦ (x, y, 0)` is a singular knot without double points. -/
theorem exists_circle : ∃ K : SingularKnot,
    (∀ z : Circle, K.toFun z = !₂[(z : ℂ).re, (z : ℂ).im, 0]) ∧ K.doublePoints = ∅ := by
  have hsm : ContDiff ℝ ∞ fun t => planeCircle (Circle.exp t) := by
    rw [planeCircle_exp]
    exact Knot.contDiff_unknotCurve
  have hd : ∀ t, deriv (fun t => planeCircle (Circle.exp t)) t ≠ 0 := by
    rw [planeCircle_exp]
    exact Knot.deriv_unknotCurve_ne_zero
  have h := Knot.hasOnlyDoublePoints_of_comp_circleExp hsm hd
    fun z w hzw hfz => absurd (planeCircle_injective hfz) hzw
  refine ⟨ofHasOnlyDoublePoints planeCircle
    (Manifold.contMDiff_circle_of_contDiff_comp_exp hsm) h, fun z => rfl, ?_⟩
  exact (doublePoints_eq_empty_iff _).2 planeCircle_injective

/-- The plane figure-eight `t ↦ (sin t, sin t cos t, 0)` is a singular knot; its only double
point is the origin. -/
theorem exists_eight : ∃ K : SingularKnot,
    (∀ t, K.toFun (Circle.exp t) = !₂[Real.sin t, Real.sin t * Real.cos t, 0]) ∧
      K.doublePoints = {0} :=
  ⟨ofHasOnlyDoublePoints (circleDescent Knot.lemniscateCurve)
    (Manifold.contMDiff_circleDescent_of_contDiff Knot.contDiff_lemniscateCurve
      Knot.periodic_lemniscateCurve) Knot.lemniscateKnot.hasOnlyDoublePoints_circleDescent,
    fun t => Manifold.circleDescent_exp Knot.periodic_lemniscateCurve t,
    Set.ext fun p => Knot.isDoublePoint_circleDescent_lemniscateCurve_iff p⟩

/-- A singular link with one component and `k` double points gives a singular knot with exactly
`k` double points. -/
theorem exists_of_singularLink {k : ℕ}
    (L : Knot.MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 k) :
    ∃ K : SingularKnot, (∀ t, K.toFun (Circle.exp t) = L 0 t) ∧ K.doublePoints.ncard = k :=
  ⟨ofHasOnlyDoublePoints (circleDescent (L 0))
    (Manifold.contMDiff_circleDescent_of_contDiff (L.contDiff 0) (L.periodic 0))
    L.hasOnlyDoublePoints_circleDescent,
    fun t => Manifold.circleDescent_exp (L.periodic 0) t, L.ncard_isDoublePoint_circleDescent⟩

/-- The source's first example: the curve `t ↦ (sin t, cos 3t, 0)` is a singular knot with
exactly two double points, whose four preimages are met in the order `1 1 2 2` along the circle:
the parameters `π/6 < 5π/6` have the same image, the parameters `7π/6 < 11π/6` have the same
image, and the two images are different. -/
theorem exists_parallel : ∃ K : SingularKnot,
    (∀ t, K.toFun (Circle.exp t) = !₂[Real.sin t, Real.cos (3 * t), 0]) ∧
      K.doublePoints.ncard = 2 ∧
      K.toFun (Circle.exp (Real.pi / 6)) = K.toFun (Circle.exp (5 * Real.pi / 6)) ∧
      K.toFun (Circle.exp (7 * Real.pi / 6)) = K.toFun (Circle.exp (11 * Real.pi / 6)) ∧
      K.toFun (Circle.exp (Real.pi / 6)) ≠ K.toFun (Circle.exp (7 * Real.pi / 6)) := by
  obtain ⟨K, hK, hn⟩ := exists_of_singularLink Knot.BasicSingular.parallelKnot
  refine ⟨K, hK, hn, ?_⟩
  simp only [hK]
  refine ⟨Knot.BasicSingular.parallelKnot.apply_branch 0,
    Knot.BasicSingular.parallelKnot.apply_branch 1, fun h => ?_⟩
  have h1 := (Knot.BasicSingular.parallelKnot.apply_branch_eq_iff (j := 0) (j' := 1)
    (b := true) (b' := true)).1 h
  exact absurd h1 (by decide)

/-- The source's second example: the space curve
`t ↦ (sin 2t (cos t + 1), sin 2t (sin t + 1), cos 2t)` is a singular knot with exactly two
double points, whose four preimages are met in the order `1 2 1 2` along the circle: the
parameters `0 < π` have the same image, the parameters `π/2 < 3π/2` have the same image, and the
two images are different. -/
theorem exists_crossed : ∃ K : SingularKnot,
    (∀ t, K.toFun (Circle.exp t) = !₂[Real.sin (2 * t) * (Real.cos t + 1),
        Real.sin (2 * t) * (Real.sin t + 1), Real.cos (2 * t)]) ∧
      K.doublePoints.ncard = 2 ∧
      K.toFun (Circle.exp 0) = K.toFun (Circle.exp Real.pi) ∧
      K.toFun (Circle.exp (Real.pi / 2)) = K.toFun (Circle.exp (3 * Real.pi / 2)) ∧
      K.toFun (Circle.exp 0) ≠ K.toFun (Circle.exp (Real.pi / 2)) := by
  obtain ⟨K, hK, hn⟩ := exists_of_singularLink Knot.BasicSingular.crossedKnot
  refine ⟨K, hK, hn, ?_⟩
  simp only [hK]
  refine ⟨Knot.BasicSingular.crossedKnot.apply_branch 0,
    Knot.BasicSingular.crossedKnot.apply_branch 1, fun h => ?_⟩
  have h1 := (Knot.BasicSingular.crossedKnot.apply_branch_eq_iff (j := 0) (j' := 1)
    (b := true) (b' := true)).1 h
  exact absurd h1 (by decide)

/-! ### Closed curves that are not singular knots -/

/-- The circle run through twice, `t ↦ (cos 2t, sin 2t, 0)`, is not a singular knot, although
its velocity vanishes nowhere: at each of its points the two branches are tangent. -/
theorem not_exists_doubledCircle : ¬ ∃ K : SingularKnot,
    ∀ t, K.toFun (Circle.exp t) = !₂[Real.cos (2 * t), Real.sin (2 * t), 0] := by
  rintro ⟨K, hK⟩
  have h := hasOnlyDoublePoints_toFun K
  rw [Knot.eq_circleDescent_of_circleExp (γ := Knot.doubledCircleCurve) hK] at h
  obtain ⟨hli, -⟩ := ((Knot.hasOnlyDoublePoints_circleDescent_iff
    Knot.contDiff_doubledCircleCurve Knot.periodic_doubledCircleCurve).1 h).2 0 Real.pi
      Knot.doubledCircleCurve_zero_eq_pi Knot.not_exists_zero_sub_pi
  rw [Knot.deriv_doubledCircleCurve_zero_eq_pi, LinearIndependent.pair_iff] at hli
  exact one_ne_zero (hli 1 (-1) (by simp)).1

/-- The astroid `t ↦ (cos³ t, sin³ t, 0)` is not a singular knot, although it is smooth and
injective: its velocity vanishes at the cusps. -/
theorem not_exists_astroid : ¬ ∃ K : SingularKnot,
    ∀ t, K.toFun (Circle.exp t) = !₂[Real.cos t ^ 3, Real.sin t ^ 3, 0] := by
  rintro ⟨K, hK⟩
  have h := hasOnlyDoublePoints_toFun K
  rw [Knot.eq_circleDescent_of_circleExp (γ := Knot.astroidCurve) hK] at h
  exact ((Knot.hasOnlyDoublePoints_circleDescent_iff Knot.contDiff_astroidCurve
    Knot.periodic_astroidCurve).1 h).1 0 Knot.deriv_astroidCurve_zero

/-- The closed curve `t ↦ (cos t, sin t, sin t |sin t|)` over the round circle is not a singular
knot, although it is injective and differentiable with nowhere vanishing velocity: it is not
smooth. -/
theorem not_exists_kink : ¬ ∃ K : SingularKnot,
    ∀ t, K.toFun (Circle.exp t) = !₂[Real.cos t, Real.sin t, Real.sin t * |Real.sin t|] := by
  rintro ⟨K, hK⟩
  have h := K.contDiff'
  rw [funext hK, ← Knot.kinkMap_exp] at h
  exact Knot.not_contDiff_kinkMap h

/-- A constant map of the circle is not a singular knot. -/
theorem not_exists_const (p : EuclideanSpace ℝ (Fin 3)) :
    ¬ ∃ K : SingularKnot, ∀ z, K.toFun z = p := by
  rintro ⟨K, hK⟩
  refine K.deriv_ne_zero' 0 ?_
  have e : (fun t : ℝ => K.toFun (Circle.exp t)) = fun _ => p := funext fun t => hK _
  rw [e, deriv_const]

end SingularKnotSanity

namespace SingularFramedKnotSanity

open Knot.CircleField SingularKnotSanity
open Manifold (circleDescent IsDoublePoint)
open scoped Manifold ContDiff

/-- The plane figure-eight as a singular knot (a helper for the examples below). -/
noncomputable def eight : SingularKnot :=
  ofHasOnlyDoublePoints (circleDescent Knot.lemniscateCurve)
    (Manifold.contMDiff_circleDescent_of_contDiff Knot.contDiff_lemniscateCurve
      Knot.periodic_lemniscateCurve) Knot.lemniscateKnot.hasOnlyDoublePoints_circleDescent

/-- The round circle as a singular knot (a helper for the examples below). -/
noncomputable def circle : SingularKnot where
  toFun := planeCircle
  contDiff' := planeCircle_exp ▸ Knot.contDiff_unknotCurve
  deriv_ne_zero' := planeCircle_exp ▸ Knot.deriv_unknotCurve_ne_zero
  isDoublePoint' := fun _ _ hzw hfz => absurd (planeCircle_injective hfz) hzw

/-! ### Examples -/

/-- The plane figure-eight `t ↦ (sin t, sin t cos t, 0)` with the constant vertical field is a
singular framed knot with one double point, the origin, and a framing without zeros. -/
theorem exists_eight_up : ∃ K : SingularFramedKnot,
    (∀ t, K.toFun (Circle.exp t) = !₂[Real.sin t, Real.sin t * Real.cos t, 0]) ∧
      (∀ z, K.frame.toFun z = !₂[0, 0, 1]) ∧ K.toSingularKnot.doublePoints = {0} ∧
      {z | K.frame.toFun z = 0} = ∅ := by
  refine ⟨⟨eight, ⟨up, contDiff_up, fun t => Knot.inner_vertical_deriv_circleDescent
    (Knot.contDiff_lemniscateCurve.differentiable (by simp)) Knot.periodic_lemniscateCurve
    Knot.lemniscateCurve_apply_two 1 t, Set.finite_empty.subset fun z hz => up_ne_zero z hz,
    fun _ h => absurd h (up_ne_zero _)⟩,
    Set.disjoint_left.2 fun p ⟨z, hz, _⟩ _ => up_ne_zero z hz, finite_doublePoints eight⟩,
    fun t => Manifold.circleDescent_exp Knot.periodic_lemniscateCurve t, fun z => rfl,
    Set.ext fun p => Knot.isDoublePoint_circleDescent_lemniscateCurve_iff p,
    Set.eq_empty_of_forall_notMem fun z hz => up_ne_zero z hz⟩

/-- The round circle with the vertical field `(0, 0, y)` is a singular framed knot without
double points whose framing has the two zeros `(1, 0, 0)` and `(-1, 0, 0)`. -/
theorem exists_circle_tilt : ∃ K : SingularFramedKnot,
    (∀ z : Circle, K.toFun z = !₂[(z : ℂ).re, (z : ℂ).im, 0]) ∧
      (∀ z : Circle, K.frame.toFun z = !₂[0, 0, (z : ℂ).im]) ∧
      K.toSingularKnot.doublePoints = ∅ ∧ {z | K.frame.toFun z = 0} = {1, -1} := by
  have hd : circle.doublePoints = ∅ := (doublePoints_eq_empty_iff circle).2 planeCircle_injective
  refine ⟨⟨circle, SingularFramingSanity.tiltFraming, ?_, finite_doublePoints circle⟩, fun z => rfl, fun z => rfl, hd,
    Set.ext fun z => tilt_eq_zero_iff z⟩
  have hd' : {p | IsDoublePoint (𝓡 1) circle.toFun p} = ∅ := hd
  rw [hd']
  exact Set.disjoint_empty _

/-- The plane figure-eight with the vertical field `(0, 0, x)` is a singular framed knot with
both kinds of singular points: one double point, the origin, and two zeros of the framing, at the
points `(0, 1)` and `(0, -1)` of the circle, which are sent to `(1, 0, 0)` and `(-1, 0, 0)`. -/
theorem exists_eight_sway : ∃ K : SingularFramedKnot,
    (∀ t, K.toFun (Circle.exp t) = !₂[Real.sin t, Real.sin t * Real.cos t, 0]) ∧
      (∀ z : Circle, K.frame.toFun z = !₂[0, 0, (z : ℂ).re]) ∧
      K.toSingularKnot.doublePoints = {0} ∧
      {z | K.frame.toFun z = 0} = {Circle.exp (Real.pi / 2), Circle.exp (-(Real.pi / 2))} := by
  refine ⟨⟨eight, ⟨sway, contDiff_sway, fun t => Knot.inner_vertical_deriv_circleDescent
    (Knot.contDiff_lemniscateCurve.differentiable (by simp)) Knot.periodic_lemniscateCurve
    Knot.lemniscateCurve_apply_two _ t, setOf_sway_eq_zero ▸ Set.toFinite _,
    deriv_sway_ne_zero⟩, ?_, finite_doublePoints eight⟩,
    fun t => Manifold.circleDescent_exp Knot.periodic_lemniscateCurve t, fun z => rfl,
    Set.ext fun p => Knot.isDoublePoint_circleDescent_lemniscateCurve_iff p, setOf_sway_eq_zero⟩
  refine Set.disjoint_left.2 ?_
  rintro p ⟨z, hz, rfl⟩ hp
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  have hc : Real.cos t = 0 := by
    have h := (sway_eq_zero_iff _).1 hz
    rwa [re_exp] at h
  have h0 : circleDescent Knot.lemniscateCurve (Circle.exp t) = 0 :=
    (Knot.isDoublePoint_circleDescent_lemniscateCurve_iff _).1 hp
  rw [Manifold.circleDescent_exp Knot.periodic_lemniscateCurve] at h0
  exact Knot.cos_ne_zero_of_sin_eq_zero ((Knot.lemniscateCurve_eq_zero_iff t).1 h0) hc

/-- A knot with a singular framing is a singular framed knot: for a singular knot without double
points every singular framing of its curve is allowed. -/
theorem exists_of_injective (K₀ : SingularKnot) (hinj : Function.Injective K₀.toFun)
    (F : SingularFraming K₀.toFun) :
    ∃ K : SingularFramedKnot, K.toFun = K₀.toFun ∧ K.frame.toFun = F.toFun := by
  have hd : {p | IsDoublePoint (𝓡 1) K₀.toFun p} = ∅ := (doublePoints_eq_empty_iff K₀).2 hinj
  exact ⟨⟨K₀, F, by rw [hd]; exact Set.disjoint_empty _, finite_doublePoints K₀⟩, rfl, rfl⟩

/-! ### A framing that vanishes at a double point -/

/-- The plane figure-eight with the vertical field `(0, 0, y)` is not a singular framed knot:
the field vanishes at the point `(1, 0)` of the circle, which is sent to the double point. -/
theorem not_exists_eight_tilt : ¬ ∃ K : SingularFramedKnot,
    (∀ t, K.toFun (Circle.exp t) = !₂[Real.sin t, Real.sin t * Real.cos t, 0]) ∧
      ∀ z : Circle, K.frame.toFun z = !₂[0, 0, (z : ℂ).im] := by
  rintro ⟨K, hK, hv⟩
  have hf : K.toFun = circleDescent Knot.lemniscateCurve :=
    Knot.eq_circleDescent_of_circleExp hK
  have h0 : K.frame.toFun 1 = 0 := (hv 1).trans ((tilt_eq_zero_iff 1).2 (Or.inl rfl))
  have hdp : IsDoublePoint (𝓡 1) K.toFun (K.toFun 1) := by
    rw [hf, Knot.circleDescent_lemniscateCurve_one]
    exact (Knot.isDoublePoint_circleDescent_lemniscateCurve_iff 0).2 rfl
  exact Set.disjoint_left.1 K.disjoint' ⟨1, h0, rfl⟩ hdp

/-! ### First properties -/

/-- The framing of a singular framed knot does not vanish at a point of the circle that is sent
to a double point. -/
theorem frame_ne_zero_of_mem_doublePoints (K : SingularFramedKnot) {z : Circle}
    (hz : K.toFun z ∈ K.toSingularKnot.doublePoints) : K.frame.toFun z ≠ 0 := fun h0 =>
  Set.disjoint_left.1 K.disjoint' ⟨z, h0, rfl⟩ hz

/-- A zero of the framing of a singular framed knot is the only point of the circle that is
sent to its point of the curve. -/
theorem eq_of_frame_eq_zero (K : SingularFramedKnot) {z w : Circle}
    (hz : K.frame.toFun z = 0) (h : K.toFun w = K.toFun z) : w = z := by
  by_contra hne
  exact frame_ne_zero_of_mem_doublePoints K
    ((mem_doublePoints_iff K.toSingularKnot _).2 ⟨z, w, Ne.symm hne, rfl, h⟩) hz

/-- A singular framed knot has finitely many double points and its framing has finitely many
zeros. -/
theorem finite_doublePoints_and_zeros (K : SingularFramedKnot) :
    K.toSingularKnot.doublePoints.Finite ∧ {z | K.frame.toFun z = 0}.Finite :=
  ⟨finite_doublePoints _, K.frame.finite_zeros'⟩

/-! ### Comparison with the description by periodic curves -/

/-- A curve `f` and a field `v`, given as maps of the circle, form a singular framed knot
exactly when the periodic curve `t ↦ f (exp (i t))` and the periodic field `t ↦ v (exp (i t))`
form a singular framed knot in the sense of `Knot.SingularFramedKnot`. -/
theorem exists_iff_exists_periodic (f v : Circle → EuclideanSpace ℝ (Fin 3)) :
    (∃ K : SingularFramedKnot, K.toFun = f ∧ K.frame.toFun = v) ↔
      ∃ T : Knot.SingularFramedKnot, (T.toFun = fun t => f (Circle.exp t)) ∧
        T.framing = fun t => v (Circle.exp t) := by
  constructor
  · rintro ⟨K, rfl, rfl⟩
    have hmd : MDifferentiable (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) K.toFun :=
      (contMDiff_toFun K.toSingularKnot).mdifferentiable (by simp)
    refine ⟨{ toFun := fun t => K.toFun (Circle.exp t)
              framing := fun t => K.frame.toFun (Circle.exp t)
              contDiff_toFun := K.contDiff'
              periodic_toFun := fun t => by simp only [Circle.periodic_exp t]
              deriv_ne_zero := K.deriv_ne_zero'
              transversal := (Manifold.forall_isDoublePoint_circle_iff hmd).1
                (hasOnlyDoublePoints_toFun K.toSingularKnot).2
              finite_doublePoints := (finite_doublePoints K.toSingularKnot).subset ?_
              contDiff_framing := K.frame.contDiff'
              periodic_framing := fun t => by simp only [Circle.periodic_exp t]
              inner_framing_deriv := K.frame.normal'
              finite_zeros := ?_
              deriv_framing_ne_zero := K.frame.simple'
              eq_of_framing_eq_zero := fun s t hs h =>
                (Manifold.circleExp_eq_iff_sub t s).1 (eq_of_frame_eq_zero K hs h) }, rfl, rfl⟩
    · rintro p ⟨s, t, hs, ht, hst⟩
      exact (mem_doublePoints_iff _ p).2
        ⟨Circle.exp s, Circle.exp t, fun h => hst ((Manifold.circleExp_eq_iff_sub s t).1 h), hs, ht⟩
    · refine Set.Finite.of_finite_image (K.frame.finite_zeros'.subset ?_)
        (Knot.injOn_circleExp_Ico.mono fun t ht => ht.1)
      rintro _ ⟨t, ⟨-, ht⟩, rfl⟩
      exact ht
  · rintro ⟨T, hT, hTv⟩
    have hsm : ContDiff ℝ ∞ fun t => f (Circle.exp t) := by
      rw [← hT]
      exact T.contDiff_toFun
    have hmd := Manifold.mdifferentiable_circle_of_contDiff_comp_exp hsm
    have hd : ∀ t, deriv (fun t => f (Circle.exp t)) t ≠ 0 := by
      rw [← hT]
      exact T.deriv_ne_zero
    have htr := T.transversal
    rw [hT] at htr
    have hdp := (Manifold.forall_isDoublePoint_circle_iff hmd).2 htr
    have key : ∀ z w : Circle, v z = 0 → f w = f z → w = z := by
      intro z w hz h
      obtain ⟨s, rfl⟩ := Circle.exp_surjective z
      obtain ⟨t, rfl⟩ := Circle.exp_surjective w
      have h1 : T.framing s = 0 := by rw [hTv]; exact hz
      have h2 : T.toFun t = T.toFun s := by rw [hT]; exact h
      exact (Manifold.circleExp_eq_iff_sub t s).2 (T.eq_of_framing_eq_zero s t h1 h2)
    have hfin : {z | v z = 0}.Finite := by
      refine (T.finite_zeros.image Circle.exp).subset fun z hz => ?_
      obtain ⟨t, ht, rfl⟩ := Knot.exists_mem_Ico_circleExp_eq z
      exact ⟨t, ⟨ht, by rw [hTv]; exact hz⟩, rfl⟩
    refine ⟨⟨⟨f, hsm, hd, fun z w hzw h => hdp _ ⟨z, w, hzw, rfl, h.symm⟩⟩,
      ⟨v, by rw [← hTv]; exact T.contDiff_framing, fun t => ?_, hfin, fun t ht => ?_⟩, ?_,
      finite_doublePoints ⟨f, hsm, hd, fun z w hzw h => hdp _ ⟨z, w, hzw, rfl, h.symm⟩⟩⟩,
      rfl, rfl⟩
    · have h := T.inner_framing_deriv t
      rw [hT, hTv] at h
      exact h
    · have h := T.deriv_framing_ne_zero t (by rw [hTv]; exact ht)
      rw [hTv] at h
      exact h
    · refine Set.disjoint_left.2 ?_
      rintro p ⟨z, hz, rfl⟩ ⟨a, b, hab, hpre, -⟩
      have ha : a ∈ f ⁻¹' {f z} := hpre ▸ Set.mem_insert a {b}
      have hb : b ∈ f ⁻¹' {f z} := hpre ▸ Set.mem_insert_of_mem a (Set.mem_singleton b)
      exact hab ((key z a hz ha).trans (key z b hz hb).symm)

end SingularFramedKnotSanity
