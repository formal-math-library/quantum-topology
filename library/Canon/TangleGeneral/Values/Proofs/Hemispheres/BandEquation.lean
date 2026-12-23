import Canon.TangleGeneral.Values.Proofs.Hemispheres.BandProduct

/-!
# Bands between the round sphere and the straight one

Weighting the last coordinate in the equation of the round sphere by a number between zero and one
gives, over windows where the weighted coordinate stays within one quarter, families of bands
around the equator.  With weight one they are bands of the round sphere, with weight zero products
of the equator with intervals, and labelled by the directions of their gradients they lie in the
band.

## Main definitions

* `TangleGeneral.Values.IsPlacedBand φ I J`: the windows over which such a band is cut.
* `TangleGeneral.Values.bandEquation`, `bandSimplex`: the band and its labels.

## Main results

* `TangleGeneral.Values.label_bandSimplex_mem`: the labels lie in the band.
* `TangleGeneral.Values.reindex_bandSimplex`: selected intervals give the band over them.
* `TangleGeneral.Values.bandSimplex_eq_sphereSimplex`: with weight one it is the round sphere.
* `TangleGeneral.Values.bandSimplex_eq_productLabelledSimplex`: with weight zero it is the product.
-/

open Set Metric Module CategoryTheory Opposite HigherBord HigherTangle
open TangleGeneral.Labels TangleGeneral.Slices
open ContinuousLinearMap (adjoint)
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace TangleGeneral.Values

variable {c m l : ℕ} {φ : (Fin (l + 1) → ℝ) → ℝ}

/-- The weights of the coordinates: one, and `a` for the last. -/
def bandWeight (m : ℕ) (a : ℝ) (i : Fin (m + 2)) : ℝ :=
  if i = Fin.last (m + 1) then a else 1

/-- The coordinates before the last have weight one. -/
@[simp]
theorem bandWeight_castSucc (a : ℝ) (k : Fin (m + 1)) : bandWeight m a k.castSucc = 1 :=
  if_neg (Fin.castSucc_lt_last k).ne

/-- The last has weight `a`. -/
@[simp]
theorem bandWeight_last (a : ℝ) : bandWeight m a (Fin.last (m + 1)) = a :=
  if_pos rfl

/-- Four times the weighted square of the radius, less one. -/
def bandEqn (c : ℕ) (φ : (Fin (l + 1) → ℝ) → ℝ)
    (q : (Fin (c + 1 + (m + 1)) → ℝ) × (Fin (l + 1) → ℝ)) : ℝ :=
  4 * ∑ i : Fin (m + 2), bandWeight m (φ q.2) i * q.1 (sphereAxis c i) ^ 2 - 1

/-- It is smooth. -/
theorem contDiff_bandEqn (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (bandEqn (m := m) c φ) := by
  unfold bandEqn bandWeight
  refine ((ContDiff.sum fun i _ => ?_).const_smul (4 : ℝ)).sub contDiff_const
  split <;> fun_prop

/-- With weight one it is the equation of the round sphere. -/
theorem bandEqn_of_one (hφ : φ = fun _ => 1) : bandEqn (m := m) c φ = sphereEqn c := by
  subst hφ
  funext q
  simp [bandEqn, sphereEqn, bandWeight]

/-- The gradient is eight times the weighted point. -/
theorem gradient_bandEqn (hφ : ContDiff ℝ ∞ φ)
    (q : (Fin (c + 1 + (m + 1)) → ℝ) × ExtSimplex l) (i : Fin (m + 2)) :
    gradient (bandEqn c φ) q (sphereAxis c i) =
      8 * (bandWeight m (φ q.2.1) i * q.1 (sphereAxis c i)) := by
  have hd : DifferentiableAt ℝ (bandEqn (m := m) c φ) (q.1, q.2.1) :=
    (contDiff_bandEqn hφ).differentiable (by simp) _
  rw [gradient, ← hd.lineDeriv_eq_fderiv, lineDeriv]
  have hinj : ∀ k, sphereAxis c k = sphereAxis c i ↔ k = i := fun k =>
    ⟨fun e => Fin.ext (by simpa [sphereAxis] using e), fun e => e ▸ rfl⟩
  have h : ∀ k : Fin (m + 2), HasDerivAt (fun t : ℝ => bandWeight m (φ q.2.1) k *
      (q.1 (sphereAxis c k) + t * if k = i then 1 else 0) ^ 2)
      (bandWeight m (φ q.2.1) k * (2 * q.1 (sphereAxis c k) * if k = i then 1 else 0)) 0 :=
    fun k => by
      simpa using ((((hasDerivAt_id (0 : ℝ)).mul_const (if k = i then (1 : ℝ) else 0)).const_add
        (q.1 (sphereAxis c k))).pow 2).const_mul (bandWeight m (φ q.2.1) k)
  have hs := ((HasDerivAt.fun_sum (u := Finset.univ) fun k _ => h k).const_mul 4).sub_const 1
  have e := hs.deriv
  simp only [bandEqn, Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Pi.single_apply, hinj]
  rw [e]
  simp
  ring

/-- **The windows over which a band is cut**: in the directions before the last they miss the
segment of radius one half, but in the one before the last they may stay within one quarter; in
the last the weighted coordinate stays within one quarter. -/
structure IsPlacedBand {K : Fin (c + 1 + (m + 1)) → ℕ} (φ : (Fin (l + 1) → ℝ) → ℝ)
    (I : ∀ i : Fin (c + 1 + m), IntSimplex (K i.castSucc) l)
    (J : IntSimplex (K (Fin.last (c + 1 + m))) l) : Prop where
  /-- The weight is smooth. -/
  smooth : ContDiff ℝ ∞ φ
  /-- It lies between zero and one. -/
  mem_Icc (s : ExtSimplex l) : φ s.1 ∈ Icc (0 : ℝ) 1
  /-- The windows before the last direction. -/
  before (i : Fin (c + 1 + m)) (t) (s) : (I i).b t s < -(1 / 2) ∨ 1 / 2 < (I i).a t s ∨
    ((i : ℕ) = c + m ∧ -(1 / 4) ≤ (I i).a t s ∧ (I i).b t s ≤ 1 / 4)
  /-- The windows in the last direction. -/
  last (t) (s) : φ s.1 * J.a t s ^ 2 ≤ 1 / 16 ∧ φ s.1 * J.b t s ^ 2 ≤ 1 / 16

variable {K K' : Fin (c + 1 + (m + 1)) → ℕ} {I : ∀ i : Fin (c + 1 + m), IntSimplex (K i.castSucc) l}
  {J : IntSimplex (K (Fin.last (c + 1 + m))) l}
  {q : (Fin (c + 1 + (m + 1)) → ℝ) × ExtSimplex l}

/-- The windows of all directions. -/
abbrev bandWindows (I : ∀ i : Fin (c + 1 + m), IntSimplex (K i.castSucc) l)
    (J : IntSimplex (K (Fin.last (c + 1 + m))) l) (i : Fin (c + 1 + (m + 1))) :
    IntSimplex (K i) l :=
  IntSimplex.snocFamily I J i

/-- The axis of the last coordinate of the sphere is the last one. -/
theorem sphereAxis_last : sphereAxis c (Fin.last (m + 1)) = Fin.last (c + 1 + m) :=
  Fin.ext (by simp [sphereAxis]; omega)

/-- The axes of its other coordinates come before. -/
theorem sphereAxis_castSucc (k : Fin (m + 1)) :
    sphereAxis c k.castSucc = Fin.castSucc (n := c + 1 + m) (sphereAxis c k) :=
  Fin.ext rfl

/-- On the band the weighted last square is at most one sixteenth, and the others sum to at least
three sixteenths and at most one quarter. -/
theorem IsPlacedBand.sum_bounds (h : IsPlacedBand φ I J)
    (hq : IsZero (bandWindows I J) (bandEqn c φ) q) :
    3 / 16 ≤ ∑ k : Fin (m + 1), q.1 (sphereAxis c k.castSucc) ^ 2 ∧
      ∑ k : Fin (m + 1), q.1 (sphereAxis c k.castSucc) ^ 2 ≤ 1 / 4 := by
  obtain ⟨h₀, h₁⟩ := h.mem_Icc q.2
  have h₂ := hq.2.1
  simp only [bandEqn, Fin.sum_univ_castSucc (n := m + 1), bandWeight_castSucc, bandWeight_last,
    one_mul] at h₂
  obtain ⟨h₃, h₄⟩ := ((mem_boxFamily_snocFamily I J q).1 hq.2.2).2
  obtain ⟨ha, -⟩ := h.last 0 q.2
  obtain ⟨-, hb⟩ := h.last (Fin.last _) q.2
  rw [sphereAxis_last] at h₂
  set x := q.1 (Fin.last (c + 1 + m)) with hx
  have hnn : 0 ≤ φ q.2.1 * x ^ 2 := mul_nonneg h₀ (sq_nonneg _)
  have hle : φ q.2.1 * x ^ 2 ≤ 1 / 16 := by
    rcases le_total x 0 with hs | hs
    · exact (mul_le_mul_of_nonneg_left (by nlinarith) h₀).trans ha
    · exact (mul_le_mul_of_nonneg_left (by nlinarith) h₀).trans hb
  constructor <;> linarith

/-- So some coordinate before the last is not zero. -/
theorem IsPlacedBand.exists_ne_zero (h : IsPlacedBand φ I J)
    (hq : IsZero (bandWindows I J) (bandEqn c φ) q) :
    ∃ k : Fin (m + 1), q.1 (sphereAxis c k.castSucc) ≠ 0 := by
  by_contra hne
  push Not at hne
  have := (h.sum_bounds hq).1
  simp [hne] at this
  linarith

/-- A coordinate before the last has absolute value at most one half. -/
theorem IsPlacedBand.sq_le (h : IsPlacedBand φ I J)
    (hq : IsZero (bandWindows I J) (bandEqn c φ) q) (i : Fin (c + 1 + m)) :
    q.1 i.castSucc ^ 2 ≤ 1 / 4 := by
  rcases lt_or_ge (i : ℕ) c with hi | hi
  · rw [show i.castSucc = fixedAxis (j := c) (n := m + 1) ⟨i, hi⟩ from Fin.ext rfl, hq.1]
    norm_num
  · obtain ⟨k, rfl⟩ := exists_sphereAxis hi
    rw [← sphereAxis_castSucc]
    exact (Finset.single_le_sum (f := fun j : Fin (m + 1) => q.1 (sphereAxis c j.castSucc) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ k)).trans (h.sum_bounds hq).2

/-- **The band as an equation.** -/
def bandEquation (φ : (Fin (l + 1) → ℝ) → ℝ)
    (I : ∀ i : Fin (c + 1 + m), IntSimplex (K i.castSucc) l)
    (J : IntSimplex (K (Fin.last (c + 1 + m))) l) (h : IsPlacedBand φ I J) :
    Equation c (m + 1) l K where
  I := bandWindows I J
  eqn := bandEqn c φ
  contDiff_eqn := contDiff_bandEqn h.smooth
  exists_gradient_ne_zero q hq := by
    obtain ⟨k, hk⟩ := h.exists_ne_zero hq
    exact ⟨sphereAxis c k.castSucc, Nat.le_add_right _ _, by
      simpa [gradient_bandEqn h.smooth] using hk⟩
  cut q hq := by
    intro i
    refine Fin.lastCases (n := c + 1 + m) (fun t _ _ => ?_) (fun i t h₁ h₂ => ?_) i
    · obtain ⟨k, hk⟩ := h.exists_ne_zero hq
      exact ⟨sphereAxis c k.castSucc, Nat.le_add_right _ _,
        Fin.lt_def.2 (by simp [sphereAxis]; omega), by
          simpa [gradient_bandEqn h.smooth] using hk⟩
    · simp only [bandWindows, IntSimplex.snocFamily_castSucc] at h₁ h₂
      have hb : -(1 / 2) ≤ q.1 i.castSucc ∧ q.1 i.castSucc ≤ 1 / 2 :=
        abs_le_of_sq_le_sq' ((h.sq_le hq i).trans_eq (by norm_num)) (by norm_num)
      rcases h.before i t q.2 with h' | h' | ⟨hi, hlo, hhi⟩
      · linarith
      · linarith
      · by_contra hne
        push Not at hne
        have hz : ∀ k : Fin m, q.1 (sphereAxis c k.castSucc.castSucc) = 0 := fun k => by
          have := hne (sphereAxis c k.castSucc.castSucc) (Nat.le_add_right _ _)
            (Fin.lt_def.2 (by simp [sphereAxis]; omega))
          simpa [gradient_bandEqn h.smooth] using this
        have hs := (h.sum_bounds hq).1
        rw [Fin.sum_univ_castSucc (n := m)] at hs
        simp only [hz, sphereAxis_castSucc (Fin.last m)] at hs
        rw [show sphereAxis c (Fin.last m) = i from Fin.ext (by simp [sphereAxis]; omega)] at hs
        simp at hs
        nlinarith

/-- The gradient's coordinates in the space of the sphere, up to a factor. -/
def bandVector (a : ℝ) (v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (c + 1 + (m + 1)))) :
    EuclideanSpace ℝ (Fin (m + 1 + 1)) :=
  WithLp.toLp 2 fun i => bandWeight m a i * v (radiusIndex c (m + 1) i)

/-- It is not zero on the band. -/
theorem bandVector_ne_zero (h : IsPlacedBand φ I J) {s : ExtSimplex l}
    {v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (c + 1 + (m + 1)))}
    (hv : IsZero (bandWindows I J) (bandEqn c φ) (Equation.point v s)) :
    bandVector (φ s.1) v ≠ 0 := fun e => by
  obtain ⟨k, hk⟩ := h.exists_ne_zero hv
  have := congrArg (fun u => u k.castSucc) e
  simp [bandVector, radiusIndex] at this
  exact hk this

/-- With weight zero or one its length is one half. -/
theorem norm_bandVector {s : ExtSimplex l} (hw : φ s.1 = 0 ∨ φ s.1 = 1)
    {v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (c + 1 + (m + 1)))}
    (hv : IsZero (bandWindows I J) (bandEqn c φ) (Equation.point v s)) :
    ‖bandVector (φ s.1) v‖ = 1 / 2 := by
  have h₁ := hv.2.1
  have e : ∀ i, bandWeight m (φ s.1) i ^ 2 = bandWeight m (φ s.1) i := fun i => by
    unfold bandWeight
    rcases hw with hw | hw <;> split <;> simp [hw]
  have h₂ : ∑ i, ‖bandVector (φ s.1) v i‖ ^ 2 = (1 / 2) ^ 2 := by
    simp only [bandVector, Real.norm_eq_abs, sq_abs, mul_pow, e, radiusIndex]
    simp only [bandEqn, sphereAxis] at h₁
    norm_num
    linarith
  rw [EuclideanSpace.norm_eq, h₂, Real.sqrt_sq (by norm_num)]

/-- The direction of the gradient, on the sphere. -/
def bandDirection (h : IsPlacedBand φ I J) :
    C(points (bandEquation φ I J h).carrier, RadiusSphere (m + 1)) where
  toFun q := ⟨‖bandVector (φ q.1.2.1) q.1.1‖⁻¹ • bandVector (φ q.1.2.1) q.1.1,
    mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (bandVector_ne_zero h q.2))⟩
  continuous_toFun := by
    have hc : Continuous fun q : points (bandEquation φ I J h).carrier =>
        bandVector (φ q.1.2.1) q.1.1 := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => Continuous.mul ?_
        ((PiLp.continuous_apply 2 (fun _ => ℝ) (radiusIndex c (m + 1) i)).comp
          (continuous_fst.comp continuous_subtype_val)))
      unfold bandWeight
      split
      · exact h.smooth.continuous.comp
          (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
      · exact continuous_const
    exact ((hc.norm.inv₀ fun q => norm_ne_zero_iff.2 (bandVector_ne_zero h q.2)).smul
      hc).subtype_mk _

/-- The normal plane at a point is the plane of its direction. -/
theorem gaussPlane_bandEquation (h : IsPlacedBand φ I J)
    (q : points (bandEquation φ I J h).carrier) :
    (spherePlane c (m + 1) (bandDirection h q)).toSubmodule =
      (StableFraming.self (EuclideanSpace ℝ (Fin 0 ⊕ Fin (c + 1 + (m + 1))))).gaussPlane
        (fibre (bandEquation φ I J h).carrier q.1.2) q.1.1 := by
  obtain ⟨⟨v, s⟩, hv⟩ := q
  obtain ⟨F, -, hT⟩ := (bandEquation φ I J h).exists_isLocalEquation_fibre s hv
  rw [StableFraming.gaussPlane_self, hT, Submodule.orthogonal_orthogonal, toSubmodule_spherePlane,
    fixedPlane_eq_firstAxes]
  have e : planeVector (planeGradient (bandEquation φ I J h).eqn (Equation.point v s)) =
      (8 : ℝ) • radiusEmbed c (m + 1) (bandVector (φ s.1) v) := by
    ext (i | i)
    · exact i.elim0
    rcases lt_or_ge (i : ℕ) c with hi | hi
    · simp [planeVector, planeGradient, not_le.2 hi, radiusEmbed_of_lt c (m + 1) _ i hi]
    · obtain ⟨k, rfl⟩ := exists_sphereAxis hi
      rw [PiLp.smul_apply, show Sum.inr (sphereAxis c k) = radiusIndex c (m + 1) k from rfl,
        radiusEmbed_radiusIndex]
      have hg := gradient_bandEqn h.smooth (Equation.point v s) k
      simp [planeVector, planeGradient, bandEquation, bandVector, radiusIndex, sphereAxis,
        Equation.point] at hg ⊢
      rw [hg]
  rw [e, Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (by norm_num : (8 : ℝ) ≠ 0)),
    show ((bandDirection h ⟨(v, s), hv⟩).1) =
      ‖bandVector (φ s.1) v‖⁻¹ • bandVector (φ s.1) v from rfl, map_smul,
    Submodule.span_singleton_smul_eq
      (IsUnit.mk0 _ (inv_ne_zero (norm_ne_zero_iff.2 (bandVector_ne_zero h hv))))]

/-- **The labelled band**: each point carries the direction of the gradient and the constant path
at its normal plane. -/
def bandSimplex (φ : (Fin (l + 1) → ℝ) → ℝ)
    (I : ∀ i : Fin (c + 1 + m), IntSimplex (K i.castSucc) l)
    (J : IntSimplex (K (Fin.last (c + 1 + m))) l) (h : IsPlacedBand φ I J) :
    LabelledSimplex (pathStart (spherePlane c (m + 1))) K l where
  toPBordSimplex := (bandEquation φ I J h).toBord
  isSubmanifold s v hv := by
    obtain ⟨F, hF, -⟩ := (bandEquation φ I J h).exists_isLocalEquation_fibre s hv
    exact ⟨F, isLocalEquationAt_self_iff.2 hF⟩
  label := (sphereLabel c (m + 1)).comp (bandDirection h)
  toSubmodule_label q := gaussPlane_bandEquation h q

/-- The last coordinate of a direction is not plus or minus one. -/
theorem bandDirection_ne_pole (h : IsPlacedBand φ I J)
    (q : points (bandEquation φ I J h).carrier) (r : ℝ) :
    (bandDirection h q).1 ≠ r • EuclideanSpace.single (Fin.last (m + 1)) (1 : ℝ) := fun e => by
  obtain ⟨k, hk⟩ := h.exists_ne_zero q.2
  have := congrArg (fun u => u k.castSucc) e
  simp [bandDirection, bandVector_ne_zero h q.2, (Fin.castSucc_lt_last k).ne] at this
  simp [bandVector, radiusIndex] at this
  exact hk this

/-- **The labels lie in the band.** -/
theorem label_bandSimplex_mem (h : IsPlacedBand φ I J) (q : points (bandSimplex φ I J h).M) :
    (bandSimplex φ I J h).label q ∈ bandLabels c (m + 1) :=
  ⟨fun e => bandDirection_ne_pole h q 1 ((e : (bandDirection h q).1 = _).trans (by
      simp [southPole])),
    fun e => bandDirection_ne_pole h q (-1) ((e : (bandDirection h q).1 = _).trans (by
      simp [northPole]))⟩

/-- Selected windows are placed. -/
theorem IsPlacedBand.reindex (h : IsPlacedBand φ I J)
    (g : ∀ i, Fin (K' i + 1) →o Fin (K i + 1)) :
    IsPlacedBand φ (fun i => (I i).reindex (g i.castSucc))
      (J.reindex (g (Fin.last (c + 1 + m)))) where
  smooth := h.smooth
  mem_Icc := h.mem_Icc
  before i t s := h.before i (g i.castSucc t) s
  last t s := h.last (g (Fin.last (c + 1 + m)) t) s

/-- **Selected intervals give the band over them.** -/
theorem reindex_bandSimplex (h : IsPlacedBand φ I J)
    (g : ∀ i, Fin (K' i + 1) →o Fin (K i + 1)) :
    (bandSimplex φ I J h).reindex g = bandSimplex φ _ _ (h.reindex g) := by
  refine LabelledSimplex.ext_label (σ := (bandSimplex φ I J h).reindex g)
    (τ := bandSimplex φ _ _ (h.reindex g)) ?_ (by intro q hq hq'; rfl)
  refine ((bandEquation φ I J h).reindex_toBord g).trans (congrArg Equation.toBord ?_)
  simp only [Equation.reindex, bandEquation]
  congr 1
  funext i
  refine Fin.lastCases (n := c + 1 + m) ?_ (fun i => ?_) i <;> simp [bandWindows]

/-- **Pulled back along a map of vertices it is the band of the pulled back weight.** -/
theorem spatial_bandSimplex (h : IsPlacedBand φ I J) {l' : ℕ} (f : Fin (l' + 1) → Fin (l + 1))
    {ψ : (Fin (l' + 1) → ℝ) → ℝ} (hψ : ∀ s : ExtSimplex l', ψ s.1 = φ (ExtSimplex.map f s).1)
    (h' : IsPlacedBand ψ (fun i => (I i).spatial f) (J.spatial f)) :
    LabelledSimplex.spatial (e := c + 1) (n := m + 1) f (bandSimplex φ I J h) =
      bandSimplex ψ _ _ h' := by
  have hI : (fun i => (bandWindows I J i).spatial f) =
      bandWindows (fun i => (I i).spatial f) (J.spatial f) := funext fun i => by
    refine Fin.lastCases (n := c + 1 + m) ?_ (fun i => ?_) i <;> simp [bandWindows]
  refine LabelledSimplex.ext_label (σ := LabelledSimplex.spatial (e := c + 1) (n := m + 1) f
      (bandSimplex φ I J h)) (τ := bandSimplex ψ _ _ h')
    (PBordSimplex.ext hI (Set.ext fun x => ?_)) fun q hq hq' => ?_
  · change IsZero (bandWindows I J) (bandEqn c φ) (x.2.1, ExtSimplex.map f x.2.2) ↔
      IsZero (bandWindows (fun i => (I i).spatial f) (J.spatial f)) (bandEqn c ψ) x.2
    rw [← hI]
    simp only [IsZero, bandEqn, hψ]
    rfl
  · exact congrArg (sphereLabel c (m + 1)) (Subtype.ext (congrArg
      (fun a => ‖bandVector a q.1‖⁻¹ • bandVector a q.1) (hψ q.2).symm))

/-- **With weight one it is the round sphere.** -/
theorem bandSimplex_eq_sphereSimplex (h : IsPlacedBand φ I J) (hφ : φ = fun _ => 1)
    (hI : IsPlacedSphere (bandWindows I J)) :
    bandSimplex φ I J h = sphereSimplex (bandWindows I J) hI := by
  refine LabelledSimplex.ext_label (σ := bandSimplex φ I J h)
    (τ := sphereSimplex (bandWindows I J) hI) (PBordSimplex.ext rfl (Set.ext fun x => ?_))
    fun q hq hq' => ?_
  · change IsZero (bandWindows I J) (bandEqn c φ) x.2 ↔ IsZero (bandWindows I J) (sphereEqn c) x.2
    rw [bandEqn_of_one hφ]
  · refine congrArg (sphereLabel c (m + 1)) (Subtype.ext ?_)
    change ‖bandVector (φ q.2.1) q.1‖⁻¹ • bandVector (φ q.2.1) q.1 = sphereDirection q.1
    rw [norm_bandVector (Or.inr (congrFun hφ _)) hq]
    ext i
    simp [bandVector, sphereDirection, bandWeight, hφ]

/-- With weight zero the band is cut out by the equation of the smaller sphere. -/
theorem bandEqn_of_zero {s : ExtSimplex l} (hφ : φ s.1 = 0)
    (x : Fin (c + 1 + (m + 1)) → ℝ) :
    bandEqn c φ (x, s.1) = sphereEqn c ((fun i => x i.castSucc), s.1) := by
  simp [bandEqn, sphereEqn, Fin.sum_univ_castSucc (n := m + 1), hφ, sphereAxis_castSucc]

/-- **With weight zero it is the product of the equator with the last windows.** -/
theorem bandSimplex_eq_productLabelledSimplex (h : IsPlacedBand φ I J)
    (hφ : ∀ s : ExtSimplex l, φ s.1 = 0) (hI : IsPlacedSphere I) :
    bandSimplex φ I J h =
      productLabelledSimplex (equatorPathLabel c m) (pathStart_equatorPathLabel c m)
        (sphereSimplex I hI) J := by
  refine LabelledSimplex.ext_label (σ := bandSimplex φ I J h)
    (τ := productLabelledSimplex (equatorPathLabel c m) (pathStart_equatorPathLabel c m)
      (sphereSimplex I hI) J) (PBordSimplex.ext rfl (Set.ext fun x => ?_)) fun q hq hq' => ?_
  · change IsZero (bandWindows I J) (bandEqn c φ) x.2 ↔ x ∈ (timeProduct _ J).M
    rw [mem_timeProduct]
    change _ ↔ IsZero I (sphereEqn c) ((fun i => x.2.1 i.castSucc), x.2.2) ∧ _
    simp only [IsZero, bandEqn_of_zero (hφ _)]
    exact ⟨fun ⟨h₁, h₂, h₃⟩ => ⟨⟨h₁, h₂, ((mem_boxFamily_snocFamily I J _).1 h₃).1⟩,
      ((mem_boxFamily_snocFamily I J _).1 h₃).2⟩, fun ⟨⟨h₁, h₂, h₃⟩, h₄⟩ =>
      ⟨h₁, h₂, (mem_boxFamily_snocFamily I J _).2 ⟨h₃, h₄⟩⟩⟩
  · refine Subtype.ext (Prod.ext (Subtype.ext ?_) (ContinuousMap.ext fun _ => ?_))
    all_goals
      have e : (bandDirection h ⟨q, hq⟩).1 = equatorVector m
          (sphereDirection (adjoint (inclTime 0 (c + 1 + m)).toContinuousLinearMap q.1)) := by
        change ‖bandVector (φ q.2.1) q.1‖⁻¹ • bandVector (φ q.2.1) q.1 = _
        rw [norm_bandVector (Or.inl (hφ _)) hq]
        ext i
        refine Fin.lastCases ?_ (fun k => ?_) i
        · simp [bandVector, equatorVector_last, hφ]
        · rw [equatorVector_castSucc]
          simp [bandVector, sphereDirection, radiusIndex, adjoint_inclTime, dropTime]
    · exact e
    · exact (congrArg (spherePlane c (m + 1)) (Subtype.ext e)).trans
        (spherePlane_equatorPoint c m _)

end TangleGeneral.Values
