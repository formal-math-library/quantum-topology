import Canon.TangleGeneral.Labels.Proofs.Labelled
import Canon.TangleGeneral.Values.Proofs.Hemispheres.Hypersurface
import Canon.TangleGeneral.Values.Proofs.Hemispheres.Labels

/-!
# The boundary sphere of a cap as a labelled tangle

The round sphere of radius one half in the last direction of space and the times is a family of
tangles over any intervals which miss it in the directions before the last and which, in the last,
miss it or lie strictly between the poles.  Its normal plane at a point is that of the radius, so
it is labelled by its directions with constant paths.  Selected intervals give the sphere over
them, and where the last box keeps off a pole, so do the labels.

## Main definitions

* `TangleGeneral.Values.IsPlacedSphere I`: the intervals over which the sphere is cut.
* `TangleGeneral.Values.sphereEquation`, `sphereSimplex`: the sphere and its labels.

## Main results

* `TangleGeneral.Values.reindex_sphereSimplex`: selected intervals give the sphere over them.
* `TangleGeneral.Values.sphereDirection_ne_single`, `sphereDirection_ne_neg_single`: labels keep
  off a pole when the box does.
-/

open Set Metric Module HigherBord HigherTangle
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace TangleGeneral.Values

variable {c m l : ℕ}

/-- The intervals over which the sphere of radius one half is cut: in every direction they miss
the segment of that radius, but in the last they may lie strictly inside it, and in the time before
it they may lie in the middle third of the diameter when all those of the last do. -/
def IsPlacedSphere {K : Fin (c + 1 + m) → ℕ} (I : ∀ i, IntSimplex (K i) l) : Prop :=
  ∀ i t s, (I i).b t s < -(1 / 2) ∨ 1 / 2 < (I i).a t s ∨
    ((i : ℕ) = c + m ∧ -(1 / 2) < (I i).a t s ∧ (I i).b t s < 1 / 2) ∨
    ((i : ℕ) + 1 = c + m ∧ c ≤ (i : ℕ) ∧ -(1 / 3) < (I i).a t s ∧ (I i).b t s < 1 / 3 ∧
      ∀ j : Fin (c + 1 + m), (j : ℕ) = c + m →
        -(1 / 3) < (I j).a 0 s ∧ (I j).b (Fin.last _) s < 1 / 3)

/-- The coordinate `c + i` of the box. -/
def sphereAxis (c : ℕ) (i : Fin (m + 1)) : Fin (c + 1 + m) :=
  ⟨c + i, by omega⟩

/-- Four times the square of the radius, less one. -/
def sphereEqn (c : ℕ) (q : (Fin (c + 1 + m) → ℝ) × (Fin (l + 1) → ℝ)) : ℝ :=
  4 * ∑ i : Fin (m + 1), q.1 (sphereAxis c i) ^ 2 - 1

/-- It is smooth. -/
theorem contDiff_sphereEqn : ContDiff ℝ ∞ (sphereEqn (m := m) (l := l) c) := by
  unfold sphereEqn
  fun_prop

/-- Every coordinate from the last direction of space on is one of the sphere. -/
theorem exists_sphereAxis {a : Fin (c + 1 + m)} (h : c ≤ (a : ℕ)) :
    ∃ i : Fin (m + 1), sphereAxis c i = a :=
  ⟨⟨a - c, by omega⟩, Fin.ext (by simp [sphereAxis]; omega)⟩

/-- The gradient is eight times the point. -/
theorem gradient_sphereEqn (q : (Fin (c + 1 + m) → ℝ) × ExtSimplex l) (i : Fin (m + 1)) :
    gradient (sphereEqn c) q (sphereAxis c i) = 8 * q.1 (sphereAxis c i) := by
  have h : ∀ k : Fin (m + 1), HasFDerivAt
      (fun p : (Fin (c + 1 + m) → ℝ) × (Fin (l + 1) → ℝ) => p.1 (sphereAxis c k) ^ 2)
      ((2 * q.1 (sphereAxis c k)) • (ContinuousLinearMap.proj (sphereAxis c k)).comp
        (ContinuousLinearMap.fst ℝ (Fin (c + 1 + m) → ℝ) (Fin (l + 1) → ℝ))) (q.1, q.2.1) :=
    fun k => by
      simpa using (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (c + 1 + m) => ℝ)
        (sphereAxis c k)).comp (ContinuousLinearMap.fst ℝ (Fin (c + 1 + m) → ℝ)
          (Fin (l + 1) → ℝ))).hasFDerivAt (x := (q.1, q.2.1))).pow 2
  have hd : HasFDerivAt (sphereEqn (m := m) (l := l) c) _ (q.1, q.2.1) :=
    ((HasFDerivAt.fun_sum (u := Finset.univ) fun k _ => h k).const_mul 4).sub_const 1
  rw [gradient, hd.fderiv]
  have hinj : ∀ k, sphereAxis c k = sphereAxis c i ↔ k = i := fun k =>
    ⟨fun e => Fin.ext (by simpa [sphereAxis] using e), fun e => e ▸ rfl⟩
  simp [Pi.single_apply, hinj]
  ring

variable {K K' : Fin (c + 1 + m) → ℕ} {I : ∀ i, IntSimplex (K i) l}

/-- A coordinate of a point of the sphere has absolute value at most one half, and less unless
all others vanish. -/
theorem sq_le_of_isZero {q : (Fin (c + 1 + m) → ℝ) × ExtSimplex l}
    (hq : IsZero I (sphereEqn c) q) (i : Fin (c + 1 + m)) : q.1 i ^ 2 ≤ 1 / 4 := by
  rcases lt_or_ge (i : ℕ) c with h | h
  · rw [show i = fixedAxis (n := m) ⟨i, h⟩ from Fin.ext rfl, hq.1]
    norm_num
  · obtain ⟨k, rfl⟩ := exists_sphereAxis h
    have h₁ := hq.2.1
    have h₂ : q.1 (sphereAxis c k) ^ 2 ≤ ∑ j : Fin (m + 1), q.1 (sphereAxis c j) ^ 2 :=
      Finset.single_le_sum (f := fun j => q.1 (sphereAxis c j) ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ k)
    simp only [sphereEqn] at h₁
    linarith

/-- **The sphere as an equation.** -/
def sphereEquation (I : ∀ i, IntSimplex (K i) l) (hI : IsPlacedSphere I) :
    Equation c m l K where
  I := I
  eqn := sphereEqn c
  contDiff_eqn := contDiff_sphereEqn
  exists_gradient_ne_zero q hq := by
    by_contra hne
    push Not at hne
    have h₀ : ∀ i : Fin (m + 1), q.1 (sphereAxis c i) = 0 := fun i => by
      have := hne (sphereAxis c i) (Nat.le_add_right c i)
      rw [gradient_sphereEqn] at this
      linarith
    have h₁ := hq.2.1
    simp [sphereEqn, h₀] at h₁
  cut q hq i t h₁ h₂ := by
    have hb : -(1 / 2) ≤ q.1 i ∧ q.1 i ≤ 1 / 2 :=
      abs_le_of_sq_le_sq' ((sq_le_of_isZero hq i).trans_eq (by norm_num)) (by norm_num)
    rcases hI i t q.2 with h | h | ⟨hi, hlo, hhi⟩ | ⟨hi, hc, hlo, hhi, hlast⟩
    · linarith
    · linarith
    · by_contra hne
      push Not at hne
      have hz : ∀ k : Fin m, q.1 (sphereAxis c k.castSucc) = 0 := fun k => by
        have := hne (sphereAxis c k.castSucc) (Nat.le_add_right c k)
          (Fin.lt_def.2 (by simp [sphereAxis]; omega))
        rw [gradient_sphereEqn] at this
        linarith
      have h₃ := hq.2.1
      have hlast : sphereAxis c (Fin.last m) = i := Fin.ext (by simp [sphereAxis]; omega)
      simp only [sphereEqn, Fin.sum_univ_castSucc, hz, hlast] at h₃
      have h₄ : q.1 i ^ 2 < (1 / 2) ^ 2 := sq_lt_sq' (by linarith) (by linarith)
      simp at h₃
      linarith
    · by_contra hne
      push Not at hne
      let k₀ : Fin (m + 1) := ⟨i - c, by omega⟩
      have hi' : sphereAxis c k₀ = i := Fin.ext (by simp [sphereAxis, k₀]; omega)
      have hne' : k₀ ≠ Fin.last m := fun e => by
        have := congrArg Fin.val e
        simp [k₀] at this
        omega
      have hz : ∀ k : Fin (m + 1), k ≠ k₀ ∧ k ≠ Fin.last m → q.1 (sphereAxis c k) ^ 2 = 0 :=
        fun k ⟨h₀, h₁⟩ => by
          have hk₀ : (k : ℕ) ≠ i - c := fun e => h₀ (Fin.ext e)
          have hk₁ : (k : ℕ) ≠ m := fun e => h₁ (Fin.ext e)
          have := hne (sphereAxis c k) (Nat.le_add_right c k)
            (Fin.lt_def.2 (by simp [sphereAxis]; omega))
          rw [gradient_sphereEqn] at this
          simp at this ⊢
          linarith
      have hj := hlast (sphereAxis c (Fin.last m)) (by simp [sphereAxis])
      obtain ⟨ha, hb'⟩ := hq.2.2 (sphereAxis c (Fin.last m))
      have h₄ : q.1 (sphereAxis c (Fin.last m)) ^ 2 < (1 / 3) ^ 2 :=
        sq_lt_sq' (by linarith [hj.1]) (by linarith [hj.2])
      have h₅ : q.1 i ^ 2 < (1 / 3) ^ 2 := sq_lt_sq' (by linarith) (by linarith)
      have h₃ := hq.2.1
      simp only [sphereEqn, Fintype.sum_eq_add k₀ (Fin.last m) hne' hz, hi'] at h₃
      linarith

/-- The direction of a point from the centre. -/
def sphereDirection (v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (c + 1 + m))) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  WithLp.toLp 2 fun i => 2 * v (radiusIndex c m i)

/-- The direction of a point of the sphere is a unit vector. -/
theorem sphereDirection_mem {s : ExtSimplex l}
    {v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (c + 1 + m))}
    (hq : IsZero I (sphereEqn c) (Equation.point v s)) :
    sphereDirection v ∈ sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 := by
  have h₁ := hq.2.1
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one]
  simp only [sphereEqn, sphereAxis] at h₁
  simp only [sphereDirection, radiusIndex, Real.norm_eq_abs, sq_abs, mul_pow, ← Finset.mul_sum]
  linarith

/-- The first axes are those of the plane fixed by an equation. -/
theorem fixedPlane_eq_firstAxes : fixedPlane c m = firstAxes c m := by
  refine (Submodule.eq_of_le_of_finrank_eq (fun w hw => ?_) ?_).symm
  · rw [← Submodule.orthogonal_orthogonal (fixedPlane c m), Submodule.mem_orthogonal]
    intro v hv
    rw [PiLp.inner_apply]
    refine Finset.sum_eq_zero fun x _ => ?_
    rcases x with i | a
    · exact i.elim0
    rcases lt_or_ge (a : ℕ) c with h | h
    · have h' := mem_orthogonal_fixedPlane.1 hv ⟨a, h⟩
      rw [show fixedAxis (n := m) ⟨a, h⟩ = a from Fin.ext rfl] at h'
      simp [h']
    · obtain ⟨k, rfl⟩ := exists_sphereAxis h
      have h' : w (Sum.inr (sphereAxis c k)) = 0 := hw k
      simp [h']
  · rw [finrank_fixedPlane]
    exact Nat.succ_injective ((finrank_firstAxes c m).trans (zero_add _))

/-- A gradient eight times the point is four times the radius embedded. -/
theorem planeVector_planeGradient {f : (Fin (c + 1 + m) → ℝ) × (Fin (l + 1) → ℝ) → ℝ}
    {s : ExtSimplex l} {v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (c + 1 + m))}
    (hg : ∀ k : Fin (m + 1), gradient f (Equation.point v s) (sphereAxis c k) =
      8 * v (radiusIndex c m k)) :
    planeVector (planeGradient f (Equation.point v s)) =
      (4 : ℝ) • radiusEmbed c m (sphereDirection v) := by
  ext (i | i)
  · exact i.elim0
  rcases lt_or_ge (i : ℕ) c with h | h
  · simp [planeVector, planeGradient, not_le.2 h, radiusEmbed_of_lt c m _ i h]
  · obtain ⟨k, rfl⟩ := exists_sphereAxis h
    rw [PiLp.smul_apply, show Sum.inr (sphereAxis c k) = radiusIndex c m k from rfl,
      radiusEmbed_radiusIndex]
    have hk := hg k
    simp [planeVector, planeGradient, radiusIndex, sphereDirection, sphereAxis,
      Equation.point] at hk ⊢
    rw [hk]
    ring

/-- The normal plane at a point of the sphere is the plane of its direction. -/
theorem gaussPlane_sphereEquation (hI : IsPlacedSphere I) (s : ExtSimplex l)
    {v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (c + 1 + m))}
    (hv : v ∈ fibre (sphereEquation I hI).carrier s) :
    (spherePlane c m ⟨_, sphereDirection_mem (I := I) hv⟩).toSubmodule =
      (StableFraming.self (EuclideanSpace ℝ (Fin 0 ⊕ Fin (c + 1 + m)))).gaussPlane
        (fibre (sphereEquation I hI).carrier s) v := by
  obtain ⟨F, -, hT⟩ := (sphereEquation I hI).exists_isLocalEquation_fibre s hv
  rw [StableFraming.gaussPlane_self, hT, Submodule.orthogonal_orthogonal, toSubmodule_spherePlane,
    fixedPlane_eq_firstAxes,
    planeVector_planeGradient (f := (sphereEquation I hI).eqn) fun k => gradient_sphereEqn _ k,
    Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (by norm_num : (4 : ℝ) ≠ 0))]

/-- The direction is continuous. -/
theorem continuous_sphereDirection : Continuous (sphereDirection (c := c) (m := m)) :=
  (PiLp.continuous_toLp 2 fun _ : Fin (m + 1) => ℝ).comp (continuous_pi fun i =>
    continuous_const.mul (PiLp.continuous_apply 2 (fun _ => ℝ) (radiusIndex c m i)))

/-- **The labelled sphere**: each point carries its direction and the constant path at its normal
plane. -/
def sphereSimplex (I : ∀ i, IntSimplex (K i) l) (hI : IsPlacedSphere I) :
    Labels.LabelledSimplex (Labels.pathStart (spherePlane c m)) K l where
  toPBordSimplex := (sphereEquation I hI).toBord
  isSubmanifold s v hv := by
    obtain ⟨F, hF, -⟩ := (sphereEquation I hI).exists_isLocalEquation_fibre s hv
    exact ⟨F, isLocalEquationAt_self_iff.2 hF⟩
  label := (sphereLabel c m).comp
    ⟨fun q => ⟨sphereDirection q.1.1, sphereDirection_mem (I := I) q.2⟩,
      (continuous_sphereDirection.comp
        (continuous_fst.comp continuous_subtype_val)).subtype_mk _⟩
  toSubmodule_label q := gaussPlane_sphereEquation hI q.1.2 q.2

/-- Selected intervals are placed. -/
theorem IsPlacedSphere.reindex (hI : IsPlacedSphere I)
    (g : ∀ i, Fin (K' i + 1) →o Fin (K i + 1)) :
    IsPlacedSphere fun i => (I i).reindex (g i) :=
  fun i t s => (hI i (g i t) s).imp_right (·.imp_right (·.imp_right
    fun ⟨h₁, h₂, h₃, h₄, h₅⟩ => ⟨h₁, h₂, h₃, h₄, fun j hj =>
      ⟨(h₅ j hj).1.trans_le ((I j).a_mono _ _ (Fin.zero_le _) s),
        ((I j).b_mono _ _ (Fin.le_last _) s).trans_lt (h₅ j hj).2⟩⟩))

/-- **Selected intervals give the sphere over them.** -/
theorem reindex_sphereSimplex (hI : IsPlacedSphere I)
    (g : ∀ i, Fin (K' i + 1) →o Fin (K i + 1)) :
    (sphereSimplex I hI).reindex g = sphereSimplex _ (hI.reindex g) :=
  Labels.LabelledSimplex.ext_label
    (σ := (sphereSimplex I hI).reindex g) (τ := sphereSimplex _ (hI.reindex g))
    (by exact (sphereEquation I hI).reindex_toBord g) (by intro q hq hq'; rfl)

/-- Where the last coordinate stays below one half the direction is not the upper pole. -/
theorem sphereDirection_ne_single {v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (c + 1 + m))}
    (h : v (radiusIndex c m (Fin.last m)) < 1 / 2) :
    sphereDirection v ≠ EuclideanSpace.single (Fin.last m) (1 : ℝ) := fun e => by
  have := congrArg (fun u => u (Fin.last m)) e
  simp [sphereDirection] at this
  linarith

/-- Where the last coordinate stays above minus one half the direction is not the lower pole. -/
theorem sphereDirection_ne_neg_single {v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (c + 1 + m))}
    (h : -(1 / 2) < v (radiusIndex c m (Fin.last m))) :
    sphereDirection v ≠ -EuclideanSpace.single (Fin.last m) (1 : ℝ) := fun e => by
  have := congrArg (fun u => u (Fin.last m)) e
  simp [sphereDirection] at this
  linarith

end TangleGeneral.Values
