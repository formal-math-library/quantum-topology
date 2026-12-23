import Canon.TangleGeneral.Values.Proofs.Hemispheres.Sphere

/-!
# Round spheres of varying radius

Over windows which miss it, or cut it between its poles in the last direction, a round sphere in
the last direction of space and the times, with a radius varying smoothly over the parameters, is a
family of tangles labelled by its directions.

## Main definitions

* `TangleGeneral.Values.IsOutside r I`: the windows miss the spheres of squared diameter `r`.
* `TangleGeneral.Values.IsCutRound r I`: the windows miss them or cut them between the poles.
* `TangleGeneral.Values.cutRoundEquation`, `cutRoundSimplex`: the spheres and their labels.

## Main results

* `TangleGeneral.Values.roundSimplex_congr`: they depend on the radius over the simplex alone.
* `TangleGeneral.Values.reindex_cutRoundSimplex`, `spatial_roundSimplex`: their structure maps.
* `TangleGeneral.Values.roundSimplex_eq_sphereSimplex`: with diameter one they are the sphere.
-/

open Set Metric Module CategoryTheory Opposite Simplicial HigherBord HigherTangle
open TangleGeneral.Labels
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace TangleGeneral.Values

variable {c m l : ℕ} {r r' : (Fin (l + 1) → ℝ) → ℝ} {K K' : Fin (c + 1 + m) → ℕ}
  {I I' : ∀ i, IntSimplex (K i) l}

/-- A smooth positive squared diameter whose spheres every window misses, or cuts strictly
between the poles of the last direction. -/
structure IsCutRound (r : (Fin (l + 1) → ℝ) → ℝ) (I : ∀ i, IntSimplex (K i) l) : Prop where
  /-- The diameter is smooth. -/
  smooth : ContDiff ℝ ∞ r
  /-- It is positive over the simplex. -/
  pos (s : ExtSimplex l) : 0 < r s.1
  /-- A window misses the segment of the diameter, or is inside it in the last direction. -/
  cut (i : Fin (c + 1 + m)) (t) (s) (y : ℝ) :
    (I i).a t s ≤ y → y ≤ (I i).b t s → r s.1 < 4 * y ^ 2 ∨ (i : ℕ) = c + m ∧ 4 * y ^ 2 < r s.1

/-- A smooth positive squared diameter whose spheres are missed by every window. -/
structure IsOutside (r : (Fin (l + 1) → ℝ) → ℝ) (I : ∀ i, IntSimplex (K i) l) : Prop where
  /-- The diameter is smooth. -/
  smooth : ContDiff ℝ ∞ r
  /-- It is positive over the simplex. -/
  pos (s : ExtSimplex l) : 0 < r s.1
  /-- Every window misses the segment of the diameter. -/
  miss (i : Fin (c + 1 + m)) (t) (s) (y : ℝ) :
    (I i).a t s ≤ y → y ≤ (I i).b t s → r s.1 < 4 * y ^ 2

/-- Windows which miss the spheres are windows which cut them. -/
theorem IsOutside.isCutRound (hI : IsOutside r I) : IsCutRound r I :=
  ⟨hI.smooth, hI.pos, fun i t s y ha hb => Or.inl (hI.miss i t s y ha hb)⟩

/-- Four times the square of the radius, less the squared diameter. -/
def roundEqn (c : ℕ) (r : (Fin (l + 1) → ℝ) → ℝ)
    (q : (Fin (c + 1 + m) → ℝ) × (Fin (l + 1) → ℝ)) : ℝ :=
  sphereEqn c q + (1 - r q.2)

/-- Its zeros are the points at that distance from the centre. -/
theorem roundEqn_eq (q : (Fin (c + 1 + m) → ℝ) × (Fin (l + 1) → ℝ)) :
    roundEqn c r q = 4 * ∑ i : Fin (m + 1), q.1 (sphereAxis c i) ^ 2 - r q.2 := by
  rw [roundEqn, sphereEqn]
  ring

/-- Its gradient along the plane is that of the sphere. -/
theorem gradient_roundEqn (hr : ContDiff ℝ ∞ r) (q : (Fin (c + 1 + m) → ℝ) × ExtSimplex l)
    (i : Fin (m + 1)) :
    gradient (roundEqn c r) q (sphereAxis c i) = 8 * q.1 (sphereAxis c i) := by
  rw [← gradient_sphereEqn q i, gradient, gradient]
  have hs : DifferentiableAt ℝ (sphereEqn (m := m) (l := l) c) (q.1, q.2.1) :=
    (contDiff_sphereEqn.differentiable (by simp)) _
  have hd : DifferentiableAt ℝ r q.2.1 := (hr.differentiable (by simp)) _
  have h : HasFDerivAt (roundEqn c r) _ (q.1, q.2.1) :=
    hs.hasFDerivAt.add ((hd.hasFDerivAt.comp (q.1, q.2.1) hasFDerivAt_snd).const_sub 1)
  rw [h.fderiv]
  simp

/-- The squared diameter of a sphere bounds every coordinate of its points. -/
theorem four_mul_sq_le (hI : IsCutRound r I) {q : (Fin (c + 1 + m) → ℝ) × ExtSimplex l}
    (hq : IsZero I (roundEqn c r) q) (i : Fin (c + 1 + m)) : 4 * q.1 i ^ 2 ≤ r q.2.1 := by
  rcases lt_or_ge (i : ℕ) c with h | h
  · rw [show i = fixedAxis (n := m) ⟨i, h⟩ from Fin.ext rfl, hq.1]
    simpa using (hI.pos q.2).le
  · obtain ⟨k, rfl⟩ := exists_sphereAxis h
    have h₁ := hq.2.1
    have h₂ : q.1 (sphereAxis c k) ^ 2 ≤ ∑ j : Fin (m + 1), q.1 (sphereAxis c j) ^ 2 :=
      Finset.single_le_sum (f := fun j => q.1 (sphereAxis c j) ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ k)
    rw [roundEqn_eq] at h₁
    linarith

/-- **The spheres as an equation.** -/
def cutRoundEquation (hI : IsCutRound r I) : Equation c m l K where
  I := I
  eqn := roundEqn c r
  contDiff_eqn := contDiff_sphereEqn.add (contDiff_const.sub (hI.smooth.comp contDiff_snd))
  exists_gradient_ne_zero q hq := by
    by_contra hne
    push Not at hne
    have h₀ : ∀ i : Fin (m + 1), q.1 (sphereAxis c i) = 0 := fun i => by
      have := hne (sphereAxis c i) (Nat.le_add_right c i)
      rw [gradient_roundEqn hI.smooth] at this
      linarith
    have h₁ := hq.2.1
    simp [roundEqn_eq, h₀] at h₁
    exact (hI.pos q.2).ne' h₁
  cut q hq i t h₁ h₂ := by
    rcases hI.cut i t q.2 _ h₁ h₂ with h | ⟨hi, h⟩
    · exact absurd (four_mul_sq_le hI hq i) (not_le.2 h)
    by_contra hne
    push Not at hne
    have hz : ∀ k : Fin m, q.1 (sphereAxis c k.castSucc) = 0 := fun k => by
      have := hne (sphereAxis c k.castSucc) (Nat.le_add_right c k)
        (Fin.lt_def.2 (by simp [sphereAxis]; omega))
      rw [gradient_roundEqn hI.smooth] at this
      linarith
    have h₃ := hq.2.1
    have hlast : sphereAxis c (Fin.last m) = i := Fin.ext (by simp [sphereAxis]; omega)
    simp [roundEqn_eq, Fin.sum_univ_castSucc, hz, hlast] at h₃
    linarith

/-- The direction of a point of a sphere is a unit vector. -/
theorem inv_sqrt_smul_sphereDirection_mem (hI : IsCutRound r I) {s : ExtSimplex l}
    {v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (c + 1 + m))}
    (hq : IsZero I (roundEqn c r) (Equation.point v s)) :
    (Real.sqrt (r s.1))⁻¹ • sphereDirection v ∈
      sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 := by
  have h₁ := hq.2.1
  have h₂ : ‖sphereDirection v‖ = Real.sqrt (r s.1) := by
    rw [EuclideanSpace.norm_eq]
    simp only [roundEqn_eq, sphereAxis] at h₁
    simp only [sphereDirection, radiusIndex, Real.norm_eq_abs, sq_abs, mul_pow, ← Finset.mul_sum]
    congr 1
    linarith
  rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _), h₂,
    inv_mul_cancel₀ (Real.sqrt_pos.2 (hI.pos s)).ne']

/-- **The labelled spheres**: each point carries its direction and the constant path at its
normal plane. -/
def cutRoundSimplex (hI : IsCutRound r I) : LabelledSimplex (pathStart (spherePlane c m)) K l where
  toPBordSimplex := (cutRoundEquation hI).toBord
  isSubmanifold s v hv := by
    obtain ⟨F, hF, -⟩ := (cutRoundEquation hI).exists_isLocalEquation_fibre s hv
    exact ⟨F, isLocalEquationAt_self_iff.2 hF⟩
  label := (sphereLabel c m).comp
    ⟨fun q => ⟨(Real.sqrt (r q.1.2.1))⁻¹ • sphereDirection q.1.1,
      inv_sqrt_smul_sphereDirection_mem hI q.2⟩,
      ((((Real.continuous_sqrt.comp (hI.smooth.continuous.comp (continuous_subtype_val.comp
        (continuous_snd.comp continuous_subtype_val)))).inv₀ fun q =>
          (Real.sqrt_pos.2 (hI.pos q.1.2)).ne').smul
        (continuous_sphereDirection.comp (continuous_fst.comp continuous_subtype_val)))).subtype_mk
          _⟩
  toSubmodule_label := by
    rintro ⟨⟨v, s⟩, hv⟩
    obtain ⟨F, -, hT⟩ := (cutRoundEquation hI).exists_isLocalEquation_fibre s hv
    have hu : IsUnit (Real.sqrt (r s.1))⁻¹ :=
      IsUnit.mk0 _ (inv_ne_zero (Real.sqrt_pos.2 (hI.pos s)).ne')
    refine (toSubmodule_spherePlane c m _).trans ?_
    rw [StableFraming.gaussPlane_self]
    change _ = (tangentSpace (fibre (cutRoundEquation hI).carrier s) v)ᗮ
    rw [hT, Submodule.orthogonal_orthogonal, fixedPlane_eq_firstAxes,
      planeVector_planeGradient (f := (cutRoundEquation hI).eqn)
        fun k => gradient_roundEqn hI.smooth _ k,
      Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (by norm_num : (4 : ℝ) ≠ 0))]
    change _ ⊔ ℝ ∙ radiusEmbed c m ((Real.sqrt (r s.1))⁻¹ • sphereDirection v) = _
    rw [map_smul, Submodule.span_singleton_smul_eq hu]

/-- The labelled spheres missed by every window. -/
abbrev roundSimplex (hI : IsOutside r I) : LabelledSimplex (pathStart (spherePlane c m)) K l :=
  cutRoundSimplex hI.isCutRound

/-- **They depend on the radius over the simplex alone.** -/
theorem cutRoundSimplex_congr (hI : IsCutRound r I) (hI' : IsCutRound r' I') (hII : I = I')
    (hr : ∀ s : ExtSimplex l, r s.1 = r' s.1) : cutRoundSimplex hI = cutRoundSimplex hI' := by
  subst hII
  refine LabelledSimplex.ext_label (σ := cutRoundSimplex hI) (τ := cutRoundSimplex hI')
    (PBordSimplex.ext rfl (Set.ext fun x => ?_)) fun q hq hq' => ?_
  · change IsZero I (roundEqn c r) x.2 ↔ IsZero I (roundEqn c r') x.2
    simp only [IsZero, roundEqn, hr]
  · exact congrArg (sphereLabel c m) (Subtype.ext (congrArg
      (fun a => (Real.sqrt a)⁻¹ • sphereDirection q.1) (hr q.2)))

/-- Where every window misses they depend on the radius over the simplex alone. -/
theorem roundSimplex_congr (hI : IsOutside r I) (hI' : IsOutside r' I') (hII : I = I')
    (hr : ∀ s : ExtSimplex l, r s.1 = r' s.1) : roundSimplex hI = roundSimplex hI' :=
  cutRoundSimplex_congr _ _ hII hr

/-- Selected windows cut the spheres. -/
theorem IsCutRound.reindex (hI : IsCutRound r I) (g : ∀ i, Fin (K' i + 1) →o Fin (K i + 1)) :
    IsCutRound r fun i => (I i).reindex (g i) :=
  ⟨hI.smooth, hI.pos, fun i t => hI.cut i (g i t)⟩

/-- Windows pulled back cut the spheres pulled back. -/
theorem IsCutRound.spatial (hI : IsCutRound r I) {l' : ℕ} (f : Fin (l' + 1) → Fin (l + 1)) :
    IsCutRound (fun w => r (ExtSimplex.pushforward f w)) fun i => (I i).spatial f :=
  ⟨hI.smooth.comp (ExtSimplex.pushforward f).contDiff, fun s => hI.pos (ExtSimplex.map f s),
    fun i t s => hI.cut i t (ExtSimplex.map f s)⟩

/-- Windows pulled back miss the spheres pulled back. -/
theorem IsOutside.spatial (hI : IsOutside r I) {l' : ℕ} (f : Fin (l' + 1) → Fin (l + 1)) :
    IsOutside (fun w => r (ExtSimplex.pushforward f w)) fun i => (I i).spatial f :=
  ⟨hI.smooth.comp (ExtSimplex.pushforward f).contDiff, fun s => hI.pos (ExtSimplex.map f s),
    fun i t s => hI.miss i t (ExtSimplex.map f s)⟩

/-- **Selected intervals give the spheres over them.** -/
theorem reindex_cutRoundSimplex (hI : IsCutRound r I)
    (g : ∀ i, Fin (K' i + 1) →o Fin (K i + 1)) :
    (cutRoundSimplex hI).reindex g = cutRoundSimplex (hI.reindex g) :=
  LabelledSimplex.ext_label (σ := (cutRoundSimplex hI).reindex g)
    (τ := cutRoundSimplex (hI.reindex g)) (by exact (cutRoundEquation hI).reindex_toBord g)
    (by intro q hq hq'; rfl)

/-- **Pulled back they are the spheres of the radius pulled back.** -/
theorem spatial_cutRoundSimplex (hI : IsCutRound r I) {l' : ℕ}
    (f : Fin (l' + 1) → Fin (l + 1)) :
    LabelledSimplex.spatial (e := c + 1) (n := m) f (cutRoundSimplex hI) =
      cutRoundSimplex (hI.spatial f) :=
  LabelledSimplex.ext_label
    (σ := LabelledSimplex.spatial (e := c + 1) (n := m) f (cutRoundSimplex hI))
    (τ := cutRoundSimplex (hI.spatial f)) (PBordSimplex.ext rfl (Set.ext fun _ => Iff.rfl))
    (by intro q hq hq'; rfl)

/-- Where every window misses, they pull back to those of the radius pulled back. -/
theorem spatial_roundSimplex (hI : IsOutside r I) {l' : ℕ}
    (f : Fin (l' + 1) → Fin (l + 1)) :
    LabelledSimplex.spatial (e := c + 1) (n := m) f (roundSimplex hI) =
      roundSimplex (hI.spatial f) :=
  spatial_cutRoundSimplex _ f

/-- A direction with a single window which misses leaves no points. -/
theorem reindex_cutRoundSimplex_M_eq_empty (hI : IsCutRound r I)
    (g : ∀ i, Fin (K' i + 1) →o Fin (K i + 1)) (i : Fin (c + 1 + m))
    (hi : g i 0 = g i (Fin.last _))
    (hmiss : ∀ s y, (I i).a (g i 0) s ≤ y → y ≤ (I i).b (g i 0) s → r s.1 < 4 * y ^ 2) :
    ((cutRoundSimplex hI).reindex g).M = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨hz, hb⟩ := hx
  obtain ⟨ha, hb'⟩ := hb i
  change (I i).a (g i 0) _ < _ at ha
  change _ < (I i).b (g i (Fin.last _)) _ at hb'
  rw [← hi] at hb'
  exact (hmiss _ _ ha.le hb'.le).not_ge
    (four_mul_sq_le hI (show IsZero I (roundEqn c r) x.2 from hz) i)

/-- Where every window misses, a direction with a single window leaves no points. -/
theorem reindex_roundSimplex_M_eq_empty (hI : IsOutside r I)
    (g : ∀ i, Fin (K' i + 1) →o Fin (K i + 1)) (i : Fin (c + 1 + m))
    (hi : g i 0 = g i (Fin.last _)) : ((roundSimplex hI).reindex g).M = ∅ :=
  reindex_cutRoundSimplex_M_eq_empty _ g i hi (hI.miss i _)

/-- **With diameter one it is the sphere.** -/
theorem cutRoundSimplex_eq_sphereSimplex (hI : IsCutRound r I) (h : IsPlacedSphere I)
    (hr : ∀ s : ExtSimplex l, r s.1 = 1) : cutRoundSimplex hI = sphereSimplex I h := by
  refine LabelledSimplex.ext_label (σ := cutRoundSimplex hI) (τ := sphereSimplex I h)
    (PBordSimplex.ext rfl (Set.ext fun x => ?_)) fun q hq hq' => ?_
  · change IsZero I (roundEqn c r) x.2 ↔ IsZero I (sphereEqn c) x.2
    simp [IsZero, roundEqn, hr]
  · refine congrArg (sphereLabel c m) (Subtype.ext ?_)
    change (Real.sqrt (r q.2.1))⁻¹ • sphereDirection q.1 = sphereDirection q.1
    simp [hr]

/-- Where every window misses, with diameter one it is the sphere. -/
theorem roundSimplex_eq_sphereSimplex (hI : IsOutside r I) (h : IsPlacedSphere I)
    (hr : ∀ s : ExtSimplex l, r s.1 = 1) : roundSimplex hI = sphereSimplex I h :=
  cutRoundSimplex_eq_sphereSimplex _ h hr

end TangleGeneral.Values
