import Canon.Geometry.Hyperbolic.DehnFillingParameter
import Canon.Hyperbolic.GeneralizedDehnSurgery.Sanity
import Canon.Published5.ConeDeformation

/-!
# Tests for deformations to cone structures

Let `m` and `l` be the meridian and the longitude of an end of `X` with a hyperbolic structure `P`.

The coefficient of a cone structure:

* **What it is.** If the meridian has the complex length `2πai`, the generalized Dehn surgery
  coefficient of the end is `coneCoefficient a`, or `coneCoefficient (-a)` for the other direction
  of the axis (`eq_or_eq_of_isComplexLength`). Conversely the end has the coefficient
  `coneCoefficient a`, for `a ≠ 0`, exactly when it is a tube end on which the lifted holonomy of
  the meridian is `2πai` (`hasDehnSurgeryCoefficient_iff_of_ne_zero`), and the coefficient
  `coneCoefficient 0` exactly when `P` is complete near it (`hasDehnSurgeryCoefficient_zero_iff`).
  The holonomy of the meridian is then the rotation by `2πa` about a geodesic
  (`exists_forall_hol_smul_eq`).
* **Values.** `(1, 0)` for the smooth filling with `a = 1`, `(n, 0)` for the orbifold with
  `a = 1 / n`, and `∞` for `a = 0` only (`coneCoefficient_one`, `coneCoefficient_one_div_natCast`,
  `coneCoefficient_eq_infty_iff`).
* It determines `a`, changes sign with it and depends continuously on it, so that it tends to `∞`
  as the cone angle tends to `0` (`coneCoefficient_injective`, `coneCoefficient_neg`,
  `continuous_coneCoefficient`).

Deformations to cone structures:

* **Examples.** The complete structure of the model of a rank two cusp deforms to a cone structure
  for every real `a` (`exists_isDeformationToCone_cuspModel`). Among its model deformations, with
  the complex lengths `w b` and `w c` of the meridian and the longitude, those with `w b = ± 2πai`
  end at a cone structure (`isDeformationToCone_cuspDeformationPath_iff`). At the cusps of a
  manifold of finite volume the constant path does so, for `a = 0` only
  (`isDeformationToCone_refl_iff`).
* **Non-examples.** Paths to a structure in which the longitude rotates
  (`not_isDeformationToCone_of_longitude`) or whose end is not developed onto a tube about a
  geodesic (`not_isDeformationToCone_cuspCollarPath`); closed manifolds
  (`not_isDeformationToCone_of_compactSpace`). Full turns count (`isDeformationToCone_four_pi_iff`).
* **The path.** Only the continuity of the complex lengths is asked of the path: their values at the
  two ends follow from the two structures, up to the direction of the axis
  (`isDeformationToCone_iff`).
* **The last structure.** The holonomy of the meridian has the eigenvalues `exp (± πia)`
  (`exists_trace_eq`), the end is a cusp exactly for `a = 0` (`isCuspEnd_iff`), and the structure
  determines `a` up to the sign, which the direction of the axis gives (`eq_or_eq_neg`,
  `isDeformationToCone_neg`).
-/

namespace Published5.ConeDeformationSanity

open Hyperbolic Complex Matrix Filter Topology
open scoped OnePoint

/-! ### The coefficient of a cone structure: values -/

/-- The coefficient of a complete cusp is `∞`. -/
theorem coneCoefficient_zero : coneCoefficient 0 = ∞ :=
  if_pos rfl

/-- The coefficient for an angle that is not `0`. -/
theorem coneCoefficient_of_ne_zero {a : ℝ} (ha : a ≠ 0) :
    coneCoefficient a = ((1 / a, 0) : ℝ × ℝ) :=
  if_neg ha

/-- Only a complete cusp has the coefficient `∞`. -/
theorem coneCoefficient_eq_infty_iff {a : ℝ} : coneCoefficient a = ∞ ↔ a = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ coneCoefficient_zero⟩
  by_contra ha
  rw [coneCoefficient_of_ne_zero ha] at h
  exact OnePoint.coe_ne_infty _ h

/-- **A smooth filling.** If the meridian rotates by `2π`, the coefficient is `(1, 0)`: the
ordinary Dehn filling along the meridian. -/
theorem coneCoefficient_one : coneCoefficient 1 = ((1, 0) : ℝ × ℝ) := by
  rw [coneCoefficient_of_ne_zero one_ne_zero, div_one]

/-- **An orbifold.** If the meridian rotates by `2π / n`, the coefficient is the pair `(n, 0)` of
integers. -/
theorem coneCoefficient_one_div_natCast {n : ℕ} (hn : n ≠ 0) :
    coneCoefficient (1 / n) = (((n : ℝ), 0) : ℝ × ℝ) := by
  rw [coneCoefficient_of_ne_zero (one_div_ne_zero (Nat.cast_ne_zero.2 hn)), one_div_one_div]

/-- The coefficient is the parameter of a Dehn filling: the cusp is left unfilled for `a = 0` and
filled according to `(1 / a, 0)` otherwise. -/
theorem coneCoefficient_eq_dehnFillingParameter :
    coneCoefficient 0 = dehnFillingParameter none ∧
      ∀ a : ℝ, a ≠ 0 → coneCoefficient a = dehnFillingParameter (some (1 / a, 0)) :=
  ⟨coneCoefficient_zero, fun _ ha => coneCoefficient_of_ne_zero ha⟩

/-! ### The coefficient of a cone structure: dependence on the angle -/

/-- Reversing the axis changes the signs of the angle and of the coefficient. -/
theorem coneCoefficient_neg (a : ℝ) : coneCoefficient (-a) = (coneCoefficient a).map Neg.neg := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [neg_zero, coneCoefficient_zero, OnePoint.map_infty]
  · rw [coneCoefficient_of_ne_zero ha, coneCoefficient_of_ne_zero (neg_ne_zero.2 ha),
      OnePoint.map_some, Prod.neg_mk, neg_zero, one_div_neg_eq_neg_one_div]

/-- Different angles have different coefficients. -/
theorem coneCoefficient_injective : Function.Injective coneCoefficient := by
  intro a b h
  rcases eq_or_ne a 0 with rfl | ha
  · exact (coneCoefficient_eq_infty_iff.1 (h.symm.trans coneCoefficient_zero)).symm
  rcases eq_or_ne b 0 with rfl | hb
  · exact absurd (coneCoefficient_eq_infty_iff.1 (h.trans coneCoefficient_zero)) ha
  rw [coneCoefficient_of_ne_zero ha, coneCoefficient_of_ne_zero hb] at h
  have h1 := congrArg Prod.fst (OnePoint.coe_injective h)
  simpa using h1

/-- **Small cone angles have coefficients near `∞`.** The coefficient depends continuously on the
angle, also at the complete cusp. -/
theorem continuous_coneCoefficient : Continuous coneCoefficient := by
  rw [continuous_iff_continuousAt]
  intro a
  rcases eq_or_ne a 0 with rfl | ha
  · have h1 : Tendsto (fun x : ℝ => ((x, 0) : ℝ × ℝ)) (Bornology.cobounded ℝ)
        (coclosedCompact (ℝ × ℝ)) := by
      rw [coclosedCompact_eq_cocompact, Metric.cobounded_eq_cocompact]
      have hi : Isometry fun x : ℝ => ((x, 0) : ℝ × ℝ) :=
        Isometry.of_dist_eq fun x y => by simp [Prod.dist_eq]
      exact hi.isClosedEmbedding.tendsto_cocompact
    have h2 := (OnePoint.tendsto_coe_infty.comp h1).comp (tendsto_inv₀_nhdsNE_zero (α := ℝ))
    rw [← continuousWithinAt_compl_self]
    refine Tendsto.congr' ?_ (coneCoefficient_zero ▸ h2)
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [coneCoefficient_of_ne_zero hx, one_div]
    rfl
  · have h1 : ContinuousAt (fun x : ℝ => (((1 / x, 0) : ℝ × ℝ) : OnePoint (ℝ × ℝ))) a :=
      OnePoint.continuous_coe.continuousAt.comp
        ((continuousAt_const.div continuousAt_id ha).prodMk continuousAt_const)
    refine h1.congr ?_
    filter_upwards [isOpen_ne.mem_nhds ha] with x hx
    exact (coneCoefficient_of_ne_zero hx).symm

/-! ### The coefficient of a cone structure: hyperbolic structures with this coefficient -/

section Structure

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}
  {P : DevelopingPair S.homeomorph} {m l : S.Γ} {a : ℝ}

/-- The end has the coefficient `coneCoefficient 0` exactly when the structure is complete near
it. -/
theorem hasDehnSurgeryCoefficient_zero_iff :
    P.HasDehnSurgeryCoefficient m l (coneCoefficient 0) ↔
      S.IsCuspGenerators m l ∧ P.IsCompleteNear m l := by
  rw [coneCoefficient_zero]
  exact DevelopingPair.hasDehnSurgeryCoefficient_infty_iff

/-- **The meridian rotates by `2πa`.** For `a ≠ 0` the end has the coefficient
`coneCoefficient a` exactly when it is a tube end about a geodesic on which the lifted holonomy of
the meridian is `2πai`, the rotation by `2πa` with no translation. Nothing is asked of the
longitude. -/
theorem hasDehnSurgeryCoefficient_iff_of_ne_zero (ha : a ≠ 0) :
    P.HasDehnSurgeryCoefficient m l (coneCoefficient a) ↔
      S.IsCuspGenerators m l ∧ ∃ L₂ : ℂ, P.IsTubeEnd m l (2 * Real.pi * a * I) L₂ := by
  have ha' : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha
  rw [coneCoefficient_of_ne_zero ha]
  constructor
  · rintro ⟨hg, ⟨h, -⟩ | ⟨x, y, L₁, L₂, hd, -, ht, heq⟩⟩
    · exact absurd h (OnePoint.coe_ne_infty _)
    · obtain ⟨hx, hy⟩ := Prod.mk.inj (OnePoint.coe_injective hd)
      rw [← hx, ← hy, ofReal_zero, zero_mul, add_zero, ofReal_div, ofReal_one] at heq
      have h1 : L₁ = 2 * Real.pi * a * I := by
        field_simp at heq
        linear_combination heq
      exact ⟨hg, L₂, h1 ▸ ht⟩
  · rintro ⟨hg, L₂, ht⟩
    refine ⟨hg, Or.inr ⟨1 / a, 0, _, L₂, rfl, ?_, ht, ?_⟩⟩
    · by_contra hcon
      push Not at hcon
      obtain ⟨g, hax⟩ := ht.hasAxisLengths
      rcases re_ne_zero_or_of_linearIndependent (ht.linearIndependent hg) with h | h
      · simp at h
      · have h1 := (hax (Hyperbolic.UpperHalfSpace.mk 0 1 one_pos)).2
        rw [hcon.2] at h1
        have h2 := congrArg Hyperbolic.UpperHalfSpace.t (smul_left_cancel g h1)
        exact h (Real.exp_eq_one_iff _ |>.1
          (by simpa [Hyperbolic.UpperHalfSpace.axial] using h2.symm))
    · push_cast
      field_simp
      ring

/-- **The coefficient of a structure whose meridian rotates by `2πa`.** If the end has a
generalized Dehn surgery coefficient, `∞` only if it is a cusp, and the complex length of the
meridian is `2πai`, the coefficient is `coneCoefficient a`, or `coneCoefficient (-a)` for the other
direction of the axis. -/
theorem eq_or_eq_of_isComplexLength {d : OnePoint (ℝ × ℝ)}
    {g : SpecialLinearGroup (Fin 2) ℂ} {L : ℝ × ℝ →ₗ[ℝ] ℂ}
    (hd : P.HasDehnSurgeryCoefficient m l d) (hc : d = ∞ → P.IsCuspEnd m l)
    (hL : P.IsComplexLength m l g L) (ha : L (1, 0) = 2 * Real.pi * a * I) :
    d = coneCoefficient a ∨ d = coneCoefficient (-a) := by
  induction d using OnePoint.rec with
  | infty =>
    have h0 := hL.eq (DevelopingPair.isComplexLength_zero_iff.2
      ⟨hd.isCuspGenerators, hc rfl⟩)
    rw [h0, LinearMap.zero_apply, eq_comm, mul_eq_zero, mul_eq_zero, ofReal_eq_zero] at ha
    exact Or.inl (coneCoefficient_eq_infty_iff.2 (by simpa [Real.pi_ne_zero] using ha)).symm
  | coe p =>
    obtain ⟨g', L', hL', ht, heq⟩ := DevelopingPair.hasDehnSurgeryCoefficient_coe_iff.1 hd
    have key : ∀ b : ℝ, L' (1, 0) = 2 * Real.pi * b * I → (p : OnePoint (ℝ × ℝ)) =
        coneCoefficient b := by
      intro b hb
      have hb0 : b ≠ 0 := by
        rintro rfl
        have h1 := ht.injective hL.1 (hb.trans (by simp : _ = L' 0))
        exact one_ne_zero (congrArg Prod.fst h1)
      rw [coneCoefficient_of_ne_zero hb0]
      refine congrArg _ (ht.injective hL.1 (heq.trans ?_))
      have h2 : ((1 / b, 0) : ℝ × ℝ) = (1 / b) • (1, 0) := by simp
      have hb' : (b : ℂ) ≠ 0 := ofReal_ne_zero.2 hb0
      rw [h2, map_smul, hb, real_smul]
      push_cast
      field_simp
    rcases hL.eq_or_eq_neg hL' with rfl | rfl
    · exact Or.inl (key a ha)
    · refine Or.inr (key (-a) ?_)
      rw [LinearMap.neg_apply, ha]
      push_cast
      ring

/-- **The complex length of the meridian.** If the end has the coefficient `coneCoefficient a`, and
is a cusp in the case `a = 0`, the complex length of the meridian is `2πai`, or `-2πai` for the
other direction of the axis. -/
theorem apply_one_zero_eq_or_eq {g : SpecialLinearGroup (Fin 2) ℂ} {L : ℝ × ℝ →ₗ[ℝ] ℂ}
    (h : P.HasDehnSurgeryCoefficient m l (coneCoefficient a)) (hc : a = 0 → P.IsCuspEnd m l)
    (hL : P.IsComplexLength m l g L) :
    L (1, 0) = 2 * Real.pi * a * I ∨ L (1, 0) = -(2 * Real.pi * a * I) := by
  rcases eq_or_ne a 0 with rfl | ha
  · have h0 := hL.eq (DevelopingPair.isComplexLength_zero_iff.2 ⟨h.isCuspGenerators, hc rfl⟩)
    exact Or.inl (by simp [h0])
  · rw [coneCoefficient_of_ne_zero ha] at h
    obtain ⟨g', L', hL', -, heq⟩ := DevelopingPair.hasDehnSurgeryCoefficient_coe_iff.1 h
    have ha' : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha
    have h1 : L' (1, 0) = 2 * Real.pi * a * I := by
      rw [show ((1 / a, 0) : ℝ × ℝ) = (1 / a) • (1, 0) by simp, map_smul, real_smul] at heq
      push_cast at heq
      field_simp at heq
      linear_combination heq
    rcases hL'.eq_or_eq_neg hL with rfl | rfl
    · exact Or.inl h1
    · exact Or.inr (by rw [LinearMap.neg_apply, h1])

/-- **The cone angle.** If the end has the coefficient `coneCoefficient a`, for `a ≠ 0`, the
holonomy of the meridian is the rotation by the angle `2πa` about a geodesic: in a coordinate `g`
that moves the vertical geodesic from `0` to `∞` to this geodesic, it is
`(z, t) ↦ ((cos 2πa + i sin 2πa) z, t)`. -/
theorem exists_forall_hol_smul_eq (ha : a ≠ 0)
    (h : P.HasDehnSurgeryCoefficient m l (coneCoefficient a)) :
    ∃ g : SpecialLinearGroup (Fin 2) ℂ, ∀ x : Hyperbolic.UpperHalfSpace,
      P.hol m (g • x) = g • Hyperbolic.UpperHalfSpace.mk
        ((Real.cos (2 * Real.pi * a) + Real.sin (2 * Real.pi * a) * I) * x.z) x.t x.t_pos := by
  have h1 : P.HasDehnSurgeryCoefficient m l
      ((1 / a * (1 : ℤ), 1 / a * (0 : ℤ)) : ℝ × ℝ) := by
    simpa [coneCoefficient_of_ne_zero ha] using h
  have h2 := h1.exists_forall_hol_zpow_mul_zpow_smul_eq (one_div_ne_zero ha)
  simpa only [zpow_one, zpow_zero, mul_one, div_div_eq_mul_div, div_one] using h2

end Structure

/-! ### General properties of deformations to cone structures -/

section Deformation

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}
  {P : DevelopingPair S.homeomorph} {m l : S.Γ} {a : ℝ} {φ : Path S.developingPair P}

/-- **Reversing the axis.** A path that ends at a cone structure in which the meridian rotates by
`2πa` ends at one in which it rotates by `-2πa`, for the opposite direction of the axis. -/
theorem isDeformationToCone_neg (h : IsDeformationToCone m l a φ) :
    IsDeformationToCone m l (-a) φ := by
  obtain ⟨⟨u, v, hu0, hv0, hu1, hL⟩, hP, hc⟩ := h
  refine ⟨⟨-u, -v, by simp [hu0], by simp [hv0], by simp [hu1], fun t => ?_⟩, ?_,
    fun h => hc (neg_eq_zero.1 h)⟩
  · obtain ⟨g, L, h, h1, h2⟩ := hL t
    exact ⟨_, -L, h.neg, by simp [h1], by simp [h2]⟩
  · rcases eq_or_ne a 0 with rfl | ha
    · rwa [neg_zero]
    · rw [coneCoefficient_of_ne_zero ha] at hP
      rw [coneCoefficient_of_ne_zero (neg_ne_zero.2 ha)]
      simpa [neg_div, div_neg] using hP.neg

/-- **What is asked of the path.** A path ends at a cone structure in which the meridian rotates by
`2πa` as soon as the end of its last structure has the coefficient of such a cone structure, and is
a cusp in the case `a = 0`, and the meridian and the longitude have complex lengths that vary
continuously along the path: these are `0` at the complete structure, and in the last structure the
meridian has the complex length `2πai` for one of the directions of the axis. -/
theorem isDeformationToCone_iff :
    IsDeformationToCone m l a φ ↔
      (P.HasDehnSurgeryCoefficient m l (coneCoefficient a) ∧ (a = 0 → P.IsCuspEnd m l)) ∧
      ∃ u v : C(unitInterval, ℂ), ∀ t, ∃ (g : SpecialLinearGroup (Fin 2) ℂ) (L : ℝ × ℝ →ₗ[ℝ] ℂ),
        (φ t).IsComplexLength m l g L ∧ L (1, 0) = u t ∧ L (0, 1) = v t := by
  refine ⟨fun ⟨⟨u, v, _, _, _, hL⟩, hP⟩ => ⟨hP, u, v, hL⟩, fun ⟨hP, u, v, hL⟩ => ?_⟩
  -- the complex lengths of the complete structure are `0`
  have h0 : u 0 = 0 ∧ v 0 = 0 := by
    obtain ⟨g, L, h, h1, h2⟩ := hL 0
    rw [φ.source] at h
    obtain ⟨g', b, c, -, hm, hl, -⟩ := h.1
    have hfix : HasFixedPointLogs (S.developingPair.hol m) (S.developingPair.hol l) 0 0 :=
      ⟨g', b, c, fun p => by rw [Hyperbolic.UpperHalfSpace.axial_zero]; exact ⟨hm p, hl p⟩⟩
    rcases h.2 with ⟨rfl, -⟩ | ⟨hne, hax⟩
    · exact ⟨h1.symm, h2.symm⟩
    · have h3 := hax.hol_eq_one_of_hasFixedPointLogs_zero hfix
      exact absurd h3.2 (hne.resolve_left fun h4 => h4 h3.1)
  obtain ⟨g, L, h, h1, -⟩ := hL 1
  rw [φ.target] at h
  rcases apply_one_zero_eq_or_eq hP.1 hP.2 h with h2 | h2
  · exact ⟨⟨u, v, h0.1, h0.2, h1.symm.trans h2, hL⟩, hP⟩
  · refine ⟨⟨-u, -v, by simp [h0.1], by simp [h0.2], ?_, fun t => ?_⟩, hP⟩
    · rw [ContinuousMap.neg_apply, ← h1, h2, neg_neg]
    · obtain ⟨g, L, h, h1, h2⟩ := hL t
      exact ⟨_, -L, h.neg, by simp [h1], by simp [h2]⟩

/-- **The angle is determined by the last structure**, up to the direction of the axis. -/
theorem eq_or_eq_neg {a' : ℝ} {φ' : Path S.developingPair P} (h : IsDeformationToCone m l a φ)
    (h' : IsDeformationToCone m l a' φ') : a' = a ∨ a' = -a := by
  rcases h.2.1.eq_or_eq_neg h'.2.1 with h1 | h1
  · exact Or.inl (coneCoefficient_injective h1)
  · exact Or.inr (coneCoefficient_injective (h1.trans (coneCoefficient_neg a).symm))

/-- The end is a complete cusp of the last structure exactly when the cone angle is `0`. -/
theorem isCuspEnd_iff (h : IsDeformationToCone m l a φ) : P.IsCuspEnd m l ↔ a = 0 := by
  constructor
  · intro hc
    rcases (hc.hasDehnSurgeryCoefficient h.2.1.isCuspGenerators).eq_or_eq_neg h.2.1 with h1 | h1
    · exact coneCoefficient_eq_infty_iff.1 h1
    · exact coneCoefficient_eq_infty_iff.1 (h1.trans (OnePoint.map_infty _))
  · exact h.2.2

/-- **The meridian rotates by `2πa`.** The holonomy of the meridian in the last structure is the
Möbius transformation of a matrix of `SL(2, ℂ)` with the trace `2 cos πa`, that is, with the
eigenvalues `exp (πia)` and `exp (-πia)`. For `a = 0` it is parabolic. -/
theorem exists_trace_eq (h : IsDeformationToCone m l a φ) (ha : a ≠ 0) :
    ∃ A : SpecialLinearGroup (Fin 2) ℂ, (∀ p, P.hol m p = A • p) ∧
      A.1.trace = exp (Real.pi * I * a) + exp (-(Real.pi * I * a)) := by
  obtain ⟨⟨u, v, -, -, hu1, hL⟩, -⟩ := id h
  obtain ⟨g, L, h1, h2, -⟩ := hL 1
  rw [φ.target] at h1
  obtain ⟨A, hA, ht⟩ := h1.exists_trace_eq (fun hc => ha ((isCuspEnd_iff h).1 hc)) 1 0
  refine ⟨A, by simpa using hA, ?_⟩
  rw [ht, Complex.exp_neg, Int.cast_one, Int.cast_zero, h2, hu1]
  congr 2 <;> ring_nf

/-- **Non-example: a closed manifold.** The complete structure of a closed manifold does not deform
to a cone structure: there is no end. -/
theorem not_isDeformationToCone_of_compactSpace [CompactSpace X] : ¬ IsDeformationToCone m l a φ :=
  fun h => DevelopingPair.not_hasDehnSurgeryCoefficient_of_compactSpace P m l _ h.2.1

/-- **The constant path.** At each cusp of a hyperbolic manifold of finite volume, the constant
path at the complete structure is a deformation to a cone structure for the angle `0`, and for no
other angle. -/
theorem isDeformationToCone_refl_iff {k : ℕ} (c : S.CuspBasis k) (i : Fin k) :
    IsDeformationToCone (c.meridian i) (c.longitude i) a (Path.refl S.developingPair) ↔ a = 0 := by
  constructor
  · exact fun h => (isCuspEnd_iff h).1 (c.isCuspEnd_developingPair i)
  · rintro rfl
    refine ⟨⟨0, 0, rfl, rfl, by simp, fun t => ⟨1, 0, ?_, rfl, rfl⟩⟩, ?_,
      fun _ => c.isCuspEnd_developingPair i⟩
    · exact (c.isComplexLength_developingPair_iff i).2 rfl
    · exact (c.hasDehnSurgeryCoefficient_developingPair_iff i).2 coneCoefficient_zero

end Deformation

/-! ### The model deformations of a cusp

Let the group of `S` consist of horizontal translations and be generated by the translations `m`
and `l` by `b` and `c`. The model deformation with the parameter `w` has the complex lengths `w b`
and `w c`, and it is joined to the complete structure by the model deformations with the parameters
`t w`. -/

section Cusp

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}
  (hΓ : ∀ γ ∈ S.Γ, ∃ c : ℂ, ∀ p : Hyperbolic.UpperHalfSpace,
    γ p = Hyperbolic.UpperHalfSpace.mk (p.z + c) p.t p.t_pos)
  {m l : S.Γ} {b c : ℂ}
  (hm : ∀ p : Hyperbolic.UpperHalfSpace,
    (m : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) p =
      Hyperbolic.UpperHalfSpace.mk (p.z + b) p.t p.t_pos)
  (hl : ∀ p : Hyperbolic.UpperHalfSpace,
    (l : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) p =
      Hyperbolic.UpperHalfSpace.mk (p.z + c) p.t p.t_pos)
  (h : LinearIndependent ℝ ![b, c])
  (hgen : ∀ γ ∈ S.Γ, γ ∈ Subgroup.closure
    {(m : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace),
      (l : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)})

include hm hl h hgen

/-- **All cone structures among the model deformations.** The path from the complete structure to
the model deformation with the parameter `w` ends at a cone structure in which the meridian rotates
by `2πa` exactly when `w b = ± 2πai`, that is, when the complex length of the meridian, the
translation by `b`, is the rotation by `2πa` for one of the directions of the axis. -/
theorem isDeformationToCone_cuspDeformationPath_iff (w : ℂ) (a : ℝ) :
    IsDeformationToCone m l a (DevelopingPair.cuspDeformationPath hΓ w) ↔
      w * b = 2 * Real.pi * a * I ∨ w * b = -(2 * Real.pi * a * I) := by
  have hb : b ≠ 0 := by
    rintro rfl
    exact one_ne_zero (LinearIndependent.pair_iff.1 h 1 0 (by simp)).1
  -- the path with the direction of the axis towards `∞`
  have key : ∀ a : ℝ, w * b = 2 * Real.pi * a * I →
      IsDeformationToCone m l a (DevelopingPair.cuspDeformationPath hΓ w) := by
    intro a ha
    refine ⟨⟨⟨fun t => (t : ℝ) * (w * b), by fun_prop⟩, ⟨fun t => (t : ℝ) * (w * c), by fun_prop⟩,
      by simp, by simp, by simpa using ha, fun t => ?_⟩, ?_⟩
    · obtain ⟨L, hL⟩ := DevelopingPair.exists_linearMap_apply_eq ((t : ℝ) * (w * b))
        ((t : ℝ) * (w * c))
      refine ⟨_, L, DevelopingPair.isComplexLength_cuspDeformationPath hΓ hm hl h hgen w t
        fun x y => ?_, by simpa using hL 1 0, by simpa using hL 0 1⟩
      rw [hL]
      ring
    · rcases eq_or_ne a 0 with rfl | h0
      · have hw : w = 0 := by simpa [hb] using ha
        subst hw
        rw [coneCoefficient_zero, DevelopingPair.cuspDeformation_zero]
        have hc := DevelopingPair.isCuspEnd_developingPair hm hl
        exact ⟨hc.hasDehnSurgeryCoefficient
          (CompleteStructure.isCuspGenerators_of_translations hm hl h hgen), fun _ => hc⟩
      · have h0' : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 h0
        have hw : w ≠ 0 := by
          rintro rfl
          rw [zero_mul, eq_comm] at ha
          simp [h0, Real.pi_ne_zero] at ha
        rw [coneCoefficient_of_ne_zero h0]
        refine ⟨DevelopingPair.hasDehnSurgeryCoefficient_cuspDeformation hΓ hm hl hw h hgen ?_,
          fun h => absurd h h0⟩
        rw [ha]
        push_cast
        field_simp
        ring
  constructor
  · rintro ⟨⟨u, v, -, -, hu1, hL⟩, -⟩
    obtain ⟨g, L, h1, h2, -⟩ := hL 1
    rw [Path.target] at h1
    rw [← hu1, ← h2]
    rcases eq_or_ne w 0 with rfl | hw
    · rw [DevelopingPair.cuspDeformation_zero] at h1
      obtain ⟨-, rfl⟩ := (DevelopingPair.isComplexLength_developingPair_iff hm hl).1 h1
      simp
    · rcases h1.eq_or_eq_neg_of_cuspDeformation hΓ hm hl hw h with e | e
      · exact Or.inl (by simp [e])
      · exact Or.inr (by simp [e])
  · rintro (h1 | h1)
    · exact key a h1
    · rw [← neg_neg a]
      exact isDeformationToCone_neg (key (-a) (by rw [h1]; push_cast; ring))

/-- **Full turns count.** In the model deformation in which the complex length of the meridian is
`4πi` the holonomy of the meridian is trivial, but the path ends at a cone structure only for the
angles `4π` and `-4π`, not for `0` or `2π`. -/
theorem isDeformationToCone_four_pi_iff {w : ℂ} (hw : w * b = 4 * Real.pi * I) (a : ℝ) :
    IsDeformationToCone m l a (DevelopingPair.cuspDeformationPath hΓ w) ↔ a = 2 ∨ a = -2 := by
  rw [isDeformationToCone_cuspDeformationPath_iff hΓ hm hl h hgen, hw]
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have e : ∀ x : ℝ, 4 * Real.pi * I = 2 * Real.pi * x * I ↔ x = 2 := by
    intro x
    constructor
    · intro hx
      have h1 : (x : ℂ) = 2 := by
        refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero hpi) I_ne_zero) ?_
        linear_combination -hx
      exact_mod_cast h1
    · rintro rfl
      push_cast
      ring
  refine or_congr (e a) ?_
  rw [show -(2 * Real.pi * a * I : ℂ) = 2 * Real.pi * (-a : ℝ) * I by push_cast; ring, e,
    neg_eq_iff_eq_neg]

/-- **Non-example: the longitude rotates.** A path to a structure in which the longitude rotates by
`2π`, with the coefficient `(0, 1)`, does not end at a cone structure in which the meridian rotates,
by any angle: the meridian translates along the axis. -/
theorem not_isDeformationToCone_of_longitude {w : ℂ} (hw : w * c = 2 * Real.pi * I) (a : ℝ) :
    ¬ IsDeformationToCone m l a (DevelopingPair.cuspDeformationPath hΓ w) := by
  rw [isDeformationToCone_cuspDeformationPath_iff hΓ hm hl h hgen]
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact two_pi_I_ne_zero (hw.symm.trans (zero_mul c))
  have hind := LinearIndependent.pair_iff.1 (linearIndependent_mul_left hw0 h)
  rintro (h1 | h1)
  · exact one_ne_zero (neg_eq_zero.1 (hind (-1) a (by rw [h1, hw]; simp; ring)).1)
  · exact one_ne_zero (hind 1 a (by rw [h1, hw]; simp; ring)).1

/-- **Non-example: not a cone structure.** The collar of the model deformation with the parameter
`w ≠ 0` is joined to the complete structure by a path along which the complex lengths of the
meridian and the longitude are `t w b` and `t w c`, as for the model deformation itself; but the end
of the collar is not developed onto a tube about a geodesic, and the path does not end at a cone
structure. -/
theorem not_isDeformationToCone_cuspCollarPath {w : ℂ} (hw : w ≠ 0) (a : ℝ) :
    (∀ t, ∃ (g : SpecialLinearGroup (Fin 2) ℂ) (L : ℝ × ℝ →ₗ[ℝ] ℂ),
      (DevelopingPair.cuspCollarPath hΓ w t).IsComplexLength m l g L ∧
        L (1, 0) = (t : ℝ) * (w * b) ∧ L (0, 1) = (t : ℝ) * (w * c)) ∧
    ¬ IsDeformationToCone m l a (DevelopingPair.cuspCollarPath hΓ w) := by
  refine ⟨fun t => ?_, fun hφ => ?_⟩
  · rw [DevelopingPair.cuspCollarPath_apply]
    obtain ⟨L, hL⟩ := DevelopingPair.exists_linearMap_apply_eq ((t : ℝ) * (w * b))
      ((t : ℝ) * (w * c))
    rcases eq_or_ne (t : ℝ) 0 with h0 | h0
    · refine ⟨1, 0, ?_, by simp [h0], by simp [h0]⟩
      rw [h0, ofReal_zero, zero_mul, DevelopingPair.cuspCollar_zero,
        DevelopingPair.cuspDeformation_zero,
        DevelopingPair.isComplexLength_developingPair_iff hm hl]
      exact ⟨CompleteStructure.isCuspGenerators_of_translations hm hl h hgen, rfl⟩
    · refine ⟨_, L, DevelopingPair.isComplexLength_cuspCollar hΓ hm hl
        (mul_ne_zero (ofReal_ne_zero.2 h0) hw) h hgen _ fun x y => ?_,
        by simpa using hL 1 0, by simpa using hL 0 1⟩
      rw [hL]
      ring
  · exact DevelopingPair.not_hasDehnSurgeryCoefficient_cuspCollar hΓ hm hl h one_ne_zero _ hφ.2.1

end Cusp

/-- **Example: every cone angle.** For every real `a` the complete structure of the model of a rank
two cusp, the orbit space of `H³` by the translations by `b` and `c`, deforms to a cone structure in
which the translation by `b` rotates by `2πa`. -/
theorem exists_isDeformationToCone_cuspModel {b c : ℂ} (h : LinearIndependent ℝ ![b, c]) (a : ℝ) :
    ∃ (P : DevelopingPair (cuspModel b c h).homeomorph)
      (φ : Path (cuspModel b c h).developingPair P),
      IsDeformationToCone (cuspModelMeridian b c h) (cuspModelLongitude b c h) a φ := by
  have hb : b ≠ 0 := by
    rintro rfl
    exact one_ne_zero (LinearIndependent.pair_iff.1 h 1 0 (by simp)).1
  exact ⟨_, _, (isDeformationToCone_cuspDeformationPath_iff
    (exists_forall_apply_eq_of_mem_cuspModel b c h) (fun p => translation_apply b p)
    (fun p => translation_apply c p) h (mem_closure_cuspModelMeridian_cuspModelLongitude b c h)
    (2 * Real.pi * a * I / b) a).2 (Or.inl (div_mul_cancel₀ _ hb))⟩

end Published5.ConeDeformationSanity
