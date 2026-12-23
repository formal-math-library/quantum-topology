/-
Tests for point pushing by homeomorphisms: the comparison with smooth point pushes, the group
law, boundary points, and the pushes around the middle circle of the annulus.
-/
import Canon.Surface.Homeotopy.Push
import Canon.Surface.Homeotopy.Sanity
import Canon.Surface.PointPush
import Canon.Lemmas.Surface.HomeotopyExamples
import Canon.Lemmas.Surface.PointPush.Basic

/-!
# Tests for `Surface.HomeoMod.IsPush`

* A smooth point push is a push; the identity is a push along the trivial class; pushes
  multiply in the order of the product of the fundamental group, and inverses go along inverse
  classes.
* At a boundary point only the trivial class has a push.
* On the annulus the spin by `m` turns about the middle point is the push along the loop going
  `m` times around the middle circle, and along no other multiple of that loop: the direction
  of the loop and the start at the identity both matter.
-/

noncomputable section

namespace Surface.HomeotopyPushSanity

open scoped Manifold ContDiff
open Set Surface.HomeotopyExamples Surface.HomeotopySanity

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) (x : S)

/-- The constant family pushes along the trivial class to the identity class. -/
theorem isPush_one_one : HomeoMod.IsPush o x 1 1 :=
  ⟨fun _ => 1, continuous_snd, fun _ => one_mem _, rfl, one_mem _, Path.refl x, fun _ => rfl,
    rfl, rfl⟩

/-- A smooth point push is a push: forgetting smoothness keeps the loop and the direction. -/
theorem isPush_of_isPointPush (f : diffeoGroup o {x}) {γ : FundamentalGroup S x}
    (h : Mod.IsPointPush o x γ (QuotientGroup.mk f)) :
    HomeoMod.IsPush o x γ (QuotientGroup.mk ⟨f, diffeoGroup_subset_homeoGroup o _ f.2⟩) := by
  obtain ⟨F, hF, hFs, hF0, h1, q, hq, hφ, hγ⟩ := h
  refine ⟨fun t => F t, hFs.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
    continuous_snd), fun t => mem_fixing_of_mem_diffeoGroup (hF t), ?_,
    ?_, q, fun t => hq t, ?_, hγ⟩
  · simpa using hF0
  · simpa using diffeoGroup_subset_homeoGroup o _ h1
  · obtain ⟨φ, hφ'⟩ := exists_monoidHom_mod o {x}
    have h2 := (hφ' ⟨F 1, h1⟩).symm.trans ((congrArg φ hφ).trans (hφ' f))
    simpa using h2

/-- Pushes multiply: dragging around a loop of class `γ` and then around one of class `γ'` is a
push along `γ' * γ`, the first loop traversed first, with the product of the classes. -/
theorem isPush_mul {γ γ' : FundamentalGroup S x} {φ φ' : HomeoMod o {x}}
    (h : HomeoMod.IsPush o x γ φ) (h' : HomeoMod.IsPush o x γ' φ') :
    HomeoMod.IsPush o x (γ' * γ) (φ' * φ) := by
  obtain ⟨F, hFc, hFb, hF0, h1, q, hq, rfl, rfl⟩ := h
  obtain ⟨L, hLc, hLb, hL0, l1, q', hq', rfl, rfl⟩ := h'
  let fst : unitInterval → unitInterval := fun t => projIcc 0 1 zero_le_one (2 * (t : ℝ))
  let snd : unitInterval → unitInterval := fun t => projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1)
  have hF1 : F 1 x = x := by simpa using (hq 1).symm
  refine ⟨fun t => L (snd t) * F (fst t), ?_, fun t => mul_mem (hLb _) (hFb _), ?_, ?_,
    q.trans q', fun t => ?_, ?_, ?_⟩
  · refine hLc.comp ((?_ : Continuous fun p : unitInterval × S => snd p.1).prodMk
      (hFc.comp ((?_ : Continuous fun p : unitInterval × S => fst p.1).prodMk continuous_snd)))
    · exact continuous_projIcc.comp (by fun_prop)
    · exact continuous_projIcc.comp (by fun_prop)
  · have e1 : snd 0 = 0 := by simp [snd]
    have e2 : fst 0 = 0 := by simp [fst]
    simp [e1, e2, hF0, hL0]
  · have e1 : snd 1 = 1 := projIcc_of_right_le _ (by norm_num)
    have e2 : fst 1 = 1 := projIcc_of_right_le _ (by norm_num)
    simpa [e1, e2] using mul_mem l1 h1
  · rw [Path.trans_apply]
    split_ifs with ht
    · have e1 : snd t = 0 := projIcc_of_le_left _ (by linarith)
      rw [hq]
      simp only [e1, hL0, one_mul]
      congr 2
      exact (projIcc_val zero_le_one ⟨2 * (t : ℝ), _⟩).symm
    · push Not at ht
      have e2 : fst t = 1 := projIcc_of_right_le _ (by linarith)
      rw [hq']
      simp only [e2, Homeomorph.mul_apply, hF1]
      congr 2
      exact (projIcc_val zero_le_one ⟨2 * (t : ℝ) - 1, _⟩).symm
  · have e1 : snd 1 = 1 := projIcc_of_right_le _ (by norm_num)
    have e2 : fst 1 = 1 := projIcc_of_right_le _ (by norm_num)
    simp only [e1, e2]
    rfl
  · rw [FundamentalGroup.fromPath_mk_trans]

/-- The inverse of a push along `γ` is a push along the inverse class, the class of the reversed
loop. -/
theorem isPush_inv {γ : FundamentalGroup S x} {φ : HomeoMod o {x}}
    (h : HomeoMod.IsPush o x γ φ) : HomeoMod.IsPush o x γ⁻¹ φ⁻¹ := by
  obtain ⟨F, hFc, hFb, hF0, h1, q, hq, rfl, rfl⟩ := h
  have hx : (F 1)⁻¹ x = x := ((mem_homeoGroup_singleton_iff o x _).1 (inv_mem h1)).2
  refine ⟨fun t => F (unitInterval.symm t) * (F 1)⁻¹, ?_,
    fun t => mul_mem (hFb _) (inv_mem (hFb 1)), by simp, ?_, q.symm, fun t => ?_, ?_, rfl⟩
  · exact hFc.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
      ((F 1).symm.continuous.comp continuous_snd))
  · simpa [hF0] using inv_mem h1
  · change q (unitInterval.symm t) = F (unitInterval.symm t) ((F 1)⁻¹ x)
    rw [hx, hq]
  · simp only [unitInterval.symm_one, hF0, one_mul]
    rfl

/-- Forgetting the marked point kills the push of a smooth isotopy: the isotopy itself joins
its end to the identity. -/
theorem forget_eq_one_of_isPointPush (f : diffeoGroup o {x}) {γ : FundamentalGroup S x}
    (h : Mod.IsPointPush o x γ (QuotientGroup.mk f)) :
    HomeoMod.forget o {x} (QuotientGroup.mk ⟨f, diffeoGroup_subset_homeoGroup o _ f.2⟩) = 1 := by
  obtain ⟨φ, hφ'⟩ := exists_monoidHom_mod o {x}
  obtain ⟨F, hF, hFs, hF0, h1, q, -, hφ, -⟩ := h
  rw [← (hφ' ⟨F 1, h1⟩).symm.trans ((congrArg φ hφ).trans (hφ' f)), HomeoMod.forget_mk,
    mk_eq_one_iff]
  have h2 : SmoothIsotopicThrough I (diffeoGroup o ∅) (F 0) (F 1) := ⟨F, hF, hFs, rfl, rfl⟩
  obtain ⟨G, g0, g1, hG⟩ := Homeomorph.isotopicThrough_iff.1 h2.isotopicThrough.symm
  exact Homeomorph.isotopicThrough_iff.2 ⟨G, g0, fun p => (g1 p).trans (by rw [hF0]),
    fun t => (hG t).imp fun _ hk => ⟨diffeoGroup_subset_homeoGroup o _ hk.1, hk.2⟩⟩

omit [IsManifold I ∞ S] in
/-- At a boundary point only the trivial class has a push: the families fix the point. -/
theorem eq_one_of_isPush_boundary [IsManifold I 1 S] (o : Manifold.Orientation I S)
    (hx : x ∈ I.boundary S) {γ : FundamentalGroup S x} {φ : HomeoMod o {x}}
    (h : HomeoMod.IsPush o x γ φ) : γ = 1 := by
  obtain ⟨F, -, hFb, -, -, q, hq, -, rfl⟩ := h
  have e : q = Path.refl x := by
    ext t
    rw [hq t, hFb t x hx]
    rfl
  rw [e]
  rfl

end General

section Annulus

open Surface.AnnulusSpin

variable (o : Manifold.Orientation ((𝓡 1).prod (𝓡∂ 1)) (Circle × Icc (0 : ℝ) 1))

/-- The class of the loop going `k` times around the middle circle. -/
def coreClass (k : ℤ) : FundamentalGroup (Circle × Icc (0 : ℝ) 1) mid :=
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (coreLoop k))

/-- The spin by `m` turns about the middle point is the push along the loop going `m` times
around the middle circle. -/
theorem isPush_spin (m : ℤ) :
    HomeoMod.IsPush o mid (coreClass m) (QuotientGroup.mk ⟨_, spin_mem o m⟩) := by
  refine ⟨fun t => spin ((t : ℝ) * m), ?_,
    fun t p hp => rotation_apply_of_mem_boundary ?_ ?_ hp, ?_, ?_, coreLoop m, fun t => ?_, ?_,
    rfl⟩
  · have := contDiff_bump.continuous
    simp only [spin_apply]
    fun_prop
  · change Circle.exp (2 * Real.pi * ((t : ℝ) * m) * bump 0) = 1
    rw [bump_of_le (by norm_num), mul_zero, Circle.exp_zero]
  · change Circle.exp (2 * Real.pi * ((t : ℝ) * m) * bump 1) = 1
    rw [bump_of_ge (by norm_num), mul_zero, Circle.exp_zero]
  · simp [HomeotopyExamples.spin_zero]
  · simpa using spin_mem o m
  · rw [coreLoop_apply, spin_apply]
    refine Prod.ext ?_ rfl
    change Circle.exp _ = 1 * Circle.exp _
    rw [one_mul]
    congr 1
    simp only [mid, bump_half]
    ring
  · simp

/-- The spin by `m` turns is the push along no other multiple of the middle loop: the angle
swept by the marked point is the angle swept by the arc to it at the end. -/
theorem eq_of_isPush_spin {k m : ℤ}
    (h : HomeoMod.IsPush o mid (coreClass k) (QuotientGroup.mk ⟨_, spin_mem o m⟩)) : k = m := by
  obtain ⟨F, hFc, hFb, hF0, h1, q, hq, hφ, hγ⟩ := h
  obtain ⟨b, hb, eb⟩ := exists_lift ⟨fun r => (q (projIcc 0 1 zero_le_one r)).1,
    continuous_fst.comp (q.continuous.comp continuous_projIcc)⟩
  obtain ⟨d, hd, ed⟩ := exists_lift ⟨fun s => (F 1 (arc s)).1,
    continuous_fst.comp ((F 1).continuous.comp continuous_arc)⟩
  have e1 := track_eq_arc (G := fun p => F p.1 p.2) hFc (fun p => by simp [hF0])
    (fun r => hFb r foot foot_mem_boundary) hb hd
    (fun r => by simpa [hq] using eb r) (fun s => by simpa using ed s)
  have e2 := track_eq_of_homotopic (FundamentalGroup.fromPath_mk_eq_iff.1 hγ) hb eb
  obtain ⟨G, g0, g1, hG⟩ := Homeomorph.isotopicThrough_iff.1 (HomeoMod.mk_eq_mk_iff.1 hφ)
  choose l hl hlG using hG
  have e3 := arc_eq_of_homotopy (G := G) G.continuous
    (fun r => by rw [← hlG]; exact apply_eq_of_mem_boundary o (hl r) foot_mem_boundary)
    (fun r => by rw [← hlG]; exact ((mem_homeoGroup_singleton_iff o mid _).1 (hl r)).2)
    (φ := ⟨fun t => 2 * Real.pi * m * bump t, continuous_const.mul contDiff_bump.continuous⟩)
    (fun p => g1 p) hd (fun s => by rw [g0]; exact ed s)
  simp only [ContinuousMap.coe_mk, bump_half,
    bump_of_le (show (0 : ℝ) ≤ 1 / 6 by norm_num)] at e3
  have h4 : (2 * Real.pi) * (k : ℝ) = 2 * Real.pi * m := by linarith
  exact_mod_cast mul_left_cancel₀ (by positivity) h4

/-- Dragging once around the middle circle is not the identity class. -/
theorem not_isPush_core_one : ¬ HomeoMod.IsPush o mid (coreClass 1) 1 := fun h => by
  have e : (1 : HomeoMod o {mid}) = QuotientGroup.mk ⟨_, spin_mem o 0⟩ := by
    refine (QuotientGroup.mk_one _).symm.trans (congrArg _ (Subtype.ext ?_))
    simp [HomeotopyExamples.spin_zero]
  rw [e] at h
  exact one_ne_zero (eq_of_isPush_spin o h)

/-- The full twist supported in the band `1/6 ≤ t ≤ 1/3` below the marked point. -/
def lowerTwist : Circle × Icc (0 : ℝ) 1 ≃ₜ Circle × Icc (0 : ℝ) 1 :=
  AnnulusSpin.rotation ⟨fun t => 2 * Real.pi * Real.smoothTransition (6 * t - 1), by fun_prop⟩

/-- The full twist supported in the band `2/3 ≤ t ≤ 5/6` above the marked point, turning in the
same direction. -/
def upperTwist : Circle × Icc (0 : ℝ) 1 ≃ₜ Circle × Icc (0 : ℝ) 1 :=
  AnnulusSpin.rotation
    ⟨fun t => 2 * Real.pi * (1 - Real.smoothTransition (5 - 6 * t)), by fun_prop⟩

/-- Both twists are members with the middle point marked. -/
theorem twists_mem : lowerTwist ∈ homeoGroup o {mid} ∧ upperTwist ∈ homeoGroup o {mid} := by
  constructor <;>
    refine (mem_homeoGroup_singleton_iff o mid _).2 ⟨⟨homeomorphPreserves_of_mem
      (rotation_mem_orientationPreserving o ?_), fun p hp => rotation_apply_of_mem_boundary ?_ ?_ hp,
      image_empty _⟩, ?_⟩
  · exact contDiff_const.mul (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const))
  · simp [Real.smoothTransition.zero_of_nonpos]
  · norm_num [Real.smoothTransition.one_of_one_le, Circle.exp_two_pi]
  · norm_num [lowerTwist, AnnulusSpin.rotation_apply, mid, Real.smoothTransition.one_of_one_le,
      Circle.exp_two_pi]
  · exact contDiff_const.mul (contDiff_const.sub (Real.smoothTransition.contDiff.comp
      (contDiff_const.sub (contDiff_const.mul contDiff_id))))
  · norm_num [Real.smoothTransition.one_of_one_le]
  · norm_num [Real.smoothTransition.zero_of_nonpos, Circle.exp_two_pi]
  · norm_num [upperTwist, AnnulusSpin.rotation_apply, mid, Real.smoothTransition.one_of_one_le]

/-- A simple loop is pushed by two twists: the push once around the middle circle is the twist
along a parallel circle on one side of the point times the inverse of the twist along one on
the other side. -/
theorem isPush_twists :
    HomeoMod.IsPush o mid (coreClass 1)
      ((QuotientGroup.mk ⟨_, (twists_mem o).1⟩ : HomeoMod o {mid}) *
        (QuotientGroup.mk ⟨_, (twists_mem o).2⟩ : HomeoMod o {mid})⁻¹) := by
  have h := isPush_spin o 1
  have e : lowerTwist * upperTwist⁻¹ = spin ((1 : ℤ) : ℝ) := by
    rw [lowerTwist, upperTwist, rotation_inv, ← rotation_add, spin_eq_rotation]
    congr 1
    ext t
    change 2 * Real.pi * Real.smoothTransition (6 * t - 1) +
        -(2 * Real.pi * (1 - Real.smoothTransition (5 - 6 * t))) =
      2 * Real.pi * ((1 : ℤ) : ℝ) * bump t
    rw [Int.cast_one, mul_one, bump]
    rcases le_total t (1 / 2) with ht | ht
    · rw [Real.smoothTransition.one_of_one_le (x := 5 - 6 * t) (by linarith)]
      ring
    · rw [Real.smoothTransition.one_of_one_le (x := 6 * t - 1) (by linarith)]
      ring
  have e' : (⟨_, (twists_mem o).1⟩ * (⟨_, (twists_mem o).2⟩ : homeoGroup o {mid})⁻¹ :
      homeoGroup o {mid}) = ⟨_, spin_mem o 1⟩ := Subtype.ext e
  have hc := congrArg (QuotientGroup.mk' (Homeomorph.isotopicToOne (homeoGroup o {mid}))) e'
  rw [map_mul, map_inv] at hc
  exact hc.symm ▸ h

end Annulus

end Surface.HomeotopyPushSanity

end
