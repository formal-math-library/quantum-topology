import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsShell.Cylinder
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.UnitBall
import Canon.Other.Proofs.TQFT.NonSemisimple.Pants

/-!
# The cylinder of a grading sphere lies planar in the shell

Placed between two round spheres about the origin, each level parametrised as the left sphere of
the shell, the cylinder of a grading sphere has its arcs on radii of the upper half plane. Along
an arc at a positive point the radius shrinks, and in the plane the changed coordinates are a
Möbius map, so the band of an arc is framed parallel to the plane as the graphs of pants are.
Below, the class is that of a function with negative real part, so it vanishes there.

## Main results

* `Canon.PantsShell.isPlanarIn_cylinderMap`
* `Canon.PantsShell.image_cylinderMap`
* `Canon.PantsShell.strandsAlong_cylinderMap`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace Canon.PantsShell

open RoundPants (leftCentre)
open DecoratedSurface (gradingSphere gradingPoint)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-! ### The plane -/

/-- The field to the left of a vector of the plane is a quarter turn of it. -/
private lemma planeFraming_slicePoint (q : ℂ) :
    planeFraming (slicePoint q) = slicePoint (Complex.I * q) := by
  ext i; fin_cases i <;> simp [planeFraming]

/-- A real factor goes out of a point of the plane. -/
private lemma slicePoint_real_mul (x : ℝ) (q : ℂ) : slicePoint (x * q) = x • slicePoint q := by
  rw [← Complex.real_smul, map_smul]

/-- A point of the left unit circle of the plane is not the point sent to infinity. -/
lemma left_ne {c : ℂ} (hc : ‖c‖ = 1) : -2 + c ≠ (√3 : ℝ) := fun e ↦ by
  have h := congrArg Complex.re e
  simp at h
  linarith [Complex.re_le_norm c, Real.sqrt_nonneg 3]

/-- The left sphere in the plane. -/
lemma leftShell_slicePoint (w : ℝ) {c : ℂ} (hc : ‖c‖ = 1) :
    leftShell w (slicePoint c) =
      Real.exp (w + sphereHeight) • slicePoint (toShellSlice (-2 + c)) := by
  rw [leftShell, ← toShell_slicePoint (left_ne hc)]
  congr 2
  ext i
  fin_cases i <;> simp [leftCentre_eq]

/-- On the left unit circle the Möbius map turns the outward direction into the radial one. -/
lemma exists_mobius_deriv {c : ℂ} (hc : ‖c‖ = 1) :
    ∃ κ : ℝ, 0 < κ ∧
      2 * √3 / (√3 - (-2 + c)) ^ 2 * c = (κ : ℂ) * toShellSlice (-2 + c) := by
  have hre := Complex.re_le_norm c
  rw [hc] at hre
  have hd : (√3 : ℂ) - (-2 + c) ≠ 0 := sub_ne_zero.2 (left_ne hc).symm
  have hk : (4 - 2 * c.re : ℝ) ≠ 0 := by linarith
  refine ⟨2 * √3 / (4 - 2 * c.re), div_pos (by positivity) (by linarith), ?_⟩
  have h1 : c.re ^ 2 + c.im ^ 2 = 1 := by
    rw [← one_pow 2, ← hc, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have h3 : (√3 : ℂ) ^ 2 = 3 := by exact_mod_cast sqrt_three_sq
  have key : (√3 + (-2 + c)) * (√3 - (-2 + c)) = c * ((4 - 2 * c.re : ℝ) : ℂ) := by
    have h4 : c * c - 2 * c.re * c + 1 = 0 := by
      apply Complex.ext <;> simp
      · linear_combination -h1
      · ring
    push_cast
    linear_combination h3 - h4
  have hkc : ((4 - 2 * c.re : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hk
  rw [toShellSlice, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
  field_simp
  linear_combination -key

/-- A marked point of a grading sphere is in the upper half of the circle, its vector clockwise. -/
lemma exists_gradingPoint_plane (m : Fin 3) :
    ∃ c : ℂ, ∃ v : ℝ, ‖c‖ = 1 ∧ 0 < c.im ∧ 0 < v ∧
      ((gradingPoint m).proj : E3) = slicePoint c ∧
      sphereIncl (gradingPoint m).proj (gradingPoint m).2 =
        v • slicePoint (-(Complex.I * c)) := by
  have h : slicePoint (sliceCoord ((gradingPoint m).proj : E3)) = (gradingPoint m).proj := by
    refine slicePoint_sliceCoord ?_
    rw [DecoratedSurface.coe_gradingPoint]; fin_cases m <;> simp
  refine ⟨_, ![8 / 5, 2, 8 / 5] m,
    by rw [← norm_slicePoint, h, norm_eq_of_mem_sphere], ?_, ?_, h.symm, ?_⟩
  · rw [sliceCoord_im, DecoratedSurface.coe_gradingPoint]; fin_cases m <;> simp
  · fin_cases m <;> norm_num
  · rw [BallArc.sphereIncl_gradingPoint, DecoratedSurface.coe_gradingPoint]
    ext i
    fin_cases m <;> fin_cases i <;> simp <;> norm_num

/-! ### The cylinder -/

variable {a b : ℝ}

/-- The differential of a level of the shell. -/
lemma differential_leftShell (w : ℝ) (p : UnitSphere 2) (v : EuclideanSpace ℝ (Fin 2)) :
    differential (𝓡 2) (𝓡 3) (fun x : UnitSphere 2 ↦ leftShell w x) p v =
      Real.exp (w + sphereHeight) • fderiv ℝ toShell (leftCentre + p) (sphereIncl p v) := by
  have : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hA : HasFDerivAt (leftShell w)
      (Real.exp (w + sphereHeight) • fderiv ℝ toShell (leftCentre + p)) (p : E3) :=
    (((contDiffAt_toShell (left_add_ne_focus (norm_eq_of_mem_sphere p))).differentiableAt
      (by simp)).hasFDerivAt.comp (p : E3) ((hasFDerivAt_id (p : E3)).const_add leftCentre)
      ).const_smul (Real.exp (w + sphereHeight))
  exact DFunLike.congr_fun (hA.hasMFDerivAt.comp p (f := (Subtype.val : UnitSphere 2 → E3))
    ((contMDiff_coe_sphere (m := ∞) (E := E3) (n := 2) p).mdifferentiableAt
      (by simp)).hasMFDerivAt).mfderiv v

/-- The parameter of the height along an arc: it falls at a positive point. -/
private def arcTime (s : Bool) (t : ℝ) : ℝ := if s then 1 - t else t

/-- The direction of an arc along the radii: towards the centre at a positive point. -/
private def arcSign (s : Bool) : ℝ := if s then -1 else 1

/-- Where the arcs of the cylinder lie, how they are framed and how they run. -/
private lemma strand_differentials (a b : ℝ) (k : ℤ) {r : ℕ} [r.AtLeastTwo]
    (i : Fin (gradingSphere r k).numPoints) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    let S := gradingSphere r k
    let w := shellHeight a b (arcTime (S.sign i) t)
    let q := cylinderMap a b
    q (S.strandBand i t).proj = leftShell w (Subtype.val (S.point i).proj) ∧
      differential (collarModel 2) (𝓡 3) q (S.strandBand i t).proj (S.strandBand i t).2 =
        differential (𝓡 2) (𝓡 3) (fun x : UnitSphere 2 ↦ leftShell w x) (S.point i).proj
          (S.strandVector i) ∧
      differential (collarModel 2) (𝓡 3) q (S.strandBand i t).proj
          (S.verticalGraph.velocity (.inr i) t) =
        (deriv (shellHeight a b) (arcTime (S.sign i) t) * arcSign (S.sign i)) •
          leftShell w (Subtype.val (S.point i).proj) := by
  intro S w q
  set x : UnitSphere 2 := (S.point i).proj
  have hcore : ∀ u ∈ Icc (0 : ℝ) 1, q (S.strandBand i u).proj =
      leftShell (shellHeight a b (arcTime (S.sign i) u)) (x : E3) := fun u hu ↦ by
    show leftShell (shellHeight a b (segmentHeight (S.sign i) u : Icc (0 : ℝ) 1)) (x : E3) = _
    rw [coe_segmentHeight _ hu]
    rfl
  refine ⟨hcore t ht, ?_, ?_⟩
  · have hg : MDifferentiableAt (𝓡 2) (collarModel 2)
        (fun y : UnitSphere 2 ↦ (y, segmentHeight (S.sign i) t)) x :=
      mdifferentiableAt_id.prodMk mdifferentiableAt_const
    have h := mfderiv_comp x
      ((contMDiff_cylinderMap a b).mdifferentiable (by simp) (x, segmentHeight (S.sign i) t)) hg
    rw [mfderiv_prod_left] at h
    rw [show w = shellHeight a b (segmentHeight (S.sign i) t : Icc (0 : ℝ) 1) by
      rw [coe_segmentHeight _ ht]; rfl, S.strandBand_vector i t, S.strandBand_proj i t]
    exact (DFunLike.congr_fun h (S.strandVector i)).symm
  · have hu := uniqueDiffOn_Icc (zero_lt_one (α := ℝ)) t ht
    have hcc : MDifferentiableWithinAt 𝓘(ℝ) (collarModel 2)
        (fun u ↦ (S.strandBand i u).proj) (Icc 0 1) t :=
      (((Bundle.contMDiff_proj (IB := collarModel 2)
        (TangentSpace (collarModel 2) : S.Tube → Type _)).comp_contMDiffOn
        (S.contMDiffOn_strandBand i)) t ht).mdifferentiableWithinAt (by simp)
    have h := mfderiv_comp_mfderivWithin t
      ((contMDiff_cylinderMap a b).mdifferentiable (by simp) _) hcc hu.uniqueMDiffWithinAt
    set g : ℝ → E3 := fun u ↦ leftShell (shellHeight a b (arcTime (S.sign i) u)) (x : E3)
    have hg : HasDerivAt g
        ((deriv (shellHeight a b) (arcTime (S.sign i) t) * arcSign (S.sign i)) • g t) t := by
      have ht₀ : HasDerivAt (arcTime (S.sign i)) (arcSign (S.sign i)) t := by
        cases S.sign i
        · rw [show arcTime false = fun u ↦ u from funext fun u ↦ if_neg (by simp),
            show arcSign false = 1 from if_neg (by simp)]
          exact hasDerivAt_id' t
        · rw [show arcTime true = fun u ↦ 1 - u from funext fun u ↦ if_pos rfl,
            show arcSign true = -1 from if_pos rfl]
          exact (hasDerivAt_id' t).const_sub 1
      have hh := ((((contDiff_shellHeight a b).differentiable (by simp)
        (arcTime (S.sign i) t)).hasDerivAt.comp t ht₀).add_const sphereHeight).exp.smul_const
          (toShell (leftCentre + (x : E3)))
      refine hh.congr_deriv ?_
      simp only [g, leftShell, smul_smul, comp_apply]
      congr 1
      ring
    rw [mfderivWithin_congr (f := g) (f₁ := q ∘ fun u ↦ (S.strandBand i u).proj)
      hcore (hcore t ht), mfderivWithin_eq_fderivWithin] at h
    refine (DFunLike.congr_fun h (1 : ℝ)).symm.trans ?_
    show fderivWithin ℝ g (Icc 0 1) t (1 : ℝ) = _
    exact fderivWithin_derivWithin.trans (hg.hasDerivWithinAt.derivWithin hu)

/-- An arc of the cylinder at a height: colour, framed point, and the ray of its velocity, radial
towards the centre at a positive point. -/
def laneStrand {r : ℕ} [r.AtLeastTwo] (k : ℤ) (i : Fin (gradingSphere r k).numPoints) (w : ℝ) :
    UnrolledWeightModule r × TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ×
      Set (EuclideanSpace ℝ (Fin 3)) :=
  ((gradingSphere r k).colour i,
    ⟨leftShell w (Subtype.val ((gradingSphere r k).point i).proj),
      differential (𝓡 2) (𝓡 3) (fun x : UnitSphere 2 ↦ leftShell w x)
        ((gradingSphere r k).point i).proj ((gradingSphere r k).strandVector i)⟩,
    (fun a : ℝ ↦ a • ((if (gradingSphere r k).sign i then -1 else 1 : ℝ) •
      leftShell w (Subtype.val ((gradingSphere r k).point i).proj))) '' Ioi 0)

/-- What the arcs of the cylinder cover in space: the arcs at every height between the two. So
two cylinders agree where their heights overlap. -/
theorem strandsAlong_cylinderMap (hab : a + 1 / 16 ≤ b) (k : ℤ) {r : ℕ} [r.AtLeastTwo] :
    (gradingSphere r k).identityCylinder.graph.strandsAlong (𝓡 3) (cylinderMap a b) univ =
      {q | ∃ i, ∃ w ∈ Icc a b, q = laneStrand k i w} := by
  have key : ∀ (i : Fin (gradingSphere r k).numPoints) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
      (((gradingSphere r k).colour i, ⟨cylinderMap a b ((gradingSphere r k).strandBand i t).proj,
          differential (collarModel 2) (𝓡 3) (cylinderMap a b)
            ((gradingSphere r k).strandBand i t).proj
            ((gradingSphere r k).strandBand i t).2⟩,
        (fun c : ℝ ↦ c • differential (collarModel 2) (𝓡 3) (cylinderMap a b)
          ((gradingSphere r k).strandBand i t).proj
            ((gradingSphere r k).verticalGraph.velocity (.inr i) t)) '' Ioi 0) :
          UnrolledWeightModule r × TangentBundle (𝓡 3) E3 × Set E3) =
        laneStrand k i (shellHeight a b (arcTime ((gradingSphere r k).sign i) t)) := fun i t ht ↦ by
    obtain ⟨hp, hb, hv⟩ := strand_differentials a b k i ht
    have hd : 0 < deriv (shellHeight a b) (arcTime ((gradingSphere r k).sign i) t) :=
      deriv_shellHeight_pos hab _
    refine Prod.ext rfl (Prod.ext (Bundle.TotalSpace.ext hp (heq_of_eq hb)) ?_)
    ext y
    simp only [laneStrand, mem_image, mem_Ioi]
    constructor
    · rintro ⟨c, hc, rfl⟩
      refine ⟨c * deriv (shellHeight a b) (arcTime ((gradingSphere r k).sign i) t),
        mul_pos hc hd, ?_⟩
      rw [hv]
      simp only [arcSign, smul_smul, mul_assoc]
    · rintro ⟨c, hc, rfl⟩
      refine ⟨c / deriv (shellHeight a b) (arcTime ((gradingSphere r k).sign i) t),
        div_pos hc hd, ?_⟩
      rw [hv]
      simp only [arcSign, smul_smul, ← mul_assoc, div_mul_cancel₀ _ hd.ne']
  ext q
  constructor
  · rintro ⟨e | i, t, ht, -, rfl⟩
    · exact Fin.elim0 e
    have hmem : arcTime ((gradingSphere r k).sign i) t ∈ Icc (0 : ℝ) 1 := by
      rcases ht with ⟨h0, h1⟩
      unfold arcTime
      split_ifs <;> constructor <;> linarith
    have hm := (strictMono_shellHeight hab).monotone
    exact ⟨i, _, ⟨(shellHeight_zero a b).symm.trans_le (hm hmem.1),
      (hm hmem.2).trans_eq (shellHeight_one a b)⟩, key i t ht⟩
  · rintro ⟨i, w, hw, rfl⟩
    obtain ⟨u, hu, rfl⟩ := intermediate_value_Icc zero_le_one
      (contDiff_shellHeight a b).continuous.continuousOn
      (show w ∈ Icc (shellHeight a b 0) (shellHeight a b 1) by
        rwa [shellHeight_zero, shellHeight_one])
    have ht : arcTime ((gradingSphere r k).sign i) u ∈ Icc (0 : ℝ) 1 := by
      rcases hu with ⟨h0, h1⟩
      unfold arcTime
      split_ifs <;> constructor <;> linarith
    have hinv : arcTime ((gradingSphere r k).sign i) (arcTime ((gradingSphere r k).sign i) u) =
        u := by
      unfold arcTime
      split_ifs <;> ring
    refine ⟨.inr i, arcTime ((gradingSphere r k).sign i) u, ht, mem_univ _, ?_⟩
    have h := key i _ ht
    rw [hinv] at h
    exact h.symm

/-- Below the plane on the left sphere the height is not positive. -/
private lemma two_nonpos_of_leftShell (w : ℝ) {v : E3} (hv : ‖v‖ = 1)
    (h : leftShell w v 2 ≤ 0) : v 2 ≤ 0 := by
  by_contra h'
  have hN : 0 < ‖leftCentre + v - focus‖ ^ 2 :=
    pow_pos (norm_pos_iff.2 (sub_ne_zero.2 (left_add_ne_focus hv))) 2
  have e : leftShell w v 2 =
      Real.exp (w + sphereHeight) * (2 * √3 / ‖leftCentre + v - focus‖ ^ 2 * v 2) := by
    simp [leftShell, toShell, middle, flip_apply]
    simp [focus, leftCentre_eq]
  have : 0 < leftShell w v 2 := by
    rw [e]
    exact mul_pos (Real.exp_pos _) (mul_pos (div_pos (by positivity) hN) (not_le.1 h'))
  linarith

/-- The image of the arcs: the points of the levels over the marked points. -/
theorem image_cylinderMap (hab : a + 1 / 16 ≤ b) (k : ℤ) (r : ℕ) [r.AtLeastTwo] :
    cylinderMap a b '' (gradingSphere r k).identityCylinder.graph.image =
      {y | ∃ w ∈ Icc a b, ∃ p ∈ (gradingSphere r k).points, leftShell w p.1 = y} := by
  ext y
  constructor
  · rintro ⟨q, hq, rfl⟩
    have hm := (strictMono_shellHeight hab).monotone
    exact ⟨_, ⟨(shellHeight_zero a b).symm.trans_le (hm q.2.2.1),
      (hm q.2.2.2).trans_eq (shellHeight_one a b)⟩, q.1,
      (gradingSphere r k).mem_image_verticalGraph.1 hq, rfl⟩
  · rintro ⟨w, hw, p, hp, rfl⟩
    obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc zero_le_one
      (contDiff_shellHeight a b).continuous.continuousOn
      (show w ∈ Icc (shellHeight a b 0) (shellHeight a b 1) by
        rwa [shellHeight_zero, shellHeight_one])
    exact ⟨(p, ⟨t, ht⟩), (gradingSphere r k).mem_image_verticalGraph.2 hp, rfl⟩

/-- The cylinder of a grading sphere lies planar in the shell between two heights. -/
theorem isPlanarIn_cylinderMap (hab : a + 1 / 16 ≤ b) (k : ℤ) {r : ℕ} [r.AtLeastTwo] :
    (gradingSphere r k).identityCylinder.IsPlanarIn
      {y : E3 | ‖y‖ ∈ Icc (Real.exp a) (Real.exp b)} (cylinderMap a b) := by
  set S := gradingSphere r k with hS
  refine ⟨contMDiff_cylinderMap a b, injective_cylinderMap hab,
    injective_differential_cylinderMap hab, isOrientationPreserving_cylinderMap hab,
    range_cylinderMap hab, ?_, ?_, ?_⟩
  · rintro ⟨x, s⟩ hx
    obtain ⟨i, rfl⟩ := S.mem_image_verticalGraph.1 hx
    obtain ⟨c, -, hc, him, -, hp, -⟩ :=
      exists_gradingPoint_plane ((DecoratedSurface.gradingSlots k).get i)
    set x : E3 :=
      ((gradingPoint ((DecoratedSurface.gradingSlots k).get i)).proj : E3)
    show leftShell (shellHeight a b s) x 1 = 0 ∧ 0 < leftShell (shellHeight a b s) x 2
    rw [show x = slicePoint c from hp, leftShell_slicePoint _ hc]
    have hN : 0 < Complex.normSq ((√3 : ℂ) - (-2 + c)) :=
      Complex.normSq_pos.2 (sub_ne_zero.2 (left_ne hc).symm)
    refine ⟨by simp, ?_⟩
    rw [PiLp.smul_apply, slicePoint_two, smul_eq_mul]
    refine mul_pos (Real.exp_pos _) ?_
    have e : (toShellSlice (-2 + c)).im =
        2 * √3 * c.im / Complex.normSq ((√3 : ℂ) - (-2 + c)) := by
      simp [toShellSlice, Complex.div_im]
      ring
    rw [e]
    positivity
  · rintro (e | i) t ht
    · exact Fin.elim0 e
    obtain ⟨c, v, hc, -, hv, hp, hvec⟩ :=
      exists_gradingPoint_plane ((DecoratedSurface.gradingSlots k).get i)
    obtain ⟨κ, hκ, hmob⟩ := exists_mobius_deriv hc
    obtain ⟨-, hband, hvel⟩ := strand_differentials a b k i (t := t) ht
    have hd : 0 < deriv (shellHeight a b) (arcTime (S.sign i) t) := deriv_shellHeight_pos hab _
    set d := deriv (shellHeight a b) (arcTime (S.sign i) t)
    set E := Real.exp (shellHeight a b (arcTime (S.sign i) t) + sphereHeight) with hE
    set η := toShellSlice (-2 + c) with hη
    refine ⟨v * κ / d, by positivity, hband.trans ?_⟩
    show _ = (v * κ / d) • planeFraming (differential (collarModel 2) (𝓡 3) (cylinderMap a b)
      (S.strandBand i t).proj (S.verticalGraph.velocity (.inr i) t))
    set P := gradingPoint ((DecoratedSurface.gradingSlots k).get i)
    let w : EuclideanSpace ℝ (Fin 2) := P.2
    let σ : ℝ := if S.sign i then 1 else -1
    rw [hvel]
    refine (differential_leftShell _ _ _).trans ?_
    show E • fderiv ℝ toShell (leftCentre + (P.proj : E3)) (sphereIncl P.proj (σ • w)) =
      (v * κ / d) • planeFraming ((d * arcSign (S.sign i)) •
        leftShell (shellHeight a b (arcTime (S.sign i) t)) (P.proj : E3))
    rw [show sphereIncl P.proj (σ • w) = σ • v • slicePoint (-(Complex.I * c)) from
        ((sphereIncl P.proj).map_smul σ w).trans (congrArg (σ • ·) hvec),
      smul_smul σ, show leftCentre + (P.proj : E3) = slicePoint (-2 + c) by
        rw [hp]
        ext j; fin_cases j <;> simp [leftCentre_eq],
      hp, leftShell_slicePoint _ hc, map_smul, fderiv_toShell_slicePoint (left_ne hc),
      smul_smul, smul_smul, ← slicePoint_real_mul, ← hE, ← hη, ← slicePoint_real_mul,
      planeFraming_slicePoint, ← slicePoint_real_mul]
    congr 1
    rw [show -(Complex.I * c) = -Complex.I * c by ring, mul_left_comm _ (-Complex.I), hmob]
    have hσ : arcSign (S.sign i) = -σ := by simp only [arcSign, σ]; split_ifs <;> norm_num
    have hd' : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hd.ne'
    rw [hσ]
    push_cast
    field_simp
  · intro p q γ hp hq hγ
    refine (RelativeCohomologyOne.pathValue_map _ _ γ _ _ S.omega).trans ?_
    set δ := γ.map S.tubeProjection.continuous
    show DecoratedSurface.turnDegree r
      (logIncrement (DecoratedSurface.gradingUnit k) (Hurewicz.pathSimplex δ) 0 1) = 0
    have hends : S.tubeProjection p = S.tubeProjection q := by
      obtain ⟨i, hi⟩ := S.mapsTo_tubeProjection hp
      obtain ⟨j, hj⟩ := S.mapsTo_tubeProjection hq
      exact Subtype.ext (hi.symm.trans hj)
    have hneg : ∀ t, (DecoratedSurface.gradingUnit k (δ t) : ℂ).re < 0 := fun t ↦ by
      have h2 := two_nonpos_of_leftShell _ (norm_eq_of_mem_sphere (γ t).1.1) (hγ t)
      show (DecoratedSurface.gradingFunction (γ t).1.1).re < 0
      simp [DecoratedSurface.gradingFunction]
      linarith
    have hslit : ∀ u, -(DecoratedSurface.gradingUnit k (Hurewicz.pathSimplex δ u) : ℂ) ∈
        Complex.slitPlane := fun u ↦ by
      refine Complex.mem_slitPlane_iff.2 (.inl ?_)
      rw [Complex.neg_re, neg_pos]
      exact hneg _
    rw [logIncrement_eq (DecoratedSurface.gradingUnit k) (Hurewicz.pathSimplex δ)
      ⟨fun u ↦ Complex.log (-(DecoratedSurface.gradingUnit k (Hurewicz.pathSimplex δ u) : ℂ))
          + Real.pi * Complex.I,
        ((((continuous_subtype_val.comp (DecoratedSurface.gradingUnit k).continuous).comp
          (Hurewicz.pathSimplex δ).continuous).neg).clog hslit).add continuous_const⟩
      fun u ↦ by
        show Complex.exp (_ + _) = _
        rw [Complex.exp_add, Complex.exp_pi_mul_I,
          Complex.exp_log (Complex.slitPlane_ne_zero (hslit u)), mul_neg_one, neg_neg]
        rfl]
    refine (congrArg _ (sub_eq_zero.2 ?_)).trans (map_zero _)
    show Complex.log (-(DecoratedSurface.gradingUnit k
        (Hurewicz.pathSimplex δ (simplexVertex (1 : Fin 2))) : ℂ)) + _ =
      Complex.log (-(DecoratedSurface.gradingUnit k
        (Hurewicz.pathSimplex δ (simplexVertex (0 : Fin 2))) : ℂ)) + _
    rw [show Hurewicz.pathSimplex δ (simplexVertex (1 : Fin 2)) =
        Hurewicz.pathSimplex δ (simplexVertex (0 : Fin 2)) by
      simp [Hurewicz.pathSimplex, simplexVertex]
      exact hends.symm]

end Canon.PantsShell

end
