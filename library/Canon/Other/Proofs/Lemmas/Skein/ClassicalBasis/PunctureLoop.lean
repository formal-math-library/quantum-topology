import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.PunctureStates
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.ValueReductions
import Canon.Other.Proofs.Lemmas.Topology.Plane.JordanSchoenflies
import Mathlib.Analysis.Complex.Isometry

/-!
# A small loop round a puncture

The union of a diagram without crossings with a small loop round a puncture has twice the value of
the diagram: resolved, the crossings with the strands that end at the puncture give two twisted
copies of the diagram, and all other states contain an arc at the puncture around an empty disc.
-/

noncomputable section

open Set Filter Real Metric Topology
open scoped Manifold ContDiff

namespace Canon.MarkedSurface

open CurveDiagram

variable {S : MarkedSurface} {Q : PunctureChart S} {ε η a R : ℝ} {m : ℕ}

/-- A corner of polar coordinates is the image of a planar window, up to an exchange of the
coordinates. -/
lemma exists_cornerWindow (hη : 0 < η) (hε : 3 * η < ε) (hπ : 3 * η < π) (k : ℤ) :
    ∃ φ, IsPlanarWindow S φ ∧ φ 0 = cornerMap Q ε η a k 0 ∧
      ∀ P : Set (EuclideanSpace ℝ (Fin 2)), (∀ p, swapPlane p ∈ P ↔ p ∈ P) →
        φ '' P = cornerMap Q ε η a k '' P := by
  set G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun p =>
    polarPlane (ε + η * Skein.Torus.squash (p 1)) (k * a + η * Skein.Torus.squash (p 0)) with hG
  have hco : ∀ i : Fin 2, ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 2) => p i := fun i =>
    contDiff_euclidean.1 contDiff_id i
  have hGs : ContDiff ℝ ∞ G := contDiff_polarPlane
    (contDiff_const.add (contDiff_const.mul (Skein.Torus.contDiff_squash.comp (hco 1))))
    (contDiff_const.add (contDiff_const.mul (Skein.Torus.contDiff_squash.comp (hco 0))))
  have hr : ∀ x, 0 < ε + η * Skein.Torus.squash x := fun x => by
    nlinarith [(abs_lt.1 (Skein.Torus.squash_abs_lt x)).1]
  have hG0 : ∀ p, G p ≠ 0 := fun p h => by
    have := congrArg (‖·‖) h
    simp only [hG, norm_polarPlane, norm_zero] at this
    exact (abs_pos.2 (hr (p 1)).ne').ne' this
  have himm : ∀ p, Function.Injective (fderiv ℝ G p) := fun p => by
    refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
    have hline : HasDerivAt (fun t : ℝ => p + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add p
    have h1 := ((hGs.differentiable (by simp) (p + (0 : ℝ) • w)).hasFDerivAt).comp_hasDerivAt 0
      hline
    have hs : ∀ i : Fin 2, HasDerivAt (fun t : ℝ => Skein.Torus.squash ((p + t • w) i))
        (deriv Skein.Torus.squash (p i) * w i) 0 := fun i => by
      have hi : HasDerivAt (fun t : ℝ => p i + t * w i) (w i) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (w i)).const_add (p i)
      have := ((Skein.Torus.contDiff_squash.differentiable (by simp)
        (p i + 0 * w i)).hasDerivAt).comp (0 : ℝ) hi
      simpa [Function.comp_def] using this
    have h2 := hasDerivWithinAt_polarPlane (((hs 1).const_mul η).const_add ε).hasDerivWithinAt
      (((hs 0).const_mul η).const_add ((k : ℝ) * a)).hasDerivWithinAt (s := univ)
    rw [hasDerivWithinAt_univ] at h2
    have he := h1.unique h2
    simp only [zero_smul, add_zero] at he
    rw [hw] at he
    by_contra hne
    refine polarPlane_velocity_ne_zero ?_ he.symm
    rcases eq_or_ne (w 1) 0 with h | h
    · refine .inr (mul_ne_zero (hr _).ne' (mul_ne_zero hη.ne' (mul_ne_zero
        (Skein.Torus.deriv_squash_pos _).ne' fun h0 => hne ?_)))
      ext i
      fin_cases i <;> simp [h, h0]
    · exact .inl (mul_ne_zero hη.ne' (mul_ne_zero (Skein.Torus.deriv_squash_pos _).ne' h))
  have hψ : ∀ z, Function.Injective (mfderiv (𝓡 2) (𝓡∂ 2) (Q.toFun ∘ G) z) := fun z => by
    rw [mfderiv_comp z ((Q.contMDiff _).mdifferentiableAt (by simp))
      (hGs.contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
    exact (Q.injective_mfderiv _).comp (himm z)
  have hinj : Function.Injective (Q.toFun ∘ G) := fun p q h => by
    obtain ⟨h1, n, h2⟩ := (polarPlane_eq_iff (hr _) (hr _).le).1 (Q.injective h)
    have e1 := Skein.Torus.squash_injective (mul_left_cancel₀ hη.ne' (add_left_cancel h1))
    have a0 := abs_lt.1 (Skein.Torus.squash_abs_lt (p 0))
    have b0 := abs_lt.1 (Skein.Torus.squash_abs_lt (q 0))
    have hn : n = 0 := by
      have u1 : (n : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; nlinarith
      have u2 : ((-1 : ℤ) : ℝ) < n := by push_cast; nlinarith
      rw [Int.cast_lt] at u1 u2
      omega
    rw [hn, Int.cast_zero, zero_mul, add_zero] at h2
    have e0 := Skein.Torus.squash_injective (mul_left_cancel₀ hη.ne' (add_left_cancel h2))
    ext i
    fin_cases i
    exacts [e0.symm, e1]
  have hcm : cornerMap Q ε η a k = Q.toFun ∘ G := rfl
  rw [hcm]
  rcases isPlanarWindow_or_swap (Q.contMDiff.comp hGs.contMDiff) hinj hψ
    fun z => ⟨Q.isInteriorPoint _, Q.notMem_marked (hG0 z)⟩ with h | h
  · exact ⟨_, h, rfl, fun P _ => rfl⟩
  · refine ⟨_, h, ?_, fun P hP => ?_⟩
    · show Q.toFun (G (swapPlane 0)) = Q.toFun (G 0)
      congr 2
      ext i
      fin_cases i <;> simp [swapPlane]
    · rw [image_comp]
      congr 1
      refine subset_antisymm ?_ fun p hp => ⟨swapPlane p, (hP p).2 hp, swapPlane_swapPlane p⟩
      rintro _ ⟨p, hp, rfl⟩
      exact (hP p).2 hp

lemma swapPlane_mem_modelSquare (p : EuclideanSpace ℝ (Fin 2)) :
    swapPlane p ∈ modelSquare ↔ p ∈ modelSquare := by
  simp only [modelSquare, mem_ofPred_eq, Fin.forall_fin_two]
  simp [swapPlane, and_comm]

lemma swapPlane_mem_shape_inter (b : Option Bool) (p : EuclideanSpace ℝ (Fin 2)) :
    swapPlane p ∈ b.elim crossingShape smoothingShape ∩ modelSquare ↔
      p ∈ b.elim crossingShape smoothingShape ∩ modelSquare := by
  refine and_congr ?_ (swapPlane_mem_modelSquare p)
  rcases b with _ | _ | _
  · simp [crossingShape, swapPlane, or_comm]
  · simp only [Option.elim_some, smoothingShape_false, smoothingShapeB, mem_ofPred_eq, swapPlane]
    simp only [Canon.planePoint, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [mul_comm (p 1), show (p 1 - p 0) ^ 2 = (p 0 - p 1) ^ 2 by ring]
  · simp only [Option.elim_some, smoothingShape_true, smoothingShapeA, mem_ofPred_eq, swapPlane]
    simp only [Canon.planePoint, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [mul_comm (p 1), add_comm (p 1)]

lemma range_polar_eq_sphere (hε : 0 ≤ ε) : range (Q.polar ε) = Q.toFun '' sphere 0 ε := by
  refine subset_antisymm (range_subset_iff.2 fun θ => Q.polar_mem_sphere hε θ) ?_
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨θ, -, hθ⟩ := exists_eq_polarPlane z
  exact ⟨θ, by rw [PunctureChart.polar, ← mem_sphere_zero_iff_norm.1 hz, ← hθ]⟩

namespace CurveDiagram

variable {H D : CurveDiagram S}

/-- A diagram without crossings in which an arc bounds an empty disc has the value zero. -/
lemma crossinglessValue_eq_zero_of_boundsDisc {i : Fin D.numCurves} (hi : D.isArc i = true)
    (h : D.BoundsDisc i 0) : D.crossinglessValue = 0 := by
  classical
  rw [crossinglessValue, Finset.prod_eq_zero (Finset.mem_univ i) (by simp [curveFactor, hi, h]),
    Finsupp.single_zero]

/-- The points of a diagram with straight equally spaced pieces in the ball are those of the
rays. -/
lemma IsStraight.image_inter_ball {eq : Fin m ≃ H.EndsAt (Q.toFun 0)}
    {ℓ σ : H.EndsAt (Q.toFun 0) → ℝ}
    (hst : H.IsStraight Q R ℓ σ fun e => 2 * π * (eq.symm e : ℕ) / m) (hm0 : 0 < m)
    (hm : (m : ℝ) * a = 2 * π) :
    H.image ∩ Q.toFun '' ball 0 R = ⋃ k : ℤ, (fun r => Q.polar r (k * a)) '' Ico 0 R := by
  have hang : ∀ i : Fin m, 2 * π * (i : ℕ) / m = (i : ℕ) * a := fun i => by
    rw [← hm]
    field_simp
  have hcurve : ∀ e, ∀ u ∈ Icc 0 (ℓ e),
      H.endCurve e.1 u = Q.polar (σ e * u) ((eq.symm e : ℕ) * a) := fun e u hu => by
    rw [← hang, PunctureChart.polar, ← hst.endPath_eq e u hu]
    exact (Q.coords.left_inv (hst.mem_range e u hu)).symm
  apply subset_antisymm
  · rintro _ ⟨hx, z, hz, rfl⟩
    obtain ⟨i, t, ht, he⟩ := mem_image.1 hx
    obtain ⟨e, rfl, u, hu, rfl⟩ := hst.exists_piece i t ht ⟨z, hz, he.symm⟩
    have hσu : σ e * u < R := hst.radius e ▸ mul_lt_mul_of_pos_left hu.2 (hst.speed_pos e)
    exact mem_iUnion.2 ⟨(eq.symm e : ℕ), σ e * u, ⟨mul_nonneg (hst.speed_pos e).le hu.1, hσu⟩,
      by rw [← he]; exact_mod_cast (hcurve e u (Ico_subset_Icc_self hu)).symm⟩
  · intro x hx
    obtain ⟨k, r, hr, rfl⟩ := mem_iUnion.1 hx
    set j : Fin m := ⟨(k % m).toNat, by
      have := Int.emod_lt_of_pos k (show (0 : ℤ) < m by omega)
      have := Int.emod_nonneg k (show (m : ℤ) ≠ 0 by omega)
      omega⟩ with hj'
    have hj : ((j : ℕ) : ℤ) = k % m := by
      simp [hj', Int.toNat_of_nonneg (Int.emod_nonneg k (show (m : ℤ) ≠ 0 by omega))]
    have hk : ((j : ℕ) : ℝ) + (k / (m : ℤ) : ℤ) * m = k := by
      have h := Int.emod_add_mul_ediv k m
      rw [← hj, mul_comm] at h
      exact_mod_cast h
    have hpolar : Q.polar r ((k : ℝ) * a) = Q.polar r ((j : ℕ) * a) := by
      rw [PunctureChart.polar, PunctureChart.polar,
        ← polarPlane_add_int_mul r ((j : ℕ) * a) (k / (m : ℤ)), ← hm, ← hk]
      congr 2
      ring
    simp only [hpolar]
    have hσ := hst.speed_pos (eq j)
    have hu : r / σ (eq j) ∈ Icc 0 (ℓ (eq j)) :=
      ⟨div_nonneg hr.1 hσ.le, by rw [div_le_iff₀ hσ]; linarith [hr.2, hst.radius (eq j)]⟩
    have hc := hcurve (eq j) _ hu
    rw [mul_div_cancel₀ _ hσ.ne', Equiv.symm_apply_apply] at hc
    exact ⟨hc ▸ apply_mem_image _
      (orient_mem_paramDomain _ ⟨hu.1, by linarith [hu.2, hst.lt_half (eq j)]⟩),
      mem_image_of_mem _ (by simpa [abs_of_nonneg hr.1] using hr.2)⟩

/-- A diagram with the loop between two corners as an arc apart from the rest has the value
zero. -/
lemma crossinglessValue_eq_zero_of_cornerLoop (hD : D.IsCrossingless) (hη : 0 < η) (hε : η < ε)
    (ha : 2 * η ≤ a) (haπ : a ≤ π) {j : ℤ} {F : Set S.carrier} (hF : IsClosed F)
    (hsub : cornerLoop Q ε η a j ⊆ D.image) (hdisj : Disjoint (cornerLoop Q ε η a j) F)
    (hcov : D.image ⊆ cornerLoop Q ε η a j ∪ F) : D.crossinglessValue = 0 := by
  set g : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun τ => polarPlane (loopRadius ε η a τ) (j * a + twistAngle η a τ) with hg
  have hgc : Continuous g := by
    have h := (contDiff_polarPlane (X := ℝ × ℝ) contDiff_fst contDiff_snd).continuous
    exact h.comp (continuous_loopRadius.prodMk
      (continuous_const.add contDiff_twistAngle.continuous))
  have hends : loopRadius ε η a (-ε) = 0 ∧ loopRadius ε η a (a + ε) = 0 := by
    constructor
    · rw [loopRadius_of_le hη ha (by linarith), twistAngle_eq_zero hη ha (by linarith)]
      ring
    · rw [loopRadius_of_ge hη ha (by linarith), twistAngle_eq_right hη ha (by linarith)]
      ring
  have hg0 : g (-ε) = 0 ∧ g (a + ε) = 0 := by simp [hg, hends.1, hends.2]
  have hpos : ∀ τ ∈ Ioo (-ε) (a + ε), 0 < loopRadius ε η a τ :=
    fun τ hτ => loopRadius_pos hη hε ha hτ
  have hgne : ∀ τ ∈ Ioo (-ε) (a + ε), g τ ≠ 0 := fun τ hτ h => by
    have := congrArg (‖·‖) h
    simp only [hg, norm_polarPlane, norm_zero, abs_eq_zero] at this
    linarith [hpos τ hτ]
  have hinj : InjOn g (Ico (-ε) (a + ε)) := by
    intro x hx y hy h
    rcases hx.1.eq_or_lt with hx0 | hx0 <;> rcases hy.1.eq_or_lt with hy0 | hy0
    · exact hx0.symm.trans hy0
    · exact absurd (by rw [← h, ← hx0]; exact hg0.1) (hgne y ⟨hy0, hy.2⟩)
    · exact absurd (by rw [h, ← hy0]; exact hg0.1) (hgne x ⟨hx0, hx.2⟩)
    obtain ⟨hr, n, hn⟩ :=
      (polarPlane_eq_iff (hpos x ⟨hx0, hx.2⟩) (hpos y ⟨hy0, hy.2⟩).le).1 h
    have bx := twistAngle_mem_Icc (τ := x) hη ha
    have hb := twistAngle_mem_Icc (τ := y) hη ha
    obtain rfl : n = 0 := by
      have u1 : (n : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; nlinarith [bx.1, hb.2, pi_pos]
      have u2 : ((-1 : ℤ) : ℝ) < n := by push_cast; nlinarith [bx.2, hb.1, pi_pos]
      rw [Int.cast_lt] at u1 u2
      omega
    simp only [Int.cast_zero, zero_mul, add_zero, add_right_inj] at hn
    have hmid : ∀ z w, z ≤ a / 2 → a / 2 ≤ w → twistAngle η a z = twistAngle η a w →
        z = a / 2 ∧ w = a / 2 := by
      intro z w hz hw e
      rw [twistAngle_of_le hη ha hz, twistAngle_of_ge hη ha hw] at e
      have key : ∀ v, v ≤ a / 2 → η * turnProfile (v / η) ≤ a / 2 ∧
          (a / 2 ≤ η * turnProfile (v / η) → v = a / 2) := fun v hv => by
        rcases le_or_gt (1 / 2) (v / η) with h' | h'
        · rw [turnProfile_eq_self h', mul_div_cancel₀ _ hη.ne']
          exact ⟨hv, fun h => le_antisymm hv h⟩
        · have := turnProfile_lt_one (x := v / η) (by linarith)
          exact ⟨by nlinarith, fun h => by nlinarith⟩
      obtain ⟨k1, k1'⟩ := key z hz
      obtain ⟨k2, k2'⟩ := key (a - w) (by linarith)
      exact ⟨k1' (by linarith), by linarith [k2' (by linarith)]⟩
    rcases le_total x (a / 2) with h1 | h1 <;> rcases le_total y (a / 2) with h2 | h2
    · rw [loopRadius_of_le hη ha h1, loopRadius_of_le hη ha h2] at hr
      linarith
    · obtain ⟨e1, e2⟩ := hmid x y h1 h2 hn.symm
      rw [e1, e2]
    · obtain ⟨e1, e2⟩ := hmid y x h2 h1 hn
      rw [e1, e2]
    · rw [loopRadius_of_ge hη ha h1, loopRadius_of_ge hη ha h2] at hr
      linarith
  set K := cornerLoop Q ε η a j
  have hK : K = (fun τ => Q.toFun (g τ)) '' Ioo (-ε) (a + ε) := rfl
  have hQg : Continuous fun τ => Q.toFun (g τ) := Q.contMDiff.continuous.comp hgc
  have hclosure : closure K = (fun τ => Q.toFun (g τ)) '' Icc (-ε) (a + ε) := by
    rw [hK]
    refine subset_antisymm (closure_minimal (image_mono Ioo_subset_Icc_self)
      (isCompact_Icc.image hQg).isClosed) ?_
    rw [← closure_Ioo (show -ε ≠ a + ε by linarith)]
    exact image_closure_subset_closure_image hQg
  have hnm : ∀ x ∈ K, x ∉ S.marked := by
    rintro _ ⟨τ, hτ, rfl⟩
    exact Q.notMem_marked (hgne τ hτ)
  obtain ⟨i, hi, -⟩ := hD.exists_component_eq (K := K) (U := Fᶜ)
    (hK ▸ isPreconnected_Ioo.image _ hQg.continuousOn)
    (hK ▸ (nonempty_Ioo.2 (by linarith)).image _) (fun x hx => ⟨hsub hx, hnm x hx⟩)
    (by
      rintro x ⟨hx, hxm⟩
      obtain ⟨τ, hτ, rfl⟩ := hclosure.le hx
      rcases hτ.1.eq_or_lt with h | h
      · exact absurd (by simpa [← h, hg0.1] using Q.zero_mem_marked) hxm
      rcases hτ.2.eq_or_lt with h' | h'
      · exact absurd (by simpa [h', hg0.2] using Q.zero_mem_marked) hxm
      · exact hK ▸ mem_image_of_mem _ ⟨h, h'⟩)
    hF.isOpen_compl (fun x hx => disjoint_left.1 hdisj hx)
    fun x hx => (hcov hx.1).resolve_right hx.2
  rw [hclosure] at hi
  have harc : D.isArc i = true := by
    rcases hA : D.isArc i with _ | _
    · obtain ⟨t, -, ht⟩ := hi.ge ⟨-ε, left_mem_Icc.2 (by linarith), rfl⟩
      refine absurd ?_ (D.isTransverse.notMem_marked (i := i) (t := t) (by simp [hA, innerDomain]))
      simpa [ht, hg0.1] using Q.zero_mem_marked
    · rfl
  refine crossinglessValue_eq_zero_of_boundsDisc harc ?_
  -- the loop as a Jordan curve
  let e := Complex.orthonormalBasisOneI.repr
  have : Fact (0 < a + 2 * ε) := ⟨by linarith⟩
  set L : AddCircle (a + 2 * ε) → ℂ := AddCircle.liftIco (a + 2 * ε) (-ε) (e.symm ∘ g)
  have hper : -ε + (a + 2 * ε) = a + ε := by ring
  have hLc : Continuous L := AddCircle.liftIco_continuous
    (by simp [hper, hg0.1, hg0.2]) (e.symm.continuous.comp hgc).continuousOn
  have hLi : Function.Injective L := fun x y h => by
    obtain ⟨x, rfl⟩ := (AddCircle.equivIco (a + 2 * ε) (-ε)).symm.surjective x
    obtain ⟨y, rfl⟩ := (AddCircle.equivIco (a + 2 * ε) (-ε)).symm.surjective y
    simp only [L, AddCircle.liftIco, Function.comp_apply, Equiv.apply_symm_apply,
      Set.domRestrict_apply] at h
    exact congrArg _ (Subtype.ext (hinj (hper ▸ x.2) (hper ▸ y.2) (e.symm.injective h)))
  have hLr : range L = e.symm '' (g '' Icc (-ε) (a + ε)) := by
    rw [← image_comp]
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      obtain ⟨x, rfl⟩ := (AddCircle.equivIco (a + 2 * ε) (-ε)).symm.surjective x
      exact ⟨x, Ico_subset_Icc_self (hper ▸ x.2), by simp [L, AddCircle.liftIco]⟩
    · rintro _ ⟨τ, hτ, rfl⟩
      rcases hτ.2.eq_or_lt with h | h
      · refine ⟨((-ε : ℝ) : AddCircle (a + 2 * ε)), ?_⟩
        simp only [L]
        rw [AddCircle.liftIco_coe_apply ⟨le_rfl, by linarith⟩, h]
        simp [hg0.1, hg0.2]
      · exact ⟨(τ : AddCircle (a + 2 * ε)),
          AddCircle.liftIco_coe_apply ⟨hτ.1, by rw [hper]; exact h⟩⟩
  set C := AddCircle.homeomorphCircle (show a + 2 * ε ≠ 0 by linarith)
  obtain ⟨F', hF'c, hF'i, hF'b, -, -, -, -⟩ := exists_jordan_disc
    (γ := L ∘ C.symm) (hLc.comp C.symm.continuous) (hLi.comp C.symm.injective)
  rw [C.symm.surjective.range_comp, hLr] at hF'b
  refine ⟨fun z => Q.toFun (e (F' z)), ?_, ?_, ?_⟩
  · have : CompactSpace (closedBall (0 : ℂ) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
    exact ((Q.contMDiff.continuous.comp (e.continuous.comp hF'c.domRestrict)).isClosedEmbedding
      fun x y h => Subtype.ext (hF'i x.2 y.2 (e.injective (Q.injective h)))).isEmbedding
  · rw [hi]
    have hcirc : Subtype.val '' {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} = sphere 0 1 := by
      ext w
      exact ⟨fun ⟨z, hz, he⟩ => by simpa [← he] using hz,
        fun hw => ⟨⟨w, sphere_subset_closedBall hw⟩, by simpa using hw, rfl⟩⟩
    rw [show (fun z : closedBall (0 : ℂ) 1 => Q.toFun (e (F' z))) =
      (fun w => Q.toFun (e w)) ∘ F' ∘ Subtype.val from rfl, image_comp, image_comp, hcirc, hF'b,
      ← image_comp, ← image_comp]
    exact image_congr fun τ _ => by simp
  · refine (ncard_eq_zero).2 (eq_empty_iff_forall_notMem.2 ?_)
    rintro _ ⟨⟨z, hz, rfl⟩, hm⟩
    have h0 : e (F' z) = 0 := Q.injective (Q.range_inter_marked.le ⟨mem_range_self _, hm⟩)
    obtain ⟨w, hw, hwe⟩ := hF'b.ge ⟨0, ⟨-ε, left_mem_Icc.2 (by linarith), hg0.1⟩, map_zero _⟩
    have : F' z = F' w := by rw [hwe]; exact e.injective (h0.trans (map_zero _).symm)
    have := hF'i z.2 (sphere_subset_closedBall hw) this
    rw [mem_sphere_zero_iff_norm, ← this] at hw
    exact absurd hw (ne_of_lt hz)

end CurveDiagram

open CurveDiagram

namespace CrossingCalculus

variable (hS : CrossingCalculus S) {H C : CurveDiagram S}
include hS

/-- A small circle round a puncture without strands doubles the value. -/
lemma value_union_circle_of_isEmpty {ℓ σ θ : H.EndsAt (Q.toFun 0) → ℝ}
    (hst : H.IsStraight Q R ℓ σ θ) [IsEmpty (H.EndsAt (Q.toFun 0))] (hH : H.IsCrossingless)
    (hS₁ : ¬S.HasOncePuncturedSphereComponent) (hε : 0 < ε) (hεR : ε < R)
    (hC : C.image = Q.toFun '' sphere 0 ε) (h : H.IsInGeneralPosition C) :
    h.union.value = (2 : ℤ) • H.crossinglessValue := by
  have hball : Disjoint H.image (Q.toFun '' ball 0 R) := disjoint_left.2 fun x hx hb => by
    obtain ⟨i, t, ht, rfl⟩ := mem_image.1 hx
    obtain ⟨e, -⟩ := hst.exists_piece i t ht hb
    exact isEmptyElim e
  let e := Complex.orthonormalBasisOneI.repr
  have hcirc : (fun z : closedBall (0 : ℂ) 1 => Q.toFun (ε • e z)) '' {z | ‖(z : ℂ)‖ = 1} =
      C.image := by
    rw [hC]
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine mem_image_of_mem _ ?_
      rw [mem_sphere_zero_iff_norm, norm_smul, e.norm_map, Real.norm_eq_abs, abs_of_pos hε,
        show ‖(z : ℂ)‖ = 1 from hz, mul_one]
    · rintro ⟨w, hw, rfl⟩
      have hn : ‖e.symm (ε⁻¹ • w)‖ = 1 := by
        rw [e.symm.norm_map, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hε,
          mem_sphere_zero_iff_norm.1 hw, inv_mul_cancel₀ hε.ne']
      refine ⟨⟨_, mem_closedBall_zero_iff.2 hn.le⟩, hn, ?_⟩
      show Q.toFun (ε • e (e.symm (ε⁻¹ • w))) = _
      rw [e.apply_symm_apply, smul_inv_smul₀ hε.ne']
  have hCH : Disjoint C.image H.image := by
    rw [hC]
    exact hball.symm.mono_left (image_mono (sphere_subset_ball hεR))
  have hrem : IsLoopRemoval 1 h.union H := by
    refine ⟨fun z => Q.toFun (ε • e z), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have : CompactSpace (closedBall (0 : ℂ) 1) :=
        isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
      exact ((Q.contMDiff.continuous.comp
        ((e.continuous.comp continuous_subtype_val).const_smul ε)).isClosedEmbedding
        fun x y hxy => Subtype.ext (e.injective
          (smul_right_injective _ hε.ne' (Q.injective hxy)))).isEmbedding
    · rw [hcirc, h.image_union]
      exact subset_union_right
    · rw [hcirc, hC]
      rintro _ ⟨z, hz, rfl⟩
      refine ⟨Q.isInteriorPoint z, Q.notMem_marked fun h0 => ?_⟩
      rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hz
      exact hε.ne hz
    · rw [h.image_union, hC, disjoint_left]
      rintro _ ⟨z, hz, rfl⟩ (hx | ⟨w, hw, he⟩)
      · refine disjoint_left.1 hball hx (mem_image_of_mem _ ?_)
        rw [mem_ball_zero_iff, norm_smul, e.norm_map, Real.norm_eq_abs, abs_of_pos hε]
        exact lt_of_le_of_lt (mul_le_of_le_one_right hε.le (le_of_lt hz)) hεR
      · rw [Q.injective he, mem_sphere_zero_iff_norm, norm_smul, e.norm_map, Real.norm_eq_abs,
          abs_of_pos hε] at hw
        have hz' : ‖(z : ℂ)‖ < 1 := hz
        nlinarith
    · have : (fun z : closedBall (0 : ℂ) 1 => Q.toFun (ε • e z)) '' {z | ‖(z : ℂ)‖ < 1} ∩
          (S.marked : Set S.carrier) = {Q.toFun 0} := by
        refine subset_antisymm ?_ ?_
        · rintro _ ⟨⟨z, -, rfl⟩, hm⟩
          exact Q.range_inter_marked.le ⟨mem_range_self _, hm⟩
        · rintro _ rfl
          exact ⟨⟨⟨0, by simp⟩, by simp, by simp⟩, Q.zero_mem_marked⟩
      rw [this, ncard_singleton]
    · rw [hcirc, h.image_union, union_sdiff_right, hCH.symm.sdiff_eq_left]
  rw [hS.value_eq_of_isLoopRemoval_one hS₁ hrem, value_of_isCrossingless hH]

/-- A small circle round a puncture with straight equally spaced strands doubles the value. -/
lemma value_union_circle_of_straight {eq : Fin m ≃ H.EndsAt (Q.toFun 0)}
    {ℓ σ : H.EndsAt (Q.toFun 0) → ℝ}
    (hst : H.IsStraight Q R ℓ σ fun e => 2 * π * (eq.symm e : ℕ) / m) (hH : H.IsCrossingless)
    (hm0 : 0 < m) (hε : 0 < ε) (hεR : ε < R / 3)
    (hC : C.image = Q.toFun '' sphere 0 ε) (h : H.IsInGeneralPosition C) :
    h.union.value = (2 : ℤ) • H.crossinglessValue := by
  classical
  set a := 2 * π / m with ha
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  have hm : (m : ℝ) * a = 2 * π := by rw [ha]; field_simp
  have ha0 : 0 < a := by rw [ha]; exact div_pos two_pi_pos hmR
  set η := min (ε / 4) (a / 8) with hηdef
  have hη : 0 < η := lt_min (by linarith) (by linarith)
  have hη1 : η ≤ ε / 4 := min_le_left _ _
  have hη2 : η ≤ a / 8 := min_le_right _ _
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm0
  have ha2 : a ≤ 2 * π := by rw [ha]; exact div_le_self two_pi_pos.le hm1
  have hηε : η < ε := by linarith
  have hηa : 2 * η ≤ a := by linarith
  have hR : ε + η < R / 2 := by linarith
  choose φ hwin hφ0 hφimg using
    exists_cornerWindow (S := S) (Q := Q) (a := a) hη (show 3 * η < ε by linarith)
      (show 3 * η < π by linarith [pi_pos])
  have hsq : ∀ k, φ k '' modelSquare = cornerMap Q ε η a k '' modelSquare :=
    fun k => hφimg k _ swapPlane_mem_modelSquare
  have hshape : ∀ k b, φ k '' (smoothingShape b ∩ modelSquare) =
      cornerMap Q ε η a k '' (smoothingShape b ∩ modelSquare) :=
    fun k b => hφimg k _ (swapPlane_mem_shape_inter (some b))
  set Out := H.image \ Q.toFun '' ball 0 R
  have hU : h.union.image = Out ∪ raysAndCircle Q ε a R := by
    rw [h.image_union, hC, raysAndCircle, range_polar_eq_sphere hε.le,
      ← hst.image_inter_ball hm0 hm, ← union_assoc, sdiff_union_inter]
  have hsqball : ∀ k, cornerMap Q ε η a k '' modelSquare ⊆ Q.toFun '' ball 0 R := by
    rintro k _ ⟨p, hp, rfl⟩
    rw [cornerMap_of_mem hp]
    refine mem_image_of_mem _ ?_
    have hv := abs_lt.1 (hp 1)
    rw [mem_ball_zero_iff, norm_polarPlane, abs_lt]
    constructor <;> nlinarith
  have hpolar0 : ∀ k : ℤ, cornerMap Q ε η a k 0 = Q.polar ε (k * a) := fun k => by
    rw [cornerMap_of_mem zero_mem_modelSquare]
    simp
  -- the corners
  have hfin : ∀ f : ℤ → Set S.carrier, (∀ k n : ℤ, f (k + n * m) = f k) →
      ⋃ j : Fin m, f (j : ℕ) = ⋃ k, f k := fun f hf => by
    refine subset_antisymm (iUnion_subset fun j => subset_iUnion f _) (iUnion_subset fun k => ?_)
    have h1 := Int.emod_nonneg k (show (m : ℤ) ≠ 0 by omega)
    have h2 := Int.emod_lt_of_pos k (show (0 : ℤ) < m by omega)
    refine subset_iUnion_of_subset ⟨(k % m).toNat, by omega⟩ ?_
    show f k ⊆ f (((k % m).toNat : ℕ) : ℤ)
    rw [Int.toNat_of_nonneg h1, ← hf (k % m) (k / m), mul_comm, Int.emod_add_mul_ediv]
  have hwindow : ∀ k, h.union.IsCrossingWindow (φ k) := by
    intro k
    refine ⟨hwin k, ?_⟩
    rw [hsq, show φ k '' (crossingShape ∩ modelSquare) =
      cornerMap Q ε η a k '' (crossingShape ∩ modelSquare) from
        hφimg k _ (swapPlane_mem_shape_inter none), hU]
    apply subset_antisymm
    · rintro x ⟨hx, p, hp, rfl⟩
      refine ⟨p, ⟨?_, hp⟩, rfl⟩
      rcases hx with hx | hx
      · exact absurd (hsqball k ⟨p, hp, rfl⟩) hx.2
      rw [cornerMap_of_mem hp] at hx
      have hu := abs_lt.1 (hp 0)
      have hv := abs_lt.1 (hp 1)
      have hr : 0 < ε + η * p 1 := by nlinarith
      rcases hx with hx | ⟨θ, hθ⟩
      · obtain ⟨n, r, hr', he⟩ := mem_iUnion.1 hx
        obtain ⟨-, q, hq⟩ := (Q.polar_eq_iff hr hr'.1).1 he.symm
        rw [← hm] at hq
        have hN : (((n - k - q * m : ℤ)) : ℝ) * a = η * p 0 := by
          push_cast
          linear_combination hq
        have u1 : ((n - k - q * m : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by push_cast at hN ⊢; nlinarith
        have u2 : ((-1 : ℤ) : ℝ) < ((n - k - q * m : ℤ) : ℝ) := by push_cast at hN ⊢; nlinarith
        rw [Int.cast_lt] at u1 u2
        rw [show n - k - q * m = 0 by omega, Int.cast_zero, zero_mul] at hN
        show p 0 * p 1 = 0
        rw [(mul_eq_zero.1 hN.symm).resolve_left hη.ne', zero_mul]
      · have he := ((Q.polar_eq_iff hr hε.le).1 hθ.symm).1
        show p 0 * p 1 = 0
        rw [(mul_eq_zero.1 (show η * p 1 = 0 by linarith)).resolve_left hη.ne', mul_zero]
    · rintro _ ⟨p, ⟨hp0, hp⟩, rfl⟩
      refine ⟨.inr ?_, p, hp, rfl⟩
      rw [cornerMap_of_mem hp]
      have hv := abs_lt.1 (hp 1)
      rcases mul_eq_zero.1 (show p 0 * p 1 = 0 from hp0) with h0 | h0
      · refine .inl (mem_iUnion.2 ⟨k, ε + η * p 1, ⟨by nlinarith, by nlinarith⟩, ?_⟩)
        simp [h0]
      · exact .inr ⟨k * a + η * p 0, by simp [h0]⟩
  have hcross : h.union.crossingPoints = range fun j : Fin m => φ (j : ℕ) 0 := by
    rw [h.crossingPoints_union, crossingPoints_eq_empty_iff.2 hH,
      crossingPoints_eq_empty_iff.2 (circle_spec hC hε).2.1, empty_union, empty_union, hC]
    apply subset_antisymm
    · rintro x ⟨⟨hxH, hxs⟩, -⟩
      have hb : x ∈ Q.toFun '' ball 0 R := image_mono (sphere_subset_ball (by linarith)) hxs
      obtain ⟨k, r, hr, rfl⟩ := mem_iUnion.1 ((hst.image_inter_ball hm0 hm).le ⟨hxH, hb⟩)
      obtain ⟨z, hz, he⟩ := hxs
      have hrε : r = ε := by
        have := congrArg (‖·‖) (Q.injective he)
        simpa [mem_sphere_zero_iff_norm.1 hz, abs_of_nonneg hr.1] using this.symm
      subst hrε
      have hmem := (hfin (fun k => {Q.polar r (k * a)}) fun k n => by
        congr 1
        rw [PunctureChart.polar, PunctureChart.polar, ← polarPlane_add_int_mul r (k * a) n, ← hm]
        congr 2
        push_cast
        ring).ge (mem_iUnion.2 ⟨k, rfl⟩)
      obtain ⟨j, hj⟩ := mem_iUnion.1 hmem
      exact ⟨j, (hφ0 _).trans ((hpolar0 _).trans (mem_singleton_iff.1 hj).symm)⟩
    · rintro _ ⟨j, rfl⟩
      have he : φ (j : ℕ) 0 = Q.polar ε (((j : ℕ) : ℤ) * a) := (hφ0 _).trans (hpolar0 _)
      show φ (j : ℕ) 0 ∈ _
      rw [he]
      refine ⟨⟨?_, Q.polar_mem_sphere hε.le _⟩, Q.polar_notMem_marked hε.ne' _⟩
      exact ((hst.image_inter_ball hm0 hm).ge (mem_iUnion.2
        ⟨((j : ℕ) : ℤ), ε, ⟨hε.le, by linarith⟩, rfl⟩)).1
  have hdis : ∀ i j : Fin m, i ≠ j →
      Disjoint (φ (i : ℕ) '' modelSquare) (φ (j : ℕ) '' modelSquare) := by
    intro i j hij
    rw [hsq, hsq, disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, he⟩
    rw [cornerMap_of_mem hp, cornerMap_of_mem hq] at he
    have hp1 := abs_lt.1 (hp 1)
    have hq1 := abs_lt.1 (hq 1)
    obtain ⟨-, n, hn⟩ := (Q.polar_eq_iff (by nlinarith) (by nlinarith)).1 he
    push_cast at hn
    rw [← hm] at hn
    have hp0 := abs_lt.1 (hp 0)
    have hq0 := abs_lt.1 (hq 0)
    have hN : ((((i : ℕ) : ℤ) - (j : ℕ) - n * m : ℤ) : ℝ) * a = η * q 0 - η * p 0 := by
      push_cast
      linear_combination hn
    have u1 : ((((i : ℕ) : ℤ) - (j : ℕ) - n * m : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by
      push_cast at hN ⊢; nlinarith
    have u2 : ((-1 : ℤ) : ℝ) < ((((i : ℕ) : ℤ) - (j : ℕ) - n * m : ℤ) : ℝ) := by
      push_cast at hN ⊢; nlinarith
    rw [Int.cast_lt] at u1 u2
    exact hij (eq_of_sub_eq_mul (j := j) (j' := i) (k := n) (by omega)).1.symm
  obtain ⟨E, hE, hE'⟩ := hS.exists_states m (fun j => φ (j : ℕ)) h.union (fun j => hwindow _)
    (fun j => hcross.ge ⟨j, rfl⟩) hdis
  have hEc : ∀ c, (E c).IsCrossingless := fun c =>
    crossingPoints_eq_empty_iff.1 ((hE' c).1.trans (by rw [hcross, Set.sdiff_self]))
  -- the choices as periodic sequences
  set ext : (Fin m → Bool) → ℤ → Bool := fun c k => c ⟨(k % m).toNat, by
    have := Int.emod_lt_of_pos k (show (0 : ℤ) < m by omega)
    have := Int.emod_nonneg k (show (m : ℤ) ≠ 0 by omega)
    omega⟩ with hext
  have hextper : ∀ c, Function.Periodic (ext c) (m : ℤ) := fun c k => by simp [hext]
  have hextj : ∀ c (j : Fin m), ext c (j : ℕ) = c j := fun c j => by
    simp only [hext]
    congr 1
    apply Fin.ext
    simp [Int.emod_eq_of_lt (show (0 : ℤ) ≤ (j : ℕ) by omega)
      (show ((j : ℕ) : ℤ) < m by exact_mod_cast j.2)]
  have himage : ∀ c, (E c).image = Out ∪ smoothedRays Q ε η a R (ext c) := fun c => by
    rw [(hE' c).2]
    have e1 : (⋃ j : Fin m, φ (j : ℕ) '' modelSquare) =
        ⋃ k, cornerMap Q ε η a k '' modelSquare := by
      simp only [hsq]
      exact hfin (fun k => cornerMap Q ε η a k '' modelSquare)
        fun k n => by rw [cornerMap_add_mul hm]
    have e2 : (⋃ j : Fin m, φ (j : ℕ) '' (smoothingShape (c j) ∩ modelSquare)) =
        ⋃ k, cornerMap Q ε η a k '' (smoothingShape (ext c k) ∩ modelSquare) := by
      simp only [hshape, ← hextj c]
      exact hfin (fun k => cornerMap Q ε η a k '' (smoothingShape (ext c k) ∩ modelSquare))
        fun k n => by
          rw [cornerMap_add_mul hm, show ext c (k + n * m) = ext c k by
            simpa using (hextper c).int_mul n k]
    rw [e1, e2, hU, smoothedRays, union_sdiff_distrib, union_assoc]
    congr 1
    refine sdiff_eq_left.2 (disjoint_left.2 fun x hx hx' => hx.2 ?_)
    obtain ⟨k, hk⟩ := mem_iUnion.1 hx'
    exact hsqball k hk
  have hconst : ∀ b, (E fun _ => b).value = H.crossinglessValue := fun b => by
    obtain ⟨D', hiso, -, himg⟩ := hst.exists_twist hH hm
      (δ := bif b then 1 else -1) (by cases b <;> simp) hη hηa hηε hR
    have he : (E fun _ => b).image = D'.image := by
      rw [himage, himg, show ext (fun _ => b) = fun _ => b from rfl,
        smoothedRays_const hm hη hηε hηa hR b rfl]
    rw [value_of_isCrossingless (hEc _),
      ← (hS.crossinglessValue_eq (hiso.trans _ _ _ (IsIsotopic.of_image_eq he.symm)) hH).2]
  have hmixed : ∀ c, c ≠ (fun _ => true) → c ≠ (fun _ => false) → (E c).value = 0 := by
    intro c hct hcf
    obtain ⟨j, hj, hj'⟩ : ∃ j, ext c j = true ∧ ext c (j + 1) = false := by
      by_contra hno
      push Not at hno
      obtain ⟨i, hi⟩ : ∃ i, c i = true := by
        by_contra hh
        push Not at hh
        exact hcf (funext fun i => by simpa using hh i)
      have hall : ∀ n : ℕ, ext c ((i : ℕ) + n) = true := fun n => by
        induction n with
        | zero => simpa [hextj] using hi
        | succ n ih =>
          rw [Nat.cast_succ, ← add_assoc]
          simpa using hno _ ih
      refine hct (funext fun k => ?_)
      have := hall ((k : ℕ) + m - (i : ℕ))
      rw [show ((i : ℕ) : ℤ) + (((k : ℕ) + m - (i : ℕ) : ℕ) : ℤ) = (k : ℕ) + (m : ℤ) by omega,
        hextper c, hextj] at this
      exact this
    have hm2 : (2 : ℝ) ≤ m := by
      have : m ≠ 1 := by
        rintro rfl
        have := hextper c j
        push_cast at this
        rw [hj, hj'] at this
        exact Bool.false_ne_true this
      exact_mod_cast (show 2 ≤ m by omega)
    have hLoop := exists_cornerLoop (Q := Q) hm hη hηε hηa hR (hextper c) hj hj'
    obtain ⟨hsub, F, hF, -, hdisF, hcov⟩ := hLoop
    rw [value_of_isCrossingless (hEc c)]
    have hOut : IsClosed Out :=
      H.isClosed_image.sdiff (Q.isOpenMap _ isOpen_ball)
    refine crossinglessValue_eq_zero_of_cornerLoop (hEc c) hη hηε hηa
      (show a ≤ π by rw [ha, div_le_iff₀ hmR]; nlinarith [pi_pos]) (F := Out ∪ F)
      (hOut.union hF.isClosed) (himage c ▸ hsub.trans subset_union_right)
      (disjoint_union_right.2 ⟨disjoint_left.2 ?_, hdisF⟩) ?_
    · rintro _ ⟨τ, hτ, rfl⟩ hx
      refine hx.2 (mem_image_of_mem _ ?_)
      rw [mem_ball_zero_iff, norm_polarPlane, abs_of_pos (loopRadius_pos hη hηε hηa hτ)]
      linarith [loopRadius_le (τ := τ) (ε := ε) (a := a) hη]
    · rw [himage c]
      rintro x (hx | hx)
      · exact .inr (.inl hx)
      · exact (hcov hx).imp_right .inr
  rw [hE, Fintype.sum_eq_add (fun _ => true) (fun _ => false)
    (fun h => Bool.false_ne_true (congrFun h ⟨0, hm0⟩).symm)
    (fun c hc => hmixed c hc.1 hc.2), hconst, hconst, two_smul]

end CrossingCalculus

namespace CurveDiagram

/-- **A small loop round a puncture** doubles the value of a diagram without crossings. -/
theorem IsCrossingless.exists_puncture_bound {H : CurveDiagram S} (hH : H.IsCrossingless)
    (hcalc : CrossingCalculus S) {φ : EuclideanSpace ℝ (Fin 2) → S.carrier}
    (hφ : ContMDiff (𝓡 2) (𝓡∂ 2) ∞ φ) (hinj : Function.Injective φ)
    (himm : ∀ z, Function.Injective (mfderiv (𝓡 2) (𝓡∂ 2) φ z)) (hp : φ 0 ∈ S.marked)
    (honly : range φ ∩ S.marked = {φ 0}) (hS : ¬S.HasOncePuncturedSphereComponent) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → ∀ C : CurveDiagram S, C.image = φ '' sphere 0 ε →
      ∃ h : H.IsInGeneralPosition C, h.union.value = (2 : ℤ) • H.crossinglessValue := by
  let Q : PunctureChart S := ⟨φ, hφ, hinj, himm, hp, honly⟩
  obtain ⟨H', hiso, hH', hcirc, m, eq, R, hR, ℓ, σ, hst⟩ := hH.exists_isStraight_equiv Q
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hcirc
  refine ⟨min δ (R / 3), lt_min hδ (by linarith), fun ε hε hεlt C hC => ?_⟩
  obtain ⟨hεδ, hεR⟩ := lt_min_iff.1 hεlt
  obtain ⟨h, h', hu⟩ := hsub ⟨hε, hεδ⟩ C hC
  refine ⟨h, ?_⟩
  rw [hcalc.value_eq_of_isIsotopic hu, (hcalc.crossinglessValue_eq hiso hH).2]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have := eq.symm.isEmpty
    exact hcalc.value_union_circle_of_isEmpty hst hH' hS hε (by linarith) hC h'
  · exact hcalc.value_union_circle_of_straight hst hH' hm hε hεR hC h'

end CurveDiagram

end Canon.MarkedSurface

end
