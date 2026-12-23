/-
Tests of meridional planar surfaces and of their intersection graphs.
-/
import Canon.Lemmas.Published5.PlanarSeparation
import Canon.Lemmas.Published5.TorusKnotLevels.LabelledGraphs
import Canon.Lemmas.TopManifold.Obstructions
import Canon.Models.Published5.LabelOrder
import Canon.Models.Published5.LevelOfTube
import Canon.Models.Published5.SolidTorusLevels.Levels
import Canon.Models.Published5.TorusKnotLevels.Levels
import Canon.Published5.IntersectionGraph

/-!
# Tests of meridional planar surfaces and of their intersection graphs

In the exterior of the torus knot `(z, z²) / √2` of the 3-sphere, a level sphere and the Clifford
torus meet essentially, in four arcs.  In the solid torus, two annuli meet in arcs that are
essential in one of them only.
-/

namespace Published5.MeridionalSurface

open Set Topology Metric
open scoped Real

variable {M M' X V W : Type*} [TopologicalSpace M] [TopologicalSpace M'] [TopologicalSpace X]
  {ν : Circle × ℂ → M} {ν' : Circle × ℂ → M'}

section Surface

variable (P : MeridionalSurface ν X)

/-- The knot crosses a meridional surface finitely often. -/
theorem finite_punctures : P.punctures.Finite := by
  have hcl : IsClosed P.punctures := P.isProperSubmanifold.2.1.preimage
    (P.continuous_torus.comp (by fun_prop : Continuous fun z : Circle => (z, (1 : Circle))))
  exact hcl.isCompact.finite (isDiscrete_iff_discreteTopology.2 P.discreteTopology_punctures)

/-- The boundary of a meridional surface consists of the meridian circles over its punctures. -/
theorem surface_inter_boundary : P.surface ∩ TopManifold.boundary 3 X =
    ⋃ z ∈ P.punctures, range fun w => P.torus (z, w) := by
  ext x
  simp only [mem_iUnion, exists_prop]
  constructor
  · rintro ⟨hx, hb⟩
    obtain ⟨⟨z, w⟩, rfl⟩ := P.exists_torus_eq hb
    exact ⟨z, (P.torus_mem_surface_iff z w).1 hx, w, rfl⟩
  · rintro ⟨z, hz, w, rfl⟩
    exact ⟨(P.torus_mem_surface_iff z w).2 hz, P.torus_mem_boundary _⟩

/-- A meridional surface is compact. -/
theorem isCompact_surface : IsCompact P.surface := by
  have := P.isClosedManifold.compactSpace
  have := P.isClosedManifold.t2Space
  have : CompactSpace (Knot.neighbourhoodExterior ν) :=
    (IsTube.of_isOpenEmbedding P.isOpenEmbedding).compactSpace_exterior
  have : CompactSpace X := P.exterior.symm.compactSpace
  exact P.isProperSubmanifold.2.1.isCompact

/-- A meridional surface contains no open set. -/
theorem interior_surface : interior P.surface = ∅ :=
  P.isProperSubmanifold.interior_eq_empty (by norm_num)

/-- A circle in the interior of a meridional surface separates it. -/
theorem not_isPreconnected_diff_range {γ : Circle → X} (hγ : Continuous γ)
    (hinj : Function.Injective γ) (hP : range γ ⊆ P.surface \ TopManifold.boundary 3 X) :
    ¬ IsPreconnected (P.surface \ range γ) := by
  obtain ⟨-, f, hf⟩ := P.isPlanar
  refine Published5.not_isPreconnected_diff_range hf.continuous hf.injective hγ hinj
    (fun z => (hP ⟨z, rfl⟩).1) (z₀ := 1) ?_
  refine (P.isProperSubmanifold.2.2 _ (hP ⟨1, rfl⟩).1).resolve_right ?_
  rintro ⟨-, Φ, hΦ, h0, -⟩
  exact (hP ⟨1, rfl⟩).2 ⟨Φ, hΦ, h0⟩

/-- A level sphere of a height function on a closed 3-manifold that crosses a knot in meridian discs
leaves a meridional surface in the exterior of the knot, with the height as a side function. -/
theorem exists_meridionalSurface (hM : TopManifold.IsClosedManifold 3 M) (hν : IsOpenEmbedding ν)
    (h : C(M, ℝ)) (hS : TopManifold.IsProperSubmanifold 3 2 {x | h x = 0})
    (φ : {x | h x = 0} ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (hK : ∃ z, h (ν (z, 0)) = 0)
    (hc : IsTube.Crosses ν 2 h) :
    ∃ (P : MeridionalSurface ν (Knot.neighbourhoodExterior ν)) (c : P.Coorientation),
      ∀ x, P.exterior x = x ∧ c.side x = h x ∧ (x ∈ P.surface ↔ h x = 0) :=
  ⟨_, .ofLevel hM hν hS φ hK hc (.of_forall fun _ => h.continuous.continuousAt),
    fun _ => ⟨rfl, rfl, Iff.rfl⟩⟩

/-- A side function that is continuous on the exterior extends to a height function on the closed
manifold, whose zeros are the surface and meridian discs over the punctures. -/
theorem exists_height (c : P.Coorientation) (hc : Continuous c.side) :
    ∃ H : C(M, ℝ), (∀ x, H (P.exterior x) = c.side x) ∧
      ∀ z w, ‖w‖ ≤ 1 → (H (ν (z, w)) = 0 ↔ z ∈ P.punctures) := by
  classical
  let g : C(Circle × Circle, ℝ) := ⟨fun p => c.side (P.torus p), hc.comp P.continuous_torus⟩
  have hg : ∀ z w, g (z, w) = 0 ↔ z ∈ P.punctures := fun z w =>
    (c.side_eq_zero_iff _).trans (P.torus_mem_surface_iff z w)
  let F : Circle × ℂ → ℝ := fun p =>
    (1 - ‖p.2‖) * g (p.1, 1) + ‖p.2‖ * g (p.1, TorusKnotLevels.direction p.2)
  have hF : Continuous F := by
    rw [continuous_iff_continuousAt]
    rintro ⟨z, w⟩
    have h1 : ContinuousAt (fun p : Circle × ℂ => (1 - ‖p.2‖) * g (p.1, 1)) (z, w) := by fun_prop
    refine h1.add ?_
    by_cases hw : w = 0
    · obtain ⟨C, hC⟩ := (isCompact_range g.continuous).isBounded.exists_norm_le
      have h2 : ContinuousAt (fun p : Circle × ℂ => ‖p.2‖ * C) (z, w) := by fun_prop
      have h3 : Filter.Tendsto (fun p : Circle × ℂ => ‖p.2‖ * C) (𝓝 (z, w)) (𝓝 0) := by
        simpa [ContinuousAt, hw] using h2
      rw [ContinuousAt]
      simp only [hw, norm_zero, zero_mul]
      refine squeeze_zero_norm (fun p => ?_) (hw ▸ h3)
      rw [norm_mul, norm_norm]
      exact mul_le_mul_of_nonneg_left (hC _ (mem_range_self _)) (norm_nonneg _)
    · have h2 : ContinuousAt (fun p : Circle × ℂ => TorusKnotLevels.direction p.2) (z, w) :=
        ContinuousAt.comp (g := TorusKnotLevels.direction)
          (TorusKnotLevels.continuousOn_direction.continuousAt
          (isOpen_compl_singleton.mem_nhds hw)) continuous_snd.continuousAt
      exact (by fun_prop : ContinuousAt (fun p : Circle × ℂ => ‖p.2‖) (z, w)).mul
        (g.continuous.continuousAt.comp (continuousAt_fst.prodMk h2))
  have hF1 : ∀ z w : Circle, F (z, w) = g (z, w) := fun z w => by
    have h : TorusKnotLevels.direction (w : ℂ) = w := by
      have := TorusKnotLevels.direction_mul_circle one_pos w
      rwa [Complex.ofReal_one, one_mul] at this
    show (1 - ‖(w : ℂ)‖) * g (z, 1) + ‖(w : ℂ)‖ * g (z, TorusKnotLevels.direction w) = g (z, w)
    rw [h, Circle.norm_coe]
    ring
  have hF0 : ∀ z w, ‖w‖ ≤ 1 → (F (z, w) = 0 ↔ z ∈ P.punctures) := by
    intro z w hw1
    constructor
    · intro h
      have hpre : IsPreconnected (range fun w => g (z, w)) := isPreconnected_range (by fun_prop)
      obtain ⟨u, hu⟩ := Real.convex_iff_isPreconnected.2 hpre (mem_range_self 1)
        (mem_range_self (TorusKnotLevels.direction w)) (sub_nonneg.2 hw1) (norm_nonneg w)
        (sub_add_cancel _ _)
      exact (hg z u).1 (hu.trans h)
    · intro hz
      show (1 - ‖w‖) * g (z, 1) + ‖w‖ * g (z, TorusKnotLevels.direction w) = 0
      rw [(hg z 1).2 hz, (hg z _).2 hz, mul_zero, mul_zero, add_zero]
  -- the two parts are put together
  have hν := P.isOpenEmbedding
  have := P.isClosedManifold.t2Space
  let j := hν.toOpenPartialHomeomorph ν
  let H : M → ℝ := fun m =>
    if hm : m ∈ Knot.neighbourhoodExterior ν then c.side (P.exterior.symm ⟨m, hm⟩) else F (j.symm m)
  have hH : ∀ x, H (P.exterior x) = c.side x := fun x => by
    simp only [H, dif_pos (P.exterior x).2, Subtype.coe_eta, P.exterior.symm_apply_apply]
  have hHF : ∀ z w, ‖w‖ ≤ 1 → H (ν (z, w)) = F (z, w) := by
    intro z w hw
    by_cases hm : ν (z, w) ∈ Knot.neighbourhoodExterior ν
    · have hw1 : ‖w‖ = 1 := le_antisymm hw (not_lt.1 fun h => hm ⟨_, h, rfl⟩)
      obtain ⟨u, rfl⟩ : ∃ u : Circle, (u : ℂ) = w := ⟨⟨w, mem_sphere_zero_iff_norm.2 hw1⟩, rfl⟩
      have h1 := P.coe_exterior_torus (z, u)
      exact (congrArg H h1.symm).trans ((hH _).trans (hF1 z u).symm)
    · simp only [H, dif_neg hm]
      exact congrArg F (hν.toOpenPartialHomeomorph_left_inv ν)
  have hopen : IsOpen (ν '' {p | ‖p.2‖ < 1}) :=
    hν.isOpenMap _ (isOpen_lt (by fun_prop) continuous_const)
  have hclosed : IsClosed (ν '' (univ ×ˢ closedBall 0 1)) :=
    ((isCompact_univ.prod (isCompact_closedBall 0 1)).image hν.continuous).isClosed
  refine ⟨⟨H, ?_⟩, hH, fun z w hw => by rw [← hF0 z w hw, ← hHF z w hw]; rfl⟩
  have h1 : ContinuousOn H (Knot.neighbourhoodExterior ν) := by
    refine continuousOn_iff_continuous_domRestrict.2
      ((hc.comp P.exterior.symm.continuous).congr fun x => ?_)
    rw [Function.comp_apply, ← hH, P.exterior.apply_symm_apply, domRestrict_apply]
  have h2 : ContinuousOn H (ν '' (univ ×ˢ closedBall 0 1)) := by
    have h3 : ν '' (univ ×ˢ closedBall 0 1) ⊆ j.target := by
      rw [hν.toOpenPartialHomeomorph_target]
      exact image_subset_range _ _
    refine (hF.comp_continuousOn (j.continuousOn_symm.mono h3)).congr ?_
    rintro _ ⟨⟨z, w⟩, hw, rfl⟩
    rw [hHF z w (mem_closedBall_zero_iff.1 hw.2)]
    exact congrArg F (hν.toOpenPartialHomeomorph_left_inv ν).symm
  have h3 : Knot.neighbourhoodExterior ν ∪ ν '' (univ ×ˢ closedBall 0 1) = univ :=
    eq_univ_of_forall fun m => or_iff_not_imp_left.2 fun hm => by
      obtain ⟨p, hp, rfl⟩ := not_not.1 hm
      exact ⟨p, ⟨mem_univ _, mem_closedBall_zero_iff.2 (le_of_lt hp)⟩, rfl⟩
  rw [← continuousOn_univ, ← h3]
  exact h1.union_of_isClosed h2 hopen.isClosed_compl hclosed

theorem eventually_sign_sub_eq {x a : ℝ} (h : a ≠ x) :
    ∀ᶠ y in 𝓝 x, SignType.sign (y - a) = SignType.sign (x - a) := by
  rcases lt_or_gt_of_ne h with h | h
  · filter_upwards [lt_mem_nhds h] with y hy
    rw [sign_pos (sub_pos.2 hy), sign_pos (sub_pos.2 h)]
  · filter_upwards [gt_mem_nhds h] with y hy
    rw [sign_neg (sub_neg.2 hy), sign_neg (sub_neg.2 h)]

/-- The knot crosses the surface as often to the positive side as to the negative one, if the side
function is continuous on the whole exterior. -/
theorem sum_sign (c : P.Coorientation) (hc : Continuous c.side) [Fintype P.punctures] :
    ∑ z, (P.sign c z : ℤ) = 0 := by
  classical
  -- the knot is cut open at a point off the surface
  obtain ⟨z₀, hz₀⟩ : ∃ z₀ : Circle, -z₀ ∉ P.punctures := by
    obtain ⟨z, hz⟩ := P.nonempty_punctures
    obtain ⟨s, hs, hs0⟩ := (((c.eventually_sign_side ⟨z, hz⟩).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    refine ⟨-(z * Circle.exp s), fun h => ?_⟩
    rw [neg_neg] at h
    have h1 := hs 1
    rw [(c.side_eq_zero_iff _).2 h, sign_zero, sign_pos hs0] at h1
    simp only [SignType.coe_zero, SignType.coe_one, mul_one] at h1
    exact Units.ne_zero _ h1.symm
  let f : ℝ → ℝ := fun s => c.side (P.torus (z₀ * Circle.exp s, 1))
  have hf : Continuous f := hc.comp (P.continuous_torus.comp (by fun_prop))
  let t : P.punctures → ℝ := fun z => ((z₀⁻¹ * z : Circle) : ℂ).arg
  have ht : ∀ z, z₀ * Circle.exp (t z) = z := fun z => by
    rw [Circle.exp_arg, mul_inv_cancel_left]
  have hft : ∀ z, f (t z) = 0 := fun z => by
    show c.side (P.torus (z₀ * Circle.exp (t z), 1)) = 0
    rw [ht]
    exact (c.side_eq_zero_iff _).2 z.2
  have hinj : Function.Injective t := fun z y h => Subtype.ext (by rw [← ht z, ← ht y, h])
  have hπ : Circle.exp π = -1 := Circle.ext (by simp [Circle.coe_exp])
  have hf1 : f π ≠ 0 := by
    show c.side (P.torus (z₀ * Circle.exp π, 1)) ≠ 0
    rw [hπ, mul_neg, mul_one]
    exact fun h => hz₀ ((c.side_eq_zero_iff _).1 h)
  have hf2 : f (-π) = f π := by
    show c.side (P.torus (z₀ * Circle.exp (-π), 1)) = c.side (P.torus (z₀ * Circle.exp π, 1))
    rw [Circle.exp_neg, hπ, inv_neg, inv_one]
  -- the number of crossings so far, compared with the sign of the height, does not change
  let N : ℝ → ℤ :=
    fun x => ∑ z, (P.sign c z : ℤ) * (1 + SignType.sign (x - t z)) - SignType.sign (f x)
  have hN : ∀ x ∈ Icc (-π) π, ContinuousWithinAt N (Icc (-π) π) x := by
    intro x hx
    refine ContinuousAt.continuousWithinAt (Filter.EventuallyEq.continuousAt (y := N x) ?_)
    by_cases h0 : f x = 0
    · have hxπ : x ∈ Ioo (-π) π := ⟨lt_of_le_of_ne hx.1 fun h => hf1 (by rw [← hf2, h, h0]),
        lt_of_le_of_ne hx.2 fun h => hf1 (by rw [← h, h0])⟩
      let z₁ : P.punctures := ⟨z₀ * Circle.exp x, (c.side_eq_zero_iff _).1 h0⟩
      have hz₁ : t z₁ = x := by
        show ((z₀⁻¹ * (z₀ * Circle.exp x) : Circle) : ℂ).arg = x
        rw [inv_mul_cancel_left]
        exact Circle.arg_exp hxπ.1 hxπ.2.le
      have hothers : ∀ᶠ y in 𝓝 x, ∀ z ∈ Finset.univ.erase z₁,
          SignType.sign (y - t z) = SignType.sign (x - t z) := by
        refine (Filter.eventually_all_finset _).2 fun z hz => eventually_sign_sub_eq fun h => ?_
        exact (Finset.mem_erase.1 hz).1 (hinj (h.trans hz₁.symm))
      have hthis : ∀ᶠ y in 𝓝 x,
          (SignType.sign (f y) : ℤ) = P.sign c z₁ * SignType.sign (y - x) := by
        have h1 := c.eventually_sign_side z₁
        have h2 : Filter.Tendsto (fun y => y - x) (𝓝 x) (𝓝 0) := by
          have : Continuous fun y : ℝ => y - x := by fun_prop
          simpa using this.tendsto x
        filter_upwards [h2.eventually h1] with y hy
        rw [← hy 1]
        show (SignType.sign (c.side (P.torus (z₀ * Circle.exp y, 1))) : ℤ) =
          SignType.sign (c.side (P.torus (z₀ * Circle.exp x * Circle.exp (y - x), 1)))
        rw [mul_assoc, ← Circle.exp_add, add_sub_cancel]
      filter_upwards [hothers, hthis] with y hy hy'
      show ∑ z, (P.sign c z : ℤ) * (1 + SignType.sign (y - t z)) - SignType.sign (f y) =
        ∑ z, (P.sign c z : ℤ) * (1 + SignType.sign (x - t z)) - SignType.sign (f x)
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z₁),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ z₁),
        Finset.sum_congr rfl fun z hz => by rw [hy z hz], hy', hz₁, h0, sub_self, sign_zero]
      simp only [SignType.coe_zero]
      ring
    · have hall : ∀ᶠ y in 𝓝 x, ∀ z, SignType.sign (y - t z) = SignType.sign (x - t z) :=
        Filter.eventually_all.2 fun z => eventually_sign_sub_eq fun h => h0 (h ▸ hft z)
      have hthis : ∀ᶠ y in 𝓝 x, SignType.sign (f y) = SignType.sign (f x) := by
        rcases lt_or_gt_of_ne h0 with h | h
        · filter_upwards [hf.continuousAt.eventually (gt_mem_nhds h)] with y hy
          rw [sign_neg hy, sign_neg h]
        · filter_upwards [hf.continuousAt.eventually (lt_mem_nhds h)] with y hy
          rw [sign_pos hy, sign_pos h]
      filter_upwards [hall, hthis] with y hy hy'
      show ∑ z, (P.sign c z : ℤ) * (1 + SignType.sign (y - t z)) - SignType.sign (f y) = N x
      simp only [hy, hy']
      rfl
  have hπ0 := Real.pi_pos
  have hend : N (-π) = N π := isPreconnected_Icc.constant_of_mapsTo (T := univ)
    (isDiscrete_iff_discreteTopology.2 inferInstance) hN (fun _ _ => mem_univ _)
    (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith))
  have hleft : ∀ z, SignType.sign (-π - t z) = -1 := fun z => by
    refine sign_neg ?_
    linarith [Complex.neg_pi_lt_arg ((z₀⁻¹ * z : Circle) : ℂ)]
  have hright : ∀ z, SignType.sign (π - t z) = 1 := fun z => by
    refine sign_pos (sub_pos.2 (lt_of_le_of_ne (Complex.arg_le_pi _) fun h => hf1 ?_))
    rw [← h]
    exact hft z
  have h1 : N (-π) = -SignType.sign (f π) := by
    show ∑ z, (P.sign c z : ℤ) * (1 + SignType.sign (-π - t z)) - SignType.sign (f (-π)) = _
    simp [hleft, hf2]
  have h2 : N π = (∑ z, (P.sign c z : ℤ)) * 2 - SignType.sign (f π) := by
    show ∑ z, (P.sign c z : ℤ) * (1 + SignType.sign (π - t z)) - SignType.sign (f π) = _
    simp only [hright, SignType.coe_one, Finset.sum_mul]
    norm_num
  rw [h1, h2] at hend
  omega

/-- A puncture is positive exactly if the knot is on the negative side just before it. -/
theorem sign_eq_one_iff (c : P.Coorientation) (z : P.punctures) :
    P.sign c z = 1 ↔ ∀ᶠ s in 𝓝[<] (0 : ℝ), ∀ w, c.side (P.torus (z * Circle.exp s, w)) < 0 := by
  have h := (c.eventually_sign_side z).filter_mono (nhdsWithin_le_nhds (s := Iio 0))
  have hcast : ∀ a b : SignType, (a : ℤ) = b → a = b := by decide
  constructor
  · intro h1
    filter_upwards [h, self_mem_nhdsWithin] with s hs hs0 w
    have h2 := hs w
    rw [h1, sign_neg (show s < 0 from hs0)] at h2
    rw [← sign_eq_neg_one_iff]
    exact hcast _ _ (by simpa using h2)
  · intro h1
    obtain ⟨s, ⟨hs, hs0⟩, hs1⟩ := ((h.and self_mem_nhdsWithin).and h1).exists
    have h2 := hs 1
    rw [sign_neg (hs1 1), sign_neg (show s < 0 from hs0)] at h2
    exact Units.ext (by simpa using h2.symm)

/-- The other side of a cooriented surface may be chosen as well.  This changes all signs. -/
theorem exists_sign_eq_neg (c : P.Coorientation) :
    ∃ c' : P.Coorientation, ∀ z, P.sign c' z = -P.sign c z := by
  let c' : P.Coorientation :=
    { side := fun x => -c.side x
      side_eq_zero_iff := fun x => neg_eq_zero.trans (c.side_eq_zero_iff x)
      continuousAt_side := c.continuousAt_side.mono fun _ => ContinuousAt.neg
      frequently_side := fun x hx => by
        simpa only [neg_pos, neg_lt_zero] using (c.frequently_side x hx).symm }
  refine ⟨c', fun z => ?_⟩
  obtain ⟨s, ⟨hs, hs'⟩, hs0⟩ := (((c.eventually_sign_side z).and
    (c'.eventually_sign_side z)).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ))) |>.exists
  have h1 := hs' 1
  rw [Left.sign_neg, SignType.coe_neg, hs 1, sign_pos (show 0 < s from hs0)] at h1
  exact Units.ext (by simpa using h1.symm)

/-- The surface determines the signs of the punctures up to a common sign. -/
theorem sign_eq_or_eq_neg (c c' : P.Coorientation) :
    (∀ z, P.sign c' z = P.sign c z) ∨ ∀ z, P.sign c' z = -P.sign c z := by
  have key : ∀ (z : P.punctures) (u : ℤˣ),
      (∀ᶠ x in 𝓝 (P.torus (z, 1)), (SignType.sign (c'.side x) : ℤ) = u * SignType.sign (c.side x)) →
        P.sign c' z = u * P.sign c z := by
    intro z u hu
    have hγ : Filter.Tendsto (fun s : ℝ => P.torus (z * Circle.exp s, 1)) (𝓝 0)
        (𝓝 (P.torus (z, 1))) :=
      (P.continuous_torus.comp (by fun_prop)).tendsto' _ _ (by simp)
    obtain ⟨s, ⟨⟨hs, hs'⟩, hs''⟩, hs0⟩ := ((((c.eventually_sign_side z).and
      (c'.eventually_sign_side z)).and (hγ.eventually hu)).filter_mono
        nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ))) |>.exists
    have h1 := hs' 1
    rw [hs'', hs 1, sign_pos (show 0 < s from hs0)] at h1
    exact Units.ext (by simpa using h1.symm)
  refine (c.eventually_sign_eq_or_eq_neg c' rfl).imp (fun h1 z => ?_) fun h1 z => ?_
  · rw [key z 1 ((eventually_nhdsSet_iff_forall.1 h1 _ z.2).mono fun x hx => by simp [hx]), one_mul]
  · rw [key z (-1) ((eventually_nhdsSet_iff_forall.1 h1 _ z.2).mono fun x hx => by simp [hx]),
      neg_one_mul]

end Surface

section Essential

variable {P : MeridionalSurface ν X} {Q : MeridionalSurface ν' X}

theorem component_comm (x : X) : component Q P x = component P Q x := by
  rw [component, component, inter_comm]

/-- To meet essentially is a symmetric relation. -/
theorem MeetEssentially.symm (h : MeetEssentially P Q) : MeetEssentially Q P where
  isTransverse := h.isTransverse.symm
  essential x hx := by
    rw [component_comm]
    exact (h.essential x ⟨hx.1.symm, hx.2⟩).symm

/-- No surface meets itself essentially. -/
theorem not_meetEssentially_self (P : MeridionalSurface ν X) : ¬ MeetEssentially P P := by
  intro h
  obtain ⟨x, hx⟩ := P.isPlanar.1.nonempty
  obtain ⟨Φ, hΦ, hy⟩ := h.isTransverse _ ⟨hx, hx⟩
  let y (ε : ℝ) : EuclideanHalfSpace 3 := ⟨vector ((Φ x).1 0, 0, ε), (Φ _).2⟩
  have hy0 : y 0 = Φ x := by
    refine Subtype.ext (PiLp.ext fun i => ?_)
    fin_cases i
    · rfl
    · exact ((hy _ hΦ).1.1 hx).symm
    · exact ((hy _ hΦ).2.1 hx).symm
  have hcont : Continuous y := Continuous.subtype_mk (vector.continuous.comp (by fun_prop)) _
  have hev : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), y ε ∈ Φ.target :=
    (hcont.tendsto 0).eventually (Φ.open_target.mem_nhds (hy0 ▸ Φ.map_source hΦ)) |>.filter_mono
      nhdsWithin_le_nhds
  obtain ⟨ε, hε, hε0⟩ := (hev.and self_mem_nhdsWithin).exists
  have h1 := hy _ (Φ.map_target hε)
  rw [Φ.right_inv hε] at h1
  exact hε0 (h1.2.1 (h1.1.2 rfl))

end Essential

namespace IntersectionGraph

variable {P : MeridionalSurface ν X} {Q : MeridionalSurface ν' X} {m n : ℕ}
  (Γ Γ' : IntersectionGraph P Q V m)

/-- As many vertices are positive as are negative, if the side function is continuous. -/
theorem sum_sign (c : P.Coorientation) (hc : Continuous c.side) [Fintype V] :
    ∑ v, (P.sign c (Γ.puncture v) : ℤ) = 0 := by
  have : Fintype P.punctures := Fintype.ofEquiv V Γ.puncture
  rw [← P.sum_sign c hc, ← Γ.puncture.sum_comp]

/-- Two different endpoints belong to one edge exactly if an arc joins them. -/
theorem partner_eq_iff (d e : V × ZMod m) :
    Γ.partner d = e ↔ e ≠ d ∧ Γ.endpoint e ∈ component P Q (Γ.endpoint d) := by
  have he : Γ.endpoint e ∈ TopManifold.boundary 3 X := (Γ.endpoint_mem e).2
  constructor
  · rintro rfl
    exact ⟨Γ.partner_ne d, ((Γ.component_inter d).ge (Or.inr rfl)).1⟩
  · rintro ⟨h, hc⟩
    rcases (Γ.component_inter d).le ⟨hc, he⟩ with h1 | h1
    · exact absurd (Γ.injective_endpoint h1) h
    · exact (Γ.injective_endpoint h1).symm

/-- An inessential arc is a loop of the graph: it returns to the boundary circle where it starts. -/
theorem fst_partner_eq {d : V × ZMod m} (h : P.IsInessential (component P Q (Γ.endpoint d))) :
    (Γ.partner d).1 = d.1 :=
  by_contra fun h1 => Γ.not_isInessential_of_fst_ne h1 h

/-- If only one arc ends at each boundary circle, then all arcs are essential. -/
theorem not_isInessential (Γ : IntersectionGraph P Q V 1) (d : V × ZMod 1) :
    ¬ P.IsInessential (component P Q (Γ.endpoint d)) := fun h =>
  Γ.partner_ne d (Prod.ext (Γ.fst_partner_eq h) (Subsingleton.elim _ _))

/-- The endpoint after a given one is the next place around the vertex where the other surface meets
its boundary circle. -/
theorem exists_next (v : V) (i : ZMod m) : ∃ (w : Circle) (s : ℝ), 0 < s ∧
    Γ.endpoint (v, i) = P.torus (Γ.puncture v, w) ∧
    Γ.endpoint (v, i + 1) = P.torus (Γ.puncture v, w * Circle.exp s) ∧
    ∀ t ∈ Ioo 0 s, P.torus (Γ.puncture v, w * Circle.exp t) ∉ Q.surface := by
  obtain ⟨θ, hmono, hθ⟩ := Γ.exists_angle v
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective i
  have hk : θ k < θ (k + 1) := hmono (Int.lt_succ k)
  refine ⟨Circle.exp (θ k), θ (k + 1) - θ k, sub_pos.2 hk, (hθ k).2, ?_, fun t ht hQ => ?_⟩
  · rw [← Circle.exp_add, add_sub_cancel, ← (hθ (k + 1)).2]
    push_cast
    rfl
  · rw [← Circle.exp_add] at hQ
    obtain ⟨l, hl⟩ := (Γ.range_angle hθ).ge hQ
    have h1 : k < l := hmono.lt_iff_lt.1 (by rw [hl]; linarith [ht.1])
    have h2 : l < k + 1 := hmono.lt_iff_lt.1 (by rw [hl]; linarith [ht.2])
    omega

/-- The labels at a vertex follow one another as the punctures along the second knot, or in the
opposite order. -/
theorem label_add_one : ∃ u : ℤˣ, ∀ i, ∃ s : ℝ, 0 < s ∧
    (Γ.label (i + 1) : Circle) = Γ.label i * Circle.exp (u * s) ∧
      ∀ t ∈ Ioo 0 s, Γ.label i * Circle.exp (u * t) ∉ Q.punctures := Γ.exists_label_next

/-- At each endpoint, the boundary circle at the vertex passes to the side of the other surface to
which the second knot passes at the label, or at each endpoint to the other side. -/
theorem sign_side : ∃ u : ℤˣ, ∀ (c : Q.Coorientation) v i w,
    Γ.endpoint (v, i) = P.torus (Γ.puncture v, w) → ∀ᶠ s in 𝓝 (0 : ℝ),
      (SignType.sign (c.side (P.torus (Γ.puncture v, w * Circle.exp s))) : ℤ) =
        u * Q.sign c (Γ.label i) * SignType.sign s := Γ.exists_sign_side

/-- Two graphs with the same vertices differ only in the endpoint at which the numbering around a
vertex starts. -/
theorem exists_rotation (h : Γ'.puncture = Γ.puncture) :
    ∃ c : V → ZMod m, ∀ v i, Γ'.endpoint (v, i) = Γ.endpoint (v, i + c v) := by
  have hv : ∀ v, ∃ c : ZMod m, ∀ i, Γ'.endpoint (v, i) = Γ.endpoint (v, i + c) := fun v => by
    obtain ⟨θ, hmono, hθ⟩ := Γ.exists_angle v
    obtain ⟨θ', hmono', hθ'⟩ := Γ'.exists_angle v
    obtain ⟨c, hc⟩ := exists_add_of_range_eq hmono hmono'
      ((Γ'.range_angle hθ').trans (by rw [h, Γ.range_angle hθ]))
    refine ⟨c, fun i => ?_⟩
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective i
    rw [(hθ' k).2, hc, h, ← (hθ (k + c)).2]
    push_cast
    rfl
  choose c hc using hv
  exact ⟨c, hc⟩

include Γ in
/-- The two surfaces have no isolated common point. -/
theorem mem_closure_diff {x : X} (hx : x ∈ P.surface ∩ Q.surface) :
    x ∈ closure ((P.surface ∩ Q.surface) \ {x}) := by
  obtain ⟨Φ, hΦ, hy⟩ := Γ.isTransverse x hx
  let y (ε : ℝ) : EuclideanHalfSpace 3 := ⟨vector ((Φ x).1 0 + |ε|, 0, 0),
    add_nonneg (Φ x).2 (abs_nonneg ε)⟩
  have hy0 : y 0 = Φ x := by
    refine Subtype.ext (PiLp.ext fun i => ?_)
    fin_cases i
    · show (Φ x).1 0 + |0| = (Φ x).1 0
      rw [abs_zero, add_zero]
    · exact ((hy x hΦ).1.1 hx.1).symm
    · exact ((hy x hΦ).2.1 hx.2).symm
  have hcont : Continuous y := Continuous.subtype_mk (vector.continuous.comp (by fun_prop)) _
  have hmem : y 0 ∈ Φ.target := hy0 ▸ Φ.map_source hΦ
  have hlim : Filter.Tendsto (fun ε => Φ.symm (y ε)) (𝓝[≠] 0) (𝓝 x) := by
    have h1 := (Φ.symm.continuousAt hmem).comp (f := y) hcont.continuousAt
    rw [ContinuousAt, Function.comp_apply, hy0, Φ.left_inv hΦ] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hlim ?_
  filter_upwards [nhdsWithin_le_nhds ((Φ.open_target.preimage hcont).mem_nhds hmem),
    self_mem_nhdsWithin] with ε hε hε0
  have h1 := hy _ (Φ.map_target hε)
  rw [Φ.right_inv hε] at h1
  refine ⟨⟨h1.1.2 rfl, h1.2.2 rfl⟩, fun h2 => hε0 ?_⟩
  have h3 : y ε = y 0 := by rw [hy0, ← mem_singleton_iff.1 h2, Φ.right_inv hε]
  have h4 : (Φ x).1 0 + |ε| = (Φ x).1 0 + |0| := congrArg (fun v : EuclideanHalfSpace 3 => v.1 0) h3
  simpa using h4

/-- A surface forms no graph with itself. -/
theorem isEmpty_self (P : MeridionalSurface ν X) (V : Type*) (m : ℕ) :
    IsEmpty (IntersectionGraph P P V m) := by
  refine ⟨fun Γ => ?_⟩
  obtain ⟨z, hz⟩ := P.nonempty_punctures
  obtain ⟨v, hv⟩ := Γ.puncture.surjective ⟨z, hz⟩
  obtain ⟨w, s, hs, -, -, h⟩ := Γ.exists_next v 0
  exact h (s / 2) ⟨half_pos hs, half_lt_self hs⟩ ((P.torus_mem_surface_iff _ _).2 (Γ.puncture v).2)

end IntersectionGraph

/-- The two intersection graphs have the same edges.  The vertices of either graph are the labels of
the other. -/
theorem IntersectionGraphs.exists_endpoint_eq {P : MeridionalSurface ν X}
    {Q : MeridionalSurface ν' X}
    {m n : ℕ} (G : IntersectionGraphs P Q V W m n) (d : V × ZMod m) : ∃ e : W × ZMod n,
      G.dual.endpoint e = G.graph.endpoint d ∧
      G.dual.endpoint (G.dual.partner e) = G.graph.endpoint (G.graph.partner d) ∧
      G.dual.puncture e.1 = G.graph.label d.2 ∧ G.dual.label e.2 = G.graph.puncture d.1 := by
  have h := G.graph.endpoint_mem d
  obtain ⟨e, he⟩ := G.dual.range_endpoint.ge ⟨⟨h.1.2, h.1.1⟩, h.2⟩
  refine ⟨e, he, ?_, ?_, ?_⟩
  · have h1 := (G.dual.component_inter e).ge (Or.inr rfl)
    rw [component_comm, he] at h1
    refine ((G.graph.component_inter d).le h1).resolve_left fun h2 => ?_
    exact G.dual.partner_ne e (G.dual.injective_endpoint (h2.trans he.symm))
  · obtain ⟨w, hw⟩ := G.dual.exists_eq_torus_puncture e
    obtain ⟨w', hw'⟩ := G.graph.exists_eq_torus d.1 d.2
    exact Subtype.ext (congrArg Prod.fst (Q.injective_torus (hw.symm.trans (he.trans hw'))))
  · obtain ⟨w, hw⟩ := G.graph.exists_eq_torus_puncture d
    obtain ⟨w', hw'⟩ := G.dual.exists_eq_torus e.1 e.2
    exact Subtype.ext (congrArg Prod.fst (P.injective_torus (hw'.symm.trans (he.trans hw))))

section SolidTorus

open SolidTorusLevels

/-- Two annuli of the solid torus are transverse, but they do not meet essentially: each arc joins
the two boundary circles of one annulus and cuts a half disc from the other. -/
theorem not_meetEssentially_annuli :
    IsTransverse diameterSurface collarSurface ∧
    ¬ MeetEssentially diameterSurface collarSurface := by
  refine ⟨fun x hx => ?_, fun h => ?_⟩
  · obtain ⟨Φ, hΦ, h1, h2⟩ := exists_chart_collar hx.2
    exact ⟨Φ, hΦ, fun y hy => ⟨h1 hx.1 y hy, h2 y hy⟩⟩
  · exact (h.essential _ ⟨boundaryTorus_mem_commonPoints, (SolidTorusLevels.boundaryTorus _).2⟩).1
      (isBoundaryParallelRel_diameter (connectedComponentIn_subset _ _))

/-- These arcs are inessential in the first annulus and essential in the second. -/
theorem isInessential_diameterSurface {x : SolidTorus}
    (hx : x ∈ diameterSurface.surface ∩ collarSurface.surface ∩ TopManifold.boundary 3 SolidTorus) :
    diameterSurface.IsInessential (component diameterSurface collarSurface x) ∧
      ¬ collarSurface.IsInessential (component diameterSurface collarSurface x) :=
  ⟨isBoundaryParallelRel_diameter (connectedComponentIn_subset _ _),
    not_isBoundaryParallelRel_collar hx.1 hx.2⟩

/-- A knot may cross a cooriented meridional surface once.  Such a surface does not separate the
exterior, and no side function is continuous on the whole exterior. -/
theorem punctures_discSurface : discSurface.punctures = {1} ∧
    Nonempty discSurface.Coorientation ∧
      ∀ c : discSurface.Coorientation, ¬ Continuous c.side := by
  have h1 : discSurface.punctures = {1} := by
    ext z
    show discSurface.torus (z, 1) ∈ discSurface.surface ↔ _
    rw [torus_discSurface]
    exact argHeight_eq_zero_iff
  refine ⟨h1, ⟨discSide⟩, fun c h => ?_⟩
  have : Unique discSurface.punctures := (Equiv.setCongr h1).unique
  have h2 := discSurface.sum_sign c h
  rw [Fintype.sum_unique] at h2
  exact Units.ne_zero _ h2

/-- Two meridian discs of the solid torus do not form a meridional surface. -/
theorem surface_ne_discs (P : MeridionalSurface ν SolidTorus) :
    P.surface ≠ {x | discHeight x = 0} := fun h =>
  not_isConnected_discHeight (h ▸ P.isPlanar.1)

end SolidTorus

section TorusKnot

open TorusKnotLevels

/-- The torus knot crosses the level sphere at the fourth roots of unity, upwards and downwards in
turn. -/
theorem sign_torusKnot (k : ZMod 4) :
    sphereSurface.sign sphereSide (spherePuncture k) = if Even k.val then 1 else -1 :=
  sign_spherePuncture k

/-- The level sphere and the Clifford torus meet essentially. -/
theorem meetEssentially_torusKnot : MeetEssentially sphereSurface annulusSurface := meetEssentially

/-- There are meridional surfaces that meet essentially, the first for a knot in the 3-sphere. -/
theorem exists_meetEssentially :
    ∃ (ν : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (M' X : Type)
      (_ : TopologicalSpace M') (_ : TopologicalSpace X) (ν' : Circle × ℂ → M')
      (P : MeridionalSurface ν X) (Q : MeridionalSurface ν' X),
      MeetEssentially P Q ∧ (P.surface ∩ Q.surface).Nonempty :=
  ⟨_, _, _, _, _, _, sphereSurface, annulusSurface, meetEssentially, corner 0 0,
    ((exists_corner_iff _).1 ⟨0, 0, rfl⟩).1⟩

/-- On the level sphere, each arc joins two opposite vertices and has two different labels.  On the
annulus, the vertices and the labels change places. -/
theorem exists_graphs_torusKnot :
    ∃ G : IntersectionGraphs sphereSurface annulusSurface (ZMod 4) (ZMod 2) 2 4,
      ∀ k i, G.graph.partner (k, i) = (k + 2, i + 1) ∧ G.dual.partner (i, k) = (i + 1, k + 2) :=
  ⟨graphs, fun _ _ => ⟨rfl, rfl⟩⟩

/-- These graphs obey the parity rule: they are two labelled graphs with signs, paired with each
other. -/
theorem exists_pairing_torusKnot : ∃ h h',
    Nonempty ((sphereGraph.toLabelledGraph sphereSide annulusSide h).Pairing
      (annulusGraph.toLabelledGraph annulusSide sphereSide h')) := by
  have h1 (k) : sphereSurface.sign sphereSide (spherePuncture k) = sphereLabelled.vertexSign k := by
    rw [sign_spherePuncture]
    exact if_congr Iff.rfl rfl rfl
  have h2 (i) : annulusSurface.sign annulusSide (annulusPuncture i) =
      annulusLabelled.vertexSign i := by
    rw [sign_annulusPuncture]
    exact if_congr Iff.rfl rfl rfl
  have h (d : ZMod 4 × ZMod 2) :
      sphereSurface.sign sphereSide (spherePuncture (d.1 + 2)) *
          annulusSurface.sign annulusSide (annulusPuncture (d.2 + 1)) =
        -(sphereSurface.sign sphereSide (spherePuncture d.1) *
          annulusSurface.sign annulusSide (annulusPuncture d.2)) := by
    simp only [h1, h2]
    exact sphereLabelled.parity_rule d
  have h' (d : ZMod 2 × ZMod 4) :
      annulusSurface.sign annulusSide (annulusPuncture (d.1 + 1)) *
          sphereSurface.sign sphereSide (spherePuncture (d.2 + 2)) =
        -(annulusSurface.sign annulusSide (annulusPuncture d.1) *
          sphereSurface.sign sphereSide (spherePuncture d.2)) := by
    simp only [h1, h2]
    exact annulusLabelled.parity_rule d
  refine ⟨h, h', ⟨?_⟩⟩
  have hext : ∀ {V : Type} {m : ℕ} (Γ Γ' : Knot.LabelledGraph V m), Γ.partner = Γ'.partner →
      Γ.vertexSign = Γ'.vertexSign → Γ.labelSign = Γ'.labelSign → Γ = Γ' := by
    rintro _ _ ⟨⟩ ⟨⟩ rfl rfl rfl
    rfl
  have e : sphereGraph.toLabelledGraph sphereSide annulusSide h = sphereLabelled :=
    hext _ _ (Equiv.ext fun _ => rfl) (funext h1) (funext h2)
  have e' : annulusGraph.toLabelledGraph annulusSide sphereSide h' = annulusLabelled :=
    hext _ _ (Equiv.ext fun _ => rfl) (funext h2) (funext h1)
  rw [e, e']
  exact pairing

end TorusKnot

end Published5.MeridionalSurface
