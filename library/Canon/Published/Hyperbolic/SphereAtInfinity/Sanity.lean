import Canon.Lemmas.Geometry.InversionBall
import Canon.Lemmas.Hyperbolic.HalfSpaceModelLow
import Canon.Lemmas.Hyperbolic.IdealVertex
import Canon.Lemmas.Links.Hyperbolic.IsometryForm
import Canon.Published.Hyperbolic.SphereAtInfinity

/-!
# Tests for the sphere at infinity

Hyperbolic space with its sphere at infinity is a closed ball. Convergence to a point at infinity is
read in coordinates and by geodesic rays: each ray has one endpoint. Points of hyperbolic space that
leave every compact set approach the sphere at infinity, whose points are separated. In dimension
three the sphere is the Riemann sphere.
-/

noncomputable section

open Filter Hyperbolic Topology
open scoped RealInnerProductSpace

namespace Published.Hyperbolic.SphereAtInfinitySanity

variable {n : ℕ}

/-- The points of hyperbolic space and of its sphere at infinity in the one-point
compactification. -/
def toOnePoint : closedHalfSpace n → OnePoint (EuclideanSpace ℝ (Fin (n + 1))) :=
  Sum.elim (fun x => ((x.1 : EuclideanSpace ℝ (Fin (n + 1))) :
    OnePoint (EuclideanSpace ℝ (Fin (n + 1))))) (OnePoint.map fun a => vector a 0)

/-- The topology is that of the one-point compactification. -/
theorem isEmbedding_toOnePoint : IsEmbedding (toOnePoint (n := n)) := by
  refine ⟨⟨rfl⟩, ?_⟩
  have hinj : Function.Injective fun a : EuclideanSpace ℝ (Fin n) => vector a 0 := fun a b h => by
    ext i
    rw [← vector_castSucc a 0 i, show vector a 0 = vector b 0 from h, vector_castSucc]
  have key : ∀ (x : HalfSpaceModel n) (p : OnePoint (EuclideanSpace ℝ (Fin n))),
      toOnePoint (n := n) (Sum.inl x) ≠ toOnePoint (n := n) (Sum.inr p) := fun x p h => by
    induction p using OnePoint.rec with
    | infty => exact OnePoint.coe_ne_infty _ h
    | coe a =>
      have h' := OnePoint.coe_injective h
      exact x.2.ne' (by rw [h', vector_last])
  rintro (x | p) (y | q) h
  · exact congrArg Sum.inl (Subtype.ext (OnePoint.coe_injective h))
  · exact (key _ _ h).elim
  · exact (key _ _ h.symm).elim
  · exact congrArg Sum.inr (Option.map_injective hinj h)

/-- The inversion of Euclidean space about `c`, which has the value `∞` at `c`, is continuous. -/
theorem continuous_inversion {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [ProperSpace E] [DecidableEq E] (c : E) :
    Continuous (Function.update
      (fun x => ((EuclideanGeometry.inversion c (√2) x : E) : OnePoint E)) c OnePoint.infty) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases h : x = c
  · subst h
    refine continuousAt_update_same.2 ?_
    have h1 := EuclideanGeometry.tendsto_inversion_nhdsNE_center_cobounded (c := x)
      (R := √2) (by positivity)
    rw [Metric.cobounded_eq_cocompact, ← coclosedCompact_eq_cocompact] at h1
    exact OnePoint.tendsto_coe_infty.comp h1
  · refine (continuousAt_update_of_ne h).2 (OnePoint.continuous_coe.continuousAt.comp ?_)
    exact continuousAt_const.inversion continuousAt_const continuousAt_id h

/-- Hyperbolic space with its sphere at infinity is a closed ball: hyperbolic space is the interior
and the sphere at infinity is the boundary. -/
theorem exists_homeomorph_closedBall :
    ∃ h : closedHalfSpace n ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      (∀ x, ‖(h (Sum.inl x)).1‖ < 1) ∧ ∀ p, ‖(h (Sum.inr p)).1‖ = 1 := by
  classical
  let c : EuclideanSpace ℝ (Fin (n + 1)) := -EuclideanSpace.single (Fin.last n) 1
  have hc : ‖c‖ = 1 := by simp [c]
  have hi : ∀ y, ⟪y, c⟫ = -y (Fin.last n) := fun y => by
    simp [c, EuclideanSpace.inner_single_right]
  let I := EuclideanGeometry.inversion c (√2)
  have hI : ∀ y, I (I y) = y := EuclideanGeometry.inversion_inversion c (by positivity)
  let g := Function.update (fun x => (I x : OnePoint (EuclideanSpace ℝ (Fin (n + 1))))) c
    OnePoint.infty
  -- each point of the ball is a point of the closed half-space
  have key : ∀ x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      ∃ z : closedHalfSpace n, toOnePoint z = g x ∧ (‖x.1‖ < 1 ↔ ∃ y, z = Sum.inl y) := by
    intro x
    by_cases hx : x.1 = c
    · refine ⟨Sum.inr OnePoint.infty, ?_, ?_⟩
      · simp only [g]
        rw [hx, Function.update_self]
        rfl
      · rw [hx, hc]
        simp
    · have hg : g x = (I x.1 : EuclideanSpace ℝ (Fin (n + 1))) := Function.update_of_ne hx _ _
      have hx' := EuclideanGeometry.inner_inversion_neg_iff hc hx
      rw [hi, neg_lt_zero] at hx'
      rw [hg]
      by_cases h1 : ‖x.1‖ < 1
      · exact ⟨Sum.inl ⟨I x.1, hx'.2 h1⟩, rfl, iff_of_true h1 ⟨_, rfl⟩⟩
      · have h2 := (EuclideanGeometry.inner_inversion_eq_zero_iff hc hx).2
          ((mem_closedBall_zero_iff.1 x.2).antisymm (not_lt.1 h1))
        rw [hi, neg_eq_zero] at h2
        refine ⟨Sum.inr ((WithLp.toLp 2 fun i : Fin n => I x.1 i.castSucc :
          EuclideanSpace ℝ (Fin n)) : OnePoint (EuclideanSpace ℝ (Fin n))),
          congrArg OnePoint.some ?_, iff_of_false h1 ?_⟩
        · ext i
          refine Fin.lastCases ?_ (fun i => ?_) i
          · rw [vector_last]
            exact h2.symm
          · rw [vector_castSucc]
        · rintro ⟨y, hy⟩
          exact Sum.inr_ne_inl hy
  choose F hF hF' using key
  have hFc : Continuous F := isEmbedding_toOnePoint.continuous_iff.2
    (((continuous_inversion c).comp continuous_subtype_val).congr fun x => (hF x).symm)
  have hFi : Function.Injective F := fun x y hxy => by
    have h := (hF x).symm.trans ((congrArg toOnePoint hxy).trans (hF y))
    refine Subtype.ext ?_
    by_cases hx : x.1 = c <;> by_cases hy : y.1 = c
    · rw [hx, hy]
    · simp only [g] at h
      rw [hx, Function.update_self, Function.update_of_ne hy] at h
      exact (OnePoint.coe_ne_infty _ h.symm).elim
    · simp only [g] at h
      rw [hy, Function.update_self, Function.update_of_ne hx] at h
      exact (OnePoint.coe_ne_infty _ h).elim
    · simp only [g] at h
      rw [Function.update_of_ne hy, Function.update_of_ne hx] at h
      rw [← hI x.1, ← hI y.1, OnePoint.coe_injective h]
  have hFs : Function.Surjective F := by
    have hv : ∀ v : EuclideanSpace ℝ (Fin (n + 1)), 0 ≤ v (Fin.last n) → ∀ z, toOnePoint z = v →
        ∃ x, F x = z := fun v h0 z hz => by
      have h1 : v ≠ c := EuclideanGeometry.ne_of_inner_nonpos hc (by rw [hi]; linarith)
      have h2 : I v ≠ c := fun h => h1 ((EuclideanGeometry.inversion_eq_center (by positivity)).1 h)
      have h3 : ‖I v‖ ≤ 1 := (EuclideanGeometry.inner_inversion_nonpos_iff hc h2).1 (by
        rw [hi]
        exact neg_nonpos.2 ((congrArg (fun w => w (Fin.last n)) (hI v)).symm ▸ h0))
      refine ⟨⟨I v, mem_closedBall_zero_iff.2 h3⟩, isEmbedding_toOnePoint.injective ?_⟩
      rw [hF, hz]
      exact (Function.update_of_ne h2 _ _).trans (congrArg OnePoint.some (hI v))
    rintro (y | p)
    · exact hv y.1 y.2.le _ rfl
    · induction p using OnePoint.rec with
      | infty =>
        refine ⟨⟨c, mem_closedBall_zero_iff.2 hc.le⟩, isEmbedding_toOnePoint.injective ?_⟩
        exact (hF _).trans (Function.update_self _ _ _)
      | coe a => exact hv (vector a 0) (vector_last a 0).ge _ rfl
  have : T2Space (closedHalfSpace n) := isEmbedding_toOnePoint.t2Space
  have hF1 := isHomeomorph_iff_continuous_bijective.2 ⟨hFc, hFi, hFs⟩
  have h2 : ∀ z, F (hF1.homeomorph.symm z) = z := hF1.homeomorph.apply_symm_apply
  refine ⟨hF1.homeomorph.symm, fun x => (hF' _).2 ⟨x, h2 _⟩, fun p => ?_⟩
  refine (mem_closedBall_zero_iff.1 (Subtype.prop _)).antisymm (not_lt.1 fun h => ?_)
  obtain ⟨y, hy⟩ := (hF' _).1 h
  exact Sum.inr_ne_inl ((h2 _).symm.trans hy)

/-- The point `(a, r)` tends to `a` as its height `r` tends to zero. -/
theorem tendsto_point_coe (a : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun r : Set.Ioi (0 : ℝ) => point a r r.2) (comap Subtype.val (𝓝 0))
      (nhdsAtInfinity a) :=
  tendsto_nhdsAtInfinity_coe.2
    ((continuous_vector.tendsto (a, 0)).comp (tendsto_const_nhds.prodMk_nhds tendsto_comap))

/-- Points tend to `∞` if their heights tend to infinity. -/
theorem tendsto_infty_of_height {ι : Type*} {l : Filter ι} {f : ι → HalfSpaceModel n}
    (h : Tendsto (fun i => (f i).height) l atTop) : Tendsto f l (nhdsAtInfinity OnePoint.infty) :=
  tendsto_nhdsAtInfinity_infty.2 (tendsto_atTop_mono (fun i => height_le_norm (f i)) h)

/-- Points also tend to `∞` if they stay at the height one and lie over points of the bounding
plane whose norms tend to infinity. -/
theorem tendsto_infty_of_base {ι : Type*} {l : Filter ι} {a : ι → EuclideanSpace ℝ (Fin n)}
    (h : Tendsto (fun i => ‖a i‖) l atTop) :
    Tendsto (fun i => point (a i) 1 one_pos) l (nhdsAtInfinity OnePoint.infty) := by
  refine tendsto_nhdsAtInfinity_infty.2 (tendsto_atTop_mono (fun i => ?_) h)
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [norm_coe_sq, base_point, le_add_iff_nonneg_right]
  exact sq_nonneg _

/-- Distinct points at infinity have disjoint neighbourhoods. -/
theorem disjoint_nhdsAtInfinity {p q : OnePoint (EuclideanSpace ℝ (Fin n))} (h : p ≠ q) :
    Disjoint (nhdsAtInfinity p) (nhdsAtInfinity q) := by
  by_contra h'
  have : (nhdsAtInfinity p ⊓ nhdsAtInfinity q).NeBot := neBot_iff.2 fun h0 => h' (disjoint_iff.2 h0)
  exact h (eq_of_tendsto_nhdsAtInfinity (f := id) (l := nhdsAtInfinity p ⊓ nhdsAtInfinity q)
    (tendsto_id'.2 inf_le_left) (tendsto_id'.2 inf_le_right))

/-- The neighbourhoods of the whole sphere at infinity are the complements of bounded sets. -/
theorem iSup_nhdsAtInfinity :
    ⨆ p : OnePoint (EuclideanSpace ℝ (Fin n)), nhdsAtInfinity p = cocompact (HalfSpaceModel n) := by
  refine le_antisymm (iSup_le nhdsAtInfinity_le_cocompact) (le_iff_ultrafilter.2 fun U hU => ?_)
  obtain ⟨p, hp⟩ := exists_le_nhdsAtInfinity U hU
  exact hp.trans (le_iSup nhdsAtInfinity p)

/-- Each geodesic ray converges to exactly one point of the sphere at infinity. -/
theorem existsUnique_tendsto_ray {f : ℝ → HalfSpaceModel n}
    (hf : ∀ s t, 0 ≤ s → 0 ≤ t → dist (f s) (f t) = |s - t|) :
    ∃! p, Tendsto f atTop (nhdsAtInfinity p) := by
  have hc : Tendsto f atTop (cocompact (HalfSpaceModel n)) := by
    refine tendsto_cocompact_of_tendsto_dist_comp_atTop (f 0) (tendsto_id.congr' ?_)
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [hf t 0 ht le_rfl, sub_zero, abs_of_nonneg ht, id]
  have key : ∀ U : Ultrafilter ℝ, (U : Filter ℝ) ≤ atTop → ∃ p, Tendsto f U (nhdsAtInfinity p) :=
    fun U hU => exists_le_nhdsAtInfinity (U.map f) (hc.mono_left hU)
  -- the level at a limit point decreases exponentially along the ray
  have hlevel : ∀ (U : Ultrafilter ℝ) (p), (U : Filter ℝ) ≤ atTop →
      Tendsto f U (nhdsAtInfinity p) → ∀ s, 0 ≤ s →
        horoLevel p (f s) = horoLevel p (f 0) * Real.exp (-s) := by
    intro U p hU hp s hs
    have h1 := (tendsto_cosh_div_cosh p (f s) (f 0)).comp hp
    have h2 : Tendsto (fun t => Real.cosh (t - s) / Real.cosh t) atTop (𝓝 (Real.exp (-s))) := by
      have h3 : Tendsto (fun t : ℝ => (Real.exp (-s) + Real.exp (s - 2 * t)) /
          (1 + Real.exp (-(2 * t)))) atTop (𝓝 ((Real.exp (-s) + 0) / (1 + 0))) := by
        refine Tendsto.div (tendsto_const_nhds.add ?_) (tendsto_const_nhds.add ?_) (by norm_num)
        · exact Real.tendsto_exp_atBot.comp (tendsto_atBot_add_const_left _ s
            (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop two_pos)))
        · exact Real.tendsto_exp_atBot.comp
            (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop two_pos))
      rw [add_zero, add_zero, div_one] at h3
      refine h3.congr fun t => ?_
      rw [Real.cosh_eq, Real.cosh_eq, div_div_div_cancel_right₀ two_ne_zero,
        div_eq_div_iff (by positivity) (by positivity)]
      simp only [add_mul, mul_add, ← Real.exp_add, mul_one]
      ring_nf
    have h4 : Tendsto (fun t => Real.cosh (dist (f s) (f t)) / Real.cosh (dist (f 0) (f t))) U
        (𝓝 (Real.exp (-s))) := by
      refine (h2.mono_left hU).congr' ?_
      filter_upwards [hU (eventually_ge_atTop 0)] with t ht
      rw [hf s t hs ht, hf 0 t le_rfl ht, Real.cosh_abs, Real.cosh_abs, ← Real.cosh_neg (s - t),
        neg_sub, zero_sub, Real.cosh_neg]
    rw [← tendsto_nhds_unique h1 h4, mul_div_cancel₀ _ (horoLevel_pos _ _).ne']
  obtain ⟨p, hp⟩ := key (Ultrafilter.of atTop) (Ultrafilter.of_le _)
  refine ⟨p, (tendsto_iff_ultrafilter _ _ _).2 fun U hU => ?_, fun q hq => ?_⟩
  · obtain ⟨q, hq⟩ := key U hU
    have h : q = p := by
      by_contra h
      obtain ⟨c, hc, hle⟩ := exists_le_horoLevel_mul h
      have h0 : Tendsto (fun s => horoLevel q (f 0) * Real.exp (-s) *
          (horoLevel p (f 0) * Real.exp (-s))) atTop (𝓝 0) := by
        have he := Real.tendsto_exp_neg_atTop_nhds_zero
        simpa using (he.const_mul (horoLevel q (f 0))).mul (he.const_mul (horoLevel p (f 0)))
      refine hc.not_ge (ge_of_tendsto h0 ?_)
      filter_upwards [eventually_ge_atTop 0] with s hs
      rw [← hlevel U q hU hq s hs, ← hlevel _ p (Ultrafilter.of_le _) hp s hs]
      exact hle (f s)
    exact h ▸ hq
  · exact eq_of_tendsto_nhdsAtInfinity (hq.mono_left (Ultrafilter.of_le atTop)) hp

/-- In dimension three these are the neighbourhoods of the points of the Riemann sphere, the sphere
at infinity of the upper half-space of the pairs `(z, t)`. -/
theorem tendsto_upperHalfSpace {ι : Type*} {l : Filter ι} {f : ι → UpperHalfSpace}
    (w : OnePoint ℂ) :
    Tendsto (fun i => upperHalfSpaceIsometryEquiv (f i)) l
      (nhdsAtInfinity (w.map fun z => !₂[z.re, z.im])) ↔ Tendsto f l (idealNhds w) := by
  let φ : ℂ × ℝ ≃ₜ EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun p => !₂[p.1.re, p.1.im, p.2]
      invFun := fun v => (Complex.equivRealProdCLM.symm (v 0, v 1), v 2)
      left_inv := fun p => Prod.ext (Complex.ext (by simp) (by simp)) (by simp)
      right_inv := fun v => by ext i; fin_cases i <;> simp
      continuous_toFun := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
        fin_cases i
        · exact Complex.continuous_re.comp continuous_fst
        · exact Complex.continuous_im.comp continuous_fst
        · exact continuous_snd)
      continuous_invFun := by fun_prop }
  have hφ : ∀ x : UpperHalfSpace, (upperHalfSpaceIsometryEquiv x).1 = φ (x.z, x.t) := fun _ => rfl
  induction w using OnePoint.rec with
  | infty =>
    rw [OnePoint.map_infty, tendsto_nhdsAtInfinity_infty, tendsto_idealNhds_infty_iff,
      tendsto_norm_atTop_iff_cobounded, Metric.cobounded_eq_cocompact, ← φ.comap_cocompact,
      tendsto_comap_iff]
    rfl
  | coe z =>
    have hz : vector !₂[z.re, z.im] 0 = φ (z, 0) := by
      ext i
      fin_cases i <;> rfl
    rw [OnePoint.map_some, tendsto_nhdsAtInfinity_coe, tendsto_idealNhds_coe_iff, hz,
      φ.isInducing.tendsto_nhds_iff]
    rfl

end Published.Hyperbolic.SphereAtInfinitySanity

end
