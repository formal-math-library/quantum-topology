import Canon.Published3.Topology.HoleMeridian
import Canon.Knot.DiscStringLink.Meridian
import Canon.Lemmas.Braid.PlatExterior.SliceLoops
import Mathlib.Topology.Separation.Connected
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Tests for the meridians of holes

The meridians of the holes of a rectangle with `n` round holes generate its fundamental group
freely, a meridian dies when its hole is filled, the circle is run through counterclockwise, no
circle surrounds two punctures, and the standard meridians of a punctured disc along arcs are of
this kind.
-/

namespace Published3.HoleMeridianSanity

open Set Metric

variable {X : Set ℂ} {c : ℂ} {r : ℝ}

/-- After a quarter of the time the loop has made a counterclockwise quarter turn. -/
theorem circleLoop_quarter (h : SurroundsHole X c r) (p : X) (hp : dist (p : ℂ) c = r) :
    (circleLoop h p hp ⟨1 / 4, by norm_num, by norm_num⟩ : ℂ) = c + Complex.I * (p - c) := by
  change _ + Complex.exp (2 * Real.pi * ((1 / 4 : ℝ) : ℂ) * Complex.I) * _ = _
  have h : (2 * Real.pi * ((1 / 4 : ℝ) : ℂ) * Complex.I) = Real.pi / 2 * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_pi_div_two_mul_I]

/-- No circle surrounds both punctures of the plane without `0` and `1`. -/
theorem notMem_closedBall (hC : SurroundsHole ({0, 1}ᶜ : Set ℂ) c r)
    (h : (0 : ℂ) ∈ closedBall c r) : (1 : ℂ) ∉ closedBall c r := by
  intro h1
  have h2 : closedBall c r \ ({0, 1}ᶜ : Set ℂ) = {0, 1} := by
    rw [sdiff_compl]
    exact inter_eq_right.2 (insert_subset h (singleton_subset_iff.2 h1))
  have h3 := hC.2
  rw [h2] at h3
  exact h3.isPreconnected.infinite_of_nontrivial ⟨0, by simp, 1, by simp, zero_ne_one⟩
    (toFinite _)

/-- **Free generators**: the fundamental group of a rectangle with round holes about the points
`0, …, n - 1` is free on the meridians of the holes along straight paths. -/
theorem exists_mulEquiv_freeGroup {n : ℕ} (hn : 1 ≤ n) :
    ∃ (b : Braid.PlatExterior.slice n) (p : Fin n → Braid.PlatExterior.slice n)
      (γ : ∀ k, Path b (p k))
      (h : ∀ k : Fin n, SurroundsHole (Braid.PlatExterior.slice n) (k : ℕ) (1 / 8))
      (hp : ∀ k, dist (p k : ℂ) (k : ℕ) = 1 / 8)
      (e : FundamentalGroup (Braid.PlatExterior.slice n) b ≃* FreeGroup (Fin n)),
      ∀ k, (∀ t, (γ k t : ℂ) ∈ segment ℝ (b : ℂ) (p k)) ∧
        e (holeMeridian (h k) (γ k) (hp k)) = FreeGroup.of k := by
  obtain ⟨e, he⟩ := Braid.PlatExterior.exists_mulEquiv_slice hn
  have h : ∀ k : Fin n, SurroundsHole (Braid.PlatExterior.slice n) (k : ℕ) (1 / 8) := by
    refine fun k => ⟨fun x hx =>
      Braid.PlatExterior.mem_slice_of_norm_sub_eq k (mem_sphere_iff_norm.1 hx), ?_⟩
    have h : closedBall ((k : ℕ) : ℂ) (1 / 8) \ Braid.PlatExterior.slice n =
        ball ((k : ℕ) : ℂ) (1 / 8) := by
      ext x
      rw [mem_sdiff, mem_closedBall_iff_norm, mem_ball_iff_norm]
      constructor
      · rintro ⟨h1, h2⟩
        exact lt_of_le_of_ne h1 fun h3 =>
          h2 (Braid.PlatExterior.mem_slice_of_norm_sub_eq k h3)
      · exact fun h1 => ⟨h1.le, fun h2 => absurd (h2.2 k) (not_le.2 h1)⟩
    rw [h]
    exact ((convex_ball _ _).isPathConnected (nonempty_ball.2 (by norm_num))).isConnected
  have hp : ∀ k : Fin n, dist (Braid.PlatExterior.lowPointSlice k : ℂ) (k : ℕ) = 1 / 8 :=
    fun k => by rw [Complex.dist_eq]; exact Braid.PlatExterior.norm_lowPoint_sub _
  refine ⟨Braid.PlatExterior.sliceBase hn, Braid.PlatExterior.lowPointSlice,
    Braid.PlatExterior.approach, h, hp, e, fun k => ⟨fun t => ?_, ?_⟩⟩
  · exact ⟨1 - t, t, sub_nonneg.2 t.2.2, t.2.1, by ring,
      (Braid.PlatExterior.coe_lowPath_apply _ _ t).symm⟩
  · have hloop : circleLoop (h k) _ (hp k) = Braid.PlatExterior.circleLoop k := by
      refine Path.ext (funext fun t => Subtype.ext ?_)
      change ((k : ℕ) : ℂ) + _ * (Braid.PlatExterior.lowPoint k - (k : ℕ)) =
        Braid.Straighten.slotCircle k (1 / 8) t
      rw [Braid.Straighten.slotCircle_apply, Braid.PlatExterior.lowPoint]
      ring
    rw [holeMeridian, hloop]
    exact he k

/-- **Filling a hole** kills its meridian. -/
theorem map_holeMeridian_eq_one (h : SurroundsHole X c r) {b p : X} (γ : Path b p)
    (hp : dist (p : ℂ) c = r) :
    FundamentalGroup.map (ContinuousMap.inclusion
      (subset_union_left : X ⊆ X ∪ closedBall c r)) b (holeMeridian h γ hp) = 1 := by
  set f := ContinuousMap.inclusion (subset_union_left : X ⊆ X ∪ closedBall c r)
  have hB : SimplyConnectedSpace (closedBall c r) := by
    have := (convex_closedBall c r).contractibleSpace
      ⟨c, mem_closedBall_self h.radius_pos.le⟩
    infer_instance
  -- the circle shrinks in its disc
  have hL : ((circleLoop h p hp).map f.continuous).Homotopic (Path.refl (f p)) := by
    let q : closedBall c r := ⟨p, mem_closedBall.2 hp.le⟩
    have hmem : ∀ t, (circleLoop h p hp t : ℂ) ∈ closedBall c r := fun t => by
      have h : (2 * Real.pi * t * Complex.I : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
        push_cast
        rfl
      change _ + Complex.exp (2 * Real.pi * t * Complex.I) * _ ∈ _
      rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_mul, h,
        Complex.norm_exp_ofReal_mul_I, one_mul, ← Complex.dist_eq, hp]
    let L : Path q q :=
      { toFun := fun t => ⟨circleLoop h p hp t, hmem t⟩
        continuous_toFun := by fun_prop
        source' := Subtype.ext (show ((circleLoop h p hp 0 : X) : ℂ) = p by rw [Path.source])
        target' := Subtype.ext (show ((circleLoop h p hp 1 : X) : ℂ) = p by rw [Path.target]) }
    let g := ContinuousMap.inclusion (subset_union_right : closedBall c r ⊆ X ∪ _)
    exact (SimplyConnectedSpace.paths_homotopic L (Path.refl q)).map g
  change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
    (((γ.trans (circleLoop h p hp)).trans γ.symm).map f.continuous)) = _
  rw [Path.map_trans, Path.map_trans]
  have h : (((γ.map f.continuous).trans ((circleLoop h p hp).map f.continuous)).trans
      (γ.map f.continuous).symm).Homotopic (Path.refl (f b)) :=
    (((Path.Homotopic.refl _).hcomp hL).trans ⟨Path.Homotopy.transRefl _⟩ |>.hcomp
      (Path.Homotopic.refl _)).trans (Path.Homotopic.symm ⟨Path.Homotopy.reflTransSymm _⟩)
  exact congrArg FundamentalGroup.fromPath (Quotient.sound h)

/-- **The standard meridians of a punctured disc** along arcs to the punctures are meridians. -/
theorem exists_holeMeridian_eq {k : ℕ} {p : Fin k → ℂ} {b : DiscStringLink.puncturedDisc p}
    {a : Fin k → C(unitInterval, ℂ)}
    {e : FreeGroup (Fin k) →* (FundamentalGroup (DiscStringLink.puncturedDisc p) b)ᵐᵒᵖ}
    (h : DiscStringLink.IsMeridianHom a e) (j : Fin k) :
    ∃ (r : ℝ) (h : SurroundsHole (DiscStringLink.puncturedDisc p) (p j) r)
      (q : DiscStringLink.puncturedDisc p) (γ : Path b q) (hq : dist (q : ℂ) (p j) = r),
      e (FreeGroup.of j) = MulOpposite.op (holeMeridian h γ hq) := by
  obtain ⟨r, τ, c, hr, hdisc, hother, hτ, -, hc, he⟩ := h j
  have hmem : ∀ x ∈ closedBall (p j) r, x ≠ p j → x ∈ DiscStringLink.puncturedDisc p := by
    rintro x hx hxj
    refine ⟨hdisc hx, ?_⟩
    rintro ⟨l, rfl⟩
    exact hother l (fun hl => hxj (by rw [hl])) hx
  have hC : SurroundsHole (DiscStringLink.puncturedDisc p) (p j) r := by
    refine ⟨fun x hx => hmem x (sphere_subset_closedBall hx) (ne_of_mem_sphere hx hr.ne'), ?_⟩
    have h1 : closedBall (p j) r \ DiscStringLink.puncturedDisc p = {p j} := by
      ext x
      constructor
      · rintro ⟨h2, h3⟩
        by_contra h4
        exact h3 (hmem x h2 h4)
      · rintro rfl
        exact ⟨mem_closedBall_self hr.le, fun h2 => h2.2 ⟨j, rfl⟩⟩
    rw [h1]
    exact isConnected_singleton
  -- the first third of the loop runs along the arc
  let q : DiscStringLink.puncturedDisc p := c ⟨1 / 3, by norm_num, by norm_num⟩
  let γ : Path b q :=
    { toFun := fun t => c ⟨t / 3, by linarith [t.2.1], by linarith [t.2.2]⟩
      continuous_toFun := by fun_prop
      source' := (congrArg c (Subtype.ext (by simp))).trans c.source
      target' := rfl }
  have hqa : (q : ℂ) = a j τ := by
    rw [hc, DiscStringLink.meridianCurve, if_pos le_rfl]
    congr 1
    rw [show (3 * (1 / 3) * (τ : ℝ)) = τ by ring, projIcc_val]
  have hq : dist (q : ℂ) (p j) = r := by
    rw [hqa, Complex.dist_eq]
    exact hτ
  refine ⟨r, hC, q, γ, hq, he.trans (congrArg _ (congrArg FundamentalGroup.fromPath ?_))⟩
  -- the loop is the composite path, run through at another speed
  let φ : unitInterval → unitInterval := fun t =>
    ⟨if (t : ℝ) ≤ 2 / 3 then 3 * t / 4 else (3 * t - 1) / 2, by
      split_ifs with ht
      · constructor <;> linarith [t.2.1]
      · constructor <;> linarith [t.2.2]⟩
  have hφ : Continuous φ := by
    refine Continuous.subtype_mk (Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop)
      continuous_const fun t ht => ?_) _
    rw [ht]
    norm_num
  have hφ0 : φ 0 = 0 := Subtype.ext (by norm_num [φ])
  have hφ1 : φ 1 = 1 := Subtype.ext (by norm_num [φ])
  have hcφ : c = ((γ.trans (circleLoop hC q hq)).trans γ.symm).reparam φ hφ hφ0 hφ1 := by
    refine Path.ext (funext fun t => Subtype.ext ?_)
    rw [Path.coe_reparam, Function.comp_apply]
    rcases le_or_gt (t : ℝ) (2 / 3) with ht | ht
    · have h1 : ((φ t : unitInterval) : ℝ) = 3 * t / 4 := if_pos ht
      have h2 : ((φ t : unitInterval) : ℝ) ≤ 1 / 2 := by rw [h1]; linarith
      rw [Path.trans_apply, dif_pos h2, Path.trans_apply]
      split_ifs with h3
      · -- along the arc
        refine congrArg (fun s => ((c s : DiscStringLink.puncturedDisc p) : ℂ)) (Subtype.ext ?_)
        change (t : ℝ) = 2 * (2 * (φ t : ℝ)) / 3
        rw [h1]
        ring
      · -- around the circle
        have h4 : ¬ (t : ℝ) ≤ 1 / 3 := fun h4 => h3 (by
          change 2 * (φ t : ℝ) ≤ 1 / 2
          rw [h1]
          linarith)
        change _ = p j + Complex.exp (2 * Real.pi * ((2 * (2 * (φ t : ℝ)) - 1 : ℝ) : ℂ) *
          Complex.I) * (q - p j)
        rw [hc, DiscStringLink.meridianCurve, if_neg h4, if_pos ht, hqa, h1, mul_comm (_ - _),
          Circle.coe_exp]
        push_cast
        congr 3
        ring
    · -- back along the arc
      have h1 : ((φ t : unitInterval) : ℝ) = (3 * t - 1) / 2 := if_neg (not_le.2 ht)
      have h2 : ¬ ((φ t : unitInterval) : ℝ) ≤ 1 / 2 := by rw [h1]; linarith
      have h3 : (1 - (2 * (φ t : ℝ) - 1)) / 3 = 1 - t := by rw [h1]; ring
      have h4 : ∀ s : unitInterval, (s : ℝ) = 1 - t → (c t : ℂ) = c s := fun s hs => by
        rw [hc, hc, DiscStringLink.meridianCurve, DiscStringLink.meridianCurve,
          if_neg (by linarith), if_neg (not_le.2 ht), hs, if_pos (by linarith)]
      rw [Path.trans_apply, dif_neg h2]
      exact h4 _ h3
  rw [hcφ]
  exact Quotient.sound (Path.Homotopic.symm ⟨Path.Homotopy.reparam _ φ hφ hφ0 hφ1⟩)

end Published3.HoleMeridianSanity
