import Canon.Topology.Knot.Polynomial.Existence.ReadOff
import Canon.Topology.Knot.Polynomial.Existence.Disc
import Canon.Topology.Knot.Polynomial.Existence.SkeinCore
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting

open Set Function Topology Filter

namespace Khovanov.sb

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- A curve `p` that runs on `[a, b]` inside the image of a `1`-periodic curve `c`, where `c` is
injective modulo `1`, is there the composite of `c` with a continuous function, whose value at `a`
can be prescribed. -/
theorem exists_lift {c : ℝ → X} (cont_c : Continuous c) (per : Periodic c 1)
    (inj : ∀ x y, c x = c y → ∃ n : ℤ, y = x + n)
    {p : ℝ → X} (cont_p : Continuous p) {a b r : ℝ} (hab : a < b)
    (hsub : ∀ x ∈ Icc a b, p x ∈ range c) (start : c r = p a) :
    ∃ θ : ℝ → ℝ, θ a = r ∧ Continuous θ ∧ ∀ x ∈ Icc a b, c (θ x) = p x := by
  haveI unit_pos : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have len : 0 < b - a := by linarith
  -- the embedding of the circle induced by `c`
  let φ : AddCircle (1 : ℝ) → X := Periodic.lift per
  have φ_coe (x : ℝ) : φ x = c x := rfl
  have onto : ∀ z : AddCircle (1 : ℝ), ∃ x : ℝ, (x : AddCircle (1 : ℝ)) = z := by
    rintro ⟨x⟩
    exact ⟨x, rfl⟩
  have φ_cont : Continuous φ := by
    rw [IsQuotientMap.continuous_iff (QuotientAddGroup.isQuotientMap_mk _)]
    exact cont_c
  have φ_inj : Injective φ := by
    intro z z' hz
    obtain ⟨x, rfl⟩ := onto z
    obtain ⟨y, rfl⟩ := onto z'
    obtain ⟨n, hn⟩ := inj x y hz
    rw [hn]
    simp
  have emb : IsEmbedding φ := (φ_cont.isClosedEmbedding φ_inj).isEmbedding
  let e := emb.toHomeomorph
  have φ_symm (y : range φ) : φ (e.symm y) = y := by
    have key := congrArg Subtype.val (e.apply_symm_apply y)
    exact key
  -- the arc of `p`, seen as a path in the circle
  have in_range (τ : unitInterval) : p (a + τ * (b - a)) ∈ range φ := by
    have lo : 0 ≤ (τ : ℝ) * (b - a) := mul_nonneg τ.2.1 len.le
    have hi : (τ : ℝ) * (b - a) ≤ b - a := mul_le_of_le_one_left len.le τ.2.2
    obtain ⟨x, hx⟩ := hsub (a + τ * (b - a)) ⟨by linarith, by linarith⟩
    exact ⟨x, (φ_coe x).trans hx⟩
  have loop_cont : Continuous fun τ : unitInterval =>
      e.symm ⟨p (a + τ * (b - a)), in_range τ⟩ := by
    fun_prop
  let loop : C(unitInterval, AddCircle (1 : ℝ)) := ⟨_, loop_cont⟩
  have loop_val (τ : unitInterval) : φ (loop τ) = p (a + τ * (b - a)) :=
    φ_symm ⟨_, in_range τ⟩
  have loop_zero : loop 0 = (r : AddCircle (1 : ℝ)) := by
    refine φ_inj ((loop_val 0).trans ?_)
    rw [φ_coe, start]
    simp
  -- its lift to the line, reparametrised by `[a, b]`
  have covering := AddCircle.isCoveringMap_coe (1 : ℝ)
  obtain ⟨up, up_eq, up_zero⟩ := covering.exists_path_lifts loop r loop_zero
  have on_circle (τ : unitInterval) : ((up τ : ℝ) : AddCircle (1 : ℝ)) = loop τ :=
    congrFun up_eq τ
  refine ⟨fun x => up (projIcc (0 : ℝ) 1 zero_le_one ((x - a) / (b - a))), ?_, by fun_prop,
    fun x hx => ?_⟩
  · have start_time : projIcc (0 : ℝ) 1 zero_le_one 0 = (0 : unitInterval) := projIcc_left _
    simp only [sub_self, zero_div, start_time]
    exact up_zero
  · have mem : (x - a) / (b - a) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith [hx.1]) len.le, (div_le_one len).mpr (by linarith [hx.2])⟩
    have back : a + (x - a) / (b - a) * (b - a) = x := by
      field_simp
      ring
    obtain ⟨τ, time, place⟩ : ∃ τ : unitInterval,
        projIcc (0 : ℝ) 1 zero_le_one ((x - a) / (b - a)) = τ ∧ a + (τ : ℝ) * (b - a) = x :=
      ⟨⟨(x - a) / (b - a), mem⟩, projIcc_of_mem _ mem, back⟩
    calc c (up (projIcc (0 : ℝ) 1 zero_le_one ((x - a) / (b - a))))
        = φ (up τ : ℝ) := by rw [time, φ_coe]
      _ = φ (loop τ) := by rw [on_circle]
      _ = p x := by rw [loop_val, place]

/-- A continuous function on `[a, b]` is strictly increasing as soon as, immediately to the right
of each point, it takes larger values than at that point. -/
theorem strictMonoOn_of_right {θ : ℝ → ℝ} {a b : ℝ} (cont : ContinuousOn θ (Icc a b))
    (step : ∀ x ∈ Ico a b, ∀ᶠ y in 𝓝[>] x, θ x < θ y) :
    StrictMonoOn θ (Icc a b) := by
  -- continuous induction gives monotonicity
  have weak {x y : ℝ} (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ b) : θ x ≤ θ y := by
    have closed : IsClosed (Icc x b ∩ θ ⁻¹' Ici (θ x)) :=
      ContinuousOn.preimage_isClosed_of_isClosed (cont.mono (Icc_subset_Icc_left hx))
        isClosed_Icc isClosed_Ici
    rw [inter_comm] at closed
    have base : θ x ≤ θ x := le_rfl
    have target : y ∈ Icc x b := ⟨hxy, hy⟩
    refine closed.Icc_subset_of_forall_mem_nhdsWithin base ?_ target
    rintro z ⟨hz, hxz, hzb⟩
    have below : θ x ≤ θ z := hz
    filter_upwards [step z ⟨hx.trans hxz, hzb⟩] with w hw
    exact (below.trans_lt hw).le
  intro x hx y hy hxy
  obtain ⟨z, hz, hxz, hzy⟩ :=
    ((step x ⟨hx.1, hxy.trans_le hy.2⟩).and (Ioo_mem_nhdsGT hxy)).exists
  exact hz.trans_le (weak (hx.1.trans hxz.le) hzy.le hy.2)

/-- A positive derivative at a point makes the slopes to all nearby points positive. -/
theorem slope_pos {f : ℝ → ℝ} {m a : ℝ} (der : HasDerivAt f m a) (pos : 0 < m) :
    ∀ᶠ x in 𝓝[≠] a, 0 < slope f a x := by
  have lim := hasDerivAt_iff_tendsto_slope.mp der
  exact lim.eventually (lt_mem_nhds pos)

/-- Let `θ` be continuous with `G ∘ θ = F` on `[a, b]`. If the derivatives of `F` at `x` and of
`G` at `θ x` are positive, then `θ` takes values above `θ x` immediately to the right of `x`. -/
theorem eventually_lt_of_deriv {F G θ : ℝ → ℝ} {a b x p q : ℝ}
    (derF : HasDerivAt F p x) (posF : 0 < p) (derG : HasDerivAt G q (θ x)) (posG : 0 < q)
    (hx : x ∈ Ico a b) (cont : ContinuousWithinAt θ (Icc a b) x)
    (factor : ∀ y ∈ Icc a b, G (θ y) = F y) :
    ∀ᶠ y in 𝓝[>] x, θ x < θ y := by
  have finer : 𝓝[>] x ≤ 𝓝[Icc a b] x := by
    refine nhdsWithin_le_of_mem ?_
    filter_upwards [Ico_mem_nhdsGT hx.2] with y hy
    exact ⟨hx.1.trans hy.1, hy.2.le⟩
  have near_image := eventually_nhdsWithin_iff.mp (slope_pos derG posG)
  have slopeG : ∀ᶠ y in 𝓝[>] x, θ y ∈ ({θ x}ᶜ : Set ℝ) → 0 < slope G (θ x) (θ y) :=
    (cont.eventually near_image).filter_mono finer
  have slopeF : ∀ᶠ y in 𝓝[>] x, 0 < slope F x y :=
    (slope_pos derF posF).filter_mono (nhdsWithin_mono x fun y (hy : x < y) => hy.ne')
  have inside : ∀ᶠ y in 𝓝[>] x, y ∈ Icc a b := finer self_mem_nhdsWithin
  filter_upwards [slopeG, slopeF, inside, self_mem_nhdsWithin] with y sG sF hy (hxy : x < y)
  rw [slope_def_field] at sF
  have rise : G (θ x) < G (θ y) := by
    rw [factor x (Ico_subset_Icc_self hx), factor y hy]
    exact sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr hxy)).mp sF)
  have moved : θ y ≠ θ x := fun same => rise.ne' (congrArg G same)
  have quot := sG moved
  rw [slope_def_field] at quot
  obtain ⟨-, above⟩ | ⟨down, -⟩ := div_pos_iff.mp quot
  · exact sub_pos.mp above
  · linarith

end Khovanov.sb

namespace Khovanov.PlaneDiagram.sb

open Khovanov.PlaneDiagram.a5s

variable {A B : PlaneDiagram} {U : Set (ℝ × ℝ)}

theorem isClosed_range (l : Fin A.n) : IsClosed (range (A.toFun l)) := by
  have whole := (A.periodic l).image_Icc one_pos 0
  rw [← whole]
  exact (isCompact_Icc.image (A.smooth l).continuous).isClosed

theorem hasDerivAt (k : Fin A.n) (x : ℝ) :
    HasDerivAt (A.toFun k) (deriv (A.toFun k) x) x :=
  ((A.smooth k).differentiable (by simp) x).hasDerivAt

theorem fst_deriv_ne (k : Fin A.n) (x : ℝ) : (deriv (A.toFun k) x).1 ≠ 0 := by
  rw [← velocity_eq]
  exact A.deriv_ne_zero k x

theorem deriv_add_int (k : Fin A.n) (x : ℝ) (n : ℤ) :
    deriv (A.toFun k) (x + n) = deriv (A.toFun k) x := by
  have shift : (fun y : ℝ => A.toFun k (y + n)) = A.toFun k := by
    funext y
    simpa using ((A.periodic k).int_mul n) y
  rw [← deriv_comp_add_const, shift]

variable (same : B.orientedOutside U = A.orientedOutside U)
include same

/-- A point of `A` that projects outside `int U` lies on `B` too. -/
theorem mem_range_of_off {k : Fin A.n} {x : ℝ} (off : (A.toFun k x).1 ∉ interior U) :
    ∃ l, A.toFun k x ∈ range (B.toFun l) := by
  obtain ⟨l, y, hy, -⟩ := exists_of_oriented same.symm off
  exact ⟨l, y, hy⟩

/-- An arc of `A` that avoids `int U` and starts on the component `l` of `B` never leaves that
component. -/
theorem mem_range_comp {k : Fin A.n} {a b : ℝ} {l : Fin B.n} {r : ℝ} (hab : a ≤ b)
    (start : B.toFun l r = A.toFun k a)
    (off : ∀ x ∈ Icc a b, (A.toFun k x).1 ∉ interior U) :
    ∀ x ∈ Icc a b, A.toFun k x ∈ range (B.toFun l) := by
  have cont := (A.smooth k).continuous
  -- all components of `B` other than `l`
  let rest : Set ((ℝ × ℝ) × ℝ) := ⋃ m : {m : Fin B.n // m ≠ l}, range (B.toFun m.1)
  have rest_closed : IsClosed rest :=
    isClosed_iUnion_of_finite fun m => isClosed_range m.1
  have apart : ∀ z, z ∈ range (B.toFun l) → z ∉ rest := by
    rintro _ ⟨x, rfl⟩ hz
    obtain ⟨⟨m, hm⟩, y, hy⟩ := mem_iUnion.mp hz
    exact hm (B.eq m l y x hy).1
  have cover : Icc a b ⊆ A.toFun k ⁻¹' range (B.toFun l) ∪ A.toFun k ⁻¹' rest := by
    intro x hx
    obtain ⟨m, hm⟩ := mem_range_of_off same (off x hx)
    by_cases hml : m = l
    · subst hml
      exact Or.inl hm
    · have in_rest : A.toFun k x ∈ rest := mem_iUnion.mpr ⟨⟨m, hml⟩, hm⟩
      exact Or.inr in_rest
  have conn : IsPreconnected (Icc a b) := isPreconnected_Icc
  intro x hx
  rcases cover hx with good | bad
  · exact good
  · -- otherwise connectedness yields a point on two components
    obtain ⟨y, -, hy, hy'⟩ := isPreconnected_closed_iff.mp conn _ _
      ((isClosed_range l).preimage cont) (rest_closed.preimage cont) cover
      ⟨a, left_mem_Icc.mpr hab, r, start⟩ ⟨x, hx, bad⟩
    exact (apart (A.toFun k y) hy hy').elim

/-- If an arc of `A` off `int U` is an arc of `B` up to a change of parameter, then that change of
parameter moves forward: the velocities agree up to a positive factor. -/
theorem eventually_lt {k : Fin A.n} {l : Fin B.n} {a b x : ℝ} {θ : ℝ → ℝ}
    (cont : ContinuousOn θ (Icc a b))
    (factor : ∀ y ∈ Icc a b, B.toFun l (θ y) = A.toFun k y)
    (off : ∀ y ∈ Icc a b, (A.toFun k y).1 ∉ interior U) (hx : x ∈ Ico a b) :
    ∀ᶠ y in 𝓝[>] x, θ x < θ y := by
  have hxI : x ∈ Icc a b := ⟨hx.1, hx.2.le⟩
  obtain ⟨m, w, hw, c, c_pos, hvel⟩ := exists_of_oriented same.symm (off x hxI)
  obtain ⟨hml, n, hn⟩ := B.eq m l w (θ x) (hw.trans (factor x hxI).symm)
  subst hml
  obtain ⟨v, hv⟩ : ∃ v, v = deriv (B.toFun m) (θ x) := ⟨_, rfl⟩
  have vel_w : deriv (B.toFun m) w = v := by rw [hv, hn, deriv_add_int]
  rw [vel_w] at hvel
  -- the planar inner product with the velocity `v` reduces everything to real functions
  obtain ⟨ip, ip_apply⟩ : ∃ ip : (ℝ × ℝ) × ℝ →L[ℝ] ℝ,
      ∀ z, ip z = v.1.1 * z.1.1 + v.1.2 * z.1.2 := by
    let planar : ℝ × ℝ →L[ℝ] ℝ :=
      v.1.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + v.1.2 • ContinuousLinearMap.snd ℝ ℝ ℝ
    refine ⟨planar.comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ), fun z => ?_⟩
    simp [planar]
  have pos : 0 < ip v := by
    have nz : v.1 ≠ 0 := by
      rw [hv]
      exact fst_deriv_ne m (θ x)
    rw [ip_apply]
    rcases eq_or_ne v.1.1 0 with first_zero | first_ne
    · have second_ne : v.1.2 ≠ 0 := fun second_zero => nz (Prod.ext first_zero second_zero)
      exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.mpr second_ne)
    · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr first_ne) (mul_self_nonneg _)
  have derA : HasDerivAt (fun y => ip (A.toFun k y)) (ip (deriv (A.toFun k) x)) x :=
    ip.hasFDerivAt.comp_hasDerivAt x (hasDerivAt k x)
  have derB : HasDerivAt (fun y => ip (B.toFun m y)) (ip v) (θ x) := by
    rw [hv]
    exact ip.hasFDerivAt.comp_hasDerivAt (θ x) (hasDerivAt m (θ x))
  have scaled : ip (deriv (A.toFun k) x) = c * ip v := by
    simp only [hvel, map_smul, smul_eq_mul]
  have posA : 0 < ip (deriv (A.toFun k) x) := by
    rw [scaled]
    exact mul_pos c_pos pos
  refine Khovanov.sb.eventually_lt_of_deriv derA posA derB pos hx (cont x hxI) fun y hy => ?_
  simp only [factor y hy]

end Khovanov.PlaneDiagram.sb

namespace Khovanov.PlaneDiagram.SkeinGeo

open Khovanov.PlaneDiagram.sb

/-- **Matching lemma.** If `A` and `B` agree, with their orientations, outside the cylinder over
`int U`, then `B` also runs through every arc of `A` that avoids `int U`, up to an increasing
change of parameter. -/
theorem matching {A B : PlaneDiagram} {U : Set (ℝ × ℝ)}
    (same : B.orientedOutside U = A.orientedOutside U)
    {k : Fin A.n} {a b : ℝ} {l : Fin B.n} {r : ℝ} (hab : a ≤ b)
    (start : B.toFun l r = A.toFun k a)
    (off : ∀ x ∈ Icc a b, (A.toFun k x).1 ∉ interior U) :
    ∃ (r' : ℝ) (θ : ℝ → ℝ), θ a = r ∧ θ b = r' ∧ ContinuousOn θ (Icc a b) ∧
      StrictMonoOn θ (Icc a b) ∧ θ '' Icc a b = Icc r r' ∧
      ∀ x ∈ Icc a b, B.toFun l (θ x) = A.toFun k x := by
  rcases hab.lt_or_eq with hlt | rfl
  · obtain ⟨θ, θ_start, θ_cont, factor⟩ :=
      Khovanov.sb.exists_lift (B.smooth l).continuous (B.periodic l)
        (fun x y hxy => (B.eq l l x y hxy).2) (A.smooth k).continuous hlt
        (mem_range_comp same hab start off) start
    have cont : ContinuousOn θ (Icc a b) := θ_cont.continuousOn
    have inc : StrictMonoOn θ (Icc a b) :=
      Khovanov.sb.strictMonoOn_of_right cont fun x hx =>
        eventually_lt same cont factor off hx
    have mono := inc.monotoneOn
    refine ⟨θ b, θ, θ_start, rfl, cont, inc, ?_, factor⟩
    rw [← θ_start]
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨mono ⟨le_rfl, hab⟩ hx hx.1, mono hx ⟨hab, le_rfl⟩ hx.2⟩
    · exact intermediate_value_Icc hab cont
  · -- a degenerate arc: the constant function will do
    refine ⟨r, fun _ => r, rfl, rfl, continuousOn_const, ?_,
      by simp only [Icc_self, image_singleton], ?_⟩
    · intro x hx y hy hxy
      exact (lt_irrefl _ (hx.1.trans_lt (hxy.trans_le hy.2))).elim
    · rintro x ⟨hax, hxa⟩
      rw [le_antisymm hxa hax]
      exact start

end Khovanov.PlaneDiagram.SkeinGeo
