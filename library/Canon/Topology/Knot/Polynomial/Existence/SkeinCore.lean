import Canon.Topology.Knot.Polynomial.Existence.ReadOff
import Canon.Topology.Knot.Polynomial.Existence.Disc

open Set

namespace Khovanov.a5s

open Function

/-- A simple arc cannot contain a continuous injective image of `[m - r, m + r]` in which the
midpoint `m` goes to the starting point of the arc. -/
theorem not_through_source
    {p q : ℝ × ℝ} (arc : Path p q) (arc_inj : Injective arc)
    {g : ℝ → ℝ × ℝ} {m r : ℝ} (r_pos : 0 < r)
    (g_cont : ContinuousOn g (Icc (m - r) (m + r)))
    (g_inj : InjOn g (Icc (m - r) (m + r)))
    (g_mem : ∀ x ∈ Icc (m - r) (m + r), g x ∈ range arc)
    (g_mid : g m = p) : False := by
  have emb := (arc.continuous.isClosedEmbedding arc_inj).isEmbedding
  -- `u` is the parameter on the arc of the point `g x`
  have lifts : ∀ x ∈ Icc (m - r) (m + r), ∃ w : unitInterval, arc w = g x := g_mem
  have inh : Nonempty unitInterval := ⟨0⟩
  choose! u hu using lifts
  have u_cont : ContinuousOn u (Icc (m - r) (m + r)) :=
    emb.continuousOn_iff.2 (g_cont.congr fun x hx => hu x hx)
  have val_cont : ContinuousOn (fun x => (u x : ℝ)) (Icc (m - r) (m + r)) :=
    continuous_subtype_val.comp_continuousOn u_cont
  have mem_m : m ∈ Icc (m - r) (m + r) := ⟨by linarith, by linarith⟩
  have mem_l : m - r ∈ Icc (m - r) (m + r) := ⟨le_rfl, by linarith⟩
  have mem_r : m + r ∈ Icc (m - r) (m + r) := ⟨by linarith, le_rfl⟩
  have val_inj : ∀ x ∈ Icc (m - r) (m + r), ∀ y ∈ Icc (m - r) (m + r),
      (u x : ℝ) = (u y : ℝ) → x = y := by
    intro x hx y hy hxy
    apply g_inj hx hy
    calc g x = arc (u x) := (hu x hx).symm
      _ = arc (u y) := by rw [Subtype.ext hxy]
      _ = g y := hu y hy
  have u_mid : u m = 0 := arc_inj ((hu m mem_m).trans (g_mid.trans arc.source.symm))
  have val_mid : (u m : ℝ) = 0 := congrArg Subtype.val u_mid
  have val_pos : ∀ x ∈ Icc (m - r) (m + r), x ≠ m → 0 < (u x : ℝ) := fun x hx hne =>
    lt_of_le_of_ne (u x).2.1 fun h0 => hne (val_inj x hx m mem_m (h0.symm.trans val_mid.symm))
  have pos_l : 0 < (u (m - r) : ℝ) := val_pos _ mem_l fun e => by linarith
  have pos_r : 0 < (u (m + r) : ℝ) := val_pos _ mem_r fun e => by linarith
  -- whichever end has the smaller parameter, the other half of the interval repeats it
  rcases le_total (u (m - r) : ℝ) (u (m + r) : ℝ) with cmp | cmp
  · have between : (u (m - r) : ℝ) ∈ Icc (u m : ℝ) (u (m + r) : ℝ) :=
      ⟨by rw [val_mid]; exact pos_l.le, cmp⟩
    obtain ⟨x, hx, hval⟩ := intermediate_value_Icc (by linarith : m ≤ m + r)
      (val_cont.mono (Icc_subset_Icc (by linarith) le_rfl)) between
    have same := val_inj x ⟨by linarith [hx.1], hx.2⟩ _ mem_l hval
    linarith [hx.1]
  · have between : (u (m + r) : ℝ) ∈ Icc (u m : ℝ) (u (m - r) : ℝ) :=
      ⟨by rw [val_mid]; exact pos_r.le, cmp⟩
    obtain ⟨x, hx, hval⟩ := intermediate_value_Icc' (by linarith : m - r ≤ m)
      (val_cont.mono (Icc_subset_Icc le_rfl (by linarith))) between
    have same := val_inj x ⟨hx.1, by linarith [hx.2]⟩ _ mem_r hval
    linarith [hx.2]

/-- A C¹ plane curve is injective on some small interval around each parameter at which its
velocity does not vanish. -/
theorem injOn_near
    {g : ℝ → ℝ × ℝ} (g_smooth : ContDiff ℝ 1 g)
    {τ : ℝ} (moving : deriv g τ ≠ 0) :
    ∃ ρ > 0, InjOn g (Icc (τ - ρ) (τ + ρ)) := by
  set w := deriv g τ
  -- the inner product of `g` with its velocity at `τ`
  let height : ℝ → ℝ := fun x => (g x).1 * w.1 + (g x).2 * w.2
  have height_deriv :
      ∀ x, HasDerivAt height ((deriv g x).1 * w.1 + (deriv g x).2 * w.2) x := by
    intro x
    have vel : HasDerivAt g (deriv g x) x :=
      (g_smooth.differentiable one_ne_zero).differentiableAt.hasDerivAt
    have first := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt x vel).mul_const w.1
    have second := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt x vel).mul_const w.2
    exact first.add second
  have slope_cont : Continuous fun x => (deriv g x).1 * w.1 + (deriv g x).2 * w.2 := by
    have vel_cont := g_smooth.continuous_deriv le_rfl
    fun_prop
  have slope_pos : 0 < (deriv g τ).1 * w.1 + (deriv g τ).2 * w.2 := by
    change 0 < w.1 * w.1 + w.2 * w.2
    by_cases h1 : w.1 = 0
    · have h2 : w.2 ≠ 0 := fun h2 => moving (Prod.ext h1 h2)
      exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.2 h2)
    · exact add_pos_of_pos_of_nonneg (mul_self_pos.2 h1) (mul_self_nonneg _)
  obtain ⟨R, R_pos, ball_sub⟩ :=
    Metric.isOpen_iff.1 (isOpen_lt continuous_const slope_cont) τ slope_pos
  have increasing : StrictMonoOn height (Icc (τ - R / 2) (τ + R / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun x _ => (height_deriv x).continuousAt.continuousWithinAt) ?_
    intro x hx
    rw [interior_Icc] at hx
    rw [(height_deriv x).deriv]
    apply ball_sub
    rw [Real.ball_eq_Ioo]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  refine ⟨R / 2, by linarith, fun x hx y hy hxy => increasing.injOn hx hy ?_⟩
  simp only [height, hxy]

/-- The plane projection of each diagram component is locally injective. -/
theorem proj_injOn_near
    (K : PlaneDiagram) (j : Fin K.n) (τ : ℝ) :
    ∃ ρ > 0, InjOn (fun x => (K.toFun j x).1) (Icc (τ - ρ) (τ + ρ)) := by
  refine injOn_near ?_ (K.deriv_ne_zero j τ)
  simpa using contDiff_infty.1 (K.smooth j).fst 1

end Khovanov.a5s

namespace Khovanov.Code.a5s

open LinkCode

variable (M : LinkCode) (c : M.C)

/-- The pairing of the four legs at a crossing given by the A-smoothing. -/
def cA (leg : M.C × ZMod 4) :
    M.C × ZMod 4 :=
  ⟨leg.1, smoothConn false leg.2⟩

lemma walk_at (j : ZMod 4) :
    M.walk {c} (cA M) (c, j) =
      M.α (c, smoothConn false j) := by
  have ok : M.ConnOK {c} (cA M) := connOK_smooth M c false
  rw [walk_apply, effConn_of_mem _ _ _ ok _ (Finset.mem_singleton_self c)]
  rfl

lemma walk_off (x : M.C × ZMod 4) (hx : x.1 ≠ c) :
    M.walk {c} (cA M) x = M.α x := by
  have away : x.1 ∉ ({c} : Finset M.C) := fun hm => hx (Finset.mem_singleton.1 hm)
  rw [walk_apply, effConn_of_not_mem _ _ _ _ away]

lemma two_cycle (σ : Equiv.Perm (M.C × ZMod 4))
    {x y : M.C × ZMod 4} (hxy : σ x = y) (hyx : σ y = x)
    {z : M.C × ZMod 4} (hz : σ.SameCycle x z) :
    z = x ∨ z = y := by
  -- even powers of `σ` fix `x`, odd powers send it to `y`
  have sq : (σ ^ (2 : ℤ)) x = x := by
    rw [zpow_two, Equiv.Perm.mul_apply, hxy, hyx]
  have fixed : ∀ k : ℤ, (σ ^ (2 * k)) x = x := by
    intro k
    rw [zpow_mul]
    first
      | exact Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self sq k
      | exact zpow_mem
          (show σ ^ (2 : ℤ) ∈ MulAction.stabilizer (Equiv.Perm (M.C × ZMod 4)) x from sq) k
  obtain ⟨n, rfl⟩ := hz
  obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' n
  · exact Or.inl (fixed k)
  · right
    rw [add_comm (2 * k) 1, zpow_add, zpow_one, Equiv.Perm.mul_apply, fixed k, hxy]

/-- Every leg on the cycle through the given one belongs to the crossing `c`. -/
def P (leg : M.C × ZMod 4) : Prop :=
  ∀ other,
    (M.walk {c} (cA M)).SameCycle leg other →
      other.1 ∈ ({c} : Finset M.C)

lemma P_two {x y : M.C × ZMod 4}
    (hxy : M.walk {c} (cA M) x = y) (hyx : M.walk {c} (cA M) y = x) :
    P M c x ↔ x.1 = c ∧ y.1 = c := by
  constructor
  · intro hP
    have hx := hP x (Equiv.Perm.SameCycle.refl _ x)
    have hy := hP y ⟨1, by rw [zpow_one, hxy]⟩
    exact ⟨Finset.mem_singleton.1 hx, Finset.mem_singleton.1 hy⟩
  · rintro ⟨hx, hy⟩ z hz
    rcases two_cycle M _ hxy hyx hz with e | e
    · exact Finset.mem_singleton.2 (e ▸ hx)
    · exact Finset.mem_singleton.2 (e ▸ hy)

lemma not_P_of {x y : M.C × ZMod 4}
    (hxy : (M.walk {c} (cA M)).SameCycle x y)
    (hy : y.1 ≠ c) : ¬ P M c x :=
  fun hP => hy (Finset.mem_singleton.1 (hP y hxy))

lemma cyc_two {x y : M.C × ZMod 4}
    (hxy : M.walk {c} (cA M) x = y) (hyx : M.walk {c} (cA M) y = x) :
    Finset.univ.filter
      (fun z => (M.walk {c} (cA M)).SameCycle x z) = {x, y} := by
  refine Finset.ext fun z => ?_
  rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨-, hz⟩
    exact two_cycle M _ hxy hyx hz
  · rintro (rfl | rfl)
    · exact ⟨Finset.mem_univ _, Equiv.Perm.SameCycle.refl _ _⟩
    · exact ⟨Finset.mem_univ _, ⟨1, by rw [zpow_one, hxy]⟩⟩

lemma not_P_one {x : M.C × ZMod 4}
    (hx : (M.walk {c} (cA M) x).1 ≠ c) :
    ¬ P M c x :=
  not_P_of M c ⟨1, by rw [zpow_one]⟩ hx

lemma not_P_two {x : M.C × ZMod 4}
    (hx : (M.walk {c} (cA M) (M.walk {c} (cA M) x)).1 ≠ c) : ¬ P M c x := by
  refine not_P_of M c ⟨2, ?_⟩ hx
  rw [zpow_two, Equiv.Perm.mul_apply]

lemma P_fst {x : M.C × ZMod 4} (hx : P M c x) : x.1 = c :=
  Finset.mem_singleton.1 (hx x (Equiv.Perm.SameCycle.refl _ _))

lemma legs_at {x : M.C × ZMod 4} (hx : x.1 = c) :
    x = (c, 0) ∨ x = (c, 1) ∨
      x = (c, 2) ∨ x = (c, 3) := by
  have cases4 : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  rcases x with ⟨y, j⟩
  obtain rfl : y = c := hx
  rcases cases4 j with rfl | rfl | rfl | rfl <;> simp

/-- All legs lying on the same cycle of the walk as the given one. -/
def cyc (leg : M.C × ZMod 4) :
    Finset (M.C × ZMod 4) :=
  Finset.univ.filter
    (fun other => (M.walk {c} (cA M)).SameCycle leg other)

lemma cyc_eq {x y : M.C × ZMod 4}
    (hxy : M.walk {c} (cA M) x = y) (hyx : M.walk {c} (cA M) y = x) :
    cyc M c x = {x, y} := by
  unfold cyc
  exact cyc_two M c hxy hyx

lemma loopOrbits_eq
    (F : Finset (Finset (M.C × ZMod 4)))
    (into : ∀ x, P M c x → cyc M c x ∈ F)
    (onto : ∀ t ∈ F, ∃ x, P M c x ∧ cyc M c x = t) :
    M.loopOrbits {c} (cA M) =
      F.card := by
  unfold loopOrbits
  congr 1
  ext t
  constructor
  · intro ht
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ht
    exact into x (Finset.mem_filter.1 hx).2
  · intro ht
    obtain ⟨x, hx, hxt⟩ := onto t ht
    exact Finset.mem_image.2 ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ x, hx⟩, hxt⟩

lemma w0 : M.walk {c} (cA M) (c, 0) = M.α (c, 1) := (walk_at M c 0).trans rfl
lemma w1 : M.walk {c} (cA M) (c, 1) = M.α (c, 0) := (walk_at M c 1).trans rfl
lemma w2 : M.walk {c} (cA M) (c, 2) = M.α (c, 3) := (walk_at M c 2).trans rfl
lemma w3 : M.walk {c} (cA M) (c, 3) = M.α (c, 2) := (walk_at M c 3).trans rfl

lemma loopOrbits_eq_image
    (L : Finset (M.C × ZMod 4))
    (inL : ∀ x ∈ L, P M c x)
    (offL : ∀ j : ZMod 4, (c, j) ∉ L → ¬ P M c (c, j)) :
    M.loopOrbits {c} (cA M) =
      (L.image (cyc M c)).card := by
  apply loopOrbits_eq M c
  · rintro ⟨y, j⟩ hy
    obtain rfl : y = c := P_fst M c hy
    have listed : (y, j) ∈ L := Classical.byContradiction fun hn => offL j hn hy
    exact Finset.mem_image_of_mem _ listed
  · intro t ht
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 ht
    exact ⟨y, inL y hy, rfl⟩

lemma α_eq_iff {x y : M.C × ZMod 4} : M.α x = y ↔ M.α y = x := by
  constructor
  · rintro rfl
    exact M.α_α _
  · rintro rfl
    exact M.α_α _

variable (o : M.Orientation)
variable (ho0 : o.out (c, 0) = false)
variable (ho1 : o.out (c, 1) = true)

include ho0 ho1 in
lemma tri_in {x : M.C × ZMod 4}
    (hx : o.out x = false) :
    x = (c, 0) ∨ x = (c, 3) ∨ x.1 ≠ c := by
  by_cases at_c : x.1 = c
  swap
  · exact Or.inr (Or.inr at_c)
  have ho2 : o.out (c, 2) = true := by
    have across := o.opp c 0
    rw [zero_add, ho0] at across
    exact across
  rcases legs_at M c at_c with e | e | e | e
  · exact Or.inl e
  · rw [e] at hx
    exact absurd (ho1.symm.trans hx) (by decide)
  · rw [e] at hx
    exact absurd (ho2.symm.trans hx) (by decide)
  · exact Or.inr (Or.inl e)

include ho0 ho1 in
lemma tri_out {x : M.C × ZMod 4}
    (hx : o.out x = true) :
    x = (c, 1) ∨ x = (c, 2) ∨ x.1 ≠ c := by
  by_cases at_c : x.1 = c
  swap
  · exact Or.inr (Or.inr at_c)
  have ho3 : o.out (c, 3) = false := by
    have across := o.opp c 1
    rw [show (1 : ZMod 4) + 2 = 3 by decide, ho1] at across
    exact across
  rcases legs_at M c at_c with e | e | e | e
  · rw [e] at hx
    exact absurd (ho0.symm.trans hx) (by decide)
  · exact Or.inl e
  · exact Or.inr (Or.inl e)
  · rw [e] at hx
    exact absurd (ho3.symm.trans hx) (by decide)

include ho0 ho1 in
/-- Counts the closed loops in the A-smoothing of a positive crossing. There are three ways to get
loops: the over strand, leaving by leg `1`, returns to the under strand at leg `0`; the under
strand, leaving by leg `2`, returns to the over strand at leg `3`; or both strands return to their
own starts. -/
theorem loopOrbits_A :
    M.loopOrbits {c} (cA M) =
      2 *
        ((if M.α (c, 1) = (c, 0) then 1 else 0)
          + (if M.α (c, 2) = (c, 3) then 1 else 0)
          + (if M.α (c, 1) = (c, 3) ∧ M.α (c, 2) = (c, 0) then 1 else 0)) := by
  have four (j : ZMod 4) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by
    revert j
    decide
  have apart (i j : ZMod 4) (hij : i ≠ j) : ((c, i) : M.C × ZMod 4) ≠ (c, j) :=
    fun same => hij (congrArg Prod.snd same)
  have away (x : M.C × ZMod 4) (j : ZMod 4) (hx : x.1 ≠ c) : x ≠ (c, j) :=
    fun same => hx (congrArg Prod.fst same)
  -- when the legs in `K` are fixed points and the others lie on no loop, `K` counts the loops
  have count (K : Finset (ZMod 4))
      (stay : ∀ k ∈ K, M.walk {c} (cA M) (c, k) = (c, k))
      (rest : ∀ k : ZMod 4, k ∉ K → ¬ P M c (c, k)) :
      M.loopOrbits {c} (cA M) = K.card := by
    have mk_inj : Function.Injective (Prod.mk c : ZMod 4 → M.C × ZMod 4) :=
      fun _ _ same => congrArg Prod.snd same
    have alone : ∀ k ∈ K, cyc M c (c, k) = {(c, k)} := by
      intro k hk
      exact (cyc_eq M c (stay k hk) (stay k hk)).trans (by simp)
    have inside : ∀ x ∈ K.image (Prod.mk c), P M c x := by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx
      exact (P_two M c (stay k hk) (stay k hk)).2 ⟨rfl, rfl⟩
    have outside : ∀ k : ZMod 4, (c, k) ∉ K.image (Prod.mk c) → ¬ P M c (c, k) :=
      fun k hk => rest k fun listed => hk (Finset.mem_image_of_mem (Prod.mk c) listed)
    refine (loopOrbits_eq_image M c _ inside outside).trans
      ((Finset.card_image_of_injOn ?_).trans (Finset.card_image_of_injective K mk_inj))
    intro x hx y hy hxy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
    have same : cyc M c (c, i) = cyc M c (c, j) := hxy
    rw [alone i hi, alone j hj] at same
    exact Finset.singleton_inj.1 same
  have silent (q0 : ¬ P M c (c, 0)) (q1 : ¬ P M c (c, 1)) (q2 : ¬ P M c (c, 2))
      (q3 : ¬ P M c (c, 3)) : M.loopOrbits {c} (cA M) = 0 := by
    refine (count ∅ (by simp) fun k _ => ?_).trans Finset.card_empty
    rcases four k with hk | hk | hk | hk <;> rw [hk] <;> assumption
  -- orientations limit which legs can be joined
  have out2 : o.out (c, 2) = true := by
    have opposite := o.opp c 0
    rw [zero_add, ho0] at opposite
    exact opposite
  have in3 : o.out (c, 3) = false := by
    have opposite := o.opp c 1
    rw [show (1 : ZMod 4) + 2 = 3 by decide, ho1] at opposite
    exact opposite
  have arrives (j : ZMod 4) (hj : o.out (c, j) = true) :
      M.α (c, j) = (c, 0) ∨ M.α (c, j) = (c, 3) ∨ (M.α (c, j)).1 ≠ c := by
    have inward : o.out (M.α (c, j)) = false := by
      rw [o.edge, hj]
      rfl
    exact tri_in M c o ho0 ho1 inward
  have leaves (j : ZMod 4) (hj : o.out (c, j) = false)
      (n1 : M.α (c, 1) ≠ (c, j)) (n2 : M.α (c, 2) ≠ (c, j)) : (M.α (c, j)).1 ≠ c := by
    have outward : o.out (M.α (c, j)) = true := by
      rw [o.edge, hj]
      rfl
    rcases tri_out M c o ho0 ho1 outward with h | h | h
    · exact absurd ((α_eq_iff M).1 h) n1
    · exact absurd ((α_eq_iff M).1 h) n2
    · exact h
  have unless1 (n : M.α (c, 1) ≠ (c, 3)) :
      ¬ (M.α (c, 1) = (c, 3) ∧ M.α (c, 2) = (c, 0)) := fun both => n both.1
  have unless2 (n : M.α (c, 2) ≠ (c, 0)) :
      ¬ (M.α (c, 1) = (c, 3) ∧ M.α (c, 2) = (c, 0)) := fun both => n both.2
  rcases arrives 2 out2 with b | b | b
  · -- leg `2` is joined to leg `0`
    have g1 : M.walk {c} (cA M) (c, 1) = (c, 2) := (w1 M c).trans ((α_eq_iff M).1 b)
    have g3 : M.walk {c} (cA M) (c, 3) = (c, 0) := (w3 M c).trans b
    have n23 : M.α (c, 2) ≠ (c, 3) := fun h => apart 0 3 (by decide) (b.symm.trans h)
    rcases arrives 1 ho1 with a | a | a
    · exact absurd (((α_eq_iff M).1 a).symm.trans ((α_eq_iff M).1 b)) (apart 1 2 (by decide))
    · have g0 : M.walk {c} (cA M) (c, 0) = (c, 3) := (w0 M c).trans a
      have g2 : M.walk {c} (cA M) (c, 2) = (c, 1) := (w2 M c).trans ((α_eq_iff M).1 a)
      have n10 : M.α (c, 1) ≠ (c, 0) := fun h => apart 3 0 (by decide) (a.symm.trans h)
      have z0 := cyc_eq M c g0 g3
      have z1 := cyc_eq M c g1 g2
      have z2 : cyc M c (c, 2) = cyc M c (c, 1) := by
        rw [z1, cyc_eq M c g2 g1, Finset.pair_comm]
      have z3 : cyc M c (c, 3) = cyc M c (c, 0) := by
        rw [z0, cyc_eq M c g3 g0, Finset.pair_comm]
      have distinct : cyc M c (c, 0) ≠ cyc M c (c, 1) := by
        intro h
        have stray : ((c, 0) : M.C × ZMod 4) ∈ cyc M c (c, 1) := by
          rw [← h, z0]
          exact Finset.mem_insert_self _ _
        rw [z1, Finset.mem_insert, Finset.mem_singleton] at stray
        rcases stray with s | s
        · exact apart 0 1 (by decide) s
        · exact apart 0 2 (by decide) s
      have two : M.loopOrbits {c} (cA M) = 2 := by
        refine (loopOrbits_eq M c {cyc M c (c, 0), cyc M c (c, 1)}
          (fun x hx => ?_) (fun t ht => ?_)).trans (Finset.card_pair distinct)
        · rcases legs_at M c (P_fst M c hx) with rfl | rfl | rfl | rfl
          exacts [Finset.mem_insert_self _ _,
            Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
            Finset.mem_insert_of_mem (Finset.mem_singleton.2 z2),
            Finset.mem_insert.2 (Or.inl z3)]
        · rcases Finset.mem_insert.1 ht with h | h
          · exact ⟨(c, 0), (P_two M c g0 g3).2 ⟨rfl, rfl⟩, h.symm⟩
          · exact ⟨(c, 1), (P_two M c g1 g2).2 ⟨rfl, rfl⟩, (Finset.mem_singleton.1 h).symm⟩
      rw [if_neg n10, if_neg n23, if_pos (And.intro a b)]
      exact two.trans (by decide)
    · have n10 := away _ 0 a
      have n13 := away _ 3 a
      have far3 := leaves 3 in3 n13 n23
      rw [if_neg n10, if_neg n23, if_neg (unless1 n13)]
      refine (silent ?_ ?_ ?_ ?_).trans (by decide)
      · exact not_P_one M c (by rw [w0]; exact a)
      · exact not_P_two M c (by rw [g1, w2]; exact far3)
      · exact not_P_one M c (by rw [w2]; exact far3)
      · exact not_P_two M c (by rw [g3, w0]; exact a)
  · -- leg `2` is joined to leg `3`
    have g2 : M.walk {c} (cA M) (c, 2) = (c, 2) := (w2 M c).trans ((α_eq_iff M).1 b)
    have g3 : M.walk {c} (cA M) (c, 3) = (c, 3) := (w3 M c).trans b
    have n20 : M.α (c, 2) ≠ (c, 0) := fun h => apart 3 0 (by decide) (b.symm.trans h)
    rcases arrives 1 ho1 with a | a | a
    · have g0 : M.walk {c} (cA M) (c, 0) = (c, 0) := (w0 M c).trans a
      have g1 : M.walk {c} (cA M) (c, 1) = (c, 1) := (w1 M c).trans ((α_eq_iff M).1 a)
      rw [if_pos a, if_pos b, if_neg (unless2 n20)]
      refine (count Finset.univ (fun k _ => ?_)
        (fun k hk => absurd (Finset.mem_univ k) hk)).trans (by decide)
      rcases four k with hk | hk | hk | hk <;> subst hk
      exacts [g0, g1, g2, g3]
    · exact absurd (((α_eq_iff M).1 a).symm.trans ((α_eq_iff M).1 b)) (apart 1 2 (by decide))
    · have n10 := away _ 0 a
      have q0 : ¬ P M c (c, 0) := not_P_one M c (by rw [w0]; exact a)
      have q1 : ¬ P M c (c, 1) :=
        not_P_one M c (by rw [w1]; exact leaves 0 ho0 n10 n20)
      rw [if_neg n10, if_pos b, if_neg (unless2 n20)]
      refine (count {2, 3} (fun k hk => ?_) (fun k hk => ?_)).trans (by decide)
      · rcases four k with h | h | h | h <;> subst h
        exacts [absurd hk (by decide), absurd hk (by decide), g2, g3]
      · rcases four k with h | h | h | h <;> subst h
        exacts [q0, q1, (hk (by decide)).elim, (hk (by decide)).elim]
  · -- leg `2` is joined to another crossing
    have n20 := away _ 0 b
    have n23 := away _ 3 b
    have q3 : ¬ P M c (c, 3) := not_P_one M c (by rw [w3]; exact b)
    rcases arrives 1 ho1 with a | a | a
    · have g0 : M.walk {c} (cA M) (c, 0) = (c, 0) := (w0 M c).trans a
      have g1 : M.walk {c} (cA M) (c, 1) = (c, 1) := (w1 M c).trans ((α_eq_iff M).1 a)
      have n13 : M.α (c, 1) ≠ (c, 3) := fun h => apart 0 3 (by decide) (a.symm.trans h)
      have q2 : ¬ P M c (c, 2) :=
        not_P_one M c (by rw [w2]; exact leaves 3 in3 n13 n23)
      rw [if_pos a, if_neg n23, if_neg (unless2 n20)]
      refine (count {0, 1} (fun k hk => ?_) (fun k hk => ?_)).trans (by decide)
      · rcases four k with h | h | h | h <;> subst h
        exacts [g0, g1, absurd hk (by decide), absurd hk (by decide)]
      · rcases four k with h | h | h | h <;> subst h
        exacts [(hk (by decide)).elim, (hk (by decide)).elim, q2, q3]
    · have g0 : M.walk {c} (cA M) (c, 0) = (c, 3) := (w0 M c).trans a
      have g2 : M.walk {c} (cA M) (c, 2) = (c, 1) := (w2 M c).trans ((α_eq_iff M).1 a)
      have n10 : M.α (c, 1) ≠ (c, 0) := fun h => apart 3 0 (by decide) (a.symm.trans h)
      have far0 := leaves 0 ho0 n10 n20
      rw [if_neg n10, if_neg n23, if_neg (unless2 n20)]
      refine (silent ?_ ?_ ?_ q3).trans (by decide)
      · exact not_P_two M c (by rw [g0, w3]; exact b)
      · exact not_P_one M c (by rw [w1]; exact far0)
      · exact not_P_two M c (by rw [g2, w1]; exact far0)
    · have n10 := away _ 0 a
      have n13 := away _ 3 a
      rw [if_neg n10, if_neg n23, if_neg (unless2 n20)]
      refine (silent ?_ ?_ ?_ q3).trans (by decide)
      · exact not_P_one M c (by rw [w0]; exact a)
      · exact not_P_one M c (by rw [w1]; exact leaves 0 ho0 n10 n20)
      · exact not_P_one M c (by rw [w2]; exact leaves 3 in3 n13 n23)

end Khovanov.Code.a5s

namespace Khovanov.PlaneDiagram.a5s

open Code

variable {D D' : PlaneDiagram}

lemma overPass_cross_eq (a : Pass D) :
    overPass a.cross = a ∨
      overPass a.cross = partner D a := by
  cases ha : a.over with
  | true => exact Or.inl (eq_overPass ha).symm
  | false =>
    right
    calc overPass a.cross = partner D (underPass a.cross) := by rw [underPass, partner_partner]
      _ = partner D a := congrArg (partner D) (eq_underPass ha).symm

section Switch

variable (e : Pass D ≃ Pass D')
variable (he : ∀ a : Pass D, e (partner D a) = partner D' (e a))

include he in
lemma cross_symm_overPass_cross (a : Pass D) :
    (e.symm (overPass (e a).cross)).cross = a.cross := by
  obtain same | other := overPass_cross_eq (e a)
  · rw [same, e.symm_apply_apply]
  · have back : e.symm (overPass (e a).cross) = partner D a :=
      e.symm_apply_eq.2 (other.trans (he a).symm)
    rw [back, cross_partner]

include he in
lemma cross_overPass_symm_cross (b : Pass D') :
    (e (overPass (e.symm b).cross)).cross =
      b.cross := by
  obtain same | other := overPass_cross_eq (e.symm b)
  · rw [same, e.apply_symm_apply]
  · rw [other, he, e.apply_symm_apply, cross_partner]

/-- The bijection of crossings induced by a bijection of passes that respects `partner`. -/
noncomputable def crossEquiv :
    D.crossings ≃ D'.crossings :=
  ⟨fun a => (e (overPass a)).cross,
    fun b => (e.symm (overPass b)).cross,
    fun a => (cross_symm_overPass_cross e he (overPass a)).trans (cross_overPass a),
    fun b => (cross_overPass_symm_cross e he (overPass b)).trans (cross_overPass b)⟩

lemma cross_apply (a : Pass D) :
    (e a).cross = crossEquiv e he a.cross := by
  change _ = (e (overPass a.cross)).cross
  obtain same | other := overPass_cross_eq a
  · rw [same]
  · rw [other, he, cross_partner]

variable (v : D.crossings)
variable (keeps : ∀ a : Pass D, a.cross ≠ v → (e a).over = a.over)
variable (flips : ∀ a : Pass D, a.cross = v → (e a).over = !a.over)
variable (signs : ∀ a : D.crossings, a ≠ v → ε (crossEquiv e he a) = ε a)
variable (sign_v : ε v = -1)
variable (sign_v' : ε (crossEquiv e he v) = 1)

include keeps flips signs sign_v sign_v' in
/-- The bijection `e` carries legs to legs, after the image of `v` is turned back by one step. -/
lemma leg_switch (a : D.crossings) (j : ZMod 4) :
    legEquiv D'
        ((code D').turn (crossEquiv e he v) (-1) (crossEquiv e he a, j)) =
      Prod.map e id
        (legEquiv D (a, j)) := by
  set t := crossEquiv e he
  have t_cross : t a = (e (overPass a)).cross := rfl
  by_cases ha : a = v
  · -- at `v` the two strands exchange heights
    subst ha
    have turned : (code D').turn (t a) (-1) (t a, j) = (t a, j - 1) := by
      unfold LinkCode.turn
      rw [if_pos rfl, sub_eq_add_neg]
      rfl
    have lowered : (e (overPass a)).over = false := by
      rw [flips _ (cross_overPass a), overPass_over]
      rfl
    have under_eq : underPass (t a) = e (overPass a) := by
      rw [t_cross]
      exact (eq_underPass lowered).symm
    have over_eq : overPass (t a) = e (underPass a) :=
      calc overPass (t a) = partner D' (underPass (t a)) := by rw [underPass, partner_partner]
        _ = partner D' (e (overPass a)) := congrArg (partner D') under_eq
        _ = e (underPass a) := by rw [underPass, he]
    have back0 : (0 : ZMod 4) - 1 = 3 := by decide
    have back2 : (2 : ZMod 4) - 1 = 1 := by decide
    have back3 : (3 : ZMod 4) - 1 = 2 := by decide
    rw [turned]
    change leg (t a) (j - 1) = Prod.map e id (leg a j)
    obtain rfl | rfl | rfl | rfl := zmod4_cases j
    · simp [back0, over_eq, sign_v']
    · simp [under_eq, sign_v]
    · simp [back2, over_eq, sign_v']
    · simp [back3, under_eq, sign_v]
  · -- every other crossing stays as it is
    have still : (code D').turn (t v) (-1) (t a, j) = (t a, j) := by
      unfold LinkCode.turn
      exact if_neg fun h => ha (t.injective h)
    have off_v : (overPass a).cross ≠ v := fun h => ha ((cross_overPass a).symm.trans h)
    have raised : (e (overPass a)).over = true := by
      rw [keeps _ off_v, overPass_over]
    have over_eq : overPass (t a) = e (overPass a) := by
      rw [t_cross]
      exact (eq_overPass raised).symm
    have under_eq : underPass (t a) = e (underPass a) :=
      calc underPass (t a) = partner D' (overPass (t a)) := by rw [underPass]
        _ = partner D' (e (overPass a)) := congrArg (partner D') over_eq
        _ = e (underPass a) := by rw [underPass, he]
    have same_sign := signs a ha
    rw [still]
    change leg (t a) j = Prod.map e id (leg a j)
    obtain rfl | rfl | rfl | rfl := zmod4_cases j <;> simp [over_eq, under_eq, same_sign]

variable (hs : ∀ a : Pass D, e (succ D a) = succ D' (e a))

include keeps flips signs sign_v sign_v' hs in
/-- Suppose a bijection of passes respects `succ` and `partner` and exchanges over and under exactly
at `v`, a crossing of sign `-1` whose image has sign `+1`. Then changing the crossing of the code of
`D'` at the image of `v` gives an oriented code isomorphic to that of `D`. -/
theorem nonempty_oIso_switch
    (free : freeCount D = freeCount D') :
    Nonempty
      (LinkCode.OIso (orient D)
        ((orient D').switch (crossEquiv e he v))) := by
  set t : (code D).C ≃ (code D').C := crossEquiv e he
  set w : (code D').C := t v
  set ψ : (code D).C × ZMod 4 ≃ (code D').C × ZMod 4 :=
    Equiv.prodCongr t (Equiv.refl _)
  have legs (d : (code D).C × ZMod 4) :
      (code D').turn w (-1) (ψ d) =
        (legEquiv D').symm (Prod.map e id (legEquiv D d)) := by
    refine (Equiv.eq_symm_apply _).2 ?_
    exact leg_switch e he v keeps flips signs sign_v sign_v' d.1 d.2
  have germs (d : (code D).C × ZMod 4) :
      germα (legEquiv D d) = legEquiv D ((code D).α d) := by
    change _ = legEquiv D ((legEquiv D).symm _)
    rw [Equiv.apply_symm_apply]
  refine Nonempty.intro
    (LinkCode.OIso.ofLegEquiv ψ (fun d => ?_) (fun _ _ => rfl)
      (fun _ => Or.inl rfl) free (fun d => ?_))
  · change (code D').turn w 1 ((code D').α ((code D').turn w (-1) (ψ d))) = _
    rw [legs]
    change (code D').turn w 1
      ((legEquiv D').symm
        (germα (legEquiv D' ((legEquiv D').symm (Prod.map e id (legEquiv D d)))))) = _
    rw [Equiv.apply_symm_apply, germα_map e hs, germs d, ← legs, LinkCode.turn_turn_neg]
    rfl
  · change (legEquiv D' ((code D').turn w (-1) (ψ d))).2 = (legEquiv D d).2
    rw [legs, Equiv.apply_symm_apply]
    rfl

end Switch

section Smooth

/-- A crossing of the diagram, regarded as a crossing of its code. -/
def toC (a : D'.crossings) :
    (code D').C := a

/-- A crossing of the code, regarded as a crossing of the diagram. -/
def ofC (a : (code D').C) :
    D'.crossings := a

@[simp]
lemma ofC_toC (a : D'.crossings) :
    ofC (toC a) = a := rfl

variable (x : D'.crossings)
variable (g : Pass D ≃ {a : Pass D' // a.cross ≠ x})
variable (hpart : ∀ a : Pass D, (g (partner D a)).1 = partner D' (g a).1)

lemma mem_S_iff (y : (code D').C) :
    y ∉ ({toC x} : Finset (code D').C) ↔
      ofC y ≠ x := by
  rw [Finset.mem_singleton]
  exact Iff.rfl

lemma symm_eq_of_val {a : Pass D} {b : Pass D'}
    (off : b.cross ≠ x) (same : b = (g a).1) :
    g.symm ⟨b, off⟩ = a := by
  rw [Equiv.symm_apply_eq]
  exact Subtype.ext same

include hpart in
lemma cross_symm_overPass_cross'
    (a : Pass D) (off) :
    (g.symm ⟨overPass (g a).1.cross, off⟩).cross =
      a.cross := by
  obtain same | other := overPass_cross_eq (g a).1
  · rw [symm_eq_of_val x g off same]
  · have turned := other.trans (hpart a).symm
    rw [symm_eq_of_val x g off turned, cross_partner]

lemma overPass_ofC_ne
    (y : {z : (code D').C // z ∉ ({toC x} : Finset (code D').C)}) :
    (overPass (ofC y.1)).cross ≠ x := by
  rw [cross_overPass]
  exact (mem_S_iff x y.1).1 y.2

/-- The bijection induced by `g` from the crossings of `D` to the crossings of `D'` other
than `x`. -/
noncomputable def crossEquivS :
    D.crossings ≃
      {z : (code D').C // z ∉ ({toC x} : Finset (code D').C)} where
  toFun a :=
    ⟨toC (g (overPass a)).1.cross,
      (mem_S_iff x _).2 (g (overPass a)).2⟩
  invFun y :=
    (g.symm ⟨overPass (ofC y.1), overPass_ofC_ne x y⟩).cross
  left_inv a := by
    simp only [ofC_toC]
    refine (cross_symm_overPass_cross' x g hpart (overPass a) _).trans ?_
    exact cross_overPass a
  right_inv y := by
    apply Subtype.ext
    simp only
    set b := g.symm ⟨overPass (ofC y.1), overPass_ofC_ne x y⟩
    have image_b : (g b).1 = overPass (ofC y.1) := by simp [b]
    have back : (g (overPass b.cross)).1.cross = ofC y.1 := by
      obtain same | other := overPass_cross_eq b
      · rw [same, image_b, cross_overPass]
      · rw [other, hpart, image_b, cross_partner, cross_overPass]
    exact congrArg toC back

lemma crossEquivS_val (a : D.crossings) :
    ofC (crossEquivS x g hpart a).1 =
      (g (overPass a)).1.cross := rfl

variable (heights : ∀ a : Pass D, (g a).1.over = a.over)
variable (signed : ∀ a : Pass D, ε (g a).1.cross = ε a.cross)

include heights signed in
lemma leg_smooth (a : D.crossings) (j : ZMod 4) :
    legEquiv D'
        (ofC (crossEquivS x g hpart a).1, j) =
      Prod.map (fun b => (g b).1) id
        (legEquiv D (a, j)) := by
  have raised : (g (overPass a)).1.over = true := by
    rw [heights, overPass_over]
  have over_eq : overPass (g (overPass a)).1.cross = (g (overPass a)).1 :=
    (eq_overPass raised).symm
  have under_eq :
      underPass (g (overPass a)).1.cross = (g (underPass a)).1 := by
    rw [underPass, over_eq, underPass, hpart]
  have same_sign : ε (g (overPass a)).1.cross = ε a := by
    rw [signed, cross_overPass]
  rw [crossEquivS_val]
  change leg _ j = Prod.map _ id (leg a j)
  obtain rfl | rfl | rfl | rfl := zmod4_cases j <;>
    simp [over_eq, under_eq, same_sign]

/-- The connection used in the smoothing of a positive crossing replaces the pass of a leg by its
partner and reverses the direction of the leg. -/
lemma legEquiv_smoothConn
    {a : D'.crossings} (pos : ε a = 1) (j : ZMod 4) :
    legEquiv D' (a, LinkCode.smoothConn false j) =
      (partner D' (leg a j).1, !(leg a j).2) := by
  have to_under : partner D' (overPass a) = underPass a := rfl
  have to_over : partner D' (underPass a) = overPass a := by
    rw [underPass, partner_partner]
  have conn0 : LinkCode.smoothConn false 0 = 1 := by decide
  have conn1 : LinkCode.smoothConn false 1 = 0 := by decide
  have conn2 : LinkCode.smoothConn false 2 = 3 := by decide
  have conn3 : LinkCode.smoothConn false 3 = 2 := by decide
  change leg a (LinkCode.smoothConn false j) = _
  obtain rfl | rfl | rfl | rfl := zmod4_cases j
  · rw [conn0]
    simp [pos, to_over]
  · rw [conn1]
    simp [pos, to_under]
  · rw [conn2]
    simp [pos, to_over]
  · rw [conn3]
    simp [pos, to_under]

lemma conn_symm (pos : ε x = 1) {a : Pass D'}
    (here : a.cross = x) (s : Bool) :
    (((legEquiv D').symm (a, s)).1,
        LinkCode.smoothConn false ((legEquiv D').symm (a, s)).2) =
      (legEquiv D').symm (partner D' a, !s) := by
  have at_x : ((legEquiv D').symm (a, s)).1 = x := here
  have pos' : ε ((legEquiv D').symm (a, s)).1 = 1 := by
    rw [at_x]
    exact pos
  have moved := legEquiv_smoothConn pos' ((legEquiv D').symm (a, s)).2
  have leg_eq : legEquiv D' ((legEquiv D').symm (a, s)) = (a, s) :=
    Equiv.apply_symm_apply _ _
  change leg _ _ = _ at leg_eq
  rw [Equiv.eq_symm_apply, moved, leg_eq]

/-- The next pass off `x`: each time the walk comes to `x`, it continues along the oriented
smoothing there. -/
noncomputable def nxt (a : Pass D') :
    Pass D' :=
  if (succ D' a).cross ≠ x then
    succ D' a
  else if (succ D' (partner D' (succ D' a))).cross ≠ x then
    succ D' (partner D' (succ D' a))
  else
    succ D' (partner D' (succ D' (partner D' (succ D' a))))

lemma eq_or_eq_partner {a b : Pass D'}
    (same : b.cross = a.cross) :
    b = a ∨ b = partner D' a := by
  by_cases e : b = a
  · exact Or.inl e
  · exact Or.inr (eq_partner_of_cross_eq same e)

/-- A walk that starts off `x` leaves `x` after at most two consecutive visits. -/
lemma third_ne {a : Pass D'} (off : a.cross ≠ x)
    (hit1 : (succ D' a).cross = x)
    (hit2 : (succ D' (partner D' (succ D' a))).cross = x) :
    (succ D' (partner D'
      (succ D' (partner D' (succ D' a))))).cross ≠ x := by
  set b := succ D' a with b_def
  have fixed : succ D' (partner D' b) = partner D' b := by
    refine (eq_or_eq_partner (hit2.trans hit1.symm)).resolve_left fun e => ?_
    have back := (succ D').injective e
    exact off (by rw [← back, cross_partner, hit1])
  rw [fixed, partner_partner]
  intro hit3
  obtain same | other := eq_or_eq_partner (hit3.trans hit1.symm)
  · have back := (succ D').injective same
    exact off (by rw [← back, hit1])
  · exact partner_ne b ((succ D').injective (other.trans fixed.symm)).symm

/-- Regards a leg of the code as a leg at a crossing of the diagram. -/
def ofL (l : (code D').C × ZMod 4) :
    D'.crossings × ZMod 4 := l

lemma ofL_α (l : (code D').C × ZMod 4) :
    ofL ((code D').α l) =
      (legEquiv D').symm (germα (legEquiv D' (ofL l))) := rfl

lemma mem_S_iff' (l : (code D').C × ZMod 4) :
    l.1 ∈ ({toC x} : Finset (code D').C) ↔
      (ofL l).1 = x :=
  not_iff_not.1 (mem_S_iff x l.1)

lemma fst_symm (a : Pass D') (s : Bool) :
    ((legEquiv D').symm (a, s)).1 = a.cross := rfl

/-- Forgets that a leg of the spliced code avoids `x`. -/
def lift
    (l : {z : (code D').C // z ∉ ({toC x} : Finset (code D').C)} × ZMod 4) :
    (code D').C × ZMod 4 :=
  (l.1.1, l.2)

lemma lift_inj
    {l l' : {z : (code D').C // z ∉ ({toC x} : Finset (code D').C)} × ZMod 4}
    (same : lift x l = lift x l') : l = l' := by
  have fst_eq := congrArg Prod.fst same
  have snd_eq := congrArg Prod.snd same
  exact Prod.ext (Subtype.ext fst_eq) snd_eq

/-- The bijection of legs that is `crossEquivS` on crossings and leaves positions alone. -/
noncomputable def φS :
    D.crossings × ZMod 4 ≃
      {z : (code D').C // z ∉ ({toC x} : Finset (code D').C)} × ZMod 4 :=
  (crossEquivS x g hpart).prodCongr (Equiv.refl _)

include heights signed in
lemma ofL_lift_φS (l : D.crossings × ZMod 4) :
    ofL (lift x (φS x g hpart l)) =
      (legEquiv D').symm
        (Prod.map (fun b => (g b).1) id (legEquiv D l)) := by
  refine (Equiv.eq_symm_apply _).2 ?_
  exact leg_smooth x g hpart heights signed l.1 l.2

variable (follows : ∀ a : Pass D,
  (g (succ D a)).1 = nxt x (g a).1)

/-- How the A-smoothing at `x` connects legs. -/
def connA (l : (code D').C × ZMod 4) :
    (code D').C × ZMod 4 :=
  ⟨l.1, LinkCode.smoothConn false l.2⟩

lemma ofL_connA_of_mem (pos : ε x = 1)
    (l : (code D').C × ZMod 4) {a : Pass D'} {s : Bool}
    (reads : ofL l = (legEquiv D').symm (a, s))
    (here : a.cross = x) :
    ofL (connA l) =
      (legEquiv D').symm (partner D' a, !s) := by
  refine Eq.trans ?_ (conn_symm x pos here s)
  rw [← reads]
  rfl

include heights signed follows in
lemma α_smooth_out (pos : ε x = 1) (a : Pass D) :
    lift x
        (((code D').splice {toC x} connA).α
          (φS x g hpart ((legEquiv D).symm (a, true)))) =
      lift x
        (φS x g hpart ((legEquiv D).symm (succ D a, false))) := by
  set M := code D'
  set l₀ := φS x g hpart ((legEquiv D).symm (a, true))
  set b := (g a).1
  have b_off : b.cross ≠ x := (g a).2
  -- the edge involution in terms of passes
  have along : ∀ (l : M.C × ZMod 4) (r : Pass D') (s : Bool),
      ofL l = (legEquiv D').symm (r, s) →
        ofL (M.α l) = (legEquiv D').symm (germα (r, s)) := by
    intro l r s reads
    rw [ofL_α, reads, Equiv.apply_symm_apply]
  -- being at `x`, in terms of passes
  have located : ∀ (l : M.C × ZMod 4) (r : Pass D') (s : Bool),
      ofL l = (legEquiv D').symm (r, s) →
        (l.1 ∈ ({toC x} : Finset M.C) ↔ r.cross = x) := by
    intro l r s reads
    rw [mem_S_iff', reads, fst_symm]
  have conn_ok : M.ConnOK {toC x} connA :=
    LinkCode.connOK_smooth M (toC x) false
  have goal_leg :
      ofL (lift x (φS x g hpart ((legEquiv D).symm (succ D a, false)))) =
        (legEquiv D').symm (nxt x b, false) := by
    rw [ofL_lift_φS x g hpart heights signed, Equiv.apply_symm_apply]
    simp [follows, b]
  have reads0 : ofL (l₀.1.1, l₀.2) = (legEquiv D').symm (b, true) := by
    change ofL (lift x l₀) = _
    rw [ofL_lift_φS x g hpart heights signed, Equiv.apply_symm_apply]
    rfl
  have reads1 := along _ _ _ reads0
  simp only [germα, if_true] at reads1
  by_cases hit1 : (succ D' b).cross = x
  swap
  · -- `x` is not visited
    have out1 : (M.α (l₀.1.1, l₀.2)).1 ∉ ({toC x} : Finset M.C) :=
      fun bad => hit1 ((located _ _ _ reads1).1 bad)
    have spliced := LinkCode.splice_α_one M {toC x} connA l₀ out1
    rw [spliced]
    change ofL (M.α (l₀.1.1, l₀.2)) = ofL (lift x _)
    rw [goal_leg, reads1, nxt, if_pos hit1]
  have in1 : (M.α (l₀.1.1, l₀.2)).1 ∈ ({toC x} : Finset M.C) :=
    (located _ _ _ reads1).2 hit1
  have crossed1 := ofL_connA_of_mem x pos (M.α (l₀.1.1, l₀.2)) reads1 hit1
  have reads2 := along _ _ _ crossed1
  simp only [germα, Bool.not_false, if_true] at reads2
  by_cases hit2 : (succ D' (partner D' (succ D' b))).cross = x
  swap
  · -- `x` is visited once
    have out2 : (M.α (connA (M.α (l₀.1.1, l₀.2)))).1 ∉ ({toC x} : Finset M.C) :=
      fun bad => hit2 ((located _ _ _ reads2).1 bad)
    have spliced := LinkCode.splice_α_two M {toC x} connA conn_ok l₀ in1 out2
    rw [spliced]
    change ofL (M.α (connA (M.α (l₀.1.1, l₀.2)))) = ofL (lift x _)
    rw [goal_leg, reads2, nxt, if_neg (not_not.2 hit1), if_pos hit2]
  -- `x` is visited twice
  have in2 : (M.α (connA (M.α (l₀.1.1, l₀.2)))).1 ∈ ({toC x} : Finset M.C) :=
    (located _ _ _ reads2).2 hit2
  have crossed2 := ofL_connA_of_mem x pos _ reads2 hit2
  have reads3 := along _ _ _ crossed2
  simp only [germα, Bool.not_false, if_true] at reads3
  have leaves := third_ne x b_off hit1 hit2
  have out3 :
      (M.α (connA (M.α (connA (M.α (l₀.1.1, l₀.2)))))).1 ∉ ({toC x} : Finset M.C) :=
    fun bad => leaves ((located _ _ _ reads3).1 bad)
  have spliced := LinkCode.splice_α_three M {toC x} connA conn_ok l₀ in1 in2 out3
  rw [spliced]
  change ofL (M.α (connA (M.α (connA (M.α (l₀.1.1, l₀.2)))))) = ofL (lift x _)
  rw [goal_leg, reads3, nxt, if_neg (not_not.2 hit1), if_neg (not_not.2 hit2)]

include heights signed follows in
lemma α_smooth (pos : ε x = 1) (l : D.crossings × ZMod 4) :
    ((code D').splice {toC x} connA).α (φS x g hpart l) =
      φS x g hpart ((code D).α l) := by
  set N := (code D').splice {toC x} connA
  have germs : ∀ w, (code D).α ((legEquiv D).symm w) = (legEquiv D).symm (germα w) := by
    intro w
    change (legEquiv D).symm (germα (legEquiv D ((legEquiv D).symm w))) = _
    rw [Equiv.apply_symm_apply]
  have outward : ∀ b : Pass D, N.α (φS x g hpart ((legEquiv D).symm (b, true))) =
      φS x g hpart ((legEquiv D).symm (succ D b, false)) :=
    fun b => lift_inj x (α_smooth_out x g hpart heights signed follows pos b)
  obtain ⟨⟨a, s⟩, rfl⟩ := (legEquiv D).symm.surjective l
  cases s
  · set b := (succ D).symm a
    have succ_b : succ D b = a := by simp [b]
    have inward := outward b
    rw [succ_b] at inward
    rw [← inward]
    refine (N.α_α _).trans ?_
    rw [germs]
    simp [germα, b]
    exact rfl
  · rw [outward, germs]
    exact rfl

include hpart heights signed follows in
lemma nonempty_oIso_smooth_aux (pos : ε x = 1)
    (s : Bool) (s_eq : s = false)
    (O : ((code D').smooth (toC x) s).Orientation)
    (outs : ∀ l, O.out l = (orient D').out (l.1.1, l.2))
    (free : freeCount D =
      freeCount D' + (code D').loopOrbits {toC x} connA / 2) :
    Nonempty (LinkCode.OIso (orient D) O) := by
  subst s_eq
  refine Nonempty.intro
    (LinkCode.OIso.ofLegEquiv (φS x g hpart)
      (fun l => α_smooth x g hpart heights signed follows pos l)
      (fun _ _ => rfl) (fun _ => Or.inl rfl) free (fun l => ?_))
  have reads := ofL_lift_φS x g hpart heights signed l
  rw [outs]
  exact congrArg Prod.snd
    ((congrArg (legEquiv D') reads).trans (Equiv.apply_symm_apply _ _))

include hpart heights signed follows in
/-- Suppose `g` is a bijection from the passes of `D` to the passes of `D'` away from a positive
crossing `x`, compatible with partners, heights and signs, and carrying `succ` to the successor
along the oriented smoothing at `x`. When the counts of free circles also match, the oriented code
of `D` is isomorphic to the oriented smoothing at `x` of the code of `D'`. -/
theorem nonempty_oIso_smooth
    (pos : ε x = 1)
    (free : freeCount D =
      freeCount D' + (code D').loopOrbits {toC x} connA / 2) :
    Nonempty
      (LinkCode.OIso (orient D) ((orient D').smooth (toC x))) := by
  have not_neg :
      decide ((code D').sign (orient D') (toC x) = -1) = false := by
    have sign_x : (code D').sign (orient D') (toC x) = ε x := sign_code x
    rw [sign_x, pos]
    decide
  exact nonempty_oIso_smooth_aux x g hpart heights signed follows pos
    _ not_neg _ (fun _ => rfl) free

end Smooth

section Outside

variable {K : Set (ℝ × ℝ)}

/-- When two links have the same oriented part outside `K`, every point of the first that projects
off `int K` is a point of the second, with velocity the same up to a positive factor. -/
lemma exists_of_oriented
    (agree : D.orientedOutside K = D'.orientedOutside K)
    {i : Fin D.n} {t : ℝ}
    (off : (D.toFun i t).1 ∉ interior K) :
    ∃ k u, D'.toFun k u = D.toFun i t ∧
      ∃ r : ℝ, 0 < r ∧
        deriv (D.toFun i) t = r • deriv (D'.toFun k) u := by
  have mem : (D.toFun i t, (1 : ℝ) • deriv (D.toFun i) t) ∈ D.orientedOutside K :=
    ⟨i, t, 1, one_pos, off, rfl⟩
  rw [agree] at mem
  obtain ⟨k, u, r, r_pos, -, eqs⟩ := mem
  simp only [one_smul, Prod.mk.injEq] at eqs
  exact ⟨k, u, eqs.1.symm, r, r_pos, eqs.2⟩

lemma velocity_eq (k : Fin D.n) (u : ℝ) :
    D.velocity k u = (deriv (D.toFun k) u).1 := by
  have vel := ((D.smooth k).differentiable (by simp) u).hasDerivAt
  exact ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).hasFDerivAt.comp_hasDerivAt u vel).deriv

variable (h : D.orientedOutside K =
  D'.orientedOutside K)

include h in
lemma mem_crossings_of_off {z : ℝ × ℝ}
    (off : z ∉ interior K) (double : z ∈ D.crossings) :
    z ∈ D'.crossings := by
  obtain ⟨k, l, u, w, at_u, at_w, apart⟩ := double
  obtain ⟨k', u', eq_u, -⟩ := exists_of_oriented h (i := k) (t := u) (by rwa [at_u])
  obtain ⟨l', w', eq_w, -⟩ := exists_of_oriented h (i := l) (t := w) (by rwa [at_w])
  refine ⟨k', l', u', w', ?_, ?_, ?_⟩
  · rw [eq_u, at_u]
  · rw [eq_w, at_w]
  · rw [eq_u, eq_w]
    exact apart

/-- The pass of `D'` at the same point as a given pass of `D` off `int K`. -/
noncomputable def tr (a : Pass D)
    (off : a.pt.1 ∉ interior K) : Pass D' :=
  Pass.mk'
    (exists_of_oriented h off).choose
    (exists_of_oriented h off).choose_spec.choose
    (by
      rw [(exists_of_oriented h off).choose_spec.choose_spec.1]
      exact mem_crossings_of_off h off a.2.2)

lemma pt_tr (a : Pass D)
    (off : a.pt.1 ∉ interior K) :
    (tr h a off).pt = a.pt := by
  unfold tr
  rw [Pass.pt_mk']
  exact (exists_of_oriented h off).choose_spec.choose_spec.1

lemma velocity_tr (a : Pass D)
    (off : a.pt.1 ∉ interior K) :
    ∃ r : ℝ, 0 < r ∧
      D.velocity a.comp a.t =
        r • D'.velocity (tr h a off).comp (tr h a off).t := by
  obtain ⟨r, r_pos, vel⟩ := (exists_of_oriented h off).choose_spec.choose_spec.2
  refine ⟨r, r_pos, ?_⟩
  change D.velocity a.comp a.t = r • D'.velocity (exists_of_oriented h off).choose
    (Int.fract (exists_of_oriented h off).choose_spec.choose)
  refine (velocity_eq a.comp a.t).trans ?_
  rw [velocity_fract, velocity_eq]
  exact congrArg Prod.fst vel

/-- The passes of a diagram at crossings outside the interior of a given set. -/
abbrev Off (E : PlaneDiagram) (L : Set (ℝ × ℝ)) : Type :=
  {a : Pass E // a.pt.1 ∉ interior L}

/-- The passes of `D` off `int K` correspond to those of `D'` off `int K`, a pass going to the
one at the same point of `ℝ³`. -/
noncomputable def trOff :
    Off D K ≃ Off D' K where
  toFun a := ⟨tr h a.1 a.2, by rw [pt_tr]; exact a.2⟩
  invFun a := ⟨tr h.symm a.1 a.2, by rw [pt_tr]; exact a.2⟩
  left_inv a := Subtype.ext (Pass.eq_of_pt_eq (by simp only [pt_tr]))
  right_inv a := Subtype.ext (Pass.eq_of_pt_eq (by simp only [pt_tr]))

lemma pt_trOff (a : Off D K) :
    (trOff h a).1.pt = a.1.pt :=
  pt_tr h a.1 a.2

lemma partner_off (a : Off D K) :
    (partner D a.1).pt.1 ∉ interior K := by
  rw [Pass.cross_eq_iff.1 (cross_partner a.1)]
  exact a.2

lemma trOff_partner (a : Off D K) :
    (trOff h ⟨partner D a.1, partner_off a⟩).1 =
      partner D' (trOff h a).1 := by
  have at_mate := pt_trOff h ⟨partner D a.1, partner_off a⟩
  have at_a := pt_trOff h a
  apply eq_partner_of_cross_eq
  · rw [Pass.cross_eq_iff, at_mate, at_a]
    exact Pass.cross_eq_iff.1 (cross_partner a.1)
  · intro e
    refine partner_ne a.1 (Pass.eq_of_pt_eq ?_)
    exact at_mate.symm.trans ((congrArg Pass.pt e).trans at_a)

lemma over_trOff (a : Off D K) :
    (trOff h a).1.over = a.1.over := by
  have at_mate := pt_trOff h ⟨partner D a.1, partner_off a⟩
  rw [trOff_partner h a] at at_mate
  unfold Pass.over
  rw [at_mate, pt_trOff]

lemma crossingSign_trOff (a b : Off D K) :
    D'.crossingSign (trOff h a).1.comp (trOff h a).1.t
        (trOff h b).1.comp (trOff h b).1.t =
      D.crossingSign a.1.comp a.1.t b.1.comp b.1.t := by
  obtain ⟨r, r_pos, vel_a⟩ := velocity_tr h a.1 a.2
  obtain ⟨s, s_pos, vel_b⟩ := velocity_tr h b.1 b.2
  -- the determinant is multiplied by `r * s`
  have pull : ∀ u v u' v' : ℝ,
      r * u * (s * v) - r * u' * (s * v') = (r * s) * (u * v - u' * v') := by
    intros
    ring
  unfold crossingSign
  rw [vel_a, vel_b]
  simp only [smul_eq_mul, Prod.smul_fst, Prod.smul_snd]
  rw [pull, sign_mul, sign_pos (mul_pos r_pos s_pos), one_mul]
  rfl

lemma overPass_off (a : Off D K) :
    (overPass a.1.cross).pt.1 ∉ interior K := by
  rw [Pass.cross_eq_iff.1 (cross_overPass a.1.cross)]
  exact a.2

lemma ε_trOff (a : Off D K) :
    ε (trOff h a).1.cross = ε a.1.cross := by
  set o : Off D K := ⟨overPass a.1.cross, overPass_off a⟩
  have same_cross : (trOff h o).1.cross = (trOff h a).1.cross := by
    rw [Pass.cross_eq_iff, pt_trOff, pt_trOff]
    exact Pass.cross_eq_iff.1 (cross_overPass a.1.cross)
  have o_over : (trOff h o).1.over = true :=
    (over_trOff h o).trans (overPass_over a.1.cross)
  have upper : overPass (trOff h a).1.cross = (trOff h o).1 := by
    rw [← same_cross]
    exact (eq_overPass o_over).symm
  have lower : underPass (trOff h a).1.cross =
      (trOff h ⟨partner D o.1, partner_off o⟩).1 := by
    rw [underPass, upper, trOff_partner]
  unfold ε
  rw [upper, lower, crossingSign_trOff]
  rfl

end Outside

section Swap

variable {K : Set (ℝ × ℝ)} (agree :
    D.orientedOutside K = D'.orientedOutside K)
  {z : ℝ × ℝ} (zD : z ∈ D.crossings)
  (zD' : z ∈ D'.crossings)

/-- How passes correspond under a crossing change at `z`, the only crossing in `int K`: the over
and under passes at `z` trade places, and every other pass goes to the one at the same point. -/
noncomputable def swapFun (a : Pass D) :
    Pass D' :=
  haveI := Classical.propDecidable
  if inside : a.pt.1 ∈ interior K then
    (if a.over then underPass (⟨z, zD'⟩ : D'.crossings)
      else overPass ⟨z, zD'⟩)
  else tr agree a inside

variable
  (loneD : ∀ a : Pass D, a.pt.1 ∈ interior K → a.pt.1 = z)
  (loneD' : ∀ a : Pass D', a.pt.1 ∈ interior K → a.pt.1 = z)

lemma pt_fst_overPass (d : D.crossings) :
    (overPass d).pt.1 = d.1 := by
  have same := cross_overPass d
  exact congrArg Subtype.val same

lemma pt_fst_underPass (d : D.crossings) :
    (underPass d).pt.1 = d.1 := by
  have same := cross_underPass d
  exact congrArg Subtype.val same

lemma swapFun_in_eq {a : Pass D}
    (inside : a.pt.1 ∈ interior K) :
    swapFun agree zD' a =
      if a.over then underPass (⟨z, zD'⟩ : D'.crossings)
      else overPass ⟨z, zD'⟩ := by
  unfold swapFun
  rw [dif_pos inside]
  split_ifs <;> rfl

lemma swapFun_in {a : Pass D}
    (inside : a.pt.1 ∈ interior K) :
    (swapFun agree zD' a).pt.1 = z := by
  rw [swapFun_in_eq agree zD' inside]
  split_ifs
  · exact pt_fst_underPass _
  · exact pt_fst_overPass _

lemma swapFun_off {a : Pass D}
    (off : a.pt.1 ∉ interior K) :
    swapFun agree zD' a = tr agree a off := by
  unfold swapFun
  exact dif_neg off

include loneD in
lemma cross_eq_of_in {a : Pass D}
    (inside : a.pt.1 ∈ interior K) :
    a.cross = ⟨z, zD⟩ :=
  Subtype.ext (loneD a inside)

include loneD in
lemma swap_left_inv
    (zK : z ∈ interior K) (a : Pass D) :
    swapFun agree.symm zD
      (swapFun agree zD' a) = a := by
  by_cases inside : a.pt.1 ∈ interior K
  · have image_in : (swapFun agree zD' a).pt.1 ∈ interior K := by
      rw [swapFun_in agree zD' inside]
      exact zK
    have a_cross := cross_eq_of_in zD loneD inside
    rw [swapFun_in_eq agree.symm zD image_in, swapFun_in_eq agree zD' inside]
    cases level : a.over
    · simp only [overPass_over, if_true, if_false, Bool.false_eq_true]
      rw [← a_cross]
      exact (eq_underPass level).symm
    · simp only [underPass_over, if_true, if_false, Bool.false_eq_true]
      rw [← a_cross]
      exact (eq_overPass level).symm
  · have image_off : (swapFun agree zD' a).pt.1 ∉ interior K := by
      rw [swapFun_off agree zD' inside, pt_tr]
      exact inside
    apply Pass.eq_of_pt_eq
    rw [swapFun_off agree.symm zD image_off, pt_tr,
      swapFun_off agree zD' inside, pt_tr]

/-- The bijection between the passes of two diagrams that differ by a crossing change at `z`. -/
noncomputable def swapEquiv
    (zK : z ∈ interior K) :
    Pass D ≃ Pass D' where
  toFun := swapFun agree zD'
  invFun := swapFun agree.symm zD
  left_inv := swap_left_inv agree zD zD' loneD zK
  right_inv := swap_left_inv agree.symm zD' zD loneD' zK

lemma partner_in {a : Pass D}
    (inside : a.pt.1 ∈ interior K) :
    (partner D a).pt.1 ∈ interior K := by
  rw [Pass.cross_eq_iff.1 (cross_partner a)]
  exact inside

lemma partner_underPass' (d : D'.crossings) :
    partner D' (underPass d) = overPass d := by
  rw [underPass, partner_partner]

lemma swap_partner (a : Pass D) :
    swapFun agree zD' (partner D a) =
      partner D' (swapFun agree zD' a) := by
  by_cases inside : a.pt.1 ∈ interior K
  · rw [swapFun_in_eq agree zD' (partner_in inside),
      swapFun_in_eq agree zD' inside, over_partner]
    cases a.over
    · simp [underPass]
    · simp [partner_underPass']
  · have mate_off : (partner D a).pt.1 ∉ interior K :=
      partner_off (K := K) ⟨a, inside⟩
    rw [swapFun_off agree zD' mate_off, swapFun_off agree zD' inside]
    exact trOff_partner agree ⟨a, inside⟩

include loneD in
lemma off_of_cross_ne {a : Pass D}
    (away : a.cross ≠ ⟨z, zD⟩) :
    a.pt.1 ∉ interior K :=
  fun inside => away (cross_eq_of_in zD loneD inside)

lemma in_of_cross_eq
    (zK : z ∈ interior K) {a : Pass D}
    (here : a.cross = ⟨z, zD⟩) :
    a.pt.1 ∈ interior K := by
  have a_at : a.pt.1 = z := congrArg Subtype.val here
  rw [a_at]
  exact zK

/-- Let `D` and `D'` differ by a crossing change at `z`. If the bijection of passes carries
successors to successors and there are equally many free circles, then the oriented code of `D` is
isomorphic to that of `D'` switched at `z`. -/
theorem nonempty_oIso_neg
    (zK : z ∈ interior K)
    (neg : ε (⟨z, zD⟩ : D.crossings) = -1)
    (pos : ε (⟨z, zD'⟩ : D'.crossings) = 1)
    (follows : ∀ a,
      swapEquiv agree zD zD' loneD loneD' zK (succ D a) =
        succ D' (swapEquiv agree zD zD' loneD loneD' zK a))
    (free : freeCount D = freeCount D') :
    Nonempty (LinkCode.OIso (orient D)
      ((orient D').switch (⟨z, zD'⟩ : D'.crossings))) := by
  set F := swapEquiv agree zD zD' loneD loneD' zK
  have mates : ∀ a, F (partner D a) = partner D' (F a) :=
    swap_partner agree zD'
  have z_to_z : crossEquiv F mates ⟨z, zD⟩ = ⟨z, zD'⟩ := by
    change (swapFun agree zD' (overPass ⟨z, zD⟩)).cross = _
    have inside := in_of_cross_eq zD zK (cross_overPass (⟨z, zD⟩ : D.crossings))
    rw [swapFun_in_eq agree zD' inside, overPass_over, if_pos rfl, cross_underPass]
  -- over and under are exchanged at `z`
  have flipped : ∀ a : Pass D, a.cross = ⟨z, zD⟩ → (F a).over = !a.over := by
    intro a here
    change (swapFun agree zD' a).over = !a.over
    rw [swapFun_in_eq agree zD' (in_of_cross_eq zD zK here)]
    cases a.over <;> simp [overPass_over, underPass_over]
  -- and nowhere else
  have kept : ∀ a : Pass D, a.cross ≠ ⟨z, zD⟩ → (F a).over = a.over := by
    intro a away
    have off := off_of_cross_ne zD loneD away
    change (swapFun agree zD' a).over = a.over
    rw [swapFun_off agree zD' off]
    exact over_trOff agree ⟨a, off⟩
  have signs : ∀ d : D.crossings, d ≠ ⟨z, zD⟩ → ε (crossEquiv F mates d) = ε d := by
    intro d d_ne
    have away : (overPass d).cross ≠ ⟨z, zD⟩ := by
      rw [cross_overPass]
      exact d_ne
    have off := off_of_cross_ne zD loneD away
    change ε (swapFun agree zD' (overPass d)).cross = ε d
    rw [swapFun_off agree zD' off]
    have same := ε_trOff agree ⟨overPass d, off⟩
    rw [cross_overPass] at same
    exact same
  have switched := nonempty_oIso_switch F mates ⟨z, zD⟩ kept flipped signs neg
    (by rw [z_to_z]; exact pos) follows free
  rw [z_to_z] at switched
  exact switched

end Swap

section Zero

variable {K : Set (ℝ × ℝ)} (agree :
    D.orientedOutside K = D'.orientedOutside K)
  {z : ℝ × ℝ} (zD' : z ∈ D'.crossings)
  (zK : z ∈ interior K)
  (offD : ∀ a : Pass D, a.pt.1 ∉ interior K)
  (loneD' : ∀ a : Pass D', a.pt.1 ∈ interior K → a.pt.1 = z)

include zK in
lemma cross_ne_of_off {b : Pass D'}
    (off : b.pt.1 ∉ interior K) :
    b.cross ≠ ⟨z, zD'⟩ :=
  fun here => off (in_of_cross_eq zD' zK here)

/-- If no crossing of `D` lies in `int K`, its passes correspond to the passes of `D'` away from
`z`, a pass going to the one at the same point. -/
noncomputable def zeroEquiv :
    Pass D ≃ {b : Pass D' // b.cross ≠ ⟨z, zD'⟩} where
  toFun a :=
    ⟨tr agree a (offD a),
      cross_ne_of_off zD' zK (by rw [pt_tr]; exact offD a)⟩
  invFun b := tr agree.symm b.1 (off_of_cross_ne zD' loneD' b.2)
  left_inv a :=
    Pass.eq_of_pt_eq (by rw [pt_tr, pt_tr])
  right_inv b :=
    Subtype.ext (Pass.eq_of_pt_eq (by rw [pt_tr, pt_tr]))

lemma zeroEquiv_val (a : Pass D) :
    (zeroEquiv agree zD' zK offD loneD' a).1 =
      tr agree a (offD a) :=
  rfl

/-- Let `D` have no crossing in `int K`. If successors in `D` match those along the oriented
smoothing of `D'` at `z`, and the free circles are counted correctly, then the oriented code of `D`
is isomorphic to that smoothing. -/
theorem nonempty_oIso_zero
    (pos : ε (⟨z, zD'⟩ : D'.crossings) = 1)
    (follows : ∀ a,
      (zeroEquiv agree zD' zK offD loneD' (succ D a)).1 =
        nxt ⟨z, zD'⟩ (zeroEquiv agree zD' zK offD loneD' a).1)
    (free : freeCount D =
      freeCount D' + (code D').loopOrbits {toC ⟨z, zD'⟩} connA / 2) :
    Nonempty
      (LinkCode.OIso (orient D) ((orient D').smooth (toC ⟨z, zD'⟩))) := by
  refine nonempty_oIso_smooth ⟨z, zD'⟩
    (zeroEquiv agree zD' zK offD loneD') ?_ ?_ ?_ follows pos free
  · intro a
    exact trOff_partner agree ⟨a, offD a⟩
  · intro a
    exact over_trOff agree ⟨a, offD a⟩
  · intro a
    exact ε_trOff agree ⟨a, offD a⟩

end Zero

section Rim

/-- The four points at which the legs leave a smoothed crossing are distinct. -/
lemma exits_distinct
    {K C : Set (ℝ × ℝ)} {z : ℝ × ℝ} {E : PlaneDiagram}
    {b : Bool} (smoothing : E.IsSmoothingAt z b K C) :
    ∃ i s j t, E.IsCrossing z i s j t ∧
      ∃ v w : SignType → ℝ × ℝ,
        (∀ e ∈ ({1, -1} : Set SignType),
          E.LegExit K i s e (v e) ∧
            E.LegExit K j t
              ((if b then 1 else -1) * E.crossingSign i s j t * e) (w e)) ∧
        v 1 ≠ w 1 ∧ v (-1) ≠ w (-1) ∧
        v 1 ≠ v (-1) ∧ v 1 ≠ w (-1) ∧
        w 1 ≠ v (-1) ∧ w 1 ≠ w (-1) := by
  obtain ⟨-, -, -, -, -, i, s, j, t, double, v, w, arcs, legs, apart, -⟩ := smoothing
  have on_v : ∀ e, v e ∈ range (arcs e) := fun e => ⟨0, (arcs e).source⟩
  have on_w : ∀ e, w e ∈ range (arcs e) := fun e => ⟨1, (arcs e).target⟩
  -- the two arcs do not meet
  have across : ∀ a c : ℝ × ℝ, a ∈ range (arcs 1) → c ∈ range (arcs (-1)) → a ≠ c := by
    rintro a c on_a on_c rfl
    exact Set.disjoint_left.1 apart on_a on_c
  -- neither arc closes up
  have along : ∀ e ∈ ({1, -1} : Set SignType), v e ≠ w e := by
    intro e he meet
    have closed : (arcs e) 0 = (arcs e) 1 :=
      calc (arcs e) 0 = v e := (arcs e).source
        _ = w e := meet
        _ = (arcs e) 1 := (arcs e).target.symm
    exact zero_ne_one ((legs e he).2.2 closed)
  refine ⟨i, s, j, t, double, v, w, fun e he => ⟨(legs e he).1, (legs e he).2.1⟩,
    along 1 (by simp), along (-1) (by simp), ?_, ?_, ?_, ?_⟩
  · exact across _ _ (on_v 1) (on_v (-1))
  · exact across _ _ (on_v 1) (on_w (-1))
  · exact across _ _ (on_w 1) (on_v (-1))
  · exact across _ _ (on_w 1) (on_w (-1))

end Rim

section Main

variable {K : Set (ℝ × ℝ)}
  {x : ℝ × ℝ} {Dp Dn D0 : PlaneDiagram}

lemma mem_of_hasSign {E : PlaneDiagram} {s : SignType}
    (signed : E.HasSign x s) :
    x ∈ E.crossings := by
  obtain ⟨i, t, j, u, ⟨at_t, at_u, below⟩, -⟩ := signed
  refine ⟨i, j, t, u, at_t, at_u, fun same => ?_⟩
  rw [same] at below
  exact lt_irrefl _ below

lemma in_eq_of_inter {E : PlaneDiagram}
    (meet : E.crossings ∩ K = {x}) (a : Pass E)
    (inside : a.pt.1 ∈ interior K) :
    a.pt.1 = x := by
  have both : a.pt.1 ∈ E.crossings ∩ K := ⟨a.2.2, interior_subset inside⟩
  rw [meet] at both
  exact Set.eq_of_mem_singleton both

lemma ε_of_hasSign {E : PlaneDiagram} {s : SignType}
    (signed : E.HasSign x s) :
    ε (⟨x, mem_of_hasSign signed⟩ : E.crossings) =
      if s = 1 then 1 else -1 := by
  have sgn_x := (hasSign_iff_sgn (⟨x, mem_of_hasSign signed⟩ : E.crossings) s).1 signed
  change (if sgn (⟨x, mem_of_hasSign signed⟩ : E.crossings) = 1
    then 1 else -1 : ℤˣ) = _
  rw [sgn_x]

/-- The number of loops closed off by the oriented smoothing at a positive crossing, expressed
through the successors of its two passes. -/
lemma loopOrbits_pass
    {E : PlaneDiagram} (d : E.crossings)
    (pos : ε d = 1) :
    (code E).loopOrbits {toC d} connA / 2 =
      (if succ E (overPass d) = underPass d
        then 1 else 0) +
      (if succ E (underPass d) = overPass d
        then 1 else 0) +
      (if succ E (overPass d) = overPass d ∧
          succ E (underPass d) = underPass d
        then 1 else 0) := by
  -- An arc of the code joins two legs at `d` exactly when the germs of those legs are joined.
  have joined : ∀ k l : ZMod 4,
      (code E).α (toC d, k) = (toC d, l) ↔ germα (leg d k) = leg d l := by
    intro k l
    change (legEquiv E).symm (germα (legEquiv E (d, k))) = (d, l) ↔ _
    exact (legEquiv E).symm_apply_eq
  have count := Khovanov.Code.a5s.loopOrbits_A (code E) (toC d) (orient E)
    (by change (leg d 0).2 = false; simp)
    (by change (leg d 1).2 = true; simp [pos])
  change (code E).loopOrbits {toC d}
    (Khovanov.Code.a5s.cA (code E)) / 2 = _
  rw [count, Nat.mul_div_cancel_left _ two_pos]
  simp [joined, germα, pos]

variable (triple : IsSkeinTriple K x Dp Dn D0)

/-- Passes of `Dneg` matched with passes of `Dpos`: outside `int K` the point is kept, and at `x`
the over and under passes are exchanged. -/
noncomputable def negEquiv :
    Pass Dn ≃ Pass Dp :=
  swapEquiv triple.1
    (mem_of_hasSign triple.2.2.2.1)
    (mem_of_hasSign triple.2.2.1)
    (in_eq_of_inter triple.2.2.2.2.2.2.2.1)
    (in_eq_of_inter triple.2.2.2.2.1.2.2.1)
    triple.2.2.2.2.1.2.1

/-- Passes of `Dzero` matched, point by point, with those passes of `Dpos` that do not lie
over `x`. -/
noncomputable def zeroEquiv'
    (off : ∀ a : Pass D0, a.pt.1 ∉ interior K) :
    Pass D0 ≃
      {b : Pass Dp // b.cross ≠ ⟨x, mem_of_hasSign triple.2.2.1⟩} :=
  zeroEquiv triple.2.1
    (mem_of_hasSign triple.2.2.1)
    triple.2.2.2.2.1.2.1
    off
    (in_eq_of_inter triple.2.2.2.2.1.2.2.1)

/-- Reduction of `code_skein` to statements about successors and free circles. What is assumed:
`negEquiv` carries the successor of `Dneg` to that of `Dpos`, and the two have equally many free
circles; `Dzero` has no crossing in `int K`, its successor is that of `Dpos` rerouted by the
oriented smoothing at `x`, and its free circles are those of `Dpos` together with one for every
loop which that smoothing closes. -/
theorem code_skein_of
    (off : ∀ a : Pass D0, a.pt.1 ∉ interior K)
    (followsN : ∀ a,
      negEquiv triple (succ Dn a) =
        succ Dp (negEquiv triple a))
    (freeN : freeCount Dn = freeCount Dp)
    (follows0 : ∀ a,
      (zeroEquiv' triple off (succ D0 a)).1 =
        nxt ⟨x, mem_of_hasSign triple.2.2.1⟩
          (zeroEquiv' triple off a).1)
    (free0 : freeCount D0 =
      freeCount Dp +
        ((if succ Dp (overPass ⟨x, mem_of_hasSign triple.2.2.1⟩) =
              underPass ⟨x, mem_of_hasSign triple.2.2.1⟩
            then 1 else 0) +
          (if succ Dp (underPass ⟨x, mem_of_hasSign triple.2.2.1⟩) =
              overPass ⟨x, mem_of_hasSign triple.2.2.1⟩
            then 1 else 0) +
          (if succ Dp (overPass ⟨x, mem_of_hasSign triple.2.2.1⟩) =
                overPass ⟨x, mem_of_hasSign triple.2.2.1⟩ ∧
              succ Dp (underPass ⟨x, mem_of_hasSign triple.2.2.1⟩) =
                underPass ⟨x, mem_of_hasSign triple.2.2.1⟩
            then 1 else 0))) :
    ∃ d : Dp.crossings,
      d.1 = x ∧
      (code Dp).sign (orient Dp) d = 1 ∧
      Nonempty
        (LinkCode.OIso (orient Dn) ((orient Dp).switch d)) ∧
      Nonempty
        (LinkCode.OIso (orient D0) ((orient Dp).smooth d)) := by
  have memP := mem_of_hasSign triple.2.2.1
  have memN := mem_of_hasSign triple.2.2.2.1
  have onlyP := in_eq_of_inter triple.2.2.2.2.1.2.2.1
  have signP : ε (⟨x, memP⟩ : Dp.crossings) = 1 :=
    (ε_of_hasSign triple.2.2.1).trans rfl
  have signN : ε (⟨x, memN⟩ : Dn.crossings) = -1 :=
    (ε_of_hasSign triple.2.2.2.1).trans rfl
  refine ⟨⟨x, memP⟩, rfl, ?sign, ?switched, ?smoothed⟩
  case sign => rw [sign_code, signP]
  case switched =>
    exact nonempty_oIso_neg triple.1 memN memP
      (in_eq_of_inter triple.2.2.2.2.2.2.2.1) onlyP
      triple.2.2.2.2.1.2.1 signN signP followsN freeN
  case smoothed =>
    exact nonempty_oIso_zero triple.2.1 memP triple.2.2.2.2.1.2.1 off onlyP signP follows0
      (by rw [loopOrbits_pass _ signP]; exact free0)

end Main

end Khovanov.PlaneDiagram.a5s
