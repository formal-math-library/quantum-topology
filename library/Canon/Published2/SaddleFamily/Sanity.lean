/-
Tests for saddle functions and for continuous families of them.
-/
import Canon.Published2.SaddleFamily
import Canon.Published3.Analysis.SaddleFunction
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Tests for saddle functions and their families

* For functions with real values, a saddle function is one that is concave in the first variable and
  convex in the second, in the sense of Mathlib. Strict saddle functions are saddle functions.
* The Lagrangian of a minimisation problem, which takes the value `-∞`, is a saddle function.
* Exchange of the variables and of the sign.
* The saddle points form a convex set, and the value there is the minimax value.
* On open convex sets of finite-dimensional spaces, real-valued saddle functions that depend
  continuously on `θ` are jointly continuous. So a constant family is a saddle function with a
  saddle point.
* The functions `‖v - b‖² - ‖u - a‖²` and `⟪u - a, v - b⟫` with moving centre `(a, b)` are examples.
* The function `v² (1 + u²) - u²` is none: it is concave in `u` for `v = 0`, but not for `v = 2`.
  Functions with a minimum or a maximum are none either, `u + v` has no saddle point, and the saddle
  points of `θ u + v²` jump.
-/

namespace Published2.SaddleFamily.Sanity

open Set Filter Topology Metric

section Function

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  {C : Set E} {D : Set F}

/-- Link. A function with real values is a saddle function when it is concave in the first and
convex in the second variable, in the sense of Mathlib. -/
theorem isSaddleFunctionOn_coe_iff {K : E → F → ℝ} :
    IsSaddleFunctionOn C D (fun u v => (K u v : EReal)) ↔ Convex ℝ C ∧ Convex ℝ D ∧
      (∀ v ∈ D, ConcaveOn ℝ C fun u => K u v) ∧ ∀ u ∈ C, ConvexOn ℝ D (K u) := by
  simp only [concaveOn_iff_convex_hypograph, convexOn_iff_convex_epigraph]
  exact ⟨fun h => ⟨h.convex_left, h.convex_right,
      fun v hv => by simpa using h.convex_hypograph v hv,
      fun u hu => by simpa using h.convex_epigraph u hu⟩,
    fun ⟨hC, hD, h, h'⟩ => ⟨hC, hD, fun v hv => by simpa using h v hv,
      fun u hu => by simpa using h' u hu⟩⟩

/-- Link. Strict saddle functions are saddle functions. -/
theorem isSaddleFunctionOn_of_isStrictSaddleOn {f : E × F → ℝ}
    (h : Published3.IsStrictSaddleOn f C D) :
    IsSaddleFunctionOn C D fun u v => (f (u, v) : EReal) :=
  isSaddleFunctionOn_coe_iff.2 ⟨h.convex_left, h.convex_right,
    fun v hv => (h.strictConcaveOn v hv).concaveOn, fun u hu => (h.strictConvexOn u hu).convexOn⟩

/-- Example. The Lagrangian of the problem to minimise a convex function `f` where the convex
function `g` is at most `0` is a saddle function. Its value is `-∞` for negative multipliers `u`. -/
theorem isSaddleFunctionOn_lagrangian {f g : F → ℝ} (hf : ConvexOn ℝ D f) (hg : ConvexOn ℝ D g) :
    IsSaddleFunctionOn univ D
      fun (u : ℝ) v => if 0 ≤ u then ((f v + u * g v : ℝ) : EReal) else ⊥ := by
  refine ⟨convex_univ, hf.1, fun v _ => ?_, fun u _ => ?_⟩
  · have h : ConcaveOn ℝ (Ici 0) fun u : ℝ => f v + u * g v :=
      (((LinearMap.mulRight ℝ (g v)).concaveOn (convex_Ici 0)).add_const (f v)).congr
        fun u _ => add_comm _ _
    convert h.convex_hypograph using 1
    ext ⟨u, r⟩
    by_cases hu : 0 ≤ u
    · simp only [hu, if_true, EReal.coe_le_coe_iff, mem_ofPred_eq, mem_univ, mem_Ici]
    · simp [hu]
  · by_cases hu : 0 ≤ u
    · simp only [if_pos hu, EReal.coe_le_coe_iff]
      exact (hf.add (hg.smul hu)).convex_epigraph
    · convert hf.1.prod (convex_univ (𝕜 := ℝ) (E := ℝ)) using 1
      ext
      simp [hu]

/-- Law. The negative of a saddle function, with the two variables exchanged, is a saddle
function. -/
theorem isSaddleFunctionOn_neg_swap {K : E → F → EReal} (h : IsSaddleFunctionOn C D K) :
    IsSaddleFunctionOn D C fun v u => -K u v := by
  refine ⟨h.convex_right, h.convex_left, fun u hu => ?_, fun v hv => ?_⟩
  · have := (h.convex_epigraph u hu).linear_preimage (LinearMap.prodMap .id (-.id))
    simpa [preimage_ofPred_eq, EReal.le_neg] using this
  · have := (h.convex_hypograph v hv).linear_preimage (LinearMap.prodMap .id (-.id))
    simpa [preimage_ofPred_eq, EReal.neg_le] using this

/-- Property. The saddle points of a saddle function form a convex set. -/
theorem convex_isSaddlePointOn {K : E → F → EReal} (h : IsSaddleFunctionOn C D K) :
    Convex ℝ {p : E × F | p ∈ C ×ˢ D ∧ IsSaddlePointOn D C (fun v u => K u v) p.2 p.1} := by
  rintro p ⟨hp, hp'⟩ q ⟨hq, hq'⟩ s t hs ht hst
  refine ⟨h.convex_left.prod h.convex_right hp hq hs ht hst, fun v hv u hu =>
    le_trans (b := K p.1 p.2) ?_ ?_⟩
  · refine EReal.le_of_forall_lt_iff_le.1 fun z hz => ?_
    have := h.convex_epigraph u hu (x := (p.2, z)) ⟨hp.2, (hp' _ hp.2 _ hu).trans hz.le⟩
      (y := (q.2, z)) ⟨hq.2, ((hq' _ hp.2 _ hu).trans (hp' _ hp.2 _ hq.1)).trans hz.le⟩ hs ht hst
    simpa [← add_smul, ← add_mul, hst] using this.2
  · refine EReal.ge_of_forall_gt_iff_ge.1 fun z hz => ?_
    have := h.convex_hypograph v hv (x := (p.1, z)) ⟨hp.1, hz.le.trans (hp' _ hv _ hp.1)⟩
      (y := (q.1, z)) ⟨hq.1, hz.le.trans ((hp' _ hq.2 _ hp.1).trans (hq' _ hv _ hp.1))⟩ hs ht hst
    simpa [← add_smul, ← add_mul, hst] using this.2

end Function

section Family

variable {Θ E F : Type*} [TopologicalSpace Θ]
  [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  {C : Set E} {D : Set F} {K : Θ → E → F → EReal} {c : Θ → E × F}

/-- Property. On its row the saddle point `(a, b)` is a maximum, and on its column a minimum. -/
theorem le_and_le (h : IsSaddleFamily C D K c) (θ : Θ) {u : E} (hu : u ∈ C) {v : F} (hv : v ∈ D) :
    K θ u (c θ).2 ≤ K θ (c θ).1 (c θ).2 ∧ K θ (c θ).1 (c θ).2 ≤ K θ (c θ).1 v :=
  ⟨h.isSaddlePointOn θ _ (h.mem θ).2 _ hu, h.isSaddlePointOn θ _ hv _ (h.mem θ).1⟩

/-- Property. The value at the saddle point is the minimax value. -/
theorem minimax (h : IsSaddleFamily C D K c) (θ : Θ) :
    ⨅ v ∈ D, ⨆ u ∈ C, K θ u v = K θ (c θ).1 (c θ).2 ∧
      ⨆ u ∈ C, ⨅ v ∈ D, K θ u v = K θ (c θ).1 (c θ).2 :=
  isSaddlePointOn_value (h.mem θ).2 (h.mem θ).1 (h.isSaddlePointOn θ)

/-- Property. The value at the saddle point depends continuously on the parameter. -/
theorem continuous_value (h : IsSaddleFamily C D K c) :
    Continuous fun θ => K θ (c θ).1 (c θ).2 :=
  h.continuousOn.comp_continuous (continuous_id.prodMk h.continuous) fun θ => ⟨mem_univ θ, h.mem θ⟩

end Family

section FiniteDimensional

/-- Real-valued functions that are convex in `v` on an open convex set of a finite-dimensional
space, and continuous in a parameter for every `v`, are jointly continuous. -/
theorem continuousOn_of_convexOn {X V : Type*} [TopologicalSpace X] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {S : Set X} {D : Set V} (hD : IsOpen D)
    {f : X → V → ℝ} (hf : ∀ x ∈ S, ConvexOn ℝ D (f x))
    (hc : ∀ v ∈ D, ContinuousOn (fun x => f x v) S) :
    ContinuousOn (fun p : X × V => f p.1 p.2) (S ×ˢ D) := by
  rintro ⟨x₀, v₀⟩ ⟨hx₀, hv₀⟩
  obtain ⟨b, hb, hbD⟩ := exists_mem_interior_convexHull_affineBasis (hD.mem_nhds hv₀)
  obtain ⟨r, hr, hrb⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hb)
  have hbd : range b ⊆ D := (subset_convexHull ℝ _).trans hbD
  obtain ⟨M, hM⟩ := (finite_range fun i => f x₀ (b i)).bddAbove
  let T : Set X := {x | x ∈ S ∧ (∀ i, f x (b i) < M + 1) ∧ f x₀ v₀ - 1 < f x v₀}
  have hT : T ∈ 𝓝[S] x₀ := by
    refine eventually_mem_nhdsWithin.and ((eventually_all.2 fun i => ?_).and ?_)
    · exact (hc _ (hbd (mem_range_self i)) x₀ hx₀).eventually_lt_const
        ((hM (mem_range_self i)).trans_lt (lt_add_one M))
    · exact (hc _ hv₀ x₀ hx₀).eventually_const_lt (sub_one_lt _)
  have hle : ∀ x ∈ T, ∀ v ∈ ball v₀ r, f x v ≤ M + 1 := fun x hx v hv => by
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := (hf x hx.1).exists_ge_of_mem_convexHull hbd (hrb hv)
    exact hi.trans (hx.2.1 i).le
  have habs : ∀ x ∈ T, ∀ v, dist v v₀ < r → |f x v| ≤ |M + 1| + 2 * |f x₀ v₀ - 1| :=
      fun x hx v hv => by
    have hv' : (2 : ℝ) • v₀ - v ∈ ball v₀ r := by
      rw [mem_ball, dist_eq_norm, show (2 : ℝ) • v₀ - v - v₀ = -(v - v₀) by module, norm_neg,
        ← dist_eq_norm]
      exact hv
    have h := (hf x hx.1).2 (hbD (hrb hv)) (hbD (hrb hv')) one_half_pos.le one_half_pos.le
      (by norm_num)
    rw [show (1 / 2 : ℝ) • v + (1 / 2 : ℝ) • ((2 : ℝ) • v₀ - v) = v₀ by module] at h
    simp only [smul_eq_mul] at h
    have h₁ := hle x hx v hv
    have h₂ := hle x hx _ hv'
    have h₃ := hx.2.2
    have h₄ := le_abs_self (M + 1)
    have h₅ := neg_abs_le (f x₀ v₀ - 1)
    have h₆ := abs_nonneg (f x₀ v₀ - 1)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hL (x) (hx : x ∈ T) := ((hf x hx.1).subset (hrb.trans hbD)
    (convex_ball v₀ r)).lipschitzOnWith_of_abs_le (half_pos hr) (habs x hx)
  refine (continuousOn_prod_of_continuousOn_lipschitzOnWith' (fun p : X × V => f p.1 p.2) _ hL
    fun v hv => (hc v (hbD (hrb (ball_subset_ball (by linarith) hv)))).mono fun x hx => hx.1)
    (x₀, v₀) ⟨mem_of_mem_nhdsWithin hx₀ hT, mem_ball_self (by linarith)⟩
    |>.mono_of_mem_nhdsWithin ?_
  rw [nhdsWithin_prod_eq]
  exact prod_mem_prod hT (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (by linarith)))

variable {Θ V W : Type*} [TopologicalSpace Θ] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {C : Set V} {D : Set W}

/-- Property. On open convex sets of finite-dimensional spaces, real-valued saddle functions that
depend continuously on the parameter are jointly continuous. -/
theorem continuousOn_of_isOpen (hC : IsOpen C) (hD : IsOpen D) {K : Θ → V → W → ℝ}
    (hK : ∀ θ, IsSaddleFunctionOn C D fun u v => (K θ u v : EReal))
    (hc : ∀ u ∈ C, ∀ v ∈ D, Continuous fun θ => K θ u v) :
    ContinuousOn (fun p : Θ × V × W => (K p.1 p.2.1 p.2.2 : EReal)) (univ ×ˢ C ×ˢ D) := by
  simp only [isSaddleFunctionOn_coe_iff] at hK
  have h₁ (u) (hu : u ∈ C) : ContinuousOn (fun p : Θ × W => K p.1 u p.2) (univ ×ˢ D) :=
    continuousOn_of_convexOn hD (fun θ _ => (hK θ).2.2.2 u hu)
      fun v hv => (hc u hu v hv).continuousOn
  have h₂ := continuousOn_of_convexOn (S := univ ×ˢ D) (f := fun (p : Θ × W) u => -K p.1 u p.2) hC
    (fun p hp => ((hK p.1).2.2.1 _ hp.2).neg) fun u hu => (h₁ u hu).neg
  have h₃ : ContinuousOn (fun p : Θ × V × W => K p.1 p.2.1 p.2.2) (univ ×ˢ C ×ˢ D) :=
    (h₂.comp (f := fun p : Θ × V × W => ((p.1, p.2.2), p.2.1)) (s := univ ×ˢ C ×ˢ D)
      (by fun_prop) fun p hp => ⟨⟨hp.1, hp.2.2⟩, hp.2.1⟩).neg.congr fun p _ => (neg_neg _).symm
  exact continuous_coe_real_ereal.comp_continuousOn h₃

/-- Link. On open convex sets of finite-dimensional spaces, a constant family of real-valued
functions is a saddle function together with a saddle point. -/
theorem isSaddleFamily_const_iff [Nonempty Θ] (hC : IsOpen C) (hD : IsOpen D) {K : V → W → ℝ}
    {p : V × W} :
    IsSaddleFamily C D (fun (_ : Θ) u v => (K u v : EReal)) (fun _ => p) ↔
      IsSaddleFunctionOn C D (fun u v => (K u v : EReal)) ∧ p ∈ C ×ˢ D ∧
        ∀ u ∈ C, ∀ v ∈ D, K u p.2 ≤ K p.1 p.2 ∧ K p.1 p.2 ≤ K p.1 v := by
  obtain ⟨θ⟩ := ‹Nonempty Θ›
  refine ⟨fun h => ⟨h.isSaddleFunctionOn θ, h.mem θ, fun u hu v hv => ?_⟩, fun ⟨h, hp, hs⟩ =>
    ⟨fun _ => h, continuousOn_of_isOpen hC hD (fun _ => h) fun _ _ _ _ => continuous_const,
      fun _ => hp, fun _ v hv u hu => ?_, continuous_const⟩⟩
  · simpa using le_and_le h θ hu hv
  · exact EReal.coe_le_coe_iff.2 ((hs u hu v hv).1.trans (hs u hu v hv).2)

end FiniteDimensional

section Examples

variable {Θ : Type*} [TopologicalSpace Θ]

/-- The square of the distance from a point is a convex function. -/
theorem convexOn_norm_sub_sq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (a : V) :
    ConvexOn ℝ univ fun u : V => ‖u - a‖ ^ 2 := by
  simp only [← dist_eq_norm]
  exact (convexOn_dist a convex_univ).pow (fun _ _ => dist_nonneg) 2

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {a : Θ → V} {b : Θ → W}

/-- Example. The functions `‖v - b‖² - ‖u - a‖²` are a continuous family with the moving saddle
point `(a, b)`. -/
theorem isSaddleFamily_norm (ha : Continuous a) (hb : Continuous b) :
    IsSaddleFamily univ univ (fun θ u v => ((‖v - b θ‖ ^ 2 - ‖u - a θ‖ ^ 2 : ℝ) : EReal))
      fun θ => (a θ, b θ) := by
  refine ⟨fun θ => isSaddleFunctionOn_coe_iff.2 ⟨convex_univ, convex_univ, fun v _ => ?_,
    fun u _ => ?_⟩, (continuous_coe_real_ereal.comp (by fun_prop)).continuousOn,
    fun _ => ⟨trivial, trivial⟩, fun θ v _ u _ => ?_, ha.prodMk hb⟩
  · exact ((convexOn_norm_sub_sq (a θ)).neg.add_const (‖v - b θ‖ ^ 2)).congr fun u _ =>
      (sub_eq_neg_add _ _).symm
  · exact ((convexOn_norm_sub_sq (b θ)).add_const (-‖u - a θ‖ ^ 2)).congr fun v _ =>
      (sub_eq_add_neg _ _).symm
  · have := sq_nonneg ‖v - b θ‖
    have := sq_nonneg ‖u - a θ‖
    simp only [sub_self, norm_zero, EReal.coe_le_coe_iff]
    linarith

/-- Example. For a continuous bilinear form `B` the functions `B(u - a, v - b)` are a continuous
family with the moving saddle point `(a, b)`, although they are affine in each variable. -/
theorem isSaddleFamily_bilinear (B : V →L[ℝ] W →L[ℝ] ℝ) (ha : Continuous a) (hb : Continuous b) :
    IsSaddleFamily univ univ (fun θ u v => ((B (u - a θ) (v - b θ) : ℝ) : EReal))
      fun θ => (a θ, b θ) := by
  refine ⟨fun θ => isSaddleFunctionOn_coe_iff.2 ⟨convex_univ, convex_univ, fun v _ => ?_,
    fun u _ => ?_⟩, ?_, fun _ => ⟨trivial, trivial⟩, fun θ v _ u _ => by simp, ha.prodMk hb⟩
  · refine (((B.flip (v - b θ)).toLinearMap.concaveOn convex_univ).add_const
      (-B (a θ) (v - b θ))).congr fun u _ => ?_
    simp [sub_eq_add_neg]
  · refine (((B (u - a θ)).toLinearMap.convexOn convex_univ).add_const
      (-B (u - a θ) (b θ))).congr fun v _ => ?_
    exact ((sub_eq_add_neg _ _).symm.trans ((B (u - a θ)).map_sub v (b θ)).symm)
  · have : Continuous fun p : Θ × V × W => (p.2.1 - a p.1, p.2.2 - b p.1) := by fun_prop
    exact (continuous_coe_real_ereal.comp (B.continuous₂.comp this)).continuousOn

/-- Non-example. The function `v² (1 + u²) - u²` is convex in `v`, it has the saddle point `(0, 0)`,
and on the row `v = 0` through that point it is concave in `u`. But it is not concave on the row
`v = 2`. -/
theorem not_isSaddleFamily_of_row :
    ¬ IsSaddleFamily univ univ
      (fun (_ : Unit) (u v : ℝ) => ((v ^ 2 * (1 + u ^ 2) - u ^ 2 : ℝ) : EReal)) fun _ => (0, 0) :=
  fun h => by
    have := ((isSaddleFunctionOn_coe_iff.1 (h.isSaddleFunctionOn ())).2.2.1 2 trivial).2
      (mem_univ (-1)) (mem_univ 1) one_half_pos.le one_half_pos.le (by norm_num)
    norm_num at this

/-- Non-example. Functions with a minimum or a maximum, `u² + v²` and its negative. -/
theorem not_isSaddleFunctionOn_add :
    ¬ IsSaddleFunctionOn univ univ (fun u v : ℝ => ((u ^ 2 + v ^ 2 : ℝ) : EReal)) ∧
      ¬ IsSaddleFunctionOn univ univ fun u v : ℝ => ((-(u ^ 2 + v ^ 2) : ℝ) : EReal) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := ((isSaddleFunctionOn_coe_iff.1 h).2.2.1 0 trivial).2 (mem_univ (-1)) (mem_univ 1)
      one_half_pos.le one_half_pos.le (by norm_num)
    norm_num at this
  · have := ((isSaddleFunctionOn_coe_iff.1 h).2.2.2 0 trivial).2 (mem_univ (-1)) (mem_univ 1)
      one_half_pos.le one_half_pos.le (by norm_num)
    norm_num at this

/-- Non-example. The function `u + v` is a saddle function without a saddle point. -/
theorem not_isSaddleFamily_add :
    IsSaddleFunctionOn univ univ (fun u v : ℝ => ((u + v : ℝ) : EReal)) ∧
      ¬ ∃ c : Unit → ℝ × ℝ, IsSaddleFamily univ univ (fun _ u v => ((u + v : ℝ) : EReal)) c := by
  refine ⟨isSaddleFunctionOn_coe_iff.2 ⟨convex_univ, convex_univ,
    fun v _ => (concaveOn_id convex_univ).add_const v, fun u _ =>
      ((convexOn_id convex_univ).add_const u).congr fun v _ => add_comm _ _⟩, fun ⟨c, h⟩ => ?_⟩
  have := (le_and_le h () (mem_univ ((c ()).1 + 1)) (mem_univ 0)).1
  rw [EReal.coe_le_coe_iff] at this
  linarith

/-- Non-example. For `-1 ≤ u ≤ 1` the saddle points of the functions `θ u + v²` do not depend
continuously on `θ`: they jump from `(-1, 0)` to `(1, 0)` at `θ = 0`. -/
theorem not_isSaddleFamily_of_jump :
    ¬ ∃ c : ℝ → ℝ × ℝ, IsSaddleFamily (Icc (-1) 1) univ
      (fun θ u v => ((θ * u + v ^ 2 : ℝ) : EReal)) c := by
  rintro ⟨c, h⟩
  have hpos (θ : ℝ) (hθ : 0 < θ) : (c θ).1 = 1 := by
    have := (le_and_le h θ (u := 1) (by simp) (mem_univ 0)).1
    rw [EReal.coe_le_coe_iff] at this
    exact le_antisymm (h.mem θ).1.2 (le_of_mul_le_mul_left (by linarith) hθ)
  have hneg (θ : ℝ) (hθ : θ < 0) : (c θ).1 = -1 := by
    have := (le_and_le h θ (u := -1) (by simp) (mem_univ 0)).1
    rw [EReal.coe_le_coe_iff] at this
    exact le_antisymm (by_contra fun hlt => by nlinarith) (h.mem θ).1.1
  have hc := continuous_fst.comp h.continuous
  have h₁ : (c 0).1 = 1 := tendsto_nhds_unique ((hc.tendsto 0).mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall (s := Ioi 0) fun θ hθ =>
      (hpos θ hθ).symm))
  have h₂ : (c 0).1 = -1 := tendsto_nhds_unique ((hc.tendsto 0).mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall (s := Iio 0) fun θ hθ =>
      (hneg θ hθ).symm))
  norm_num [h₁] at h₂

end Examples

end Published2.SaddleFamily.Sanity
