/-
Tests for sets that no orbit of a flow connects.
-/
import Canon.Published2.Dynamics.Connection
import Canon.Published2.Dynamics.GradientLike.Sanity
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Tests for flows without connections between two sets

The condition is one on the invariant manifolds of single points. It holds from lower to higher rest
points when a function decreases along the flow. The flow on a sphere from one pole to the other
connects the poles in one direction only.
-/

namespace Published2.Dynamics.ConnectionSanity

open Filter Set Topology Metric GradientLikeSanity

variable {X : Type*} [TopologicalSpace X] {φ : Flow ℝ X} {K L : Set X}

/-- Property. There is no connection exactly if the unstable manifold of each point of `K` misses
the stable manifold of each point of `L`. -/
theorem hasNoConnection_iff : HasNoConnection φ K L ↔
    ∀ p ∈ K, ∀ q ∈ L, unstableSet φ {p} ∩ stableSet φ {q} = ∅ := by
  refine ⟨fun h p hp q hq => ?_, fun h => disjoint_left.2 ?_⟩
  · refine disjoint_iff_inter_eq_empty.1 (h.mono ?_ ?_)
    · rintro x ⟨_, rfl, hx⟩
      exact ⟨_, hp, hx⟩
    · rintro x ⟨_, rfl, hx⟩
      exact ⟨_, hq, hx⟩
  · rintro x ⟨p, hp, hxp⟩ ⟨q, hq, hxq⟩
    exact (h p hp q hq).subset ⟨⟨p, rfl, hxp⟩, ⟨q, rfl, hxq⟩⟩

/-- Property. For the reversed flow connections run in the opposite direction. -/
theorem hasNoConnection_reverse : HasNoConnection φ.reverse L K ↔ HasNoConnection φ K L := by
  have h : unstableSet φ.reverse L = stableSet φ L := by
    rw [← stableSet_reverse]
    exact congrArg (stableSet · L) (Flow.ext fun t x => congrArg (φ · x) (neg_neg t))
  rw [HasNoConnection, stableSet_reverse, h, disjoint_comm, HasNoConnection]

/-- Property. A rest point is connected with itself, so it cannot lie in both sets. -/
theorem disjoint_restPoints (h : HasNoConnection φ K L) : K ∩ L ∩ restPoints φ = ∅ := by
  refine eq_empty_of_forall_notMem fun p hp => ?_
  have hp' : p ∉ stableSet φ L :=
    disjoint_left.1 h ⟨p, hp.1.1, by simp only [hp.2 _, tendsto_const_nhds]⟩
  exact hp' ⟨p, hp.1.2, by simp only [hp.2 _, tendsto_const_nhds]⟩

/-- Property. If a function decreases along the orbits and its values on `K` are at most those on
`L`, then no orbit that is not constant leads from `K` to `L`. -/
theorem of_le {f : X → ℝ} (hf : IsStrictLyapunov φ f) (h : ∀ p ∈ K, ∀ q ∈ L, f p ≤ f q)
    (hKL : Disjoint K L) [T2Space X] : HasNoConnection φ K L := by
  refine disjoint_left.2 ?_
  rintro x ⟨p, hp, hxp⟩ ⟨q, hq, hxq⟩
  by_cases hx : x ∈ restPoints φ
  · simp only [hx _, tendsto_const_nhds_iff] at hxp hxq
    exact disjoint_left.1 hKL hp (hxp ▸ hxq ▸ hq)
  · have ha := hf.strictAnti x hx
    have h1 : f (φ 0 x) ≤ f p :=
      ha.antitone.ge_of_tendsto ((hf.continuous.tendsto p).comp hxp) 0
    have h2 : f q ≤ f (φ 1 x) := ha.antitone.le_of_tendsto ((hf.continuous.tendsto q).comp hxq) 1
    linarith [h p hp q hq, ha zero_lt_one]

/-- The unstable set of the pole `-v` of the flow from there to `v` is the sphere without `v`. -/
theorem unstableSet_northSouth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : sphere (0 : E) 1) : unstableSet (northSouth v) {-v} = {v}ᶜ := by
  have hr : (northSouth v).reverse = northSouth (-v) := by
    refine Flow.ext fun t y => Subtype.ext ?_
    show (_ : ℝ)⁻¹ • ((y : E) + _ • (v : E)) = (_ : ℝ)⁻¹ • ((y : E) + _ • (-v : E))
    simp only [Real.cosh_neg, Real.sinh_neg, coe_neg_sphere, inner_neg_left]
    congr 2
    · ring
    · module
  rw [← stableSet_reverse, hr, stableSet_northSouth, neg_neg]

/-- Example. The flow on the circle from `-1` to `1` does not lead back. -/
theorem hasNoConnection_circle : HasNoConnection (northSouth (1 : sphere (0 : ℂ) 1)) {1} {-1} := by
  refine of_le (isStrictLyapunov_northSouth _) ?_ ?_
  · rintro _ rfl _ rfl
    rw [(height_eq_neg_one_iff _).2 rfl, (height_eq_one_iff _).2 rfl]
    norm_num
  · simp [Subtype.ext_iff, eq_neg_iff_add_eq_zero]

/-- Non-example. The flow on the circle from `-1` to `1` connects these points in this direction. -/
theorem not_hasNoConnection_circle :
    ¬HasNoConnection (northSouth (1 : sphere (0 : ℂ) 1)) {-1} {1} := by
  rw [HasNoConnection, unstableSet_northSouth, stableSet_northSouth, not_disjoint_iff]
  exact ⟨⟨Complex.I, by simp⟩, by simp [Subtype.ext_iff, Complex.ext_iff],
    by simp [Subtype.ext_iff, Complex.ext_iff]⟩

/-- Example and non-example. The translations of the extended real line lead from `-∞` to `∞` and
not back. -/
theorem exists_translation : ∃ φ : Flow ℝ EReal, (∀ t x, φ t x = x + t) ∧
    ¬HasNoConnection φ {⊥} {⊤} ∧ HasNoConnection φ {⊤} {⊥} := by
  refine ⟨⟨fun t x => x + t, continuous_iff_continuousAt.2 fun p => ?_, fun s t x => ?_,
    fun x => by simp⟩, fun _ _ => rfl, not_disjoint_iff.2 ⟨0, ⟨⊥, rfl, ?_⟩, ⊤, rfl, ?_⟩,
    disjoint_left.2 ?_⟩
  · exact (EReal.continuousAt_add (p := (p.2, (p.1 : EReal))) (.inr (EReal.coe_ne_bot _))
      (.inr (EReal.coe_ne_top _))).comp (f := fun p : ℝ × EReal => (p.2, (p.1 : EReal)))
      (continuous_snd.prodMk (continuous_coe_real_ereal.comp continuous_fst)).continuousAt
  · rw [EReal.coe_add, add_comm (s : EReal), ← add_assoc]
  · exact EReal.tendsto_coe_atBot.congr fun t => (zero_add _).symm
  · exact EReal.tendsto_coe_atTop.congr fun t => (zero_add _).symm
  · rintro x ⟨_, rfl, hx⟩ ⟨_, rfl, hx'⟩
    have hm : Monotone fun t : ℝ => x + t := fun s t h => add_le_add_right (EReal.coe_le_coe h) x
    exact bot_lt_top.not_ge ((hm.le_of_tendsto hx 0).trans (hm.ge_of_tendsto hx' 0))

end Published2.Dynamics.ConnectionSanity
