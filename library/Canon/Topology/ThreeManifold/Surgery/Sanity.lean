import Canon.Topology.ThreeManifold.Surgery
import Canon.Lemmas.Topology.OnePointHalfSpace
import Canon.Lemmas.Topology.ThreeManifold.TraceHausdorff
import Canon.Lemmas.Topology.ThreeManifold.TraceSphere
import Canon.Topology.ThreeManifold.ReshetikhinTuraev.Basic.Sanity

/-!
# Tests for the trace of surgery on a framed link

The inner tubes of a framed link in `ℝ³`, the pieces of the trace, the gluing of the 2-handles
onto the inner tubes, the trace as a space and the map of `ℝ³` into it are tested for every framed
link; the unknot `FramedLink.unknot` is the example.

For the empty link the trace is the 4-ball (`nonempty_homeomorph_closedBall_of_isEmpty`); for
every framed link it is compact, Hausdorff and connected (`connectedSpace_trace`); as soon as the
link has a component it is not contractible, so it is no longer a ball
(`not_contractibleSpace_trace`, `unknot_trace_not_homeomorph_closedBall`).

The gluing carries the framing: for the round unknots of framings `1` and `-1` and for a flat
unknot of framing `0`, the circle `S¹ × {(1, ½)}` of the attaching region is glued onto a knot
whose linking number with the core is that framing
(`liftedUnknot_trace_framing`, `negativeUnknot_trace_framing`, `hopfPair_trace_framing`).
-/

noncomputable section

namespace FramedLink.TraceSanity

open Set unitInterval

variable (L : FramedLink (ℝ × ℝ × ℝ))

/-! ### The inner tubes -/

/-- The inner tube of a component is the middle part `[¼, ¾]²` of its tube. -/
theorem range_tubularNbhd (k : L.ι) :
    range (L.tubularNbhd.toFun k) =
      L.toFun k ''
        {x | (x.2.1 : ℝ) ∈ Icc (1 / 4) (3 / 4) ∧ (x.2.2 : ℝ) ∈ Icc (1 / 4) (3 / 4)} := by
  have hb : ∀ s : I, (band s : ℝ) ∈ Icc (1 / 4 : ℝ) (3 / 4) := fun s => by
    have h1 := s.2.1
    have h2 := s.2.2
    constructor <;> simp only [band] <;> linarith
  ext p
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨(x.1, band x.2.1, band x.2.2), ⟨hb _, hb _⟩, rfl⟩
  · rintro ⟨⟨ζ, s, u⟩, ⟨h1, h2⟩, rfl⟩
    simp only at h1 h2
    refine ⟨(ζ, ⟨2 * (s : ℝ) - 1 / 2, by linarith [h1.1], by linarith [h1.2]⟩,
      ⟨2 * (u : ℝ) - 1 / 2, by linarith [h2.1], by linarith [h2.2]⟩), ?_⟩
    have e1 : band ⟨2 * (s : ℝ) - 1 / 2, by linarith [h1.1], by linarith [h1.2]⟩ = s :=
      Subtype.ext (by simp only [band]; ring)
    have e2 : band ⟨2 * (u : ℝ) - 1 / 2, by linarith [h2.1], by linarith [h2.2]⟩ = u :=
      Subtype.ext (by simp only [band]; ring)
    change L.toFun k (ζ, band _, band _) = _
    rw [e1, e2]

/-- The inner tube of a component has the same core as its tube. -/
theorem tubularNbhd_core (k : L.ι) (ζ : Circle) :
    L.tubularNbhd.toFun k (ζ, ⟨1 / 2, by norm_num, by norm_num⟩,
        ⟨1 / 2, by norm_num, by norm_num⟩) =
      L.toFun k (ζ, ⟨1 / 2, by norm_num, by norm_num⟩, ⟨1 / 2, by norm_num, by norm_num⟩) := by
  have e : band ⟨1 / 2, by norm_num, by norm_num⟩ = ⟨1 / 2, by norm_num, by norm_num⟩ :=
    Subtype.ext (by simp only [band]; norm_num)
  change L.toFun k (ζ, band _, band _) = _
  rw [e]

/-- The inner tubes lie inside the open tubes: no point of an inner tube is in the exterior of the
link. -/
theorem tubularNbhd_notMem_exterior (k : L.ι) (x : Circle × I × I) :
    L.tubularNbhd.toFun k x ∉ L.exterior := fun h => by
  refine h (mem_iUnion.2 ⟨k, (x.1, band x.2.1, band x.2.2), ⟨⟨?_, ?_⟩, ?_, ?_⟩, rfl⟩)
  all_goals
    simp only [band]
    first | linarith [x.2.1.2.1, x.2.1.2.2] | linarith [x.2.2.2.1, x.2.2.2.2]

/-- The frontier of a tube is outside the inner tube: the inner tube is properly smaller. -/
theorem toFun_zero_notMem_range_tubularNbhd (k : L.ι) (ζ : Circle) (u : I) :
    L.toFun k (ζ, 0, u) ∉ range (L.tubularNbhd.toFun k) := by
  rintro ⟨x, hx⟩
  have e := L.injective (a₁ := (k, (x.1, band x.2.1, band x.2.2))) (a₂ := (k, (ζ, 0, u))) hx
  have e2 := congrArg (fun p : L.ι × Circle × I × I => (p.2.2.1 : ℝ)) e
  simp only [band, Icc.coe_zero] at e2
  linarith [x.2.1.2.1]

/-- The middle annulus of the inner tube of a component is the ribbon of that component. -/
theorem tubularNbhd_half_mem_ribbon (k : L.ι) (θ : Circle) (s : I) :
    L.tubularNbhd.toFun k (θ, s, ⟨1 / 2, by norm_num, by norm_num⟩) ∈ L.ribbon := by
  have e : band ⟨1 / 2, by norm_num, by norm_num⟩ = ⟨1 / 2, by norm_num, by norm_num⟩ :=
    Subtype.ext (by simp only [band]; norm_num)
  refine ⟨k, θ, s, ?_⟩
  change _ = L.toFun k (θ, band s, band _)
  rw [e]

/-- A point of an inner tube lies in no open inner tube exactly when it is on the frontier torus:
the point `(ζ, q)` of the `k`-th inner tube is in the exterior of the inner tubes exactly when `q`
is on the boundary of the square. -/
theorem tubularNbhd_mem_exterior_iff (k : L.ι) (ζ : Circle) (q : I × I) :
    L.tubularNbhd.toFun k (ζ, q) ∈ L.tubularNbhd.exterior ↔
      q.1 = 0 ∨ q.1 = 1 ∨ q.2 = 0 ∨ q.2 = 1 := by
  constructor
  · intro h
    by_contra hq
    simp only [not_or] at hq
    obtain ⟨h1, h2, h3, h4⟩ := hq
    exact h (mem_iUnion.2 ⟨k, (ζ, q), ⟨⟨unitInterval.pos_iff_ne_zero.2 h1,
      unitInterval.lt_one_iff_ne_one.2 h2⟩, unitInterval.pos_iff_ne_zero.2 h3,
      unitInterval.lt_one_iff_ne_one.2 h4⟩, rfl⟩)
  · intro hq hmem
    obtain ⟨k', z, hz, hzx⟩ := mem_iUnion.1 hmem
    have e := L.tubularNbhd.injective (a₁ := (k', z)) (a₂ := (k, (ζ, q))) hzx
    obtain rfl : z = (ζ, q) := (Prod.mk.inj e).2
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
    rcases hq with h | h | h | h
    · rw [h] at h1
      exact lt_irrefl _ h1
    · rw [h] at h2
      exact lt_irrefl _ h2
    · rw [h] at h3
      exact lt_irrefl _ h3
    · rw [h] at h4
      exact lt_irrefl _ h4

/-! ### The gluing of the handles -/

/-- The point `(ζ, q)` of the attaching region `∂D² × D²` of the `k`-th handle is glued to the
point `(ζ, q)` of the inner tube of the `k`-th component, at the level `0` of the collar of the
3-sphere. -/
theorem traceGlue_inr_inl (k : L.ι) (ζ : Circle) (q : I × I) :
    L.TraceGlue (.inr ⟨k, ⟨ζ, mem_closedBall_zero_iff.2 (Circle.norm_coe ζ).le⟩, q⟩)
      (.inl (L.tubularNbhd.toFun k (ζ, q), ⟨0, self_mem_Iic⟩)) :=
  ⟨k, ζ, q, rfl, rfl⟩

/-- A point `(w, q)` of the `k`-th handle is glued to a point `p` of the collar exactly when `w`
is on the unit circle, `p` is at the level `0` and is the point `(w, q)` of the inner tube. -/
theorem traceGlue_inr_inl_iff (k : L.ι) (w : Metric.closedBall (0 : ℂ) 1) (q : I × I)
    (p : (ℝ × ℝ × ℝ) × Iic (0 : ℝ)) :
    L.TraceGlue (.inr ⟨k, w, q⟩) (.inl p) ↔
      (p.2 : ℝ) = 0 ∧ ∃ ζ : Circle, (ζ : ℂ) = w ∧ L.tubularNbhd.toFun k (ζ, q) = p.1 := by
  constructor
  · rintro ⟨k', ζ, q', ha, hb⟩
    obtain ⟨rfl, ha'⟩ := Sigma.mk.inj (Sum.inr.inj ha)
    have ha3 := eq_of_heq ha'
    have hw : w = ⟨ζ, mem_closedBall_zero_iff.2 (Circle.norm_coe ζ).le⟩ := (Prod.mk.inj ha3).1
    have hq : q = q' := (Prod.mk.inj ha3).2
    have hp := Sum.inl.inj hb
    rw [hp, hw, hq]
    exact ⟨rfl, ζ, rfl, rfl⟩
  · rintro ⟨h0, ζ, hw, hp⟩
    have hw' : w = ⟨ζ, mem_closedBall_zero_iff.2 (Circle.norm_coe ζ).le⟩ := Subtype.ext hw.symm
    have hp' : p = (L.tubularNbhd.toFun k (ζ, q), ⟨0, self_mem_Iic⟩) :=
      Prod.ext hp.symm (Subtype.ext h0)
    rw [hw', hp']
    exact traceGlue_inr_inl L k ζ q

/-- The inside of the attaching discs is glued to nothing: only the points `(w, q)` of a handle
with `‖w‖ = 1` are glued. -/
theorem not_traceGlue_of_norm_lt (k : L.ι) (w : Metric.closedBall (0 : ℂ) 1) (q : I × I)
    (hw : ‖(w : ℂ)‖ < 1) (b : L.TracePieces) : ¬ L.TraceGlue (.inr ⟨k, w, q⟩) b := by
  rintro ⟨k', ζ, q', ha, -⟩
  obtain ⟨rfl, ha'⟩ := Sigma.mk.inj (Sum.inr.inj ha)
  have hw' : w = ⟨ζ, mem_closedBall_zero_iff.2 (Circle.norm_coe ζ).le⟩ :=
    (Prod.mk.inj (eq_of_heq ha')).1
  rw [hw'] at hw
  simp only [Circle.norm_coe, lt_self_iff_false] at hw

/-- Nothing is glued to a point of the collar below the level `0`: the handles are attached along
the boundary 3-sphere of the ball only. -/
theorem not_traceGlue_of_neg (a : L.TracePieces) (p : (ℝ × ℝ × ℝ) × Iic (0 : ℝ))
    (hp : (p.2 : ℝ) < 0) : ¬ L.TraceGlue a (.inl p) := by
  rintro ⟨k, ζ, q, -, hb⟩
  rw [Sum.inl.inj hb] at hp
  exact lt_irrefl _ hp

/-- The gluing goes from the handles to the collar: a point of the collar is glued to nothing, and
nothing is glued to a point of a handle. -/
theorem not_traceGlue_inl (p : (ℝ × ℝ × ℝ) × Iic (0 : ℝ)) (b : L.TracePieces) :
    ¬ L.TraceGlue (.inl p) b := by
  rintro ⟨k, ζ, q, ha, -⟩
  cases ha

/-- Nothing is glued to a point of a handle. -/
theorem not_traceGlue_inr_right (a : L.TracePieces)
    (y : Σ _ : L.ι, Metric.closedBall (0 : ℂ) 1 × I × I) : ¬ L.TraceGlue a (.inr y) := by
  rintro ⟨k, ζ, q, -, hb⟩
  cases hb

/-- The attaching map is injective: two points of the handles glued to one point of the collar
are equal. -/
theorem traceGlue_left_unique {a a' b : L.TracePieces} (h : L.TraceGlue a b)
    (h' : L.TraceGlue a' b) : a = a' := by
  obtain ⟨k, ζ, q, rfl, rfl⟩ := h
  obtain ⟨k', ζ', q', rfl, hb⟩ := h'
  have e := L.tubularNbhd.injective (a₁ := (k, (ζ, q))) (a₂ := (k', (ζ', q')))
    (congrArg Prod.fst (Sum.inl.inj hb))
  obtain ⟨rfl, e2⟩ := Prod.mk.inj e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e2
  rfl

/-- Each point of the attaching region `∂D² × D²` of a handle is glued to exactly one point: the
attaching map of the handle is a map. -/
theorem existsUnique_traceGlue (k : L.ι) (ζ : Circle) (q : I × I) :
    ∃! b : L.TracePieces,
      L.TraceGlue (.inr ⟨k, ⟨ζ, mem_closedBall_zero_iff.2 (Circle.norm_coe ζ).le⟩, q⟩) b := by
  refine ⟨_, traceGlue_inr_inl L k ζ q, ?_⟩
  rintro b ⟨k', ζ', q', ha, rfl⟩
  obtain ⟨rfl, ha'⟩ := Sigma.mk.inj (Sum.inr.inj ha)
  obtain ⟨hζ, rfl⟩ := Prod.mk.inj (eq_of_heq ha')
  obtain rfl : ζ = ζ' :=
    Circle.ext (congrArg (fun z : Metric.closedBall (0 : ℂ) 1 => (z : ℂ)) hζ)
  rfl

/-! ### The pieces -/

/-- The first piece is the whole closed half-space `ℝ³ × (-∞, 0]`, the 4-ball less a point of its
boundary, not a collar of finite height: it has a point over every point of `ℝ³` at every level
`t ≤ 0`. -/
theorem exists_inl_level (x : ℝ × ℝ × ℝ) {t : ℝ} (ht : t ≤ 0) :
    ∃ a : L.TracePieces, ∃ p, a = Sum.inl p ∧ p.1 = x ∧ (p.2 : ℝ) = t :=
  ⟨_, (x, ⟨t, ht⟩), rfl, rfl, rfl⟩

/-- Each handle is a full `D² × D²`: the `k`-th handle contains the centre `(0, q)` of its disc
`D² × {q}`, for every `q`. -/
theorem exists_inr_center (k : L.ι) (q : I × I) :
    ∃ a : L.TracePieces, ∃ y, a = Sum.inr y ∧ y.1 = k ∧ (y.2.1 : ℂ) = 0 ∧ y.2.2 = q :=
  ⟨_, ⟨k, ⟨0, by simp⟩, q⟩, rfl, rfl, rfl, rfl⟩

/-- Every piece is attached: a point of the pieces is joined, inside the pieces, either to a
point of the half-space or to a point that is glued to the half-space. -/
theorem exists_joined_attached (a : L.TracePieces) :
    ∃ a' : L.TracePieces, Joined a a' ∧
      ((∃ p, a' = Sum.inl p) ∨ ∃ b, L.TraceGlue a' b) := by
  rcases a with p | ⟨k, w, q⟩
  · exact ⟨_, Joined.refl _, Or.inl ⟨p, rfl⟩⟩
  · have hD : IsPathConnected (Metric.closedBall (0 : ℂ) 1) :=
      (convex_closedBall (0 : ℂ) 1).isPathConnected ⟨0, by simp⟩
    have := isPathConnected_iff_pathConnectedSpace.1 hD
    refine ⟨_, ⟨(PathConnectedSpace.somePath w
        (⟨(1 : Circle), mem_closedBall_zero_iff.2 (Circle.norm_coe 1).le⟩ :
          Metric.closedBall (0 : ℂ) 1)).map
        (f := fun v => (Sum.inr ⟨k, v, q⟩ : L.TracePieces))
        (continuous_inr.comp (continuous_sigmaMk.comp (continuous_id.prodMk continuous_const)))⟩,
      Or.inr ⟨_, traceGlue_inr_inl L k 1 q⟩⟩

/-- The half-space is on one side only: its levels are at most `0`. -/
theorem level_nonpos (a : L.TracePieces) :
    (∃ y, a = Sum.inr y) ∨ ∃ p, a = Sum.inl p ∧ (p.2 : ℝ) ≤ 0 := by
  rcases a with p | y
  · exact Or.inr ⟨p, rfl, p.2.2⟩
  · exact Or.inl ⟨y, rfl⟩

/-! ### The map of `ℝ³` into the trace -/

/-- The set of the points of the collar that a piece of the trace stands for; it is the
same for glued pieces. -/
def collarSet : L.TracePieces → Set ((ℝ × ℝ × ℝ) × Iic (0 : ℝ))
  | .inl p => {p}
  | .inr ⟨k, w, q⟩ =>
    {p | ∃ ζ : Circle, (ζ : ℂ) = w ∧ p = (L.tubularNbhd.toFun k (ζ, q), ⟨0, self_mem_Iic⟩)}

/-- Glued pieces of the trace stand for the same points of the collar. -/
theorem collarSet_eq_of_traceGlue {a b : L.TracePieces} (h : L.TraceGlue a b) :
    collarSet L a = collarSet L b := by
  obtain ⟨k, ζ, q, rfl, rfl⟩ := h
  ext p
  simp only [collarSet, mem_ofPred_eq, mem_singleton_iff]
  constructor
  · rintro ⟨ζ', hζ, rfl⟩
    rw [Circle.coe_inj.1 hζ]
  · rintro rfl
    exact ⟨ζ, rfl, rfl⟩

/-- The map of `ℝ³` into the trace is injective: the boundary 3-sphere of the ball, less its point
at infinity, is embedded in the trace. -/
theorem toTrace_injective : Function.Injective L.toTrace := by
  intro x y h
  have h1 : Quot.mk L.TraceGlue (.inl (x, ⟨0, self_mem_Iic⟩)) =
      Quot.mk L.TraceGlue (.inl (y, ⟨0, self_mem_Iic⟩)) := OnePoint.coe_injective h
  have h2 := congrArg (Quot.lift (collarSet L) fun _ _ => collarSet_eq_of_traceGlue L) h1
  have h3 : ((x, ⟨0, self_mem_Iic⟩) : (ℝ × ℝ × ℝ) × Iic (0 : ℝ)) = (y, ⟨0, self_mem_Iic⟩) :=
    singleton_eq_singleton_iff.1 h2
  exact congrArg Prod.fst h3

/-- The image of `ℝ³` in the trace misses the point at infinity of the ball. -/
theorem toTrace_ne_infty (x : ℝ × ℝ × ℝ) : L.toTrace x ≠ OnePoint.infty :=
  OnePoint.coe_ne_infty _

/-- In the trace, the point `(ζ, q)` of the inner tube of the `k`-th component is the point
`(ζ, q)` of the attaching region of the `k`-th handle. -/
theorem toTrace_tubularNbhd (k : L.ι) (ζ : Circle) (q : I × I) :
    L.toTrace (L.tubularNbhd.toFun k (ζ, q)) =
      OnePoint.some (Quot.mk L.TraceGlue
        (.inr ⟨k, ⟨ζ, mem_closedBall_zero_iff.2 (Circle.norm_coe ζ).le⟩, q⟩)) :=
  congrArg OnePoint.some (Quot.sound (traceGlue_inr_inl L k ζ q)).symm

/-- The handles cover exactly the inner tubes: the image in the trace of a point `x` of `ℝ³` is a
point of a handle exactly when `x` lies in the inner tube of a component. The rest of every tube,
a collar around its inner tube, is left outside the handles. -/
theorem exists_toTrace_eq_handle_iff (x : ℝ × ℝ × ℝ) :
    (∃ y, L.toTrace x = OnePoint.some (Quot.mk L.TraceGlue (.inr y))) ↔
      ∃ k, x ∈ range (L.tubularNbhd.toFun k) := by
  constructor
  · rintro ⟨⟨k, w, q⟩, h⟩
    have h1 : Quot.mk L.TraceGlue (.inl (x, ⟨0, self_mem_Iic⟩)) =
        Quot.mk L.TraceGlue (.inr ⟨k, w, q⟩) := OnePoint.coe_injective h
    have h2 := congrArg (Quot.lift (collarSet L) fun _ _ => collarSet_eq_of_traceGlue L) h1
    have h3 : ((x, ⟨0, self_mem_Iic⟩) : (ℝ × ℝ × ℝ) × Iic (0 : ℝ)) ∈
        collarSet L (.inr ⟨k, w, q⟩) := by
      rw [← show collarSet L (.inl (x, ⟨0, self_mem_Iic⟩)) = collarSet L (.inr ⟨k, w, q⟩) from h2]
      exact mem_singleton _
    obtain ⟨ζ, -, hp⟩ := h3
    exact ⟨k, (ζ, q), (congrArg Prod.fst hp).symm⟩
  · rintro ⟨k, ⟨ζ, q⟩, rfl⟩
    exact ⟨_, toTrace_tubularNbhd L k ζ q⟩

/-- The space `ℝ³` sits in the trace as a subspace: the map of `ℝ³` into the trace is a
topological embedding. -/
theorem isEmbedding_toTrace : Topology.IsEmbedding L.toTrace := by
  have h1 : Topology.IsEmbedding fun x : ℝ × ℝ × ℝ =>
      (((x, (0 : ℝ)), (0 : L.ι → ℝ × ℂ × ℝ × ℝ)) :
        ((ℝ × ℝ × ℝ) × ℝ) × (L.ι → ℝ × ℂ × ℝ × ℝ)) :=
    (isEmbedding_prodMkLeft _).comp (isEmbedding_prodMkLeft _)
  have h2 : Continuous fun x : ℝ × ℝ × ℝ =>
      Quot.mk L.TraceGlue (.inl (x, ⟨0, self_mem_Iic⟩)) :=
    continuous_quot_mk.comp (continuous_inl.comp (by fun_prop))
  exact OnePoint.isOpenEmbedding_coe.isEmbedding.comp
    (Topology.IsEmbedding.of_comp h2 L.continuous_traceChart h1)

/-! ### The trace as a space -/

/-- The trace is compact: the point at infinity closes up the half-space to the 4-ball. -/
theorem compactSpace_trace : CompactSpace L.Trace :=
  inferInstance

/-- The trace is a Hausdorff space: each handle is glued along a closed part of itself by an
injective map, and the half-space with the handles glued on is locally compact. -/
theorem t2Space_trace : T2Space L.Trace :=
  L.t2Space_trace

/-- In the trace every component of the link bounds a disc: the point `ζ` of the core of the
`k`-th component is the point `ζ` of the boundary of the core disc `D² × {(½, ½)}` of the `k`-th
handle. -/
theorem toTrace_core (k : L.ι) (ζ : Circle) :
    L.toTrace (L.toFun k (ζ, ⟨1 / 2, by norm_num, by norm_num⟩,
        ⟨1 / 2, by norm_num, by norm_num⟩)) =
      OnePoint.some (Quot.mk _ (.inr ⟨k, ⟨ζ, mem_closedBall_zero_iff.2 (Circle.norm_coe ζ).le⟩,
        (⟨1 / 2, by norm_num, by norm_num⟩, ⟨1 / 2, by norm_num, by norm_num⟩)⟩)) := by
  rw [← tubularNbhd_core, toTrace_tubularNbhd]

/-- The handles add new points to the ball: a point `(w, q)` of a handle with `‖w‖ < 1`, off the
attaching region, is not in the image of `ℝ³`. -/
theorem handle_notMem_range_toTrace (k : L.ι) (w : Metric.closedBall (0 : ℂ) 1) (q : I × I)
    (hw : ‖(w : ℂ)‖ < 1) :
    (OnePoint.some (Quot.mk _ (.inr ⟨k, w, q⟩)) : L.Trace) ∉ range L.toTrace := by
  rintro ⟨x, hx⟩
  have h1 : Quot.mk L.TraceGlue (.inl (x, ⟨0, self_mem_Iic⟩)) =
      Quot.mk L.TraceGlue (.inr ⟨k, w, q⟩) := OnePoint.coe_injective hx
  have h2 := congrArg (Quot.lift (collarSet L) fun _ _ => collarSet_eq_of_traceGlue L) h1
  have h3 : ((x, ⟨0, self_mem_Iic⟩) : (ℝ × ℝ × ℝ) × Iic (0 : ℝ)) ∈
      collarSet L (.inr ⟨k, w, q⟩) := by
    rw [← show collarSet L (.inl (x, ⟨0, self_mem_Iic⟩)) = collarSet L (.inr ⟨k, w, q⟩) from h2]
    exact mem_singleton _
  obtain ⟨ζ, hζ, -⟩ := h3
  rw [← hζ, Circle.norm_coe] at hw
  exact lt_irrefl _ hw

/-- For the empty link the pieces of the trace, glued, are the half-space
`ℝ³ × (-∞, 0]`. -/
def quotHomeomorphOfIsEmpty [IsEmpty L.ι] :
    Quot L.TraceGlue ≃ₜ (ℝ × ℝ × ℝ) × Iic (0 : ℝ) :=
  have hg : Continuous fun y : Σ _ : L.ι, Metric.closedBall (0 : ℂ) 1 × I × I =>
      (isEmptyElim y.1 : (ℝ × ℝ × ℝ) × Iic (0 : ℝ)) :=
    continuous_iff_continuousAt.2 fun y => isEmptyElim y.1
  have hr : ∀ a b : L.TracePieces, L.TraceGlue a b →
      Sum.elim id (fun y => (isEmptyElim y.1 : (ℝ × ℝ × ℝ) × Iic (0 : ℝ))) a =
        Sum.elim id (fun y => (isEmptyElim y.1 : (ℝ × ℝ × ℝ) × Iic (0 : ℝ))) b := by
    rintro a b ⟨k, -⟩
    exact isEmptyElim k
  { toFun := Quot.lift _ hr
    invFun := fun p => Quot.mk _ (.inl p)
    left_inv := by
      rintro ⟨a | y⟩
      · rfl
      · exact isEmptyElim y.1
    right_inv := fun p => rfl
    continuous_toFun := continuous_quot_lift hr (continuous_id.sumElim hg)
    continuous_invFun := continuous_quot_mk.comp continuous_inl }

/-- The trace of the empty link is the 4-ball alone: the closed half-space `ℝ³ × (-∞, 0]` with
its point at infinity. -/
theorem nonempty_homeomorph_of_isEmpty [IsEmpty L.ι] :
    Nonempty (L.Trace ≃ₜ OnePoint ((ℝ × ℝ × ℝ) × Iic (0 : ℝ))) :=
  ⟨Homeomorph.onePointCongr (quotHomeomorphOfIsEmpty L)⟩

/-- The trace of the empty link is the closed unit ball of `ℝ⁴`. -/
theorem nonempty_homeomorph_closedBall_of_isEmpty [IsEmpty L.ι] :
    Nonempty (L.Trace ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  obtain ⟨e⟩ := nonempty_homeomorph_of_isEmpty L
  obtain ⟨f⟩ := OnePoint.nonempty_homeomorph_closedBall_halfSpace
  exact ⟨e.trans f⟩

/-- The glued pieces of the trace are not compact, since the first coordinate of the
half-space is unbounded on them. -/
theorem noncompactSpace_quot : NoncompactSpace (Quot L.TraceGlue) := by
  refine ⟨fun h => ?_⟩
  have hf : Continuous fun z : Quot L.TraceGlue => (L.traceChart z).1.1.1 :=
    continuous_fst.comp (continuous_fst.comp (continuous_fst.comp L.continuous_traceChart))
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 (h.image hf).isBounded
  have h1 := hC _ ⟨Quot.mk _ (.inl ((|C| + 1, 0, 0), ⟨0, self_mem_Iic⟩)), mem_univ _, rfl⟩
  have h2 : ‖(|C| + 1 : ℝ)‖ ≤ C := h1
  rw [Real.norm_of_nonneg (by positivity)] at h2
  linarith [le_abs_self C]

/-- The trace is connected: the half-space is connected, each handle `D² × I × I` is connected
and is glued to the half-space, and the point at infinity is a limit of points of the
half-space. -/
theorem connectedSpace_trace : ConnectedSpace L.Trace := by
  have := noncompactSpace_quot L
  have h1 : PreconnectedSpace (Iic (0 : ℝ)) := Subtype.preconnectedSpace isPreconnected_Iic
  have h2 : PreconnectedSpace (Metric.closedBall (0 : ℂ) 1) :=
    Subtype.preconnectedSpace (convex_closedBall (0 : ℂ) 1).isPreconnected
  have hA : IsPreconnected (range fun p : (ℝ × ℝ × ℝ) × Iic (0 : ℝ) =>
      Quot.mk L.TraceGlue (.inl p)) :=
    isPreconnected_range (continuous_quot_mk.comp continuous_inl)
  have hB : ∀ k : L.ι, IsPreconnected (range fun y : Metric.closedBall (0 : ℂ) 1 × I × I =>
      Quot.mk L.TraceGlue (.inr ⟨k, y⟩)) := fun k =>
    isPreconnected_range (continuous_quot_mk.comp (continuous_inr.comp continuous_sigmaMk))
  have hQ : PreconnectedSpace (Quot L.TraceGlue) := by
    refine ⟨isPreconnected_of_forall (Quot.mk _ (.inl (0, ⟨0, self_mem_Iic⟩))) fun z _ => ?_⟩
    induction z using Quot.ind with
    | mk y =>
      rcases y with p | ⟨k, w, q⟩
      · exact ⟨range fun p : (ℝ × ℝ × ℝ) × Iic (0 : ℝ) => Quot.mk L.TraceGlue (.inl p),
          subset_univ _, ⟨_, rfl⟩, ⟨p, rfl⟩, hA⟩
      · refine ⟨(range fun p : (ℝ × ℝ × ℝ) × Iic (0 : ℝ) => Quot.mk L.TraceGlue (.inl p)) ∪
            range fun y : Metric.closedBall (0 : ℂ) 1 × I × I => Quot.mk L.TraceGlue (.inr ⟨k, y⟩),
          subset_univ _, Or.inl ⟨_, rfl⟩, Or.inr ⟨(w, q), rfl⟩,
          hA.union (Quot.mk _ (.inl (L.tubularNbhd.toFun k (1, 0, 0), ⟨0, self_mem_Iic⟩)))
            ⟨_, rfl⟩ ⟨(⟨1, by simp⟩, 0, 0), ?_⟩ (hB k)⟩
        exact Quot.sound ⟨k, 1, (0, 0), rfl, rfl⟩
  infer_instance

/-- A handle changes the ball: the trace of a link with at least one component is not
contractible, the core disc of each handle closing up to a 2-sphere that does not shrink to a
point. -/
theorem not_contractibleSpace_trace [Nonempty L.ι] : ¬ ContractibleSpace L.Trace :=
  L.not_contractibleSpace_trace (Classical.arbitrary L.ι)

/-! ### The unknot -/

/-- The example: the trace of the unknot is not the 4-ball, unlike that of the empty link. -/
theorem unknot_trace_not_homeomorph_closedBall :
    IsEmpty (FramedLink.unknot.Trace ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  ⟨fun e => FramedLink.unknot.not_contractibleSpace_trace () <| by
    have := (convex_closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1).contractibleSpace ⟨0, by simp⟩
    exact e.contractibleSpace⟩

/-- The example: the inner tube of the unknot lies inside its open tube, and the frontier point
`(1, 0, 0)` of its tube is outside the inner tube. -/
theorem unknot_tubularNbhd (x : Circle × I × I) :
    FramedLink.unknot.tubularNbhd.toFun () x ∉ FramedLink.unknot.exterior ∧
      FramedLink.unknot.toFun () (1, 0, 0) ∉ range (FramedLink.unknot.tubularNbhd.toFun ()) :=
  ⟨tubularNbhd_notMem_exterior FramedLink.unknot () x,
    toFun_zero_notMem_range_tubularNbhd FramedLink.unknot () 1 0⟩

/-- The example: the handle of the trace of the unknot is glued along its inner tube, and in the
trace the point `(1, (0, 0))` of the inner tube is a point of the handle. -/
theorem unknot_toTrace :
    FramedLink.unknot.toTrace (FramedLink.unknot.tubularNbhd.toFun () (1, (0, 0))) =
      OnePoint.some (Quot.mk FramedLink.unknot.TraceGlue
        (.inr ⟨(), ⟨(1 : Circle), mem_closedBall_zero_iff.2 (Circle.norm_coe 1).le⟩, (0, 0)⟩)) :=
  toTrace_tubularNbhd FramedLink.unknot () 1 (0, 0)

/-- The example: in the trace of the unknot, the unknot bounds the core disc of the handle, and
the centre of that disc is a new point, not a point of `ℝ³`. -/
theorem unknot_trace_core (ζ : Circle) :
    FramedLink.unknot.toTrace (FramedLink.unknot.toFun () (ζ, ⟨1 / 2, by norm_num, by norm_num⟩,
        ⟨1 / 2, by norm_num, by norm_num⟩)) =
      OnePoint.some (Quot.mk _ (.inr ⟨(), ⟨ζ, mem_closedBall_zero_iff.2 (Circle.norm_coe ζ).le⟩,
        (⟨1 / 2, by norm_num, by norm_num⟩, ⟨1 / 2, by norm_num, by norm_num⟩)⟩)) ∧
    (OnePoint.some (Quot.mk _ (.inr ⟨(), ⟨0, by simp⟩,
      (⟨1 / 2, by norm_num, by norm_num⟩, ⟨1 / 2, by norm_num, by norm_num⟩)⟩)) :
        FramedLink.unknot.Trace) ∉ range FramedLink.unknot.toTrace :=
  ⟨toTrace_core FramedLink.unknot () ζ,
    handle_notMem_range_toTrace FramedLink.unknot () ⟨0, by simp⟩ _ (by simp)⟩

/-! ### The framing of the gluing -/

/-- The circles `S¹ × {(½, ½)}` and `S¹ × {(1, ½)}` of the attaching region are glued onto
the middle and the edge of a band whose map gives the ribbon. -/
theorem exists_attaching_circles {k : L.ι} {n : ℤ} (b : KnottedBand)
    (hn : b.IsSelfLinkingNumber n) (hb : ∀ (z : Circle) (s : I),
      (b.toFun (z, s) 0, b.toFun (z, s) 1, b.toFun (z, s) 2) = L.ribbonMap (k, z, s)) :
    ∃ C K : ParametrizedKnot, C.IsLinkingNumber K n ∧ ∀ ζ : Circle,
      L.toTrace (C ζ 0, C ζ 1, C ζ 2) =
        OnePoint.some (Quot.mk _ (.inr ⟨k, ⟨ζ, mem_closedBall_zero_iff.2 (Circle.norm_coe ζ).le⟩,
          (⟨1 / 2, by norm_num, by norm_num⟩, ⟨1 / 2, by norm_num, by norm_num⟩)⟩)) ∧
      L.toTrace (K ζ 0, K ζ 1, K ζ 2) =
        OnePoint.some (Quot.mk _ (.inr ⟨k, ⟨ζ, mem_closedBall_zero_iff.2 (Circle.norm_coe ζ).le⟩,
          (1, ⟨1 / 2, by norm_num, by norm_num⟩)⟩)) := by
  have hh : band ⟨1 / 2, by norm_num, by norm_num⟩ = ⟨1 / 2, by norm_num, by norm_num⟩ :=
    Subtype.ext (by norm_num [band])
  refine ⟨b.core, b.pushoff, hn, fun ζ => ⟨?_, ?_⟩⟩
  · rw [show (b.core ζ 0, b.core ζ 1, b.core ζ 2) =
      L.ribbonMap (k, ζ, ⟨1 / 2, by norm_num, by norm_num⟩) from
        hb ζ ⟨1 / 2, by norm_num, by norm_num⟩, ribbonMap, hh,
      toTrace_core]
  · rw [show (b.pushoff ζ 0, b.pushoff ζ 1, b.pushoff ζ 2) = L.ribbonMap (k, ζ, 1) from hb ζ 1,
      ← toTrace_tubularNbhd]
    simp only [tubularNbhd, ribbonMap, ContinuousMap.comp_apply, ContinuousMap.coe_mk, hh]

/-- The round unknot of framing `1`: the circle `S¹ × {(1, ½)}` of the attaching region is glued
onto a knot of linking number `1` with the core. -/
theorem liftedUnknot_trace_framing :
    ∃ C K : ParametrizedKnot, C.IsLinkingNumber K 1 ∧ ∀ ζ : Circle,
      SlabUnknotModel.liftedUnknot.toTrace (C ζ 0, C ζ 1, C ζ 2) =
        OnePoint.some (Quot.mk _ (.inr ⟨(), ⟨ζ, mem_closedBall_zero_iff.2 (Circle.norm_coe ζ).le⟩,
          (⟨1 / 2, by norm_num, by norm_num⟩, ⟨1 / 2, by norm_num, by norm_num⟩)⟩)) ∧
      SlabUnknotModel.liftedUnknot.toTrace (K ζ 0, K ζ 1, K ζ 2) =
        OnePoint.some (Quot.mk _ (.inr ⟨(), ⟨ζ, mem_closedBall_zero_iff.2 (Circle.norm_coe ζ).le⟩,
          (1, ⟨1 / 2, by norm_num, by norm_num⟩)⟩)) :=
  exists_attaching_circles SlabUnknotModel.liftedUnknot SlabUnknotModel.slabBand
    SlabUnknotModel.isSelfLinkingNumber_slabBand SlabUnknotModel.bandMap_eq_toFun

/-- The round unknot of framing `-1`: the circle `S¹ × {(1, ½)}` of the attaching region is glued
onto a knot of linking number `-1` with the core. -/
theorem negativeUnknot_trace_framing :
    ∃ C K : ParametrizedKnot, C.IsLinkingNumber K (-1) ∧ ∀ ζ : Circle,
      FramedUnlink.negativeUnknot.toTrace (C ζ 0, C ζ 1, C ζ 2) =
        OnePoint.some (Quot.mk _ (.inr ⟨(), ⟨ζ, mem_closedBall_zero_iff.2 (Circle.norm_coe ζ).le⟩,
          (⟨1 / 2, by norm_num, by norm_num⟩, ⟨1 / 2, by norm_num, by norm_num⟩)⟩)) ∧
      FramedUnlink.negativeUnknot.toTrace (K ζ 0, K ζ 1, K ζ 2) =
        OnePoint.some (Quot.mk _ (.inr ⟨(), ⟨ζ, mem_closedBall_zero_iff.2 (Circle.norm_coe ζ).le⟩,
          (1, ⟨1 / 2, by norm_num, by norm_num⟩)⟩)) :=
  exists_attaching_circles FramedUnlink.negativeUnknot (k := ()) (FramedUnlink.mixedBand true)
    (FramedUnlink.isSelfLinkingNumber_shiftBand _
      (FramedUnlink.isSelfLinkingNumber_flipBand SlabUnknotModel.isSelfLinkingNumber_slabBand))
    fun z s => FramedUnlink.mixedBand_eq_ribbonMap true z s

/-- A flat band of framing `0`, each component of the framed Hopf link: the circle
`S¹ × {(1, ½)}` of its attaching region is glued onto a knot of linking number `0` with the
core. -/
theorem hopfPair_trace_framing (k : Bool) :
    ∃ C K : ParametrizedKnot, C.IsLinkingNumber K 0 ∧ ∀ ζ : Circle,
      HopfBands.hopfPair.toTrace (C ζ 0, C ζ 1, C ζ 2) =
        OnePoint.some (Quot.mk _ (.inr ⟨k, ⟨ζ, mem_closedBall_zero_iff.2 (Circle.norm_coe ζ).le⟩,
          (⟨1 / 2, by norm_num, by norm_num⟩, ⟨1 / 2, by norm_num, by norm_num⟩)⟩)) ∧
      HopfBands.hopfPair.toTrace (K ζ 0, K ζ 1, K ζ 2) =
        OnePoint.some (Quot.mk _ (.inr ⟨k, ⟨ζ, mem_closedBall_zero_iff.2 (Circle.norm_coe ζ).le⟩,
          (1, ⟨1 / 2, by norm_num, by norm_num⟩)⟩)) :=
  exists_attaching_circles HopfBands.hopfPair (k := k) _ (HopfBands.isSelfLinkingNumber_scaledBand _)
    (HopfBands.ribbonMap_hopfPair k)

end FramedLink.TraceSanity


end
