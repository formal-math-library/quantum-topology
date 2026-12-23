import Canon.Topology.Knot.StringLink.Monoid.Core

noncomputable section

namespace SurfaceMarking

open Set unitInterval Manifold Topology

local notation "½" => (⟨1 / 2, by norm_num, by norm_num⟩ : I)

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓢 : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {n : ℕ}

/-- An interior point `x` of a space charted over `𝓢`, with two linearly independent vectors `v`,
`w` of the model space, is the centre of an injective continuous square `[0,1]² → Σ` that lies in
any given neighbourhood `U` of `x`: the chart's inverse of a small square spanned by `v` and `w`.
Catalogue: qt-def-string-link-2. -/
theorem exists_square_subset {x : S} (hx : x ∈ 𝓢.interior S) {v w : E}
    (hvw : LinearIndependent ℝ ![v, w]) {U : Set S} (hU : U ∈ 𝓝 x) :
    ∃ f : C(I × I, S), Function.Injective f ∧ f (½, ½) = x ∧ range f ⊆ U := by
  have hT : (extChartAt 𝓢 x).target ∈ 𝓝 (extChartAt 𝓢 x x) := by
    have h0 : (extChartAt 𝓢 x).target ∈ 𝓝[range 𝓢] extChartAt 𝓢 x x :=
      extChartAt_target_mem_nhdsWithin x
    obtain ⟨u, hu, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 h0
    have hx' : extChartAt 𝓢 x x ∈ interior (range 𝓢) := hx
    exact Filter.mem_of_superset (Filter.inter_mem hu (isOpen_interior.mem_nhds hx'))
      fun z hz => hsub ⟨hz.1, interior_subset hz.2⟩
  have hN : (extChartAt 𝓢 x).target ∩ (extChartAt 𝓢 x).symm ⁻¹' U ∈ 𝓝 (extChartAt 𝓢 x x) :=
    Filter.inter_mem hT
      ((continuousAt_extChartAt_symm x).preimage_mem_nhds (by rwa [extChartAt_to_inv]))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hN
  set c : ℝ := ε / (‖v‖ + ‖w‖ + 1) with hc_def
  have hpos : 0 < ‖v‖ + ‖w‖ + 1 := by positivity
  have hc : 0 < c := div_pos hε hpos
  let g : I × I → E := fun p =>
    extChartAt 𝓢 x x + c • ((((p.1 : ℝ)) - 1 / 2) • v + (((p.2 : ℝ)) - 1 / 2) • w)
  have hg : Continuous g := by fun_prop
  have hgN : ∀ p, g p ∈ (extChartAt 𝓢 x).target ∩ (extChartAt 𝓢 x).symm ⁻¹' U := by
    intro p
    apply hball
    have h1 : |(p.1 : ℝ) - 1 / 2| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [p.1.2.1, p.1.2.2]
    have h2 : |(p.2 : ℝ) - 1 / 2| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [p.2.2.1, p.2.2.2]
    have hn : ‖(((p.1 : ℝ)) - 1 / 2) • v + (((p.2 : ℝ)) - 1 / 2) • w‖ ≤ ‖v‖ + ‖w‖ := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_smul, Real.norm_eq_abs]
      · exact mul_le_of_le_one_left (norm_nonneg _) h1
      · exact mul_le_of_le_one_left (norm_nonneg _) h2
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hc]
    calc c * ‖(((p.1 : ℝ)) - 1 / 2) • v + (((p.2 : ℝ)) - 1 / 2) • w‖
        ≤ c * (‖v‖ + ‖w‖) := mul_le_mul_of_nonneg_left hn hc.le
      _ < c * (‖v‖ + ‖w‖ + 1) := by nlinarith
      _ = ε := by rw [hc_def, div_mul_cancel₀ _ hpos.ne']
  refine ⟨⟨fun p => (extChartAt 𝓢 x).symm (g p),
    (continuousOn_extChartAt_symm x).comp_continuous hg fun p => (hgN p).1⟩, ?_, ?_, ?_⟩
  · rintro ⟨s, t⟩ ⟨s', t'⟩ h
    have h' : g (s, t) = g (s', t') := (extChartAt 𝓢 x).symm.injOn (hgN _).1 (hgN _).1 h
    simp only [g, add_right_inj] at h'
    have h'' := smul_right_injective E hc.ne' h'
    have hz : ((s : ℝ) - s') • v + ((t : ℝ) - t') • w = 0 := by
      rw [sub_smul, sub_smul]
      have := congrArg (fun z => z - ((((s' : ℝ)) - 1 / 2) • v + (((t' : ℝ)) - 1 / 2) • w)) h''
      simp only [sub_self, sub_smul] at this
      rw [← this]; abel
    obtain ⟨hs, ht⟩ := LinearIndependent.pair_iff.1 hvw _ _ hz
    exact Prod.ext (Subtype.ext (sub_eq_zero.1 hs)) (Subtype.ext (sub_eq_zero.1 ht))
  · change (extChartAt 𝓢 x).symm (g (½, ½)) = x
    simp only [g, sub_self, zero_smul, add_zero, smul_zero]
    exact extChartAt_to_inv x
  · rintro _ ⟨p, rfl⟩
    exact (hgN p).2

/-- So the field `exists_squares` asks there only that the points be distinct.
Catalogue: qt-def-string-link-2. -/
theorem exists_squares_of_injective [T2Space S] (hE : 1 < Module.rank ℝ E) {p : Fin n → S}
    (hp : Function.Injective p) (hint : ∀ i, p i ∈ 𝓢.interior S) :
    ∃ q : C(Fin n × I × I, S), Function.Injective q ∧ ∀ i, q (i, ½, ½) = p i := by
  have : Nontrivial E := rank_pos_iff_nontrivial.1 (zero_lt_one.trans hE)
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  obtain ⟨w, hvw⟩ := exists_linearIndependent_pair_of_one_lt_rank hE hv
  obtain ⟨U, hU, hdisj⟩ := (Set.finite_range p).t2_separation
  choose f hf hfc hfU using fun i =>
    exists_square_subset (hint i) hvw ((hU (p i)).2.mem_nhds (hU (p i)).1)
  refine ⟨⟨fun a => f a.1 a.2, continuous_prod_of_discrete_left.2 fun i => (f i).continuous⟩,
    ?_, fun i => hfc i⟩
  rintro ⟨i, a⟩ ⟨j, b⟩ h
  change f i a = f j b at h
  obtain rfl : i = j := by
    by_contra hij
    exact Set.disjoint_left.1 (hdisj (mem_range_self i) (mem_range_self j) (hp.ne hij))
      (hfU i (mem_range_self a)) (h ▸ hfU j (mem_range_self b))
  exact congrArg (Prod.mk i) (hf i h)

/-- Catalogue: qt-def-string-link-2. -/
theorem exists_squares_of_injective_of_finrank [T2Space S] (hE : 2 ≤ Module.finrank ℝ E)
    {p : Fin n → S} (hp : Function.Injective p) (hint : ∀ i, p i ∈ 𝓢.interior S) :
    ∃ q : C(Fin n × I × I, S), Function.Injective q ∧ ∀ i, q (i, ½, ½) = p i :=
  exists_squares_of_injective (Module.one_lt_rank_of_one_lt_finrank hE) hp hint

/-- The marking with the given points: on a Hausdorff space charted over a model space of
dimension greater than one, an injective family of interior points, with its squares given by
`exists_squares_of_injective`.
Catalogue: qt-def-string-link-2. -/
def ofPoints [T2Space S] (hE : 1 < Module.rank ℝ E) (p : Fin n → S)
    (hp : Function.Injective p) (hint : ∀ i, p i ∈ 𝓢.interior S) : SurfaceMarking 𝓢 S n :=
  ⟨p, hint, exists_squares_of_injective hE hp hint⟩

/-- The points of `ofPoints` are the given ones.
Catalogue: qt-def-string-link-2. -/
theorem point_ofPoints [T2Space S] (hE : 1 < Module.rank ℝ E) (p : Fin n → S)
    (hp : Function.Injective p) (hint : ∀ i, p i ∈ 𝓢.interior S) :
    (ofPoints hE p hp hint).point = p :=
  rfl

/-- On a Hausdorff space charted over a model space of dimension greater than one, a family `p`
of points is the family of points of some marking exactly when it is injective and takes its
values in the interior: a marking is the same as an injective family of interior points.
Catalogue: qt-def-string-link-2. -/
theorem exists_point_eq_iff [T2Space S] (hE : 1 < Module.rank ℝ E) (p : Fin n → S) :
    (∃ x : SurfaceMarking 𝓢 S n, x.point = p) ↔
      Function.Injective p ∧ ∀ i, p i ∈ 𝓢.interior S := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x.point_injective, x.point_mem_interior⟩
  · rintro ⟨hp, hint⟩
    exact ⟨ofPoints hE p hp hint, rfl⟩

/-- On a Hausdorff space charted over a model space of dimension greater than one, markings with
`n` points are in bijection, by their points, with the injective families of `n` interior points.
Catalogue: qt-def-string-link-2. -/
def equivInjective [T2Space S] (hE : 1 < Module.rank ℝ E) :
    SurfaceMarking 𝓢 S n ≃ {p : Fin n → S // Function.Injective p ∧ ∀ i, p i ∈ 𝓢.interior S} where
  toFun x := ⟨x.point, x.point_injective, x.point_mem_interior⟩
  invFun p := ofPoints hE p.1 p.2.1 p.2.2
  left_inv x := by cases x; rfl
  right_inv _ := rfl

end SurfaceMarking
