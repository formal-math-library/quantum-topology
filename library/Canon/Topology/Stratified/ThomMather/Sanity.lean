import Canon.Topology.Stratified.ThomMather
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

open Set Topology
open scoped Manifold ContDiff

noncomputable section

universe u v

namespace ThomMather.Sanity

open ThomMather ManifoldDecomposition

/-- The parameter `1/2 ∈ [0, 1)`. -/
def half : Ico (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩

/-- `ℝ⁰` is a point. -/
instance uniqueE0 : Unique (EuclideanSpace ℝ (Fin 0)) := ⟨⟨0⟩, fun _ => PiLp.ext fun i => i.elim0⟩

/-- The unit ball of `ℝ⁰` is a point. -/
instance uniqueBall0 : Unique (Metric.ball (0 : EuclideanSpace ℝ (Fin 0)) 1) :=
  ⟨⟨⟨0, Metric.mem_ball_self one_pos⟩⟩, fun _ => Subtype.ext (Subsingleton.elim _ _)⟩

/-- A product of points is a point. -/
abbrev uniqueProd (A B : Type*) [Unique A] [Unique B] : Unique (A × B) :=
  ⟨⟨(default, default)⟩, fun _ => Prod.ext (Unique.eq_default _) (Unique.eq_default _)⟩

/-- The open cone on the empty space is the single cone point: `c_0(∅) = pt`.
Catalogue: nt-con-open-cone-on-a-space. -/
theorem openCone_empty_eq_apex (c : OpenCone Empty) : c = OpenCone.apex := by
  induction c using Quotient.ind with
  | _ a => rcases a with ⟨⟩ | ⟨e, _⟩
           · rfl
           · exact e.elim

/-- `c_0(∅)` is a point. -/
instance uniqueConeEmpty : Unique (OpenCone Empty) := ⟨⟨OpenCone.apex⟩, openCone_empty_eq_apex⟩

/-- The base `Y × {0}` is collapsed to the cone point: `[(y, 0)] = *`.
Catalogue: nt-con-open-cone-on-a-space. -/
theorem mk_zero_eq_apex {Y : Type*} (y : Y) :
    OpenCone.mk y ⟨0, le_rfl, zero_lt_one⟩ = OpenCone.apex :=
  Quotient.sound (Setoid.ker_def.2 (by
    simp only [OpenCone.collapse, Sum.elim_inr, Sum.elim_inl]; exact if_pos trivial))

/-- Away from the base nothing is collapsed: `[(y, t)] = [(y', t')]` with `t ≠ 0` forces
`(y, t) = (y', t')`, and `[(y, t)] ≠ *`.
Catalogue: nt-con-open-cone-on-a-space. -/
theorem mk_inj_and_ne_apex {Y : Type*} (y y' : Y) (t t' : Ico (0 : ℝ) 1) (ht : (t : ℝ) ≠ 0)
    (ht' : (t' : ℝ) ≠ 0) :
    (OpenCone.mk y t = OpenCone.mk y' t' ↔ y = y' ∧ t = t') ∧ OpenCone.mk y t ≠ OpenCone.apex := by
  refine ⟨⟨fun h => ?_, fun h => by rw [h.1, h.2]⟩, fun h => ?_⟩
  · have := Setoid.ker_def.1 (Quotient.exact h)
    simpa only [OpenCone.collapse, Sum.elim_inr, ht, ht', ↓reduceIte, Option.some.injEq,
      Prod.mk.injEq] using this
  · have := Setoid.ker_def.1 (Quotient.exact h)
    simp only [OpenCone.collapse, Sum.elim_inr, Sum.elim_inl, ht, ↓reduceIte, reduceCtorEq] at this

/-- The empty space with no strata. -/
def emptyDecomp : ManifoldDecomposition Empty Empty where
  strat e := e.elim
  surjective_strat a := a.elim
  locallyFinite x := x.elim
  isLocallyClosed a := a.elim
  frontier_axiom a := a.elim
  dim a := a.elim
  chartedSpace a := a.elim
  isManifold a := a.elim

/-- The single stratum of the point, as a point. -/
instance uniqueStratum (a : Unit) : Unique ((fun _ : Unit => ()) ⁻¹' {a}) :=
  ⟨⟨⟨(), Subsingleton.elim _ _⟩⟩, fun _ => Subtype.ext (Subsingleton.elim _ _)⟩

/-- The one-point space with a single `0`-dimensional stratum. -/
def pointDecomp : ManifoldDecomposition Unit Unit where
  strat _ := ()
  surjective_strat _ := ⟨(), rfl⟩
  locallyFinite := locallyFinite_of_finite _
  isLocallyClosed _ := (isClosed_discrete _).isLocallyClosed
  frontier_axiom _ := ⟨univ, eq_univ_of_forall fun _ => subset_closure rfl⟩
  dim _ := 0
  chartedSpace _ := (Homeomorph.homeomorphOfUnique _ _).isOpenEmbedding.singletonChartedSpace
  isManifold a := by
    let _ : ChartedSpace (EuclideanSpace ℝ (Fin 0)) ((fun _ : Unit => ()) ⁻¹' {a}) :=
      (Homeomorph.homeomorphOfUnique _ _).isOpenEmbedding.singletonChartedSpace
    exact IsManifold.mk' (gr := (Homeomorph.homeomorphOfUnique _
    (EuclideanSpace ℝ (Fin 0))).isOpenEmbedding.singleton_hasGroupoid
      (contDiffGroupoid ∞ (𝓡 0))) _ _ _

/-- Every stratum of a manifold decomposition of the one-point space is `0`-dimensional: the
strata carry charts, not just a dimension label.
Catalogue: nt-def-manifold-decomposition-and-the-axiom-of-the-frontier. -/
theorem dim_eq_zero_of_unit {ι : Type*} (D : ManifoldDecomposition Unit ι) (α : ι) :
    D.dim α = 0 := by
  by_contra hd
  obtain ⟨y, hy⟩ := D.surjective_strat α
  let _ := D.chartedSpace α
  have : Nonempty (Fin (D.dim α)) := ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
  let p : D.strat ⁻¹' {α} := ⟨y, hy⟩
  let e := chartAt (EuclideanSpace ℝ (Fin (D.dim α))) p
  have ht : e.target = {e p} := by
    ext z
    refine ⟨fun hz => ?_, fun hz => hz ▸ e.map_source (mem_chart_source _ p)⟩
    rw [← e.right_inv hz, Subsingleton.elim (e.symm z) p]
    rfl
  exact not_isOpen_singleton (e p) (ht ▸ e.open_target)

/-- `ℝ = (0, 1) ⊔ (ℝ ∖ (0, 1))` violates the axiom of the frontier, so it is no manifold
decomposition.
Catalogue: nt-def-manifold-decomposition-and-the-axiom-of-the-frontier. -/
theorem not_exists_ioo : ¬ ∃ D : ManifoldDecomposition ℝ Prop, D.strat = fun x => x ∈ Ioo 0 1 := by
  rintro ⟨D, hD⟩
  obtain ⟨T, hT⟩ := D.frontier_axiom True
  have hpre : D.strat ⁻¹' {True} = Ioo 0 1 := by ext x; simp [hD]
  rw [hpre, closure_Ioo zero_ne_one] at hT
  have h0 : (0 : ℝ) ∈ D.strat ⁻¹' T := by rw [← hT]; exact left_mem_Icc.2 zero_le_one
  have h2 : D.strat 2 = D.strat 0 := by simp only [hD, mem_Ioo]; norm_num
  have : (2 : ℝ) ∈ D.strat ⁻¹' T := by simpa [mem_preimage, h2] using h0
  rw [← hT] at this
  norm_num at this

/-- The decomposition of `ℝ` into its points is not locally finite, so it is no manifold
decomposition (although its strata are `0`-manifolds satisfying the frontier axiom).
Catalogue: nt-def-manifold-decomposition-and-the-axiom-of-the-frontier. -/
theorem not_exists_points : ¬ ∃ D : ManifoldDecomposition ℝ ℝ, D.strat = id := by
  rintro ⟨D, hD⟩
  obtain ⟨t, ht, hfin⟩ := D.locallyFinite 0
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 ht
  have hsub : Metric.ball (0 : ℝ) ε ⊆ {i | (D.strat ⁻¹' {i} ∩ t).Nonempty} :=
    fun x hx => ⟨x, by simp [hD], hball hx⟩
  rw [Real.ball_eq_Ioo] at hsub
  exact ((Ioo_infinite (by linarith : (0 : ℝ) - ε < 0 + ε)).mono hsub) hfin

/-- The empty space (no strata) is a stratified set of dimension `< 0`, i.e. of dimension `-1`;
it is the link of every open stratum.
Catalogue: nt-def-stratified-sets-defined-inductively. -/
theorem emptyDecomp_isStratifiedDimLT_zero : emptyDecomp.IsStratifiedDimLT 0 :=
  inferInstanceAs (IsEmpty Empty)

/-- A nonempty space is not a stratified set of dimension `< 0`.
Catalogue: nt-def-stratified-sets-defined-inductively. -/
theorem not_pointDecomp_isStratifiedDimLT_zero : ¬ pointDecomp.IsStratifiedDimLT 0 :=
  fun h => (h : IsEmpty Unit).false ()

/-- Every map out of `Option Empty` is injective. -/
theorem optionEmpty_injective {α : Type*} (σ : Option Empty → α) : Function.Injective σ
  | none, none, _ => rfl
  | some e, _, _ => e.elim
  | _, some e, _ => e.elim

/-- The point is a distinguished neighbourhood of itself, with link `∅`. -/
theorem pointDecomp_isDistinguishedNbhd (x : Unit) :
    pointDecomp.IsDistinguishedNbhd emptyDecomp x univ := by
  refine ⟨isOpen_univ, mem_univ x, ?_⟩
  let uB := uniqueProd (Metric.ball (0 : EuclideanSpace ℝ (Fin 0)) 1) (OpenCone Empty)
  let uV : Unique (univ : Set Unit) :=
    ⟨⟨⟨(), trivial⟩⟩, fun _ => Subtype.ext (Subsingleton.elim _ _)⟩
  refine ⟨@Homeomorph.homeomorphOfUnique _ _ _ _ uV uB, (uB.uniq _).trans (uB.uniq _).symm,
    ⟨fun _ => iff_of_true rfl (openCone_empty_eq_apex _), fun _ => (), optionEmpty_injective _,
      fun _ => rfl⟩, ?_, fun β => β.elim⟩
  let _ := pointDecomp.chartedSpace (pointDecomp.strat x)
  exact ⟨fun _ => ⟨(), rfl⟩, fun _ => ⟨0, Metric.mem_ball_self one_pos⟩, fun _ => rfl,
    fun _ _ => Subsingleton.elim _ _, contMDiff_const, contMDiffOn_const⟩

/-- The point has links `∅` satisfying any `P` that `∅` satisfies. -/
theorem pointDecomp_hasLinks (P : ∀ {L : Type} [TopologicalSpace L] {κ : Type},
    ManifoldDecomposition L κ → Prop) (hP : P emptyDecomp) : pointDecomp.HasLinks P :=
  fun _ => ⟨Empty, inferInstance, inferInstance, inferInstance, Empty, emptyDecomp, hP,
    fun x _ => ⟨univ, pointDecomp_isDistinguishedNbhd x⟩⟩

/-- Base case of the induction: a smooth manifold (here the point) with a single stratum is a
stratified set (of dimension `< 1`), with empty link.
Catalogue: nt-def-stratified-sets-defined-inductively. -/
theorem pointDecomp_isStratifiedDimLT_one : pointDecomp.IsStratifiedDimLT 1 :=
  ⟨fun _ => le_rfl, pointDecomp_hasLinks _ emptyDecomp_isStratifiedDimLT_zero⟩

/-- The point with its single stratum is a Thom–Mather stratification: its distinguished
neighbourhood is `B⁰ × c_0(∅) = pt`.
Catalogue: nt-def-stratification-thom-mather-style. -/
theorem pointDecomp_isThomMather : pointDecomp.IsThomMather :=
  pointDecomp_hasLinks _ ⟨0, emptyDecomp_isStratifiedDimLT_zero⟩

/-- A distinguished neighbourhood lying inside the stratum of its centre forces an empty link:
open strata have link `∅`.
Catalogue: nt-def-stratification-thom-mather-style. -/
theorem isEmpty_link_of_subset {Y : Type u} [TopologicalSpace Y] {ι : Type v}
    (D : ManifoldDecomposition Y ι) {L : Type u} [TopologicalSpace L] {κ : Type v}
    (DL : ManifoldDecomposition L κ) {x : Y} {V : Set Y} (h : D.IsDistinguishedNbhd DL x V)
    (hV : V ⊆ D.strat ⁻¹' {D.strat x}) : IsEmpty L := by
  obtain ⟨-, -, e, -, ⟨htriv, -⟩, -⟩ := h
  refine ⟨fun l => ?_⟩
  let w := e.symm (⟨0, Metric.mem_ball_self one_pos⟩, OpenCone.mk l half)
  have h1 := (htriv w).1 (hV w.2)
  rw [e.apply_symm_apply] at h1
  exact (mk_inj_and_ne_apex l l half half (by norm_num [half]) (by norm_num [half])).2 h1

/-- The point with its single stratum is a regular stratification: the bundle over the stratum
is `pt × c_0(∅)`.
Catalogue: nt-def-regular-stratification. -/
theorem pointDecomp_isRegular : pointDecomp.IsRegular := by
  intro α
  refine ⟨Empty, inferInstance, inferInstance, inferInstance, Empty, emptyDecomp,
    ⟨0, emptyDecomp_isStratifiedDimLT_zero⟩, fun x _ => ⟨univ, pointDecomp_isDistinguishedNbhd x⟩,
    univ, id, isOpen_univ, subset_univ _, continuousOn_id, fun _ _ => rfl, fun _ _ => rfl,
    fun x _ => ⟨univ, isOpen_univ, mem_univ x, ?_⟩⟩
  let _ : Unique (univ ∩ id ⁻¹' univ : Set Unit) :=
    ⟨⟨⟨(), trivial, trivial⟩⟩, fun _ => Subtype.ext (Subsingleton.elim _ _)⟩
  let _ : Unique (pointDecomp.strat ⁻¹' {α} ∩ univ : Set Unit) :=
    ⟨⟨⟨(), rfl, trivial⟩⟩, fun _ => Subtype.ext (Subsingleton.elim _ _)⟩
  let _ := uniqueProd (pointDecomp.strat ⁻¹' {α} ∩ univ : Set Unit) (OpenCone Empty)
  exact ⟨Homeomorph.homeomorphOfUnique _ _, fun _ => Subsingleton.elim _ _,
    fun _ => iff_of_true rfl (openCone_empty_eq_apex _), fun _ => (), optionEmpty_injective _,
    fun _ => rfl⟩

/-- The empty space with no strata is a regular stratification (the degenerate case).
Catalogue: nt-def-regular-stratification. -/
theorem emptyDecomp_isRegular : emptyDecomp.IsRegular :=
  fun α => α.elim

/-- The real line as a model space. -/
abbrev E1 : Type := EuclideanSpace ℝ (Fin 1)

/-- A point of `ℝ¹` lies in stratum `true` iff it is the origin. -/
def lineStrat (x : E1) : Bool := decide (x = 0)

/-- Stratum `true` is the origin. -/
theorem lineStrat_true : lineStrat ⁻¹' {true} = {0} := by
  ext x; simp [lineStrat]

/-- Stratum `false` is the punctured line. -/
theorem lineStrat_false : lineStrat ⁻¹' {false} = {0}ᶜ := by
  ext x; simp [lineStrat]

/-- The origin has dimension `0`, the punctured line dimension `1`. -/
def lineDim : Bool → ℕ
  | true => 0
  | false => 1

/-- The origin stratum is a point. -/
instance uniqueOrigin : Unique (lineStrat ⁻¹' {true}) :=
  ⟨⟨⟨0, by simp [lineStrat]⟩⟩, fun x => Subtype.ext (of_decide_eq_true x.2 : (x : E1) = 0)⟩

/-- The origin stratum is homeomorphic to `ℝ⁰`. -/
def originHomeo : (lineStrat ⁻¹' {true}) ≃ₜ EuclideanSpace ℝ (Fin 0) :=
  Homeomorph.homeomorphOfUnique _ _

/-- The punctured line as an open subset of `ℝ¹`. -/
def puncturedOpens : TopologicalSpace.Opens E1 :=
  ⟨lineStrat ⁻¹' {false}, by rw [lineStrat_false]; exact isOpen_compl_singleton⟩

/-- The charts of the two strata. -/
@[instance_reducible]
def lineCharts : ∀ b, ChartedSpace (EuclideanSpace ℝ (Fin (lineDim b))) (lineStrat ⁻¹' {b})
  | true => originHomeo.isOpenEmbedding.singletonChartedSpace
  | false => inferInstanceAs (ChartedSpace E1 puncturedOpens)

/-- Both strata are smooth manifolds. -/
theorem lineIsManifold :
    ∀ b, letI := lineCharts b; IsManifold (𝓡 (lineDim b)) ∞ (lineStrat ⁻¹' {b})
  | true => @IsManifold.mk' _ _ _ _ _ _ _ _ _ _ _ (lineCharts true)
      (originHomeo.isOpenEmbedding.singleton_hasGroupoid (contDiffGroupoid ∞ (𝓡 0)))
  | false => inferInstanceAs (IsManifold (𝓡 1) ∞ puncturedOpens)

/-- The real line `ℝ¹` stratified by the origin: strata `{0}` (dimension `0`) and `ℝ¹ ∖ {0}`
(dimension `1`); the closure of the open stratum is all of `ℝ¹`, the union of both strata.
It is the open cone on two points.
Catalogue: nt-def-manifold-decomposition-and-the-axiom-of-the-frontier. -/
def lineDecomp : ManifoldDecomposition (EuclideanSpace ℝ (Fin 1)) Bool where
  strat := lineStrat
  surjective_strat
    | true => ⟨0, by simp [lineStrat]⟩
    | false => ⟨EuclideanSpace.single 0 1, by simp [lineStrat]⟩
  locallyFinite := locallyFinite_of_finite _
  isLocallyClosed
    | true => by rw [lineStrat_true]; exact isClosed_singleton.isLocallyClosed
    | false => puncturedOpens.isOpen.isLocallyClosed
  frontier_axiom
    | true => ⟨{true}, by rw [lineStrat_true, closure_singleton]⟩
    | false => ⟨univ, by rw [lineStrat_false, preimage_univ, (dense_compl_singleton _).closure_eq]⟩
  dim := lineDim
  chartedSpace := lineCharts
  isManifold := lineIsManifold

/-- The line stratified by the origin has strata of two different dimensions.
Catalogue: nt-def-manifold-decomposition-and-the-axiom-of-the-frontier. -/
theorem lineDecomp_dim : lineDecomp.dim true = 0 ∧ lineDecomp.dim false = 1 := ⟨rfl, rfl⟩

/-- The point `t` of `ℝ¹`. -/
def ln (t : ℝ) : E1 := t • EuclideanSpace.single 0 1

/-- The coordinate of `ln t` is `t`. -/
theorem ln_apply (t : ℝ) : ln t 0 = t := by simp [ln]

/-- A point of `ℝ¹` is `ln` of its coordinate. -/
theorem ln_coord (x : E1) : ln (x 0) = x := by
  ext i; fin_cases i; simp [ln]

/-- The norm on `ℝ¹` is the absolute value of the coordinate. -/
theorem norm_eq_abs_coord (x : E1) : ‖x‖ = |x 0| := by
  simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

/-- `ln 0 = 0`. -/
theorem ln_zero : ln 0 = 0 := by simp [ln]

/-- A point of `ℝ¹` is `0` iff its coordinate is. -/
theorem eq_zero_iff_coord (x : E1) : x = 0 ↔ x 0 = 0 := by
  refine ⟨fun h => by simp [h], fun h => ?_⟩
  rw [← ln_coord x, h, ln_zero]

/-- `ln` is smooth. -/
theorem contDiff_ln : ContDiff ℝ ∞ ln := contDiff_id.smul contDiff_const

/-- The coordinate is smooth. -/
theorem contDiff_coord : ContDiff ℝ ∞ fun x : E1 => x 0 :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff

/-- The link `S⁰` of the origin, two points. -/
abbrev S0 : Type := Unit ⊕ Unit

/-- The sign of a point of `S⁰`. -/
def sgn : S0 → ℝ := Sum.elim (fun _ => 1) fun _ => -1

/-- Points of `(-1, 1)` have coordinate of absolute value `< 1`. -/
theorem abs_coord_lt (x : Metric.ball (0 : E1) 1) : |(x : E1) 0| < 1 := by
  rw [← norm_eq_abs_coord]; exact mem_ball_zero_iff.1 x.2

/-- The cone coordinates of a point of the unit interval `(-1, 1) ⊆ ℝ¹`. -/
def toCone (x : Metric.ball (0 : E1) 1) : OpenCone S0 :=
  if (x : E1) 0 ≤ 0 then
    OpenCone.mk (Sum.inr ()) ⟨max (-(x : E1) 0) 0, le_max_right _ _,
      max_lt (by linarith [neg_abs_le ((x : E1) 0), abs_coord_lt x]) one_pos⟩
  else OpenCone.mk (Sum.inl ()) ⟨max ((x : E1) 0) 0, le_max_right _ _,
      max_lt (by linarith [le_abs_self ((x : E1) 0), abs_coord_lt x]) one_pos⟩

/-- The point of `(-1, 1)` with cone coordinates `(l, t)`. -/
def ofConeAux : Unit ⊕ S0 × Ico (0 : ℝ) 1 → Metric.ball (0 : E1) 1 :=
  Sum.elim (fun _ => ⟨0, Metric.mem_ball_self one_pos⟩) fun p =>
    ⟨ln (sgn p.1 * p.2), by
      rw [mem_ball_zero_iff, norm_eq_abs_coord, ln_apply, abs_mul]
      rcases p with ⟨l | l, t, ht0, ht1⟩ <;> simp [sgn, abs_of_nonneg ht0, ht1]⟩

/-- `ofConeAux` respects the relation of the open cone. -/
theorem ofConeAux_resp (a b : Unit ⊕ S0 × Ico (0 : ℝ) 1)
    (h : OpenCone.collapse S0 a = OpenCone.collapse S0 b) :
    ofConeAux a = ofConeAux b := by
  have key : ∀ a, ofConeAux a = Option.elim (OpenCone.collapse S0 a)
      ⟨0, Metric.mem_ball_self one_pos⟩ (fun p => ofConeAux (Sum.inr p)) := by
    rintro (_ | ⟨l, t⟩)
    · rfl
    · simp only [OpenCone.collapse, Sum.elim_inr]
      split_ifs with ht
      · simp [ofConeAux, ht, ln_zero]
      · rfl
  rw [key a, key b, h]

/-- The inverse of `toCone`. -/
def ofCone : OpenCone S0 → Metric.ball (0 : E1) 1 := Quotient.lift ofConeAux ofConeAux_resp

/-- `toCone` is continuous. -/
theorem continuous_toCone : Continuous toCone := by
  have hc : Continuous fun x : Metric.ball (0 : E1) 1 => (x : E1) 0 := by fun_prop
  refine Continuous.if_le ?_ ?_ hc continuous_const ?_
  · exact continuous_quotient_mk'.comp (continuous_inr.comp (continuous_const.prodMk
      ((hc.neg.max continuous_const).subtype_mk _)))
  · exact continuous_quotient_mk'.comp (continuous_inr.comp (continuous_const.prodMk
      ((hc.max continuous_const).subtype_mk _)))
  · intro x hx
    simp only [hx, neg_zero, max_self]
    exact (mk_zero_eq_apex _).trans (mk_zero_eq_apex _).symm

/-- `ofCone` is continuous. -/
theorem continuous_ofCone : Continuous ofCone := by
  have h : Continuous ofConeAux := by
    refine Continuous.sumElim continuous_const (Continuous.subtype_mk
      (contDiff_ln.continuous.comp ?_) _)
    exact ((continuous_of_discreteTopology (f := sgn)).comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)
  exact Continuous.quotient_lift (s := Setoid.ker (OpenCone.collapse S0)) h ofConeAux_resp

/-- `ofCone` is a left inverse of `toCone`. -/
theorem ofCone_toCone (x : Metric.ball (0 : E1) 1) : ofCone (toCone x) = x := by
  apply Subtype.ext
  unfold toCone
  split_ifs with h
  · change ln (sgn (Sum.inr ()) * max (-(x : E1) 0) 0) = x
    rw [max_eq_left (by linarith), sgn, Sum.elim_inr, neg_one_mul, neg_neg, ln_coord]
  · change ln (sgn (Sum.inl ()) * max ((x : E1) 0) 0) = x
    rw [max_eq_left (by linarith), sgn, Sum.elim_inl, one_mul, ln_coord]

/-- `ofCone` is a right inverse of `toCone`. -/
theorem toCone_ofCone (c : OpenCone S0) : toCone (ofCone c) = c := by
  induction c using Quotient.ind with
  | _ a =>
    rcases a with _ | ⟨l | l, t, ht0, ht1⟩
    · change toCone ⟨0, _⟩ = _
      simp only [toCone, PiLp.zero_apply, le_refl, ↓reduceIte, neg_zero,
        max_self]
      exact mk_zero_eq_apex _
    · change toCone ⟨ln (sgn (Sum.inl l) * t), _⟩ = _
      simp only [toCone, sgn, Sum.elim_inl, one_mul, ln_apply]
      split_ifs with h
      · have : t = 0 := le_antisymm h ht0
        subst this
        simp only [neg_zero, max_self]
        exact (mk_zero_eq_apex _).trans (mk_zero_eq_apex _).symm
      · exact congrArg (OpenCone.mk (Sum.inl ())) (Subtype.ext (max_eq_left ht0))
    · change toCone ⟨ln (sgn (Sum.inr l) * t), _⟩ = _
      simp only [toCone, sgn, Sum.elim_inr, neg_one_mul, ln_apply, neg_nonpos.2 ht0, ↓reduceIte,
        neg_neg, max_eq_left ht0]
      rfl

/-- `(-1, 1) ⊆ ℝ¹` is the open cone on `S⁰`. -/
def coneHomeo : Metric.ball (0 : E1) 1 ≃ₜ OpenCone S0 where
  toFun := toCone
  invFun := ofCone
  left_inv := ofCone_toCone
  right_inv := toCone_ofCone
  continuous_toFun := continuous_toCone
  continuous_invFun := continuous_ofCone

/-- Only the origin goes to the cone point. -/
theorem coneHomeo_eq_apex_iff (x : Metric.ball (0 : E1) 1) :
    coneHomeo x = OpenCone.apex ↔ (x : E1) = 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := congrArg ofCone h
    rw [show ofCone (coneHomeo x) = x from ofCone_toCone x] at this
    rw [this]; rfl
  · have : x = ⟨0, Metric.mem_ball_self one_pos⟩ := Subtype.ext h
    subst this
    change toCone _ = _
    simp only [toCone, PiLp.zero_apply, le_refl, ↓reduceIte, neg_zero, max_self]
    exact mk_zero_eq_apex _

/-- The cone point is the only point of the stratum `none` of `c_0(Y)`. -/
theorem strat_eq_none_iff {Y κ : Type*} (s : Y → κ) (c : OpenCone Y) :
    OpenCone.strat s c = none ↔ c = OpenCone.apex := by
  induction c using Quotient.ind with
  | _ a =>
    rcases a with _ | ⟨y, t⟩
    · exact iff_of_true rfl rfl
    · by_cases ht : (t : ℝ) = 0
      · have : OpenCone.mk y t = OpenCone.apex := by
          rw [show t = ⟨0, le_rfl, zero_lt_one⟩ from Subtype.ext ht]; exact mk_zero_eq_apex y
        refine iff_of_true ?_ this
        change ((if (t : ℝ) = 0 then none else some (y, t)).map _) = none
        rw [if_pos ht]; rfl
      · refine iff_of_false ?_ (mk_inj_and_ne_apex y y t t ht ht).2
        change ((if (t : ℝ) = 0 then none else some (y, t)).map _) ≠ none
        rw [if_neg ht]; simp

/-- `V ≅ C` gives `V ≅ B × C` for a one-point `B`. -/
def pointProd {V B C : Type*} [TopologicalSpace V] [TopologicalSpace B] [TopologicalSpace C]
    [Unique B] (h : V ≃ₜ C) : V ≃ₜ B × C where
  toFun v := (default, h v)
  invFun p := h.symm p.2
  left_inv v := by simp
  right_inv p := Prod.ext (Unique.eq_default _).symm (by simp)
  continuous_toFun := continuous_const.prodMk h.continuous
  continuous_invFun := h.symm.continuous.comp continuous_snd

/-- `V ≅ B` gives `V ≅ B × C` for a one-point `C`. -/
def prodPoint {V B C : Type*} [TopologicalSpace V] [TopologicalSpace B] [TopologicalSpace C]
    [Unique C] (h : V ≃ₜ B) : V ≃ₜ B × C where
  toFun v := (h v, default)
  invFun p := h.symm p.1
  left_inv v := by simp
  right_inv p := Prod.ext (by simp) (Unique.eq_default _).symm
  continuous_toFun := h.continuous.prodMk continuous_const
  continuous_invFun := h.symm.continuous.comp continuous_fst

/-- The charts of a point. -/
@[instance_reducible]
def unitCharts : ChartedSpace (EuclideanSpace ℝ (Fin 0)) Unit :=
  (Homeomorph.homeomorphOfUnique Unit _).isOpenEmbedding.singletonChartedSpace

attribute [local instance] unitCharts

/-- The point is a `0`-manifold. -/
theorem unitIsManifold : IsManifold (𝓡 0) ∞ Unit :=
  IsManifold.mk' (gr := (Homeomorph.homeomorphOfUnique Unit
    (EuclideanSpace ℝ (Fin 0))).isOpenEmbedding.singleton_hasGroupoid
      (contDiffGroupoid ∞ (𝓡 0))) _ _ _

attribute [local instance] unitIsManifold

/-- The single stratum of `S⁰`, as an open subset. -/
def s0Opens (a : Unit) : TopologicalSpace.Opens S0 :=
  ⟨(fun _ : S0 => ()) ⁻¹' {a}, isOpen_discrete _⟩

/-- `S⁰` with a single `0`-dimensional stratum. -/
def s0Decomp : ManifoldDecomposition S0 Unit where
  strat _ := ()
  surjective_strat _ := ⟨Sum.inl (), rfl⟩
  locallyFinite := locallyFinite_of_finite _
  isLocallyClosed _ := (isClosed_discrete _).isLocallyClosed
  frontier_axiom _ := ⟨univ, eq_univ_of_forall fun _ => subset_closure rfl⟩
  dim _ := 0
  chartedSpace a := inferInstanceAs (ChartedSpace (EuclideanSpace ℝ (Fin 0)) (s0Opens a))
  isManifold a := inferInstanceAs (IsManifold (𝓡 0) ∞ (s0Opens a))

/-- The points of `S⁰` have links `∅`. -/
theorem s0Decomp_hasLinks (P : ∀ {L : Type} [TopologicalSpace L] {κ : Type},
    ManifoldDecomposition L κ → Prop) (hP : P emptyDecomp) : s0Decomp.HasLinks P := by
  intro α
  refine ⟨Empty, inferInstance, inferInstance, inferInstance, Empty, emptyDecomp, hP,
    fun x _ => ⟨{x}, isOpen_discrete _, rfl, ?_⟩⟩
  let uB := uniqueProd (Metric.ball (0 : EuclideanSpace ℝ (Fin 0)) 1) (OpenCone Empty)
  refine ⟨@Homeomorph.homeomorphOfUnique _ _ _ _ (Set.uniqueSingleton x) uB,
    (uB.uniq _).trans (uB.uniq _).symm, ⟨fun _ => iff_of_true rfl (openCone_empty_eq_apex _),
      fun _ => (), optionEmpty_injective _, fun _ => rfl⟩, ?_, fun β => β.elim⟩
  let _ := s0Decomp.chartedSpace (s0Decomp.strat x)
  exact ⟨fun _ => ⟨x, rfl⟩, fun _ => ⟨0, Metric.mem_ball_self one_pos⟩,
    fun _ => (mem_singleton_iff.1 (Subtype.prop _)).symm,
    fun _ hp => Subtype.ext (mem_singleton_iff.1 hp).symm, contMDiff_const, contMDiffOn_const⟩

/-- `S⁰` is a stratified set of dimension `< 1`. -/
theorem s0Decomp_isStratifiedDimLT_one : s0Decomp.IsStratifiedDimLT 1 :=
  ⟨fun _ => le_rfl, s0Decomp_hasLinks _ emptyDecomp_isStratifiedDimLT_zero⟩

/-- `∅` is a stratified set of dimension `< 1`. -/
theorem emptyDecomp_isStratifiedDimLT_one : emptyDecomp.IsStratifiedDimLT 1 :=
  ⟨fun a => a.elim, fun a => a.elim⟩

/-- Stratum `true` is the origin. -/
theorem lineStrat_eq_true_iff (x : E1) : lineStrat x = true ↔ x = 0 := by simp [lineStrat]

/-- Stratum `false` is the punctured line. -/
theorem lineStrat_eq_false_iff (x : E1) : lineStrat x = false ↔ x ≠ 0 := by simp [lineStrat]

/-- A homeomorphism onto `B × c_0(S⁰)` through `coneHomeo` is a cone trivialisation
along the origin. -/
theorem origin_isConeTrivialization {W : Set E1} {B : Type*} [TopologicalSpace B]
    (e : W ≃ₜ B × OpenCone S0)
    (he : ∀ w : W, ∃ hw : (w : E1) ∈ Metric.ball (0 : E1) 1, (e w).2 = coneHomeo ⟨w, hw⟩) :
    lineDecomp.IsConeTrivialization true s0Decomp e := by
  have h1 : ∀ w : W, lineStrat w = true ↔ (e w).2 = OpenCone.apex := fun w => by
    obtain ⟨hw, h⟩ := he w
    rw [h, coneHomeo_eq_apex_iff, lineStrat_eq_true_iff]
  refine ⟨h1, Option.isNone, fun a b h => ?_, fun w => ?_⟩
  · cases a <;> cases b <;> simp_all
  · refine Bool.eq_iff_iff.2 ((h1 w).trans ?_)
    rw [Option.isNone_iff_eq_none, strat_eq_none_iff]

/-- A homeomorphism from a subset of the punctured line onto `B × c_0(∅)` is a cone
trivialisation along the punctured line. -/
theorem punctured_isConeTrivialization {W : Set E1} {B : Type*} [TopologicalSpace B]
    (hW : ∀ w ∈ W, w ≠ 0) (e : W ≃ₜ B × OpenCone Empty) :
    lineDecomp.IsConeTrivialization false emptyDecomp e :=
  ⟨fun w => iff_of_true ((lineStrat_eq_false_iff _).2 (hW w w.2)) (openCone_empty_eq_apex _),
    fun _ => false, optionEmpty_injective _,
    fun w => (lineStrat_eq_false_iff _).2 (hW w w.2)⟩

/-- Signs are nonzero. -/
theorem sgn_ne_zero (l : S0) : sgn l ≠ 0 := by rcases l with _ | _ <;> norm_num [sgn]

/-- The sign is smooth on the `0`-manifold `S⁰`. -/
theorem contMDiff_sgn : ContMDiff (𝓡 0) 𝓘(ℝ, ℝ) ∞ sgn :=
  ContMDiff.sumElim contMDiff_const contMDiff_const

/-- Near a point `q ≠ 0` of `(-1, 1)`, the sign is constant and `|q| < 1`. -/
theorem eventually_coord (q : lineStrat ⁻¹' {false}) (hq : (q : E1) ∈ Metric.ball (0 : E1) 1) :
    ∀ᶠ q' : lineStrat ⁻¹' {false} in 𝓝 q, ((q' : E1) ∈ Metric.ball (0 : E1) 1) ∧
      (0 < (q' : E1) 0 ↔ 0 < (q : E1) 0) ∧ |(q' : E1) 0| = (if 0 < (q : E1) 0 then 1 else -1) *
        (q' : E1) 0 := by
  have hc : Continuous fun q' : lineStrat ⁻¹' {false} => (q' : E1) 0 := by fun_prop
  have hq0 : (q : E1) 0 ≠ 0 := fun h => (lineStrat_eq_false_iff _).1 q.2 ((eq_zero_iff_coord _).2 h)
  have hball : ∀ᶠ q' : lineStrat ⁻¹' {false} in 𝓝 q, (q' : E1) ∈ Metric.ball (0 : E1) 1 :=
    continuous_subtype_val.continuousAt.eventually (Metric.isOpen_ball.mem_nhds hq)
  rcases hq0.lt_or_gt with hneg | hpos
  · filter_upwards [hball, hc.continuousAt.eventually (gt_mem_nhds hneg)] with q' h1 h2
    simp [h1, hneg.not_gt, h2.not_gt, abs_of_neg h2]
  · filter_upwards [hball, hc.continuousAt.eventually (lt_mem_nhds hpos)] with q' h1 h2
    simp [h1, hpos, h2, abs_of_pos h2]

/-- A distinguished neighbourhood can be exhibited along a named stratum `α` of `x`. -/
theorem isDistinguishedNbhd_of_strat_eq {Y : Type u} [TopologicalSpace Y] {ι : Type v}
    (D : ManifoldDecomposition Y ι) {L : Type u} [TopologicalSpace L] {κ : Type v}
    (DL : ManifoldDecomposition L κ) {x : Y} {V : Set Y} {α : ι} (hα : D.strat x = α)
    (H :
      IsOpen V ∧ ∃ (hx : x ∈ V) (e : V ≃ₜ
        Metric.ball (0 : EuclideanSpace ℝ (Fin (D.dim α))) 1 × OpenCone L),
      e ⟨x, hx⟩ = (⟨0, Metric.mem_ball_self one_pos⟩, OpenCone.apex) ∧
        D.IsConeTrivialization α DL e ∧
        (letI := D.chartedSpace α
          ∃ (f : unitBall (D.dim α) → D.strat ⁻¹' {α})
            (g : D.strat ⁻¹' {α} → unitBall (D.dim α)),
            (∀ b, (f b : Y) = e.symm (⟨b, b.2⟩, OpenCone.apex)) ∧
            (∀ p : D.strat ⁻¹' {α}, (p : Y) ∈ V → f (g p) = p) ∧
            ContMDiff (𝓡 (D.dim α)) (𝓡 (D.dim α)) ∞ f ∧
            ContMDiffOn (𝓡 (D.dim α)) (𝓡 (D.dim α)) ∞ g {p | (p : Y) ∈ V}) ∧
        ∀ β, ∃ γ, letI := DL.chartedSpace β; letI := D.chartedSpace γ
          ∃ (f : unitBall (D.dim α) × DL.strat ⁻¹' {β} × unitIoo → D.strat ⁻¹' {γ})
            (g : D.strat ⁻¹' {γ} → unitBall (D.dim α) × DL.strat ⁻¹' {β} × unitIoo),
            (∀ p, (f p : Y) =
              e.symm (⟨p.1, p.1.2⟩, OpenCone.mk p.2.1 ⟨p.2.2, Ioo_subset_Ico_self p.2.2.2⟩)) ∧
            (∀ q : D.strat ⁻¹' {γ}, (q : Y) ∈ V → f (g q) = q) ∧
            ContMDiff ((𝓡 (D.dim α)).prod ((𝓡 (DL.dim β)).prod 𝓘(ℝ, ℝ)))
              (𝓡 (D.dim γ)) ∞ f ∧
            ContMDiffOn (𝓡 (D.dim γ)) ((𝓡 (D.dim α)).prod ((𝓡 (DL.dim β)).prod 𝓘(ℝ, ℝ)))
              ∞ g {q | (q : Y) ∈ V}) :
    D.IsDistinguishedNbhd DL x V := by
  subst hα; exact H

/-- The origin's distinguished neighbourhood `(-1, 1)`, with link `S⁰`. -/
theorem origin_isDistinguishedNbhd (x : E1) (hx : lineDecomp.strat x = true) :
    lineDecomp.IsDistinguishedNbhd s0Decomp x (Metric.ball 0 1) := by
  obtain rfl : x = 0 := (lineStrat_eq_true_iff x).1 hx
  refine isDistinguishedNbhd_of_strat_eq _ _ hx ?_
  let e : Metric.ball (0 : E1) 1 ≃ₜ
      Metric.ball (0 : EuclideanSpace ℝ (Fin (lineDecomp.dim true))) 1 × OpenCone S0 :=
    @pointProd _ _ _ _ _ _ uniqueBall0 coneHomeo
  refine ⟨Metric.isOpen_ball, Metric.mem_ball_self one_pos, e,
    Prod.ext (@Subsingleton.elim _ (@Unique.instSubsingleton _ uniqueBall0) _ _)
      ((coneHomeo_eq_apex_iff _).2 rfl),
    origin_isConeTrivialization e fun w => ⟨w.2, rfl⟩, ?_, fun β => ⟨false, ?_⟩⟩
  · let _ := lineDecomp.chartedSpace true
    exact ⟨fun _ => ⟨0, (lineStrat_eq_true_iff 0).2 rfl⟩,
      fun _ => ⟨0, Metric.mem_ball_self one_pos⟩,
      fun _ => rfl, fun _ _ => @Subsingleton.elim _ (@Unique.instSubsingleton _ uniqueOrigin) _ _,
      contMDiff_const, contMDiffOn_const⟩
  · let _ := s0Decomp.chartedSpace β
    let _ := lineDecomp.chartedSpace false
    refine ⟨fun p => ⟨ln (sgn p.2.1 * p.2.2), (lineStrat_eq_false_iff _).2 fun h => ?_⟩,
      fun q => (⟨0, Metric.mem_ball_self one_pos⟩,
        ⟨if 0 < (q : E1) 0 then Sum.inl () else Sum.inr (), rfl⟩,
        if h : |(q : E1) 0| < 1 then ⟨|(q : E1) 0|, abs_pos.2 fun h0 =>
            (lineStrat_eq_false_iff _).1 q.2 ((eq_zero_iff_coord _).2 h0), h⟩
          else ⟨1 / 2, by norm_num, by norm_num⟩), fun _ => rfl, fun q hq => ?_, ?_, ?_⟩
    · have := congrArg (· 0) h
      simp only [ln_apply, PiLp.zero_apply] at this
      exact (mul_ne_zero (sgn_ne_zero _) p.2.2.2.1.ne') this
    · have hq1 : |(q : E1) 0| < 1 := by rw [← norm_eq_abs_coord]; exact mem_ball_zero_iff.1 hq
      have hq0 : (q : E1) 0 ≠ 0 := fun h0 =>
        (lineStrat_eq_false_iff _).1 q.2 ((eq_zero_iff_coord _).2 h0)
      apply Subtype.ext
      simp only [dif_pos hq1]
      refine (congrArg ln ?_).trans (ln_coord (q : E1))
      split_ifs with hpos
      · simp [sgn, abs_of_pos hpos]
      · simp [sgn, abs_of_neg (lt_of_le_of_ne (not_lt.1 hpos) hq0)]
    · refine (ContMDiff.subtypeVal_comp_iff (I' := 𝓡 1) puncturedOpens _).1 ?_
      have h1 : ContMDiff ((𝓡 0).prod ((𝓡 0).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞
          (fun p : unitBall 0 × s0Opens β × unitIoo => sgn p.2.1 * p.2.2) :=
        ContMDiff.mul (contMDiff_sgn.comp (contMDiff_subtype_val.comp
          (contMDiff_fst.comp contMDiff_snd))) (contMDiff_subtype_val.comp
            (contMDiff_snd.comp contMDiff_snd))
      exact contDiff_ln.contMDiff.comp h1
    · intro q hq
      have hev := eventually_coord q hq
      refine ContMDiffAt.contMDiffWithinAt ?_
      refine ContMDiffAt.prodMk contMDiffAt_const (ContMDiffAt.prodMk ?_ ?_)
      · refine (contMDiffAt_const (c := (⟨if 0 < (q : E1) 0 then Sum.inl () else Sum.inr (), rfl⟩ :
          s0Decomp.strat ⁻¹' {β}))).congr_of_eventuallyEq ?_
        filter_upwards [hev] with q' h
        exact Subtype.ext (by simp only [h.2.1])
      · refine (ContMDiffAt.subtypeVal_comp_iff (I' := 𝓘(ℝ, ℝ)) unitIoo _ _).1 ?_
        have hs : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun q' : puncturedOpens =>
            (if 0 < (q : E1) 0 then 1 else -1) * (q' : E1) 0) q :=
          ((contDiff_const.mul contDiff_coord).contMDiff.comp contMDiff_subtype_val).contMDiffAt
        refine hs.congr_of_eventuallyEq ?_
        filter_upwards [hev] with q' h
        have h1 : |(q' : E1) 0| < 1 := by rw [← norm_eq_abs_coord]; exact mem_ball_zero_iff.1 h.1
        change ((if h : |(q' : E1) 0| < 1 then _ else _ : unitIoo) : ℝ) = _
        rw [dif_pos h1]
        exact h.2.2

/-- `B(x, ‖x‖)` misses the origin. -/
theorem ne_zero_of_mem_ball {x w : E1} (hw : w ∈ Metric.ball x ‖x‖) : w ≠ 0 := by
  rintro rfl; simp at hw

/-- The ball `B(x, ‖x‖)` around `x ≠ 0` is a copy of the unit ball. -/
def ballHomeo (x : E1) (hx : x ≠ 0) : Metric.ball x ‖x‖ ≃ₜ Metric.ball (0 : E1) 1 where
  toFun v := ⟨‖x‖⁻¹ • ((v : E1) - x), by
    have := v.2
    rw [Metric.mem_ball, dist_eq_norm] at this
    rw [mem_ball_zero_iff, norm_smul, norm_inv, norm_norm,
      inv_mul_lt_iff₀ (norm_pos_iff.2 hx), mul_one]
    exact this⟩
  invFun b := ⟨x + ‖x‖ • (b : E1), by
    have := mem_ball_zero_iff.1 b.2
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_norm]
    exact mul_lt_of_lt_one_right (norm_pos_iff.2 hx) this⟩
  left_inv v := Subtype.ext (by
    simp [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hx)])
  right_inv b := Subtype.ext (by
    simp [smul_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)])
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- A point `x ≠ 0` has the distinguished neighbourhood `B(x, ‖x‖)`, with link `∅`. -/
theorem punctured_isDistinguishedNbhd (x : E1) (hx : lineDecomp.strat x = false) :
    lineDecomp.IsDistinguishedNbhd emptyDecomp x (Metric.ball x ‖x‖) := by
  have hx0 : x ≠ 0 := (lineStrat_eq_false_iff x).1 hx
  refine isDistinguishedNbhd_of_strat_eq _ _ hx ?_
  let e : Metric.ball x ‖x‖ ≃ₜ
      Metric.ball (0 : EuclideanSpace ℝ (Fin (lineDecomp.dim false))) 1 × OpenCone Empty :=
    prodPoint (ballHomeo x hx0)
  refine ⟨Metric.isOpen_ball, Metric.mem_ball_self (norm_pos_iff.2 hx0), e,
    Prod.ext (Subtype.ext (by change ‖x‖⁻¹ • (x - x) = 0; simp)) (Subsingleton.elim _ _),
    punctured_isConeTrivialization (fun _ => ne_zero_of_mem_ball) e, ?_, fun β => β.elim⟩
  let _ := lineDecomp.chartedSpace false
  classical
  refine ⟨fun b => ⟨((ballHomeo x hx0).symm ⟨b.1, b.2⟩ : E1), (lineStrat_eq_false_iff _).2
      (ne_zero_of_mem_ball (Subtype.prop _))⟩,
    fun q => if h : (q : E1) ∈ Metric.ball x ‖x‖ then
        ⟨((ballHomeo x hx0 ⟨q, h⟩ : Metric.ball (0 : E1) 1) : E1), (ballHomeo x hx0 ⟨q, h⟩).2⟩
      else ⟨0, Metric.mem_ball_self one_pos⟩, fun _ => rfl, fun q hq => ?_, ?_, ?_⟩
  · apply Subtype.ext
    simp only [dif_pos hq]
    exact congrArg Subtype.val ((ballHomeo x hx0).symm_apply_apply ⟨q, hq⟩)
  · refine (ContMDiff.subtypeVal_comp_iff (I' := 𝓡 1) puncturedOpens _).1 ?_
    exact ((by fun_prop : ContDiff ℝ ∞ fun y : E1 => x + ‖x‖ • y).contMDiff.comp
      (contMDiff_subtype_val (I := 𝓡 1) (U := unitBall 1)) : _)
  · intro q hq
    refine ContMDiffAt.contMDiffWithinAt ?_
    refine (ContMDiffAt.subtypeVal_comp_iff (I' := 𝓡 1) (unitBall 1) _ _).1 ?_
    have hs : ContMDiffAt (𝓡 1) (𝓡 1) ∞ (fun q' : puncturedOpens =>
        ‖x‖⁻¹ • ((q' : E1) - x)) q :=
      ((by fun_prop : ContDiff ℝ ∞ fun y : E1 => ‖x‖⁻¹ • (y - x)).contMDiff.comp
        contMDiff_subtype_val).contMDiffAt
    refine hs.congr_of_eventuallyEq ?_
    filter_upwards [continuous_subtype_val.continuousAt.eventually
      (Metric.isOpen_ball.mem_nhds hq)] with q' h
    have h' : ((q' : E1)) ∈ Metric.ball x ‖x‖ := h
    change ((if h : _ then _ else _ : unitBall 1) : E1) = _
    exact congrArg Subtype.val (dif_pos h')

/-- Stratum preservation is two-directional: the origin of the line has no link whose
decomposition has two strata (such as `S⁰` split into its two points), since the stratum map
`σ : Option Bool → Bool` cannot be injective; the link's strata are the traces of those of `ℝ¹`.
Catalogue: nt-def-stratification-thom-mather-style. -/
theorem not_isDistinguishedNbhd_of_bool_link {L : Type} [TopologicalSpace L]
    (DL : ManifoldDecomposition L Bool) (V : Set E1) :
    ¬ lineDecomp.IsDistinguishedNbhd DL 0 V := by
  rintro ⟨-, -, e, -, ⟨-, σ, hσ, -⟩, -⟩
  have := Fintype.card_le_of_injective σ hσ
  simp at this

/-- The line stratified by the origin has links `S⁰` (at the origin) and `∅`. -/
theorem lineDecomp_hasLinks (P : ∀ {L : Type} [TopologicalSpace L] {κ : Type},
    ManifoldDecomposition L κ → Prop) (h0 : P emptyDecomp) (h1 : P s0Decomp) :
    lineDecomp.HasLinks P
  | true => ⟨S0, inferInstance, inferInstance, inferInstance, Unit, s0Decomp, h1,
      fun x hx => ⟨_, origin_isDistinguishedNbhd x hx⟩⟩
  | false => ⟨Empty, inferInstance, inferInstance, inferInstance, Empty, emptyDecomp, h0,
      fun x hx => ⟨_, punctured_isDistinguishedNbhd x hx⟩⟩

/-- The line stratified by the origin is a Thom–Mather stratification: the origin has the
distinguished neighbourhood `(-1, 1) ≅ B⁰ × c_0(S⁰)` (centre `0 ↦ (0, *)`, link `S⁰` with one
`0`-dimensional stratum), and `x ≠ 0` has `B(x, ‖x‖) ≅ B¹ × c_0(∅)`; both are smooth on strata.
Catalogue: nt-def-stratification-thom-mather-style. -/
theorem lineDecomp_isThomMather : lineDecomp.IsThomMather :=
  lineDecomp_hasLinks _ ⟨0, emptyDecomp_isStratifiedDimLT_zero⟩ ⟨1, s0Decomp_isStratifiedDimLT_one⟩

/-- The line stratified by the origin is a stratified set of dimension `< 2`: its strata have
dimension `≤ 1`, and its links `S⁰` and `∅` are stratified of dimension `< 1`.
Catalogue: nt-def-stratified-sets-defined-inductively. -/
theorem lineDecomp_isStratifiedDimLT_two : lineDecomp.IsStratifiedDimLT 2 :=
  ⟨fun | true => zero_le_one | false => le_rfl,
    lineDecomp_hasLinks _ emptyDecomp_isStratifiedDimLT_one s0Decomp_isStratifiedDimLT_one⟩

/-- A regular stratification is Thom–Mather: the link that is the bundle's fibre over `S_α` is
also the link of distinguished neighbourhoods of the points of `S_α`.
Catalogue: nt-def-regular-stratification. -/
theorem IsRegular.isThomMather {Y : Type u} [TopologicalSpace Y] {ι : Type v}
    {D : ManifoldDecomposition Y ι} (hD : D.IsRegular) : D.IsThomMather := by
  intro α
  obtain ⟨L, tL, cL, hL, κ, DL, hk, hV, -⟩ := hD α
  exact ⟨L, tL, cL, hL, κ, DL, hk, hV⟩

/-- The bundle conjunct of a regular stratification gives every point `x` of `S_α` a local cone
chart: the open set `W = T ∩ π⁻¹(O)` around `x` with a cone trivialisation along `α` onto
`(S_α ∩ O) × c_0(L)` taking `x` to `(x, *)` (openness from the continuity of `π` on `T`, the
centre from `π` fixing `S_α`).
Catalogue: nt-def-regular-stratification. -/
theorem IsRegular.exists_coneChart {Y : Type u} [TopologicalSpace Y] {ι : Type v}
    {D : ManifoldDecomposition Y ι} (hD : D.IsRegular) {x : Y} :
    ∃ (L : Type u) (_ : TopologicalSpace L) (κ : Type v) (DL : ManifoldDecomposition L κ)
      (W B : Set Y) (hxW : x ∈ W) (hxB : x ∈ B) (e : W ≃ₜ B × OpenCone L), IsOpen W ∧
      e ⟨x, hxW⟩ = (⟨x, hxB⟩, OpenCone.apex) ∧ D.IsConeTrivialization (D.strat x) DL e := by
  obtain ⟨L, tL, -, -, κ, DL, -, -, T, π, hT, hST, hπc, -, hfix, hloc⟩ := hD (D.strat x)
  obtain ⟨O, hO, hxO, e, he1, he⟩ := hloc x rfl
  have hxW : x ∈ T ∩ π ⁻¹' O := ⟨hST rfl, by rw [mem_preimage, hfix x rfl]; exact hxO⟩
  exact ⟨L, tL, κ, DL, T ∩ π ⁻¹' O, D.strat ⁻¹' {D.strat x} ∩ O, hxW, ⟨rfl, hxO⟩, e,
    hπc.isOpen_inter_preimage hT hO,
    Prod.ext (Subtype.ext ((he1 _).trans (hfix x rfl))) ((he.1 _).1 rfl), he⟩

/-- The line stratified by the origin is a regular stratification: over the origin the bundle is
`(-1, 1) ≅ {0} × c_0(S⁰)` with `π = 0`, over the punctured line it is `ℝ¹ ∖ 0 ≅ (ℝ¹ ∖ 0) × c_0(∅)`
with `π = id`.
Catalogue: nt-def-regular-stratification. -/
theorem lineDecomp_isRegular : lineDecomp.IsRegular := by
  refine fun
    | true => ⟨S0, inferInstance, inferInstance, inferInstance, Unit, s0Decomp,
        ⟨1, s0Decomp_isStratifiedDimLT_one⟩, fun x hx => ⟨_, origin_isDistinguishedNbhd x hx⟩,
        Metric.ball 0 1, fun _ => 0, Metric.isOpen_ball,
        fun y hy => ?_, continuousOn_const, fun _ _ => (lineStrat_eq_true_iff 0).2 rfl,
        fun y hy => ((lineStrat_eq_true_iff y).1 hy).symm, fun x _ => ⟨univ, isOpen_univ,
          mem_univ x, ?_⟩⟩
    | false => ⟨Empty, inferInstance, inferInstance, inferInstance, Empty, emptyDecomp,
        ⟨0, emptyDecomp_isStratifiedDimLT_zero⟩,
        fun x hx => ⟨_, punctured_isDistinguishedNbhd x hx⟩, lineStrat ⁻¹' {false}, id,
        puncturedOpens.isOpen, subset_rfl, continuousOn_id, fun _ h => h, fun _ _ => rfl, fun x _ => ⟨univ, isOpen_univ,
          mem_univ x, ?_⟩⟩
  · rw [(lineStrat_eq_true_iff y).1 hy]; exact Metric.mem_ball_self one_pos
  · have hW : (Metric.ball (0 : E1) 1 ∩ (fun _ : E1 => (0 : E1)) ⁻¹' univ) = Metric.ball 0 1 := by
      rw [preimage_univ, inter_univ]
    let _ : Unique (lineDecomp.strat ⁻¹' {true} ∩ univ : Set E1) :=
      ⟨⟨⟨0, (lineStrat_eq_true_iff 0).2 rfl, trivial⟩⟩, fun w =>
        Subtype.ext ((lineStrat_eq_true_iff _).1 w.2.1)⟩
    let e := pointProd (B := (lineDecomp.strat ⁻¹' {true} ∩ univ : Set E1))
      ((Homeomorph.setCongr hW).trans coneHomeo)
    exact ⟨e, fun w => (lineStrat_eq_true_iff _).1 (e w).1.2.1,
      origin_isConeTrivialization e fun w => ⟨w.2.1, rfl⟩⟩
  · let e : (lineStrat ⁻¹' {false} ∩ id ⁻¹' univ : Set E1) ≃ₜ
        (lineDecomp.strat ⁻¹' {false} ∩ univ : Set E1) × OpenCone Empty :=
      prodPoint (Homeomorph.refl _)
    exact ⟨e, fun _ => rfl,
      punctured_isConeTrivialization (fun w hw => (lineStrat_eq_false_iff w).1 hw.1) e⟩

end ThomMather.Sanity
