/-
Tests for conically smooth stratified spaces.
-/
import Canon.Topology.Stratified.Conical.Space
import Canon.Lemmas.FurtherTheory.ConicalFamilies.LineProduct
import Canon.Lemmas.Topology.Conical.EmptyLink
import Canon.Lemmas.Topology.Conical.Maps
import Canon.Lemmas.Topology.Conical.Examples
import Canon.Lemmas.Topology.Conical.GlobalChart
import Canon.Lemmas.Topology.Conical.Naturals
import Canon.Lemmas.Topology.Conical.Shear
import Canon.Lemmas.Topology.Conical.SmoothManifold
import Canon.Lemmas.Topology.Conical.Spiral
import Canon.Topology.Stratified.CZero.Sanity
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Tests for conically smooth stratified spaces and their atlases

* Examples: the empty space, each Euclidean space with a maximal atlas through its ball charts,
  each smooth manifold, finite sets, the half-line with its end and the line stratified at a point
  as cones on finite sets, the half-plane with its edge.
* An atlas in the sense of `IsConicallySmoothAtlas` on a space of rank `r` is the atlas of exactly
  one conically smooth stratified space, and every space has one; the rank is that of the poset.
* Properties: links are compact and of smaller rank; the images of the charts form a basis; every
  point lies on the cone-locus of a chart; transition maps are conically smooth with conically
  smooth inverses; a space with a single layer has empty links, its transition maps being smooth
  immersions.
* Non-examples: the line with the two global charts `p` and `p³`, the half-line with the radii
  `t` and `t²` at its end or `t` and `max(t, t²)`, which differ only by a corner away from the
  end, the plane with the angles `θ` and `θ + log r` at the origin, a map with a corner on or off
  the cone-locus, the empty set of charts, an atlas properly inside another, the rationals.
-/

noncomputable section

namespace Topology

namespace ConicalSpaceTest

open Set Filter OpenPartialHomeomorph ConicalLevel
open scoped NNReal Manifold ContDiff

/-! ### Examples -/

theorem exists_empty : ∃ X : ConicallySmoothStratifiedSpace,
    IsEmpty X.carrier ∧ X.rank = 0 ∧ X.charts = ∅ :=
  ⟨Conical.emptySpace, inferInstanceAs (IsEmpty PEmpty), rfl,
    haveI : IsEmpty Conical.emptySpace.toStratifiedSpace.carrier :=
      inferInstanceAs (IsEmpty PEmpty)
    ConicallySmoothStructure.charts_eq_empty _⟩

/-- The atlas of `ℝⁿ` containing the charts onto balls, with empty links. -/
theorem exists_euclidean (n : ℕ) : ∃ X : ConicallySmoothStratifiedSpace,
    X.toStratifiedSpace = StratifiedSpace.oneStratum (EuclideanSpace ℝ (Fin n)) ∧ X.rank = 1 ∧
      ∃ φ : EuclideanSpace ℝ (Fin n) → ℝ → BasicChart ConicallySmoothStructure X.toStratifiedSpace,
        (∀ c r, 0 < r → φ c r ∈ X.charts) ∧
        ∀ c r, 0 < r → (φ c r).dim = n ∧ IsEmpty (φ c r).link.carrier ∧
          HEq (range (φ c r).map) (Metric.ball c r) := by
  refine ⟨Conical.euclidean n, rfl, rfl,
    fun c r => BasicChart.mapStr (fun _ => toStructure 1) (Conical.ballChart n c r),
    fun c r hr => mem_image_of_mem _ ((Conical.exists_euclidean n).choose_spec ⟨c, r, hr, rfl⟩),
    fun c r hr => ⟨rfl, inferInstanceAs (IsEmpty PEmpty), heq_of_eq ?_⟩⟩
  show range (fun x : EuclideanSpace ℝ (Fin n) × OpenCone StratifiedSpace.empty.carrier =>
    univBall c r x.1) = Metric.ball c r
  rw [← Conical.range_univBall c hr]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    exact mem_range_self x.1
  · rintro _ ⟨p, rfl⟩
    exact ⟨(p, OpenCone.apex), rfl⟩

/-- A smooth manifold with one stratum, the charts of its smooth structure read on balls. -/
theorem exists_manifold (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [ParacompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] :
    ∃ X : ConicallySmoothStratifiedSpace,
      X.toStratifiedSpace = StratifiedSpace.oneStratum M ∧ X.rank = 1 ∧
        ∀ φ ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M, ∀ c r, 0 < r → Metric.ball c r ⊆ φ.target →
          ∃ τ ∈ X.charts, τ.dim = n ∧ IsEmpty τ.link.carrier ∧
            HEq (range τ.map) (φ.symm '' Metric.ball c r) := by
  obtain ⟨A, hA⟩ := Conical.exists_manifold n M
  refine ⟨⟨_, 1, A⟩, rfl, rfl, fun φ hφ c r hr h => ⟨_, ⟨_, hA ⟨φ, hφ, c, r, hr, h, rfl⟩, rfl⟩, rfl,
    inferInstanceAs (IsEmpty PEmpty), heq_of_eq ?_⟩⟩
  show range (fun x : EuclideanSpace ℝ (Fin n) × OpenCone PEmpty => φ.symm (univBall c r x.1)) = _
  rw [← Conical.range_univBall c hr, ← range_comp]
  ext x
  exact ⟨fun ⟨y, hy⟩ => ⟨y.1, hy⟩, fun ⟨p, hp⟩ => ⟨(p, OpenCone.apex), hp⟩⟩

/-- The cone on two points, the line stratified at a point: it has rank two, and a chart at the
cone point has dimension `0` and the two points as link. -/
theorem exists_line : ∃ X : ConicallySmoothStratifiedSpace,
    X.carrier = OpenCone Bool ∧ X.rank = 2 ∧
      ∃ φ ∈ X.charts, φ.dim = 0 ∧ φ.link.carrier = Bool ∧
        HEq (φ.map (0, OpenCone.apex)) (OpenCone.apex : OpenCone Bool) := by
  refine ⟨Conical.coneFiniteSet Bool, rfl, rfl,
    BasicChart.mapStr (fun _ => toStructure 2) (Conical.coneBallChart Bool 1),
    mem_image_of_mem _
      ((Conical.exists_coneFiniteSet Bool).choose_spec (Or.inl ⟨1, one_pos, rfl⟩)),
    rfl, rfl, heq_of_eq ?_⟩
  exact Conical.shrink_apex (1 : ℝ)

/-- The half-line with its end as a stratum. -/
theorem exists_halfLine : ∃ X : ConicallySmoothStratifiedSpace,
    X.carrier = OpenCone PUnit.{1} ∧ X.rank = 2 :=
  ⟨Conical.coneFiniteSet PUnit, rfl, rfl⟩

/-- The half-plane with its edge as a stratum.  At the edge it has a chart with the edge as
cone-locus and a point as link, and this stays a chart when every point is moved along the edge by
its distance from the edge. -/
theorem exists_halfPlane : ∃ (X : ConicallySmoothStratifiedSpace) (L : StratifiedSpace.{0})
    (a : ConicallySmoothStructure L)
    (f : EuclideanSpace ℝ (Fin 1) × OpenCone L.carrier → X.carrier),
    X.carrier = (ℝ × OpenCone PUnit.{1}) ∧ X.rank = 2 ∧ L.carrier = PUnit.{1} ∧
      (⟨1, L, a, f⟩ : BasicChart ConicallySmoothStructure X.toStratifiedSpace) ∈ X.charts ∧
      (⟨1, L, a, fun z => f (z.1 + (OpenCone.radius z.2 : ℝ) • EuclideanSpace.single 0 1, z.2)⟩ :
        BasicChart ConicallySmoothStructure X.toStratifiedSpace) ∈ X.charts := by
  have : ParacompactSpace (ℝ × (Conical.coneFiniteSet PUnit.{1}).carrier) :=
    ConicallySmoothStructure.paracompactSpace_prod_openCone
      (L := Conical.finiteStratifiedSpace PUnit.{1}) ℝ
  have h := FurtherTheory.mem_charts_lineProduct
    (Conical.identityChart_mem_coneFiniteSet PUnit.{1})
  exact ⟨FurtherTheory.lineProduct (Conical.coneFiniteSet PUnit.{1}), _, _, _, rfl, rfl, rfl, h,
    Conical.comp_shear_mem_charts _ h _⟩

/-! ### Atlases and structures -/

/-- The charts of a space form a conically smooth atlas. -/
theorem isConicallySmoothAtlas_charts (X : ConicallySmoothStratifiedSpace) :
    IsConicallySmoothAtlas X.toStratifiedSpace X.charts :=
  X.isConicallySmoothAtlas_charts

/-- A space whose poset has chains of every length: `ℕ` stratified by itself. -/
theorem exists_rank_eq_top : ∃ X : ConicallySmoothStratifiedSpace, X.carrier = ℕ ∧ X.rank = ⊤ :=
  let ⟨a, ha⟩ := exists_conicallySmoothStructure_orderedNaturals
  ⟨⟨orderedNaturals, a⟩, rfl, ha⟩

/-- Every atlas is the atlas of a space. -/
theorem exists_of_atlas {X : StratifiedSpace.{0}} {r : ℕ∞} (hr : X.HasRank r)
    {A : Set (BasicChart ConicallySmoothStructure X)} (hA : IsConicallySmoothAtlas X A) :
    ∃ a : ConicallySmoothStructure X, a.1 = r ∧ a.charts = A := by
  obtain ⟨hX, ⟨hA₁, hA₂, hA₃⟩, hmax⟩ := hA
  let u : BasicChart (upTo r).Str X → BasicChart ConicallySmoothStructure X :=
    BasicChart.mapStr fun _ => toStructure r
  have hlt : ∀ φ ∈ A, φ.str.1 < r := fun φ hφ => hr.lt_of_exists (hA₁ φ hφ).2.1
  have himage : u '' (u ⁻¹' A) = A := by
    refine image_preimage_eq_of_subset ?_
    rintro ⟨k, L, a, f⟩ hφ
    obtain ⟨b, rfl⟩ := exists_toStructure_eq r a (hlt _ hφ)
    exact ⟨⟨k, L, b, f⟩, rfl⟩
  have hpre : (upTo r).IsPreAtlas r X (u ⁻¹' A) := by
    refine ⟨fun φ hφ => (hA₁ _ hφ).1, fun φ _ => rank_lt_upTo r φ.str,
      fun φ hφ => (hA₁ _ hφ).2.2, ?_, fun φ hφ ψ hψ g hg =>
        (isSmoothOpenEmbedding_toStructure r _ _ _ _ g).1 (hA₃ _ hφ _ hψ g hg)⟩
    rw [← himage, image_image] at hA₂
    exact hA₂
  have hm : Maximal ((upTo r).IsPreAtlas r X) (u ⁻¹' A) := by
    refine ⟨hpre, fun B hB hAB φ hφ => ?_⟩
    have hle : A ⊆ u '' B := himage ▸ image_mono hAB
    refine hmax ⟨?_, ?_, ?_⟩ hle (mem_image_of_mem u hφ)
    · rintro _ ⟨ψ, hψ, rfl⟩
      refine ⟨hB.compactSpace ψ hψ, hr.exists_length_eq ?_, hB.isStratifiedOpenEmbedding ψ hψ⟩
      show (toStructure r ψ.str).1 < r
      rw [fst_toStructure]
      exact rank_lt_upTo r ψ.str
    · rw [image_image]
      exact hB.isTopologicalBasis
    · rintro _ ⟨ψ, hψ, rfl⟩ _ ⟨χ, hχ, rfl⟩ g hg
      exact (isSmoothOpenEmbedding_toStructure r _ _ _ _ g).2 (hB.transition ψ hψ χ hχ g hg)
  exact ⟨⟨r, ⟨u ⁻¹' A, hr, hX, hm⟩⟩, rfl, himage⟩

/-- A space is its stratified space and its atlas. -/
theorem eq_of_charts_eq {X : StratifiedSpace.{0}} (a b : ConicallySmoothStructure X)
    (h : a.charts = b.charts) :
    (⟨X, a⟩ : ConicallySmoothStratifiedSpace) = ⟨X, b⟩ := by
  obtain ⟨r, A⟩ := a
  obtain ⟨r', B⟩ := b
  obtain rfl : r = r' := A.hasRank.unique B.hasRank
  have hinj : Function.Injective (BasicChart.mapStr (Str := (upTo r).Str)
      (Str' := ConicallySmoothStructure) (X := X) fun _ => toStructure r) :=
    BasicChart.mapStr_injective fun _ => toStructure_injective r
  obtain rfl : A = B := Subtype.ext (image_injective.2 hinj h)
  rfl

/-- The rank is the number of layers of the poset. -/
theorem hasRank (X : ConicallySmoothStratifiedSpace) :
    X.toStratifiedSpace.HasRank X.rank :=
  X.str.2.hasRank

/-! ### Properties -/

theorem isCZeroStratified (X : ConicallySmoothStratifiedSpace) :
    IsCZeroStratified X.toStratifiedSpace :=
  X.isConicallySmoothAtlas_charts.1

theorem compactSpace_link (X : ConicallySmoothStratifiedSpace) :
    ∀ φ ∈ X.charts, CompactSpace φ.link.carrier :=
  fun _ hφ => X.str.compactSpace_link hφ

theorem rank_link_lt (X : ConicallySmoothStratifiedSpace) :
    ∀ φ ∈ X.charts, φ.str.1 < X.rank :=
  fun _ hφ => X.str.rank_lt_of_mem hφ

theorem isOpenEmbedding_chart (X : ConicallySmoothStratifiedSpace) :
    ∀ φ ∈ X.charts, IsOpenEmbedding φ.map :=
  fun _ hφ => X.str.isOpenEmbedding_map hφ

/-- Inside every neighbourhood of every point is a chart having the point as its origin. -/
theorem exists_centred_chart (X : ConicallySmoothStratifiedSpace) {x : X.carrier}
    {N : Set X.carrier} (hN : IsOpen N) (hx : x ∈ N) :
    ∃ φ ∈ X.charts, φ.map (0, OpenCone.apex) = x ∧ range φ.map ⊆ N := by
  obtain ⟨τ, hτ, p, rfl⟩ := X.str.exists_locus_chart x
  exact X.str.exists_chart_subset hτ p hN hx

/-- The cone-locus of a chart is one stratum, and the other points of the chart are in others. -/
theorem chart_locus_iff (X : ConicallySmoothStratifiedSpace) :
    ∀ φ ∈ X.charts, ∀ p, ∀ z : EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier,
      X.toStratifiedSpace.strat (φ.map z) = X.toStratifiedSpace.strat (φ.map (p, OpenCone.apex)) ↔
        z.2 = OpenCone.apex := by
  intro φ hφ p z
  obtain ⟨-, F, hF, hinj⟩ := X.str.isStratifiedOpenEmbedding_map hφ
  have := X.str.compactSpace_link hφ
  rw [← hF, F.comm, F.comm]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h' := hinj (mem_range_self z) (mem_range_self (p, OpenCone.apex)) h
    exact (StratifiedSpace.openCone_strat_eq_bot_iff φ.link z.2).1 h'
  · obtain ⟨q, c⟩ := z
    subst h
    rfl

/-- A transition map is conically smooth, and so is its inverse on the image. -/
theorem transition (X : ConicallySmoothStratifiedSpace) :
    ∀ φ ∈ X.charts, ∀ ψ ∈ X.charts, ∀ g, ψ.map ∘ g = φ.map →
      conicallySmoothLevel.IsSmoothOpenEmbedding φ.str ψ.str (EuclideanSpace ℝ (Fin φ.dim))
        (EuclideanSpace ℝ (Fin ψ.dim)) g :=
  fun _ hφ _ hψ g hg => X.str.transition hφ hψ g hg

/-- With one layer the links are empty. -/
theorem isEmpty_link_of_rank_le_one (X : ConicallySmoothStratifiedSpace) (h : X.rank ≤ 1) :
    ∀ φ ∈ X.charts, IsEmpty φ.link.carrier :=
  fun φ hφ => φ.str.isEmpty_of_lt_one ((rank_link_lt X φ hφ).trans_le h)

/-- The transition maps of a space with one layer are smooth. -/
theorem contDiff_transition (X : ConicallySmoothStratifiedSpace) (h : X.rank ≤ 1) :
    ∀ φ ∈ X.charts, ∀ ψ ∈ X.charts, ∀ g, ψ.map ∘ g = φ.map →
      ContDiff ℝ (⊤ : ℕ∞) fun p => (g (p, OpenCone.apex)).1 := by
  intro φ hφ ψ hψ g hg
  have := isEmpty_link_of_rank_le_one X h φ hφ
  have := isEmpty_link_of_rank_le_one X h ψ hψ
  refine contDiffOn_univ.1 ?_
  simpa using contDiffOn_of_smoothOn isOpen_univ (transition X φ hφ ψ hψ g hg).2.1

/-- The transition maps of a space with one layer are immersions, as their inverses are smooth. -/
theorem injective_fderiv_transition (X : ConicallySmoothStratifiedSpace) (h : X.rank ≤ 1) :
    ∀ φ ∈ X.charts, ∀ ψ ∈ X.charts, ∀ g, ψ.map ∘ g = φ.map → ∀ p,
      Function.Injective (fderiv ℝ (fun q => (g (q, OpenCone.apex)).1) p) := by
  intro φ hφ ψ hψ g hg p
  have := isEmpty_link_of_rank_le_one X h φ hφ
  have := isEmpty_link_of_rank_le_one X h ψ hψ
  obtain ⟨hemb, -, hinv⟩ := transition X φ hφ ψ hψ g hg
  have : Nonempty (EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier) := ⟨(0, OpenCone.apex)⟩
  have hleft := Function.leftInverse_invFun hemb.injective
  have hh := contDiffOn_of_smoothOn hemb.isOpen_range (hinv _ hleft)
  have hapex : ∀ q, ((g (q, OpenCone.apex)).1, (OpenCone.apex : OpenCone ψ.link.carrier)) =
      g (q, OpenCone.apex) := fun q => Prod.ext rfl (Subsingleton.elim _ _)
  have hd := (hh.contDiffAt ((hemb.isOpen_range.preimage
    (continuous_id.prodMk continuous_const)).mem_nhds (x := (g (p, OpenCone.apex)).1)
      ⟨(p, OpenCone.apex), (hapex p).symm⟩)).differentiableAt (by simp)
  have hcomp := hd.hasFDerivAt.comp p
    ((contDiff_transition X h φ hφ ψ hψ g hg).differentiable (by simp) p).hasFDerivAt
  have hid : (fun q => (Function.invFun g (q, OpenCone.apex)).1) ∘
      (fun q => (g (q, OpenCone.apex)).1) = id := funext fun q => by
    rw [Function.comp_apply, hapex, hleft]
    rfl
  rw [hid] at hcomp
  exact Function.LeftInverse.injective fun v =>
    DFunLike.congr_fun (hcomp.unique (hasFDerivAt_id p)) v

/-- The line has an atlas. -/
theorem exists_atlas_line :
    ∃ A, IsConicallySmoothAtlas (StratifiedSpace.oneStratum (EuclideanSpace ℝ (Fin 1))) A :=
  ⟨_, (Conical.euclidean 1).isConicallySmoothAtlas_charts⟩

/-- The line has an atlas with no other atlas inside it. -/
theorem exists_rigid :
    ∃ A, IsConicallySmoothAtlas (StratifiedSpace.oneStratum (EuclideanSpace ℝ (Fin 1))) A ∧
      ∀ B, IsConicallySmoothAtlas (StratifiedSpace.oneStratum (EuclideanSpace ℝ (Fin 1))) B →
        B ⊆ A → B = A :=
  ⟨_, (Conical.euclidean 1).isConicallySmoothAtlas_charts, fun _ hB h =>
    h.antisymm (hB.2.2 (Conical.euclidean 1).isConicallySmoothAtlas_charts.2.1 h)⟩

/-- The line has a structure with no other structure's charts inside its own. -/
theorem exists_rigid_structure :
    ∃ a : ConicallySmoothStructure (StratifiedSpace.oneStratum (EuclideanSpace ℝ (Fin 1))),
      ∀ b : ConicallySmoothStructure (StratifiedSpace.oneStratum (EuclideanSpace ℝ (Fin 1))),
        b.charts ⊆ a.charts → b.charts = a.charts :=
  ⟨(Conical.euclidean 1).str, fun b h =>
    h.antisymm (b.isConicallySmoothAtlas_charts.2.2
      (Conical.euclidean 1).isConicallySmoothAtlas_charts.2.1 h)⟩

/-! ### Non-examples -/

/-- An atlas is maximal. -/
theorem eq_of_subset {X : StratifiedSpace.{0}}
    {A B : Set (BasicChart ConicallySmoothStructure X)} (hA : IsConicallySmoothAtlas X A)
    (hB : IsConicallySmoothAtlas X B) (h : A ⊆ B) : A = B :=
  h.antisymm (hA.2.2 hB.2.1 h)

theorem not_atlas_empty_set :
    ¬ IsConicallySmoothAtlas (StratifiedSpace.oneStratum ℝ) ∅ := by
  intro h
  obtain ⟨_, ⟨φ, hφ, -⟩, -⟩ := h.2.1.2.1.exists_subset_of_mem_open (mem_univ (0 : ℝ)) isOpen_univ
  exact hφ

theorem not_rat (A : Set (BasicChart ConicallySmoothStructure (StratifiedSpace.oneStratum ℚ))) :
    ¬ IsConicallySmoothAtlas (StratifiedSpace.oneStratum ℚ) A :=
  fun h => IsCZeroStratified.not_rat h.1

/-- The identity chart of the line. -/
abbrev lineChart : BasicChart ConicallySmoothStructure
    (StratifiedSpace.oneStratum (EuclideanSpace ℝ (Fin 1))) :=
  ⟨1, StratifiedSpace.empty, Conical.emptySpace.str, fun x => x.1⟩

/-- The chart `p ↦ p³` of the line. -/
abbrev cubeChart : BasicChart ConicallySmoothStructure
    (StratifiedSpace.oneStratum (EuclideanSpace ℝ (Fin 1))) :=
  ⟨1, StratifiedSpace.empty, Conical.emptySpace.str, fun x => (x.1 0) ^ 2 • x.1⟩

theorem isOpenEmbedding_cubeChart : IsOpenEmbedding cubeChart.map := by
  have hmono : StrictMono fun t : ℝ => t ^ 3 := Odd.strictMono_pow (by decide)
  have hsurj : Function.Surjective fun t : ℝ => t ^ 3 := by
    refine (continuous_pow 3).surjective (tendsto_pow_atTop three_ne_zero) ?_
    have h : Tendsto (fun t : ℝ => -(-t) ^ 3) atBot atBot :=
      tendsto_neg_atTop_atBot.comp
        ((tendsto_pow_atTop three_ne_zero).comp tendsto_neg_atBot_atTop)
    exact h.congr fun t => by ring
  let c : ℝ ≃ₜ ℝ := (StrictMono.orderIsoOfSurjective _ hmono hsurj).toHomeomorph
  let e : (EuclideanSpace ℝ (Fin 1)) ≃ₜ ℝ :=
    (EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans (Homeomorph.funUnique (Fin 1) ℝ)
  have he : (fun p : EuclideanSpace ℝ (Fin 1) => (p 0) ^ 2 • p) = e.symm ∘ c ∘ e := by
    funext p
    refine e.injective ?_
    rw [Function.comp_apply, Function.comp_apply, Homeomorph.apply_symm_apply]
    show ((p 0) ^ 2 • p) 0 = (p 0) ^ 3
    simp only [PiLp.smul_apply, smul_eq_mul]
    ring
  have : IsOpenEmbedding fun p : (EuclideanSpace ℝ (Fin 1)) => (p 0) ^ 2 • p :=
    he ▸ (e.trans (c.trans e.symm)).isOpenEmbedding
  exact this.comp (Homeomorph.prodUnique _ _).isOpenEmbedding

/-- No atlas of the line has both the identity and `p ↦ p³`, although both are homeomorphisms. -/
theorem not_cube (A : Set (BasicChart ConicallySmoothStructure
      (StratifiedSpace.oneStratum (EuclideanSpace ℝ (Fin 1)))))
    (hA : IsConicallySmoothAtlas (StratifiedSpace.oneStratum (EuclideanSpace ℝ (Fin 1))) A) :
    ¬ (lineChart ∈ A ∧ cubeChart ∈ A) := by
  rintro ⟨h₁, h₂⟩
  let g : (EuclideanSpace ℝ (Fin 1)) × OpenCone StratifiedSpace.empty.carrier →
      (EuclideanSpace ℝ (Fin 1)) × OpenCone StratifiedSpace.empty.carrier :=
    fun x => ((x.1 0) ^ 2 • x.1, OpenCone.apex)
  obtain ⟨hemb, -, hinv⟩ := hA.2.1.2.2 _ h₂ _ h₁ g rfl
  have : Nonempty ((EuclideanSpace ℝ (Fin 1)) × OpenCone StratifiedSpace.empty.carrier) := ⟨(0, OpenCone.apex)⟩
  have hleft := Function.leftInverse_invFun hemb.injective
  have hh := contDiffOn_of_smoothOn hemb.isOpen_range (hinv _ hleft)
  let h : (EuclideanSpace ℝ (Fin 1)) → (EuclideanSpace ℝ (Fin 1)) := fun q => (Function.invFun g (q, OpenCone.apex)).1
  let f : (EuclideanSpace ℝ (Fin 1)) → (EuclideanSpace ℝ (Fin 1)) := fun p => (p 0) ^ 2 • p
  have hf0 : f 0 = 0 := by simp [f]
  have hid : h ∘ f = id := funext fun p => congrArg Prod.fst (hleft (p, OpenCone.apex))
  have hmem : (0 : (EuclideanSpace ℝ (Fin 1))) ∈ {p | (p, OpenCone.apex) ∈ range g} :=
    ⟨(0, OpenCone.apex), Prod.ext hf0 rfl⟩
  have hd : DifferentiableAt ℝ h (f 0) := hf0.symm ▸ (hh.contDiffAt
    ((hemb.isOpen_range.preimage (continuous_id.prodMk continuous_const)).mem_nhds hmem)
    ).differentiableAt (by simp)
  have hc : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 1) => (p 0) ^ 2) (0 : (EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ) 0 := by
    have := ((EuclideanSpace.proj (0 : Fin 1) : (EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ).hasFDerivAt (x := 0)).pow 2
    simpa using this
  have hf : HasFDerivAt f (0 : (EuclideanSpace ℝ (Fin 1)) →L[ℝ] (EuclideanSpace ℝ (Fin 1))) 0 := by
    exact (hc.smul (hasFDerivAt_id (0 : (EuclideanSpace ℝ (Fin 1))))).congr_fderiv
      (ContinuousLinearMap.ext fun v => by simp)
  have hcomp := hd.hasFDerivAt.comp 0 hf
  rw [hid, ContinuousLinearMap.comp_zero] at hcomp
  have heq := DFunLike.congr_fun (hcomp.unique (hasFDerivAt_id 0))
    (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  simpa using congrArg (fun p : EuclideanSpace ℝ (Fin 1) => p 0) heq

/-- No space on the line has both the identity and `p ↦ p³` among its charts. -/
theorem not_cube_space :
    ¬ ∃ (a : ConicallySmoothStructure (StratifiedSpace.oneStratum (EuclideanSpace ℝ (Fin 1))))
      (s : ConicallySmoothStructure StratifiedSpace.empty.{0}),
      (⟨1, StratifiedSpace.empty, s, fun x => x.1⟩ : BasicChart ConicallySmoothStructure
          (StratifiedSpace.oneStratum (EuclideanSpace ℝ (Fin 1)))) ∈
          (⟨_, a⟩ : ConicallySmoothStratifiedSpace).charts ∧
        (⟨1, StratifiedSpace.empty, s, fun x => (x.1 0) ^ 2 • x.1⟩ :
          BasicChart ConicallySmoothStructure
            (StratifiedSpace.oneStratum (EuclideanSpace ℝ (Fin 1)))) ∈
          (⟨_, a⟩ : ConicallySmoothStratifiedSpace).charts := fun ⟨a, t, ht⟩ => by
  have : IsEmpty StratifiedSpace.empty.{0}.carrier := inferInstanceAs (IsEmpty PEmpty)
  obtain rfl : t = Conical.emptySpace.str := by
    have h := eq_of_charts_eq t Conical.emptySpace.str
      ((ConicallySmoothStructure.charts_eq_empty t).trans
        (ConicallySmoothStructure.charts_eq_empty _).symm)
    injection h with _ h'
  exact not_cube _ (isConicallySmoothAtlas_charts ⟨_, a⟩) ht

/-- The identity chart of the half-line at its end, the link a point. -/
abbrev endChart : BasicChart ConicallySmoothStructure
    (Conical.finiteStratifiedSpace PUnit.{1}).openCone :=
  ⟨0, Conical.finiteStratifiedSpace PUnit.{1}, (Conical.finiteSet PUnit.{1}).str, fun x => x.2⟩

/-- The chart `t ↦ t²` of the half-line at its end. -/
abbrev squareChart : BasicChart ConicallySmoothStructure
    (Conical.finiteStratifiedSpace PUnit.{1}).openCone :=
  ⟨0, Conical.finiteStratifiedSpace PUnit.{1}, (Conical.finiteSet PUnit.{1}).str,
    fun x => OpenCone.mk (OpenCone.radius x.2 ^ 2) PUnit.unit⟩

/-- At the end of the half-line the radii `t` and `t²` belong to no common atlas: the transition
map, rescaled along the cone-locus, has no limit. -/
theorem not_square (A : Set (BasicChart ConicallySmoothStructure
      (Conical.finiteStratifiedSpace PUnit.{1}).openCone))
    (hA : IsConicallySmoothAtlas (Conical.finiteStratifiedSpace PUnit.{1}).openCone A) :
    ¬ (endChart ∈ A ∧ squareChart ∈ A) := by
  rintro ⟨h₁, h₂⟩
  let g : EuclideanSpace ℝ (Fin 0) × OpenCone PUnit.{1} →
      EuclideanSpace ℝ (Fin 0) × OpenCone PUnit.{1} :=
    fun z => (z.1, OpenCone.mk (NNReal.sqrt (OpenCone.radius z.2)) PUnit.unit)
  have hg : squareChart.map ∘ g = endChart.map := funext fun z => by
    show OpenCone.mk (OpenCone.radius (OpenCone.mk (NNReal.sqrt (OpenCone.radius z.2))
      (PUnit.unit : PUnit.{1})) ^ 2) PUnit.unit = z.2
    rw [OpenCone.radius_mk, NNReal.sq_sqrt]
    rcases OpenCone.eq_apex_or_eq_mk z.2 with h | ⟨t, u, -, h⟩ <;> rw [h]
    · exact OpenCone.mk_eq_apex_iff.2 OpenCone.radius_apex
    · rw [OpenCone.radius_mk]
  obtain ⟨W, hW, h0W, hk⟩ := (hA.2.1.2.2 _ h₁ _ h₂ g hg).2.1.exists_along 0 (mem_univ _)
    (OpenCone.mk_eq_apex_iff.2
      (show NNReal.sqrt (OpenCone.radius (OpenCone.apex : OpenCone PUnit.{1})) = 0 by simp))
  obtain ⟨-, -, Dg, -, hD⟩ := hk 1
  let x : (EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 0)) × OpenCone PUnit.{1} :=
    ((0, 0), OpenCone.mk 1 PUnit.unit)
  obtain ⟨-, hlim⟩ := hD x ⟨mem_univ _, h0W⟩
  have hι : Tendsto (fun t : ℝ≥0 => (t, x)) (nhdsWithin 0 (Ioi 0))
      (nhdsWithin (0, x) {q | 0 < q.1 ∧ (q.2.1.1, (OpenCone.apex : OpenCone PUnit.{1})) ∈ univ ∩ W ∧
        coneRay q ∈ univ ∩ W}) := by
    have h₃ : Tendsto (fun t : ℝ≥0 => (t, x)) (nhdsWithin 0 (Ioi 0)) (nhds (0, x)) :=
      ((continuous_id.prodMk continuous_const).tendsto' _ _ rfl).mono_left nhdsWithin_le_nhds
    refine tendsto_nhdsWithin_iff.2 ⟨h₃, ?_⟩
    filter_upwards [self_mem_nhdsWithin,
      ((tendsto_coneRay x).comp h₃).eventually_mem (hW.mem_nhds h0W)] with t ht htW
    exact ⟨ht, ⟨mem_univ _, h0W⟩, mem_univ _, htW⟩
  have hrad := ((NNReal.continuous_coe.comp (OpenCone.continuous_radius.comp continuous_snd)).tendsto
    _).comp (hlim.comp hι)
  let M : ℝ := OpenCone.radius (Dg x).2 + 1
  have hev := hrad.eventually (eventually_lt_nhds (show _ < M from lt_add_one _))
  have hsmall : ∀ᶠ t : ℝ≥0 in nhdsWithin 0 (Ioi 0), M ^ 2 * (t : ℝ) < 1 :=
    (((continuous_const.mul NNReal.continuous_coe).tendsto' (0 : ℝ≥0) 0 (by simp)).mono_left
      nhdsWithin_le_nhds).eventually (eventually_lt_nhds one_pos)
  obtain ⟨t, ht, hlt, ht'⟩ :=
    ((eventually_mem_nhdsWithin (a := (0 : ℝ≥0)) (s := Ioi 0)).and (hev.and hsmall)).exists
  have ht0 : (0 : ℝ) < t := NNReal.coe_pos.2 ht
  have hlt' : (OpenCone.radius (coneQuotient g (t, x)).2 : ℝ) < M := hlt
  simp only [coneQuotient, coneRay, x, g, OpenCone.radius_scale, OpenCone.radius_mk, mul_one,
    NNReal.coe_mul, NNReal.coe_inv, Real.coe_sqrt] at hlt'
  rw [inv_mul_lt_iff₀ ht0] at hlt'
  have h2 : (t : ℝ) < (t * M) ^ 2 := by
    rw [← Real.sq_sqrt ht0.le]
    calc Real.sqrt t ^ 2 < (t * M) ^ 2 := by
          gcongr
      _ = _ := by rw [Real.sq_sqrt ht0.le]
  nlinarith

/-- Conical smoothness looks along the cone-locus: on the line `p ↦ |p|` is not smooth. -/
theorem not_smoothOn_abs (Y : ConicallySmoothStratifiedSpace) (hY : IsEmpty Y.carrier) :
    ¬ conicallySmoothLevel.SmoothOn Y.str Y.str (EuclideanSpace ℝ (Fin 1))
      (EuclideanSpace ℝ (Fin 1)) univ
      (fun z => (|z.1 0| • EuclideanSpace.single (0 : Fin 1) (1 : ℝ), OpenCone.apex)) := by
  intro h
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  let B : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  have hs := contDiffOn_univ.1 (by simpa using contDiffOn_of_smoothOn isOpen_univ h)
  have hd : ContDiff ℝ (⊤ : ℕ∞) fun q : ℝ =>
      B (|(L q) 0| • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) :=
    B.contDiff.comp (hs.comp L.contDiff)
  exact not_differentiableAt_abs_zero
    (((hd.differentiable (by simp)).differentiableAt (x := (0 : ℝ))).congr_of_eventuallyEq
      (Eventually.of_forall fun q => by simp [B, L]))

/-- Conical smoothness looks off the cone-locus too: the radius `max(t, t²)` is the identity near
the apex and has a corner at `t = 1`. -/
theorem not_smoothOn_corner (Y : ConicallySmoothStratifiedSpace) (hY : Nonempty Y.carrier) :
    ¬ conicallySmoothLevel.SmoothOn Y.str Y.str (EuclideanSpace ℝ (Fin 0))
      (EuclideanSpace ℝ (Fin 0)) univ
      (fun z => (z.1, OpenCone.scale (max 1 (OpenCone.radius z.2)) z.2)) := by
  intro h
  obtain ⟨y⟩ := hY
  obtain ⟨φ, hφ, -, -⟩ := exists_centred_chart Y isOpen_univ (mem_univ y)
  let H : (EuclideanSpace ℝ (Fin 0) × ℝ × EuclideanSpace ℝ (Fin φ.dim)) ×
        OpenCone φ.link.carrier →
      (EuclideanSpace ℝ (Fin 0) × ℝ × EuclideanSpace ℝ (Fin φ.dim)) ×
        OpenCone φ.link.carrier :=
    fun x => ((x.1.1, x.1.2.1 + max x.1.2.1 0, x.1.2.2), x.2)
  have hH : ∀ x, φ.coneChart (EuclideanSpace ℝ (Fin 0)) (H x) =
      ((φ.coneChart (EuclideanSpace ℝ (Fin 0)) x).1,
        OpenCone.scale (max 1 (OpenCone.radius (φ.coneChart (EuclideanSpace ℝ (Fin 0)) x).2))
          (φ.coneChart (EuclideanSpace ℝ (Fin 0)) x).2) := fun x => by
    refine Prod.ext rfl ?_
    show OpenCone.mk _ _ = OpenCone.scale (max 1 (OpenCone.radius (OpenCone.mk _ _)))
      (OpenCone.mk _ _)
    rw [OpenCone.radius_mk, OpenCone.scale_mk]
    congr 1
    refine NNReal.eq ?_
    simp only [H, NNReal.coe_mul, NNReal.coe_max, NNReal.coe_one,
      Real.coe_toNNReal _ (Real.exp_pos _).le]
    rw [Real.exp_add, Real.exp_monotone.map_max, Real.exp_zero, max_comm (1 : ℝ), mul_comm]
  rw [ConicalLevel.SmoothOn.eq_1] at h
  have hφs := h.2.2.1 φ hφ
  rw [ConicalLevel.SmoothOn.eq_1] at hφs
  have hHH := hφs.2.2.2 φ hφ H fun x _ => hH x
  let x₀ : EuclideanSpace ℝ (Fin 0) × ℝ × EuclideanSpace ℝ (Fin φ.dim) := 0
  have hx₀ : ∀ x : (EuclideanSpace ℝ (Fin 0) × ℝ × EuclideanSpace ℝ (Fin φ.dim)) ×
      OpenCone φ.link.carrier, x ∈ φ.coneChart (EuclideanSpace ℝ (Fin 0)) ⁻¹' univ ∩
        ((fun z => (z.1, OpenCone.scale (max 1 (OpenCone.radius z.2)) z.2)) ∘
          φ.coneChart (EuclideanSpace ℝ (Fin 0))) ⁻¹'
            range (φ.coneChart (EuclideanSpace ℝ (Fin 0))) :=
    fun x => ⟨mem_univ _, H x, hH x⟩
  rw [ConicalLevel.SmoothOn.eq_1] at hHH
  obtain ⟨W, hW, h0W, hk⟩ := hHH.2.1 x₀ (hx₀ _) rfl
  obtain ⟨-, -, D, hD, hlim⟩ := hk 1
  let u : ℝ → EuclideanSpace ℝ (Fin 0) × ℝ × EuclideanSpace ℝ (Fin φ.dim) := fun q => (0, q, 0)
  let d : ℝ → ℝ := fun q => (D ((u q, u 1), OpenCone.apex)).1.2.2.1
  have hu : Continuous u := continuous_const.prodMk (continuous_id.prodMk continuous_const)
  have hu0 : u 0 = x₀ := rfl
  have hev : ∀ᶠ q in nhds (0 : ℝ), (u q, (OpenCone.apex : OpenCone φ.link.carrier)) ∈ W :=
    ((hu.prodMk continuous_const).tendsto 0).eventually (hW.mem_nhds (hu0 ▸ h0W))
  have hcont : ContinuousAt d 0 := by
    have hin : ∀ q, (u q, (OpenCone.apex : OpenCone φ.link.carrier)) ∈ W →
        ((u q, u 1), (OpenCone.apex : OpenCone φ.link.carrier)) ∈
          {x | (x.1.1, OpenCone.apex) ∈ _ ∩ W} := fun q hq => ⟨hx₀ _, hq⟩
    have hc : ContinuousOn (fun q => (D ((u q, u 1), OpenCone.apex)).1.2.2.1)
        {q | (u q, (OpenCone.apex : OpenCone φ.link.carrier)) ∈ W} :=
      (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_fst)))
        |>.comp_continuousOn (ContinuousOn.comp hD (((hu.prodMk continuous_const).prodMk
          continuous_const).continuousOn) hin)
    exact hc.continuousAt hev
  have hq : ∀ q, (u q, (OpenCone.apex : OpenCone φ.link.carrier)) ∈ W →
      Tendsto (fun t : ℝ≥0 => ((t : ℝ))⁻¹ * ((q + (t : ℝ) + max (q + (t : ℝ)) 0) - (q + max q 0)))
        (nhdsWithin 0 (Ioi 0)) (nhds (d q)) := fun q hqW => by
    have hl := ((continuous_fst.comp (continuous_snd.comp continuous_fst)).tendsto _).comp
      (hlim ((u q, u 1), OpenCone.apex) ⟨hx₀ _, hqW⟩).2
    refine (hl.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩ : Tendsto (fun t : ℝ≥0 =>
      (t, ((u q, u 1), (OpenCone.apex : OpenCone φ.link.carrier)))) _ _)).congr fun t => ?_
    · exact ((continuous_id.prodMk continuous_const).tendsto' _ _ rfl).mono_left
        nhdsWithin_le_nhds
    · have hc : Tendsto (fun t : ℝ≥0 => (u (q + (t : ℝ)), (OpenCone.apex : OpenCone φ.link.carrier)))
          (nhdsWithin 0 (Ioi 0)) (nhds (u q, OpenCone.apex)) := by
        refine ((hu.comp (continuous_const.add NNReal.continuous_coe)).prodMk
          continuous_const).tendsto' 0 _ (by simp) |>.mono_left nhdsWithin_le_nhds
      filter_upwards [eventually_mem_nhdsWithin, hc.eventually_mem (hW.mem_nhds hqW)] with t ht htW
      refine ⟨ht, ⟨hx₀ _, hqW⟩, hx₀ _, ?_⟩
      simpa [coneRay, u] using htW
    · simp [coneQuotient, coneRay, H, u]
  have hleft : ∀ᶠ q in nhdsWithin (0 : ℝ) (Iio 0), d q = 1 := by
    filter_upwards [eventually_mem_nhdsWithin, nhdsWithin_le_nhds hev] with q hq0 hqW
    have hq0' : q < 0 := hq0
    refine tendsto_nhds_unique (hq q hqW) (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      ((NNReal.continuous_coe.tendsto 0).eventually (eventually_lt_nhds (neg_pos.2 hq0')))]
      with t ht ht'
    have ht0 : (0 : ℝ) < t := NNReal.coe_pos.2 ht
    have hlt : (t : ℝ) < -q := ht'
    rw [max_eq_right hq0'.le, max_eq_right (show q + (t : ℝ) ≤ 0 by linarith)]
    field_simp
    ring
  have hzero : d 0 = 2 := by
    refine tendsto_nhds_unique (hq 0 (hu0 ▸ h0W)) (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : (0 : ℝ) < t := NNReal.coe_pos.2 ht
    rw [zero_add, max_self, max_eq_left ht0.le]
    field_simp
    ring
  have := tendsto_nhds_unique ((tendsto_const_nhds (x := (1 : ℝ))).congr'
    (hleft.mono fun _ h => h.symm)) (hcont.tendsto.mono_left nhdsWithin_le_nhds)
  rw [hzero] at this
  norm_num at this

/-- The chart `t ↦ max(t, t²)` of the half-line at its end. -/
abbrev cornerChart : BasicChart ConicallySmoothStructure
    (Conical.finiteStratifiedSpace PUnit.{1}).openCone :=
  ⟨0, Conical.finiteStratifiedSpace PUnit.{1}, (Conical.finiteSet PUnit.{1}).str,
    fun x => OpenCone.scale (max 1 (OpenCone.radius x.2)) x.2⟩

/-- The radii `t` and `max(t, t²)` of the half-line agree near its end and belong to no common
atlas. -/
theorem not_corner (A : Set (BasicChart ConicallySmoothStructure
      (Conical.finiteStratifiedSpace PUnit.{1}).openCone))
    (hA : IsConicallySmoothAtlas (Conical.finiteStratifiedSpace PUnit.{1}).openCone A) :
    ¬ (endChart ∈ A ∧ cornerChart ∈ A) := by
  rintro ⟨h₁, h₂⟩
  exact not_smoothOn_corner (Conical.finiteSet PUnit.{1}) ⟨(PUnit.unit : PUnit.{1})⟩
    (hA.2.1.2.2 _ h₂ _ h₁ _ rfl).2.1

/-- No space on the half-line has both radii `t` and `max(t, t²)` at its end. -/
theorem not_corner_space :
    ¬ ∃ X : ConicallySmoothStructure (Conical.finiteStratifiedSpace PUnit.{1}).openCone,
      endChart ∈ (⟨_, X⟩ : ConicallySmoothStratifiedSpace).charts ∧
        cornerChart ∈ (⟨_, X⟩ : ConicallySmoothStratifiedSpace).charts := fun ⟨X, hX⟩ =>
  not_corner _ (isConicallySmoothAtlas_charts ⟨_, X⟩) hX

instance : CompactSpace (StratifiedSpace.oneStratum Circle).carrier :=
  inferInstanceAs (CompactSpace Circle)

/-- Along the cone-locus the direction must have a limit as well as the radius: on the plane,
stratified at the origin, the turn `r e^{iθ} ↦ r e^{i(θ + log r)}` is not `C^1` there. -/
theorem not_conicallyContDiffAlong_spiral :
    ¬ ConicallyContDiffAlong 1 (EuclideanSpace ℝ (Fin 0)) (EuclideanSpace ℝ (Fin 0)) univ
      fun z => (z.1, OpenCone.spiral z.2) :=
  Conical.not_conicallyContDiffAlong_spiral _ isOpen_univ (mem_univ _)

/-- The identity chart of the cone over the circle, the plane with the origin as a stratum. -/
abbrev planeChart (a : ConicallySmoothStructure (StratifiedSpace.oneStratum Circle)) :
    BasicChart ConicallySmoothStructure (StratifiedSpace.oneStratum Circle).openCone :=
  ⟨0, StratifiedSpace.oneStratum Circle, a, fun x => x.2⟩

/-- The chart `r e^{iθ} ↦ r e^{i(θ + log r)}` of the plane at the origin. -/
abbrev spiralChart (a : ConicallySmoothStructure (StratifiedSpace.oneStratum Circle)) :
    BasicChart ConicallySmoothStructure (StratifiedSpace.oneStratum Circle).openCone :=
  ⟨0, StratifiedSpace.oneStratum Circle, a, fun x => OpenCone.spiral x.2⟩

/-- The circle has a structure, so there are such charts. -/
theorem exists_structure_circle :
    Nonempty (ConicallySmoothStructure (StratifiedSpace.oneStratum Circle)) :=
  ⟨1, (Conical.exists_manifold 1 Circle).choose⟩

/-- At the origin of the plane the angles `θ` and `θ + log r` belong to no common atlas. -/
theorem not_spiral (a : ConicallySmoothStructure (StratifiedSpace.oneStratum Circle))
    (A : Set (BasicChart ConicallySmoothStructure (StratifiedSpace.oneStratum Circle).openCone))
    (hA : IsConicallySmoothAtlas (StratifiedSpace.oneStratum Circle).openCone A) :
    ¬ (planeChart a ∈ A ∧ spiralChart a ∈ A) := fun ⟨h₁, h₂⟩ =>
  Conical.not_smoothOn_spiral a a (EuclideanSpace ℝ (Fin 0))
    (hA.2.1.2.2 _ h₂ _ h₁ (fun z => (z.1, OpenCone.spiral z.2)) rfl).2.1

end ConicalSpaceTest

end Topology

end
