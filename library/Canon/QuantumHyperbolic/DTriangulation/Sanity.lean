/-
Tests of charged D-triangulations.
-/
import Canon.QuantumHyperbolic.DTriangulation
import Canon.Lemmas.SpineCalculus.CocycleCharges
import Canon.Lemmas.SpineCalculus.DTriangulation.LinkDegree
import Canon.Lemmas.SpineCalculus.DoubledSphere
import Canon.Lemmas.SpineCalculus.MoveVec
import Canon.Lemmas.SpineCalculus.Pentachoron.DTriangulation
import Canon.Lemmas.SpineCalculus.QHExamples.Circles
import Canon.Lemmas.SpineCalculus.QHExamples.EdgeVector
import Canon.Lemmas.SpineCalculus.QHExamples.KleinMonodromy
import Canon.Lemmas.SpineCalculus.QHExamples.PointwiseConjugate
import Canon.Lemmas.SpineCalculus.QHExamples.SquareLink
import Canon.Lemmas.SpineCalculus.QHExamples.TameLinks
import Canon.Lemmas.TuraevViro.GluedTetrahedra
import Canon.Lemmas.Knot.StandardTube
import Canon.Lemmas.Knot.TubeNeighbourhood
import Canon.Knot.Tame
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Tactic.FinCases

/-!
# Tests of charged D-triangulations

The empty set, a great circle and two levels of circles are tame links; a point, two touching
circles, infinitely many circles and a circle without tube are not. The tubes may be open solid
tori as well.  In the 3-sphere the connected tame links are the tame knots.  The 3-sphere with a
square has a charged D-triangulation by two tetrahedra.  On the doubled tetrahedron the identity
orders form a branching, coboundaries are cocycles that represent the trivial character, and the
charge `1` on one pair of opposite edges is integral for the square complementary to that pair;
changed data fail.

Where the gluing maps have order four a cocycle follows them, and data that satisfy the rule on
every face of every tetrahedron alone are no cocycle.  Eight tetrahedra with a map to the circle
have a cocycle that is not a coboundary, an integral charge, and values with the totals of a
charge that are odd along a loop around the circle.  The edges off the link of an integral charge
are as many as the tetrahedra, so no charged D-triangulation has a charge without link; in each the
charge has total `0` exactly around the distinguished edges and is even along normal loops.  At the
least vertex the values are the products along the path of edges through the other vertices, and
idealizability can be read in any lifts; a cocycle that is full at another base point has a
conjugate that is idealizable at `0`, with the same triangulation, branching and charge.
Six tetrahedra with one vertex and a map to a quotient of the plane have a cocycle in the class of
a representation of non-abelian image, and that cocycle is not in the class of the trivial one.
One element conjugates the values of a represented cochain on all loops of edges at a vertex, so two
translation representations that are conjugate loop by loop do not share a cocycle.  The identity
orders are a branching of those six tetrahedra but not of the turned double, and in every
D-triangulation the distinguished edges lie on the link and meet every vertex.  Where the link is
tame every tetrahedron is embedded and every vertex is an end of exactly two distinguished edges.
The triangulation and the charge determine the link; a charged D-triangulation of a tame link has
as many edges as vertices and tetrahedra together; and on coherently oriented tetrahedra adding
multiples of the vector `w(e)` of an edge to the charge gives charged D-triangulations again.  On
the boundary of the 4-simplex this vector is `(1, -1, 1, 1, 0, 1)` at an edge of valence three.
-/

namespace QuantumHyperbolic.DTriangulationTest

open TuraevViro Topology SpineCalculus

/-- The empty set is a tame link. -/
theorem isTameLink_empty {M : Type*} [TopologicalSpace M] : IsTameLink (∅ : Set M) :=
  ⟨0, fun i => i.elim0, fun i => i.elim0, Set.iUnion_of_empty _, fun i => i.elim0⟩

/-- A point is not a tame link. -/
theorem not_isTameLink_singleton {M : Type*} [TopologicalSpace M] (p : M) :
    ¬ IsTameLink ({p} : Set M) := by
  rintro ⟨n, K, -, hU, hK⟩
  obtain ⟨i, hi⟩ : ∃ i, p ∈ K i := Set.mem_iUnion.1 (hU ▸ Set.mem_singleton p)
  obtain ⟨ν, hν⟩ := hK i
  have h : ∀ z : Circle, ν (z, ⟨0, Metric.mem_closedBall_self zero_le_one⟩) = p := fun z => by
    have hm : ν (z, ⟨0, Metric.mem_closedBall_self zero_le_one⟩) ∈ K i := hν.2.1 ▸ ⟨_, rfl, rfl⟩
    have hs : ν (z, ⟨0, Metric.mem_closedBall_self zero_le_one⟩) ∈ ⋃ j, K j :=
      Set.mem_iUnion.2 ⟨i, hm⟩
    rwa [hU] at hs
  have he := congrArg Prod.fst
    (hν.1.injective ((h 1).trans (h (Circle.exp Real.pi)).symm))
  have hc := congrArg (fun z : Circle => (z : ℂ)) he
  simp [Complex.exp_pi_mul_I] at hc
  norm_num at hc

/-- The origin is not a tame link of the line. -/
theorem not_isTameLink_origin : ¬ IsTameLink ({0} : Set ℝ) :=
  not_isTameLink_singleton 0

/-- The empty set is a tame link of the line. -/
theorem isTameLink_empty_real : IsTameLink (∅ : Set ℝ) :=
  isTameLink_empty

/-- A great circle of the 3-sphere is a tame link with one component. -/
theorem isTameLink_greatCircle : IsTameLink (Knot.sphereTube '' {p | (p.2 : ℂ) = 0}) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  refine ⟨1, fun _ => Knot.sphereTube '' {p | (p.2 : ℂ) = 0},
    fun i j h => absurd (Subsingleton.elim i j) h,
    Set.iUnion_const _, fun _ => ⟨Knot.sphereTube, Knot.IsTube.of_isEmbedding
      (Knot.continuous_sphereTube.isClosedEmbedding Knot.injective_sphereTube).isEmbedding rfl⟩⟩

/-- Two circles at different levels are a tame link that is not connected. -/
theorem isTameLink_two_circles :
    IsTameLink (Circles.level 0 ∪ Circles.level 1) ∧
      ¬ IsPreconnected (Circles.level 0 ∪ Circles.level 1) := by
  refine ⟨⟨2, fun i => Circles.level i, fun i j h => Circles.disjoint_level fun e => h (Fin.ext e),
    ?_, fun i => ⟨_, Circles.isTube_circleAt _⟩⟩, Circles.not_isPreconnected_levels⟩
  ext p
  simp [Fin.exists_fin_two]

/-- A tame link of a Hausdorff space is compact. -/
theorem isCompact_tameLink {M : Type*} [TopologicalSpace M] {L : Set M} (h : IsTameLink L) :
    IsCompact L := by
  obtain ⟨n, K, -, hU, hK⟩ := h
  exact hU ▸ isCompact_iUnion fun i => Circles.isCompact_of_isTube (hK i).choose_spec

/-- Infinitely many separated circles are no tame link. -/
theorem not_isTameLink_levels : ¬ IsTameLink (⋃ m, Circles.level m) := fun h =>
  Circles.not_isBounded_levels (isCompact_tameLink h).isBounded

/-- A connected tame link has one component. -/
theorem exists_isTube_of_connected {M : Type*} [TopologicalSpace M] [T2Space M] {L : Set M}
    (h : IsTameLink L) (hc : IsConnected L) : ∃ ν, Knot.IsTube L ν := by
  obtain ⟨n, K, hd, rfl, hK⟩ := h
  obtain ⟨p, hp⟩ := hc.nonempty
  obtain ⟨i, -⟩ := Set.mem_iUnion.1 hp
  have hall : ∀ j, j = i := fun j => Circles.eq_of_isPreconnected_iUnion
    (fun k => (Circles.isCompact_of_isTube (hK k).choose_spec).isClosed)
    (fun k => Circles.nonempty_of_isTube (hK k).choose_spec) hd hc.isPreconnected j i
  rw [show (⋃ j, K j) = K i from Set.Subset.antisymm (Set.iUnion_subset fun j => by rw [hall j])
    (Set.subset_iUnion K i)]
  exact hK i

/-- Two circles that touch are no tame link, although each of them has a tube. -/
theorem not_isTameLink_touching : ¬ IsTameLink Circles.touching := fun h => by
  have hp : Circles.touchPoint ∈ Circles.touching :=
    Or.inl (Circles.mem_circleAt.2 (by simp [Circles.touchPoint]))
  obtain ⟨ν, hν⟩ := exists_isTube_of_connected h ⟨⟨_, hp⟩, Circles.isPreconnected_touching⟩
  exact Circles.not_isPreconnected_touching_diff (Circles.isPreconnected_diff_of_isTube hν hp)

/-- The core of a slice of `(S¹ × D²) × ℚ`, around which a solid torus is injected, has no tube
and is no tame link: the image of a tube is a neighbourhood. -/
theorem not_isTameLink_slice : ¬ IsTameLink Circles.sliceCore := by
  rintro ⟨n, K, -, hU, hK⟩
  rcases isEmpty_or_nonempty (Fin n) with hn | ⟨⟨i⟩⟩
  · have hm : (((1, ⟨0, Metric.mem_closedBall_self zero_le_one⟩), 0) : Circles.Slices) ∈
        Circles.sliceCore := ⟨_, rfl, rfl⟩
    rw [← hU, Set.iUnion_of_empty] at hm
    exact hm
  · obtain ⟨ν, hν⟩ := hK i
    exact Circles.not_isTube_slice (hU ▸ Set.subset_iUnion K i) ν hν

section OpenTubes

open Metric

variable {s t : Set ℂ} {r : ℝ} (h : ∀ w ∈ s, (r : ℂ) * w ∈ t)

/-- The solid torus over `s` shrunk by the factor `r` into that over `t`. -/
def shrink (p : Circle × s) : Circle × t :=
  (p.1, ⟨r * p.2, h _ p.2.2⟩)

/-- Shrinking embeds one solid torus in another. -/
theorem isEmbedding_shrink (hr : (r : ℂ) ≠ 0) : IsEmbedding (shrink h) :=
  IsEmbedding.id.prodMap (g := fun w : s => (⟨r * w, h _ w.2⟩ : t)) <|
    .of_comp (by fun_prop) continuous_subtype_val
      ((Homeomorph.mulLeft₀ (r : ℂ) hr).isEmbedding.comp .subtypeVal)

/-- A shrunk solid torus has the same core. -/
theorem shrink_image_core (h0 : 0 ∈ s) :
    shrink h '' {p | (p.2 : ℂ) = 0} = {p | (p.2 : ℂ) = 0} := by
  ext ⟨z, w⟩
  constructor
  · rintro ⟨p, hp, he⟩
    exact he ▸ mul_eq_zero_of_right _ hp
  · exact fun hw => ⟨(z, ⟨0, h0⟩), rfl, Prod.ext rfl (Subtype.ext ((mul_zero _).trans hw.symm))⟩

/-- A point of the solid torus over `t` lies in the shrunk one when its disc coordinate does. -/
theorem mem_range_shrink (hr : (r : ℂ) ≠ 0) {p : Circle × t} (hp : (p.2 : ℂ) / r ∈ s) :
    p ∈ Set.range (shrink h) :=
  ⟨(p.1, ⟨_, hp⟩), Prod.ext rfl (Subtype.ext (mul_div_cancel₀ _ hr))⟩

/-- The tubes may be open solid tori: a tame link is a finite disjoint union of cores of open
embeddings of `S¹` times the open disc. -/
theorem isTameLink_iff_exists_isOpenEmbedding {M : Type*} [TopologicalSpace M] {L : Set M} :
    IsTameLink L ↔ ∃ (n : ℕ) (K : Fin n → Set M), Pairwise (fun i j => Disjoint (K i) (K j)) ∧
      (⋃ i, K i) = L ∧ ∀ i, ∃ f : Circle × ball (0 : ℂ) 1 → M,
        IsOpenEmbedding f ∧ f '' {p | (p.2 : ℂ) = 0} = K i := by
  have ho {A : Set ℂ} (r : ℝ) : IsOpen {p : Circle × A | ‖(p.2 : ℂ)‖ < r} :=
    isOpen_lt (by fun_prop) continuous_const
  refine exists_congr fun n => exists_congr fun K => and_congr_right fun _ => and_congr_right
    fun _ => forall_congr' fun i => ⟨?_, ?_⟩
  · rintro ⟨ν, hν, hK, hn⟩
    obtain ⟨U, hU, hKU, hUν⟩ := mem_nhdsSet_iff_exists.1 hn
    obtain ⟨a, b, -, hb, hua, h0b, hab⟩ := generalized_tube_lemma
      (isCompact_univ (X := Circle))
      (isCompact_singleton (x := (⟨0, mem_closedBall_self zero_le_one⟩ : closedBall (0 : ℂ) 1)))
      (hU.preimage hν.continuous) <| by
        rintro ⟨z, w⟩ ⟨-, rfl⟩
        exact hKU (hK ▸ ⟨_, rfl, rfl⟩)
    obtain ⟨ε, hε, hεb⟩ := Metric.isOpen_iff.1 hb _ (h0b rfl)
    obtain ⟨r, hr, hrε, hr1⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ ε ∧ r ≤ 1 :=
      ⟨min ε 1, lt_min hε one_pos, min_le_left _ _, min_le_right _ _⟩
    have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
    have hn (w : ℂ) : ‖(r : ℂ) * w‖ = r * ‖w‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    have h : ∀ w ∈ ball (0 : ℂ) 1, (r : ℂ) * w ∈ closedBall (0 : ℂ) 1 := fun w hw => by
      rw [mem_closedBall_zero_iff, hn]
      exact mul_le_one₀ hr1 (norm_nonneg _) (mem_ball_zero_iff.1 hw).le
    refine ⟨ν ∘ shrink h, ⟨hν.comp (isEmbedding_shrink h hr0), ?_⟩, ?_⟩
    · obtain ⟨O, hO, hOr⟩ := hν.isInducing.isOpen_iff.1 (ho r)
      convert hO.inter hU
      ext x
      constructor
      · rintro ⟨p, rfl⟩
        have hp : ‖((shrink h p).2 : ℂ)‖ < r :=
          (hn _).trans_lt (mul_lt_of_lt_one_right hr (mem_ball_zero_iff.1 p.2.2))
        exact ⟨hOr.superset hp, hab ⟨hua trivial, hεb (mem_ball_zero_iff.2 (hp.trans_le hrε))⟩⟩
      · rintro ⟨hxO, hxU⟩
        obtain ⟨p, rfl⟩ := hUν hxU
        have hp : ‖(p.2 : ℂ)‖ < r := hOr.subset hxO
        obtain ⟨q, rfl⟩ := mem_range_shrink h hr0 (p := p) <| by
          rwa [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le,
            div_lt_one hr]
        exact ⟨q, rfl⟩
    · rw [Set.image_comp, shrink_image_core h (mem_ball_self one_pos), hK]
  · rintro ⟨f, hf, hK⟩
    have hr : ((1 / 2 : ℝ) : ℂ) ≠ 0 := by norm_num
    have h : ∀ w ∈ closedBall (0 : ℂ) 1, ((1 / 2 : ℝ) : ℂ) * w ∈ ball (0 : ℂ) 1 := fun w hw => by
      rw [mem_closedBall_zero_iff] at hw
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
      linarith
    refine ⟨f ∘ shrink h, hf.isEmbedding.comp (isEmbedding_shrink h hr), ?_,
      mem_nhdsSet_iff_exists.2 ⟨f '' {p | ‖(p.2 : ℂ)‖ < 1 / 2}, hf.isOpenMap _ (ho _), ?_, ?_⟩⟩
    · rw [Set.image_comp, shrink_image_core h (mem_closedBall_self zero_le_one), hK]
    · rw [← hK]
      refine Set.image_mono fun p hp => ?_
      simp [show (p.2 : ℂ) = 0 from hp]
    · rintro _ ⟨p, hp, rfl⟩
      obtain ⟨q, rfl⟩ := mem_range_shrink h hr (p := p) <| by
        rw [mem_closedBall_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg (by norm_num),
          div_le_one (by norm_num)]
        exact le_of_lt hp
      exact ⟨q, rfl⟩

end OpenTubes

/-- In the 3-sphere a connected subset is a tame link exactly when it is a tame knot. -/
theorem isTameLink_iff_isTame {K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hc : IsConnected K) : IsTameLink K ↔ Knot.IsTame K :=
  ⟨fun h => exists_isTube_of_connected h hc,
    fun h => ⟨1, fun _ => K, fun _ _ hij => absurd (Subsingleton.elim _ _) hij, Set.iUnion_const _,
      fun _ => h⟩⟩

/-- A tame knot of the 3-sphere is a tame link. -/
theorem isTameLink_of_isTame {K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (h : Knot.IsTame K) : IsTameLink K :=
  ⟨1, fun _ => K, fun _ _ hij => absurd (Subsingleton.elim _ _) hij, Set.iUnion_const _,
    fun _ => h⟩

/-- The curves of a tame link given by parametrisations make a tame link. -/
theorem isTameLink_iUnion_curves {l : ℕ}
    {γ : Fin l → ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (h : Knot.IsTameLink γ) :
    IsTameLink (⋃ i, Set.range (γ i)) :=
  SpineCalculus.isTameLink_iUnion_range h

/-- The 3-sphere has a charged D-triangulation of a non-empty link with trivial character. -/
theorem exists_dTriangulation_sphere :
    ∃ (L : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), L.Nonempty ∧
      Nonempty (DTriangulation _ L (1 : FundamentalGroup _ x₀ →* PSL2)) :=
  ⟨DoubledSphere.link, corner DoubledSphere.tri DoubledSphere.not_ideal false 0,
    ⟨_, DoubledSphere.corner_mem_link false 0⟩, ⟨DoubledSphere.dTriangulation _⟩⟩

/-- In every D-triangulation the cocycle is not trivial on the edges from a least vertex. -/
theorem z_ne_one {W : Type*} [TopologicalSpace W] {L : Set W} {x₀ : W}
    {ρ : FundamentalGroup W x₀ →* PSL2} (T : DTriangulation W L ρ) (t : T.tri.Tet) {j : Fin 4}
    (hj : j ≠ 0) : T.z t ((T.rank t).symm 0) ((T.rank t).symm j) ≠ 1 := by
  intro h
  have h1 : T.z t ((T.rank t).symm 0) ((T.rank t).symm 0) = 1 := by
    have := T.isCocycle.1 t ((T.rank t).symm 0) ((T.rank t).symm 0) ((T.rank t).symm 0)
    simpa using this
  refine T.full t j 0 hj ?_
  rw [h, h1]
  simp [det2, mul_comm]

/-- The images of `0` are in `ℂ`: no value on an edge from a least vertex is `x ↦ -1 / x`, which
sends `0` to `∞`. -/
theorem z_ne_inversion {W : Type} [TopologicalSpace W] {L : Set W} {x₀ : W}
    {ρ : FundamentalGroup W x₀ →* PSL2} (T : DecoratedTriangulation W L ρ) (t : T.tri.Tet)
    (j : Fin 4) (M : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (hM : (M : Matrix (Fin 2) (Fin 2) ℂ) = !![0, 1; -1, 0]) :
    T.z t ((T.rank t).symm 0) ((T.rank t).symm j) ≠ QuotientGroup.mk M := by
  intro h
  obtain ⟨c, -, e⟩ := DoubledSphere.exists_moveVec_mk M ![(0 : ℂ), 1]
  refine T.ne_infty t j ?_
  rw [h, e, hM]
  simp

/-- No value on an edge from a least vertex has a lift with lower right entry `0`: it would send
`0` to `∞`, whatever its inverse does. -/
theorem z_ne_lowerRight_zero {W : Type} [TopologicalSpace W] {L : Set W} {x₀ : W}
    {ρ : FundamentalGroup W x₀ →* PSL2} (T : DecoratedTriangulation W L ρ) (t : T.tri.Tet)
    (j : Fin 4) (M : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (hM : (M : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 0) :
    T.z t ((T.rank t).symm 0) ((T.rank t).symm j) ≠ QuotientGroup.mk M := by
  intro h
  obtain ⟨c, -, e⟩ := DoubledSphere.exists_moveVec_mk M ![(0 : ℂ), 1]
  refine T.ne_infty t j ?_
  rw [h, e]
  simp [Matrix.mulVec, dotProduct, hM]

/-- Every point of a distinguished edge lies on the link. -/
theorem edgePath_mem_link {W : Type} [TopologicalSpace W] {L : Set W} {x₀ : W}
    {ρ : FundamentalGroup W x₀ →* PSL2} (T : DecoratedTriangulation W L ρ) (t : T.tri.Tet)
    (a b : Fin 4) (hab : ({a, b} : Finset (Fin 4)).card = 2)
    (he : T.tri.edge t ⟨{a, b}, hab⟩ ∈ T.H) :
    Set.range (edgePath T.tri T.not_ideal t a b) ⊆ L := by
  intro p hp
  rw [T.link_eq]
  exact ⟨t, a, b, hab, he, hp⟩

/-- A D-triangulation needs no charge: the doubled tetrahedron with the square is one, and any
integral charge on it makes it a charged one, with the same cocycle. -/
theorem exists_decoratedTriangulation_sphere :
    ∃ T : DecoratedTriangulation DoubledSphere.S3 DoubledSphere.link
      (1 : FundamentalGroup DoubledSphere.S3 (corner DoubledSphere.tri DoubledSphere.not_ideal
        false 0) →* PSL2),
      ∀ c, IsIntegralCharge T.tri T.H c →
        ∃ C : DTriangulation DoubledSphere.S3 DoubledSphere.link _,
          C.toDecoratedTriangulation = T :=
  ⟨(DoubledSphere.dTriangulation _).toDecoratedTriangulation, fun c hc =>
    ⟨{ (DoubledSphere.dTriangulation _).toDecoratedTriangulation with
        charge := c, isIntegralCharge := hc }, rfl⟩⟩

/-- No D-triangulation has an empty link, even without a charge. -/
theorem isEmpty_decoratedTriangulation_empty {W : Type} [TopologicalSpace W] {x₀ : W}
    {ρ : FundamentalGroup W x₀ →* PSL2} : IsEmpty (DecoratedTriangulation W (∅ : Set W) ρ) :=
  ⟨fun T => by
    obtain ⟨⟨t, -⟩, -⟩ := Quot.exists_rep (T.tri.homeo.symm x₀)
    exact T.corner_mem t 0⟩

/-- The four vertices of every tetrahedron of a D-triangulation are four points of the space. -/
theorem corner_injective {W : Type} [TopologicalSpace W] {L : Set W} {x₀ : W}
    {ρ : FundamentalGroup W x₀ →* PSL2} (T : DTriangulation W L ρ) (t : T.tri.Tet) :
    (Set.range (corner T.tri T.not_ideal t)).ncard = 4 := by
  rw [Set.ncard_range_of_injective fun a b h => by
    by_contra hne; exact T.corner_ne t a b hne h, Nat.card_fin]

/-- Without distinguished edges the link is empty. -/
theorem link_eq_empty {W : Type} [TopologicalSpace W] {L : Set W} {x₀ : W}
    {ρ : FundamentalGroup W x₀ →* PSL2} (T : DTriangulation W L ρ) (h : T.H = ∅) : L = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun p hp => ?_
  rw [T.link_eq] at hp
  obtain ⟨t, a, b, hab, he, -⟩ := hp
  simp [h] at he

/-- The link of a D-triangulation is not empty, the vertices lying on it. -/
theorem link_nonempty {W : Type} [TopologicalSpace W] {L : Set W} {x₀ : W}
    {ρ : FundamentalGroup W x₀ →* PSL2} (T : DTriangulation W L ρ) : L.Nonempty := by
  obtain ⟨⟨t, -⟩, -⟩ := Quot.exists_rep (T.tri.homeo.symm x₀)
  exact ⟨_, T.corner_mem t 0⟩

/-- The least vertex of a tetrahedron, on a face, stays below the other two on the other side. -/
theorem rank_least_glued {W : Type} [TopologicalSpace W] {L : Set W} {x₀ : W}
    {ρ : FundamentalGroup W x₀ →* PSL2} (T : DTriangulation W L ρ) (f : T.tri.Face) (b : Fin 4)
    (ha : (T.rank (T.tri.side (f, false)).1).symm 0 ≠ (T.tri.side (f, false)).2)
    (hb : b ≠ (T.tri.side (f, false)).2)
    (hne : b ≠ (T.rank (T.tri.side (f, false)).1).symm 0) :
    T.rank (T.tri.side (f, true)).1
        (T.tri.perm f ((T.rank (T.tri.side (f, false)).1).symm 0)) <
      T.rank (T.tri.side (f, true)).1 (T.tri.perm f b) := by
  refine (T.isBranching f _ _ ha hb).2 ?_
  rw [Equiv.apply_symm_apply]
  exact Fin.pos_iff_ne_zero.2 fun h => hne ((Equiv.eq_symm_apply _).2 h)

/-- A cochain that represents the trivial character depends, on an edge, only on its ends. -/
theorem represents_one_eq {W : Type*} [TopologicalSpace W] {T : GluedTetrahedra W}
    {h : ∀ t a, ¬ T.ideal t a} {z : T.Tet → Fin 4 → Fin 4 → PSL2} {x₀ : W}
    (hz : Represents T h z (1 : FundamentalGroup W x₀ →* PSL2)) (t t' : T.Tet)
    (a b a' b' : Fin 4) (ha : corner T h t' a' = corner T h t a)
    (hb : corner T h t' b' = corner T h t b) (γ : Path x₀ (corner T h t a)) :
    z t a b = z t' a' b' := by
  obtain ⟨F, h1, h2⟩ := hz
  have hF : ∀ (p : W) (ξ η : Path.Homotopic.Quotient x₀ p), F p η = F p ξ := fun p ξ η => by
    have h := h2 p (η.trans ξ.symm) ξ
    rwa [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl, MonoidHom.one_apply, inv_one, one_mul] at h
  have key : ∀ (p p' q q' : W) (hp : p' = p) (hq : q' = q) (A : Path.Homotopic.Quotient x₀ q)
      (A' : Path.Homotopic.Quotient x₀ q') (ξ : Path.Homotopic.Quotient x₀ p)
      (ξ' : Path.Homotopic.Quotient x₀ p') (u u' : PSL2),
      F q A = F p ξ * u → F q' A' = F p' ξ' * u' → u = u' := by
    intro p p' q q' hp hq A A' ξ ξ' u u' e e'
    subst hp hq
    rw [hF _ A A', hF _ ξ ξ', e] at e'
    exact mul_left_cancel e'
  exact key _ _ _ _ ha hb _ _ ⟦γ⟧ ⟦γ.cast rfl ha⟧ _ _ (h1 t a b _) (h1 t' a' b' _)

/-- For the trivial character the value of the cocycle on an edge depends only on its ends. -/
theorem z_eq_of_corner_eq {W : Type} [TopologicalSpace W] {L : Set W} {x₀ : W}
    (T : DTriangulation W L (1 : FundamentalGroup W x₀ →* PSL2)) (t t' : T.tri.Tet)
    (a b a' b' : Fin 4) (ha : corner T.tri T.not_ideal t' a' = corner T.tri T.not_ideal t a)
    (hb : corner T.tri T.not_ideal t' b' = corner T.tri T.not_ideal t b)
    (γ : Path x₀ (corner T.tri T.not_ideal t a)) : T.z t a b = T.z t' a' b' :=
  represents_one_eq T.represents t t' a b a' b' ha hb γ

/-- A normal loop passes through each face to the tetrahedron that follows. -/
theorem isNormalLoop_next {W : Type} [TopologicalSpace W] (T : GluedTetrahedra W) {m : ℕ}
    [NeZero m] (tet : Fin m → T.Tet) (enter leave : Fin m → Fin 4)
    (h : IsNormalLoop T tet enter leave) (i : Fin m) :
    ∃ f b, T.side (f, b) = (tet i, leave i) ∧ (T.side (f, !b)).1 = tet (i + 1) := by
  obtain ⟨-, f, b, h1, h2⟩ := h i
  exact ⟨f, b, h1, by rw [h2]⟩

/-- On the doubled tetrahedron normal loops do not back-track. -/
theorem isNormalLoop_doubled_ne (m : ℕ) [NeZero m] (tet : Fin m → Bool)
    (enter leave : Fin m → Fin 4)
    (h : IsNormalLoop (doubledTetrahedron fun _ => False) tet enter leave) (i : Fin m) :
    enter i ≠ leave i :=
  (h i).1

/-- The identity orders form a branching of the doubled tetrahedron. -/
theorem isBranching_doubled :
    IsBranching (doubledTetrahedron fun _ => False) fun _ => 1 :=
  fun _ _ _ _ _ => Iff.rfl

/-- Transposing two vertices in one of the tetrahedra breaks the branching. -/
theorem not_isBranching_doubled : ¬ IsBranching (doubledTetrahedron fun _ => False)
    fun t : Bool => if t then Equiv.swap (0 : Fin 4) 1 else 1 := by
  intro h
  have := h (2 : Fin 4) 0 1 (by decide) (by decide)
  revert this
  show ¬ ((Equiv.swap (0 : Fin 4) 1) 0 < (Equiv.swap (0 : Fin 4) 1) 1 ↔ (0 : Fin 4) < 1)
  decide

/-- The identity orders form a branching of the six tetrahedra, although glued vertices have
different places in them. -/
theorem isBranching_klein : IsBranching KleinMonodromy.tri fun _ => 1 := by
  show ∀ (f : Fin 12) (b c : Fin 4), b ≠ (KleinMonodromy.sides (f, false)).2 →
    c ≠ (KleinMonodromy.sides (f, false)).2 →
      (KleinMonodromy.glue f b < KleinMonodromy.glue f c ↔ b < c)
  decide

/-- On one face a vertex and its glued vertex are one point. -/
theorem corner_glued {W : Type*} [TopologicalSpace W] {T : GluedTetrahedra W}
    (h : ∀ t a, ¬ T.ideal t a) (f : T.Face) {b : Fin 4} (hb : b ≠ (T.side (f, false)).2) :
    corner T h (T.side (f, true)).1 (T.perm f b) = corner T h (T.side (f, false)).1 b := by
  refine congrArg T.homeo (Quot.sound ?_).symm
  refine ⟨f, rfl, Pi.single_eq_of_ne hb.symm _, rfl, funext fun c => ?_⟩
  show (Pi.single (T.perm f b) 1 : Fin 4 → ℝ) c = (Pi.single b 1 : Fin 4 → ℝ) ((T.perm f).symm c)
  simp [Pi.single_apply, Equiv.symm_apply_eq]

/-- Orders induced by numbers at the vertices of the triangulation form a branching. -/
theorem isBranching_of_numbering {W : Type*} [TopologicalSpace W] {T : GluedTetrahedra W}
    (h : ∀ t a, ¬ T.ideal t a) (n : W → ℕ) {rank : T.Tet → Equiv.Perm (Fin 4)}
    (hn : ∀ t a b, rank t a < rank t b ↔ n (corner T h t a) < n (corner T h t b)) :
    IsBranching T rank := fun f b c hb hc => by
  rw [hn, hn, corner_glued h f hb, corner_glued h f hc]

/-- A branching gives one direction to all copies of an edge: their first vertices are one
point. -/
theorem isBranching_edge_direction {W : Type*} [TopologicalSpace W] {T : GluedTetrahedra W}
    (h : ∀ t a, ¬ T.ideal t a) {rank : T.Tet → Equiv.Perm (Fin 4)} (hr : IsBranching T rank)
    {t t' : T.Tet} {s s' : TetEdge} (he : T.edge t s = T.edge t' s') {a a' : Fin 4} (ha : a ∈ s.1)
    (hmin : ∀ c ∈ s.1, rank t a ≤ rank t c) (ha' : a' ∈ s'.1)
    (hmin' : ∀ c ∈ s'.1, rank t' a' ≤ rank t' c) : corner T h t a = corner T h t' a' := by
  let F : T.Tet × TetEdge → Set W := fun x =>
    {p | ∃ c ∈ x.2.1, (∀ d ∈ x.2.1, rank x.1 c ≤ rank x.1 d) ∧ p = corner T h x.1 c}
  have hF : F (t, s) = F (t', s') := by
    refine QuotInvariant.apply_eq_of_mk_eq (f := F) (fun x y ⟨f, hx, hs, hy, himg⟩ => ?_) he
    obtain ⟨x, sx⟩ := x
    obtain ⟨y, sy⟩ := y
    subst hx hy
    have hne : ∀ c ∈ sx.1, c ≠ (T.side (f, false)).2 := fun c hc e => hs (e ▸ hc)
    have hord : ∀ c ∈ sx.1, ∀ d ∈ sx.1,
        (rank (T.side (f, true)).1 (T.perm f c) ≤ rank (T.side (f, true)).1 (T.perm f d) ↔
          rank (T.side (f, false)).1 c ≤ rank (T.side (f, false)).1 d) := fun c hc d hd => by
      rw [← not_lt, ← not_lt, hr f d c (hne d hd) (hne c hc)]
    ext p
    simp only [F, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨c, hc, hcm, rfl⟩
      refine ⟨T.perm f c, himg ▸ Finset.mem_image_of_mem _ hc, fun d hd => ?_,
        (corner_glued h f (hne c hc)).symm⟩
      obtain ⟨d, hd', rfl⟩ := Finset.mem_image.1 (himg ▸ hd)
      exact (hord c hc d hd').2 (hcm d hd')
    · rintro ⟨c, hc, hcm, rfl⟩
      obtain ⟨c, hc', rfl⟩ := Finset.mem_image.1 (himg ▸ hc)
      exact ⟨c, hc', fun d hd => (hord c hc' d hd).1
        (hcm _ (himg ▸ Finset.mem_image_of_mem _ hd)), corner_glued h f (hne c hc')⟩
  obtain ⟨c, hc, hcm, e⟩ : corner T h t a ∈ F (t', s') := hF ▸ ⟨a, ha, hmin, rfl⟩
  rwa [(rank t').injective (le_antisymm (hcm a' ha') (hmin' c hc))] at e

/-- Reversing all orders of a branching gives a branching. -/
theorem isBranching_rev {W : Type*} [TopologicalSpace W] {T : GluedTetrahedra W}
    {rank : T.Tet → Equiv.Perm (Fin 4)} (h : IsBranching T rank) :
    IsBranching T fun t => (rank t).trans Fin.revPerm := fun f b c hb hc => by
  simpa [Fin.rev_lt_rev] using h f c b hc hb

/-- Coboundaries are cocycles. -/
theorem isCocycle_coboundary (g : Fin 4 → PSL2) :
    IsCocycle (doubledTetrahedron fun _ => False) fun _ a b => (g a)⁻¹ * g b :=
  ⟨fun _ _ _ _ => by simp [mul_assoc], fun _ _ _ _ _ => rfl⟩

/-- A constant other than `1` is not a cocycle. -/
theorem not_isCocycle_const {W : Type*} [TopologicalSpace W] (T : GluedTetrahedra W) (t : T.Tet)
    {g : PSL2} (hg : g ≠ 1) : ¬ IsCocycle T fun _ _ _ => g := fun h => hg <| by
  simpa using h.1 t 0 0 0

/-- A cocycle is `1` on degenerate edges and takes inverse values on opposite directions. -/
theorem cocycle_symm {W : Type*} [TopologicalSpace W] {T : GluedTetrahedra W}
    {z : T.Tet → Fin 4 → Fin 4 → PSL2} (h : IsCocycle T z) (t : T.Tet) (a b : Fin 4) :
    z t a a = 1 ∧ z t b a = (z t a b)⁻¹ := by
  have h1 : z t a a = 1 := by simpa using h.1 t a a a
  exact ⟨h1, eq_inv_of_mul_eq_one_right (by rw [h.1 t a b a, h1])⟩

/-- Coboundaries on the doubled tetrahedron represent the trivial character. -/
theorem represents_coboundary (g : Fin 4 → PSL2) :
    Represents (doubledTetrahedron fun _ => False) (fun _ _ => id) (fun _ a b => (g a)⁻¹ * g b)
      (1 : FundamentalGroup _ (corner (doubledTetrahedron fun _ => False) (fun _ _ => id) false 0)
        →* PSL2) := by
  classical
  let X := doubledTetrahedron fun _ => False
  have hc : ∀ (t : Bool) (a b : Fin 4),
      corner X (fun _ _ => id) t a = corner X (fun _ _ => id) false b → a = b := by
    intro t a b h
    have e := QuotInvariant.apply_eq_of_mk_eq
      (f := fun p : Σ t : Bool, TuraevViro.truncatedTetrahedron (fun _ : Fin 4 => False) =>
        (p.2 : Fin 4 → ℝ))
      (fun p q ⟨f, _, _, _, he⟩ => by rw [he]; rfl) h
    by_contra hne
    simpa [hne] using congrFun e a
  have hsame : ∀ (t : Bool) (a : Fin 4),
      corner X (fun _ _ => id) t a = corner X (fun _ _ => id) false a := by
    intro t a
    obtain ⟨b, hb⟩ : ∃ b : Fin 4, b ≠ a := exists_ne a
    cases t
    · rfl
    · exact (congrArg _ (Quot.sound ⟨b, rfl, Pi.single_eq_of_ne hb 1, rfl, funext fun _ => rfl⟩)).symm
  let lab : GluedSpace X.side X.perm X.ideal → Fin 4 := fun p =>
    if h : ∃ a, p = corner X (fun _ _ => id) false a then h.choose else 0
  have hlab : ∀ t a, lab (corner X (fun _ _ => id) t a) = a := fun t a => by
    have h : ∃ b, corner X (fun _ _ => id) t a = corner X (fun _ _ => id) false b := ⟨a, hsame t a⟩
    exact (dif_pos h).trans (hc t a _ h.choose_spec).symm
  refine ⟨fun p _ => g (lab p), fun t a b _ => ?_, fun _ _ _ => by simp⟩
  change g (lab (corner X (fun _ _ => id) t b)) =
    g (lab (corner X (fun _ _ => id) t a)) * ((g a)⁻¹ * g b)
  rw [hlab t a, hlab t b, mul_inv_cancel_left]

/-- A represented cochain takes inverse values on the two directions of an edge. -/
theorem represents_mul_rev {W : Type*} [TopologicalSpace W] [PathConnectedSpace W]
    {T : GluedTetrahedra W} {h : ∀ t a, ¬ T.ideal t a} {z : T.Tet → Fin 4 → Fin 4 → PSL2}
    {x₀ : W} {ρ : FundamentalGroup W x₀ →* PSL2} (hz : Represents T h z ρ) (t : T.Tet)
    (a b : Fin 4) : z t a b * z t b a = 1 := by
  obtain ⟨F, h1, -⟩ := hz
  let e := edgePath T h t a b
  let ξ : Path.Homotopic.Quotient x₀ (corner T h t a) := ⟦PathConnectedSpace.somePath _ _⟧
  have hs : edgePath T h t b a = e.symm := by
    ext s
    simp only [e, edgePath, Path.symm]
    refine congrArg (point T h t) (Subtype.ext (funext fun i => ?_))
    simp [unitInterval.symm]
    ring
  have hnull : (ξ.trans ⟦e⟧).trans ⟦edgePath T h t b a⟧ = ξ := by
    rw [hs]
    refine (Path.Homotopic.Quotient.trans_assoc _ _ _).trans ?_
    show ξ.trans (Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.mk e)
      (Path.Homotopic.Quotient.symm (Path.Homotopic.Quotient.mk e))) = ξ
    rw [Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl]
  have h2 := h1 t b a (ξ.trans ⟦e⟧)
  rw [hnull, h1 t a b ξ, mul_assoc] at h2
  exact mul_left_cancel (a := F _ ξ) (by rw [← h2, mul_one])

/-- A constant cochain of value other than an involution represents no character. -/
theorem not_represents_const {W : Type*} [TopologicalSpace W] [PathConnectedSpace W]
    {T : GluedTetrahedra W} {h : ∀ t a, ¬ T.ideal t a} {x₀ : W}
    (ρ : FundamentalGroup W x₀ →* PSL2) (t : T.Tet) {g : PSL2} (hg : g * g ≠ 1) :
    ¬ Represents T h (fun _ _ _ => g) ρ := fun hz => hg (represents_mul_rev hz t 0 1)

/-- On an edge whose two ends are glued the value of a represented cochain is conjugate to the
inverse of the value of `ρ` at the loop of that edge, joined to the base point by a path. -/
theorem represents_loop {W : Type*} [TopologicalSpace W] {T : GluedTetrahedra W}
    {h : ∀ t a, ¬ T.ideal t a} {z : T.Tet → Fin 4 → Fin 4 → PSL2} {x₀ : W}
    {ρ : FundamentalGroup W x₀ →* PSL2} (hz : Represents T h z ρ) (t : T.Tet) (a b : Fin 4)
    (hab : corner T h t b = corner T h t a)
    (ξ : Path.Homotopic.Quotient x₀ (corner T h t a)) :
    IsConj (ρ (FundamentalGroup.fromPath ((ξ.trans
      (Path.Homotopic.Quotient.cast ⟦edgePath T h t a b⟧ rfl hab.symm)).trans ξ.symm)))⁻¹
      (z t a b) := by
  obtain ⟨F, h1, h2⟩ := hz
  have key : ∀ (q : W) (e : Path.Homotopic.Quotient (corner T h t a) q)
      (hq : q = corner T h t a), F q (ξ.trans e) = F _ ξ * z t a b →
      IsConj (ρ (FundamentalGroup.fromPath ((ξ.trans (e.cast rfl hq.symm)).trans ξ.symm)))⁻¹
        (z t a b) := by
    intro q e hq he
    subst hq
    rw [Path.Homotopic.Quotient.cast_rfl_rfl]
    have h3 := h2 _ ((ξ.trans e).trans ξ.symm) ξ
    rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl, he] at h3
    exact isConj_iff.2 ⟨(F _ ξ)⁻¹, by rw [inv_inv, mul_assoc, ← h3, inv_mul_cancel_left]⟩
  exact key _ _ hab (h1 t a b ξ)

/-- Along a closed path of two edges the product of the values of a represented cochain is
conjugate to the inverse of the value of `ρ` at that loop. -/
theorem represents_two_edges {W : Type*} [TopologicalSpace W] {T : GluedTetrahedra W}
    {h : ∀ t a, ¬ T.ideal t a} {z : T.Tet → Fin 4 → Fin 4 → PSL2} {x₀ : W}
    {ρ : FundamentalGroup W x₀ →* PSL2} (hz : Represents T h z ρ) (t t' : T.Tet)
    (a b a' b' : Fin 4) (hb : corner T h t' a' = corner T h t b)
    (hc : corner T h t' b' = corner T h t a) (ξ : Path.Homotopic.Quotient x₀ (corner T h t a)) :
    IsConj (ρ (FundamentalGroup.fromPath (((ξ.trans ⟦edgePath T h t a b⟧).trans
      (Path.Homotopic.Quotient.cast ⟦edgePath T h t' a' b'⟧ hb.symm hc.symm)).trans ξ.symm)))⁻¹
      (z t a b * z t' a' b') := by
  obtain ⟨F, h1, h2⟩ := hz
  have key : ∀ (q r : W) (e : Path.Homotopic.Quotient q r) (hq : q = corner T h t b)
      (hr : r = corner T h t a), (∀ η, F r (η.trans e) = F q η * z t' a' b') →
      IsConj (ρ (FundamentalGroup.fromPath (((ξ.trans ⟦edgePath T h t a b⟧).trans
        (e.cast hq.symm hr.symm)).trans ξ.symm)))⁻¹ (z t a b * z t' a' b') := by
    intro q r e hq hr he
    subst hq hr
    rw [Path.Homotopic.Quotient.cast_rfl_rfl]
    have h3 := h2 _ (((ξ.trans ⟦edgePath T h t a b⟧).trans e).trans ξ.symm) ξ
    rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl, he, h1, mul_assoc] at h3
    exact isConj_iff.2 ⟨(F _ ξ)⁻¹, by rw [inv_inv, mul_assoc, ← h3, inv_mul_cancel_left]⟩
  exact key _ _ _ hb hc (h1 t' a' b')

/-- Changing a cochain by values at the vertices keeps the class that it represents. -/
theorem represents_gauge {W : Type*} [TopologicalSpace W] {T : GluedTetrahedra W}
    {h : ∀ t a, ¬ T.ideal t a} {z : T.Tet → Fin 4 → Fin 4 → PSL2} {x₀ : W}
    {ρ : FundamentalGroup W x₀ →* PSL2} (g : W → PSL2) (hz : Represents T h z ρ) :
    Represents T h (fun t a b => (g (corner T h t a))⁻¹ * z t a b * g (corner T h t b)) ρ := by
  obtain ⟨F, h1, h2⟩ := hz
  exact ⟨fun p ξ => F p ξ * g p, fun t a b ξ => by simp only [h1]; group,
    fun p ℓ ξ => by simp only [h2, mul_assoc]⟩

/-- The gluings of six tetrahedra with one vertex have a cocycle. -/
theorem isCocycle_klein : IsCocycle KleinMonodromy.tri KleinMonodromy.cocycle :=
  ⟨KleinMonodromy.cocycle_mul, KleinMonodromy.cocycle_glue⟩

/-- It represents the representation by the motions at the ends of lifted loops. -/
theorem represents_klein :
    Represents KleinMonodromy.tri KleinMonodromy.not_ideal KleinMonodromy.cocycle
      KleinMonodromy.rho :=
  ⟨KleinMonodromy.frame,
    fun t a b => KleinMonodromy.frame_trans_edge t a b (edgePath _ _ t a b) fun _ => rfl,
    KleinMonodromy.frame_trans_loop⟩

/-- A cocycle represents some representation of non-abelian image. -/
theorem exists_represents_not_commute :
    ∃ (W : Type) (_ : TopologicalSpace W) (T : GluedTetrahedra W) (h : ∀ t a, ¬ T.ideal t a)
      (x₀ : W) (ρ : FundamentalGroup W x₀ →* PSL2) (z : T.Tet → Fin 4 → Fin 4 → PSL2),
      Represents T h z ρ ∧ ∃ ℓ ℓ', ρ ℓ * ρ ℓ' ≠ ρ ℓ' * ρ ℓ :=
  ⟨KleinMonodromy.Space, inferInstance, _, _, _, _, _, represents_klein,
    KleinMonodromy.rho_not_commute⟩

/-- The same cocycle does not represent the trivial representation. -/
theorem not_represents_klein_one :
    ¬ Represents KleinMonodromy.tri KleinMonodromy.not_ideal KleinMonodromy.cocycle
      (1 : FundamentalGroup KleinMonodromy.Space KleinMonodromy.base →* PSL2) := by
  intro hz
  have h := represents_loop hz (3 : Fin 6) 0 1
    (KleinMonodromy.vertex_three_one.trans KleinMonodromy.vertex_three_zero.symm)
    ((Path.Homotopic.Quotient.refl KleinMonodromy.base).cast rfl
      KleinMonodromy.vertex_three_zero)
  rw [MonoidHom.one_apply, inv_one, isConj_one_right] at h
  refine KleinMonodromy.cocycle_not_commute ?_
  show _ * _ = KleinMonodromy.cocycle 3 0 1 * _
  rw [show KleinMonodromy.cocycle 3 0 1 = 1 from h, mul_one, one_mul]

/-- The cocycle of a slope represents the representation of that slope. -/
theorem represents_slope (r : ℝ) :
    Represents KleinMonodromy.tri KleinMonodromy.not_ideal (PointwiseConjugate.cocycle r)
      (PointwiseConjugate.rho r) :=
  ⟨PointwiseConjugate.frame r,
    fun t a b => PointwiseConjugate.frame_trans_edge r t a b (edgePath _ _ t a b) fun _ => rfl,
    PointwiseConjugate.frame_trans_loop r⟩

/-- One element conjugates the values of a represented cochain on all loop edges at a vertex to
the inverse values of the representation. -/
theorem represents_simultaneous {W : Type*} [TopologicalSpace W] {T : GluedTetrahedra W}
    {h : ∀ t a, ¬ T.ideal t a} {z : T.Tet → Fin 4 → Fin 4 → PSL2} {x₀ : W}
    {ρ : FundamentalGroup W x₀ →* PSL2} (hz : Represents T h z ρ) (v : W)
    (ξ : Path.Homotopic.Quotient x₀ v) :
    ∃ g : PSL2, ∀ (t : T.Tet) (a b : Fin 4) (ha : corner T h t a = v) (hb : corner T h t b = v),
      (ρ (FundamentalGroup.fromPath ((ξ.trans
        (Path.Homotopic.Quotient.cast ⟦edgePath T h t a b⟧ ha.symm hb.symm)).trans ξ.symm)))⁻¹ =
        g * z t a b * g⁻¹ := by
  obtain ⟨F, h1, h2⟩ := hz
  refine ⟨F v ξ, fun t a b ha hb => ?_⟩
  have key : ∀ (p q : W) (e : Path.Homotopic.Quotient p q) (hp : p = v) (hq : q = v),
      (∀ η, F q (η.trans e) = F p η * z t a b) →
      (ρ (FundamentalGroup.fromPath ((ξ.trans (e.cast hp.symm hq.symm)).trans ξ.symm)))⁻¹ =
        F v ξ * z t a b * (F v ξ)⁻¹ := by
    intro p q e hp hq he
    subst hp hq
    rw [Path.Homotopic.Quotient.cast_rfl_rfl]
    have h3 := h2 _ ((ξ.trans e).trans ξ.symm) ξ
    rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl, he] at h3
    rw [h3, mul_inv_cancel_right]
  exact key _ _ _ ha hb (h1 t a b)

/-- Conjugate on every loop is not enough: the cocycle of the slope `√2` does not represent the
representation of the slope `√3`. -/
theorem not_represents_slope :
    ¬ Represents KleinMonodromy.tri KleinMonodromy.not_ideal (PointwiseConjugate.cocycle (√2))
      (PointwiseConjugate.rho (√3)) := by
  intro hz
  let ξ := Path.Homotopic.Quotient.refl KleinMonodromy.base
  obtain ⟨g, hg⟩ := represents_simultaneous hz _ ξ
  obtain ⟨g', hg'⟩ := represents_simultaneous (represents_slope (√3)) _ ξ
  refine PointwiseConjugate.not_exists_conj ⟨g'⁻¹ * g, ?_, ?_⟩
  · calc _ = g'⁻¹ * (g' * PointwiseConjugate.cocycle (√3) 3 0 1 * g'⁻¹) * g' := by simp [mul_assoc]
      _ = _ := by
        rw [(hg' (3 : Fin 6) 0 1 KleinMonodromy.vertex_three_zero
          KleinMonodromy.vertex_three_one).symm.trans
          (hg (3 : Fin 6) 0 1 KleinMonodromy.vertex_three_zero KleinMonodromy.vertex_three_one)]
        simp [mul_assoc]
  · calc _ = g'⁻¹ * (g' * PointwiseConjugate.cocycle (√3) 0 0 1 * g'⁻¹) * g' := by simp [mul_assoc]
      _ = _ := by
        rw [(hg' (0 : Fin 6) 0 1 rfl KleinMonodromy.vertex_zero_one).symm.trans
          (hg (0 : Fin 6) 0 1 rfl KleinMonodromy.vertex_zero_one)]
        simp [mul_assoc]

/-- Conjugating the character keeps the class that a cocycle represents. -/
theorem represents_conj {W : Type*} [TopologicalSpace W]
    {T : GluedTetrahedra W} {h : ∀ t a, ¬ T.ideal t a} {z : T.Tet → Fin 4 → Fin 4 → PSL2}
    {x₀ : W} {ρ ρ' : FundamentalGroup W x₀ →* PSL2} (g : PSL2)
    (hρ : ∀ x, ρ' x = g * ρ x * g⁻¹) (hz : Represents T h z ρ) : Represents T h z ρ' := by
  obtain ⟨F, h1, h2⟩ := hz
  refine ⟨fun p ξ => g * F p ξ, fun t a b ξ => ?_, fun p ℓ ξ => ?_⟩
  · simp only [h1, mul_assoc]
  · simp only [h2, hρ, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]

/-- On the doubled tetrahedron the charge `1` on the edges `02, 13` is integral for the square
`01, 12, 23, 30`. -/
theorem isIntegralCharge_doubled :
    IsIntegralCharge (doubledTetrahedron fun _ => False)
      {e | ∃ s : TetEdge, s.1 ≠ {0, 2} ∧ s.1 ≠ {1, 3} ∧
        e = (doubledTetrahedron fun _ => False).edge false s}
      fun _ s => if s.1 = {0, 2} ∨ s.1 = {1, 3} then 1 else 0 := by
  have h := DoubledSphere.isIntegralCharge
  have e : DoubledSphere.square = {e | ∃ s : TetEdge, s.1 ≠ {0, 2} ∧ s.1 ≠ {1, 3} ∧
      e = DoubledSphere.tri.edge false s} := by
    ext e
    constructor
    · rintro ⟨s, hs, rfl⟩
      have : s.1 ≠ {0, 2} ∧ s.1 ≠ {1, 3} := by
        revert hs s; decide
      exact ⟨s, this.1, this.2, rfl⟩
    · rintro ⟨s, h1, h2, rfl⟩
      exact ⟨s, by simp [DoubledSphere.charge, h1, h2], rfl⟩
  rw [e] at h
  exact h

/-- The zero charge is integral on no triangulation with a tetrahedron. -/
theorem not_isIntegralCharge_zero {W : Type*} [TopologicalSpace W] (T : GluedTetrahedra W)
    (H : Set T.Edge) (t : T.Tet) : ¬ IsIntegralCharge T H fun _ _ => 0 := fun h => by
  simpa using h.2.1 t 0

/-- The three values of an integral charge in a tetrahedron sum to `1`. -/
theorem charge_sum {W : Type*} [TopologicalSpace W] {T : GluedTetrahedra W} {H : Set T.Edge}
    {c : T.Tet → TetEdge → ℤ} (h : IsIntegralCharge T H c) (t : T.Tet) :
    c t ⟨{0, 1}, by decide⟩ + c t ⟨{1, 2}, by decide⟩ + c t ⟨{0, 2}, by decide⟩ = 1 := by
  classical
  have hf : Finset.univ.filter (fun s : TetEdge => (0 : Fin 4) ∈ s.1) =
      {⟨{0, 1}, by decide⟩, ⟨{0, 2}, by decide⟩, ⟨{0, 3}, by decide⟩} := by decide
  have h3 : c t ⟨{0, 3}, by decide⟩ = c t ⟨{1, 2}, by decide⟩ := h.1 t _ _ (by decide)
  have := h.2.1 t 0
  rw [hf, Finset.sum_insert (by decide), Finset.sum_pair (by decide), h3] at this
  linarith

/-- The charge of a D-triangulation has sum `1` in every tetrahedron. -/
theorem dTriangulation_charge_sum {W : Type} [TopologicalSpace W] {L : Set W} {x₀ : W}
    {ρ : FundamentalGroup W x₀ →* PSL2} (T : DTriangulation W L ρ) (t : T.tri.Tet) :
    T.charge t ⟨{0, 1}, by decide⟩ + T.charge t ⟨{1, 2}, by decide⟩ +
      T.charge t ⟨{0, 2}, by decide⟩ = 1 :=
  charge_sum T.isIntegralCharge t

/-! ### The gluing rule of cocycles -/

/-- On the turned double a cocycle follows the gluing maps. -/
theorem isCocycle_turned : IsCocycle turnedDouble fun t a b =>
    if t then translation ((((b - 1 : Fin 4) : ℕ) : ℤ) - ((a - 1 : Fin 4) : ℕ))
    else translation (((b : ℕ) : ℤ) - (a : ℕ)) := by
  refine ⟨fun t a b c => ?_, fun f a b _ _ => ?_⟩
  · cases t <;> simp [← translation_add]
  · simp [turnedSide]

/-- On the turned double the coboundary of one labelling in both tetrahedra is no cocycle. -/
theorem not_isCocycle_turned : ¬ IsCocycle turnedDouble fun _ a b =>
    translation (((b : ℕ) : ℤ) - (a : ℕ)) := fun h => by
  have e := h.2 (0 : Fin 4) 2 3 (by decide) (by decide)
  revert e
  simp [translation_eq_iff]

/-- Glued edges have equal values, not inverse ones: the translations by `b - a` in one tetrahedron
and by `a - b` in the other are no cocycle. -/
theorem not_isCocycle_inverse :
    ¬ IsCocycle (doubledTetrahedron fun _ => False) fun (t : Bool) a b =>
      if t then translation (((b : ℕ) : ℤ) - (a : ℕ))
      else translation (((a : ℕ) : ℤ) - (b : ℕ)) := fun h => by
  have e : translation ((((2 : Fin 4) : ℕ) : ℤ) - ((1 : Fin 4) : ℕ)) =
      translation ((((1 : Fin 4) : ℕ) : ℤ) - ((2 : Fin 4) : ℕ)) :=
    h.2 (0 : Fin 4) 1 2 (by decide) (by decide)
  rw [translation_eq_iff] at e
  exact absurd e (by decide)

/-- Values that compose in every tetrahedron but differ on glued edges are no cocycle. -/
theorem not_isCocycle_unequal :
    (∀ (t : Bool) (a b c : Fin 4),
      (if t then translation (((b : ℕ) : ℤ) - (a : ℕ)) else 1) *
          (if t then translation (((c : ℕ) : ℤ) - (b : ℕ)) else 1) =
        if t then translation (((c : ℕ) : ℤ) - (a : ℕ)) else 1) ∧
      ¬ IsCocycle (doubledTetrahedron fun _ => False) fun (t : Bool) a b =>
        if t then translation (((b : ℕ) : ℤ) - (a : ℕ)) else 1 := by
  refine ⟨fun t a b c => by cases t <;> simp [← translation_add], fun h => ?_⟩
  have e : translation ((((2 : Fin 4) : ℕ) : ℤ) - ((1 : Fin 4) : ℕ)) = 1 :=
    h.2 (0 : Fin 4) 1 2 (by decide) (by decide)
  rw [← translation_zero, translation_eq_iff] at e
  exact absurd e (by decide)

/-- The translations by the differences of the heights form a cocycle on the eight tetrahedra. -/
theorem isCocycle_eight : IsCocycle eightTetrahedra heightCochain := by
  refine ⟨fun t a b c => by simp [heightCochain, ← translation_add], fun f a b ha hb => ?_⟩
  show translation _ = translation _
  refine congrArg _ ?_
  have h1 := eightHeight_sub f a ha
  have h2 := eightHeight_sub f b hb
  show eightHeight (eightEnd (f, true)) b - eightHeight (eightEnd (f, true)) a =
    eightHeight (eightEnd (f, false)) b - eightHeight (eightEnd (f, false)) a
  omega

/-- This cocycle is no coboundary of values at the four vertices. -/
theorem eight_not_coboundary :
    ¬ ∃ g : Fin 4 → PSL2, ∀ t a b, heightCochain t a b = (g a)⁻¹ * g b := by
  rintro ⟨g, hg⟩
  have h := (hg 0 0 1).trans (hg 4 0 1).symm
  rw [heightCochain, heightCochain, translation_eq_iff] at h
  exact absurd h (by decide)

/-- The vertices with one number are one point in the eight tetrahedra. -/
theorem corner_eight_eq (t : Fin 8) (a : Fin 4) :
    corner eightTetrahedra (fun _ _ => id) t a =
      corner eightTetrahedra (fun _ _ => id) (0 : Fin 8) a :=
  eight_vertex_eq t a _ _ rfl rfl

/-- This cocycle does not represent the trivial character: the two edges `01` of the tetrahedra
`0` and `4` have the same ends and different values. -/
theorem not_represents_eight :
    ¬ Represents eightTetrahedra (fun _ _ => id) heightCochain
      (1 : FundamentalGroup EightSpace (corner eightTetrahedra (fun _ _ => id) (0 : Fin 8) 0) →*
        PSL2) := by
  intro hz
  have h := represents_one_eq hz (0 : Fin 8) (4 : Fin 8) 0 1 0 1 (corner_eight_eq 4 0)
    (corner_eight_eq 4 1) (Path.refl _)
  rw [heightCochain, heightCochain, translation_eq_iff] at h
  exact absurd h (by decide)

/-! ### Totals and parity of charges -/

/-- The eight tetrahedra have an integral charge for the square `01, 12, 23, 30` of the first. -/
theorem isIntegralCharge_eight :
    IsIntegralCharge eightTetrahedra (eightTetrahedra.cyclicEdges (0 : Fin 8)) evenCharge := by
  classical
  refine ⟨by decide +kernel, by decide +kernel, fun e => eight_sum_eq _ evenCharge_totals e, ?_⟩
  intro m _ tet enter leave s hloop hs
  let ψ : Fin 8 → Fin 4 → ZMod 2 := ![![0, 1, 0, 1], ![1, 0, 1, 0], ![0, 1, 1, 0], ![1, 0, 0, 1],
    ![1, 0, 0, 1], ![0, 1, 1, 0], ![0, 1, 1, 0], ![1, 0, 0, 1]]
  have hc : ∀ (t : Fin 8) (e l : Fin 4) (s : TetEdge), e ≠ l → e ∉ s.1 → l ∉ s.1 →
      (evenCharge t s : ZMod 2) = ψ t e + (ψ t l + 1) := by
    decide +kernel
  have hf : ∀ (f : Fin 4 × Fin 4) (b : Bool),
      ψ (eightEnd (f, !b)) f.1 = ψ (eightEnd (f, b)) f.1 + 1 := by
    decide +kernel
  have hstep : ∀ i, ψ (tet (i + 1)) (enter (i + 1)) = ψ (tet i) (leave i) + 1 := fun i => by
    obtain ⟨-, f, b, h1, h2⟩ := hloop i
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 h1
    obtain ⟨e3, e4⟩ := Prod.ext_iff.1 h2
    have a1 : eightEnd (f, b) = tet i := e1
    have a2 : f.1 = leave i := e2
    have a3 : eightEnd (f, !b) = tet (i + 1) := e3
    have a4 : f.1 = enter (i + 1) := e4
    rw [← a1, ← a2, ← a3, ← a4]
    exact hf f b
  refine even_iff_two_dvd.2 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 ?_)
  push_cast
  rw [Finset.sum_congr rfl fun i _ => hc _ _ _ _ (hloop i).1 (hs i).1 (hs i).2,
    Finset.sum_add_distrib,
    ← Equiv.sum_comp (Equiv.addRight (1 : Fin m)) fun i => ψ (tet i) (enter i)]
  simp only [Equiv.coe_addRight, hstep, CharTwo.add_self_eq_zero]

open Classical in
/-- Values with all the sums of a charge fail to be one by the parity along loops alone. -/
theorem oddCharge_parity :
    ((∀ (t : Fin 8) (s s' : TetEdge), Disjoint s.1 s'.1 → oddCharge t s = oddCharge t s') ∧
      (∀ (t : Fin 8) (a : Fin 4),
        ∑ s ∈ Finset.univ.filter (fun s : TetEdge => a ∈ s.1), oddCharge t s = 1) ∧
      ∀ e : eightTetrahedra.Edge, ∑ x ∈ Finset.univ.filter
          (fun x : Fin 8 × TetEdge => eightTetrahedra.edge x.1 x.2 = e), oddCharge x.1 x.2 =
        if e ∈ eightTetrahedra.cyclicEdges (0 : Fin 8) then 0 else 2) ∧
      ¬ IsIntegralCharge eightTetrahedra (eightTetrahedra.cyclicEdges (0 : Fin 8)) oddCharge := by
  refine ⟨⟨by decide +kernel, by decide +kernel, fun e => eight_sum_eq _ oddCharge_totals e⟩,
    fun h => ?_⟩
  have hloop : IsNormalLoop eightTetrahedra (m := 4) ![(0 : Fin 8), 5, 4, 2] ![2, 3, 0, 1]
      ![3, 0, 1, 2] := by
    intro i
    fin_cases i
    · exact ⟨by decide, ((3, 0) : Fin 4 × Fin 4), false, rfl, rfl⟩
    · exact ⟨by decide, ((0, 2) : Fin 4 × Fin 4), true, rfl, rfl⟩
    · exact ⟨by decide, ((1, 1) : Fin 4 × Fin 4), true, rfl, rfl⟩
    · exact ⟨by decide, ((2, 0) : Fin 4 × Fin 4), true, rfl, rfl⟩
  have := h.2.2.2 4 _ _ _ ![⟨{0, 1}, rfl⟩, ⟨{1, 2}, rfl⟩, ⟨{2, 3}, rfl⟩, ⟨{0, 3}, rfl⟩] hloop
    (by decide)
  revert this
  decide +kernel

/-- The edges off the link of an integral charge are as many as the tetrahedra. -/
theorem ncard_compl_eq_card {W : Type*} [TopologicalSpace W] {T : GluedTetrahedra W}
    {H : Set T.Edge} {c : T.Tet → TetEdge → ℤ} (h : IsIntegralCharge T H c) :
    Hᶜ.ncard = Fintype.card T.Tet := by
  classical
  have hu : (Finset.univ : Finset TetEdge) = {⟨{0, 1}, rfl⟩, ⟨{0, 2}, rfl⟩, ⟨{0, 3}, rfl⟩,
      ⟨{1, 2}, rfl⟩, ⟨{1, 3}, rfl⟩, ⟨{2, 3}, rfl⟩} := by decide
  have htet : ∀ t, ∑ s, c t s = 2 := fun t => by
    have := charge_sum h t
    have h1 : c t ⟨{2, 3}, rfl⟩ = c t ⟨{0, 1}, by decide⟩ := h.1 t _ _ (by decide)
    have h2 : c t ⟨{1, 3}, rfl⟩ = c t ⟨{0, 2}, by decide⟩ := h.1 t _ _ (by decide)
    have h3 : c t ⟨{0, 3}, rfl⟩ = c t ⟨{1, 2}, by decide⟩ := h.1 t _ _ (by decide)
    rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      h1, h2, h3]
    linarith
  have key := Finset.sum_fiberwise (Finset.univ : Finset (T.Tet × TetEdge))
    (fun x => T.edge x.1 x.2) fun x => c x.1 x.2
  rw [Finset.sum_congr rfl fun e _ => h.2.2.1 e, Fintype.sum_prod_type] at key
  simp only [htet, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at key
  have e : Hᶜ.ncard = (Finset.univ.filter fun e : T.Edge => e ∉ H).card := by
    rw [← Set.ncard_coe_finset]
    exact congrArg Set.ncard (by ext; simp)
  omega

open Classical in
/-- An integral charge encodes the distinguished edges: they are those of total `0`. -/
theorem mem_iff_total_eq_zero {W : Type*} [TopologicalSpace W] {T : GluedTetrahedra W}
    {H : Set T.Edge} {c : T.Tet → TetEdge → ℤ} (h : IsIntegralCharge T H c) (e : T.Edge) :
    e ∈ H ↔ ∑ x ∈ Finset.univ.filter (fun x : T.Tet × TetEdge => T.edge x.1 x.2 = e),
      c x.1 x.2 = 0 := by
  rw [h.2.2.1 e]
  by_cases he : e ∈ H <;> simp [he]

open Classical in
/-- The charge of a D-triangulation encodes its distinguished edges: they are those of total
`0`. -/
theorem dTriangulation_mem_iff_total {W : Type} [TopologicalSpace W] {L : Set W} {x₀ : W}
    {ρ : FundamentalGroup W x₀ →* PSL2} (T : DTriangulation W L ρ) (e : T.tri.Edge) :
    e ∈ T.H ↔ ∑ x ∈ Finset.univ.filter (fun x : T.tri.Tet × TetEdge => T.tri.edge x.1 x.2 = e),
      T.charge x.1 x.2 = 0 :=
  mem_iff_total_eq_zero T.isIntegralCharge e

/-- The charge of a D-triangulation is even along every normal loop. -/
theorem dTriangulation_loop_even {W : Type} [TopologicalSpace W] {L : Set W} {x₀ : W}
    {ρ : FundamentalGroup W x₀ →* PSL2} (T : DTriangulation W L ρ) {m : ℕ} [NeZero m]
    (tet : Fin m → T.tri.Tet) (enter leave : Fin m → Fin 4) (s : Fin m → TetEdge)
    (hloop : IsNormalLoop T.tri tet enter leave)
    (hs : ∀ i, enter i ∉ (s i).1 ∧ leave i ∉ (s i).1) :
    Even (∑ i, T.charge (tet i) (s i)) :=
  T.isIntegralCharge.2.2.2 m tet enter leave s hloop hs

/-- Where some charge has a link, no charge has total `2` around every edge. -/
theorem not_isIntegralCharge_empty {W : Type*} [TopologicalSpace W] {T : GluedTetrahedra W}
    {H : Set T.Edge} {c : T.Tet → TetEdge → ℤ} (h : IsIntegralCharge T H c) (hH : H.Nonempty)
    (c' : T.Tet → TetEdge → ℤ) : ¬ IsIntegralCharge T ∅ c' := fun h' => by
  have e := (ncard_compl_eq_card h).trans (ncard_compl_eq_card h').symm
  have := Set.ncard_add_ncard_compl H
  have := Set.ncard_add_ncard_compl (∅ : Set T.Edge)
  have := (Set.ncard_pos H.toFinite).2 hH
  simp only [Set.ncard_empty] at *
  omega

/-- As many edges as vertices and tetrahedra together, as in a closed manifold, leave no charge
with total `2` around every edge. -/
theorem not_isIntegralCharge_empty_of_euler {W : Type*} [TopologicalSpace W]
    {T : GluedTetrahedra W} [Fintype T.Vertex] [Nonempty T.Vertex]
    (hχ : Fintype.card T.Vertex + Fintype.card T.Tet = Fintype.card T.Edge)
    (c : T.Tet → TetEdge → ℤ) : ¬ IsIntegralCharge T ∅ c := fun h => by
  have e := ncard_compl_eq_card h
  rw [Set.compl_empty, Set.ncard_univ, Nat.card_eq_fintype_card] at e
  have := Fintype.card_pos (α := T.Vertex)
  omega

/-- No charged D-triangulation has a charge with total `2` around every edge. -/
theorem dTriangulation_not_all_two {W : Type} [TopologicalSpace W] {L : Set W} {x₀ : W}
    {ρ : FundamentalGroup W x₀ →* PSL2} (T : DTriangulation W L ρ)
    (c : T.tri.Tet → TetEdge → ℤ) : ¬ IsIntegralCharge T.tri ∅ c := by
  refine not_isIntegralCharge_empty T.isIntegralCharge (Set.nonempty_iff_ne_empty.2 fun hH => ?_) c
  exact (link_nonempty T).ne_empty (link_eq_empty T hH)

/-! ### The points of an idealizable tetrahedron -/

/-- The values from the least vertex `v₀` to `v₂` and `v₃` are the products `z₀ z₁` and
`z₀ z₁ z₀'` along the edges `v₀v₁`, `v₁v₂`, `v₂v₃`. -/
theorem z_least_products {W : Type} [TopologicalSpace W] {L : Set W} {x₀ : W}
    {ρ : FundamentalGroup W x₀ →* PSL2} (T : DecoratedTriangulation W L ρ) (t : T.tri.Tet) :
    T.z t ((T.rank t).symm 0) ((T.rank t).symm 2) =
        T.z t ((T.rank t).symm 0) ((T.rank t).symm 1) *
          T.z t ((T.rank t).symm 1) ((T.rank t).symm 2) ∧
      T.z t ((T.rank t).symm 0) ((T.rank t).symm 3) =
        T.z t ((T.rank t).symm 0) ((T.rank t).symm 1) *
          T.z t ((T.rank t).symm 1) ((T.rank t).symm 2) *
          T.z t ((T.rank t).symm 2) ((T.rank t).symm 3) :=
  ⟨(T.isCocycle.1 t _ _ _).symm, by rw [T.isCocycle.1, T.isCocycle.1]⟩

/-- Whether two images of `0` are at `∞` or equal does not depend on the chosen lifts. -/
theorem idealizable_lift_independent (g h : PSL2) (A B : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (hA : g = QuotientGroup.mk A) (hB : h = QuotientGroup.mk B) :
    (moveVec g ![0, 1] 1 ≠ 0 ↔ (A : Matrix (Fin 2) (Fin 2) ℂ) 1 1 ≠ 0) ∧
      (det2 (moveVec g ![0, 1]) (moveVec h ![0, 1]) = 0 ↔
        (A : Matrix (Fin 2) (Fin 2) ℂ) 0 1 * (B : Matrix (Fin 2) (Fin 2) ℂ) 1 1 =
          (A : Matrix (Fin 2) (Fin 2) ℂ) 1 1 * (B : Matrix (Fin 2) (Fin 2) ℂ) 0 1) := by
  subst hA hB
  obtain ⟨c, hc, e⟩ := DoubledSphere.exists_moveVec_mk A ![(0 : ℂ), 1]
  obtain ⟨d, hd, e'⟩ := DoubledSphere.exists_moveVec_mk B ![(0 : ℂ), 1]
  refine ⟨?_, ?_⟩
  · rw [e]
    simp [hc]
  · rw [e, e', ← sub_eq_zero (a := (A : Matrix (Fin 2) (Fin 2) ℂ) 0 1 * _)]
    refine Iff.trans (Eq.to_iff (congrArg (· = 0) ?_)) (mul_eq_zero.trans
      (or_iff_right (mul_ne_zero hc hd)))
    simp [det2]
    ring

/-! ### The base point `0` -/

/-- Nothing is lost by the base point `0`: if the four images of some other base point `q` are
pairwise distinct in every tetrahedron, one conjugation of the cocycle, by an element that carries
`0` to `q`, gives a cocycle of the same class that is idealizable at `0`, hence a charged
D-triangulation of the same triple on the same charged triangulation. -/
theorem exists_dTriangulation_of_full_at {W : Type} [TopologicalSpace W] {L : Set W} {x₀ : W}
    {ρ : FundamentalGroup W x₀ →* PSL2} (T : GluedTetrahedra W) (h : ∀ t a, ¬ T.ideal t a)
    (hne : ∀ t a b, a ≠ b → corner T h t a ≠ corner T h t b) (H : Set T.Edge)
    (hL : L = {p | ∃ (t : T.Tet) (a b : Fin 4) (hab : ({a, b} : Finset (Fin 4)).card = 2),
      T.edge t ⟨{a, b}, hab⟩ ∈ H ∧ p ∈ Set.range (edgePath T h t a b)})
    (hmem : ∀ t a, corner T h t a ∈ L) (rank : T.Tet → Equiv.Perm (Fin 4))
    (hb : IsBranching T rank) (z : T.Tet → Fin 4 → Fin 4 → PSL2) (hz : IsCocycle T z)
    (hρ : Represents T h z ρ) (c : T.Tet → TetEdge → ℤ) (hc : IsIntegralCharge T H c)
    (q : Fin 2 → ℂ) (hq0 : q ≠ 0)
    (hq : ∀ (t : T.Tet) (j k : Fin 4), j ≠ k →
      det2 (moveVec (z t ((rank t).symm 0) ((rank t).symm j)) q)
        (moveVec (z t ((rank t).symm 0) ((rank t).symm k)) q) ≠ 0) :
    ∃ (g : PSL2) (D : DTriangulation W L ρ),
      (∃ d : ℂ, d ≠ 0 ∧ moveVec g ![0, 1] = d • q) ∧ D.tri = T ∧ HEq D.H H ∧ HEq D.rank rank ∧
      HEq D.charge c ∧ HEq D.z fun t a b => g⁻¹ * z t a b * g := by
  obtain ⟨p, hp⟩ : ∃ p : Fin 2 → ℂ, det2 p q = 1 := by
    by_cases h1 : q 1 = 0
    · have h0 : q 0 ≠ 0 := fun h0 => hq0 (funext fun i => by fin_cases i <;> assumption)
      exact ⟨![0, -(q 0)⁻¹], by simp [det2, h0]⟩
    · exact ⟨![(q 1)⁻¹, 0], by simp [det2, h1]⟩
  let img : T.Tet × Fin 4 → Fin 2 → ℂ := fun i =>
    moveVec (z i.1 ((rank i.1).symm 0) ((rank i.1).symm i.2)) q
  obtain ⟨s, hs⟩ : ∃ s : ℂ, ∀ i, det2 (p + s • q) (img i) ≠ 0 := by
    obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset
      (Finset.univ.image fun i => -det2 p (img i) / det2 q (img i))
    refine ⟨s, fun i h0 => ?_⟩
    have e : det2 p (img i) + s * det2 q (img i) = 0 := by
      rw [← h0]; simp [det2]; ring
    by_cases hqi : det2 q (img i) = 0
    · obtain ⟨k, hk⟩ := exists_ne i.2
      have hi : img i ≠ 0 := fun h1 => hq i.1 i.2 k hk.symm (by
        simp only [img] at h1; rw [h1]; simp [det2])
      have hpi : det2 p (img i) = 0 := by simpa [hqi] using e
      simp only [det2] at hp hqi hpi
      refine hi (funext fun a => ?_)
      fin_cases a
      · show img i 0 = 0
        linear_combination (q 0) * hpi - (p 0) * hqi - (img i 0) * hp
      · show img i 1 = 0
        linear_combination (q 1) * hpi - (p 1) * hqi - (img i 1) * hp
    · refine hs (Finset.mem_image.2 ⟨i, Finset.mem_univ _, ?_⟩)
      rw [div_eq_iff hqi]
      linear_combination -e
  let M : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
    ⟨!![p 0 + s * q 0, q 0; p 1 + s * q 1, q 1], by
      simp only [det2] at hp
      rw [Matrix.det_fin_two_of]; linear_combination hp⟩
  obtain ⟨d, hd, hd'⟩ := DoubledSphere.exists_moveVec_mk M ![(0 : ℂ), 1]
  obtain ⟨d', hd0, hdM⟩ : ∃ d' : ℂ, d' ≠ 0 ∧
      moveVec (QuotientGroup.mk M : PSL2) ![0, 1] = d' • q := by
    refine ⟨d, hd, hd'.trans (congrArg (d • ·) (funext fun a => ?_))⟩
    fin_cases a <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  set g : PSL2 := QuotientGroup.mk M
  have hmove : ∀ i : T.Tet × Fin 4, ∃ k : ℂ, k ≠ 0 ∧
      moveVec (g⁻¹ * z i.1 ((rank i.1).symm 0) ((rank i.1).symm i.2) * g) ![0, 1] =
        k • moveVec g⁻¹ (img i) := fun i => by
    obtain ⟨ε, hε, e⟩ := moveVec_mul (g⁻¹ * z i.1 ((rank i.1).symm 0) ((rank i.1).symm i.2)) g
      ![0, 1]
    obtain ⟨η, hη, e'⟩ := moveVec_mul g⁻¹ (z i.1 ((rank i.1).symm 0) ((rank i.1).symm i.2)) q
    refine ⟨ε * η * d', mul_ne_zero (mul_ne_zero (fun h0 => by simp [h0] at hε)
      fun h0 => by simp [h0] at hη) hd0, ?_⟩
    rw [e, hdM, show moveVec (g⁻¹ * z i.1 ((rank i.1).symm 0) ((rank i.1).symm i.2)) (d' • q) =
      d' • moveVec (g⁻¹ * z i.1 ((rank i.1).symm 0) ((rank i.1).symm i.2)) q from
      Matrix.mulVec_smul _ _ _, e', smul_smul, smul_smul]
    congr 1; ring
  suffices hs' : Represents T h (fun t a b => g⁻¹ * z t a b * g) ρ ∧
      (∀ t j, moveVec (g⁻¹ * z t ((rank t).symm 0) ((rank t).symm j) * g) ![0, 1] 1 ≠ 0) ∧
      ∀ (t : T.Tet) (j k : Fin 4), j ≠ k →
        det2 (moveVec (g⁻¹ * z t ((rank t).symm 0) ((rank t).symm j) * g) ![0, 1])
          (moveVec (g⁻¹ * z t ((rank t).symm 0) ((rank t).symm k) * g) ![0, 1]) ≠ 0 by
    obtain ⟨hr, hi, hf⟩ := hs'
    have hcocycle : IsCocycle T fun t a b => g⁻¹ * z t a b * g :=
      ⟨fun t a b e => by simp only [← hz.1 t a b e]; group,
        fun f a b ha hb' => by simp only [hz.2 f a b ha hb']⟩
    exact ⟨g, ⟨⟨T, h, hne, H, hL, hmem, rank, hb, _, hcocycle, hr, hi, hf⟩, c, hc⟩,
      ⟨d', hd0, hdM⟩, rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩
  refine ⟨?_, fun t j => ?_, fun t j k hjk => ?_⟩
  · obtain ⟨F, h1, h2⟩ := hρ
    exact ⟨fun x ξ => F x ξ * g, fun t a b ξ => by simp only [h1]; group,
      fun x ℓ ξ => by simp only [h2, mul_assoc]⟩
  · obtain ⟨k, hk, e⟩ := hmove (t, j)
    obtain ⟨a, ha, e'⟩ := DoubledSphere.exists_moveVec_mk M⁻¹ (img (t, j))
    rw [e, show g⁻¹ = QuotientGroup.mk M⁻¹ from (QuotientGroup.mk_inv _ M).symm, e',
      Matrix.SpecialLinearGroup.coe_inv]
    have := hs (t, j)
    simp only [det2] at this
    simp [M, hk, ha, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.adjugate_fin_two]
    intro h0
    apply this
    simp
    linear_combination h0
  · obtain ⟨a, ha, e⟩ := hmove (t, j)
    obtain ⟨b, hb2, e'⟩ := hmove (t, k)
    rw [e, e', det2_smul_smul, det2_moveVec]
    exact mul_ne_zero (mul_ne_zero ha hb2) (hq t j k hjk)

/-- On the turned double the orders shifted with the gluing maps are a branching, the unshifted
ones are none. -/
theorem isBranching_turned :
    IsBranching turnedDouble (fun t : Bool => if t then Equiv.addRight (-1) else 1) ∧
      ¬ IsBranching turnedDouble fun _ => 1 := by
  refine ⟨fun f b c _ _ => ?_, fun h => ?_⟩
  · simp [turnedSide]
  · have := h (0 : Fin 4) 1 3 (by decide) (by decide)
    revert this
    show ¬ (Equiv.addRight (1 : Fin 4) 1 < Equiv.addRight (1 : Fin 4) 3 ↔ (1 : Fin 4) < 3)
    decide

/-- The four ideal points of a tetrahedron, computed in any lifts, are four different complex
numbers. -/
theorem idealPoints_ne {W : Type} [TopologicalSpace W] {L : Set W} {x₀ : W}
    {ρ : FundamentalGroup W x₀ →* PSL2} (T : DecoratedTriangulation W L ρ) (t : T.tri.Tet)
    {j k : Fin 4} (hjk : j ≠ k) (A B : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (hA : T.z t ((T.rank t).symm 0) ((T.rank t).symm j) = QuotientGroup.mk A)
    (hB : T.z t ((T.rank t).symm 0) ((T.rank t).symm k) = QuotientGroup.mk B) :
    (A : Matrix (Fin 2) (Fin 2) ℂ) 0 1 / (A : Matrix (Fin 2) (Fin 2) ℂ) 1 1 ≠
      (B : Matrix (Fin 2) (Fin 2) ℂ) 0 1 / (B : Matrix (Fin 2) (Fin 2) ℂ) 1 1 := by
  have h := idealizable_lift_independent _ _ A B hA hB
  have hA1 := h.1.1 (T.ne_infty t j)
  have hB1 := (idealizable_lift_independent _ _ B A hB hA).1.1 (T.ne_infty t k)
  intro e
  exact T.full t j k hjk (h.2.2 (by rw [div_eq_div_iff hA1 hB1] at e; rw [e, mul_comm]))

/-- Every vertex of every tetrahedron is a point of a distinguished edge. -/
theorem exists_distinguished_edge {W : Type} [TopologicalSpace W] {L : Set W} {x₀ : W}
    {ρ : FundamentalGroup W x₀ →* PSL2} (T : DecoratedTriangulation W L ρ) (t : T.tri.Tet)
    (a : Fin 4) :
    ∃ (u : T.tri.Tet) (c d : Fin 4) (hcd : ({c, d} : Finset (Fin 4)).card = 2),
      T.tri.edge u ⟨{c, d}, hcd⟩ ∈ T.H ∧
        corner T.tri T.not_ideal t a ∈ Set.range (edgePath T.tri T.not_ideal u c d) := by
  have h := T.corner_mem t a
  simp only [T.link_eq] at h
  obtain ⟨u, c, d, hcd, he, hp⟩ := h
  exact ⟨u, c, d, hcd, he, hp⟩

/-- The link of the example on the 3-sphere, the square, is a tame link. -/
theorem isTameLink_square : IsTameLink DoubledSphere.link :=
  SpineCalculus.isTameLink_link

/-- For a tame link the notion is the one for links: the triangulation is quasi-regular and the
distinguished edges realise the link, exactly two of them at every vertex. -/
theorem distinguished_of_isTameLink {W : Type} [TopologicalSpace W] [T2Space W] {L : Set W}
    {x₀ : W} {ρ : FundamentalGroup W x₀ →* PSL2} (T : DecoratedTriangulation W L ρ)
    (hL : IsTameLink L) :
    T.tri.IsQuasiRegular ∧ ⋃ e ∈ T.H, T.tri.edgeSet e = L ∧
      ∀ (t : T.tri.Tet) (a : Fin 4),
        {e ∈ T.H | corner T.tri T.not_ideal t a ∈ T.tri.edgeSet e}.ncard = 2 :=
  let K := T.toHTriangulation hL
  ⟨K.quasiRegular, K.union_edges, fun t a => K.two_edges t a _ rfl⟩

/-- In the example on the 3-sphere every vertex is an end of exactly two edges of the square. -/
theorem two_edges_square {x₀ : DoubledSphere.S3}
    {ρ : FundamentalGroup DoubledSphere.S3 x₀ →* PSL2}
    (T : DecoratedTriangulation DoubledSphere.S3 DoubledSphere.link ρ) (t : T.tri.Tet)
    (a : Fin 4) : {e ∈ T.H | corner T.tri T.not_ideal t a ∈ T.tri.edgeSet e}.ncard = 2 :=
  (distinguished_of_isTameLink T isTameLink_square).2.2 t a

/-! ### The link, the count of edges and the lattice of charges -/

/-- A charge encodes the link: two charged D-triangulations with one triangulation and one charge,
whatever their branchings, cocycles and characters, have the same link. -/
theorem link_eq_of_charge_eq {W : Type} [TopologicalSpace W] {L L' : Set W} {x₀ : W}
    {ρ ρ' : FundamentalGroup W x₀ →* PSL2} (T : DTriangulation W L ρ)
    (T' : DTriangulation W L' ρ') (ht : T'.tri = T.tri) (hc : HEq T'.charge T.charge) :
    L' = L := by
  obtain ⟨⟨K, hI, _, H, hL, _, _, _, _, _, _, _, _⟩, c, hc₁⟩ := T
  obtain ⟨⟨K', hI', _, H', hL', _, _, _, _, _, _, _, _⟩, c', hc₁'⟩ := T'
  change K' = K at ht
  subst ht
  change HEq c' c at hc
  obtain rfl := eq_of_heq hc
  have hH : H' = H := Set.ext fun e =>
    (mem_iff_total_eq_zero hc₁' e).trans (mem_iff_total_eq_zero hc₁ e).symm
  rw [hL', hL, hH]

/-- The edges off the link of a charged D-triangulation are as many as its tetrahedra. -/
theorem ncard_undistinguished {W : Type} [TopologicalSpace W] {L : Set W} {x₀ : W}
    {ρ : FundamentalGroup W x₀ →* PSL2} (T : DTriangulation W L ρ) :
    (T.Hᶜ).ncard = Fintype.card T.tri.Tet :=
  ncard_compl_eq_card T.isIntegralCharge

/-- A charged D-triangulation of a tame link has as many edges as vertices and tetrahedra
together: it has `r₁ - r₀` tetrahedra. -/
theorem card_edge_eq_vertices_add_tetrahedra {W : Type} [TopologicalSpace W] [T2Space W]
    {L : Set W} {x₀ : W} {ρ : FundamentalGroup W x₀ →* PSL2} (T : DTriangulation W L ρ)
    (hL : IsTameLink L) :
    Nat.card T.tri.Edge =
      (Set.range fun x : T.tri.Tet × Fin 4 => corner T.tri T.not_ideal x.1 x.2).ncard +
        Fintype.card T.tri.Tet := by
  rw [← Set.ncard_add_ncard_compl T.H, ncard_undistinguished T,
    T.toDecoratedTriangulation.ncard_distinguished hL]

/-- On coherently oriented tetrahedra a charged D-triangulation stays one when a multiple of the
vector of any edge is added to its charge. -/
theorem exists_dTriangulation_add_edgeVector {W : Type} [TopologicalSpace W] {L : Set W} {x₀ : W}
    {ρ : FundamentalGroup W x₀ →* PSL2} (T : DTriangulation W L ρ) (ε : T.tri.Tet → ℤˣ)
    (hε : IsCoherentSign T.tri ε) (e : T.tri.Edge) (k : ℤ) :
    ∃ T' : DTriangulation W L ρ, T'.tri = T.tri ∧ HEq T'.H T.H ∧
      HEq T'.charge fun t s => T.charge t s + k * edgeVector T.tri ε e t s :=
  ⟨{ T with
      charge := fun t s => T.charge t s + k * edgeVector T.tri ε e t s
      isIntegralCharge := isIntegralCharge_add_edgeVector T.tri T.isIntegralCharge ε hε e k },
    rfl, HEq.rfl, HEq.rfl⟩

/-- The orientation signs of the boundary of the 4-simplex alternate. -/
theorem isCoherentSign_pentachoron :
    IsCoherentSign Pentachoron.tri fun t : Fin 5 => (-1) ^ (t : ℕ) := by
  have key : ∀ f : Pentachoron.Pair, (-1 : ℤˣ) ^ ((Pentachoron.side (f, true)).1 : ℕ) *
      Equiv.Perm.sign (Pentachoron.perm f) = -(-1) ^ ((Pentachoron.side (f, false)).1 : ℕ) := by
    decide +kernel
  exact key

/-- The vector of the edge between the vertices `1` and `3` of the boundary of the 4-simplex: on
the three tetrahedra around it the changes of `c(e₀)` are `1, -1, 1` and those of `-c(e₁)` are
`1, 0, 1`, and on the other two tetrahedra nothing changes. -/
theorem edgeVector_pentachoron :
    let w := edgeVector Pentachoron.tri (fun t : Fin 5 => (-1) ^ (t : ℕ))
      (Pentachoron.tri.edge (0 : Fin 5) ⟨{0, 2}, rfl⟩)
    w (0 : Fin 5) ⟨{0, 1}, rfl⟩ = 1 ∧ w (2 : Fin 5) ⟨{0, 1}, rfl⟩ = -1 ∧
      w (4 : Fin 5) ⟨{0, 1}, rfl⟩ = 1 ∧ -w (0 : Fin 5) ⟨{1, 2}, rfl⟩ = 1 ∧
      -w (2 : Fin 5) ⟨{1, 2}, rfl⟩ = 0 ∧ -w (4 : Fin 5) ⟨{1, 2}, rfl⟩ = 1 ∧
      ∀ s, w (1 : Fin 5) s = 0 ∧ w (3 : Fin 5) s = 0 := by
  classical
  intro w
  have hw : ∀ (t : Fin 5) (s : TetEdge), w t s = ((-1 : ℤˣ) ^ (t : ℕ) : ℤˣ) *
      ∑ u : TetEdge, if Pentachoron.edgeLabels t u = {1, 3} then turnSign u s else 0 := fun t s => by
    refine congrArg (_ * ·) (Finset.sum_congr rfl fun u _ => if_congr ?_ rfl rfl)
    rw [Pentachoron.edge_eq_iff]
    exact Eq.congr_right (by decide)
  simp only [hw]
  decide +kernel

/-- The second charge of the boundary of the 4-simplex is the first moved twice along that
edge. -/
theorem movedCharge_eq_add_edgeVector (t : Fin 5) (s : TetEdge) :
    Pentachoron.movedCharge t s = Pentachoron.charge t s +
      2 * edgeVector Pentachoron.tri (fun t : Fin 5 => (-1) ^ (t : ℕ))
        (Pentachoron.tri.edge (0 : Fin 5) ⟨{0, 2}, rfl⟩) t s := by
  classical
  have hw : edgeVector Pentachoron.tri (fun t : Fin 5 => (-1) ^ (t : ℕ))
      (Pentachoron.tri.edge (0 : Fin 5) ⟨{0, 2}, rfl⟩) t s = ((-1 : ℤˣ) ^ (t : ℕ) : ℤˣ) *
      ∑ u : TetEdge, if Pentachoron.edgeLabels t u = {1, 3} then turnSign u s else 0 := by
    refine congrArg (_ * ·) (Finset.sum_congr rfl fun u _ => if_congr ?_ rfl rfl)
    rw [Pentachoron.edge_eq_iff]
    exact Eq.congr_right (by decide)
  rw [hw]
  clear hw
  revert t s
  decide +kernel

/-- One D-triangulation of the sphere has the charges moved along an edge by every integer, so it
carries infinitely many of them. -/
theorem exists_charges_pentachoron (x₀ : DoubledSphere.S3) (k : ℤ) :
    ∃ T : DTriangulation DoubledSphere.S3 Pentachoron.link
        (1 : FundamentalGroup DoubledSphere.S3 x₀ →* PSL2),
      T.tri = Pentachoron.tri ∧ HEq T.charge fun t s => Pentachoron.charge t s +
        k * edgeVector Pentachoron.tri (fun t : Fin 5 => (-1) ^ (t : ℕ))
          (Pentachoron.tri.edge (0 : Fin 5) ⟨{0, 2}, rfl⟩) t s :=
  let ⟨T, h1, _, h3⟩ := exists_dTriangulation_add_edgeVector (Pentachoron.dTriangulation x₀) _
    isCoherentSign_pentachoron (Pentachoron.tri.edge (0 : Fin 5) ⟨{0, 2}, rfl⟩) k
  ⟨T, h1, h3⟩

/-- The values on the eight tetrahedra that have the totals of a charge and are odd along a loop
are the charge of no charged D-triangulation there, whatever space, link or cocycle. -/
theorem not_dTriangulation_oddCharge {L : Set EightSpace} {x₀ : EightSpace}
    {ρ : FundamentalGroup EightSpace x₀ →* PSL2} (T : DTriangulation EightSpace L ρ)
    (ht : T.tri = eightTetrahedra) : ¬ HEq T.charge oddCharge := by
  classical
  obtain ⟨⟨K, hI, _, H, _, _, _, _, _, _, _, _, _⟩, c, hc⟩ := T
  change K = eightTetrahedra at ht
  subst ht
  intro h
  change HEq c oddCharge at h
  obtain rfl := eq_of_heq h
  have hH : H = eightTetrahedra.cyclicEdges (0 : Fin 8) := Set.ext fun e =>
    (mem_iff_total_eq_zero hc e).trans (by
      refine Iff.trans (Eq.to_iff (congrArg (· = 0) (oddCharge_parity.1.2.2 e))) ?_
      split_ifs with h <;> simp [h])
  exact oddCharge_parity.2 (hH ▸ hc)

end QuantumHyperbolic.DTriangulationTest
