import Canon.Published2.Polyhedra.Ball
import Canon.Lemmas.StatementNotions.PLPolytope.Boundary
import Canon.StatementNotions.PLManifold
import Mathlib.Analysis.Convex.GaugeRescale

/-!
# Tests for piecewise-linear balls and spheres

The standard ball and sphere are the unit ball and the unit sphere of `ℝⁿ` for the maximum norm, the
`0`-sphere is a pair of points, and the standard spheres are homeomorphic to the round ones.  The
boundary of a piecewise-linear ball is determined by the ball: it consists of the boundary points of
the ball as a manifold.  All convex polytopes, among them the simplices, are balls; a pair of points
and an arc of a parabola are none.
-/

namespace Published2.PolyhedraBallTests

open Set Topology Polyhedra PLBlob

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ} {B S : Set V}

/-- A point lies in the standard ball when its coordinates have absolute value at most one. -/
theorem mem_ball_iff {x : Fin n → ℝ} : x ∈ ball n ↔ ∀ i, |x i| ≤ 1 := by
  simp only [ball, mem_Icc, Pi.le_def, Pi.neg_apply, Pi.one_apply, abs_le, forall_and]

/-- The standard ball is the closed unit ball for the maximum norm. -/
theorem ball_eq_closedBall (n : ℕ) : ball n = Metric.closedBall (0 : Fin n → ℝ) 1 := by
  ext x
  rw [mem_ball_iff, mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  rfl

/-- The standard sphere is the unit sphere for the maximum norm. -/
theorem sphere_eq_sphere (n : ℕ) : sphere n = Metric.sphere (0 : Fin (n + 1) → ℝ) 1 := by
  rw [sphere, ball_eq_closedBall, frontier_closedBall _ one_ne_zero]

/-- A point lies on the standard sphere when its coordinates have absolute value at most one and one
of them has absolute value one. -/
theorem mem_sphere_iff {x : Fin (n + 1) → ℝ} :
    x ∈ sphere n ↔ (∀ i, |x i| ≤ 1) ∧ ∃ i, |x i| = 1 := by
  have h : x ∈ interior (ball (n + 1)) ↔ ∀ i, -1 < x i ∧ x i < 1 := by
    rw [ball, interior_Icc_pi]; rfl
  have hc : IsClosed (ball (n + 1)) := isClosed_Icc
  rw [sphere, hc.frontier_eq, mem_sdiff, h, mem_ball_iff]
  refine and_congr_right fun hx => ⟨fun h' => ?_, fun ⟨i, hi⟩ h' => ?_⟩
  · by_contra! hne
    exact h' fun i => abs_lt.1 ((hx i).lt_of_ne (hne i))
  · exact (abs_lt.2 (h' i)).ne hi

/-- The standard `0`-sphere consists of the two points `-1` and `1` of the line. -/
theorem sphere_zero : sphere 0 = {fun _ => -1, fun _ => 1} := by
  ext x
  have h (y : Fin 1 → ℝ) : x = y ↔ x 0 = y 0 := by rw [funext_iff, Fin.forall_fin_one]
  rw [mem_sphere_iff, mem_insert_iff, mem_singleton_iff, h, h, or_comm, ← abs_eq zero_le_one]
  exact ⟨fun ⟨_, i, hi⟩ => by rwa [Fin.fin_one_eq_zero i] at hi,
    fun h => ⟨fun i => by rw [Fin.fin_one_eq_zero i]; exact h.le, 0, h⟩⟩

/-- The standard sphere is homeomorphic to the round sphere. -/
theorem nonempty_homeomorph_sphere (n : ℕ) :
    Nonempty (sphere n ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  let L := (EuclideanSpace.equiv (Fin (n + 1)) ℝ).toHomeomorph
  have hi : (interior (L ⁻¹' ball (n + 1))).Nonempty := by
    rw [← L.preimage_interior]
    refine ⟨0, ?_⟩
    rw [mem_preimage, ball, interior_Icc_pi]
    exact fun i => ⟨neg_one_lt_zero, zero_lt_one⟩
  obtain ⟨h, -, -, hf⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    ((convex_Icc _ _).linear_preimage (EuclideanSpace.equiv (Fin (n + 1)) ℝ).toLinearMap) hi
    (L.isCompact_preimage.2 isCompact_Icc).isBounded
  have hf' : h '' (L ⁻¹' sphere n) = Metric.sphere 0 1 :=
    (congrArg (h '' ·) (L.preimage_frontier (ball (n + 1)))).trans hf
  exact ⟨(L.sets rfl).symm.trans ((h.image _).trans (.setCongr hf'))⟩

/-- **The boundary is determined by the ball**: a set is a ball of positive dimension with boundary
`S` when it is piecewise linearly homeomorphic to the cube and `S` consists of its boundary points
as a manifold. -/
theorem isBall_iff : IsBall (n + 1) B S ↔
    Nonempty (PLHomeo (ball (n + 1)) B) ∧ S = boundarySet (n + 1) B := by
  have key (e : PLHomeo (ball (n + 1)) B) :
      (fun x => (e x : V)) '' {x | ↑x ∈ frontier (ball (n + 1))} = boundarySet (n + 1) B := by
    have h (x : ball (n + 1)) :
        ↑x ∈ frontier (ball (n + 1)) ↔ (e x : V) ∈ boundarySet (n + 1) B := by
      refine Iff.trans ?_ (mem_boundarySet_iff_of_germ (k := n + 1) subset_rfl subset_rfl
        e.toHomeomorph x self_mem_nhdsWithin self_mem_nhdsWithin)
      refine Iff.trans ?_ (mem_boundarySet_Icc_iff (fun i => by norm_num) x.2).symm
      refine mem_sphere_iff.trans
        ⟨fun ⟨_, i, hi⟩ => ⟨i, ?_⟩, fun ⟨i, hi⟩ => ⟨mem_ball_iff.1 x.2, i, ?_⟩⟩
      · exact ((abs_eq zero_le_one).1 hi).symm
      · exact (abs_eq zero_le_one).2 hi.symm
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (h x).1 hx
    · intro hy
      have hyB := boundarySet_subset B hy
      refine ⟨e.symm ⟨y, hyB⟩, (h _).2 ?_, ?_⟩ <;> simp [hy]
  exact ⟨fun ⟨e, he⟩ => ⟨⟨e⟩, he ▸ key e⟩, fun ⟨⟨e⟩, hS⟩ => ⟨e, hS ▸ key e⟩⟩

/-- For a compact manifold the notion agrees with the one of the library: the manifold is a ball
when its set of points is one with the boundary of the manifold as its boundary. -/
theorem isBall_manifold_iff (X : Manifold (n + 1)) :
    IsBall (n + 1) X.carrier X.boundary.carrier ↔ X.IsBall := by
  have e : PLHomeo (ball (n + 1)) (cube (n + 1)) := boxToCube fun _ => by norm_num
  exact isBall_iff.trans ⟨fun ⟨⟨f⟩, _⟩ => ⟨f.symm.trans e⟩, fun ⟨f⟩ => ⟨⟨e.trans f.symm⟩, rfl⟩⟩

/-- A convex polytope `P` of positive dimension `n` is a piecewise-linear `n`-ball.  Its boundary
consists of the points on a supporting hyperplane that does not contain `P`. -/
theorem isBall_polytope [FiniteDimensional ℝ V] {P : Set V} (hP : IsPolytope P)
    (h : Module.finrank ℝ (vectorSpan ℝ P) = n + 1) :
    IsBall (n + 1) P
      {x ∈ P | ∃ l : V →ᵃ[ℝ] ℝ, l x = 0 ∧ (∀ y ∈ P, 0 ≤ l y) ∧ ∃ y ∈ P, 0 < l y} := by
  have hne : P.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    rw [vectorSpan_empty, finrank_bot] at h
    omega
  obtain ⟨f⟩ := hP.nonempty_plHomeo_cube hne h
  have e : PLHomeo (ball (n + 1)) (cube (n + 1)) := boxToCube fun _ => by norm_num
  refine isBall_iff.2 ⟨⟨e.trans f.symm⟩, ?_⟩
  ext x
  exact ⟨fun hx => (mem_boundarySet_iff_of_convex hP.convex hP.isCompact h hx.1).2 hx.2,
    fun hx => ⟨boundarySet_subset P hx, (mem_boundarySet_iff_of_convex hP.convex hP.isCompact h
      (boundarySet_subset P hx)).1 hx⟩⟩

/-- A segment is a `1`-ball whose boundary consists of the two end points. -/
theorem isBall_segment {a b : V} (h : a ≠ b) : IsBall 1 (segment ℝ a b) {a, b} := by
  obtain ⟨f, hf⟩ := SeparatingDual.exists_eq_one (R := ℝ) (sub_ne_zero.2 h.symm)
  let p : (Fin 1 → ℝ) →ᵃ[ℝ] V := (AffineMap.lineMap a b).comp
    ((1 / 2 : ℝ) • (AffineMap.proj 0 + AffineMap.const ℝ _ 1))
  let q : V →ᵃ[ℝ] (Fin 1 → ℝ) := AffineMap.pi fun _ =>
    (2 : ℝ) • (f.toLinearMap.toAffineMap - AffineMap.const ℝ V (f a)) - AffineMap.const ℝ V 1
  have hp (x : Fin 1 → ℝ) : p x = a + ((x 0 + 1) / 2) • (b - a) := by
    simp only [p, AffineMap.comp_apply, AffineMap.lineMap_apply_module', add_comm a]
    congr 2
    simp [div_eq_inv_mul, mul_add]
  have hq (x : V) (i : Fin 1) : q x i = 2 * f (x - a) - 1 := by
    simp [q, mul_sub]
  have hqp (x : Fin 1 → ℝ) : q (p x) = x := by
    ext i
    rw [hq, hp, add_sub_cancel_left, map_smul, hf, Fin.fin_one_eq_zero i, smul_eq_mul]
    ring
  have hpm (x : Fin 1 → ℝ) (hx : x ∈ ball 1) : p x ∈ segment ℝ a b := by
    rw [hp, segment_eq_image']
    have := abs_le.1 (mem_ball_iff.1 hx 0)
    exact ⟨(x 0 + 1) / 2, ⟨by linarith, by linarith⟩, rfl⟩
  have hpq (y : V) (hy : y ∈ segment ℝ a b) : q y ∈ ball 1 ∧ p (q y) = y := by
    rw [segment_eq_image'] at hy
    obtain ⟨t, ht, rfl⟩ := hy
    have h (i : Fin 1) : q (a + t • (b - a)) i = 2 * t - 1 := by
      rw [hq, add_sub_cancel_left, map_smul, hf, smul_eq_mul, mul_one]
    refine ⟨mem_ball_iff.2 fun i => ?_, ?_⟩
    · rw [h, abs_le]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · rw [hp, h]
      congr 2
      ring
  let e : PLHomeo (ball 1) (segment ℝ a b) := .ofAffine p q p.continuous_of_finiteDimensional
    (continuous_pi fun i => by simp only [hq]; fun_prop) hpm (fun y hy => (hpq y hy).1)
    (fun x _ => hqp x) fun y hy => (hpq y hy).2
  have hfr : frontier (ball 1) = {fun _ => -1, fun _ => 1} := sphere_zero
  have hm : p (fun _ => -1) = a := by rw [hp]; simp
  have hp1 : p (fun _ => 1) = b := by rw [hp]; simp
  refine ⟨e, ?_⟩
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_ofPred_eq, hfr] at hx
    rcases hx with hx | hx
    · exact Or.inl ((congrArg p hx).trans hm)
    · exact Or.inr ((congrArg p hx).trans hp1)
  · rintro (rfl | rfl)
    · exact ⟨⟨fun _ => -1, mem_ball_iff.2 fun i => by simp⟩, hfr.ge (Or.inl rfl), hm⟩
    · exact ⟨⟨fun _ => 1, mem_ball_iff.2 fun i => by simp⟩, hfr.ge (Or.inr rfl), hp1⟩

/-- The balls of dimension `0` are the points, with empty boundary. -/
theorem isBall_zero_iff : IsBall 0 B S ↔ (∃ x, B = {x}) ∧ S = ∅ := by
  have hb : ball 0 = univ := eq_univ_of_forall fun x => mem_ball_iff.2 fun i => i.elim0
  have h0 : {x : ball 0 | ↑x ∈ frontier (ball 0)} = ∅ := by simp [hb]
  have hx (x : Fin 0 → ℝ) : x = 0 := Subsingleton.elim _ _
  constructor
  · rintro ⟨e, rfl⟩
    refine ⟨⟨e ⟨0, hb ▸ mem_univ _⟩, subset_antisymm (fun y hy => ?_) ?_⟩, by rw [h0, image_empty]⟩
    · have := e.apply_symm_apply ⟨y, hy⟩
      exact (congrArg Subtype.val this).symm.trans
        (congrArg (fun z => (e z : V)) (Subtype.ext (hx _)))
    · exact singleton_subset_iff.2 (e _).2
  · rintro ⟨⟨x, rfl⟩, rfl⟩
    refine ⟨.ofAffine (.const ℝ _ x) (.const ℝ _ 0) continuous_const continuous_const
      (fun _ _ => rfl) (fun _ _ => hb ▸ mem_univ _) (fun y _ => (hx y).symm)
      fun y hy => hy.symm, ?_⟩
    rw [h0, image_empty]

/-- A pair of points, such as the `0`-sphere, is no ball. -/
theorem not_isBall_sphere_zero (n : ℕ) (S : Set (Fin 1 → ℝ)) : ¬ IsBall n (sphere 0) S := by
  rintro ⟨e, -⟩
  have hc : IsConnected (ball n) :=
    ⟨⟨0, mem_ball_iff.2 fun i => by simp⟩, (convex_Icc _ _).isPreconnected⟩
  have hs : IsConnected (sphere 0) := by
    rw [isConnected_iff_connectedSpace] at hc ⊢
    exact e.toHomeomorph.surjective.connectedSpace e.toHomeomorph.continuous
  have h := (hs.image (fun x => x 0) (by fun_prop)).isPreconnected.ordConnected.out
    ⟨fun _ => -1, sphere_zero.ge (Or.inl rfl), rfl⟩ ⟨fun _ => 1, sphere_zero.ge (Or.inr rfl), rfl⟩
  obtain ⟨x, hx, hx0⟩ := h (show (0 : ℝ) ∈ Icc (-1) 1 by simp)
  obtain ⟨-, i, hi⟩ := mem_sphere_iff.1 hx
  rw [Fin.fin_one_eq_zero i, show x 0 = 0 from hx0, abs_zero] at hi
  exact zero_ne_one hi

/-- An arc of a parabola is homeomorphic to a segment, but it is no piecewise-linear ball. -/
theorem not_isBall_parabola (S : Set (ℝ × ℝ)) :
    ¬ IsBall 1 {p : ℝ × ℝ | p.1 ∈ Icc 0 1 ∧ p.2 = p.1 ^ 2} S := by
  rintro ⟨e, -⟩
  have hb (t : ℝ) (ht : |t| ≤ 1) : (fun _ => t : Fin 1 → ℝ) ∈ ball 1 := mem_ball_iff.2 fun _ => ht
  obtain ⟨u, hu, A, hA⟩ := (isPL_iff.1 e.isPL).2 ⟨fun _ => 0, hb 0 (by simp)⟩
  choose! a ha hae using hA
  have hc : ConnectedSpace (ball 1) := isConnected_iff_connectedSpace.1
    ⟨⟨_, hb 0 (by simp)⟩, (convex_Icc _ _).isPreconnected⟩
  have hn : Nontrivial (ball 1) := ⟨⟨_, hb 0 (by simp)⟩, ⟨_, hb 1 (by simp)⟩,
    fun h => zero_ne_one (congrFun (congrArg Subtype.val h) 0)⟩
  have := ConnectedSpace.neBot_nhdsWithin_compl_of_nontrivial_of_t1space
    (⟨fun _ => 0, hb 0 (by simp)⟩ : ball 1)
  have := (infinite_of_mem_nhds _ hu).to_subtype
  obtain ⟨b, hinf⟩ := Finite.exists_infinite_fiber fun x : u => (⟨a x, ha x x.2⟩ : A)
  set T := (fun x : u => (⟨a x, ha x x.2⟩ : A)) ⁻¹' {b}
  obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq (α := T) 3
  obtain ⟨x, y, z, hxy, hxz, hyz, -⟩ := Finset.card_eq_three.1 hs
  have hval (w : T) : (e w.1.1 : ℝ × ℝ) = b.1 0 + w.1.1.1 0 • b.1.linear 1 := by
    have h : (w.1.1.1 : Fin 1 → ℝ) = w.1.1.1 0 • (1 : Fin 1 → ℝ) + 0 := by
      ext i
      simp [Fin.fin_one_eq_zero i]
    calc (e w.1.1 : ℝ × ℝ) = a w.1 w.1.1.1 := hae _ w.1.2
      _ = b.1 w.1.1.1 := by rw [← congrArg Subtype.val (show _ = b from w.2)]
      _ = b.1 0 + w.1.1.1 0 • b.1.linear 1 := by
        conv_lhs => rw [h]
        rw [← vadd_eq_add, AffineMap.map_vadd, map_smul, vadd_eq_add, add_comm]
  have hp (w : T) := (e w.1.1).2.2
  simp only [hval, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hp
  have hne {v w : T} (h : v ≠ w) : v.1.1.1 0 - w.1.1.1 0 ≠ 0 := fun h' => h <| by
    refine Subtype.ext (Subtype.ext (Subtype.ext (funext fun i => ?_)))
    rw [Fin.fin_one_eq_zero i]
    exact sub_eq_zero.1 h'
  have h1 : (b.1.linear 1).1 = 0 := by
    have hx := hp x; have hy := hp y; have hz := hp z
    have h2 : (b.1.linear 1).1 ^ 2 * ((x.1.1.1 0 - y.1.1.1 0) * (x.1.1.1 0 - z.1.1.1 0) *
        (y.1.1.1 0 - z.1.1.1 0)) = 0 := by
      linear_combination (z.1.1.1 0 - y.1.1.1 0) * hx + (x.1.1.1 0 - z.1.1.1 0) * hy +
        (y.1.1.1 0 - x.1.1.1 0) * hz
    simpa [hne hxy, hne hxz, hne hyz] using h2
  have h2 : (b.1.linear 1).2 = 0 := by
    have hx := hp x; have hy := hp y
    rw [h1] at hx hy
    have h2 : (b.1.linear 1).2 * (x.1.1.1 0 - y.1.1.1 0) = 0 := by linear_combination hx - hy
    simpa [hne hxy] using h2
  have h3 : b.1.linear 1 = 0 := Prod.ext h1 h2
  exact hxy (Subtype.ext (Subtype.ext (EquivLike.injective e (Subtype.ext (by
    rw [hval, hval, h3, smul_zero, smul_zero])))))

end Published2.PolyhedraBallTests
