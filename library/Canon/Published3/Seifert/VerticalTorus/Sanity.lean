import Canon.Published3.Seifert.VerticalTorus
import Canon.Lemmas.Manifold3.SeifertProduct
import Canon.Lemmas.Links3.Seifert.HopfCollar
import Canon.Manifold3.FibredTube

/-!
# Tests of vertical surfaces and fibred charts

* A set is vertical exactly when it is the union of a family of fibres; complements of vertical sets
  are vertical.  In `F × S¹` the vertical sets are the products `B × S¹`.  In the three-sphere the Clifford torus is vertical for all the Seifert fibrations
  of type `(a, b)`, a great sphere is not vertical for the Hopf fibration.
* The tori of a fibred collar are vertical and all their fibres are regular.  The Clifford torus
  with the Hopf fibration has a fibred collar; exchanging the factors of its torus destroys the
  property.
* A fibred solid torus neighbourhood is a closed embedding of the solid torus, onto a neighbourhood
  of its core, that is linear over all radii.  The fibrations of the three-sphere are linear in the
  solid torus about one core, of their own type and of no product type over a positive radius.
-/

namespace Published3.Seifert

open Set Metric
open scoped Topology

variable {M : Type*} [TopologicalSpace M] {S : Manifold3.SeifertFibration M}

/-! ### Vertical sets -/

/-- Property. A set is vertical exactly when it is the union of a family of fibres. -/
theorem isVertical_iff_exists_sUnion {F : Set M} :
    IsVertical S F ↔ ∃ C ⊆ S.fibres.classes, F = ⋃₀ C := by
  constructor
  · intro h
    refine ⟨{c | c ∈ S.fibres.classes ∧ c ⊆ F}, fun c hc => hc.1, Subset.antisymm ?_ ?_⟩
    · intro x hx
      exact ⟨{y | S.fibres y x}, ⟨S.fibres.mem_classes x, fun y hy => h x hx y (S.fibres.symm hy)⟩,
        S.fibres.refl x⟩
    · rintro x ⟨c, hc, hx⟩
      exact hc.2 hx
  · rintro ⟨C, hC, rfl⟩ x ⟨c, hc, hx⟩ y hxy
    refine ⟨c, hc, ?_⟩
    obtain ⟨z, rfl⟩ := hC hc
    exact S.fibres.trans (S.fibres.symm hxy) hx

/-- Property. The complement of a vertical set is vertical. -/
theorem IsVertical.compl {F : Set M} (h : IsVertical S F) : IsVertical S Fᶜ :=
  fun x hx y hxy hy => hx (h y hy x (S.fibres.symm hxy))

/-- Example. The Clifford torus `‖u‖ = ‖v‖` of the three-sphere is vertical for the Seifert
fibration of every type `(a, b)`. -/
theorem isVertical_cliffordTorus {a b : ℤ} (hab : IsCoprime a b) (ha : a ≠ 0) (hb : b ≠ 0) :
    IsVertical (Manifold3.sphereSeifert a b hab ha hb)
      {x | ‖(x : ℂ × ℂ).1‖ = ‖(x : ℂ × ℂ).2‖} := by
  intro x hx y hxy
  change ‖(y : ℂ × ℂ).1‖ = ‖(y : ℂ × ℂ).2‖
  rw [Manifold3.norm_fst_eq_of_sphereFibres hxy, Manifold3.norm_snd_eq_of_sphereFibres hxy]
  exact hx

/-- Non-example. The great sphere `Im u = 0` of the three-sphere is not vertical for the Hopf
fibration: the fibre through `(1, 0)` leaves it at `(i, 0)`. -/
theorem not_isVertical_greatSphere :
    ¬ IsVertical (Manifold3.sphereSeifert 1 1 isCoprime_one_left one_ne_zero one_ne_zero)
      {x | (x : ℂ × ℂ).1.im = 0} := by
  intro h
  have h1 : ((1, 0) : ℂ × ℂ) ∈ Manifold3.complexUnitSphere := by
    simp [Manifold3.complexUnitSphere]
  have h2 : ((Complex.I, 0) : ℂ × ℂ) ∈ Manifold3.complexUnitSphere := by
    simp [Manifold3.complexUnitSphere]
  have hI : Complex.exp ((Real.pi / 2 : ℝ) * Complex.I) = Complex.I := by
    rw [Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I]
  have h3 := h ⟨_, h1⟩ (by simp) ⟨_, h2⟩
    ⟨Circle.exp (Real.pi / 2), by rw [zpow_one, Circle.coe_exp, hI, mul_one], by simp⟩
  simp at h3

/-- Value. In a product with the circle the vertical subsets are the products with the circle. -/
theorem isVertical_prodCircle_iff {F : Type*} [TopologicalSpace F] (hF : Manifold3.HasDiscNhds F)
    (hM : Manifold3.IsOrientableManifold (F × Circle)) {A : Set (F × Circle)} :
    IsVertical (Manifold3.SeifertFibration.prodCircle hF hM) A ↔ ∃ B : Set F, A = B ×ˢ univ := by
  constructor
  · refine fun h => ⟨Prod.fst '' A, Subset.antisymm (fun x hx => ⟨⟨x, hx, rfl⟩, trivial⟩) ?_⟩
    rintro y ⟨⟨x, hx, hxy⟩, -⟩
    exact h x hx y hxy
  · rintro ⟨B, rfl⟩ x hx y hxy
    exact ⟨(show x.1 = y.1 from hxy) ▸ hx.1, trivial⟩

/-- Non-example. A section of the product is not vertical. -/
theorem not_isVertical_section {F : Type*} [TopologicalSpace F] [Nonempty F]
    (hF : Manifold3.HasDiscNhds F) (hM : Manifold3.IsOrientableManifold (F × Circle)) :
    ¬ IsVertical (Manifold3.SeifertFibration.prodCircle hF hM) {x | x.2 = 1} := fun h => by
  obtain ⟨a⟩ := ‹Nonempty F›
  have h1 : (-1 : Circle) = 1 := h (a, 1) rfl (a, -1) rfl
  have h2 := congrArg (Subtype.val) h1
  norm_num at h2

/-! ### Fibred collars -/

/-- Property. The tori of a fibred collar are vertical. -/
theorem IsFibredCollar.isVertical {c : (Circle × Circle) × ℝ → M} (h : IsFibredCollar S c) (t : ℝ) :
    IsVertical S (range fun p => c (p, t)) := by
  rintro _ ⟨⟨u, v⟩, rfl⟩ y hy
  obtain ⟨w, rfl⟩ : y ∈ range fun w => c ((u, w), t) := h.2 u v t ▸ hy
  exact ⟨(u, w), rfl⟩

/-- Property. The fibres in a fibred collar are regular: each is the core of a fibred solid torus
neighbourhood of multiplicity one. -/
theorem IsFibredCollar.exists_fibredTube {c : (Circle × Circle) × ℝ → M} (h : IsFibredCollar S c)
    (u : Circle) (t : ℝ) :
    ∃ V : S.FibredTube, V.α = 1 ∧ V.core = range fun w => c ((u, w), t) := by
  have := S.t2Space
  have hfib : ∀ u v t y, S.fibres (c ((u, v), t)) y ↔ ∃ w, c ((u, w), t) = y := fun u v t y =>
    Set.ext_iff.1 (h.2 u v t) y
  let f : closedBall (0 : ℂ) 1 × Circle → (Circle × Circle) × ℝ := fun x =>
    ((u * Circle.exp (x.1 : ℂ).re, x.2), t + (x.1 : ℂ).im)
  have hf : Continuous f := by fun_prop
  have hinj1 : ∀ z z' : closedBall (0 : ℂ) 1,
      u * Circle.exp (z : ℂ).re = u * Circle.exp (z' : ℂ).re →
        t + (z : ℂ).im = t + (z' : ℂ).im → z = z' := by
    intro z z' h1 h2
    have hre : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ).re ∈ Icc (-1 : ℝ) 1 := fun z =>
      abs_le.1 ((Complex.abs_re_le_norm _).trans (mem_closedBall_zero_iff.1 z.2))
    have hpi := Real.pi_gt_three
    exact Subtype.ext (Complex.ext (Circle.exp_injOn_Icc (by linarith) (hre z) (hre z')
      (mul_left_cancel h1)) (add_left_cancel h2))
  have hfinj : Function.Injective f := by
    rintro ⟨z, w⟩ ⟨z', w'⟩ h1
    obtain ⟨⟨h2, h3⟩, h4⟩ := Prod.ext_iff.1 h1 |>.imp_left Prod.ext_iff.1
    exact Prod.ext (hinj1 z z' h2 h4) h3
  refine ⟨{ toFun := c ∘ f
            p := 0
            α := 1
            isClosedEmbedding :=
              (h.1.continuous.comp hf).isClosedEmbedding (h.1.injective.comp hfinj)
            isCoprime := by simpa using isCoprime_one_right
            α_pos := one_pos
            comap_fibres := ?_
            mem_range_of_rel := ?_
            range_mem_nhdsSet := ?_ }, rfl, ?_⟩
  · ext x y
    rw [Setoid.comap_rel]
    constructor
    · intro hxy
      obtain ⟨w, hw⟩ := (hfib _ _ _ _).1 hxy
      obtain ⟨⟨h2, -⟩, h4⟩ := Prod.ext_iff.1 (h.1.injective hw) |>.imp_left Prod.ext_iff.1
      refine ⟨y.2 / x.2, ?_, ?_⟩
      · rw [hinj1 _ _ h2 h4]
        simp
      · simp
    · rintro ⟨θ, h1, h2⟩
      have h3 : y.1 = x.1 := Subtype.ext (by simpa using h1)
      exact (hfib _ _ _ _).2 ⟨y.2, by simp only [f, Function.comp_apply, h3]⟩
  · rintro _ y hxy ⟨x, rfl⟩
    obtain ⟨w, rfl⟩ := (hfib _ _ _ _).1 hxy
    exact ⟨(x.1, w), rfl⟩
  · rw [mem_nhdsSet_iff_forall]
    rintro _ ⟨⟨z, w⟩, hz, rfl⟩
    have hz' : (z : ℂ) = 0 := hz
    rw [range_comp]
    refine h.1.isOpenMap.image_mem_nhds ?_
    have hO : IsOpen ((((u * ·) '' (Circle.exp '' Ioo (-1 / 2) (1 / 2))) ×ˢ (univ : Set Circle)) ×ˢ
        Ioo (t - 1 / 2) (t + 1 / 2)) :=
      (((isOpenMap_mul_left u) _ (isLocalHomeomorph_circleExp.isOpenMap _ isOpen_Ioo)).prod
        isOpen_univ).prod isOpen_Ioo
    refine Filter.mem_of_superset
      (hO.mem_nhds ⟨⟨⟨_, ⟨0, by norm_num, rfl⟩, ?_⟩, mem_univ _⟩, ?_⟩) ?_
    · simp [f, hz']
    · simp [f, hz']
    · rintro ⟨⟨_, w'⟩, r⟩ ⟨⟨⟨_, ⟨s, hs, rfl⟩, rfl⟩, -⟩, hr⟩
      refine ⟨(⟨⟨s, r - t⟩, mem_closedBall_zero_iff.2 ?_⟩, w'), by simp [f]⟩
      rw [Complex.norm_def, Complex.normSq_mk]
      refine Real.sqrt_le_one.2 ?_
      obtain ⟨h1, h2⟩ := hs
      obtain ⟨h3, h4⟩ := hr
      nlinarith
  · ext y
    constructor
    · rintro ⟨⟨z, w⟩, hz, rfl⟩
      have hz' : (z : ℂ) = 0 := hz
      exact ⟨w, by simp [f, hz']⟩
    · rintro ⟨w, rfl⟩
      exact ⟨(⟨0, by simp⟩, w), rfl, by simp [f]⟩

/-- Example. The Clifford torus with the Hopf fibration of the three-sphere has a fibred collar. -/
theorem isFibredCollar_hopfCollar :
    IsFibredCollar (Manifold3.sphereSeifert 1 1 isCoprime_one_left one_ne_zero one_ne_zero)
      hopfCollar := by
  refine ⟨isOpenEmbedding_hopfCollar, fun u v t => Subset.antisymm ?_ ?_⟩
  · rintro y ⟨θ, h1, h2⟩
    refine ⟨θ * v, Subtype.ext (Prod.ext ?_ ?_)⟩
    · rw [h1, zpow_one]
      simp only [hopfCollar, Circle.coe_mul]
      ring
    · rw [h2, zpow_one]
      simp only [hopfCollar, Circle.coe_mul]
      ring
  · rintro _ ⟨w, rfl⟩
    refine ⟨w / v, ?_, ?_⟩
    · rw [zpow_one]
      simp only [hopfCollar, Circle.coe_mul, Circle.coe_div]
      field_simp [Circle.coe_ne_zero]
    · rw [zpow_one]
      simp only [hopfCollar, Circle.coe_div]
      field_simp [Circle.coe_ne_zero]

/-- Non-example. With the two factors of the torus exchanged the same map is still an open
embedding, but no fibred collar: the circles of the second factor cross the fibres. -/
theorem not_isFibredCollar_swap :
    ¬ IsFibredCollar (Manifold3.sphereSeifert 1 1 isCoprime_one_left one_ne_zero one_ne_zero)
      fun p => hopfCollar (p.1.swap, p.2) := by
  intro h
  have h1 : hopfCollar ((1, Circle.exp Real.pi), 0) ∈
      {y | (Manifold3.sphereSeifert 1 1 isCoprime_one_left one_ne_zero one_ne_zero).fibres
        (hopfCollar ((1, 1), 0)) y} := by
    rw [isFibredCollar_hopfCollar.2 1 1 0]
    exact ⟨_, rfl⟩
  obtain ⟨w, hw⟩ := (h.2 1 1 0).subset h1
  have h2 := isOpenEmbedding_hopfCollar.injective hw
  have h3 : (1 : Circle) = Circle.exp Real.pi := congrArg (fun q => q.1.2) h2
  have h4 := congrArg (fun z : Circle => (z : ℂ).re) h3
  norm_num [Circle.coe_exp] at h4

/-! ### Linear fibrations of a solid torus -/

/-- Property. A fibred solid torus neighbourhood, in the sense of the library, is a closed embedding
of the solid torus onto a neighbourhood of its core that is linear over all radii. -/
theorem exists_fibredTube_iff {e : closedBall (0 : ℂ) 1 × Circle → M} {p : ℤ} {α : ℕ} :
    (∃ V : S.FibredTube, V.toFun = e ∧ V.p = p ∧ V.α = α) ↔
      IsCoprime p (α : ℤ) ∧ 0 < α ∧ Topology.IsClosedEmbedding e ∧
        range e ∈ 𝓝ˢ (e '' {x | (x.1 : ℂ) = 0}) ∧ IsLinearOn S e p α (Icc 0 1) := by
  constructor
  · rintro ⟨V, rfl, rfl, rfl⟩
    refine ⟨V.isCoprime, V.α_pos, V.isClosedEmbedding, V.range_mem_nhdsSet, fun x _ => ?_⟩
    have h : ∀ y, S.fibres (V.toFun x) (V.toFun y) ↔ Manifold3.fibredSolidTorus V.p V.α x y :=
      fun y => by rw [← V.comap_fibres]; rfl
    ext y
    constructor
    · intro hy
      obtain ⟨z, rfl⟩ := V.mem_range_of_rel _ y hy ⟨x, rfl⟩
      exact ⟨z, (h z).1 hy, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact (h z).2 hz
  · rintro ⟨h1, h2, h3, h4, h5⟩
    have hx : ∀ x : closedBall (0 : ℂ) 1 × Circle, ‖(x.1 : ℂ)‖ ∈ Icc (0 : ℝ) 1 := fun x =>
      ⟨norm_nonneg _, mem_closedBall_zero_iff.1 x.1.2⟩
    refine ⟨{ toFun := e
              p := p
              α := α
              isClosedEmbedding := h3
              isCoprime := h1
              α_pos := h2
              comap_fibres := ?_
              mem_range_of_rel := ?_
              range_mem_nhdsSet := h4 }, rfl, rfl, rfl⟩
    · ext x y
      rw [Setoid.comap_rel]
      refine (Set.ext_iff.1 (h5 x (hx x)) (e y)).trans ⟨?_, fun h => ⟨y, h, rfl⟩⟩
      rintro ⟨z, hz, hzy⟩
      rwa [← h3.injective hzy]
    · rintro _ y hxy ⟨x, rfl⟩
      obtain ⟨z, -, rfl⟩ := (h5 x (hx x)).subset hxy
      exact ⟨z, rfl⟩

/-- Example. The Seifert fibration of type `(a, b)` of the three-sphere is linear of type `(a, b)`
over all radii in the solid torus `‖u‖ ≤ 4/5`. -/
theorem isLinearOn_sphereTorus {a b : ℤ} (hab : IsCoprime a b) (ha : a ≠ 0) (hb : b ≠ 0) :
    IsLinearOn (Manifold3.sphereSeifert a b hab ha hb) sphereTorus a b univ := by
  intro x _
  have h : ∀ y, (Manifold3.sphereFibres a b).r (sphereTorus x) (sphereTorus y) ↔
      (Manifold3.fibredSolidTorus a b).r x y := fun y => by
    have := Manifold3.sphereFibres_rel_iff_sphereChart a b (Manifold3.sphereChart.symm x)
      (Manifold3.sphereChart.symm y)
    rwa [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply] at this
  ext y
  constructor
  · intro hy
    have hy' : ‖(y : ℂ × ℂ).1‖ ≤ 4 / 5 := by
      rw [Manifold3.norm_fst_eq_of_sphereFibres hy]
      exact (Manifold3.sphereChart.symm x).2
    have hz : sphereTorus (Manifold3.sphereChart ⟨y, hy'⟩) = y := by
      rw [sphereTorus, Homeomorph.symm_apply_apply]
    exact ⟨_, (h _).1 (hz.symm ▸ hy : (Manifold3.sphereFibres a b).r _ _), hz⟩
  · rintro ⟨z, hz, rfl⟩
    exact (h z).2 hz

/-- Value. Over the radius `0` alone the type is not determined: the core is a fibre of every fibred
solid torus, so the same fibration is linear of every type `(p, q)` with `q ≠ 0` there. -/
theorem isLinearOn_sphereTorus_zero {a b : ℤ} (hab : IsCoprime a b) (ha : a ≠ 0) (hb : b ≠ 0)
    (p : ℤ) {q : ℤ} (hq : q ≠ 0) :
    IsLinearOn (Manifold3.sphereSeifert a b hab ha hb) sphereTorus p q {0} := by
  rintro ⟨z, w⟩ hz
  obtain rfl : z = ⟨0, by simp⟩ := Subtype.ext (norm_eq_zero.1 hz)
  rw [isLinearOn_sphereTorus hab ha hb _ (mem_univ _)]
  congr 1
  ext y
  exact (Manifold3.fibredSolidTorus_rel_core hb w y).trans
    (Manifold3.fibredSolidTorus_rel_core hq w y).symm

/-- Non-example. Over a positive radius the fibration of type `(a, b)` of the three-sphere is not
the product fibration of the solid torus, that of type `(0, 1)`. -/
theorem not_isLinearOn_sphereTorus {a b : ℤ} (hab : IsCoprime a b) (ha : a ≠ 0) (hb : b ≠ 0)
    {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    ¬ IsLinearOn (Manifold3.sphereSeifert a b hab ha hb) sphereTorus 0 1 {r} := by
  intro h
  obtain ⟨θ, hθ⟩ := Manifold3.exists_zpow_eq ha (Circle.exp Real.pi)
  have hn : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr.1.le]
  let x : closedBall (0 : ℂ) 1 × Circle := (⟨r, by rw [mem_closedBall_zero_iff, hn]; exact hr.2⟩, 1)
  have h1 := h x hn
  rw [isLinearOn_sphereTorus hab ha hb x (mem_univ _)] at h1
  obtain ⟨η, h2, -⟩ := (sphereTorus_injective.image_injective h1).subset
    (show Manifold3.solidTorusAct a b θ x ∈ _ from ⟨θ, rfl, rfl⟩)
  rw [Manifold3.solidTorusAct_fst, hθ, zpow_zero, Circle.coe_one, one_mul] at h2
  have h3 : (-1 : ℂ) * r = r := by simpa [Circle.coe_exp] using h2
  have h4 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.1.ne'
  have h5 : (-1 : ℂ) = 1 := mul_right_cancel₀ h4 (h3.trans (one_mul _).symm)
  norm_num at h5

end Published3.Seifert
