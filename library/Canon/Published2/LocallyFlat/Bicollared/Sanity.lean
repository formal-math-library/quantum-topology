/-
Tests for locally bicollared subsets.
-/
import Canon.Lemmas.Links2.LocallyFlat.Bicollar
import Canon.Lemmas.Manifold3.BicollarNhdExamples
import Canon.Lemmas.Manifold3.Moebius
import Canon.Published2.LocallyFlat.Bicollared
import Canon.Topology.ThreeManifold.NonSeparatingSurface
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv

/-!
# Tests for `Published2.LocallyFlat.IsLocallyBicollared`

* Forms of the definition: with the interval `(-1, 1)`, and with bicollars that meet the subset
  in the level zero alone.
* Links: two-sided subsets, and surfaces in a 3-manifold in the sense of
  `ContinuousMap.IsSurfaceIn`.
* Properties: the condition is local, and an open embedding preserves it; the boundary of a
  locally bicollared subset lies in the boundary of the ambient space.
* Examples: the round sphere; the Möbius band in the open solid torus, which is not two-sided.
* Non-examples: a half-line and a point in the plane, the whole space.
-/

namespace Published2.LocallyFlat.BicollaredSanity

open Set Topology Metric

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-! ### Forms of the definition -/

/-- The form of M. Brown: every point of `S` lies in a relatively open piece `S ∩ U` of `S` for
which there is an open embedding of `(S ∩ U) × (-1, 1)` that is the identity on the level zero. -/
theorem isLocallyBicollared_iff_Ioo (S : Set X) :
    IsLocallyBicollared S ↔ ∀ x ∈ S, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∃ h : (S ∩ U : Set X) × Ioo (-1 : ℝ) 1 → X, IsOpenEmbedding h ∧
        ∀ (y : (S ∩ U : Set X)) (t : Ioo (-1 : ℝ) 1), (t : ℝ) = 0 → h (y, t) = y := by
  refine forall₂_congr fun x _ => exists_congr fun U => and_congr_right fun _ =>
    and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨c⟩
    refine ⟨fun p => c.toFun (p.1, p.2), c.isOpenEmbedding.comp
      (IsOpenEmbedding.id.prodMap isOpen_Ioo.isOpenEmbedding_subtypeVal), fun y t ht => ?_⟩
    simp only [ht]
    exact c.zero y
  · rintro ⟨h, hh, h0⟩
    let u := OpenPartialHomeomorph.univBall (0 : ℝ) 1
    have hu : ∀ t, u t ∈ Ioo (-1 : ℝ) 1 := by
      intro t
      have h1 : u t ∈ ball (0 : ℝ) 1 := by
        rw [← OpenPartialHomeomorph.univBall_target (0 : ℝ) one_pos]
        exact u.map_source (by simp [u])
      rw [Real.ball_eq_Ioo] at h1
      simpa using h1
    have hu' : IsOpenEmbedding fun t => (⟨u t, hu t⟩ : Ioo (-1 : ℝ) 1) := by
      have h2 : IsOpenEmbedding u :=
        u.isOpenEmbedding (OpenPartialHomeomorph.univBall_source 0 1)
      exact .of_comp _ isOpen_Ioo.isOpenEmbedding_subtypeVal h2
    have hc := hh.comp ((IsOpenEmbedding.id (X := (S ∩ U : Set X))).prodMap hu')
    exact ⟨⟨⟨_, hc.continuous⟩, hc, fun y => h0 y _ (OpenPartialHomeomorph.univBall_apply_zero _ _)⟩⟩

/-- The bicollars of the pieces can be taken so small that they meet the whole subset `S` in the
level zero alone. -/
theorem isLocallyBicollared_iff_isolated (S : Set X) :
    IsLocallyBicollared S ↔ ∀ x ∈ S, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∃ c : ContinuousMap.Bicollar
          (⟨Subtype.val, continuous_subtype_val⟩ : C((S ∩ U : Set X), X)),
        ∀ p, c.toFun p ∈ S → p.2 = 0 := by
  constructor
  · intro h x hx
    obtain ⟨U, hU, hxU, ⟨c⟩⟩ := h x hx
    obtain ⟨V, hV, hxV, hVU, hc⟩ := exists_bicollar_subset c ⟨hx, hxU⟩ hU hxU
    refine ⟨V, hV, hxV, ?_⟩
    have hS : S ∩ U ∩ V = S ∩ V := by
      rw [inter_assoc, inter_eq_self_of_subset_right hVU]
    rw [hS] at hc
    obtain ⟨c', hc'U, hc'⟩ := hc
    exact ⟨c', fun p hp => hc' p ⟨hp, hc'U (mem_range_self p)⟩⟩
  · intro h x hx
    obtain ⟨U, hU, hxU, c, -⟩ := h x hx
    exact ⟨U, hU, hxU, ⟨c⟩⟩

/-! ### Links with the library's notions -/

/-- A two-sided subset is locally bicollared. -/
theorem isLocallyBicollared_of_isTwoSided {S : Set X}
    (h : ContinuousMap.IsTwoSided (⟨Subtype.val, continuous_subtype_val⟩ : C(S, X))) :
    IsLocallyBicollared S := by
  exact fun x _ => ⟨univ, isOpen_univ, mem_univ x, nonempty_bicollar_of_eq (inter_univ S).symm h.2⟩

/-- The image of an embedding `f` is locally bicollared exactly when `f` is locally flat in the
sense of the library's surfaces in a 3-manifold: each point of the source has an open neighbourhood
`U` and an open embedding of `U × ℝ` that is `f` on the level zero and meets the image of `f` only
there. -/
theorem isLocallyBicollared_range_iff {f : C(Y, X)} (hf : IsEmbedding f) :
    IsLocallyBicollared (range f) ↔ ∀ y : Y, ∃ U : Set Y, IsOpen U ∧ y ∈ U ∧
      ∃ C : C(U × ℝ, X), IsOpenEmbedding C ∧ (∀ z : U, C (z, 0) = f z) ∧
        ∀ p : U × ℝ, C p ∈ range f → p.2 = 0 := by
  constructor
  · intro h y
    obtain ⟨U, hU, hyU, c, hc⟩ :=
      (isLocallyBicollared_iff_isolated _).1 h (f y) (mem_range_self y)
    let e : f ⁻¹' U ≃ₜ (range f ∩ U : Set X) :=
      (hf.homeomorphImage (f ⁻¹' U)).trans (Homeomorph.setCongr (by
        rw [image_preimage_eq_range_inter]))
    have hφ := c.isOpenEmbedding.comp (e.prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding
    exact ⟨f ⁻¹' U, hU.preimage f.continuous, hyU, ⟨_, hφ.continuous⟩, hφ,
      fun z => c.zero (e z), fun p hp => hc (e p.1, p.2) hp⟩
  · rintro h _ ⟨y, rfl⟩
    obtain ⟨U, hU, hyU, C, hC, hC0, -⟩ := h y
    obtain ⟨V, hV, rfl⟩ := hf.isOpen_iff.1 hU
    refine ⟨V, hV, hyU, nonempty_bicollar_of_isOpenEmbedding hC ?_⟩
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      simp only [hC0]
      exact ⟨mem_range_self _, z.2⟩
    · rintro ⟨⟨z, rfl⟩, hz⟩
      exact ⟨⟨z, hz⟩, hC0 ⟨z, hz⟩⟩

/-- A surface in a 3-manifold, in the sense of the library, has a locally bicollared image. -/
theorem isLocallyBicollared_range_of_isSurfaceIn {F M : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (modelWithCornersEuclideanHalfSpace 2) 1 F]
    [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [T2Space M]
    [SecondCountableTopology M] [IsManifold (modelWithCornersEuclideanHalfSpace 3) 1 M]
    {f : C(F, M)} (h : f.IsSurfaceIn) : IsLocallyBicollared (range f) :=
  (isLocallyBicollared_range_iff h.isClosedEmbedding.isEmbedding).2 h.locallyBicollared

/-! ### Properties -/

/-- The condition is local: `S` is locally bicollared as soon as each of its points has an open
neighbourhood `V` in the ambient space with `S ∩ V` locally bicollared. -/
theorem isLocallyBicollared_of_forall_exists {S : Set X}
    (h : ∀ x ∈ S, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ IsLocallyBicollared (S ∩ V)) :
    IsLocallyBicollared S := by
  intro x hx
  obtain ⟨V, hV, hxV, h⟩ := h x hx
  obtain ⟨U, hU, hxU, h⟩ := h x ⟨hx, hxV⟩
  exact ⟨V ∩ U, hV.inter hU, ⟨hxV, hxU⟩, nonempty_bicollar_of_eq (inter_assoc S V U) h⟩

/-- A relatively open part of a locally bicollared subset is locally bicollared. -/
theorem isLocallyBicollared_inter {S V : Set X} (h : IsLocallyBicollared S) (hV : IsOpen V) :
    IsLocallyBicollared (S ∩ V) := by
  rintro x ⟨hx, hxV⟩
  obtain ⟨U, hU, hxU, ⟨c⟩⟩ := h x hx
  obtain ⟨W, hW, hxW, hWV, c', -⟩ :=
    exists_bicollar_subset c ⟨hx, hxU⟩ (hU.inter hV) ⟨hxU, hxV⟩
  refine ⟨W, hW, hxW, nonempty_bicollar_of_eq ?_ ⟨c'⟩⟩
  ext y
  exact ⟨fun h => ⟨⟨h.1.1, (hWV h.2).2⟩, h.2⟩, fun h => ⟨⟨h.1.1, (hWV h.2).1⟩, h.2⟩⟩

/-- An open embedding carries locally bicollared subsets to locally bicollared subsets. -/
theorem isLocallyBicollared_image {f : X → Y} (hf : IsOpenEmbedding f) {S : Set X}
    (h : IsLocallyBicollared S) : IsLocallyBicollared (f '' S) := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨U, hU, hxU, ⟨c⟩⟩ := h x hx
  exact ⟨f '' U, hf.isOpenMap U hU, mem_image_of_mem f hxU,
    nonempty_bicollar_of_eq (image_inter hf.injective) (nonempty_bicollar_image hf c)⟩

/-- A homeomorphism carries locally bicollared subsets to locally bicollared subsets, and only
them. -/
theorem isLocallyBicollared_image_homeomorph_iff (e : X ≃ₜ Y) (S : Set X) :
    IsLocallyBicollared (e '' S) ↔ IsLocallyBicollared S := by
  refine ⟨fun h => ?_, isLocallyBicollared_image e.isOpenEmbedding⟩
  have := isLocallyBicollared_image e.symm.isOpenEmbedding h
  rwa [← image_comp, e.symm_comp_self, image_id] at this

/-- The boundary of a locally bicollared subset lies in the boundary of the ambient space: at a
point `x` with a chart of `S` in the closed half-space of dimension `k`, the point `x` is a boundary
point of `X`, as a manifold of dimension `k + 1`, exactly when it is a boundary point of `S`. -/
theorem mem_boundary_iff {k : ℕ} [NeZero k] {S : Set X} (h : IsLocallyBicollared S) (x : S)
    (hx : ∃ ψ : OpenPartialHomeomorph S (EuclideanHalfSpace k), x ∈ ψ.source) :
    (x : X) ∈ TopManifold.boundary (k + 1) X ↔ x ∈ TopManifold.boundary k S := by
  obtain ⟨U, hU, hxU, ⟨c⟩⟩ := h x x.2
  let y : (S ∩ U : Set X) := ⟨x, x.2, hxU⟩
  have hj : IsOpenEmbedding (inclusion (inter_subset_left : S ∩ U ⊆ S)) := by
    refine IsOpenEmbedding.inclusion inter_subset_left ?_
    rw [preimage_inter, Subtype.coe_preimage_self, univ_inter]
    exact hU.preimage continuous_subtype_val
  have hy : ∃ ψ : OpenPartialHomeomorph (S ∩ U : Set X) (EuclideanHalfSpace k), y ∈ ψ.source := by
    obtain ⟨ψ, hψ⟩ := hx
    have : Nonempty (S ∩ U : Set X) := ⟨y⟩
    exact ⟨(hj.toOpenPartialHomeomorph _).trans ψ, by simpa using hψ⟩
  have h0 : ∃ φ : OpenPartialHomeomorph ℝ (EuclideanSpace ℝ (Fin 1)), (0 : ℝ) ∈ φ.source :=
    ⟨(EuclideanSpace.equiv (Fin 1) ℝ |>.toHomeomorph.trans
      (Homeomorph.funUnique (Fin 1) ℝ)).symm.toOpenPartialHomeomorph, mem_univ _⟩
  have h1 := TopManifold.mem_boundary_iff_of_isOpenEmbedding (n := k + 1) c.isOpenEmbedding (y, 0)
  have h2 : c.toFun (y, 0) = x := c.zero y
  rw [h2] at h1
  rw [h1, TopManifold.mem_boundary_prod_iff hy h0]
  exact (TopManifold.mem_boundary_iff_of_isOpenEmbedding hj y).symm

/-! ### Examples -/

/-- The round sphere of a normed space, with its radial bicollar `(x, t) ↦ eᵗ x`. -/
theorem isLocallyBicollared_sphere (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsLocallyBicollared (sphere (0 : E) 1) := by
  let e : sphere (0 : E) 1 × ℝ ≃ₜ ({0}ᶜ : Set E) :=
    ((Homeomorph.refl _).prodCongr Real.expOrderIso.toHomeomorph).trans
      (homeomorphUnitSphereProd E).symm
  have hφ : IsOpenEmbedding fun p => (e p : E) :=
    isOpen_compl_singleton.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding
  refine fun x _ => ⟨univ, isOpen_univ, mem_univ x, nonempty_bicollar_of_isOpenEmbedding hφ ?_⟩
  rw [inter_univ]
  ext y
  constructor
  · rintro ⟨a, rfl⟩
    simp [e]
  · intro hy
    exact ⟨⟨y, hy⟩, by simp [e]⟩

/-- The Möbius band in the open solid torus `ℂ × S¹`, the points `(r u, u²)` for `r` real and `u` on
the circle, is locally bicollared: over an arc of the circle, on which there is a continuous square
root, it is a family of lines in the plane. -/
theorem isLocallyBicollared_moebiusBand : IsLocallyBicollared Manifold3.moebiusBand := by
  rintro ⟨z₀, w₀⟩ -
  obtain ⟨s₀, hs₀⟩ := Manifold3.exists_circle_sq_eq w₀
  let W : Set Circle := {w | w ≠ -w₀}
  have hW : IsOpen W := isOpen_ne
  obtain ⟨r, hr, hr2⟩ := Manifold3.exists_continuous_sqrt_of_ne_neg_one
    (fun w : W => (w : Circle) / w₀) (continuous_subtype_val.div' continuous_const) (fun w hw =>
      w.2 (by rw [div_eq_iff_eq_mul.1 hw, neg_one_mul]))
  let s : W → Circle := fun w => r w * s₀
  have hs : Continuous s := hr.mul continuous_const
  have hs2 : ∀ w, s w ^ 2 = w := fun w => by
    rw [mul_pow, hr2, hs₀, div_mul_cancel]
  let e : (ℝ × W) × ℝ ≃ₜ ℂ × W :=
    { toFun := fun p => (((p.1.1 : ℂ) + p.2 * Complex.I) * (s p.1.2 : ℂ), p.1.2)
      invFun := fun q => (((q.1 * ((s q.2)⁻¹ : Circle)).re, q.2), (q.1 * ((s q.2)⁻¹ : Circle)).im)
      left_inv := fun p => by
        have h1 : ((p.1.1 : ℂ) + p.2 * Complex.I) * (s p.1.2 : ℂ) * ((s p.1.2)⁻¹ : Circle) =
            p.1.1 + p.2 * Complex.I := by
          rw [mul_assoc, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, mul_one]
        simp only [h1]
        simp
      right_inv := fun q => by
        refine Prod.ext ?_ rfl
        simp only [Complex.re_add_im]
        rw [mul_assoc, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, mul_one]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hφ : IsOpenEmbedding fun p => ((e p).1, ((e p).2 : Circle)) :=
    (IsOpenEmbedding.id.prodMap hW.isOpenEmbedding_subtypeVal).comp e.isOpenEmbedding
  refine ⟨{p | p.2 ∈ W}, hW.preimage continuous_snd, (Circle.neg_ne_self w₀).symm,
    nonempty_bicollar_of_isOpenEmbedding hφ ?_⟩
  ext ⟨z, w⟩
  constructor
  · rintro ⟨⟨t, v⟩, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨Manifold3.mem_moebiusBand_iff.2 ⟨t, s v, by simp [e], (hs2 v).symm⟩, v.2⟩
  · rintro ⟨h, hw⟩
    obtain ⟨t, u, rfl, hu⟩ := Manifold3.mem_moebiusBand_iff.1 h
    have h2 : (u : ℂ) ^ 2 = (s ⟨w, hw⟩ : ℂ) ^ 2 := by
      rw [← Circle.coe_pow, ← Circle.coe_pow]
      exact congrArg _ (hu.symm.trans (hs2 ⟨w, hw⟩).symm)
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h3 | h3
    · exact ⟨(t, ⟨w, hw⟩), by simp [e, h3]⟩
    · exact ⟨(-t, ⟨w, hw⟩), by simp [e, h3]⟩

/-- The Möbius band in the open solid torus is not two-sided: it is locally bicollared and not
bicollared. -/
theorem not_isTwoSided_moebiusBand : ¬ ContinuousMap.IsTwoSided
    (⟨Subtype.val, continuous_subtype_val⟩ : C(Manifold3.moebiusBand, ℂ × Circle)) := by
  rintro ⟨-, ⟨c⟩⟩
  refine Manifold3.moebiusBand_not_bicollared ⟨fun p => c.toFun (p.1, p.2),
    c.isOpenEmbedding.isEmbedding.comp (IsEmbedding.id.prodMap IsEmbedding.subtypeVal),
    fun x t ht => ?_⟩
  simp only [ht]
  exact c.zero x

/-! ### Non-examples -/

/-- The whole of a nonempty space is not locally bicollared. -/
theorem not_isLocallyBicollared_univ [Nonempty X] : ¬ IsLocallyBicollared (univ : Set X) := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨U, -, hxU, c, hc⟩ := (isLocallyBicollared_iff_isolated _).1 h x (mem_univ x)
  exact one_ne_zero (hc (⟨x, mem_univ x, hxU⟩, 1) (mem_univ _))

/-- A point of the plane is not locally bicollared: its codimension is two. -/
theorem not_isLocallyBicollared_singleton (z : ℂ) : ¬ IsLocallyBicollared ({z} : Set ℂ) := by
  intro h
  obtain ⟨U, -, hzU, ⟨c⟩⟩ := h z rfl
  let y : ({z} ∩ U : Set ℂ) := ⟨z, rfl, hzU⟩
  have : Subsingleton ({z} ∩ U : Set ℂ) :=
    (subsingleton_singleton.anti inter_subset_left).coe_sort
  let γ : Icc (-1 : ℝ) 1 → ℂ := fun t => c.toFun (y, t)
  have hγ : IsEmbedding γ := c.isOpenEmbedding.isEmbedding.comp
    ((isEmbedding_prodMkRight y).comp IsEmbedding.subtypeVal)
  refine Manifold3.not_mem_nhds_range_of_isEmbedding_Icc ?_ hγ ?_
  · rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]
    norm_num
  · refine Filter.mem_of_superset ((c.isOpenEmbedding.isOpenMap _
      (isOpen_univ.prod (isOpen_Ioo (a := (-1 : ℝ)) (b := 1)))).mem_nhds
        ⟨(y, 0), ⟨mem_univ _, by norm_num⟩, rfl⟩) ?_
    rintro _ ⟨⟨y', t⟩, ⟨-, ht⟩, rfl⟩
    exact ⟨⟨t, ht.1.le, ht.2.le⟩, by rw [Subsingleton.elim y' y]⟩

/-- The closed half-line `[0, ∞)` in the plane is not locally bicollared: no product neighbourhood
goes round its end. -/
theorem not_isLocallyBicollared_halfLine :
    ¬ IsLocallyBicollared {z : ℂ | 0 ≤ z.re ∧ z.im = 0} := by
  intro h
  let e : {z : ℂ | 0 ≤ z.re ∧ z.im = 0} ≃ₜ EuclideanHalfSpace 1 :=
    { toFun := fun z => ⟨!₂[z.1.re], by simpa using z.2.1⟩
      invFun := fun x => ⟨(x.1 0 : ℂ), by simpa using x.2⟩
      left_inv := fun z => Subtype.ext (Complex.ext (by simp) (by simpa using z.2.2.symm))
      right_inv := fun x => Subtype.ext (by ext i; fin_cases i; simp)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have h0 : (0 : ℂ) ∈ {z : ℂ | 0 ≤ z.re ∧ z.im = 0} := by simp
  have hb := mem_boundary_iff (k := 1) h ⟨0, h0⟩ ⟨e.toOpenPartialHomeomorph, mem_univ _⟩
  have h1 : TopManifold.boundary 2 ℂ = ∅ :=
    TopManifold.boundary_eq_empty_of_forall_exists_chart fun z =>
      ⟨Complex.orthonormalBasisOneI.repr.toHomeomorph.toOpenPartialHomeomorph, mem_univ _⟩
  rw [h1] at hb
  exact hb.2 ⟨e.toOpenPartialHomeomorph, mem_univ _, by simp [e]⟩

end Published2.LocallyFlat.BicollaredSanity
