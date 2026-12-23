import Canon.Other.Proofs.Lemmas.Manifold.Sphere.Frame
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CircleCurve
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.CurveContraction
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Kuperberg.Swap

/-!
# Codes of diagrams as codes of families of curves

The lists and signs read off a Heegaard diagram are a crossing code of the curves of its circles,
and conversely. Thus Kuperberg's number of a diagram is the contraction of two families of curves,
divided by a power of the dimension.

## Main results

* `IsKuperbergReadOff.isCrossingCode`: from a diagram to curves;
* `Kuperberg.IsCrossingCode.isKuperbergCode`: from curves to a diagram;
* `Kuperberg.kuperbergValue_eq_circleContraction`: the two numbers.
-/

noncomputable section

open Set Filter Module
open scoped Manifold ContDiff Topology

namespace Canon

open Floer.Heegaard

universe u v

section Sign

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {m k : ℕ} {H : CurveSystem S m k} {o : ManifoldOrientation (𝓡 2) S}
  {p : S}

omit [IsManifold (𝓡 2) ∞ S] in
/-- The derivative of a coordinate along a curve is that coordinate of the differential of the
chart at the velocity. -/
theorem hasDerivAt_chart_curve (c : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2)))
    (hc : c ∈ IsManifold.maximalAtlas (𝓡 2) ∞ S) (γ : SimpleClosedCurve (𝓡 2) S) {t : ℝ}
    (ht : γ t ∈ c.source) (i : Fin 2) :
    HasDerivAt (fun s => c (γ s) i)
      (differential (𝓡 2) (𝓡 2) c (γ t) (γ.velocity t) i) t := by
  have hcd : MDifferentiableAt (𝓡 2) (𝓡 2) c (γ t) :=
    (contMDiffAt_of_mem_maximalAtlas hc ht).mdifferentiableAt (by simp)
  have hγd : MDifferentiableAt 𝓘(ℝ) (𝓡 2) γ.toFun t :=
    γ.contMDiff_toFun.mdifferentiableAt (by simp)
  have h : HasMFDerivAt 𝓘(ℝ) (𝓡 2) (c ∘ γ.toFun) t
      ((mfderiv (𝓡 2) (𝓡 2) c (γ t)).comp (mfderiv 𝓘(ℝ) (𝓡 2) γ.toFun t)) :=
    hcd.hasMFDerivAt.comp t hγd.hasMFDerivAt
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (differential (𝓡 2) (𝓡 2) c (γ t)).comp (mfderiv 𝓘(ℝ) (𝓡 2) γ.toFun t)
  have hf : HasFDerivAt (c ∘ γ.toFun) L t := hasMFDerivAt_iff_hasFDerivAt.1 h
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hf.hasDerivAt

omit [IsManifold (𝓡 2) ∞ S] in
/-- Where a chart keeps a coordinate zero along a curve, the differential kills that coordinate
of the velocity. -/
theorem differential_velocity_eq_zero
    (c : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2)))
    (hc : c ∈ IsManifold.maximalAtlas (𝓡 2) ∞ S) (γ : SimpleClosedCurve (𝓡 2) S) {t : ℝ}
    (ht : γ t ∈ c.source) (i : Fin 2) (h : ∀ s, γ s ∈ c.source → c (γ s) i = 0) :
    differential (𝓡 2) (𝓡 2) c (γ t) (γ.velocity t) i = 0 := by
  refine (hasDerivAt_chart_curve c hc γ ht i).unique
    ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_)
  filter_upwards [γ.contMDiff_toFun.continuous.continuousAt.preimage_mem_nhds
    (c.open_source.mem_nhds ht)] with s hs
  exact h s hs

/-- At a crossing, the velocities of an alpha and a beta curve form a positive frame exactly when
in a crossing chart the product of the horizontal and the vertical velocity is positive. -/
theorem isPositiveFrame_velocity_iff (c : H.CrossingChart o p) (γ δ : SimpleClosedCurve (𝓡 2) S)
    {s t : ℝ} (hγ : γ s = p) (hδ : δ t = p) (ha : γ.range ⊆ H.alphaUnion)
    (hb : δ.range ⊆ H.betaUnion) :
    IsPositiveFrame (o.orient (γ s))
        (![γ.velocity s, δ.velocity t] ∘ Fin.cast finrank_euclideanSpace_fin) ↔
      0 < deriv (fun x => c.chart (γ x) 0) s * deriv (fun x => c.chart (δ x) 1) t := by
  have hs : γ s ∈ c.chart.source := hγ ▸ c.mem_source
  have ht : δ t ∈ c.chart.source := hδ ▸ c.mem_source
  have hc := c.isPositive
  obtain ⟨h, hiff⟩ := hc.2 (γ s) hs
  have h10 := differential_velocity_eq_zero c.chart hc.1 γ hs 1 fun x hx =>
    (c.alpha_iff _ hx).1 (ha (mem_range_self x))
  have h01 := differential_velocity_eq_zero c.chart hc.1 δ ht 0 fun x hx =>
    (c.beta_iff _ hx).1 (hb (mem_range_self x))
  rw [(hasDerivAt_chart_curve c.chart hc.1 γ hs 0).deriv,
    (hasDerivAt_chart_curve c.chart hc.1 δ ht 1).deriv, hiff, isPositiveFrame_euclidean_det,
    Matrix.det_fin_two]
  simp only [show δ t = γ s from hδ.trans hγ.symm] at h01 ⊢
  simp [frameMap, h10, h01]

/-- An alpha curve is transverse to a beta curve in a system with crossing charts. -/
theorem isTransverse_of_crossingChart (h : H.IsTransverse o) (γ δ : SimpleClosedCurve (𝓡 2) S)
    (ha : γ.range ⊆ H.alphaUnion) (hb : δ.range ⊆ H.betaUnion) : γ.IsTransverse δ := by
  intro s t hst
  obtain ⟨c⟩ := h (γ s) ⟨ha (mem_range_self s), hb ⟨t, hst.symm⟩⟩
  have hs : γ s ∈ c.chart.source := c.mem_source
  have ht : δ t ∈ c.chart.source := hst ▸ c.mem_source
  have hc := c.isPositive
  have h10 := differential_velocity_eq_zero c.chart hc.1 γ hs 1 fun x hx =>
    (c.alpha_iff _ hx).1 (ha (mem_range_self x))
  have h01 := differential_velocity_eq_zero c.chart hc.1 δ ht 0 fun x hx =>
    (c.beta_iff _ hx).1 (hb (mem_range_self x))
  set D := differential (𝓡 2) (𝓡 2) c.chart (γ s) with hD
  rw [show δ t = γ s from hst.symm, ← hD] at h01
  have hinj : Function.Injective D := (hc.2 (γ s) hs).bijective.1
  have ha0 : D (γ.velocity s) 0 ≠ 0 := fun h0 =>
    γ.immersion s (hinj (show D (γ.velocity s) = D 0 by ext i; fin_cases i <;> simp [h0, h10]))
  have hb1 : D (δ.velocity t) 1 ≠ 0 := fun h1 =>
    δ.immersion t (hinj (show D (δ.velocity t) = D 0 by ext i; fin_cases i <;> simp [h1, h01]))
  refine eq_top_iff.2 fun v _ => ?_
  rw [Submodule.mem_span_pair]
  refine ⟨D v 0 / D (γ.velocity s) 0, D v 1 / D (δ.velocity t) 1, hinj ?_⟩
  ext i
  fin_cases i <;> simp [h10, h01, ha0, hb1]

end Sign

attribute [local instance] PointedHeegaardDiagram.topologicalSpace
  PointedHeegaardDiagram.compactSpace PointedHeegaardDiagram.t2Space
  PointedHeegaardDiagram.chartedSpace PointedHeegaardDiagram.isManifold

open Kuperberg

/-- Angles to times. -/
theorem circleExp_two_pi_mul_div (θ : ℝ) :
    Circle.exp (2 * Real.pi * (θ / (2 * Real.pi))) = Circle.exp θ := by
  rw [mul_div_cancel₀ _ (by positivity : (2 * Real.pi) ≠ 0)]

/-- Two times in one period with the same point on the circle are equal. -/
theorem eq_of_circleExp_two_pi {s t : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) (ht : t ∈ Ico (0 : ℝ) 1)
    (h : Circle.exp (2 * Real.pi * s) = Circle.exp (2 * Real.pi * t)) : s = t := by
  obtain ⟨n, hn⟩ := SimpleClosedCurve.circleExp_two_pi_injective_mod h
  have h1 : (n : ℝ) < 1 := by linarith [hs.1, ht.2]
  have h2 : (-1 : ℝ) < n := by linarith [hs.2, ht.1]
  have : n = 0 := by
    have : n < 1 := by exact_mod_cast h1
    have : -1 < n := by exact_mod_cast h2
    omega
  simp [hn, this]

/-- A velocity in time against an angle. -/
theorem deriv_comp_two_pi (f : ℝ → ℝ) (t : ℝ) :
    deriv (fun x => f (2 * Real.pi * x)) t = 2 * Real.pi * deriv f (2 * Real.pi * t) := by
  simpa using deriv_comp_mul_left (2 * Real.pi) f t

variable {Hd : PointedHeegaardDiagram} {n : ℕ}
  {upper lower : Fin (Hd.genus + Hd.numBasepoints - 1) → List (Fin n)} {isPositive : Fin n → Bool}
  {a b : Fin (Hd.genus + Hd.numBasepoints - 1) → Circle → Hd.surface}

/-- The signs of a diagram are those of the frames of velocities of the curves of its circles. -/
theorem IsKuperbergReadOff.sign_iff {i j} {x y : ℝ}
    (ha : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (a j))
    (hb : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (b i))
    (har : range (a j) = Hd.curves.alpha j) (hbr : range (b i) = Hd.curves.beta i)
    {z : Hd.surface} (hx : a j (Circle.exp x) = z) (hy : b i (Circle.exp y) = z)
    (c : Hd.curves.CrossingChart Hd.orientation z) :
    IsPositiveFrame (Hd.orientation.orient ((SimpleClosedCurve.ofCircle _ ha) (x / (2 * Real.pi))))
        (![(SimpleClosedCurve.ofCircle _ ha).velocity (x / (2 * Real.pi)),
          (SimpleClosedCurve.ofCircle _ hb).velocity (y / (2 * Real.pi))] ∘
          Fin.cast finrank_euclideanSpace_fin) ↔
      0 < deriv (fun t => c.chart (a j (Circle.exp t)) 0) x *
        deriv (fun t => c.chart (b i (Circle.exp t)) 1) y := by
  rw [isPositiveFrame_velocity_iff c _ _ (by simp [circleExp_two_pi_mul_div, hx])
    (by simp [circleExp_two_pi_mul_div, hy])
    (by rw [SimpleClosedCurve.range_ofCircle, har]; exact subset_iUnion _ j)
    (by rw [SimpleClosedCurve.range_ofCircle, hbr]; exact subset_iUnion _ i)]
  simp only [SimpleClosedCurve.ofCircle_apply]
  rw [deriv_comp_two_pi (fun t => c.chart (a j (Circle.exp t)) 0),
    deriv_comp_two_pi (fun t => c.chart (b i (Circle.exp t)) 1),
    mul_div_cancel₀ _ (by positivity : (2 * Real.pi) ≠ 0),
    mul_div_cancel₀ _ (by positivity : (2 * Real.pi) ≠ 0), mul_mul_mul_comm]
  exact mul_pos_iff_of_pos_left (by positivity)

/-- The lists and signs read off a diagram are a crossing code of the curves of its circles. -/
theorem IsKuperbergReadOff.isCrossingCode {point : Fin n ≃ Hd.curves.crossings}
    {θ φ : Fin n → ℝ}
    (h : IsKuperbergReadOff Hd upper lower isPositive point b a θ φ) :
    IsCrossingCode Hd.orientation (fun j => SimpleClosedCurve.ofCircle (a j) (h.2.1 j).1)
      (fun i => SimpleClosedCurve.ofCircle (b i) (h.1 i).1) upper lower isPositive
      (fun p => φ p / (2 * Real.pi)) (fun p => θ p / (2 * Real.pi)) := by
  obtain ⟨hb, ha, hang, hmu, hml, hpu, hpl, hu, hl, hs⟩ := id h
  have hpos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hmem : ∀ x ∈ Ico (0 : ℝ) (2 * Real.pi), x / (2 * Real.pi) ∈ Ico (0 : ℝ) 1 := fun x hx =>
    ⟨div_nonneg hx.1 hpos.le, (div_lt_one hpos).2 hx.2⟩
  exact
  { mem_Ico := fun p => ⟨hmem _ (hang p).2, hmem _ (hang p).1⟩
    existsUnique_upper := h.existsUnique_upper
    existsUnique_lower := h.existsUnique_lower
    pairwise_upper := fun i => (hpu i).imp fun hlt => div_lt_div_of_pos_right hlt hpos
    pairwise_lower := fun j => (hpl j).imp fun hlt => div_lt_div_of_pos_right hlt hpos
    eq_point := fun i j p hi hj => by
      simp [circleExp_two_pi_mul_div, hu i p hi, hl j p hj]
    existsUnique_crossing := fun i j s hs' t ht' hst => by
      simp only [SimpleClosedCurve.ofCircle_apply] at hst
      have hzb : b i (Circle.exp (2 * Real.pi * s)) ∈ Hd.curves.beta i :=
        (hb i).2 ▸ mem_range_self _
      have hza : b i (Circle.exp (2 * Real.pi * s)) ∈ Hd.curves.alpha j := by
        rw [hst]; exact (ha j).2 ▸ mem_range_self _
      set p := point.symm ⟨_, mem_iUnion.2 ⟨j, hza⟩, mem_iUnion.2 ⟨i, hzb⟩⟩ with hp
      have hpt : (point p : Hd.surface) = b i (Circle.exp (2 * Real.pi * s)) := by simp [hp]
      have hi : p ∈ upper i := (hmu i p).2 (hpt ▸ hzb)
      have hj : p ∈ lower j := (hml j p).2 (hpt ▸ hza)
      refine ⟨p, ⟨hi, hj, ?_, ?_⟩, fun q ⟨hqi, _, hqs, _⟩ => ?_⟩
      · refine eq_of_circleExp_two_pi (hmem _ (hang p).1) hs' ((hb i).1.isEmbedding.injective ?_)
        rw [circleExp_two_pi_mul_div, hu i p hi, hpt]
      · refine eq_of_circleExp_two_pi (hmem _ (hang p).2) ht' ((ha j).1.isEmbedding.injective ?_)
        rw [circleExp_two_pi_mul_div, hl j p hj, hpt, hst]
      · refine point.injective (Subtype.ext ?_)
        rw [hpt, ← hqs, circleExp_two_pi_mul_div, hu i q hqi]
    isPositive_iff := fun i j p hi hj => by
      obtain ⟨c⟩ := Hd.isTransverse (point p) (point p).2
      rw [IsKuperbergReadOff.sign_iff (ha j).1 (hb i).1 (ha j).2 (hb i).2 (hl j p hj) (hu i p hi) c]
      exact hs i j p hi hj c }

/-- A crossing code of curves of the circles of a diagram is a code of the diagram. -/
theorem Kuperberg.IsCrossingCode.isKuperbergCode
    (ha : ∀ j, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (a j))
    (hb : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (b i))
    (har : ∀ j, range (a j) = Hd.curves.alpha j) (hbr : ∀ i, range (b i) = Hd.curves.beta i)
    {tA tB : Fin n → ℝ}
    (h : IsCrossingCode Hd.orientation (fun j => SimpleClosedCurve.ofCircle (a j) (ha j))
      (fun i => SimpleClosedCurve.ofCircle (b i) (hb i)) upper lower isPositive tA tB) :
    IsKuperbergCode Hd upper lower isPositive := by
  have hpos : (0 : ℝ) < 2 * Real.pi := by positivity
  choose I hI using fun p => (h.existsUnique_upper p).exists
  choose J hJ using fun p => (h.existsUnique_lower p).exists
  have hIeq : ∀ {p i}, p ∈ upper i → i = I p := fun {p i} hi =>
    (h.existsUnique_upper p).unique hi (hI p)
  have hJeq : ∀ {p j}, p ∈ lower j → j = J p := fun {p j} hj =>
    (h.existsUnique_lower p).unique hj (hJ p)
  set z : Fin n → Hd.surface := fun p => a (J p) (Circle.exp (2 * Real.pi * tA p)) with hz
  have hzB : ∀ p, b (I p) (Circle.exp (2 * Real.pi * tB p)) = z p := fun p =>
    h.eq_point (I p) (J p) p (hI p) (hJ p)
  have hza : ∀ p, z p ∈ Hd.curves.alpha (J p) := fun p => har (J p) ▸ mem_range_self _
  have hzb : ∀ p, z p ∈ Hd.curves.beta (I p) := fun p => hzB p ▸ hbr (I p) ▸ mem_range_self _
  have hdA : ∀ {x : Hd.surface} {j j'}, x ∈ Hd.curves.alpha j → x ∈ Hd.curves.alpha j' → j = j' :=
    fun hx hx' => by_contra fun hne => Set.disjoint_left.1 (Hd.alpha_disjoint hne) hx hx'
  have hdB : ∀ {x : Hd.surface} {i i'}, x ∈ Hd.curves.beta i → x ∈ Hd.curves.beta i' → i = i' :=
    fun hx hx' => by_contra fun hne => Set.disjoint_left.1 (Hd.beta_disjoint hne) hx hx'
  have hinj : Function.Injective z := fun p q hpq => by
    have hJpq : J p = J q := hdA (hza p) (hpq ▸ hza q)
    have hIpq : I p = I q := hdB (hzb p) (hpq ▸ hzb q)
    have htA : tA q = tA p := eq_of_circleExp_two_pi (h.mem_Ico q).1 (h.mem_Ico p).1
      ((ha (J p)).isEmbedding.injective (by
        have := hpq.symm; simp only [hz] at this; rwa [← hJpq] at this))
    have htB : tB q = tB p := eq_of_circleExp_two_pi (h.mem_Ico q).2 (h.mem_Ico p).2
      ((hb (I p)).isEmbedding.injective (by rw [hzB p, hpq, ← hzB q, hIpq]))
    refine (h.existsUnique_crossing (I p) (J p) _ (h.mem_Ico p).2 _ (h.mem_Ico p).1
      (hzB p)).unique ⟨hI p, hJ p, rfl, rfl⟩ ⟨hIpq ▸ hI q, hJpq ▸ hJ q, htB, htA⟩
  have hsurj : ∀ w : Hd.curves.crossings, ∃ p, z p = w := by
    rintro ⟨w, hwa, hwb⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 hwa
    obtain ⟨i, hi⟩ := mem_iUnion.1 hwb
    have hj' : w ∈ range (a j) := (har j).symm ▸ hj
    have hi' : w ∈ range (b i) := (hbr i).symm ▸ hi
    rw [← SimpleClosedCurve.range_ofCircle (ha j)] at hj'
    rw [← SimpleClosedCurve.range_ofCircle (hb i)] at hi'
    obtain ⟨t, ht⟩ := hj'
    obtain ⟨s, hs⟩ := hi'
    obtain ⟨t', htI, ht'⟩ :=
      (SimpleClosedCurve.ofCircle _ (ha j)).periodic.exists_mem_Ico₀ one_pos t
    obtain ⟨s', hsI, hs'⟩ :=
      (SimpleClosedCurve.ofCircle _ (hb i)).periodic.exists_mem_Ico₀ one_pos s
    obtain ⟨p, ⟨hpi, hpj, -, hpt⟩, -⟩ := h.existsUnique_crossing i j s' hsI t' htI
      (by rw [← hs', ← ht', hs, ht])
    refine ⟨p, ?_⟩
    simp only [hz]
    rw [← hJeq hpj, hpt]
    exact ht'.symm.trans ht
  let point : Fin n ≃ Hd.curves.crossings :=
    Equiv.ofBijective (fun p => ⟨z p, mem_iUnion.2 ⟨_, hza p⟩, mem_iUnion.2 ⟨_, hzb p⟩⟩)
      ⟨fun p q hpq => hinj (congrArg Subtype.val hpq),
        fun w => (hsurj w).imp fun p hp => Subtype.ext hp⟩
  have hmem : ∀ x ∈ Ico (0 : ℝ) 1, 2 * Real.pi * x ∈ Ico (0 : ℝ) (2 * Real.pi) := fun x hx =>
    ⟨mul_nonneg hpos.le hx.1, by nlinarith [hx.2]⟩
  refine ⟨point, b, a, fun p => 2 * Real.pi * tB p, fun p => 2 * Real.pi * tA p,
    fun i => ⟨hb i, hbr i⟩, fun j => ⟨ha j, har j⟩,
    fun p => ⟨hmem _ (h.mem_Ico p).2, hmem _ (h.mem_Ico p).1⟩, fun i p => ⟨fun hi => ?_, fun hx => ?_⟩,
    fun j p => ⟨fun hj => ?_, fun hx => ?_⟩,
    fun i => (h.pairwise_upper i).imp fun hlt => mul_lt_mul_of_pos_left hlt hpos,
    fun j => (h.pairwise_lower j).imp fun hlt => mul_lt_mul_of_pos_left hlt hpos,
    fun i p hi => (by rw [hIeq hi]; exact hzB p),
    fun j p hj => (by rw [hJeq hj]; rfl), fun i j p hi hj c => ?_⟩
  · rw [hIeq hi]; exact hzb p
  · rw [hdB hx (hzb p)]; exact hI p
  · rw [hJeq hj]; exact hza p
  · rw [hdA hx (hza p)]; exact hJ p
  · have key := h.isPositive_iff i j p hi hj
    have h2 := IsKuperbergReadOff.sign_iff (x := 2 * Real.pi * tA p) (y := 2 * Real.pi * tB p)
      (ha j) (hb i) (har j) (hbr i) (z := point p) (by rw [hJeq hj]; rfl)
      (by rw [hIeq hi]; exact hzB p) c
    rw [mul_div_cancel_left₀ _ hpos.ne', mul_div_cancel_left₀ _ hpos.ne'] at h2
    exact key.trans h2

namespace Kuperberg

/-- Kuperberg's number is the contraction divided by the power of the dimension. -/
theorem kuperbergValue_eq_circleContraction {k : Type u} [Field k] {H : Type v} [Ring H]
    [HopfAlgebra k H] [Module.Finite k H] {g : ℕ} (upper lower : Fin g → List (Fin n))
    (isPositive : Fin n → Bool) :
    kuperbergValue k H upper lower isPositive = ((finrank k H : k) ^ g)⁻¹ *
      circleContraction k H (Module.finBasis k H) upper lower isPositive :=
  rfl

end Kuperberg

end Canon

end
