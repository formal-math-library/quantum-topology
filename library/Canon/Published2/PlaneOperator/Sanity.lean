/-
Tests for Cauchy-Riemann operators on plane regions.
-/
import Canon.Lemmas.Links2.PlaneEnds
import Canon.Lemmas.Links2.TotallyRealProjection
import Canon.Published2.PlaneOperator
import Canon.Published2.StripLikeEnd

/-!
# Tests for Cauchy-Riemann operators on plane regions

The operators of the library on the strip and on the triangle are cases of the operator here, and so
is the term of order zero at the third corner of the triangle.  The operator changes with the
coordinates as its terms of order zero do.

The strip and the triangle have strip-like ends, the disc has none, and a square has no smooth
boundary.  Smooth paths of totally real subspaces that meet at angles at both ends are an admissible
boundary condition on the strip.  Boundary conditions that jump, that never come to rest or that
approach a complex line are not.
-/

namespace Published2.PlaneOperator.Sanity

open Set HeegaardFloer FarFloer.ContactIndependence FloerAnalysis Topology Published2.Links

open scoped Manifold ContDiff

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The strip.**  The operator of a representative of a class of Whitney disks is the
Cauchy-Riemann operator on the strip with the weight `1`. -/
theorem stripRep_operator {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
    (r : StripRep d X) (J : ℝ → ∀ x : X,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :
    r.operator J = cauchyRiemann strip 1 (fun p => (r.coframe p).comp
      ((J p.1 (r.map p) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)).comp (r.frame p))) r.potential := by
  funext ξ p
  simp only [StripRep.operator, cauchyRiemann, Pi.one_apply, one_smul]
  rfl

/-- **The triangle.**  The operator of a representative of a class of Whitney triangles is the
Cauchy-Riemann operator on the punctured strip with the weight of the triangle. -/
theorem triangleOperator_eq {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
    (r : StripRep d X) (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) :
    triangleOperator r K =
      cauchyRiemann triangleStrip triangleWeight (frameStructure r K) r.potential := by
  funext ξ p
  simp only [triangleOperator, cauchyRiemann]
  split_ifs with hp
  · rw [triangleStrip, sdiff_eq, fderivWithin_inter (isOpen_compl_singleton.mem_nhds hp.2)]
  · rfl

/-- The operator vanishes off the region. -/
theorem cauchyRiemann_of_notMem {U : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ} {A B : ℝ × ℝ → V →L[ℝ] V}
    {ξ : ℝ × ℝ → V} {p : ℝ × ℝ} (hp : p ∉ U) : cauchyRiemann U ρ A B ξ p = 0 :=
  if_neg hp

/-- **Holomorphic functions** are the solutions of the equation with the complex structure `i` and
no term of order zero. -/
theorem cauchyRiemann_holomorphic {U : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ} {f : ℂ → ℂ} {p : ℝ × ℝ}
    (hU : UniqueDiffWithinAt ℝ U p) (hf : DifferentiableAt ℂ f (Complex.equivRealProdCLM.symm p)) :
    cauchyRiemann U ρ (fun _ => Complex.I • ContinuousLinearMap.id ℝ ℂ) 0
      (f ∘ Complex.equivRealProdCLM.symm) p = 0 := by
  by_cases hp : p ∈ U
  · have h := (hf.hasFDerivAt.restrictScalars ℝ).comp p
      Complex.equivRealProdCLM.symm.hasFDerivAt
    rw [cauchyRiemann, if_pos hp, h.hasFDerivWithinAt.fderivWithin hU]
    have e1 : Complex.equivRealProdCLM.symm (1, 0) = 1 := by
      simp [Complex.ext_iff]
    have e2 : Complex.equivRealProdCLM.symm (0, 1) = Complex.I := by
      simp [Complex.ext_iff]
    simp [e1, e2, fderiv_eq_smul_deriv, ← mul_assoc]
  · exact cauchyRiemann_of_notMem hp

/-- In the coordinates of the strip itself nothing changes. -/
theorem termAtEnd_id {A B : ℝ × ℝ → V →L[ℝ] V} {q : ℝ × ℝ} (hq : q ∈ strip) :
    termAtEnd id A B q = B q := by
  have h : UniqueDiffWithinAt ℝ strip q :=
    (uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ q hq
  rw [termAtEnd, fderivWithin_id h]
  ext v
  simp

/-- **The third corner of the triangle.**  In the coordinates of this corner the term of order zero
is the one of the library. -/
theorem termAtEnd_cornerPoint {d : ℕ} {A B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {q : ℝ × ℝ}
    (hq : q ∈ strip) (ht : q.2 < 0) : termAtEnd cornerPoint A B q =
      (scaleBy (starRingEnd ℂ (cornerDerivative q)) (A (cornerPoint q))).comp
        (B (cornerPoint q)) := by
  have h : UniqueDiffWithinAt ℝ strip q :=
    (uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ q hq
  rw [termAtEnd, (FarFloer.Signs.hasFDerivAt_cornerPoint ht).hasFDerivWithinAt.fderivWithin h]
  ext v
  simp [scaleBy, sub_eq_add_neg]

/-- **Change of coordinates.**  Let `e` be coordinates with the complex derivative `a + i b` at `q`.
Then the operator of the coefficients in these coordinates carries `ξ ∘ e` to the value of the
operator at `ξ`, times the conjugate of `a + i b` in the complex structure `A`. -/
theorem cauchyRiemann_comp {U : Set (ℝ × ℝ)} {A B : ℝ × ℝ → V →L[ℝ] V} {e : ℝ × ℝ → ℝ × ℝ}
    {ξ : ℝ × ℝ → V} {q : ℝ × ℝ} {a b : ℝ} {E : ℝ × ℝ →L[ℝ] ℝ × ℝ} (hq : q ∈ strip) (hp : e q ∈ U)
    (hA : ∀ v, A (e q) (A (e q) v) = -v) (he : HasFDerivWithinAt e E strip q)
    (hU : Filter.Tendsto e (nhdsWithin q strip) (nhdsWithin (e q) U)) (h1 : E (1, 0) = (a, b))
    (h2 : E (0, 1) = (-b, a)) (hξ : DifferentiableWithinAt ℝ ξ U (e q)) :
    cauchyRiemann strip 1 (A ∘ e) (termAtEnd e A B) (ξ ∘ e) q =
      a • cauchyRiemann U 1 A B ξ (e q) - b • A (e q) (cauchyRiemann U 1 A B ξ (e q)) := by
  have h : UniqueDiffWithinAt ℝ strip q :=
    (uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ q hq
  have hd := (hξ.hasFDerivWithinAt.comp_of_tendsto q he hU).fderivWithin h
  have e1 : ((a, b) : ℝ × ℝ) = a • (1, 0) + b • (0, 1) := by simp
  have e2 : ((-b, a) : ℝ × ℝ) = -b • (1, 0) + a • (0, 1) := by simp
  simp only [cauchyRiemann, if_pos hq, if_pos hp, hd, termAtEnd, he.fderivWithin h, h1,
    ContinuousLinearMap.comp_apply, h2, Pi.one_apply, one_smul, Function.comp_apply]
  rw [e1, e2]
  simp only [map_add, map_smul, hA, sub_apply, smul_apply, ContinuousLinearMap.id_apply]
  simp only [smul_add, smul_neg, neg_smul]
  abel

/-- The coordinate `s + i t` is holomorphic. -/
theorem cauchyRiemann_coordinate :
    cauchyRiemann univ 1 (fun _ => Complex.I • ContinuousLinearMap.id ℝ ℂ) 0
      Complex.equivRealProdCLM.symm 0 = 0 :=
  cauchyRiemann_holomorphic (f := id) uniqueDiffWithinAt_univ differentiableAt_id

/-- The weight multiplies the term of order zero too. -/
theorem cauchyRiemann_const :
    cauchyRiemann univ (fun _ => 2) (fun _ => 0) (fun _ => ContinuousLinearMap.id ℝ ℝ)
        (fun _ => 1) 0 =
      2 := by
  simp [cauchyRiemann]

/-- A function of the strip that depends on `s` alone has itself as limit. -/
theorem convergesAtEnd_of_eqOn {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : ℝ × ℝ → W} {l : ℝ → W} (h : ∀ p ∈ strip, f p = l p.1) (σ : ℤˣ) :
    ConvergesAtEnd f l σ := fun n => ⟨1, one_pos, 0, 0, fun p hp _ => by
  rw [iteratedFDerivWithin_congr (f := fun _ => 0) (fun q hq => sub_eq_zero.2 (h q hq)) hp]
  simp [iteratedFDerivWithin_fun_zero]⟩

/-- **Constant terms.**  On the strip a constant term of order zero has itself as limit at both
ends. -/
theorem hasAsymptotics_const (A : ℝ × ℝ → V →L[ℝ] V) (T : V →L[ℝ] V) :
    HasAsymptotics strip A (fun _ : ℤˣ => id) id (fun _ _ => T) fun _ => T :=
  ⟨contDiffOn_const, fun σ => convergesAtEnd_of_eqOn (fun _ hp => termAtEnd_id hp) σ⟩

/-- The constant term `1` does not have the limit zero. -/
theorem not_hasAsymptotics_zero :
    ¬ HasAsymptotics strip (fun _ => 0) (fun _ : Unit => id) (fun _ => 1) (fun _ _ => 0)
      fun _ => ContinuousLinearMap.id ℝ ℝ := fun h => by
  obtain ⟨δ, hδ, C, R, hC⟩ := h.convergesAtEnd () 0
  have h1 : Filter.Tendsto (fun t : ℝ => C * Real.exp (-(δ * t))) Filter.atTop (nhds (C * 0)) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (Filter.tendsto_id.const_mul_atTop hδ)).const_mul C
  have h2 : (1 : ℝ) ≤ C * 0 := ge_of_tendsto h1 <| by
    filter_upwards [Filter.eventually_ge_atTop 0, Filter.eventually_ge_atTop R] with t h0 hR
    have hp : ((0, t) : ℝ × ℝ) ∈ strip := ⟨left_mem_Icc.2 zero_le_one, trivial⟩
    have h3 := hC (0, t) hp (by simpa using hR)
    simpa [norm_iteratedFDerivWithin_zero, termAtEnd_id hp, abs_of_nonneg h0] using h3
  norm_num at h2

/-- **Different limits.**  A term that grows from `0` to `1` in the direction `t` has the limit `0`
at the end `t → -∞` and the limit `1` at the end `t → ∞`. -/
theorem hasAsymptotics_step :
    HasAsymptotics strip (fun _ => 0) (fun _ : ℤˣ => id) id
      (fun σ _ => if σ = 1 then ContinuousLinearMap.id ℝ ℝ else 0)
      fun p => Real.smoothTransition p.2 • ContinuousLinearMap.id ℝ ℝ where
  contDiffOn := ((Real.smoothTransition.contDiff.comp contDiff_snd).smul contDiff_const).contDiffOn
  convergesAtEnd σ n := ⟨1, one_pos, 0, 2, fun p hp ht => by
    have h : (fun q : ℝ × ℝ => termAtEnd id (fun _ => 0)
        (fun p => Real.smoothTransition p.2 • ContinuousLinearMap.id ℝ ℝ) q -
          if σ = 1 then ContinuousLinearMap.id ℝ ℝ else 0) =ᶠ[nhdsWithin p strip] fun _ => 0 := by
      have hs : {q : ℝ × ℝ | 1 < ((σ : ℤ) : ℝ) * q.2} ∈ nhds p :=
        (isOpen_lt continuous_const (by fun_prop)).mem_nhds (lt_of_lt_of_le one_lt_two ht)
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hs] with q hq h1
      rw [termAtEnd_id hq]
      rcases Int.units_eq_one_or σ with rfl | rfl
      · rw [Real.smoothTransition.one_of_one_le (by simpa using h1.le)]
        simp
      · rw [Real.smoothTransition.zero_of_nonpos (by simp at h1; linarith)]
        simp
    rw [h.iteratedFDerivWithin_eq (h.self_of_nhdsWithin hp)]
    simp [iteratedFDerivWithin_fun_zero]⟩

/-- In the coordinates turned by a right angle the term is multiplied by `-i`. -/
theorem termAtEnd_turn :
    termAtEnd (fun q => (-q.2, q.1)) (fun _ => Complex.I • ContinuousLinearMap.id ℝ ℂ)
      (fun _ => ContinuousLinearMap.id ℝ ℂ) 0 = -Complex.I • ContinuousLinearMap.id ℝ ℂ := by
  have h0 : (0 : ℝ × ℝ) ∈ strip := ⟨left_mem_Icc.2 zero_le_one, trivial⟩
  have h : UniqueDiffWithinAt ℝ strip (0 : ℝ × ℝ) :=
    (uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ 0 h0
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => (-q.2, q.1))
      ((-ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)) 0 :=
    ((-ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)).hasFDerivAt
  rw [termAtEnd, h1.hasFDerivWithinAt.fderivWithin h]
  ext v
  simp

/-- **The strip** has two strip-like ends, with its own coordinates. -/
theorem hasStripLikeEnds_strip : HasStripLikeEnds strip (fun _ : ℤˣ => id) id 0 :=
  PlaneEnds.hasStripLikeEnds_strip

/-- **The triangle** has three: the two ends of the strip and the puncture. -/
theorem hasStripLikeEnds_triangle :
    ∃ R, HasStripLikeEnds triangleStrip ![id, cornerPoint, id] ![-1, -1, 1] R :=
  PlaneEnds.hasStripLikeEnds_triangle

/-- The points of the left edge lie on the boundary of the strip. -/
theorem mem_edge (t : ℝ) : ((0, t) : ℝ × ℝ) ∈ strip ∩ frontier strip :=
  ⟨⟨left_mem_Icc.2 zero_le_one, trivial⟩, PlaneEnds.mem_frontier_strip.2 (Or.inl rfl)⟩

/-- **Strip-like ends at punctures.**  An end of the region at a puncture of the plane is a
strip-like end in the sense of `Published2.StripLikeEnd.IsStripLikeEnd`, once its time is counted
from a late moment `T` on. -/
theorem isStripLikeEnd {ι : Type*} {U : Set (ℝ × ℝ)} {e : ι → ℝ × ℝ → ℝ × ℝ} {σ : ι → ℤˣ} {R T : ℝ}
    (h : HasStripLikeEnds U e σ R) (i : ι) {ζ : ℝ × ℝ} (hζ : ζ ∉ U)
    (hlim : Filter.Tendsto (e i) (Filter.comap (fun q => ((σ i : ℤ) : ℝ) * q.2) Filter.atTop ⊓
      Filter.principal strip) (𝓝 ζ)) (hT : R < T) :
    StripLikeEnd.IsStripLikeEnd (σ i) (Complex.equivRealProdCLM ⁻¹' U)
      (Complex.equivRealProdCLM.symm ζ) fun z =>
        Complex.equivRealProdCLM.symm (e i (z.re, z.im + ((σ i : ℤ) : ℝ) * T)) := by
  have hσ : ((σ i : ℤ) : ℝ) * ((σ i : ℤ) : ℝ) = 1 := by
    rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]
  have hmem : ∀ z ∈ StripLikeEnd.halfStrip (σ i), ((z.re, z.im + ((σ i : ℤ) : ℝ) * T) : ℝ × ℝ) ∈
      endStrip (σ i) R := fun z hz => ⟨⟨hz.1, trivial⟩, by
    have := hz.2
    simp only [mul_add, ← mul_assoc, hσ, one_mul]
    linarith⟩
  refine ⟨fun hz => hζ (by simpa using hz), ?_, fun z hz z' hz' he => ?_, fun z hz => ?_,
    fun z hz => ?_, ?_⟩
  · rw [mdifferentiableOn_iff_differentiableOn]
    intro z hz
    set q : ℝ × ℝ := (z.re, z.im + ((σ i : ℤ) : ℝ) * T) with hq
    have ho : {q : ℝ × ℝ | R < ((σ i : ℤ) : ℝ) * q.2} ∈ 𝓝 q :=
      (isOpen_lt continuous_const (by fun_prop)).mem_nhds (hmem z hz).2
    have hd := ((differentiableWithinAt_inter ho).1
      ((h.contDiffOn i).differentiableOn (by simp) q (hmem z hz))).hasFDerivWithinAt
    set D := fderivWithin ℝ (e i) strip q with hD
    have hτ : HasFDerivAt (fun z : ℂ => ((z.re, z.im + ((σ i : ℤ) : ℝ) * T) : ℝ × ℝ))
        (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ) z :=
      Complex.reCLM.hasFDerivAt.prodMk (Complex.imCLM.hasFDerivAt.add_const _)
    have hc := Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasFDerivWithinAt z
      (hd.comp z hτ.hasFDerivWithinAt fun z hz => (hmem z hz).1)
    refine (hc.of_restrictScalars ℝ (f' := (ContinuousLinearMap.id ℂ ℂ).smulRight
      (Complex.equivRealProdCLM.symm (D (1, 0)))) ?_).differentiableWithinAt
    ext v
    have h1 : ((v.re, v.im) : ℝ × ℝ) = v.re • (1, 0) + v.im • (0, 1) := by simp
    have h2 : D (0, 1) = (-(D (1, 0)).2, (D (1, 0)).1) := h.holomorphic i q (hmem z hz)
    have h3 : D (v.re, v.im) = v.re • D (1, 0) + v.im • D (0, 1) := by
      rw [h1, map_add, map_smul, map_smul]
    show v * Complex.equivRealProdCLM.symm (D (1, 0)) =
      Complex.equivRealProdCLM.symm (D (v.re, v.im))
    rw [h3, h2]
    apply Complex.ext <;> simp
    ring
  · have h1 := (h.injective i i _ (hmem z hz) _ (hmem z' hz')
      (Complex.equivRealProdCLM.symm.injective he)).2
    exact Complex.ext (congrArg Prod.fst h1) (by simpa using congrArg Prod.snd h1)
  · simpa using h.mapsTo i (hmem z hz)
  · rw [← h.mem_frontier_iff i _ (hmem z hz)]
    have h1 := Complex.equivRealProdCLM.toHomeomorph.preimage_frontier U
    rw [show (Complex.equivRealProdCLM ⁻¹' U : Set ℂ) =
      Complex.equivRealProdCLM.toHomeomorph ⁻¹' U from rfl, ← h1]
    simp
  · refine (Complex.equivRealProdCLM.symm.continuous.tendsto _).comp (hlim.comp
      (Filter.tendsto_inf.2 ⟨Filter.tendsto_comap_iff.2 ?_, ?_⟩))
    · have h1 : Filter.Tendsto (fun z : ℂ => ((σ i : ℤ) : ℝ) * z.im + T)
          (Filter.comap (fun z => ((σ i : ℤ) : ℝ) * z.im) Filter.atTop) Filter.atTop :=
        Filter.tendsto_atTop_add_const_right _ _ Filter.tendsto_comap
      refine (h1.congr fun z => ?_).mono_left inf_le_left
      simp only [Function.comp_apply, mul_add, ← mul_assoc, hσ, one_mul]
    · exact (Filter.tendsto_principal_principal.2 fun z hz => (hmem z hz).1).mono_left inf_le_right

/-- **The disc** is compact and has no ends. -/
theorem hasStripLikeEnds_disc (R : ℝ) :
    HasStripLikeEnds {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1} Empty.elim Empty.elim R where
  smooth_boundary p hp := by
    have h1 : p.1 ^ 2 + p.2 ^ 2 = 1 := frontier_le_subset_eq
      (f := fun q : ℝ × ℝ => q.1 ^ 2 + q.2 ^ 2) (by fun_prop) continuous_const hp.2
    have h2 : HasFDerivAt (fun q : ℝ × ℝ => 1 - (q.1 ^ 2 + q.2 ^ 2))
        (-((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ + (2 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ))
        p := by
      simpa using (((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).pow 2).add
        ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).pow 2)).const_sub 1
    refine ⟨fun q => 1 - (q.1 ^ 2 + q.2 ^ 2), by fun_prop, fun h => ?_,
      Filter.Eventually.of_forall fun q => (sub_nonneg (a := (1 : ℝ))).symm⟩
    have h3 := DFunLike.congr_fun h p
    rw [h2.fderiv] at h3
    simp at h3
    nlinarith
  contDiffOn i := i.elim
  holomorphic i := i.elim
  injective i := i.elim
  mapsTo i := i.elim
  mem_frontier_iff i := i.elim
  exists_notMem i := i.elim
  isCompact r _ := by
    rw [iUnion_of_empty, sdiff_empty]
    refine ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
      (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).of_isClosed_subset
        (isClosed_le (by fun_prop) continuous_const) fun p (hp : p.1 ^ 2 + p.2 ^ 2 ≤ 1) => ?_
    exact ⟨abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (by nlinarith)),
      abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (by nlinarith))⟩

/-- **Corners** are not allowed: the square does not have a smooth boundary. -/
theorem not_hasStripLikeEnds_square (R : ℝ) :
    ¬ HasStripLikeEnds (Icc 0 1 ×ˢ Icc 0 1) Empty.elim Empty.elim R := fun h => by
  have hm : ((0, 0) : ℝ × ℝ) ∈ (Icc 0 1 ×ˢ Icc 0 1 : Set (ℝ × ℝ)) :=
    ⟨left_mem_Icc.2 zero_le_one, left_mem_Icc.2 zero_le_one⟩
  obtain ⟨f, hf, h0, h1⟩ := h.smooth_boundary (0, 0) ⟨hm, by
    rw [frontier_prod_eq, closure_Icc, frontier_Icc zero_le_one]
    exact Or.inl ⟨hm.1, Or.inl rfl⟩⟩
  -- the corner is a maximum of `f` among the points outside, and they surround it on three sides
  have hmax : IsLocalMaxOn f {p | p.1 < 0 ∨ p.2 < 0 ∨ p = (0, 0)} (0, 0) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with q hq hqs
    rcases hqs with hqs | hqs | rfl
    · exact (le_of_lt <| not_le.1 fun h => hqs.not_ge (hq.2 h).1.1).trans (h1.self_of_nhds.1 hm)
    · exact (le_of_lt <| not_le.1 fun h => hqs.not_ge (hq.2 h).2.1).trans (h1.self_of_nhds.1 hm)
    · exact le_rfl
  have hcone : ∀ y : ℝ × ℝ, y.1 < 0 ∨ y.2 < 0 →
      y ∈ posTangentConeAt {p : ℝ × ℝ | p.1 < 0 ∨ p.2 < 0 ∨ p = (0, 0)} (0, 0) := fun y hy => by
    refine mem_posTangentConeAt_of_segment_subset ?_
    rw [segment_eq_image']
    rintro _ ⟨θ, hθ, rfl⟩
    rcases hθ.1.eq_or_lt with rfl | h0
    · simp
    · refine hy.imp (fun h => ?_) fun h => Or.inl ?_ <;>
        simpa using mul_neg_of_pos_of_neg h0 h
  have hd := (hf.differentiable (by simp) (0, 0)).hasFDerivAt.hasFDerivWithinAt
    (s := {p : ℝ × ℝ | p.1 < 0 ∨ p.2 < 0 ∨ p = (0, 0)})
  have e1 := hmax.hasFDerivWithinAt_eq_zero hd (hcone (1, -1) (by simp)) (hcone _ (by simp))
  have e2 := hmax.hasFDerivWithinAt_eq_zero hd (hcone (2, -1) (by simp)) (hcone _ (by simp))
  refine h0 (ContinuousLinearMap.ext fun v => ?_)
  rw [show v = (v.1 + v.2) • ((2, -1) - (1, -1)) - v.2 • ((1, -1) : ℝ × ℝ) by
    ext <;> norm_num, map_sub, map_smul, map_smul, map_sub, e1, e2]
  simp

/-- **All ends are listed.**  The strip has more than one end. -/
theorem not_hasStripLikeEnds_one (R : ℝ) :
    ¬ HasStripLikeEnds strip (fun _ : Unit => id) (fun _ => 1) R := fun h => by
  obtain ⟨r, hr⟩ := (h.isCompact R le_rfl).isBounded.exists_norm_le
  have h1 := hr (0, -(|r| + |R| + 1)) ⟨(mem_edge _).1, fun h2 => by
    obtain ⟨-, q, hq, h3⟩ := mem_iUnion.1 h2
    obtain rfl : q = _ := h3
    have h4 := hq.2
    simp at h4
    linarith [neg_abs_le R, abs_nonneg r]⟩
  have h2 := (norm_snd_le _).trans h1
  rw [norm_neg, Real.norm_of_nonneg (by positivity)] at h2
  linarith [le_abs_self r, abs_nonneg R]

/-- A point of the region is no puncture. -/
theorem not_hasStripLikeEnds_filled (R : ℝ) :
    ¬ HasStripLikeEnds strip ![id, cornerPoint, id] ![-1, -1, 1] R := fun h => by
  obtain ⟨T, hT⟩ := exists_forall_norm_cornerPoint_lt one_pos
  obtain ⟨r, hr⟩ := h.exists_notMem 1 (Icc 0 1 ×ˢ Icc (-1) 1) (prod_mono_right (subset_univ _))
    (isCompact_Icc.prod isCompact_Icc)
  have hq : ((0, -(|T| + |r| + 1)) : ℝ × ℝ) ∈ endStrip (-1) r :=
    ⟨(mem_edge _).1, by simp; linarith [le_abs_self r, abs_nonneg T]⟩
  have h0 : ((0, -(|T| + |r| + 1)) : ℝ × ℝ).2 < 0 := neg_neg_of_pos (by positivity)
  refine hr _ hq ⟨(FarFloer.Signs.cornerPoint_mem hq.1 h0).1.1.1, abs_le.1 ?_⟩
  exact (norm_snd_le _).trans (hT _ (by simp; linarith [le_abs_self T, abs_nonneg r])).le

/-- Coordinates that reverse the orientation are not those of a strip-like end. -/
theorem not_hasStripLikeEnds_reverse (R : ℝ) :
    ¬ HasStripLikeEnds strip (fun _ : ℤˣ => fun q => (1 - q.1, q.2)) id R := fun h => by
  have hq : ((0, |R| + 1) : ℝ × ℝ) ∈ endStrip (id 1) R :=
    ⟨(mem_edge _).1, by simp; linarith [le_abs_self R]⟩
  have h1 := h.holomorphic 1 _ hq
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => (1 - q.1, q.2))
      ((-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) (0, |R| + 1) := by
    simpa using ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.const_sub 1).prodMk
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  rw [h2.hasFDerivWithinAt.fderivWithin (PlaneEnds.uniqueDiffOn_strip _ hq.1)] at h1
  norm_num at h1

/-- A function that does not depend on `t` after some time has a limit. -/
theorem hasLimitAtEnd_of_eqOn {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : ℝ × ℝ → W} {l : ℝ → W} {σ : ℤˣ} (hl : ContDiff ℝ ∞ l) (R : ℝ)
    (h : ∀ p ∈ endStrip σ R, f p = l p.1) : HasLimitAtEnd f σ :=
  ⟨l, hl.contDiffOn, fun n ε hε => ⟨R, fun p hp => by
    have h1 : (fun q => f q - l q.1) =ᶠ[𝓝[strip] p] fun _ => 0 := by
      have hs : {q : ℝ × ℝ | R < ((σ : ℤ) : ℝ) * q.2} ∈ 𝓝 p :=
        (isOpen_lt continuous_const (by fun_prop)).mem_nhds hp.2
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hs] with q hq hR
      exact sub_eq_zero.2 (h q ⟨hq, hR⟩)
    rw [h1.iteratedFDerivWithin_eq (h1.self_of_nhdsWithin hp.1)]
    simpa [iteratedFDerivWithin_fun_zero] using hε.le⟩⟩

/-- Exponential convergence to a smooth function is one way to have a limit. -/
theorem hasLimitAtEnd_of_convergesAtEnd {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : ℝ × ℝ → W} {l : ℝ → W} {σ : ℤˣ} (hl : ContDiffOn ℝ ∞ l (Icc 0 1))
    (h : ConvergesAtEnd f l σ) : HasLimitAtEnd f σ := ⟨l, hl, fun n ε hε => by
  obtain ⟨δ, hδ, C, R, hC⟩ := h n
  have h1 : Filter.Tendsto (fun t : ℝ => C * Real.exp (-(δ * t))) Filter.atTop (𝓝 (C * 0)) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp (Filter.tendsto_id.const_mul_atTop hδ)).const_mul C
  rw [mul_zero] at h1
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.1 (h1.eventually_le_const hε)
  refine ⟨max R T, fun q hq => (hC q hq.1 ((le_max_left R T).trans hq.2.le)).trans ?_⟩
  rw [neg_mul]
  refine hT |q.2| ((le_max_right R T).trans (hq.2.le.trans ((le_abs_self _).trans ?_)))
  rw [abs_mul]
  rcases Int.units_eq_one_or σ with rfl | rfl <;> simp⟩

/-- **Decay.**  The function `e^{-t}` has a limit as `t → ∞`. -/
theorem hasLimitAtEnd_exp : HasLimitAtEnd (fun q => Real.exp (-q.2)) 1 := by
  have h1 : ∀ (n : ℕ) (q : ℝ × ℝ),
      ‖iteratedFDeriv ℝ n (Real.exp ∘ (-ContinuousLinearMap.snd ℝ ℝ ℝ)) q‖ ≤ Real.exp (-q.2) := by
    intro n q
    rw [ContinuousLinearMap.iteratedFDeriv_comp_right _ Real.contDiff_exp _
      (by exact_mod_cast le_top)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, Real.iter_deriv_exp,
      Real.norm_of_nonneg (Real.exp_nonneg _)]
    refine mul_le_of_le_one_right (Real.exp_nonneg _)
      (Finset.prod_le_one (fun _ _ => norm_nonneg _) fun _ _ => ?_)
    rw [norm_neg]
    exact ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ
  refine hasLimitAtEnd_of_convergesAtEnd (l := 0) contDiffOn_const
    fun n => ⟨1, one_pos, 1, 0, fun q hq ht => ?_⟩
  have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ => Real.exp (-q.2) :=
    Real.contDiff_exp.comp contDiff_snd.neg
  simp only [Pi.zero_apply, sub_zero]
  rw [iteratedFDerivWithin_eq_iteratedFDeriv (PlaneEnds.uniqueDiffOn_strip)
    (h2.contDiffAt.of_le (by exact_mod_cast le_top)) hq, neg_one_mul, one_mul,
    abs_of_nonneg (by simpa using ht)]
  exact h1 n q

/-- The function `e^{-t}` has no limit as `t → -∞`. -/
theorem not_hasLimitAtEnd_exp : ¬ HasLimitAtEnd (fun q => Real.exp (-q.2)) (-1) := by
  rintro ⟨l, -, h⟩
  obtain ⟨R, hR⟩ := h 0 1 one_pos
  have h1 := hR (0, -(|R| + |l 0| + 1)) ⟨(mem_edge _).1, by
    simp
    linarith [le_abs_self R, abs_nonneg (l 0)]⟩
  simp only [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs, neg_neg] at h1
  linarith [(abs_le.1 h1).2, Real.add_one_le_exp (|R| + |l 0| + 1), le_abs_self (l 0), abs_nonneg R]

/-- A function with a limit converges along the lines with constant `s`. -/
theorem exists_tendsto {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : ℝ × ℝ → W} (h : HasLimitAtEnd f 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ w, Filter.Tendsto (fun t : ℝ => f (s, t)) Filter.atTop (𝓝 w) := by
  obtain ⟨l, -, h⟩ := h
  refine ⟨l s, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨R, hR⟩ := h 0 (ε / 2) (half_pos hε)
  refine ⟨R + 1, fun t ht => ?_⟩
  have h1 := hR (s, t) ⟨⟨hs, trivial⟩, by simp; linarith⟩
  rw [norm_iteratedFDerivWithin_zero] at h1
  rw [dist_eq_norm]
  exact h1.trans_lt (half_lt_self hε)

/-- The real part is a projection onto the real line. -/
theorem isProj_real : LinearMap.IsProj (Submodule.span ℝ {(1 : ℂ)})
    (Complex.ofRealCLM.comp Complex.reCLM) :=
  ⟨fun v => Submodule.mem_span_singleton.2 ⟨v.re, by simp⟩, fun v hv => by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hv
    simp⟩

/-- **Real boundary values.**  On the strip the structure `i` with a constant term of order zero and
real boundary values is admissible. -/
theorem isAdmissible_real (T : ℂ →L[ℝ] ℂ) :
    IsAdmissible strip (fun _ => Submodule.span ℝ {1}) (fun _ : ℤˣ => id) id
      (fun _ => Complex.I • ContinuousLinearMap.id ℝ ℂ) fun _ => T where
  hasStripLikeEnds := ⟨0, PlaneEnds.hasStripLikeEnds_strip⟩
  contDiffOn_structure := contDiffOn_const
  contDiffOn_term := contDiffOn_const
  sq p hp v := by simp [← mul_assoc]
  limit_structure σ := hasLimitAtEnd_of_eqOn contDiff_const 0 fun _ _ => rfl
  limit_term σ := hasLimitAtEnd_of_eqOn contDiff_const 0 fun _ hp => termAtEnd_id hp.1
  boundary := ⟨fun _ => Complex.ofRealCLM.comp Complex.reCLM, contDiffOn_const,
    fun σ => hasLimitAtEnd_of_eqOn contDiff_const 0 fun _ _ => rfl, fun _ _ => isProj_real⟩
  sup_eq_top p hp := eq_top_iff.2 fun v _ => Submodule.mem_sup.2
    ⟨v.re, Submodule.mem_span_singleton.2 ⟨v.re, by simp⟩, Complex.I * v.im,
      ⟨v.im, Submodule.mem_span_singleton.2 ⟨v.im, by simp⟩, by simp⟩, by
        rw [mul_comm]
        exact Complex.re_add_im v⟩
  totallyReal := ⟨1, one_pos, fun p hp v hv =>
    (Metric.le_infDist ⟨0, Submodule.zero_mem _⟩).2 fun w hw => by
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hv
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hw
      have := Complex.abs_im_le_norm (Complex.I • (a • (1 : ℂ)) - b • 1)
      simpa [dist_eq_norm] using this⟩

/-- **The triangle.**  With the structure `i`, no term of order zero and real boundary values the
data on the punctured strip are admissible, the puncture being one of its three ends. -/
theorem isAdmissible_triangle :
    IsAdmissible triangleStrip (fun _ => Submodule.span ℝ {1}) ![id, cornerPoint, id] ![-1, -1, 1]
      (fun _ => Complex.I • ContinuousLinearMap.id ℝ ℂ) 0 where
  hasStripLikeEnds := PlaneEnds.hasStripLikeEnds_triangle
  contDiffOn_structure := contDiffOn_const
  contDiffOn_term := contDiffOn_const
  sq p hp v := by simp [← mul_assoc]
  limit_structure σ := hasLimitAtEnd_of_eqOn contDiff_const 0 fun _ _ => rfl
  limit_term σ := hasLimitAtEnd_of_eqOn (l := fun _ => 0) contDiff_const 0 fun _ _ => by
    simp [termAtEnd]
  boundary := ⟨fun _ => Complex.ofRealCLM.comp Complex.reCLM, contDiffOn_const,
    fun σ => hasLimitAtEnd_of_eqOn contDiff_const 0 fun _ _ => rfl, fun _ _ => isProj_real⟩
  sup_eq_top p hp := (isAdmissible_real 0).sup_eq_top _ (mem_edge 0)
  totallyReal := (isAdmissible_real 0).totallyReal.imp fun c hc => ⟨hc.1, fun p hp =>
    hc.2 _ (mem_edge 0)⟩

/-- **Totally real paths.**  On the strip, with the complex structure `i` and no term of order zero,
two smooth paths of totally real subspaces that make angles at both ends are an admissible boundary
condition. -/
theorem isAdmissible_paths {d : ℕ} {F₀ F₁ : ℝ → Submodule ℝ (Fin d → ℂ)}
    (h₀ : IsTotallyRealPath F₀) (h₁ : IsTotallyRealPath F₁) {θp θm : Fin d → ℝ}
    (hp : HasEndAngles F₀ F₁ Filter.atTop θp) (hm : HasEndAngles F₀ F₁ Filter.atBot θm) :
    IsAdmissible strip (fun p => if p.1 = 0 then F₀ p.2 else F₁ p.2) (fun _ : ℤˣ => id) id
      (fun _ => Complex.I • ContinuousLinearMap.id ℝ (Fin d → ℂ)) 0 := by
  obtain ⟨P₀, hP₀, hF₀⟩ := TotallyRealProjection.exists_projection h₀
  obtain ⟨P₁, hP₁, hF₁⟩ := TotallyRealProjection.exists_projection h₁
  -- a projection that vanishes on `i F` is determined by `F`
  have huniq : ∀ {F : Submodule ℝ (Fin d → ℂ)} {P Q : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)},
      IsTotallyReal F → LinearMap.IsProj F P ∧ (∀ v ∈ F, P (Complex.I • v) = 0) →
      LinearMap.IsProj F Q ∧ (∀ v ∈ F, Q (Complex.I • v) = 0) → P = Q := by
    intro F P Q hF hP hQ
    ext1 v
    obtain ⟨a, ha, b, ⟨w, hw, rfl⟩, rfl⟩ := Submodule.mem_sup.1
      ((TotallyRealProjection.sup_eq_top hF).symm ▸ Submodule.mem_top : v ∈ _ ⊔ _)
    simp only [ContinuousLinearMap.coe_coe, smul_apply, ContinuousLinearMap.id_apply, map_add,
      hP.1.map_id a ha, hQ.1.map_id a ha, hP.2 w hw, hQ.2 w hw]
  have hconst : ∀ σ : ℤˣ, ∃ (R : ℝ) (Q₀ Q₁ : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)),
      ∀ t, R < ((σ : ℤ) : ℝ) * t → P₀ t = Q₀ ∧ P₁ t = Q₁ := by
    have key : ∀ (l : Filter ℝ) [l.NeBot] {θ : Fin d → ℝ}, HasEndAngles F₀ F₁ l θ →
        ∃ Q₀ Q₁, ∀ᶠ t in l, P₀ t = Q₀ ∧ P₁ t = Q₁ := by
      rintro l _ θ ⟨G₀, G₁, -, h⟩
      obtain ⟨T, hT⟩ := h.exists
      refine ⟨P₀ T, P₁ T, h.mono fun t ht => ⟨huniq (h₀.1 t) (hF₀ t) ?_, huniq (h₁.1 t) (hF₁ t) ?_⟩⟩
      · rw [ht.1, ← hT.1]
        exact hF₀ T
      · rw [ht.2, ← hT.2]
        exact hF₁ T
    intro σ
    rcases Int.units_eq_one_or σ with rfl | rfl
    · obtain ⟨Q₀, Q₁, h⟩ := key _ hp
      obtain ⟨R, hR⟩ := Filter.eventually_atTop.1 h
      exact ⟨R, Q₀, Q₁, fun t ht => hR t (by simpa using ht.le)⟩
    · obtain ⟨Q₀, Q₁, h⟩ := key _ hm
      obtain ⟨R, hR⟩ := Filter.eventually_atBot.1 h
      exact ⟨-R, Q₀, Q₁, fun t ht => hR t (by simp at ht; linarith)⟩
  have hbound : ∃ N : ℝ, ∀ t, ‖P₀ t‖ ≤ N ∧ ‖P₁ t‖ ≤ N := by
    obtain ⟨R, Q₀, Q₁, hR⟩ := hconst 1
    obtain ⟨R', Q₀', Q₁', hR'⟩ := hconst (-1)
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := -R') (b := R)).exists_bound_of_continuousOn
      hP₀.continuous.continuousOn
    obtain ⟨C', hC'⟩ := (isCompact_Icc (a := -R') (b := R)).exists_bound_of_continuousOn
      hP₁.continuous.continuousOn
    refine ⟨max (max C C') (max (max ‖Q₀‖ ‖Q₁‖) (max ‖Q₀'‖ ‖Q₁'‖)), fun t => ?_⟩
    rcases lt_or_ge R t with h | h
    · have := hR t (by simpa using h)
      rw [this.1, this.2]
      simp
    rcases lt_or_ge t (-R') with h' | h'
    · have := hR' t (by simp; linarith)
      rw [this.1, this.2]
      simp
    · exact ⟨(hC t ⟨h', h⟩).trans (by simp), (hC' t ⟨h', h⟩).trans (by simp)⟩
  obtain ⟨N, hN⟩ := hbound
  refine ⟨⟨0, PlaneEnds.hasStripLikeEnds_strip⟩, contDiffOn_const, contDiffOn_const,
    fun p _ v => by simp [smul_smul],
    fun σ => hasLimitAtEnd_of_eqOn contDiff_const 0 fun _ _ => rfl,
    fun σ => hasLimitAtEnd_of_eqOn (l := fun _ => 0) contDiff_const 0 fun q hq => termAtEnd_id hq.1,
    ⟨fun p => (1 - p.1) • P₀ p.2 + p.1 • P₁ p.2, ?_, fun σ => ?_, ?_⟩, ?_, ?_⟩
  · exact (((contDiff_const.sub contDiff_fst).smul (hP₀.comp contDiff_snd)).add
      (contDiff_fst.smul (hP₁.comp contDiff_snd))).contDiffOn
  · obtain ⟨R, Q₀, Q₁, hR⟩ := hconst σ
    exact hasLimitAtEnd_of_eqOn (l := fun s => (1 - s) • Q₀ + s • Q₁)
      (((contDiff_const.sub contDiff_id).smul contDiff_const).add (contDiff_id.smul contDiff_const))
      R fun q hq => by simp [(hR q.2 hq.2).1, (hR q.2 hq.2).2]
  · rintro p ⟨-, hp⟩
    rcases PlaneEnds.mem_frontier_strip.1 hp with h | h
    · have e : (1 - p.1) • P₀ p.2 + p.1 • P₁ p.2 = P₀ p.2 := by
        ext1 v
        simp [h]
      rw [if_pos h]
      beta_reduce
      rw [e]
      exact (hF₀ p.2).1
    · have e : (1 - p.1) • P₀ p.2 + p.1 • P₁ p.2 = P₁ p.2 := by
        ext1 v
        simp [h]
      rw [if_neg (by simp [h])]
      beta_reduce
      rw [e]
      exact (hF₁ p.2).1
  · rintro p ⟨-, hp⟩
    rcases PlaneEnds.mem_frontier_strip.1 hp with h | h
    · simpa [h] using TotallyRealProjection.sup_eq_top (h₀.1 p.2)
    · simpa [h] using TotallyRealProjection.sup_eq_top (h₁.1 p.2)
  · have hu : ∀ {F : Submodule ℝ (Fin d → ℂ)} {P : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}, ‖P‖ ≤ N →
        LinearMap.IsProj F P ∧ (∀ v ∈ F, P (Complex.I • v) = 0) → ∀ v ∈ F,
          (1 + N)⁻¹ * ‖v‖ ≤ Metric.infDist (Complex.I • v) F := fun {F P} hn hP v hv => by
      have h0 : 0 < 1 + N := by linarith [norm_nonneg P]
      refine (Metric.le_infDist ⟨0, F.zero_mem⟩).2 fun w hw => ?_
      rw [inv_mul_le_iff₀ h0, dist_eq_norm]
      have e : Complex.I • v = (Complex.I • v - w) - P (Complex.I • v - w) := by
        rw [map_sub, hP.2 v hv, hP.1.map_id w hw]
        abel
      calc ‖v‖ = ‖Complex.I • v‖ := by rw [norm_smul, Complex.norm_I, one_mul]
        _ ≤ ‖Complex.I • v - w‖ + ‖P (Complex.I • v - w)‖ := by
          conv_lhs => rw [e]
          exact norm_sub_le _ _
        _ ≤ ‖Complex.I • v - w‖ + N * ‖Complex.I • v - w‖ := by
          gcongr
          exact P.le_of_opNorm_le hn _
        _ = (1 + N) * ‖Complex.I • v - w‖ := by ring
    have h0 : 0 ≤ N := (norm_nonneg _).trans (hN 0).1
    refine ⟨(1 + N)⁻¹, by positivity, fun p _ => ?_⟩
    split_ifs
    · exact hu (hN p.2).1 (hF₀ p.2)
    · exact hu (hN p.2).2 (hF₁ p.2)

/-- **A jump** in the boundary condition is not admissible: here the real line becomes the imaginary
line at the time `0`. -/
theorem not_isAdmissible_jump :
    ¬ IsAdmissible strip (fun p => Submodule.span ℝ {if p.2 < 0 then 1 else Complex.I})
      (fun _ : ℤˣ => id) id (fun _ => Complex.I • ContinuousLinearMap.id ℝ ℂ) 0 := fun h => by
  obtain ⟨P, hP, -, hF⟩ := h.boundary
  have h1 : Filter.Tendsto (fun t : ℝ => P (0, t) 1) (𝓝[<] 0) (𝓝 (P (0, 0) 1)) := by
    have h2 : Filter.Tendsto (fun t : ℝ => ((0, t) : ℝ × ℝ)) (𝓝[<] 0) (𝓝[strip] (0, 0)) :=
      tendsto_nhdsWithin_iff.2 ⟨((continuous_const.prodMk continuous_id).tendsto' 0 _ rfl).mono_left
        nhdsWithin_le_nhds, Filter.Eventually.of_forall fun t => (mem_edge t).1⟩
    exact ((ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).continuous.tendsto _).comp
      ((hP.continuousOn (0, 0) (mem_edge 0).1).tendsto.comp h2)
  have h2 : P (0, 0) 1 = 1 := by
    refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with t ht
    refine ((hF _ (mem_edge t)).map_id 1 ?_).symm
    rw [if_pos (show (0, t).2 < 0 from ht)]
    exact Submodule.mem_span_singleton_self 1
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 ((hF _ (mem_edge 0)).map_mem 1)
  rw [h2, if_neg (by simp)] at ha
  simpa using congrArg Complex.re ha

/-- **A boundary condition that keeps turning** has no limits and is not admissible. -/
theorem not_isAdmissible_turning :
    ¬ IsAdmissible strip (fun p => Submodule.span ℝ {Complex.exp (p.2 * Complex.I)})
      (fun _ : ℤˣ => id) id (fun _ => Complex.I • ContinuousLinearMap.id ℝ ℂ) 0 := fun h => by
  obtain ⟨P, -, hl, hF⟩ := h.boundary
  obtain ⟨w, hw⟩ := exists_tendsto (hl 1) (left_mem_Icc.2 zero_le_one)
  have h1 := ((ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).continuous.tendsto _).comp hw
  have h2 : Filter.Tendsto (fun n : ℕ => (n : ℝ) * (2 * Real.pi)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const Real.two_pi_pos
  have h3 : w 1 = 1 := by
    refine tendsto_nhds_unique (h1.comp h2) (tendsto_const_nhds.congr fun n => ?_)
    refine ((hF _ (mem_edge _)).map_id 1 (Submodule.mem_span_singleton.2 ⟨1, ?_⟩)).symm
    rw [one_smul]
    simpa [mul_assoc] using Complex.exp_nat_mul_two_pi_mul_I n
  have h4 : (w 1).re = 0 := by
    have h5 := (Filter.tendsto_atTop_add_const_right _ (Real.pi / 2) h2)
    refine tendsto_nhds_unique ((Complex.continuous_re.tendsto _).comp (h1.comp h5))
      (tendsto_const_nhds.congr fun n => ?_)
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 ((hF _ (mem_edge
      ((n : ℝ) * (2 * Real.pi) + Real.pi / 2))).map_mem 1)
    have h6 : Complex.exp (((n : ℝ) * (2 * Real.pi) + Real.pi / 2 : ℝ) * Complex.I) =
        Complex.I := by
      have := Complex.exp_nat_mul_two_pi_mul_I n
      rw [show (((n : ℝ) * (2 * Real.pi) + Real.pi / 2 : ℝ) * Complex.I : ℂ) =
        n * (2 * Real.pi * Complex.I) + Real.pi / 2 * Complex.I by push_cast; ring, Complex.exp_add,
        this, Complex.exp_pi_div_two_mul_I, one_mul]
    rw [h6] at ha
    show (0 : ℝ) = (P (0, (n : ℝ) * (2 * Real.pi) + Real.pi / 2) 1).re
    rw [← ha]
    simp
  rw [h3] at h4
  simp at h4

/-- **The limits are totally real too.**  The real planes spanned by `(1, 0)` and `(i, a)` in `ℂ²`
are totally real for `a ≠ 0`, but here `a` tends to zero as `t → ∞`, and the planes approach a
complex line. -/
theorem not_isAdmissible_complexLimit :
    ¬ IsAdmissible strip (fun p => Submodule.span ℝ {((1 : ℂ), (0 : ℂ)), (Complex.I,
        ((1 - Real.smoothTransition p.2 + Real.smoothTransition p.2 * Real.exp (-p.2) : ℝ) : ℂ))})
      (fun _ : ℤˣ => id) id (fun _ => Complex.I • ContinuousLinearMap.id ℝ (ℂ × ℂ)) 0 := fun h => by
  obtain ⟨c, hc, h1⟩ := h.totallyReal
  have h2 : ∀ t : ℝ, 1 ≤ t → c ≤ Real.exp (-t) := fun t ht => by
    have h3 := (h1 _ (mem_edge t) (1, 0) (Submodule.subset_span (by simp))).trans
      (Metric.infDist_le_dist_of_mem (Submodule.subset_span (mem_insert_of_mem _ rfl)))
    have h4 : dist ((Complex.I • ContinuousLinearMap.id ℝ (ℂ × ℂ)) (1, 0)) (Complex.I,
        ((1 - Real.smoothTransition t + Real.smoothTransition t * Real.exp (-t) : ℝ) : ℂ)) =
        Real.exp (-t) := by
      rw [Real.smoothTransition.one_of_one_le ht]
      simp [Prod.dist_eq, Complex.norm_exp, Real.exp_nonneg]
    rw [h4] at h3
    simpa using h3
  have h3 := ge_of_tendsto Real.tendsto_exp_neg_atTop_nhds_zero
    (Filter.eventually_atTop.2 ⟨1, h2⟩)
  linarith

/-- **Complex lines** in `ℂ²` have half the dimension and are not totally real. -/
theorem not_isAdmissible_complexLine :
    ¬ IsAdmissible strip (fun _ => LinearMap.range (LinearMap.inl ℝ ℂ ℂ)) (fun _ : ℤˣ => id) id
      (fun _ => Complex.I • ContinuousLinearMap.id ℝ (ℂ × ℂ)) 0 := fun h => by
  obtain ⟨c, hc, h1⟩ := h.totallyReal
  have h3 := h1 _ (mem_edge 0) (1, 0) ⟨1, rfl⟩
  have h4 : (Complex.I • ContinuousLinearMap.id ℝ (ℂ × ℂ)) (1, 0) ∈
      (LinearMap.range (LinearMap.inl ℝ ℂ ℂ) : Set (ℂ × ℂ)) := ⟨Complex.I, by simp⟩
  rw [Metric.infDist_zero_of_mem h4] at h3
  simp at h3
  linarith

/-- Without a boundary condition the data are not admissible. -/
theorem not_isAdmissible_top :
    ¬ IsAdmissible strip (fun _ => ⊤) (fun _ : ℤˣ => id) id
      (fun _ => Complex.I • ContinuousLinearMap.id ℝ ℂ) 0 := fun h => by
  obtain ⟨c, hc, h1⟩ := h.totallyReal
  have h2 := h1 _ (mem_edge 0) 1 trivial
  rw [Metric.infDist_zero_of_mem (Submodule.mem_top)] at h2
  simp at h2
  linarith

/-- The condition to vanish at the boundary is too strong to be admissible. -/
theorem not_isAdmissible_bot :
    ¬ IsAdmissible strip (fun _ => ⊥) (fun _ : ℤˣ => id) id
      (fun _ => Complex.I • ContinuousLinearMap.id ℝ ℂ) 0 := fun h => by
  have := h.sup_eq_top _ (mem_edge 0)
  rw [Submodule.map_bot, sup_bot_eq] at this
  exact bot_ne_top this

/-- The multiplication by `2 i` is no complex structure. -/
theorem not_isAdmissible_double :
    ¬ IsAdmissible strip (fun _ => Submodule.span ℝ {1}) (fun _ : ℤˣ => id) id
      (fun _ => (2 * Complex.I) • ContinuousLinearMap.id ℝ ℂ) 0 := fun h => by
  have h1 := congrArg Complex.re (h.sq _ (mem_edge 0).1 1)
  norm_num at h1

/-- A term of order zero that grows with the time is not admissible. -/
theorem not_isAdmissible_growing :
    ¬ IsAdmissible strip (fun _ => Submodule.span ℝ {1}) (fun _ : ℤˣ => id) id
      (fun _ => Complex.I • ContinuousLinearMap.id ℝ ℂ)
      fun p => p.2 • ContinuousLinearMap.id ℝ ℂ := fun h => by
  obtain ⟨w, hw⟩ := exists_tendsto (h.limit_term 1) (left_mem_Icc.2 zero_le_one)
  have h1 := (Complex.continuous_re.tendsto _).comp
    (((ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).continuous.tendsto _).comp hw)
  refine not_tendsto_nhds_of_tendsto_atTop (Filter.tendsto_id.congr fun t => ?_) _ h1
  rw [Function.comp_apply, Function.comp_apply, termAtEnd_id (mem_edge t).1]
  simp

/-- **All ends count.**  Data that are controlled at one of the two ends of the strip only are not
admissible. -/
theorem not_isAdmissible_oneEnd :
    ¬ IsAdmissible strip (fun _ => Submodule.span ℝ {1}) (fun _ : Unit => id) (fun _ => 1)
      (fun _ => Complex.I • ContinuousLinearMap.id ℝ ℂ) 0 := fun h =>
  h.hasStripLikeEnds.elim not_hasStripLikeEnds_one

end Published2.PlaneOperator.Sanity
