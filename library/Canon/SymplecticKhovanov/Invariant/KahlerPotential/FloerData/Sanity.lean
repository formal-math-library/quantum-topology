/-
Tests of Lagrangian Floer cohomology for a Kähler potential.
-/
import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler.FloerData.Sanity
import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler.Grading.Sanity
import Canon.Lemmas.SymplecticKhovanov.KahlerPotential.FlatFloer
import Canon.Lemmas.SymplecticKhovanov.KahlerPotential.PointModel
import Canon.Lemmas.SymplecticKhovanov.KahlerPotential.Push
import Canon.Lemmas.SymplecticKhovanov.KahlerPotential.StretchedPlane
import Canon.SymplecticKhovanov.Invariant.KahlerPotential.FloerData

/-!
# Tests of Lagrangian Floer cohomology for a Kähler potential

* Transverse compact exact Lagrangians have a regular path.  For the potential `|z₀|² / 4 + |z₁|²`
  some structures are compatible that are not for the Hermitian metric.
* Transverse Lagrangian planes with lifts have one degree.  A push by a Morse function meets a
  Lagrangian in its critical points, with their indices as degrees.
* In a fibre of the adjoint quotient, compact exact Lagrangians with gradings have data, and nothing
  else has.  The differential raises the degree by one.
* For the potential `‖y‖² / 4` regular paths, data, degrees and cohomology are those of the
  Hermitian metric.  So two circles have a differential that is not zero, and a two-sphere with
  itself has the cohomology of the sphere.
-/

namespace KahlerPotential.FloerTest

open EmbeddedKahler Filter HeegaardFloer Manifold Set Topology
open scoped ContDiff

/-! ### Regular paths -/

section Paths

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ} {M : Type}
  [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M]
  {Φ : E → ℝ} {ι : M → E} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} {L₀ L₁ : Set E}

/-- **Transverse compact exact Lagrangians have a regular path.** -/
theorem exists_isRegularPath (hι : IsKahlerEmbedding (d := d) ι) (hΦ : IsKahlerPotential Φ)
    (h₀ : KahlerPotential.IsCompactExactLagrangian Φ (range ι) L₀)
    (h₁ : KahlerPotential.IsCompactExactLagrangian Φ (range ι) L₁)
    (ht : ∀ y ∈ L₀ ∩ L₁, tangent L₀ y ⊓ tangent L₁ y = ⊥) :
    ∃ J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M, KahlerPotential.IsRegularPath Φ ι J L₀ L₁ :=
  have := h₀.isSymplecticSubmanifold.finiteDimensional
  have hd := fun _ => FloerDataSanity.finrank_tangent_range hι
  have h2 := contDiff_infty.1 hΦ.contDiff 2
  KahlerPotential.exists_isRegularPath hι hΦ.contDiff
    (fun y _ v _ hv => kahlerForm_self_smul_I h2 ▸ hΦ.pos y v hv) (h₀.isSubmanifold hd)
    (h₁.isSubmanifold hd) h₀.subset h₁.subset h₀.isCompact h₁.isCompact h₀.isExactFor h₁.isExactFor
    ht

/-- A submanifold of positive dimension has no regular path with itself. -/
theorem not_isRegularPath_self {y : E} (hy : y ∈ L₀) (h : tangent L₀ y ≠ ⊥) :
    ¬ KahlerPotential.IsRegularPath Φ ι J L₀ L₀ :=
  fun hJ => h (by simpa using hJ.2.1 y ⟨hy, hy⟩)

/-- For the flat potential the regular paths are those of the Hermitian metric. -/
theorem isRegularPath_flat_iff : KahlerPotential.IsRegularPath (fun y => ‖y‖ ^ 2 / 4) ι J L₀ L₁ ↔
    EmbeddedKahler.IsRegularPath ι J L₀ L₁ :=
  isRegularPath_flat

open EmbeddedKahler.Models in
/-- **The structures are compatible with the form of the potential:** some are for the potential
`|z₀|² / 4 + |z₁|²` of `ℂ²` and not for the Hermitian metric. -/
theorem exists_isRegularPath_stretched : ∃ J : EndomorphismPath 𝓘(ℝ, Fin 2 → ℂ) (Fin 2 → ℂ),
    KahlerPotential.IsRegularPath (d := 2) stretchedPotential (flatEmb 2) J ∅ ∅ ∧
      ¬ EmbeddedKahler.IsRegularPath (d := 2) (flatEmb 2) J ∅ ∅ := by
  have hι : IsKahlerEmbedding (d := 2) ⇑(flatEmb 2) :=
    ⟨isSmoothEmbedding_flatEmb 2, by simp [range_flatEmb], fun p v => by
      simpa only [differentialAt, mfderiv_flatEmb] using flatEmb_smul _ v⟩
  have hJ : KahlerPotential.IsFloerPath (d := 2) stretchedPotential ⇑(flatEmb 2)
      fun _ p => stretchedStructure (spaceBump p) := by
    refine ⟨isAlmostComplexPath_stretched, fun s _ p v w => ?_, ⟨Metric.closedBall 0 2,
      isCompact_closedBall _ _, fun _ _ p hp v => ?_⟩, hι⟩
    · simp only [KahlerPotential.inducedForm, differentialAt, mfderiv_flatEmb]
      exact ⟨kahlerForm_stretchedStructure _ _ v w, kahlerForm_stretchedStructure_pos _ _⟩
    · have h1 : stretchedStructure (spaceBump p) v = Complex.I • v := by
        rw [spaceBump.zero_of_le_dist (le_of_lt (not_le.1 hp)), stretchedStructure_zero]
      exact (congrArg (differentialAt (d := 2) ⇑(flatEmb 2) p) h1).trans (hι.2.2 p v)
  refine ⟨_, ⟨hJ, by simp, by simp⟩, fun h => ?_⟩
  have h1 : EmbeddedKahler.inducedForm (d := 2) ⇑(flatEmb 2) 0
      (stretchedStructure (spaceBump 0) ![1, 0]) (stretchedStructure (spaceBump 0) ![0, 1]) =
        EmbeddedKahler.inducedForm (d := 2) ⇑(flatEmb 2) 0 ![1, 0] ![0, 1] :=
    (h.1.2.1 0 ⟨le_rfl, zero_le_one⟩ 0 _ _).1
  rw [spaceBump.eventuallyEq_one.eq_of_nhds, inducedForm_flatEmb_two, inducedForm_flatEmb_two,
    stretchedStructure_apply_zero, stretchedStructure_apply_zero, stretchedStructure_apply_one,
    stretchedStructure_apply_one] at h1
  have h2 : 0 < √(1 + 4) := by positivity
  simp at h1
  linarith

end Paths

/-! ### Degrees of planes -/

section Degrees

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {Y : Set E} {y : E}
  {Λ₀ Λ₁ : Submodule ℝ E} {a₀ a₁ : ℝ} {k m : ℤ}

/-- **Transverse Lagrangian planes have one degree,** for every Kähler potential and all lifts of
their squared phases. -/
theorem existsUnique_hasMaslovDegree {Φ : E → ℝ} (hΦ : IsKahlerPotential Φ) {d : ℕ}
    {T : Submodule ℂ E} [FiniteDimensional ℂ T] (hT : Module.finrank ℂ T = d)
    (hY : T.restrictScalars ℝ = tangent Y y) (hΛ₀ : Λ₀ ≤ tangent Y y) (hΛ₁ : Λ₁ ≤ tangent Y y)
    (hω₀ : ∀ v ∈ Λ₀, ∀ w ∈ Λ₀, kahlerForm Φ y v w = 0)
    (hω₁ : ∀ v ∈ Λ₁, ∀ w ∈ Λ₁, kahlerForm Φ y v w = 0) (h : Λ₀ ⊓ Λ₁ = ⊥)
    {η : E [⋀^Fin d]→ₗ[ℂ] ℂ} (h₀ : HasSquaredPhase η Λ₀ (Circle.exp (2 * Real.pi * a₀)))
    (h₁ : HasSquaredPhase η Λ₁ (Circle.exp (2 * Real.pi * a₁))) :
    ∃! k, KahlerPotential.HasMaslovDegree Y y Λ₀ a₀ Λ₁ a₁ k :=
  let ⟨k, hk⟩ := hΦ.exists_hasMaslovDegree hT hY hΛ₀ hΛ₁ hω₀ hω₁ h h₀ h₁
  ⟨k, hk, fun _ h => hasMaslovDegree_unique h hk⟩

/-- Planes that have a degree for the Hermitian metric have this degree and no other. -/
theorem hasMaslovDegree_iff_of_flat (h : EmbeddedKahler.HasMaslovDegree Y y Λ₀ a₀ Λ₁ a₁ m) :
    KahlerPotential.HasMaslovDegree Y y Λ₀ a₀ Λ₁ a₁ k ↔ k = m := by
  have h1 : KahlerPotential.HasMaslovDegree Y y Λ₀ a₀ Λ₁ a₁ m :=
    let ⟨d, e, α, he, h⟩ := h
    ⟨d, e, α, he.linearIndependent, h⟩
  exact ⟨fun h => hasMaslovDegree_unique h h1, fun h => h ▸ h1⟩

/-- A small push of the real line by the differential of a function meets it in degree one at a
minimum and in degree zero at a maximum, and in no other degree. -/
theorem push_degrees {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) :
    (KahlerPotential.HasMaslovDegree univ 0 (Submodule.span ℝ {(1 : ℂ)}) 0
        (Submodule.span ℝ {(Circle.exp (Real.pi * ε) : ℂ)}) ε k ↔ k = 1) ∧
      (KahlerPotential.HasMaslovDegree univ 0 (Submodule.span ℝ {(1 : ℂ)}) 0
        (Submodule.span ℝ {(Circle.exp (Real.pi * (1 - ε)) : ℂ)}) (-ε) k ↔ k = 0) := by
  rw [← GradingTest.line_zero]
  exact ⟨hasMaslovDegree_iff_of_flat (((GradingTest.push_degrees ε hε 1).1).2 rfl),
    hasMaslovDegree_iff_of_flat (((GradingTest.push_degrees ε hε 0).2).2 rfl)⟩

/-- Lowering the second grading by one lowers the degree by one. -/
theorem hasMaslovDegree_sub_one (h : KahlerPotential.HasMaslovDegree Y y Λ₀ a₀ Λ₁ a₁ k) :
    KahlerPotential.HasMaslovDegree Y y Λ₀ a₀ Λ₁ (a₁ - 1) (k - 1) :=
  let ⟨d, e, α, he, hs, hα, h₀, h₁, hk⟩ := h
  ⟨d, e, α, he, hs, hα, h₀, h₁, by push_cast; linarith⟩

/-- The real span of `(1, 0)` and `(i, 1)` is Lagrangian for some metric, though not for that of
`ℂ²`, and it has a degree with its multiple by `i`. -/
theorem hasMaslovDegree_skew :
    let v : Fin 2 → EuclideanSpace ℂ (Fin 2) := ![!₂[1, 0], !₂[Complex.I, 1]]
    KahlerPotential.HasMaslovDegree univ 0 (Submodule.span ℝ (range v)) 0
      (Submodule.span ℝ (range fun j => Complex.I • v j)) 0 1 := by
  intro v
  have hv : LinearIndependent ℂ v := by
    refine LinearIndependent.pair_iff.2 fun s t h => ?_
    have h1 := congrArg (fun w : EuclideanSpace ℂ (Fin 2) => w 1) h
    have h0 := congrArg (fun w : EuclideanSpace ℂ (Fin 2) => w 0) h
    simp at h0 h1
    simp_all
  have hI : (Circle.exp (Real.pi * (1 / 2)) : ℂ) = Complex.I := by
    rw [Circle.coe_exp]
    push_cast
    rw [mul_one_div, Complex.exp_pi_div_two_mul_I]
  refine ⟨2, v, fun _ => 1 / 2, hv, ?_, fun _ => by norm_num, rfl, by simp only [hI], by norm_num⟩
  rw [GradingTest.tangent_univ, hv.span_eq_top_of_card_eq_finrank' (by simp),
    Submodule.restrictScalars_top]

/-- A plane has no degree with itself. -/
theorem not_hasMaslovDegree_self (hΛ : Λ₀ ≠ ⊥) :
    ¬ KahlerPotential.HasMaslovDegree Y y Λ₀ a₀ Λ₀ a₁ k := by
  rintro ⟨d, e, α, he, -, hα, h₀, h₁, -⟩
  rcases d with _ | d
  · exact hΛ (by rw [h₀, range_eq_empty, Submodule.span_empty])
  have h2 : (Circle.exp (Real.pi * α 0) : ℂ) • e 0 ∈ Submodule.span ℝ (range e) :=
    h₀ ▸ h₁ ▸ Submodule.subset_span ⟨0, rfl⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 h2
  have h3 := Fintype.linearIndependent_iff.1 he
    (fun j => (c j : ℂ) - if j = 0 then (Circle.exp (Real.pi * α 0) : ℂ) else 0)
    (by simp [sub_smul, ite_smul, hc]) 0
  rw [if_pos rfl, sub_eq_zero, Circle.coe_exp] at h3
  have h4 := congrArg Complex.im h3
  rw [Complex.ofReal_im, Complex.exp_ofReal_mul_I_im] at h4
  exact (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (hα 0).1)
    (mul_lt_of_lt_one_right Real.pi_pos (hα 0).2)).ne h4

end Degrees

/-- **Degrees are Morse indices:** the flow of a Morse function meets a compact exact Lagrangian,
after a short time, in the critical points, with their indices as degrees. -/
theorem eventually_push {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {Φ f : E → ℝ}
    {Y L P : Set E} {i : E → ℕ} {Θ : ℝ → E → E}
    (hL : KahlerPotential.IsCompactExactLagrangian Φ Y L) (hΦ : IsKahlerPotential Φ)
    (hf : SymplecticKhovanov.IsMorseOn L f P i)
    (hΘ : KahlerPotential.IsExactHamiltonianIsotopy Φ Y (fun _ => f) Θ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), L ∩ Θ t '' L = P ∧ ∀ p ∈ P, ∀ (a b : ℝ) (k : ℤ), |b - a| < 1 / 2 →
      KahlerPotential.HasMaslovDegree Y p (tangent L p) a (tangent (Θ t '' L) p) b k → k = i p :=
  (hL.eventually_push hΦ hf hΘ).mono fun _ h => ⟨h.1, h.2.2⟩

/-! ### All data -/

section General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ} {Φ : E → ℝ} {Y : Set E}
  {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} {L₀ L₁ : Set E} {θ₀ θ₁ : E → ℝ}
  (D : KahlerPotential.FloerData Φ Y η L₀ θ₀ L₁ θ₁)

/-- The generators are finite in number. -/
theorem finite_generator : Finite D.Generator :=
  D.finite_generator

/-- Every generator has exactly one degree. -/
theorem existsUnique_hasDegree (x : D.Generator) : ∃! k, D.HasDegree x k :=
  D.existsUnique_hasDegree x

/-- The differential of a generator is the finite sum over the generators, with the numbers of rigid
strips as coefficients. -/
theorem differential_apply (x y : D.Generator) : D.differential (Finsupp.single y 1) x =
    (rigidStrips D.J D.firstSet D.secondSet x.1 y.1).ncard := by
  have := finite_generator D
  have := Fintype.ofFinite D.Generator
  rw [KahlerPotential.FloerData.differential, Finsupp.linearCombination_single, one_smul,
    finsum_eq_sum_of_fintype, Finsupp.finsetSum_apply, Finset.sum_eq_single x
      (fun z _ hz => Finsupp.single_eq_of_ne hz.symm) (by simp), Finsupp.single_eq_same]

/-- **The differential raises the degree by one,** modulo two. -/
theorem differential_apply_eq_zero {x y : D.Generator} {k : ℤ} (hy : D.HasDegree y k)
    (hx : ¬ D.HasDegree x (k + 1)) : D.differential (Finsupp.single y 1) x = 0 := by
  rw [differential_apply, not_nonempty_iff_eq_empty.1 fun h =>
    hx (KahlerPotential.FloerData.hasDegree_add_one hy h), ncard_empty, Nat.cast_zero]

/-- **The differential raises the degree by one,** over every ring. -/
theorem map_differentialOver_le (R : Type) [CommRing R]
    (o : CoherentOrientation {D.J} D.firstSet D.secondSet) (k : ℤ) :
    (Finsupp.supported R R {x | D.HasDegree x k}).map (D.differentialOver R o) ≤
      Finsupp.supported R R {x | D.HasDegree x (k + 1)} :=
  D.map_differentialOver_le R o k

end General

/-! ### What has data -/

section Fibre

open SymplecticKhovanov

/-- **What has data**: in the fibre of the adjoint quotient over distinct points, for a potential of
the source, the compact exact Lagrangians with gradings, and nothing else. -/
theorem nonempty_floerData_iff {n : ℕ} {α : ℝ} {φ : ℕ → ℂ → ℝ} {μ : Fin (2 * n) → ℂ} (hn : 1 ≤ n)
    (hφ : IsSlicePotential n α φ) (hμ : Function.Injective μ) {L₀ L₁ : Set (Slice n)}
    {θ₀ θ₁ : Slice n → ℝ} :
    Nonempty (KahlerPotential.FloerData (slicePotential n φ) (fibre n μ) (fibreVolume n) L₀ θ₀ L₁
        θ₁) ↔
      (KahlerPotential.IsCompactExactLagrangian (slicePotential n φ) (fibre n μ) L₀ ∧
        IsGrading (fibreVolume n) L₀ θ₀) ∧
      KahlerPotential.IsCompactExactLagrangian (slicePotential n φ) (fibre n μ) L₁ ∧
        IsGrading (fibreVolume n) L₁ θ₁ :=
  ⟨fun ⟨D⟩ => ⟨⟨D.isCompactExactLagrangian_fst, D.isGrading_fst⟩, D.isCompactExactLagrangian_snd,
    D.isGrading_snd⟩, fun ⟨⟨h₀, hθ₀⟩, h₁, hθ₁⟩ => nonempty_floerData hn hφ hμ h₀ hθ₀ h₁ hθ₁⟩

end Fibre

section NoData

variable {Φ : ℂ → ℝ}

/-- The real line is not compact, so it has no data, be it the first submanifold or the second. -/
theorem isEmpty_floerData_line (η : ℂ → ℂ [⋀^Fin 1]→ₗ[ℂ] ℂ) (θ₀ θ₁ : ℂ → ℝ) :
    IsEmpty (KahlerPotential.FloerData Φ univ η {y : ℂ | y.im = 0} θ₀ ∅ θ₁) ∧
      IsEmpty (KahlerPotential.FloerData Φ univ η ∅ θ₀ {y : ℂ | y.im = 0} θ₁) := by
  have h : ¬ IsCompact {y : ℂ | y.im = 0} := fun h => by
    obtain ⟨r, hr⟩ := h.isBounded.exists_norm_le
    have h1 := hr ((|r| + 1 : ℝ) : ℂ) (by simp)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h1
    linarith [le_abs_self r]
  exact ⟨⟨fun D => h D.isCompactExactLagrangian_fst.isCompact⟩,
    ⟨fun D => h D.isCompactExactLagrangian_snd.isCompact⟩⟩

open EmbeddedKahler.Models in
/-- There are no data for the grading `1/2` of the point, whose phase is `-1`, as the first or the
second grading. -/
theorem isEmpty_floerData_half :
    IsEmpty (KahlerPotential.FloerData (d := 0) Φ {0}
      (fun _ => AlternatingMap.constOfIsEmpty ℂ ℂ (Fin 0) 1) {0} (fun _ => 1 / 2) ∅ fun _ => 0) ∧
    IsEmpty (KahlerPotential.FloerData (d := 0) Φ {0}
      (fun _ => AlternatingMap.constOfIsEmpty ℂ ℂ (Fin 0) 1) ∅ (fun _ => 0) {0}
      fun _ => 1 / 2) := by
  have h : ¬ IsGrading (d := 0) (fun _ => AlternatingMap.constOfIsEmpty ℂ ℂ (Fin 0) 1)
      ({0} : Set ℂ) fun _ => (1 / 2 : ℝ) := fun h => by
    have h0 := h.2 0 rfl
    rw [hasSquaredPhase_point_iff] at h0
    have h1 := congrArg (fun z : Circle => (z : ℂ)) h0
    simp [Circle.coe_exp, mul_comm] at h1
    rw [mul_comm, Complex.exp_pi_mul_I] at h1
    norm_num at h1
  exact ⟨⟨fun D => h D.isGrading_fst⟩, ⟨fun D => h D.isGrading_snd⟩⟩

/-- There are no data for forms that vanish. -/
theorem isEmpty_floerData_zeroForm :
    IsEmpty (KahlerPotential.FloerData (d := 0) Φ {0} (fun _ => 0) ∅ (fun _ => 0) ∅ fun _ => 0) :=
  ⟨fun D => by
    obtain ⟨v, -, hv⟩ := D.isVolumeFormOn.2 0 rfl
    exact hv rfl⟩

/-- There are no data on the plane without its origin, which is not closed. -/
theorem isEmpty_floerData_punctured (η : ℂ → ℂ [⋀^Fin 1]→ₗ[ℂ] ℂ) :
    IsEmpty (KahlerPotential.FloerData Φ {0}ᶜ η ∅ (fun _ => 0) ∅ fun _ => 0) := by
  refine ⟨fun D => ?_⟩
  have h := D.isRegularPath.1.2.2.2.2.1
  rw [D.range_eq] at h
  have h2 := closure_compl_singleton (x := (0 : ℂ))
  rw [h.closure_eq] at h2
  exact absurd (h2 ▸ mem_univ (0 : ℂ)) fun h => h rfl

end NoData

/-! ### The point -/

section Point

open EmbeddedKahler.Models

variable {Φ θ₀ θ₁ : ℂ → ℝ}

/-- The isotopy keeps the submanifold: in all data for the point with itself the point stays. -/
theorem nonempty_generator_point (D : KahlerPotential.FloerData (d := 0) Φ {0}
    (fun _ => AlternatingMap.constOfIsEmpty ℂ ℂ (Fin 0) 1) {0} θ₀ {0} θ₁) :
    Nonempty D.Generator := by
  obtain ⟨x, hx⟩ : (0 : ℂ) ∈ range D.ι := D.range_eq.ge rfl
  exact ⟨⟨x, hx, 0, rfl, ((D.isHamiltonianFlow.1.bijOn 1 ⟨zero_le_one, le_rfl⟩).mapsTo rfl).trans
    hx.symm⟩⟩

/-- **The point** with the gradings `0` and `m`, for a Kähler potential: nothing moves, and the
almost complex structure is the given one. -/
noncomputable def pointData (hΦ : IsKahlerPotential Φ) (m : ℤ) :
    KahlerPotential.FloerData (d := 0) Φ {0} (fun _ => AlternatingMap.constOfIsEmpty ℂ ℂ (Fin 0) 1)
      {0} (fun _ => 0) {0} (fun _ => m) where
  M := Point
  ι := pointEmb
  range_eq := range_pointEmb
  isKahlerPotential := hΦ
  isVolumeFormOn := isVolumeFormOn_const_one _ fun _ _ => rfl
  isCompactExactLagrangian_fst := isCompactExactLagrangian_point hΦ.contDiff
  isCompactExactLagrangian_snd := isCompactExactLagrangian_point hΦ.contDiff
  isGrading_fst := (isGradedLagrangian_singleton _ ⟨0, by simp⟩).2.2.2.2
  isGrading_snd := (isGradedLagrangian_singleton _ ⟨m, rfl⟩).2.2.2.2
  hamiltonian := fun _ _ => 0
  flow := fun _ y => y
  isHamiltonianFlow := isHamiltonianFlow_id (isSymplecticSubmanifold_point hΦ.contDiff)
  grading := fun _ _ => m
  continuousOn_grading := continuousOn_const
  grading_zero := fun _ _ => rfl
  hasSquaredPhase := fun y hy s _ => by
    obtain rfl : y = 0 := hy
    simp only [image_id']
    refine (hasSquaredPhase_point_iff _).2 ?_
    rw [mul_comm]
    exact Circle.exp_int_mul_two_pi m
  J := complexStructurePath Point
  isRegularPath := ⟨⟨isRegularPath_point.1.1, fun _ _ _ _ _ =>
    ⟨congrArg₂ _ (Subsingleton.elim (α := Point) _ _) (Subsingleton.elim (α := Point) _ _),
      fun hv => absurd (Subsingleton.elim (α := Point) _ _) hv⟩, isRegularPath_point.1.2.2⟩,
    isRegularPath_point.2⟩

variable {m : ℤ} (D : KahlerPotential.FloerData (d := 0) Φ {0}
  (fun _ => AlternatingMap.constOfIsEmpty ℂ ℂ (Fin 0) 1) {0} (fun _ => 0) {0} fun _ => m)

/-- The grading is continued from the given one: **in all data for the point with the gradings `0`
and `m` the generator has the degree `m`.** -/
theorem hasDegree_point_iff (x : D.Generator) (k : ℤ) : D.HasDegree x k ↔ k = m := by
  suffices key : ∀ k, D.HasDegree x k → k = m by
    obtain ⟨l, hl, -⟩ := D.existsUnique_hasDegree x
    exact ⟨key k, fun h => (h.trans (key l hl).symm) ▸ hl⟩
  rintro k ⟨y, hy, hxy, n, e, α, he, hs, -, -, -, hk⟩
  obtain rfl : y = 0 := hy
  have hz : D.ι x = 0 := (D.range_eq ▸ mem_range_self (f := D.ι) x.1 :)
  obtain rfl : n = 0 := by
    rw [hz, tangent_singleton_zero, Submodule.restrictScalars_eq_bot_iff] at hs
    by_contra hn
    exact he.ne_zero ⟨0, Nat.pos_of_ne_zero hn⟩
      ((Submodule.mem_bot ℂ).1 (hs ▸ Submodule.subset_span (mem_range_self _)))
  have hint : ∀ s : Icc (0 : ℝ) 1, ∃ m : ℤ, D.grading 0 s = m := fun s => by
    have hs := D.hasSquaredPhase 0 rfl s s.2
    rw [image_singleton, show D.flow s 0 = 0 from (D.isHamiltonianFlow.1.bijOn s s.2).mapsTo rfl,
      hasSquaredPhase_point_iff] at hs
    obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 hs
    exact ⟨m, mul_left_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) (by linarith)⟩
  have hc : Continuous fun s : Icc (0 : ℝ) 1 => D.grading 0 s :=
    D.continuousOn_grading.comp_continuous (continuous_const.prodMk continuous_subtype_val)
      fun s => ⟨rfl, s.2⟩
  choose l hl using hint
  have hl' : Continuous l := Int.isClosedEmbedding_coe_real.isInducing.continuous_iff.2
    (by simpa [Function.comp_def, ← hl] using hc)
  have : PreconnectedSpace (Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
  have h01 : l ⟨1, zero_le_one, le_rfl⟩ = l ⟨0, le_rfl, zero_le_one⟩ :=
    PreconnectedSpace.constant inferInstance hl'
  have h1 := hl ⟨1, zero_le_one, le_rfl⟩
  rw [h01, ← hl, D.grading_zero 0 rfl] at h1
  simpa [h1] using hk

/-- The differential of the point is zero: its one strip, the constant one, is not rigid. -/
theorem differential_point : D.differential = 0 := by
  refine Finsupp.lhom_ext fun y c => Finsupp.ext fun x => ?_
  rw [← mul_one c, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, Finsupp.smul_apply,
    differential_apply_eq_zero D ((hasDegree_point_iff D y m).2 rfl)
      fun h => by simpa using (hasDegree_point_iff D x _).1 h]
  simp

/-- **The cohomology of the point** with the gradings `0` and `m` is `ℤ/2` in the degree `m`. -/
theorem finrank_cohomology_point (k : ℤ) :
    Module.finrank (ZMod 2) (D.cohomology k) = if k = m then 1 else 0 := by
  have h (f : (D.Generator →₀ ZMod 2) →ₗ[ZMod 2] (D.Generator →₀ ZMod 2)) (hf : f = 0) :
      Nonempty (gradedCohomology f (fun i => Finsupp.supported (ZMod 2) (ZMod 2)
        {x | D.HasDegree x i}) k ≃ₗ[ZMod 2]
          Finsupp.supported (ZMod 2) (ZMod 2) {x | D.HasDegree x k}) :=
    hf ▸ FloerDataSanity.gradedCohomology_zero _ k
  obtain ⟨e⟩ := h D.differential (differential_point D)
  refine e.finrank_eq.trans ?_
  obtain ⟨x⟩ := nonempty_generator_point D
  have hz : ∀ x : D.M, D.ι x = 0 := fun x => (D.range_eq ▸ mem_range_self (f := D.ι) x :)
  have : Unique D.Generator := ⟨⟨x⟩, fun y => Subtype.ext
    (D.isRegularPath.1.2.2.2.1.isEmbedding.injective ((hz _).trans (hz _).symm))⟩
  split_ifs with hk
  · rw [show {x | D.HasDegree x k} = univ from
      eq_univ_of_forall fun x => (hasDegree_point_iff D x k).2 hk, Finsupp.supported_univ,
      finrank_top, Module.finrank_finsupp_self, Fintype.card_unique]
  · rw [show {x | D.HasDegree x k} = ∅ from
      eq_empty_of_forall_notMem fun x h => hk ((hasDegree_point_iff D x k).1 h),
      Finsupp.supported_empty, finrank_bot]

end Point

/-! ### The flat potential -/

section Flat

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ} {Φ : E → ℝ}
  {Y : Set E} {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} {L₀ L₁ : Set E} {θ₀ θ₁ : E → ℝ}
  (hΦ : Φ = fun y => ‖y‖ ^ 2 / 4) (D : KahlerPotential.FloerData Φ Y η L₀ θ₀ L₁ θ₁)

/-- For the flat potential the generators have the degrees of the data for the Hermitian metric. -/
theorem hasDegree_flat : (FloerData.flatEquiv hΦ D).HasDegree = D.HasDegree :=
  D.hasDegree_flatEquiv hΦ

/-- For the flat potential the cohomology is that of the data for the Hermitian metric. -/
theorem cohomology_flat (k : ℤ) :
    Nonempty ((FloerData.flatEquiv hΦ D).cohomology k ≃ₗ[ZMod 2] D.cohomology k) :=
  D.nonempty_cohomology_flatEquiv hΦ k

/-- So is that over a ring, if the signed differential squares to zero. -/
theorem exists_complex_flat {R : Type} [CommRing R]
    (o : CoherentOrientation {(FloerData.flatEquiv hΦ D).J} (FloerData.flatEquiv hΦ D).firstSet
      (FloerData.flatEquiv hΦ D).secondSet)
    (hd : D.differentialOver R o ∘ₗ D.differentialOver R o = 0) :
    ∃ (C : CochainComplex (ModuleCat.{0} R) ℤ)
      (e : ∀ i, C.X i ≃ₗ[R] Finsupp.supported R R {x | D.HasDegree x i}),
      (∀ i c, (e (i + 1) (C.d i (i + 1) c) : D.Generator →₀ R) = D.differentialOver R o (e i c)) ∧
        ∀ i, Nonempty (C.homology i ≃ₗ[R] (FloerData.flatEquiv hΦ D).cohomologyOver R o i) :=
  D.exists_complex_flat hΦ o hd

end Flat

/-! ### Examples for the flat potential -/

section Examples

open FloerDataSanity

/-- **Two circles** that meet in two points, of the degrees zero and one: the differential carries
the one of degree zero to the other, and the cohomology vanishes. -/
theorem exists_floerData_circles :
    ∃ (η : EuclideanSpace ℂ (Fin 3) → EuclideanSpace ℂ (Fin 3) [⋀^Fin 1]→ₗ[ℂ] ℂ)
      (θ₀ θ₁ : EuclideanSpace ℂ (Fin 3) → ℝ)
      (D : KahlerPotential.FloerData (fun y => ‖y‖ ^ 2 / 4) twicePunctured η (circleOver (-1)) θ₀
        (circleOver 1) θ₁) (x y : D.Generator),
      x ≠ y ∧ (∀ z, z = x ∨ z = y) ∧ (∀ k, D.HasDegree x k ↔ k = 0) ∧
        (∀ k, D.HasDegree y k ↔ k = 1) ∧
        D.differential (Finsupp.single x 1) = Finsupp.single y 1 ∧
        D.differential (Finsupp.single y 1) = 0 ∧ ∀ k, Subsingleton (D.cohomology k) := by
  obtain ⟨η, θ₀, θ₁, D, x, y, hne, hz, hx, hy, h1, h2, hc⟩ :=
    FloerDataSanity.exists_floerData_circles
  let D' := (KahlerPotential.FloerData.flatEquiv rfl).symm D
  have hd : D.HasDegree = D'.HasDegree := D'.hasDegree_flatEquiv rfl
  refine ⟨η, θ₀, θ₁, D', x, y, hne, hz, hd ▸ hx, hd ▸ hy, h1, h2, fun k => ?_⟩
  obtain ⟨e⟩ := D'.nonempty_cohomology_flatEquiv rfl k
  exact ⟨fun a b => e.symm.injective ((hc k).elim _ _)⟩

/-- **The cohomology of a two-sphere with itself is that of the sphere**: after an isotopy the
sphere meets itself in two poles, of the degrees zero and two. -/
theorem exists_floerData_sphere : ∃ (θ₀ : ℝ) (D : KahlerPotential.FloerData
      (fun y => ‖y‖ ^ 2 / 4) (SymplecticKhovanov.fibre 1 ![-1, 1])
      (SymplecticKhovanov.fibreVolume 1) hermitianSphere (fun _ => θ₀) hermitianSphere fun _ => θ₀)
    (x y : D.Generator), (∀ z, z = x ∨ z = y) ∧ (∀ k, D.HasDegree x k ↔ k = 0) ∧
      (∀ k, D.HasDegree y k ↔ k = 2) ∧
      ∀ k, Module.finrank (ZMod 2) (D.cohomology k) = if k = 0 ∨ k = 2 then 1 else 0 := by
  obtain ⟨θ₀, D, x, y, hz, hx, hy, hc⟩ := FloerDataSanity.exists_floerData_sphere
  let D' := (KahlerPotential.FloerData.flatEquiv rfl).symm D
  have hd : D.HasDegree = D'.HasDegree := D'.hasDegree_flatEquiv rfl
  refine ⟨θ₀, D', x, y, hz, hd ▸ hx, hd ▸ hy, fun k => ?_⟩
  obtain ⟨e⟩ := D'.nonempty_cohomology_flatEquiv rfl k
  exact e.finrank_eq.symm.trans (hc k)

end Examples

end KahlerPotential.FloerTest
