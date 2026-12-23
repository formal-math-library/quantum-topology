import Canon.Skein.Teichmuller.Kashaev
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

noncomputable section

open Complex MeasureTheory OreLocalization
open PuncturedSurface PuncturedSurface.DecoratedIdealTriangulation

local notation "ℝ₊" => {x : ℝ // 0 < x}

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {S : PuncturedSurface 𝓝 F}

namespace KashaevSanity

/-- At `ℏ = π/2`, `q² = -1`: the generators of a triangle anticommute.
Catalogue: qt-con-the-quantum-algebra-a-tau. -/
theorem skewPolynomial_anticommute_halfPi {X : Type} (t : X) :
    KashaevSkewPolynomial.gen (Real.pi / 2) (t, 0) *
        KashaevSkewPolynomial.gen (Real.pi / 2) (t, 1) =
      -(KashaevSkewPolynomial.gen (Real.pi / 2) (t, 1) *
        KashaevSkewPolynomial.gen (Real.pi / 2) (t, 0)) := by
  have hq : kashaevQ (Real.pi / 2) ^ 2 = -1 := by
    rw [kashaevQ, ← Complex.exp_nat_mul]
    convert Complex.exp_pi_mul_I using 2
    push_cast; ring
  have hr : kashaevRel X (Real.pi / 2) (FreeAlgebra.ι ℂ (t, 0) * FreeAlgebra.ι ℂ (t, 1))
      (kashaevQ (Real.pi / 2) ^ 2 • (FreeAlgebra.ι ℂ (t, 1) * FreeAlgebra.ι ℂ (t, 0))) :=
    Or.inl ⟨t, rfl, rfl⟩
  have hw : kashaevQ (Real.pi / 2) ^ 2 • (FreeAlgebra.ι ℂ (t, (1 : Fin 2)) *
      FreeAlgebra.ι ℂ (t, (0 : Fin 2))) =
      -(FreeAlgebra.ι ℂ (t, (1 : Fin 2)) * FreeAlgebra.ι ℂ (t, (0 : Fin 2))) := by
    rw [hq, neg_one_smul]
  simp only [KashaevSkewPolynomial.gen, ← map_mul]
  rw [RingQuot.mkAlgHom_rel ℂ hr]
  exact (congrArg (RingQuot.mkAlgHom ℂ (kashaevRel X (Real.pi / 2))) hw).trans (map_neg _ _)

/-- Generators of distinct triangles commute.
Catalogue: qt-con-the-quantum-algebra-a-tau. -/
theorem skewPolynomial_commute_of_ne {X : Type} (ℏ : ℝ) {t t' : X} (h : t ≠ t') (i j : Fin 2) :
    KashaevSkewPolynomial.gen ℏ (t, i) * KashaevSkewPolynomial.gen ℏ (t', j) =
      KashaevSkewPolynomial.gen ℏ (t', j) * KashaevSkewPolynomial.gen ℏ (t, i) := by
  simp only [KashaevSkewPolynomial.gen, ← map_mul]
  exact RingQuot.mkAlgHom_rel ℂ (Or.inr ⟨t, t', i, j, h, rfl, rfl⟩)

/-- The anticommutation at `ℏ = π/2` holds in `A(X)`.
Catalogue: qt-con-the-quantum-algebra-a-tau. -/
theorem gen_anticommute_halfPi {X : Type}
    [OreSet (nonZeroDivisors (KashaevSkewPolynomial X (Real.pi / 2)))] (t : X) :
    KashaevAlgebra.gen (Real.pi / 2) (t, 0) * KashaevAlgebra.gen (Real.pi / 2) (t, 1) =
      -(KashaevAlgebra.gen (Real.pi / 2) (t, 1) * KashaevAlgebra.gen (Real.pi / 2) (t, 0)) := by
  simp only [KashaevAlgebra.gen, ← map_mul, skewPolynomial_anticommute_halfPi, map_neg]

/-- Every non-zero-divisor of the skew polynomial algebra is a unit of `A(X)`.
Catalogue: qt-con-the-quantum-algebra-a-tau. -/
theorem isUnit_of_mem_nonZeroDivisors {X : Type} (ℏ : ℝ)
    [OreSet (nonZeroDivisors (KashaevSkewPolynomial X ℏ))] (s : KashaevSkewPolynomial X ℏ)
    (hs : s ∈ nonZeroDivisors (KashaevSkewPolynomial X ℏ)) :
    IsUnit (numeratorRingHom s : KashaevAlgebra X ℏ) :=
  ⟨numeratorUnit ⟨s, hs⟩, rfl⟩

variable {X : Type} {ℏ : ℝ} [OreSet (nonZeroDivisors (KashaevSkewPolynomial X ℏ))]

/-- A `*`-structure reverses products: `(t̂₁ t̂₂)^* = t̂₂ t̂₁`.
Catalogue: qt-def-the-algebra-structure-on-a-tau. -/
theorem star_gen_mul_gen (s : KashaevAlgebra.StarStructure X ℏ) (t : X) :
    (s.toRingHom (KashaevAlgebra.gen ℏ (t, 0) * KashaevAlgebra.gen ℏ (t, 1))).unop =
      KashaevAlgebra.gen ℏ (t, 1) * KashaevAlgebra.gen ℏ (t, 0) := by
  rw [map_mul, MulOpposite.unop_mul, s.map_gen, s.map_gen]

/-- A `*`-structure is antilinear: `(c · 1)^* = c̄ · 1`.
Catalogue: qt-def-the-algebra-structure-on-a-tau. -/
theorem star_smul_one (s : KashaevAlgebra.StarStructure X ℏ) (c : ℂ) :
    (s.toRingHom (c • 1)).unop = starRingEnd ℂ c • (1 : KashaevAlgebra X ℏ) := by
  rw [s.map_smul, map_one, MulOpposite.unop_one]

/-- A `*`-structure is a `StarRing` structure on `A(X)`: `x^* = (s x)ᵒᵖ`.
Catalogue: qt-def-the-algebra-structure-on-a-tau. -/
abbrev starRingOfStarStructure (s : KashaevAlgebra.StarStructure X ℏ) :
    StarRing (KashaevAlgebra X ℏ) where
  star x := (s.toRingHom x).unop
  star_involutive := s.star_star
  star_mul x y := by simp only [map_mul, MulOpposite.unop_mul]
  star_add x y := by simp only [map_add, MulOpposite.unop_add]

/-- The `StarRing` of a `*`-structure is a `StarModule ℂ` (antilinear).
Catalogue: qt-def-the-algebra-structure-on-a-tau. -/
theorem starModule_of_starStructure (s : KashaevAlgebra.StarStructure X ℏ) :
    letI := starRingOfStarStructure s
    StarModule ℂ (KashaevAlgebra X ℏ) :=
  letI := starRingOfStarStructure s
  ⟨fun c x => (s.map_smul c x).trans (by rw [starRingEnd_apply]; rfl)⟩

/-- The `StarRing` of a `*`-structure fixes the generators: `t̂ᵢ^* = t̂ᵢ`.
Catalogue: qt-def-the-algebra-structure-on-a-tau. -/
theorem star_gen_of_starStructure (s : KashaevAlgebra.StarStructure X ℏ) (p : X × Fin 2) :
    letI := starRingOfStarStructure s
    star (KashaevAlgebra.gen ℏ p) = KashaevAlgebra.gen ℏ p :=
  s.map_gen p

/-- Conversely, a `StarRing` and `StarModule ℂ` structure on `A(X)` fixing the generators is a
`*`-structure, `x ↦ (x^*)ᵒᵖ`.
Catalogue: qt-def-the-algebra-structure-on-a-tau. -/
def starStructureOfStarRing [StarRing (KashaevAlgebra X ℏ)] [StarModule ℂ (KashaevAlgebra X ℏ)]
    (h : ∀ p : X × Fin 2, star (KashaevAlgebra.gen ℏ p) = KashaevAlgebra.gen ℏ p) :
    KashaevAlgebra.StarStructure X ℏ where
  toRingHom := (starRingEquiv : KashaevAlgebra X ℏ ≃+* (KashaevAlgebra X ℏ)ᵐᵒᵖ).toRingHom
  map_smul c x := by
    simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, starRingEquiv_apply,
      MulOpposite.unop_op, star_smul, starRingEnd_apply]
  star_star x := star_star x
  map_gen := h

/-- The two constructions are inverse: `StarStructure → StarRing → StarStructure` is the identity.
Catalogue: qt-def-the-algebra-structure-on-a-tau. -/
theorem starStructureOfStarRing_starRingOfStarStructure
    (s : KashaevAlgebra.StarStructure X ℏ) :
    @starStructureOfStarRing X ℏ _ (starRingOfStarStructure s) (starModule_of_starStructure s)
      (star_gen_of_starStructure s) = s := by
  cases s
  rfl

/-- The two constructions are inverse: `StarRing → StarStructure → StarRing` keeps `star`.
Catalogue: qt-def-the-algebra-structure-on-a-tau. -/
theorem star_starRingOfStarStructure [StarRing (KashaevAlgebra X ℏ)]
    [StarModule ℂ (KashaevAlgebra X ℏ)]
    (h : ∀ p : X × Fin 2, star (KashaevAlgebra.gen ℏ p) = KashaevAlgebra.gen ℏ p)
    (x : KashaevAlgebra X ℏ) :
    (starRingOfStarStructure (starStructureOfStarRing h)).star x = star x :=
  rfl

end KashaevSanity

namespace KashaevSanity

open KashaevAlgebra (gen)

variable {ℏ : ℝ} [∀ X : Type, OreSet (nonZeroDivisors (KashaevSkewPolynomial X ℏ))]

/-- `m` sends `t̂ᵢ` to the generator of `m(t)`, which carries the label of `t`.
Catalogue: qt-con-the-algebra-isomorphism-m-a-tau-a-m-tau. -/
theorem mappingClassIso_gen (τ : S.DecoratedIdealTriangulation) (h : S.carrier ≃ₜ S.carrier)
    (t : τ.triangulation.1.Face) (i : Fin 2) :
    τ.mappingClassIso ℏ h (gen ℏ (t, i)) = (gen ℏ (t, i) : (h • τ).quantumAlgebra ℏ) := rfl

/-- `m` is functorial: `m_{h'} ∘ m_h = m_{h' h}`.
Catalogue: qt-con-the-algebra-isomorphism-m-a-tau-a-m-tau. -/
theorem mappingClassIso_trans (τ : S.DecoratedIdealTriangulation) (h h' : S.carrier ≃ₜ S.carrier) :
    (τ.mappingClassIso ℏ h).trans ((h • τ).mappingClassIso ℏ h') = τ.mappingClassIso ℏ (h' * h) :=
  rfl

/-- `A(τ^e · τ)(x̂'₁ x̂'₂) = x̂₁ ŷ₁ (x̂₁ ŷ₂ + x̂₂)`.
Catalogue: qt-con-the-morphism-a-tau-e-tau-quantized-ptolemy-pentagon-transfor. -/
theorem elementaryMove_x' {τ τ' : S.DecoratedIdealTriangulation} {x y : τ.triangulation.1.Face}
    {x' y' : τ'.triangulation.1.Face} {h : τ.IsDecoratedFlip τ' x y x' y'}
    (φ : ElementaryMoveMorphism τ ℏ h) :
    φ.toAlgHom (gen ℏ (x', 0) * gen ℏ (x', 1)) =
      gen ℏ (x, 0) * gen ℏ (y, 0) * (gen ℏ (x, 0) * gen ℏ (y, 1) + gen ℏ (x, 1)) := by
  rw [map_mul, φ.map_x'_fst, φ.map_x'_snd]

/-- `A(τ^e · τ)(ŷ'₂ x̂'₂) = ŷ₂`: `ŷ'₂ = ŷ₂ ŝ⁻¹` and `x̂'₂ = ŝ`.
Catalogue: qt-con-the-morphism-a-tau-e-tau-quantized-ptolemy-pentagon-transfor. -/
theorem elementaryMove_y'_snd {τ τ' : S.DecoratedIdealTriangulation}
    {x y : τ.triangulation.1.Face} {x' y' : τ'.triangulation.1.Face}
    {h : τ.IsDecoratedFlip τ' x y x' y'} (φ : ElementaryMoveMorphism τ ℏ h) :
    φ.toAlgHom (gen ℏ (y', 1) * gen ℏ (x', 1)) = gen ℏ (y, 1) := by
  rw [map_mul, φ.map_y'_snd]

end KashaevSanity

namespace KashaevSanity

/-- The coordinatewise exponential `ℝ^X → ℝ₊^X` is measurable.
Catalogue: qt-con-the-hilbert-space-b-tau. -/
theorem measurable_expCoord (X : Type) :
    Measurable fun (u : X → ℝ) (t : X) => (⟨Real.exp (u t), Real.exp_pos _⟩ : ℝ₊) :=
  measurable_pi_lambda _ fun t => (Real.measurable_exp.comp (measurable_pi_apply t)).subtype_mk

/-- `μ(1 < t < e) = 1` for `dμ = d ln t` (Lebesgue `dt` would give `e - 1`).
Catalogue: qt-con-the-hilbert-space-b-tau. -/
theorem positiveLogMeasure_unit :
    positiveLogMeasure Unit ((fun t : Unit → ℝ₊ => (t () : ℝ)) ⁻¹' Set.Ioo 1 (Real.exp 1)) = 1 := by
  have hs : MeasurableSet ((fun t : Unit → ℝ₊ => (t () : ℝ)) ⁻¹' Set.Ioo 1 (Real.exp 1)) :=
    measurableSet_Ioo.preimage (measurable_subtype_coe.comp (measurable_pi_apply ()))
  have hpre : (fun (u : Unit → ℝ) (t : Unit) => (⟨Real.exp (u t), Real.exp_pos _⟩ : ℝ₊)) ⁻¹'
      ((fun t : Unit → ℝ₊ => (t () : ℝ)) ⁻¹' Set.Ioo 1 (Real.exp 1)) =
      MeasurableEquiv.funUnique Unit ℝ ⁻¹' Set.Ioo 0 1 := by
    ext u
    show Real.exp (u ()) ∈ Set.Ioo 1 (Real.exp 1) ↔ u () ∈ Set.Ioo 0 1
    simp only [Set.mem_Ioo, Real.one_lt_exp_iff, Real.exp_lt_exp]
  rw [positiveLogMeasure, Measure.map_apply (measurable_expCoord Unit) hs, hpre,
    (volume_preserving_funUnique Unit ℝ).measure_preimage_equiv, Real.volume_Ioo]
  norm_num

/-- Zero triangles: `ℝ₊^∅` is a point of mass one (so `B(∅) = ℂ`).
Catalogue: qt-con-the-hilbert-space-b-tau. -/
theorem positiveLogMeasure_empty : positiveLogMeasure Empty Set.univ = 1 := by
  rw [positiveLogMeasure, Measure.map_apply (measurable_expCoord Empty) MeasurableSet.univ,
    Set.preimage_univ, volume_pi, Measure.pi_univ]
  simp

/-- `B(τ)` is a Hilbert space.
Catalogue: qt-con-the-hilbert-space-b-tau. -/
theorem hilbertSpace_isHilbert (τ : S.DecoratedIdealTriangulation) :
    Nonempty (InnerProductSpace ℂ τ.hilbertSpace) ∧ CompleteSpace τ.hilbertSpace :=
  ⟨⟨inferInstance⟩, inferInstance⟩

/-- A log-Gaussian `f_b` restricted to real log-coordinates is square integrable for `d ln t`.
Catalogue: qt-con-the-representation-b-of-a-tau-on-b-tau. -/
theorem memLp_logGaussian {X : Type} [Fintype X] (b : X → ℂ) :
    MemLp (fun t : X → ℝ₊ =>
      KashaevSkewPolynomial.logGaussian b fun s => (Real.log (t s : ℝ) : ℂ))
      2 (positiveLogMeasure X) := by
  have hg : Measurable fun t : X → ℝ₊ =>
      KashaevSkewPolynomial.logGaussian b fun s => (Real.log (t s : ℝ) : ℂ) := by
    unfold KashaevSkewPolynomial.logGaussian
    fun_prop
  have hm : Measurable fun u : X → ℝ =>
      KashaevSkewPolynomial.logGaussian b fun s => (u s : ℂ) := by
    unfold KashaevSkewPolynomial.logGaussian
    fun_prop
  rw [positiveLogMeasure, memLp_map_measure_iff hg.aestronglyMeasurable
    (measurable_expCoord X).aemeasurable]
  simp only [Function.comp_def, Real.log_exp]
  rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable]
  have e : (fun u : X → ℝ => ‖KashaevSkewPolynomial.logGaussian b fun s => (u s : ℂ)‖ ^ 2) =
      fun u => ∏ s, ‖cexp (-(u s : ℂ) ^ 2 / 2 + b s * u s)‖ ^ 2 := by
    funext u
    simp only [KashaevSkewPolynomial.logGaussian, norm_prod, Finset.prod_pow]
  rw [e, volume_pi]
  refine Integrable.fintype_prod
    (f := fun s (x : ℝ) => ‖cexp (-(x : ℂ) ^ 2 / 2 + b s * x)‖ ^ 2) fun s => ?_
  refine (integrable_cexp_quadratic (b := 1) (by norm_num) (2 * b s) 0).norm.congr
    (Filter.Eventually.of_forall fun x => ?_)
  simp only [← norm_pow, ← Complex.exp_nat_mul]
  congr 2
  push_cast
  ring

/-- Every log-Gaussian restricts to an element of `B(τ)`, so `D ≤ logCoordL2`.
Catalogue: qt-con-the-representation-b-of-a-tau-on-b-tau. -/
theorem logGaussianSpan_le_logCoordL2 (τ : S.DecoratedIdealTriangulation) :
    KashaevSkewPolynomial.logGaussianSpan τ.triangulation.1.Face ≤ τ.logCoordL2 :=
  Submodule.span_le.2 <| Set.range_subset_iff.2 fun b =>
    ⟨(memLp_logGaussian b).toLp _, (memLp_logGaussian b).coeFn_toLp⟩

/-- The invariant domain `D` of `b`, embedded in `B(τ)` by restriction to real `u = ln t`.
Catalogue: qt-con-the-representation-b-of-a-tau-on-b-tau. -/
def gaussianEmbedding (τ : S.DecoratedIdealTriangulation) :
    KashaevSkewPolynomial.logGaussianSpan τ.triangulation.1.Face →ₗ[ℂ] τ.hilbertSpace :=
  τ.toHilbertSpace ∘ₗ Submodule.inclusion (logGaussianSpan_le_logCoordL2 τ)

/-- The embedding of `D` is `G ↦ [t ↦ G(ln t)]`.
Catalogue: qt-con-the-representation-b-of-a-tau-on-b-tau. -/
theorem gaussianEmbedding_ae (τ : S.DecoratedIdealTriangulation)
    (G : KashaevSkewPolynomial.logGaussianSpan τ.triangulation.1.Face) :
    (gaussianEmbedding τ G : _ → ℂ) =ᵐ[positiveLogMeasure τ.triangulation.1.Face]
      fun t => G.1 fun s => (Real.log (t s : ℝ) : ℂ) :=
  (Submodule.inclusion (logGaussianSpan_le_logCoordL2 τ) G).2.choose_spec

/-- `b(t̂₁)` multiplies by `t = e^{u_t}`: `b(t̂₁) 1 = e^{u_t}`.
Catalogue: qt-con-the-representation-b-of-a-tau-on-b-tau. -/
theorem representation_fst_one {X : Type} [DecidableEq X] (ℏ : ℝ) (t : X) (u : X → ℂ) :
    KashaevSkewPolynomial.representation X ℏ (KashaevSkewPolynomial.gen ℏ (t, 0))
      (fun _ => 1) u = cexp (u t) := by
  simp [KashaevSkewPolynomial.representation, KashaevSkewPolynomial.gen,
    KashaevSkewPolynomial.expMul]

/-- `b(t̂₂)` shifts `u_t = ln t` by `-2iℏ`: `b(t̂₂) u_t = u_t - 2iℏ`.
Catalogue: qt-con-the-representation-b-of-a-tau-on-b-tau. -/
theorem representation_snd_coord {X : Type} [DecidableEq X] (ℏ : ℝ) (t : X) (u : X → ℂ) :
    KashaevSkewPolynomial.representation X ℏ (KashaevSkewPolynomial.gen ℏ (t, 1))
      (fun v => v t) u = u t - 2 * ℏ * I := by
  simp [KashaevSkewPolynomial.representation, KashaevSkewPolynomial.gen,
    KashaevSkewPolynomial.logShift]

end KashaevSanity

namespace KashaevSanity

/-- With no triangles, every element of the skew polynomial algebra is a scalar. -/
theorem skewPolynomial_empty_surjective (r : KashaevSkewPolynomial Empty 0) :
    ∃ c : ℂ, algebraMap ℂ _ c = r := by
  obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective ℂ (kashaevRel Empty 0) r
  induction a using FreeAlgebra.induction with
  | grade0 c => exact ⟨c, (AlgHom.commutes _ c).symm⟩
  | grade1 p => exact p.1.elim
  | mul a b ha hb =>
    obtain ⟨c, hc⟩ := ha; obtain ⟨d, hd⟩ := hb
    exact ⟨c * d, by rw [map_mul, map_mul, hc, hd]⟩
  | add a b ha hb =>
    obtain ⟨c, hc⟩ := ha; obtain ⟨d, hd⟩ := hb
    exact ⟨c + d, by rw [map_add, map_add, hc, hd]⟩

/-- With no triangles, the skew polynomial algebra is commutative. -/
theorem skewPolynomial_empty_comm (a b : KashaevSkewPolynomial Empty 0) : a * b = b * a := by
  obtain ⟨c, rfl⟩ := skewPolynomial_empty_surjective a
  exact Algebra.commutes c b

/-- The evaluation `A(∅)`'s skew polynomial algebra `→ ℂ`. -/
def skewPolynomialEmptyEval : KashaevSkewPolynomial Empty 0 →ₐ[ℂ] ℂ :=
  RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ fun p => p.1.elim, fun _ _ h => by
    rcases h with ⟨t, _⟩ | ⟨t, _⟩ <;> exact t.elim⟩

instance : Nontrivial (KashaevSkewPolynomial Empty 0) :=
  ⟨⟨1, 0, fun h => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrArg skewPolynomialEmptyEval h)⟩⟩

/-- With no triangles the skew polynomial algebra is commutative, so its non-zero-divisors
are Ore. -/
instance oreSet_empty : OreSet (nonZeroDivisors (KashaevSkewPolynomial Empty 0)) where
  ore_right_cancel r₁ r₂ s h :=
    ⟨s, by rw [skewPolynomial_empty_comm _ r₁, skewPolynomial_empty_comm _ r₂, h]⟩
  oreNum r _ := r
  oreDenom _ s := s
  ore_eq r s := skewPolynomial_empty_comm _ _

instance : Nontrivial (KashaevAlgebra Empty 0) :=
  nontrivial_of_nonZeroDivisors le_rfl

/-- With no triangles, `A(∅) = ℂ`: every element is a scalar. -/
theorem algebraMap_empty_surjective :
    Function.Surjective (algebraMap ℂ (KashaevAlgebra Empty 0)) := by
  intro x
  induction x using OreLocalization.ind with | _ r s
  obtain ⟨c, rfl⟩ := skewPolynomial_empty_surjective r
  obtain ⟨s, hs⟩ := s
  obtain ⟨d, rfl⟩ := skewPolynomial_empty_surjective s
  have hd : d ≠ 0 := by
    rintro rfl
    exact zero_notMem_nonZeroDivisors (by simpa using hs)
  refine ⟨c * d⁻¹, ?_⟩
  show algebraMap ℂ _ (c * d⁻¹) /ₒ 1 = _
  rw [oreDiv_eq_iff]
  refine ⟨1, algebraMap ℂ _ d, ?_, ?_⟩
  · rw [one_smul, smul_eq_mul, ← map_mul]
    congr 1
    field_simp
  · simp

/-- `A(∅) ≅ ℂ`. -/
def algebraMapEmptyEquiv : ℂ ≃+* KashaevAlgebra Empty 0 :=
  RingEquiv.ofBijective (algebraMap ℂ _)
    ⟨(algebraMap ℂ _).injective, algebraMap_empty_surjective⟩

/-- Degenerate: the `*`-structure of `A(∅) = ℂ` (no triangles), complex conjugation; `t̂ᵢ^* = t̂ᵢ`
is vacuous.
Catalogue: qt-def-the-algebra-structure-on-a-tau. -/
def starStructure_empty : KashaevAlgebra.StarStructure Empty 0 where
  toRingHom := ((algebraMap ℂ (KashaevAlgebra Empty 0)).toOpposite fun x y =>
      (Commute.all x y).map _).comp ((starRingEnd ℂ).comp algebraMapEmptyEquiv.symm.toRingHom)
  map_smul c x := by
    obtain ⟨x, rfl⟩ := algebraMap_empty_surjective x
    have h : ∀ y, algebraMapEmptyEquiv.symm (algebraMap ℂ _ y) = y :=
      algebraMapEmptyEquiv.symm_apply_apply
    have hs : ∀ (a : ℂ) (y : KashaevAlgebra Empty 0), a • y = algebraMap ℂ _ a * y :=
      fun a y => Algebra.smul_def a y
    rw [hs, hs, ← map_mul]
    simp [h]
  star_star x := by
    obtain ⟨x, rfl⟩ := algebraMap_empty_surjective x
    have h : ∀ y, algebraMapEmptyEquiv.symm (algebraMap ℂ _ y) = y :=
      algebraMapEmptyEquiv.symm_apply_apply
    simp [h]
  map_gen p := p.1.elim

end KashaevSanity
