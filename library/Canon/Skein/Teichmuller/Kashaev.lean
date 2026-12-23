import Canon.Skein.Teichmuller.Coordinate
import Canon.RingTheory.NoncommutativeTorus.Basic
import Mathlib.Algebra.FreeAlgebra
import Mathlib.RingTheory.OreLocalization.Ring
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

noncomputable section

open Complex MeasureTheory OreLocalization
local notation "ℝ₊" => {x : ℝ // 0 < x}

/-- The deformation parameter `q = exp(√-1 ℏ)`.
See more: kashaev-quantization-teichmuller, §2, unnumbered.
Catalogue: qt-con-the-quantum-algebra-a-tau. -/
def kashaevQ (ℏ : ℝ) : ℂ := cexp (ℏ * I)

/-- The relations `t̂₁ t̂₂ = q² t̂₂ t̂₁`, `t̂ᵢ t''̂ⱼ = t''̂ⱼ t̂ᵢ` (`t ≠ t''`) of `A(τ)`.
See more: kashaev-quantization-teichmuller, §2, unnumbered.
Catalogue: qt-con-the-quantum-algebra-a-tau. -/
def kashaevRel (X : Type) (ℏ : ℝ) (a b : FreeAlgebra ℂ (X × Fin 2)) : Prop :=
  (∃ t, a = FreeAlgebra.ι ℂ (t, 0) * FreeAlgebra.ι ℂ (t, 1) ∧
      b = kashaevQ ℏ ^ 2 • (FreeAlgebra.ι ℂ (t, 1) * FreeAlgebra.ι ℂ (t, 0))) ∨
    ∃ t t' i j, t ≠ t' ∧ a = FreeAlgebra.ι ℂ (t, i) * FreeAlgebra.ι ℂ (t', j) ∧
      b = FreeAlgebra.ι ℂ (t', j) * FreeAlgebra.ι ℂ (t, i)

/-- The skew polynomial algebra on `t̂₁, t̂₂` (`t ∈ X`) with the relations `kashaevRel`.
See more: kashaev-quantization-teichmuller, §2, unnumbered.
Catalogue: qt-con-the-quantum-algebra-a-tau. -/
abbrev KashaevSkewPolynomial (X : Type) (ℏ : ℝ) : Type := RingQuot (kashaevRel X ℏ)

/-- The generator `t̂ᵢ`.
See more: kashaev-quantization-teichmuller, §2, unnumbered.
Catalogue: qt-con-the-quantum-algebra-a-tau. -/
def KashaevSkewPolynomial.gen {X : Type} (ℏ : ℝ) (p : X × Fin 2) : KashaevSkewPolynomial X ℏ :=
  RingQuot.mkAlgHom ℂ (kashaevRel X ℏ) (FreeAlgebra.ι ℂ p)

/-- `A(X)`: the skew field of fractions (Ore localisation at the non-zero-divisors).
See more: kashaev-quantization-teichmuller, §2, unnumbered.
Catalogue: qt-con-the-quantum-algebra-a-tau. -/
abbrev KashaevAlgebra (X : Type) (ℏ : ℝ) [OreSet (nonZeroDivisors (KashaevSkewPolynomial X ℏ))] :
    Type :=
  OreLocalization (nonZeroDivisors (KashaevSkewPolynomial X ℏ)) (KashaevSkewPolynomial X ℏ)

namespace KashaevAlgebra
variable (X : Type) (ℏ : ℝ) [OreSet (nonZeroDivisors (KashaevSkewPolynomial X ℏ))]

variable {X} in
/-- The generator `t̂ᵢ = t̂ᵢ / 1` of `A(X)`.
See more: kashaev-quantization-teichmuller, §2, unnumbered.
Catalogue: qt-con-the-quantum-algebra-a-tau. -/
def gen (p : X × Fin 2) : KashaevAlgebra X ℏ := numeratorRingHom (KashaevSkewPolynomial.gen ℏ p)

/-- A `*`-structure on `A(X)` with `t̂ᵢ^* = t̂ᵢ`: an antilinear, involutive anti-automorphism.
See more: kashaev-quantization-teichmuller, §2.1.1, unnumbered (eq. 19).
Catalogue: qt-def-the-algebra-structure-on-a-tau. -/
structure StarStructure where
  /-- The involution `x ↦ (x^*)ᵒᵖ`. -/ toRingHom : KashaevAlgebra X ℏ →+* (KashaevAlgebra X ℏ)ᵐᵒᵖ
  map_smul : ∀ (c : ℂ) x, (toRingHom (c • x)).unop = starRingEnd ℂ c • (toRingHom x).unop
  star_star : ∀ x, (toRingHom (toRingHom x).unop).unop = x
  map_gen : ∀ p, (toRingHom (gen ℏ p)).unop = gen ℏ p

end KashaevAlgebra

/-- `dμ = ∏_{t ∈ X} d ln t` on `ℝ₊^X`: the image of Lebesgue measure under `u ↦ (exp u_t)_t`.
See more: kashaev-quantization-teichmuller, §2.1.1, unnumbered.
Catalogue: qt-con-the-hilbert-space-b-tau. -/
def positiveLogMeasure (X : Type) [Fintype X] : Measure (X → ℝ₊) :=
  Measure.map (fun (u : X → ℝ) t => (⟨Real.exp (u t), Real.exp_pos _⟩ : ℝ₊)) volume

namespace PuncturedSurface

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

namespace DecoratedIdealTriangulation

open KashaevAlgebra (gen)

variable {S : PuncturedSurface 𝓝 F} (τ : S.DecoratedIdealTriangulation) (ℏ : ℝ)
  [∀ X : Type, OreSet (nonZeroDivisors (KashaevSkewPolynomial X ℏ))]

/-- `A(τ)`: Kashaev's algebra on the generators `t̂₁, t̂₂`, `t ∈ τ̇`.
See more: kashaev-quantization-teichmuller, §2, unnumbered.
Catalogue: qt-con-the-quantum-algebra-a-tau. -/
abbrev quantumAlgebra : Type := KashaevAlgebra τ.triangulation.1.Face ℏ

/-- `m : A(τ) → A(m(τ))`, `t̂ ↦ t̂'` with `t' = m(t)`; `h` keeps the label of each triangle.
See more: kashaev-quantization-teichmuller, §2, unnumbered.
Catalogue: qt-con-the-algebra-isomorphism-m-a-tau-a-m-tau. -/
def mappingClassIso (h : S.carrier ≃ₜ S.carrier) :
    τ.quantumAlgebra ℏ ≃ₐ[ℂ] (h • τ).quantumAlgebra ℏ := AlgEquiv.refl

/-- `A(τ^e · τ) : A(τ^e) → A(τ)`, the quantized Ptolemy transformation: `x'` gets
`x̂ • ŷ = (x̂₁ ŷ₁, ŝ)`, `y'` gets `x̂ ⋆ ŷ = (ŷ₁ x̂₂ ŝ⁻¹, ŷ₂ ŝ⁻¹)`, `ŝ = x̂₁ ŷ₂ + x̂₂`, others are
kept.
See more: kashaev-quantization-teichmuller, §2, unnumbered (eq. 18).
Catalogue: qt-con-the-morphism-a-tau-e-tau-quantized-ptolemy-pentagon-transfor. -/
structure ElementaryMoveMorphism {τ' : S.DecoratedIdealTriangulation}
    {x y : τ.triangulation.1.Face} {x' y' : τ'.triangulation.1.Face}
    (h : τ.IsDecoratedFlip τ' x y x' y') where
  /-- The algebra map. -/ toAlgHom : τ'.quantumAlgebra ℏ →ₐ[ℂ] τ.quantumAlgebra ℏ
  map_other : ∀ (f : {f // f ≠ x ∧ f ≠ y}) (i : Fin 2),
    toAlgHom (gen ℏ ((h.2.2.2.2.2.2.2.2.2.1.choose f).1, i)) = gen ℏ (f.1, i)
  map_x'_fst : toAlgHom (gen ℏ (x', 0)) = gen ℏ (x, 0) * gen ℏ (y, 0)
  map_x'_snd : toAlgHom (gen ℏ (x', 1)) = gen ℏ (x, 0) * gen ℏ (y, 1) + gen ℏ (x, 1)
  map_y'_fst : toAlgHom (gen ℏ (y', 0)) * toAlgHom (gen ℏ (x', 1)) = gen ℏ (y, 0) * gen ℏ (x, 1)
  map_y'_snd : toAlgHom (gen ℏ (y', 1)) * toAlgHom (gen ℏ (x', 1)) = gen ℏ (y, 1)

/-- `B(τ) = L²(ℝ₊^τ̇, dμ(τ))`, `dμ(τ) = ∏_t d ln t`.
See more: kashaev-quantization-teichmuller, §2.1.1, unnumbered.
Catalogue: qt-con-the-hilbert-space-b-tau. -/
abbrev hilbertSpace : Type := Lp ℂ 2 (positiveLogMeasure τ.triangulation.1.Face)

/-- The functions `G` of the log-coordinates whose restriction `t ↦ G(ln t)` to real `u = ln t` is
a.e. an element of `B(τ)`.
See more: kashaev-quantization-teichmuller, §2.1.1, unnumbered.
Catalogue: qt-con-the-representation-b-of-a-tau-on-b-tau. -/
def logCoordL2 : Submodule ℂ ((τ.triangulation.1.Face → ℂ) → ℂ) where
  carrier := {G | ∃ f : τ.hilbertSpace, (f : _ → ℂ) =ᵐ[positiveLogMeasure τ.triangulation.1.Face]
    fun t => G fun s => (Real.log (t s : ℝ) : ℂ)}
  zero_mem' := ⟨0, Lp.coeFn_zero _ _ _⟩
  add_mem' := fun ⟨f, hf⟩ ⟨g, hg⟩ => ⟨f + g, (Lp.coeFn_add f g).trans (hf.add hg)⟩
  smul_mem' c _ := fun ⟨f, hf⟩ => ⟨c • f, (Lp.coeFn_smul c f).trans (hf.const_smul c)⟩

/-- The restriction `G ↦ [t ↦ G(ln t)] ∈ B(τ)` to real log-coordinates.
See more: kashaev-quantization-teichmuller, §2.1.1, unnumbered.
Catalogue: qt-con-the-representation-b-of-a-tau-on-b-tau. -/
def toHilbertSpace : τ.logCoordL2 →ₗ[ℂ] τ.hilbertSpace where
  toFun G := G.2.choose
  map_add' G G' := Lp.ext <| (G + G').2.choose_spec.trans <|
    (G.2.choose_spec.add G'.2.choose_spec).symm.trans (Lp.coeFn_add _ _).symm
  map_smul' c G := Lp.ext <| (c • G).2.choose_spec.trans <|
    (G.2.choose_spec.const_smul c).symm.trans (Lp.coeFn_smul _ _).symm

end DecoratedIdealTriangulation

end PuncturedSurface

namespace KashaevSkewPolynomial

/-- The quantum plane `C_q[l, m]` (`q = exp(√-1 ℏ)`, so `lm = q² ml`) as the algebra of one
triangle: `t̂₁ ↦ l`, `t̂₂ ↦ m` on the skew polynomial algebra of `τ̇ = Unit`.
See more: kashaev-quantization-teichmuller, §2, unnumbered.
Catalogue: qt-con-the-quantum-algebra-a-tau. -/
def toQuantumPlane (ℏ : ℝ) : KashaevSkewPolynomial Unit ℏ →ₐ[ℂ]
    QuantumTorus.quantumPlane (Units.mk0 (kashaevQ ℏ) (Complex.exp_ne_zero _)) :=
  RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ fun p =>
    ![⟨_, Algebra.subset_adjoin (Set.mem_insert _ _)⟩,
      ⟨_, Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)⟩] p.2, by
    rintro _ _ (⟨t, rfl, rfl⟩ | ⟨t, t', i, j, htt, rfl, rfl⟩)
    · refine Subtype.ext ?_
      generalize hu : Units.mk0 (kashaevQ ℏ) (Complex.exp_ne_zero _) = u
      have hc : (QuantumTorus.commScalar u : ℂ) = kashaevQ ℏ ^ 2 := by
        rw [← hu, QuantumTorus.commScalar, Units.val_pow_eq_pow_val]; rfl
      have h : (QuantumTorus.l u * QuantumTorus.m u : QuantumTorus ℂ u) =
          (QuantumTorus.commScalar u : ℂ) •
            (QuantumTorus.m u * QuantumTorus.l u : QuantumTorus ℂ u) := by
        simp only [QuantumTorus.l, QuantumTorus.m, QuantumTorus.unitOf, MonoidHom.coe_toHomUnits,
          MonoidHom.comp_apply, MonoidAlgebra.of_apply, ← map_mul, MonoidAlgebra.single_mul_single,
          mul_one]
        have hs := map_smul (RingQuot.mkAlgHom ℂ (QuantumTorus.rel ℂ u))
          (QuantumTorus.commScalar u : ℂ)
          (MonoidAlgebra.single (FreeGroup.of 1 * FreeGroup.of 0) (1 : ℂ))
        rw [MonoidAlgebra.smul_single', mul_one] at hs
        exact (RingQuot.mkAlgHom_rel ℂ (s := QuantumTorus.rel ℂ u) ⟨rfl, rfl⟩).trans hs
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Subalgebra.coe_mul, Subalgebra.coe_smul]
      rw [← hc]
      exact h
    · exact absurd (Subsingleton.elim t t') htt⟩

/-- `b(t̂₁)`: multiplication by `t = e^{u_t}` on functions of the log-coordinates `u`.
See more: kashaev-quantization-teichmuller, §2.1.1, unnumbered.
Catalogue: qt-con-the-representation-b-of-a-tau-on-b-tau. -/
def expMul {X : Type} (t : X) : Module.End ℂ ((X → ℂ) → ℂ) where
  toFun G u := cexp (u t) * G u
  map_add' G G' := funext fun u => by simp only [Pi.add_apply]; ring
  map_smul' c G := funext fun u => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- `b(t̂₂) = exp(-2√-1 ℏ t d/dt)`: the shift `u_t ↦ u_t - 2√-1 ℏ` of the log-coordinate.
See more: kashaev-quantization-teichmuller, §2.1.1, unnumbered.
Catalogue: qt-con-the-representation-b-of-a-tau-on-b-tau. -/
def logShift {X : Type} [DecidableEq X] (ℏ : ℝ) (t : X) : Module.End ℂ ((X → ℂ) → ℂ) :=
  LinearMap.funLeft ℂ ℂ fun u => u - (2 * ℏ * I : ℂ) • Pi.single t 1

/-- The representation `b`: `t̂₁ ↦ expMul t`, `t̂₂ ↦ logShift ℏ t`; it respects the relations.
See more: kashaev-quantization-teichmuller, §2.1.1, unnumbered.
Catalogue: qt-con-the-representation-b-of-a-tau-on-b-tau. -/
def representation (X : Type) [DecidableEq X] (ℏ : ℝ) :
    KashaevSkewPolynomial X ℏ →ₐ[ℂ] Module.End ℂ ((X → ℂ) → ℂ) :=
  RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ fun p => ![expMul p.1, logShift ℏ p.1] p.2, by
    rintro _ _ (⟨t, rfl, rfl⟩ | ⟨t, t', i, j, htt, rfl, rfl⟩) <;>
      refine LinearMap.ext fun G => funext fun u => ?_
    · have h : cexp (u t) = kashaevQ ℏ ^ 2 * cexp (u t - 2 * ℏ * I) := by
        rw [kashaevQ, ← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Module.End.mul_apply, LinearMap.smul_apply,
        expMul, logShift, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.funLeft_apply,
        Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.single_eq_same, mul_one]
      rw [h]; ring
    · fin_cases i <;> fin_cases j <;>
        simp only [Nat.succ_eq_add_one, Nat.reduceAdd, expMul, logShift, Fin.zero_eta, Fin.isValue,
          Fin.mk_one, map_mul, FreeAlgebra.lift_ι_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Module.End.mul_apply, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.funLeft_apply, Pi.sub_apply, Pi.smul_apply, ne_eq, htt, Ne.symm htt,
          not_false_eq_true, Pi.single_eq_of_ne, smul_eq_mul, mul_zero, sub_zero, sub_right_comm]
      all_goals ring⟩

/-- The log-Gaussian `f_b(t) = exp(-½ Σ (ln t)² + Σ b_t ln t)`, as the function
`u ↦ ∏_t exp(-u_t² / 2 + b_t u_t)` of the log-coordinates `u = ln t`.
See more: kashaev-quantization-teichmuller, §2.1.1, unnumbered.
Catalogue: qt-con-the-representation-b-of-a-tau-on-b-tau. -/
def logGaussian {X : Type} [Fintype X] (b : X → ℂ) : (X → ℂ) → ℂ :=
  fun u => ∏ t, cexp (-u t ^ 2 / 2 + b t * u t)

/-- `D`: the span of the log-Gaussians `f_b`, `b ∈ ℂ^X`; `b` preserves it.
See more: kashaev-quantization-teichmuller, §2.1.1, unnumbered.
Catalogue: qt-con-the-representation-b-of-a-tau-on-b-tau. -/
def logGaussianSpan (X : Type) [Fintype X] : Submodule ℂ ((X → ℂ) → ℂ) :=
  Submodule.span ℂ (Set.range logGaussian)

/-- The representation `b` on `D`: `b(t̂₁) f_b = f_{b + e_t}`, and `b(t̂₂) f_b` is a multiple of
`f_{b + 2√-1 ℏ e_t}`, so `representation` restricts to `D`.
See more: kashaev-quantization-teichmuller, §2.1.1, unnumbered.
Catalogue: qt-con-the-representation-b-of-a-tau-on-b-tau. -/
def gaussianRepresentation (X : Type) [Fintype X] [DecidableEq X] (ℏ : ℝ) :
    KashaevSkewPolynomial X ℏ →ₐ[ℂ] Module.End ℂ (logGaussianSpan X) :=
  have hzero (b : X → ℂ) : logGaussian b 0 = 1 := by
    simp only [logGaussian, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, neg_zero, zero_div, mul_zero, add_zero, Complex.exp_zero, Finset.prod_const_one]
  have hshift (b v u : X → ℂ) :
      logGaussian b (u + v) = logGaussian b v * logGaussian (b - v) u := by
    simp only [logGaussian, ← Finset.prod_mul_distrib, ← Complex.exp_add, Pi.add_apply,
      Pi.sub_apply]
    exact Finset.prod_congr rfl fun s _ => congrArg cexp (by ring)
  have hexp (b : X → ℂ) (t : X) (u : X → ℂ) :
      logGaussian (b + Pi.single t 1) u = cexp (u t) * logGaussian b u := by
    have h1 : ∏ s, cexp ((Pi.single t 1 : X → ℂ) s * u s) = cexp (u t) := by
      rw [Finset.prod_eq_single t (fun s _ hs => by
        rw [Pi.single_eq_of_ne hs, zero_mul, Complex.exp_zero]) (fun h => absurd
        (Finset.mem_univ t) h), Pi.single_eq_same, one_mul]
    simp only [logGaussian, ← h1, ← Finset.prod_mul_distrib, ← Complex.exp_add, Pi.add_apply]
    exact Finset.prod_congr rfl fun s _ => congrArg cexp (by ring)
  have hmem (b : X → ℂ) : logGaussian b ∈ logGaussianSpan X :=
    Submodule.subset_span ⟨b, rfl⟩
  have hgen (p : X × Fin 2) : ∀ G ∈ logGaussianSpan X,
      representation X ℏ (gen ℏ p) G ∈ logGaussianSpan X := by
    intro G hG
    refine (Submodule.span_le (p := (logGaussianSpan X).comap
      (representation X ℏ (gen ℏ p)))).2 ?_ hG
    rintro _ ⟨b, rfl⟩
    obtain ⟨t, i⟩ := p
    simp only [gen, RingQuot.liftAlgHom_mkAlgHom_apply, representation,
      FreeAlgebra.lift_ι_apply, SetLike.mem_coe, Submodule.mem_comap]
    fin_cases i
    · have e : expMul t (logGaussian b) =
          expMul t (logGaussian b) 0 • logGaussian (b + Pi.single t 1) := by
        refine funext fun u => ?_
        simp only [expMul, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul,
          Pi.zero_apply, Complex.exp_zero, hzero, hexp]
        ring
      simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      rw [e]
      exact Submodule.smul_mem _ _ (hmem _)
    · have e : logShift ℏ t (logGaussian b) = logShift ℏ t (logGaussian b) 0 •
          logGaussian (b - -((2 * ℏ * I : ℂ) • Pi.single t 1)) := by
        refine funext fun u => ?_
        simp only [logShift, LinearMap.funLeft_apply, Pi.smul_apply, smul_eq_mul, sub_eq_add_neg,
          zero_add, hshift b _ u]
      simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [e]
      exact Submodule.smul_mem _ _ (hmem _)
  have hinv (a : KashaevSkewPolynomial X ℏ) : ∀ G ∈ logGaussianSpan X,
      representation X ℏ a G ∈ logGaussianSpan X := by
    obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective ℂ (kashaevRel X ℏ) a
    induction a using FreeAlgebra.induction with
    | grade0 c =>
      intro G hG
      rw [AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_apply]
      exact Submodule.smul_mem _ c hG
    | grade1 p => exact hgen p
    | mul a a' ha ha' =>
      intro G hG
      rw [map_mul, map_mul, Module.End.mul_apply]
      exact ha _ (ha' G hG)
    | add a a' ha ha' =>
      intro G hG
      rw [map_add, map_add, LinearMap.add_apply]
      exact Submodule.add_mem _ (ha G hG) (ha' G hG)
  { toFun := fun a => (representation X ℏ a).restrict (hinv a)
    map_one' := LinearMap.ext fun G => Subtype.ext <| by
      simp only [LinearMap.coe_restrict_apply, map_one, Module.End.one_apply]
    map_mul' := fun a a' => LinearMap.ext fun G => Subtype.ext <| by
      simp only [LinearMap.coe_restrict_apply, map_mul, Module.End.mul_apply]
    map_zero' := LinearMap.ext fun G => Subtype.ext <| by
      simp only [LinearMap.coe_restrict_apply, map_zero, LinearMap.zero_apply,
        ZeroMemClass.coe_zero]
    map_add' := fun a a' => LinearMap.ext fun G => Subtype.ext <| by
      simp only [LinearMap.coe_restrict_apply, map_add, LinearMap.add_apply,
        Submodule.coe_add]
    commutes' := fun c => LinearMap.ext fun G => Subtype.ext <| by
      simp only [LinearMap.coe_restrict_apply, AlgHom.commutes, Module.algebraMap_end_apply,
        Submodule.coe_smul] }

end KashaevSkewPolynomial
