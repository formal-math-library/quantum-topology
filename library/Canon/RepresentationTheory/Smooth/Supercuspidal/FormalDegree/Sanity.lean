import Canon.RepresentationTheory.Smooth.Supercuspidal.FormalDegree
import Canon.AlgebraicGeometry.Group.Reductive.RootSL2
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

noncomputable section

open MeasureTheory Matrix TensorProduct DirectSum CategoryTheory MonoidalCategory
open scoped NNReal ENNReal Pointwise

namespace MeasureTheory

/-- The modulus of `ℝ` at `2` is `2`. -/
theorem distribHaarChar_real_two : distribHaarChar ℝ (Units.mk0 (2 : ℝ) two_ne_zero) = 2 := by
  refine distribHaarChar_eq_of_measure_smul_eq_mul (μ := (volume : Measure ℝ))
    (s := Set.Icc (0 : ℝ) 1) (by simp) (by simp) ?_
  have hs : (Units.mk0 (2 : ℝ) two_ne_zero • Set.Icc (0 : ℝ) 1) = (2 : ℝ) • Set.Icc (0 : ℝ) 1 :=
    rfl
  rw [hs, Measure.addHaar_smul, Module.finrank_self]
  norm_num

/-- The modulus of `ℂ` at `2` is `|2|² = 4`. -/
theorem distribHaarChar_complex_two : distribHaarChar ℂ (Units.mk0 (2 : ℂ) two_ne_zero) = 4 := by
  refine distribHaarChar_eq_of_measure_smul_eq_mul (μ := (volume : Measure ℂ))
    (s := Metric.closedBall (0 : ℂ) 1) (Metric.measure_closedBall_pos volume 0 one_pos).ne'
    measure_closedBall_lt_top.ne ?_
  have hs : (Units.mk0 (2 : ℂ) two_ne_zero • Metric.closedBall (0 : ℂ) 1) =
      (2 : ℝ) • Metric.closedBall (0 : ℂ) 1 := by
    show (fun z => Units.mk0 (2 : ℂ) two_ne_zero • z) '' _ = (fun z => (2 : ℝ) • z) '' _
    congr 1
  rw [hs, Measure.addHaar_smul, Complex.finrank_real_complex]
  norm_num

/-- The modulus of `ℝ` is the absolute value: `|a|_ℝ = |a|`. -/
theorem distribHaarChar_real (a : ℝˣ) : distribHaarChar ℝ a = ‖(a : ℝ)‖₊ := by
  refine distribHaarChar_eq_of_measure_smul_eq_mul (μ := (volume : Measure ℝ))
    (s := Set.Icc (0 : ℝ) 1) (by simp) (by simp) ?_
  have hs : (a • Set.Icc (0 : ℝ) 1) = (a : ℝ) • Set.Icc (0 : ℝ) 1 := rfl
  rw [hs, Measure.addHaar_smul, Module.finrank_self, pow_one, Real.volume_Icc, sub_zero,
    ENNReal.ofReal_one, mul_one, ← enorm_eq_nnnorm, Real.enorm_eq_ofReal_abs, mul_one]

/-- `|2 dx| = 2 |dx|` on `ℝ¹`: the density is the modulus `|2|_ℝ = 2`. -/
theorem Measure.ofTopForm_real_two :
    Measure.ofTopForm (volume : Measure ℝ) (fun _ => (2 : ℝ) •
      ContinuousAlternatingMap.ofSubsingleton ℝ (Fin 1 → ℝ) ℝ 0 (ContinuousLinearMap.proj 0)) =
      (2 : ℝ≥0∞) • Measure.pi fun _ : Fin 1 => (volume : Measure ℝ) := by
  rw [Measure.ofTopForm, ← withDensity_const]
  congr 1
  funext x
  split_ifs with h
  · simp at h
  · rw [show Units.mk0 _ h = Units.mk0 (2 : ℝ) two_ne_zero from Units.ext (by simp),
      distribHaarChar_real_two]
    norm_num

/-- `|2 dz| = 4 |dz|` on `ℂ¹`: the density is the modulus `|2|_ℂ = 4`, not the norm `2`. -/
theorem Measure.ofTopForm_complex_two :
    Measure.ofTopForm (volume : Measure ℂ) (fun _ => (2 : ℂ) •
      ContinuousAlternatingMap.ofSubsingleton ℂ (Fin 1 → ℂ) ℂ 0 (ContinuousLinearMap.proj 0)) =
      (4 : ℝ≥0∞) • Measure.pi fun _ : Fin 1 => (volume : Measure ℂ) := by
  rw [Measure.ofTopForm, ← withDensity_const]
  congr 1
  funext x
  split_ifs with h
  · simp at h
  · rw [show Units.mk0 _ h = Units.mk0 (2 : ℂ) two_ne_zero from Units.ext (by simp),
      distribHaarChar_complex_two]
    norm_num

/-- `|0| = 0`: the zero form gives the zero measure (the density is `0` where `ω` vanishes). -/
theorem Measure.ofTopForm_zero {F : Type*} [Field F] [TopologicalSpace F] [IsTopologicalRing F]
    [LocallyCompactSpace F] [MeasurableSpace F] (μ : Measure F) {n : ℕ} :
    Measure.ofTopForm μ (0 : (Fin n → F) → (Fin n → F) [⋀^Fin n]→L[F] F) = 0 := by
  simp [Measure.ofTopForm]

/-- On `ℝⁿ` with Lebesgue measure, `|ω|` for a constant form `ω` is Mathlib's
`AlternatingMap.measure` (both give the unit cube the mass `|ω(e₁, …, eₙ)|`). -/
theorem Measure.ofTopForm_volume_const {n : ℕ} [Fact (Module.finrank ℝ (Fin n → ℝ) = n)]
    (ω : (Fin n → ℝ) [⋀^Fin n]→L[ℝ] ℝ) :
    Measure.ofTopForm (volume : Measure ℝ) (fun _ => ω) = ω.toAlternatingMap.measure := by
  have hK : ω.toAlternatingMap.measure (Pi.basisFun ℝ (Fin n)).parallelepiped =
      ENNReal.ofReal |ω (fun i => Pi.single i 1)| := by
    rw [Module.Basis.coe_parallelepiped, AlternatingMap.measure_parallelepiped,
      show ⇑(Pi.basisFun ℝ (Fin n)) = fun i => Pi.single i 1 from
        funext (Pi.basisFun_apply ℝ (Fin n))]
    rfl
  rw [addHaarMeasure_unique ω.toAlternatingMap.measure (Pi.basisFun ℝ (Fin n)).parallelepiped,
    hK, Module.Basis.parallelepiped_basisFun, addHaarMeasure_eq_volume_pi, Measure.ofTopForm,
    ← volume_pi, ← withDensity_const]
  congr 1
  funext x
  split_ifs with h
  · simp [h]
  · rw [distribHaarChar_real, Units.val_mk0, ← enorm_eq_nnnorm, Real.enorm_eq_ofReal_abs]

end MeasureTheory

namespace Matrix.GeneralLinearGroup

/-- `g ∈ N_F` iff `g = (1 x; 0 1)` with `x = g₀₁`. -/
theorem mem_upperUnipotentSubgroup_iff {F : Type*} [Field F] (g : GL (Fin 2) F) :
    g ∈ upperUnipotentSubgroup F ↔ g = GeneralLinearGroup.upperRightHom (g 0 1) := by
  constructor
  · intro h
    obtain ⟨x, rfl⟩ := MonoidHom.mem_range.mp h
    rw [GeneralLinearGroup.ext_iff]
    intro i j
    fin_cases i <;> fin_cases j <;> simp
  · intro h
    exact MonoidHom.mem_range.mpr ⟨Multiplicative.ofAdd (g 0 1), by simpa using h.symm⟩

/-- The lower unitriangular `(1 0; x 1)`. -/
def lowerUnipotent (F : Type*) [Field F] (x : F) : GL (Fin 2) F :=
  GeneralLinearGroup.mkOfDetNeZero !![1, 0; x, 1] (by simp)

/-- `(1 5; 0 1) ∈ N_ℚ` and `(1 0; 1 1) ∉ N_ℚ`. -/
theorem upperUnipotentSubgroup_test :
    GeneralLinearGroup.upperRightHom (5 : ℚ) ∈ upperUnipotentSubgroup ℚ ∧
      lowerUnipotent ℚ 1 ∉ upperUnipotentSubgroup ℚ := by
  refine ⟨MonoidHom.mem_range.mpr ⟨Multiplicative.ofAdd 5, by simp⟩, fun h => ?_⟩
  rw [mem_upperUnipotentSubgroup_iff, GeneralLinearGroup.ext_iff] at h
  have h10 := h 1 0
  have e : ((lowerUnipotent ℚ 1 : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) 1 0 = 1 := rfl
  rw [e] at h10
  simp at h10

end Matrix.GeneralLinearGroup

namespace Matrix.SpecialLinearGroup

variable {F : Type*} [Field F]

/-- `A ∈ N_F ⊆ SL(2, F)` iff `A = (1 x; 0 1)`. -/
theorem mem_upperUnipotentSubgroup_iff (A : SpecialLinearGroup (Fin 2) F) :
    A ∈ upperUnipotentSubgroup F ↔ A 0 0 = 1 ∧ A 1 0 = 0 ∧ A 1 1 = 1 := by
  have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by rw [← det_fin_two]; exact A.2
  have key : ∀ w : Fin 2 → F, (A • w - w) 1 = A 1 0 * w 0 + (A 1 1 - 1) * w 1 := by
    intro w
    simp only [SpecialLinearGroup.smul_def, Matrix.smul_eq_mulVec, Pi.sub_apply, mulVec,
      dotProduct, Fin.sum_univ_two]
    ring
  have span : ∀ v : Fin 2 → F, (∃ a : F, a • (Pi.single 0 1 : Fin 2 → F) = v) ↔ v 1 = 0 := by
    intro v
    constructor
    · rintro ⟨a, rfl⟩
      simp
    · intro hv
      exact ⟨v 0, by ext i; fin_cases i <;> simp [hv]⟩
  simp only [upperUnipotentSubgroup, SpecialLinearGroup.mem_lineStab_iff,
    Submodule.mem_span_singleton, span, key]
  constructor
  · intro h
    have h0 := h (Pi.single 0 1)
    have h1 := h (Pi.single 1 1)
    simp only [Pi.single_eq_same, ne_eq, one_ne_zero, not_false_eq_true, Pi.single_eq_of_ne,
      zero_ne_one, mul_one, mul_zero, add_zero, zero_add] at h0 h1
    have h11 : A 1 1 = 1 := sub_eq_zero.mp h1
    refine ⟨?_, h0, h11⟩
    rw [h0, h11] at hdet
    simpa using hdet
  · rintro ⟨-, h10, h11⟩ w
    rw [h10, h11]
    ring

/-- `N_F` is Mathlib's `lineStab` of `F e₁`, and its members are the `(1 x; 0 1)`. -/
theorem upperUnipotentSubgroup_eq_lineStab :
    upperUnipotentSubgroup F = SpecialLinearGroup.lineStab (F ∙ Pi.single 0 1) ∧
      ∀ A, A ∈ upperUnipotentSubgroup F ↔ A 0 0 = 1 ∧ A 1 0 = 0 ∧ A 1 1 = 1 :=
  ⟨rfl, mem_upperUnipotentSubgroup_iff⟩

/-- `(1 5; 0 1) ∈ N_ℚ` and `(1 0; 5 1) ∉ N_ℚ` in `SL(2, ℚ)`. -/
theorem upperUnipotentSubgroup_test :
    (⟨!![(1 : ℚ), 5; 0, 1], by norm_num⟩ : SpecialLinearGroup (Fin 2) ℚ) ∈
        upperUnipotentSubgroup ℚ ∧
      (⟨!![(1 : ℚ), 0; 5, 1], by norm_num⟩ : SpecialLinearGroup (Fin 2) ℚ) ∉
        upperUnipotentSubgroup ℚ := by
  refine ⟨(mem_upperUnipotentSubgroup_iff _).mpr ⟨rfl, rfl, rfl⟩, fun h => ?_⟩
  have h' : (5 : ℚ) = 0 := ((mem_upperUnipotentSubgroup_iff _).mp h).2.1
  norm_num at h'

/-- `diag(2, 1/2) ∈ A_ℚ` and `(1 0; 1 1) ∉ A_ℚ`. -/
theorem diagonalTorus_test :
    (⟨!![(2 : ℚ), 0; 0, 1 / 2], by norm_num⟩ : SpecialLinearGroup (Fin 2) ℚ) ∈
        diagonalSplitTorus ℚ ∧
      (⟨!![(1 : ℚ), 0; 1, 1], by norm_num⟩ : SpecialLinearGroup (Fin 2) ℚ) ∉
        diagonalSplitTorus ℚ := by
  refine ⟨⟨rfl, rfl⟩, fun h => ?_⟩
  have h' : (1 : ℚ) = 0 := h.2
  norm_num at h'

/-- `A_F ∩ N_F = 1`. -/
theorem diagonalTorus_inf_upperUnipotentSubgroup :
    diagonalSplitTorus F ⊓ upperUnipotentSubgroup F = ⊥ := by
  rw [eq_bot_iff]
  intro A hA
  obtain ⟨hT, hN⟩ := Subgroup.mem_inf.mp hA
  have hT' : A 0 1 = 0 ∧ A 1 0 = 0 := hT
  obtain ⟨h00, h10, h11⟩ := (mem_upperUnipotentSubgroup_iff A).mp hN
  rw [Subgroup.mem_bot]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hT'.1, h00, h10, h11]

/-- `A_F` is Canon's `diagonalTorus` (Reductive.RootSL2), the image of `t ↦ diag(t, t⁻¹)`. -/
theorem diagonalSplitTorus_eq_diagonalTorus (F : Type*) [Field F] :
    diagonalSplitTorus F = diagonalTorus F := by
  ext A
  constructor
  · intro hA
    have h : A 0 1 = 0 ∧ A 1 0 = 0 := hA
    have hdet : A 0 0 * A 1 1 = 1 := by
      have := A.2
      rw [det_fin_two, h.1, h.2, mul_zero, sub_zero] at this
      exact this
    refine ⟨Units.mkOfMulEqOne _ _ hdet, Subtype.ext ?_⟩
    rw [corootHom_apply]
    ext i j
    fin_cases i <;> fin_cases j
    · rfl
    · exact h.1.symm
    · exact h.2.symm
    · show ((Units.mkOfMulEqOne _ _ hdet)⁻¹ : Fˣ) = A 1 1
      rfl
  · rintro ⟨t, rfl⟩
    show (corootHom F t : Matrix (Fin 2) (Fin 2) F) 0 1 = 0 ∧
      (corootHom F t : Matrix (Fin 2) (Fin 2) F) 1 0 = 0
    simp

end Matrix.SpecialLinearGroup

namespace IsNonarchimedeanLocalField.GLTwo

/-- Over `ℂ`: `g ↦ g₁₀` and `g ↦ det g` lie in `B`, `g ↦ g₀₀` does not. -/
theorem leftUnipotentInvariant_test :
    (fun g : GL (Fin 2) ℂ => (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0) ∈ leftUnipotentInvariant ℂ ∧
      (fun g : GL (Fin 2) ℂ => (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0) ∉ leftUnipotentInvariant ℂ ∧
      (fun g : GL (Fin 2) ℂ => (g : Matrix (Fin 2) (Fin 2) ℂ).det) ∈ leftUnipotentInvariant ℂ := by
  refine ⟨fun n hn g => ?_, fun h => ?_, fun n hn g => ?_⟩
  · rw [GeneralLinearGroup.mem_upperUnipotentSubgroup_iff] at hn
    rw [hn]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  · have h1 := h (GeneralLinearGroup.upperRightHom 1)
      (MonoidHom.mem_range.mpr ⟨Multiplicative.ofAdd 1, by simp⟩)
      (GeneralLinearGroup.lowerUnipotent ℂ 1)
    have e : ∀ i j, ((GeneralLinearGroup.lowerUnipotent ℂ 1 : GL (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ) i j = !![(1 : ℂ), 0; 1, 1] i j := fun _ _ => rfl
    simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, e] at h1
    norm_num at h1
  · rw [GeneralLinearGroup.mem_upperUnipotentSubgroup_iff] at hn
    show ((n * g : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).det =
      (g : Matrix (Fin 2) (Fin 2) ℂ).det
    rw [hn, Units.val_mul, Matrix.det_mul]
    simp

variable (F : Type*) [Field F]

/-- `g ↦ χ(det g)` as an element of `B`. -/
def detCharFun (χ : Fˣ →* ℂˣ) : leftUnipotentInvariant F :=
  ⟨fun g => ((χ (GeneralLinearGroup.det g) : ℂˣ) : ℂ), fun n hn g => by
    rw [GeneralLinearGroup.mem_upperUnipotentSubgroup_iff] at hn
    have hdet : GeneralLinearGroup.det n = 1 := by
      rw [hn]
      ext
      simp
    simp [map_mul, hdet]⟩

/-- Right translation on `B` sends `χ ∘ det` to `χ(det h) · (χ ∘ det)`. -/
theorem leftUnipotentInvariantRep_detCharFun (χ : Fˣ →* ℂˣ) (h : GL (Fin 2) F) :
    leftUnipotentInvariantRep F h (detCharFun F χ) =
      ((χ (GeneralLinearGroup.det h) : ℂˣ) : ℂ) • detCharFun F χ := by
  apply Subtype.ext
  funext g
  show ((χ (GeneralLinearGroup.det (g * h)) : ℂˣ) : ℂ) =
    ((χ (GeneralLinearGroup.det h) : ℂˣ) : ℂ) * ((χ (GeneralLinearGroup.det g) : ℂˣ) : ℂ)
  rw [map_mul, map_mul, Units.val_mul, mul_comm]

/-- Every `χ ∘ det` is contained in `B`: it has an injective intertwining map into `B`. -/
theorem detCharacter_contained (χ : Fˣ →* ℂˣ) :
    ∃ f : (detCharacter χ).IntertwiningMap (leftUnipotentInvariantRep F),
      Function.Injective f := by
  refine ⟨⟨LinearMap.toSpanSingleton ℂ _ (detCharFun F χ), fun g => ?_⟩, fun a b hab => ?_⟩
  · refine LinearMap.ext_ring ?_
    simp [detCharacter, leftUnipotentInvariantRep_detCharFun]
  · have hab' : a • detCharFun F χ = b • detCharFun F χ := hab
    have := congrArg (fun f : leftUnipotentInvariant F => (f : GL (Fin 2) F → ℂ) 1) hab'
    simpa [detCharFun] using this

variable {F}

/-- An absolutely cuspidal `π` has no nonzero intertwining map into `B` (not only no injective
one): irreducibility turns ⸢nonzero⸣ into ⸢injective⸣. -/
theorem IsAbsolutelyCuspidal.intertwiningMap_eq_zero [ValuativeRel F] [TopologicalSpace F]
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {π : Representation ℂ (GL (Fin 2) F) V} (h : IsAbsolutelyCuspidal F π)
    (f : π.IntertwiningMap (leftUnipotentInvariantRep F)) : f = 0 := by
  have : π.IsIrreducible := h.1.2
  rcases Representation.IsIrreducible.injective_or_eq_zero f with hf | hf
  · exact absurd hf (h.2.2 f)
  · exact hf

/-- No `χ ∘ det` is absolutely cuspidal (it is contained in `B`). -/
theorem not_isAbsolutelyCuspidal_detCharacter [ValuativeRel F] [TopologicalSpace F]
    (χ : Fˣ →* ℂˣ) :
    ¬ IsAbsolutelyCuspidal F (detCharacter χ) := fun h => by
  obtain ⟨f, hf⟩ := detCharacter_contained F χ
  exact h.2.2 f hf

end IsNonarchimedeanLocalField.GLTwo

/-- Casselman's integrand `⟨π(g)u, ũ⟩⟨π(g⁻¹)v, ṽ⟩` is the `schurIntegrand` of
`Representation.formalDegree` (read at `g = Quotient.out q`). -/
theorem Representation.schurIntegrand_eq_casselman {G V : Type*} [Group G] [TopologicalSpace G]
    [ContinuousMul G] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) (u v : V)
    (w₁ w₂ : ρ.dual.smoothVectors) (q : G ⧸ Subgroup.center G) :
    ρ.schurIntegrand u v w₁ w₂ q =
      (w₁ : Module.Dual ℂ V) (ρ (Quotient.out q) u) *
        (w₂ : Module.Dual ℂ V) (ρ (Quotient.out q)⁻¹ v) :=
  rfl

/-- `d_π` depends only on the normalisation of `μ`: rescaling `μ` by `c > 0` rescales the formal
degree by `c⁻¹`. -/
theorem Representation.HasFormalDegree.smul_measure {G V : Type*} [Group G] [TopologicalSpace G]
    [ContinuousMul G] [MeasurableSpace G] [AddCommGroup V] [Module ℂ V]
    {π : Representation ℂ G V} {μ : Measure (G ⧸ Subgroup.center G)} {d : ℝ}
    (h : π.HasFormalDegree μ d) {c : ℝ≥0} (hc : 0 < c) :
    π.HasFormalDegree ((c : ℝ≥0∞) • μ) ((c : ℝ)⁻¹ * d) := by
  obtain ⟨⟨hadm, hirr, hint⟩, hd, hschur⟩ := h
  refine ⟨⟨hadm, hirr, fun u₁ u₂ ũ₁ ũ₂ =>
    (hint u₁ u₂ ũ₁ ũ₂).smul_measure ENNReal.coe_ne_top⟩, by positivity, fun u₁ u₂ ũ₁ ũ₂ => ?_⟩
  rw [integral_smul_measure, hschur, ENNReal.coe_toReal, Complex.real_smul]
  push_cast
  rw [mul_inv, inv_inv]
  ring

namespace FarguesFontaine.SupercuspidalSpectralAction

universe u

variable {Λ : Type u} [Field Λ] {S : Type u} [Group S] {Z : Subgroup S} [Finite Z] {B : Type*}
  [AddCommGroup B] {Gb : B → Type*} [∀ b, Group (Gb b)] {Irr : B → Type*} {V : ∀ b, Irr b → Type*}
  [∀ b π, AddCommGroup (V b π)] [∀ b π, Module Λ (V b π)]
  {rep : ∀ b π, Representation Λ (Gb b) (V b π)}

/-- `Act_W(π_b)` is `⊕_{π''} V_{π''} ⊗ π''`: `G_{b''}(E)` acts on the factor `π''` only. -/
theorem actW_eq_directSum (A : SupercuspidalSpectralAction Λ S Z B Gb Irr V rep) (W : FDRep Λ S)
    (b : B) (π : Irr b) (b'' : B) (i : ℤ) [DecidableEq (Irr b'')] :
    A.actW W b π b'' i = Representation.directSum (fun π'' =>
        (Representation.trivial Λ (Gb b'') (A.mult W b π b'' π'' i)).tprod (rep b'' π'')) ∧
      ∀ (g : Gb b'') (π'' : Irr b'') (m : A.mult W b π b'' π'' i) (v : V b'' π''),
        A.actW W b π b'' i g (DirectSum.lof Λ (Irr b'')
          (fun π'' => A.mult W b π b'' π'' i ⊗[Λ] V b'' π'') π'' (m ⊗ₜ v)) =
        DirectSum.lof Λ (Irr b'') (fun π'' => A.mult W b π b'' π'' i ⊗[Λ] V b'' π'') π''
          (m ⊗ₜ rep b'' π'' g v) := by
  refine ⟨rfl, fun g π'' m v => ?_⟩
  simp [actW, Representation.tprod_apply, DirectSum.lmap_lof]

/-- `Act_W(π_b)` vanishes off `b + b_χ` when `W|_Z` is `χ`-isotypic. -/
theorem subsingleton_actW (A : SupercuspidalSpectralAction Λ S Z B Gb Irr V rep)
    (W : FDRep Λ S) (χ : Z →* Λˣ) (hW : ∀ z : Z, W.ρ z = (χ z : Λ) • LinearMap.id) (b : B)
    (π : Irr b) (b'' : B) (i : ℤ) (hb : b'' ≠ b + A.kottwitz (Additive.ofMul χ)) :
    Subsingleton (⨁ π'' : Irr b'', A.mult W b π b'' π'' i ⊗[Λ] V b'' π'') ∧
      ∀ g, A.actW W b π b'' i g = 1 := by
  have hM : ∀ π'', Subsingleton (A.mult W b π b'' π'' i ⊗[Λ] V b'' π'') := fun π'' => by
    have := A.subsingleton_mult W χ hW b π b'' π'' i hb
    have h0 : ∀ z : A.mult W b π b'' π'' i ⊗[Λ] V b'' π'', z = 0 := fun z => by
      induction z using TensorProduct.induction_on with
      | zero => rfl
      | tmul m v => rw [Subsingleton.elim m 0, TensorProduct.zero_tmul]
      | add x y hx hy => rw [hx, hy, add_zero]
    exact ⟨fun x y => (h0 x).trans (h0 y).symm⟩
  have : Subsingleton (⨁ π'' : Irr b'', A.mult W b π b'' π'' i ⊗[Λ] V b'' π'') :=
    inferInstanceAs (Subsingleton (Π₀ π'', A.mult W b π b'' π'' i ⊗[Λ] V b'' π''))
  exact ⟨inferInstance, fun g => LinearMap.ext fun x => Subsingleton.elim _ _⟩

/-- The unit law excludes the zero assignment: `π_b` occurs in `Act_1(π_b)` in degree `0`. -/
theorem not_subsingleton_mult_tensorUnit (A : SupercuspidalSpectralAction Λ S Z B Gb Irr V rep)
    (b : B) (π : Irr b) : ¬ Subsingleton (A.mult (𝟙_ (FDRep Λ S)) b π b π 0) := fun h => by
  obtain ⟨e⟩ := A.unit_self b π
  have : Subsingleton Λ := e.symm.toEquiv.subsingleton
  exact not_subsingleton Λ this

/-- Additivity excludes the identity action: a zero `W` has zero multiplicity spaces, so
`Act_0(π_b) = 0`. -/
theorem subsingleton_mult_of_isZero (A : SupercuspidalSpectralAction Λ S Z B Gb Irr V rep)
    {W : FDRep Λ S} (hW : Limits.IsZero W) (b : B) (π : Irr b) (b'' : B) (π'' : Irr b'')
    (i : ℤ) : Subsingleton (A.mult W b π b'' π'' i) := by
  obtain ⟨e₁⟩ := A.mult_iso (hW.iso ((Limits.biprod_isZero_iff W W).mpr ⟨hW, hW⟩)) b π b'' π'' i
  obtain ⟨e₂⟩ := A.biprod_mult W W b π b'' π'' i
  have := A.finite_mult W b π b'' π'' i
  have h := (e₁.trans e₂).finrank_eq
  rw [Module.finrank_prod] at h
  have h0 : Module.finrank Λ (A.mult W b π b'' π'' i) = 0 := by omega
  exact Module.finrank_zero_iff.mp h0

abbrev S2 := Multiplicative (ZMod 2)

/-- The generator `s` of `μ₂ = ℤ/2`. -/
abbrev gen : S2 := Multiplicative.ofAdd 1

/-- The characters of `μ₂ = ℤ/2`: `signChar c g = (-1)^{c g}`. -/
def signChar (c : ZMod 2) : Multiplicative (ZMod 2) →* ℚˣ where
  toFun g := if c * g.toAdd = 0 then 1 else -1
  map_one' := by simp
  map_mul' g h := by
    induction g using Multiplicative.rec with | ofAdd g => ?_
    induction h using Multiplicative.rec with | ofAdd h => ?_
    fin_cases c <;> fin_cases g <;> fin_cases h <;> simp <;> rfl

/-- The one-dimensional representation of `μ₂` on `ℚ` with character `signChar c`. -/
def signRep (c : ZMod 2) : Representation ℚ (Multiplicative (ZMod 2)) ℚ where
  toFun g := ((signChar c g : ℚˣ) : ℚ) • LinearMap.id
  map_one' := by simp; rfl
  map_mul' g h := by ext; simp [mul_comm]

/-- A morphism of `FDRep` intertwines the actions (on the underlying linear maps). -/
theorem _root_.FDRep.hom_comp_ρ {k G : Type u} [Field k] [Group G] {X Y : FDRep k G}
    (f : X ⟶ Y) (g : G) : f.hom.hom.hom ∘ₗ X.ρ g = Y.ρ g ∘ₗ f.hom.hom.hom :=
  congrArg (fun φ => φ.hom.hom) (f.comm g)

/-- A retract `P → Q → P` of representations contributes `χ_P` to the trace on `Q`. -/
theorem _root_.FDRep.trace_comp_retract {k G : Type u} [Field k] [Group G] {P Q : FDRep k G}
    (i : P ⟶ Q) (p : Q ⟶ P) (h : i ≫ p = 𝟙 P) (g : G) :
    LinearMap.trace k Q (Q.ρ g ∘ₗ i.hom.hom.hom ∘ₗ p.hom.hom.hom) = P.character g := by
  have hp : p.hom.hom.hom ∘ₗ i.hom.hom.hom = LinearMap.id := congrArg (fun φ => φ.hom.hom.hom) h
  rw [← LinearMap.comp_assoc, LinearMap.trace_comp_comm', ← LinearMap.comp_assoc,
    FDRep.hom_comp_ρ, LinearMap.comp_assoc, hp, LinearMap.comp_id]
  rfl

/-- Characters are additive on biproducts: `χ_{X ⊞ Y} = χ_X + χ_Y`. -/
theorem _root_.FDRep.char_biprod {k G : Type u} [Field k] [Group G] (X Y : FDRep k G) (g : G) :
    (X ⊞ Y).character g = X.character g + Y.character g := by
  have htot : (Limits.biprod.fst ≫ Limits.biprod.inl + Limits.biprod.snd ≫ Limits.biprod.inr :
      X ⊞ Y ⟶ X ⊞ Y).hom.hom.hom = LinearMap.id := by rw [Limits.biprod.total]; rfl
  have e : (X ⊞ Y).character g = LinearMap.trace k _ ((X ⊞ Y).ρ g ∘ₗ
      (Limits.biprod.fst ≫ Limits.biprod.inl + Limits.biprod.snd ≫ Limits.biprod.inr :
        X ⊞ Y ⟶ X ⊞ Y).hom.hom.hom) := by
    rw [htot, LinearMap.comp_id]; rfl
  rw [e, ← FDRep.trace_comp_retract _ _ Limits.biprod.inl_fst g,
    ← FDRep.trace_comp_retract _ _ Limits.biprod.inr_snd g, ← map_add, ← LinearMap.comp_add]
  rfl

/-- A sum over `μ₂` has two terms. -/
theorem sum_mu2 {M : Type*} [AddCommMonoid M] (f : Multiplicative (ZMod 2) → M) :
    ∑ g, f g = f 1 + f gen := by
  rw [← (Multiplicative.ofAdd (α := ZMod 2)).sum_comp]
  exact Fin.sum_univ_two _

/-- `dim (X ⊗ χ_c)^{μ₂} = (χ_X(1) + χ_c(s) χ_X(s)) / 2`. -/
theorem finrank_invariants_tprod_signRep (X : FDRep ℚ (Multiplicative (ZMod 2))) (c : ZMod 2) :
    (Module.finrank ℚ (Representation.tprod X.ρ (signRep c)).invariants : ℚ) =
      (X.character 1 + ((signChar c gen : ℚˣ) : ℚ) * X.character gen) / 2 := by
  rw [← Representation.card_inv_mul_sum_char_eq_finrank, Representation.char_tensor, sum_mu2]
  simp only [Pi.mul_apply, Representation.character, signRep, MonoidHom.coe_mk, OneHom.coe_mk,
    map_smul, LinearMap.trace_id, map_one]
  simp [FDRep.character]
  ring

/-- The character of the unit representation of `μ₂` is `1`. -/
theorem char_tensorUnit (g : Multiplicative (ZMod 2)) :
    (𝟙_ (FDRep ℚ (Multiplicative (ZMod 2)))).character g = 1 := by
  have h : (𝟙_ (FDRep ℚ (Multiplicative (ZMod 2)))).ρ g = LinearMap.id := rfl
  rw [FDRep.character, h, LinearMap.trace_id]
  exact_mod_cast Module.finrank_self ℚ

/-- `signChar c s = 1` for `c = 0`, `-1` for `c = 1`. -/
theorem signChar_gen (c : ZMod 2) : ((signChar c gen : ℚˣ) : ℚ) = if c = 0 then 1 else -1 := by
  fin_cases c <;> simp [signChar] <;> rfl

/-- A direct sum whose summands are zero off `i₀` is its `i₀`-summand. -/
theorem _root_.DirectSum.nonempty_linearEquiv_of_subsingleton {R ι : Type*} [Semiring R]
    [DecidableEq ι]
    {N : ι → Type*} [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)] (i₀ : ι)
    (h : ∀ i, i ≠ i₀ → Subsingleton (N i)) : Nonempty ((⨁ i, N i) ≃ₗ[R] N i₀) :=
  ⟨{ DirectSum.component R ι N i₀ with
     invFun := DirectSum.lof R ι N i₀
     left_inv := fun x => by
       refine DFinsupp.ext fun i => ?_
       by_cases hi : i = i₀
       · subst hi
         simp only [DirectSum.lof_eq_of, DirectSum.component]
         rw [DirectSum.of_eq_same]
         rfl
       · have := h i hi
         exact Subsingleton.elim _ _
     right_inv := fun y => DirectSum.component.lof_self R i₀ y }⟩

/-- A character of `μ₂` takes the values `±1` on the generator. -/
theorem pm_one (χ : (⊤ : Subgroup (Multiplicative (ZMod 2))) →* ℚˣ) :
    χ ⟨gen, trivial⟩ = 1 ∨ χ ⟨gen, trivial⟩ = -1 := by
  have h : χ ⟨gen, trivial⟩ * χ ⟨gen, trivial⟩ = 1 := by
    rw [← map_mul, ← map_one χ]; congr 1
  have h' : ((χ ⟨gen, trivial⟩ : ℚˣ) : ℚ) * (χ ⟨gen, trivial⟩ : ℚ) = 1 := by
    rw [← Units.val_mul, h, Units.val_one]
  rcases mul_self_eq_one_iff.mp h' with h1 | h1
  · exact Or.inl (Units.ext h1)
  · exact Or.inr (Units.ext h1)

/-- `-1 ≠ 1` in `ℚ^×`. -/
theorem neg_one_ne_one_units : (-1 : ℚˣ) ≠ 1 := by
  intro h; have := congrArg Units.val h; norm_num at this

/-- `signChar 1` is not trivial on the generator. -/
theorem signChar_one_gen_ne : signChar 1 gen ≠ 1 := by
  intro h
  have := congrArg Units.val h
  rw [signChar_gen] at this
  norm_num at this

/-- `X*(μ₂) ≅ ℤ/2`: the trivial character to `0`, the sign character to `1`. -/
def kottwitzMu2 : Additive ((⊤ : Subgroup S2) →* ℚˣ) ≃+ ZMod 2 where
  toFun χ := if χ.toMul ⟨gen, trivial⟩ = 1 then 0 else 1
  invFun c := Additive.ofMul ((signChar c).comp (⊤ : Subgroup S2).subtype)
  left_inv χ := by
    show Additive.ofMul _ = Additive.ofMul χ.toMul
    congr 1
    ext ⟨g, hg⟩
    induction g using Multiplicative.rec with | ofAdd a => ?_
    fin_cases a
    · exact congrArg Units.val ((map_one _).trans (map_one χ.toMul).symm)
    · show ((signChar _ gen : ℚˣ) : ℚ) = (χ.toMul ⟨gen, trivial⟩ : ℚ)
      rcases pm_one χ.toMul with h | h <;> simp [h, signChar_gen]
  right_inv c := by
    fin_cases c
    · show (if signChar 0 gen = 1 then (0 : ZMod 2) else 1) = 0
      rw [if_pos (Units.ext (by rw [signChar_gen]; rfl))]
    · show (if signChar 1 gen = 1 then (0 : ZMod 2) else 1) = 1
      rw [if_neg signChar_one_gen_ne]
  map_add' χ ψ := by
    rcases pm_one χ.toMul with h | h <;> rcases pm_one ψ.toMul with h' | h' <;>
      simp [toMul_add, h, h']
    rfl

/-- The multiplicity space `Hom_{μ₂}(χ_c, W) = (W ⊗ χ_c)^{μ₂}` in degree `0`, and `0` in
every other degree. -/
def modelMult (W : FDRep ℚ S2) (c : ZMod 2) (i : ℤ) : ModuleCat.{0} ℚ :=
  if i = 0 then ModuleCat.of ℚ (Representation.tprod W.ρ (signRep c)).invariants
  else ModuleCat.of ℚ PUnit

/-- `modelMult` in degree `0`. -/
theorem modelMult_zero (W : FDRep ℚ S2) (c : ZMod 2) :
    modelMult W c 0 = ModuleCat.of ℚ (Representation.tprod W.ρ (signRep c)).invariants :=
  if_pos rfl

/-- `modelMult` vanishes off degree `0`. -/
theorem subsingleton_modelMult (W : FDRep ℚ S2) (c : ZMod 2) {i : ℤ} (hi : i ≠ 0) :
    Subsingleton (modelMult W c i) := by
  rw [modelMult, if_neg hi]; exact (inferInstance : Subsingleton PUnit)

/-- `modelMult` is finite-dimensional. -/
instance finite_modelMult (W : FDRep ℚ S2) (c : ZMod 2) (i : ℤ) :
    Module.Finite ℚ (modelMult W c i) := by
  by_cases hi : i = 0
  · subst hi
    rw [modelMult_zero]
    exact (inferInstance : Module.Finite ℚ (Representation.tprod W.ρ (signRep c)).invariants)
  · rw [modelMult, if_neg hi]; exact (inferInstance : Module.Finite ℚ PUnit)

/-- `dim modelMult W c 0 = (χ_W(1) ± χ_W(s)) / 2`. -/
theorem finrank_modelMult_zero (W : FDRep ℚ S2) (c : ZMod 2) :
    (Module.finrank ℚ (modelMult W c 0) : ℚ) =
      (W.character 1 + (if c = 0 then 1 else -1) * W.character gen) / 2 := by
  rw [modelMult_zero, ← signChar_gen]
  exact finrank_invariants_tprod_signRep W c

/-- `ℤ/2 = {0, 1}`. -/
theorem zmod2_cases (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- `1 + 1 = 0` in `ℤ/2`. -/
theorem zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := rfl

/-- A sum over `Σ b : ℤ/2, Unit` has two terms. -/
theorem sum_sigma_unit (f : ZMod 2 → ℚ) : ∑ p : (Σ _ : ZMod 2, Unit), f p.1 = f 0 + f 1 := by
  rw [Fintype.sum_sigma]
  simp only [Finset.univ_unique, Finset.sum_singleton]
  exact Fin.sum_univ_two f

/-- Finite-dimensional `ℚ`-spaces of equal dimension are isomorphic. -/
theorem nonempty_linearEquiv_of_finrank {M N : Type} [AddCommGroup M] [Module ℚ M]
    [AddCommGroup N] [Module ℚ N] [Module.Finite ℚ M] [Module.Finite ℚ N]
    (h : (Module.finrank ℚ M : ℚ) = Module.finrank ℚ N) : Nonempty (M ≃ₗ[ℚ] N) :=
  ⟨LinearEquiv.ofFinrankEq M N (by exact_mod_cast h)⟩

/-- The monoidality law for `modelMult`: `(W ⊗ W')_{χ} ≅ ⊕_{χ'χ'' = χ} W'_{χ'} ⊗ W_{χ''}`. -/
theorem modelMult_tensor (W W' : FDRep ℚ S2) (b b'' : ZMod 2) (i : ℤ) :
    Nonempty (modelMult (W ⊗ W') (b'' - b) i ≃ₗ[ℚ] ⨁ p : (Σ _ : ZMod 2, Unit), ⨁ j : ℤ,
      modelMult W' (p.1 - b) j ⊗[ℚ] modelMult W (b'' - p.1) (i - j)) := by
  by_cases hi : i = 0
  · subst hi
    have e1 : ∀ p : (Σ _ : ZMod 2, Unit), Nonempty ((⨁ j : ℤ,
        modelMult W' (p.1 - b) j ⊗[ℚ] modelMult W (b'' - p.1) (0 - j)) ≃ₗ[ℚ]
        modelMult W' (p.1 - b) 0 ⊗[ℚ] modelMult W (b'' - p.1) 0) := fun p =>
      DirectSum.nonempty_linearEquiv_of_subsingleton 0 fun j hj => by
        have := subsingleton_modelMult W' (p.1 - b) hj; infer_instance
    let e2 := (DFinsupp.mapRange.linearEquiv fun p => (e1 p).some).trans
      (DirectSum.linearEquivFunOnFintype ℚ _ fun p : (Σ _ : ZMod 2, Unit) =>
        modelMult W' (p.1 - b) 0 ⊗[ℚ] modelMult W (b'' - p.1) 0)
    obtain ⟨e3⟩ : Nonempty (modelMult (W ⊗ W') (b'' - b) 0 ≃ₗ[ℚ] ∀ p : (Σ _ : ZMod 2, Unit),
        modelMult W' (p.1 - b) 0 ⊗[ℚ] modelMult W (b'' - p.1) 0) := by
      refine nonempty_linearEquiv_of_finrank ?_
      rw [Module.finrank_pi_fintype]
      simp only [Module.finrank_tensorProduct, Nat.cast_sum, Nat.cast_mul,
        finrank_modelMult_zero, FDRep.char_tensor, Pi.mul_apply]
      rw [sum_sigma_unit (fun b' => ((W'.character 1 + (if b' - b = 0 then 1 else -1) *
        W'.character gen) / 2) * ((W.character 1 + (if b'' - b' = 0 then 1 else -1) *
        W.character gen) / 2))]
      clear e1 e2
      rcases zmod2_cases b with rfl | rfl <;> rcases zmod2_cases b'' with rfl | rfl <;>
        simp <;> ring
    exact ⟨e3.trans e2.symm⟩
  · have := subsingleton_modelMult (W ⊗ W') (b'' - b) hi
    have hT : ∀ (p : Σ _ : ZMod 2, Unit) (j : ℤ),
        Subsingleton (modelMult W' (p.1 - b) j ⊗[ℚ] modelMult W (b'' - p.1) (i - j)) :=
      fun p j => by
        by_cases hj : j = 0
        · have := subsingleton_modelMult W (b'' - p.1) (i := i - j) (by omega); infer_instance
        · have := subsingleton_modelMult W' (p.1 - b) hj; infer_instance
    have : ∀ p : (Σ _ : ZMod 2, Unit), Subsingleton (⨁ j : ℤ,
        modelMult W' (p.1 - b) j ⊗[ℚ] modelMult W (b'' - p.1) (i - j)) := fun p => by
      have := hT p; exact inferInstanceAs (Subsingleton (Π₀ j, _))
    have : Subsingleton (⨁ p : (Σ _ : ZMod 2, Unit), ⨁ j : ℤ,
        modelMult W' (p.1 - b) j ⊗[ℚ] modelMult W (b'' - p.1) (i - j)) :=
      inferInstanceAs (Subsingleton (Π₀ p, _))
    exact ⟨LinearEquiv.ofSubsingleton _ _⟩

/-- A finite-dimensional space of dimension `0` is zero. -/
theorem subsingleton_of_finrank {M : Type} [AddCommGroup M] [Module ℚ M] [Module.Finite ℚ M]
    (h : (Module.finrank ℚ M : ℚ) = 0) : Subsingleton M :=
  Module.finrank_zero_iff.mp (by exact_mod_cast h)

/-- The `PGL₂` shape of `Act_W`: `S_φ = Z(Ĝ)^Γ = μ₂` (`Ĝ = SL₂`), `B(G)_basic = ℤ/2` with `χ ↦ b_χ`
the isomorphism `X*(μ₂) ≅ ℤ/2`, one supercuspidal `π_b` at each `b` (`π` and its
Jacquet–Langlands transfer), realised as `ℚ^×` acting on `ℚ` by scalars, and `Act_W(π_b)` the
`χ`-isotypic part of `W` placed at `b + b_χ`, in degree `0`. -/
def pgl2Action : SupercuspidalSpectralAction ℚ S2 ⊤ (ZMod 2) (fun _ => ℚˣ) (fun _ => Unit)
    (fun _ _ => ℚ) (fun _ _ => Representation.ofDistribMulAction ℚ ℚˣ ℚ) where
  kottwitz := kottwitzMu2
  mult W b _ b'' _ i := modelMult W (b'' - b) i
  finite_mult W b _ b'' _ i := finite_modelMult W (b'' - b) i
  bounded_mult W b _ b'' _ := (Set.finite_singleton (0 : ℤ)).subset fun i hi => by
    by_contra hne
    have := subsingleton_modelMult W (b'' - b) hne
    exact not_nontrivial_iff_subsingleton.mpr this hi
  subsingleton_mult W χ hW b _ b'' _ i hb := by
    by_cases hi : i = 0
    · subst hi
      have hchar : W.character gen = (χ ⟨gen, trivial⟩ : ℚ) * W.character 1 := by
        rw [FDRep.char_one, FDRep.character]
        erw [hW ⟨gen, trivial⟩]
        rw [map_smul, LinearMap.trace_id, smul_eq_mul]
      refine subsingleton_of_finrank ?_
      rw [finrank_modelMult_zero, hchar]
      have hk : kottwitzMu2 (Additive.ofMul χ) = if χ ⟨gen, trivial⟩ = 1 then 0 else 1 := rfl
      rw [hk] at hb
      rcases pm_one χ with h | h <;> rcases zmod2_cases b with rfl | rfl <;>
        rcases zmod2_cases b'' with rfl | rfl <;> simp [h, zmod2_one_add_one] at hb ⊢
    · exact subsingleton_modelMult W (b'' - b) hi
  unit_self b _ := by
    refine nonempty_linearEquiv_of_finrank ?_
    rw [sub_self, finrank_modelMult_zero, char_tensorUnit, char_tensorUnit, Module.finrank_self]
    norm_num
  unit_other b π b'' π'' i h := by
    by_cases hi : i = 0
    · subst hi
      have hb : b'' - b ≠ 0 := by
        rw [sub_ne_zero]
        rintro rfl
        rcases h with h | h
        · exact h (by rw [Subsingleton.elim π'' π])
        · exact h rfl
      refine subsingleton_of_finrank ?_
      rw [finrank_modelMult_zero, char_tensorUnit, char_tensorUnit, if_neg hb]
      norm_num
    · exact subsingleton_modelMult _ (b'' - b) hi
  tensor_mult W W' b _ b'' _ i := modelMult_tensor W W' b b'' i
  biprod_mult W W' b _ b'' _ i := by
    by_cases hi : i = 0
    · subst hi
      refine nonempty_linearEquiv_of_finrank ?_
      rw [Module.finrank_prod, Nat.cast_add, finrank_modelMult_zero, finrank_modelMult_zero,
        finrank_modelMult_zero, FDRep.char_biprod, FDRep.char_biprod]
      ring
    · have := subsingleton_modelMult (W ⊞ W') (b'' - b) hi
      have := subsingleton_modelMult W (b'' - b) hi
      have := subsingleton_modelMult W' (b'' - b) hi
      exact ⟨LinearEquiv.ofSubsingleton _ _⟩
  mult_iso {W W'} e b _ b'' _ i := by
    by_cases hi : i = 0
    · subst hi
      refine nonempty_linearEquiv_of_finrank ?_
      rw [finrank_modelMult_zero, finrank_modelMult_zero, FDRep.char_iso e]
    · have := subsingleton_modelMult W (b'' - b) hi
      have := subsingleton_modelMult W' (b'' - b) hi
      exact ⟨LinearEquiv.ofSubsingleton _ _⟩

/-- In the model, `b_χ` of the sign character of `μ₂` is `1`: the Kottwitz map is not zero. -/
theorem pgl2Action_kottwitz_sign :
    pgl2Action.kottwitz (Additive.ofMul ((signChar 1).comp (⊤ : Subgroup S2).subtype)) = 1 := by
  show (if signChar 1 gen = 1 then (0 : ZMod 2) else 1) = 1
  rw [if_neg signChar_one_gen_ne]

/-- In the model, `Act_sign(π_0)` is `π_1` with multiplicity one, and `π_0` does not occur. -/
theorem pgl2Action_mult_sign :
    Module.finrank ℚ (pgl2Action.mult (FDRep.of (signRep 1)) 0 () 1 () 0) = 1 ∧
      Module.finrank ℚ (pgl2Action.mult (FDRep.of (signRep 1)) 0 () 0 () 0) = 0 := by
  have h1 : (FDRep.of (signRep 1)).character 1 = 1 := by
    rw [FDRep.char_one]; exact_mod_cast Module.finrank_self ℚ
  have hg : (FDRep.of (signRep 1)).character gen = -1 := by
    show LinearMap.trace ℚ ℚ (signRep 1 gen) = -1
    simp [signRep, signChar_gen]
  constructor <;> refine Nat.cast_injective (R := ℚ) ?_
  · show (Module.finrank ℚ (modelMult _ (1 - 0) 0) : ℚ) = _
    rw [finrank_modelMult_zero, h1, hg]; norm_num
  · show (Module.finrank ℚ (modelMult _ (0 - 0) 0) : ℚ) = _
    rw [finrank_modelMult_zero, h1, hg]; norm_num

/-- In the model, `2 ∈ ℚ^×` acts on `m ⊗ 1 ∈ Act_W(π_0)` at `0`, degree `0`, as `m ⊗ 2`. -/
theorem pgl2Action_actW (W : FDRep ℚ S2) (m : pgl2Action.mult W 0 () 0 () 0) :
    pgl2Action.actW W 0 () 0 0 (Units.mk0 (2 : ℚ) two_ne_zero)
        (DirectSum.lof ℚ Unit (fun π'' => pgl2Action.mult W 0 () 0 π'' 0 ⊗[ℚ] ℚ) ()
          (m ⊗ₜ (1 : ℚ))) =
      DirectSum.lof ℚ Unit (fun π'' => pgl2Action.mult W 0 () 0 π'' 0 ⊗[ℚ] ℚ) ()
        (m ⊗ₜ (2 : ℚ)) := by
  have h := (actW_eq_directSum pgl2Action W 0 () 0 0).2 (Units.mk0 (2 : ℚ) two_ne_zero) ()
    m (1 : ℚ)
  simp only [Representation.ofDistribMulAction_apply_apply, Units.smul_def, Units.val_mk0,
    smul_eq_mul, mul_one] at h
  exact h

end FarguesFontaine.SupercuspidalSpectralAction
