/-
Tests for the weight parts of the crystal lattice of the negative part.
-/
import Canon.Published3.QuantumCrystal.LatticePart
import Canon.Lemmas.Crystal.Global.FormLattice
import Canon.Lemmas.Crystal.Loop.NegativeBasis
import Canon.Lemmas.Crystal.Loop.Output
import Canon.Lemmas.Crystal.Loop.PurePower

/-!
# Tests for the parts `L(∞)_ν`

`L(∞)_ν` is spanned over `A₀` by the monomials `f̃_{i₁} ⋯ f̃_{iᵣ} 1` of weight `ν`, and `L(∞)` is
the direct sum of these parts.  The parts of weight `0` and `n α_i` are computed.
-/

namespace Published3.QuantumCrystalLatticePartSanity

open _root_.QuantumGroup QuantumCrystal

open LusztigAlgebraB hiding latticePart

variable {I : Type*} (C : CartanDatum I)

/-- The monomial `f̃_{i₁} ⋯ f̃_{iᵣ} 1` lies in the part of weight `α_{i₁} + ⋯ + α_{iᵣ}`. -/
theorem monomial_mem (w : List I) :
    (w.map (kashiwaraF C)).prod 1 ∈ latticePart C (LusztigFree.weight w) :=
  ⟨mono_mem_crystalLattice C w, mono_mem_weightSpace C w⟩

/-- `L(∞)_ν` is the `A₀`-span of the monomials `f̃_{i₁} ⋯ f̃_{iᵣ} 1` of weight `ν`. -/
theorem latticePart_eq_span (ν : I →₀ ℕ) :
    latticePart C ν = Submodule.span Crystal.regularAtZero
      {x | ∃ w : List I, LusztigFree.weight w = ν ∧ x = (w.map (kashiwaraF C)).prod 1} := by
  refine le_antisymm (fun x hx => ?_) (Submodule.span_le.mpr ?_)
  · refine Submodule.span_mono ?_
      ((IntegrableModule.RootForm.loopOutput C).mem_latticePart_of_mem hx.1 hx.2)
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨w, hw, rfl⟩
  · rintro _ ⟨w, rfl, rfl⟩
    exact monomial_mem C w

/-- `L(∞)` is the sum of its parts `L(∞)_ν`. -/
theorem iSup_latticePart : ⨆ ν, latticePart C ν = crystalLattice C :=
  (crystalLattice_eq_iSup_inf_weightSpace C).symm

/-- The sum of the parts `L(∞)_ν` is direct. -/
theorem iSupIndep_latticePart : iSupIndep (latticePart C) := fun ν => by
  refine Submodule.disjoint_def.mpr fun x hx hx' => ?_
  have hle : ⨆ (μ) (_ : μ ≠ ν), latticePart C μ ≤
      (⨆ (μ) (_ : μ ≠ ν), LusztigAlgebraB.weightSpace C μ).restrictScalars
        Crystal.regularAtZero :=
    iSup₂_le fun μ hμ y hy => Submodule.mem_iSup_of_mem μ (Submodule.mem_iSup_of_mem hμ hy.2)
  exact Submodule.disjoint_def.mp (iSupIndep_weightSpace C ν) x hx.2 (hle hx')

/-- `f̃_i` maps `L(∞)_ν` into `L(∞)_(ν + α_i)`. -/
theorem kashiwaraF_mem (i : I) (ν : I →₀ ℕ) (x : LusztigAlgebraB C) (hx : x ∈ latticePart C ν) :
    kashiwaraF C i x ∈ latticePart C (ν + Finsupp.single i 1) :=
  ⟨kashiwaraF_mem_crystalLattice C i hx.1, kashiwaraF_mem_weightSpace C i hx.2⟩

/-- `ẽ_i` maps `L(∞)_(ν + α_i)` into `L(∞)_ν`. -/
theorem kashiwaraE_mem (i : I) (ν : I →₀ ℕ) (x : LusztigAlgebraB C)
    (hx : x ∈ latticePart C (ν + Finsupp.single i 1)) : kashiwaraE C i x ∈ latticePart C ν :=
  ⟨(IntegrableModule.RootForm.loopOutput C).kashiwaraE_mem_crystalLattice i hx.1,
    kashiwaraE_mem_weightSpace C i hx.2⟩

/-- `L(∞)_0` is the `A₀`-line through `1`. -/
theorem latticePart_zero :
    latticePart C 0 = Submodule.span Crystal.regularAtZero {(1 : LusztigAlgebraB C)} := by
  rw [latticePart_eq_span]
  congr 1
  ext x
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [IntegrableModule.eq_nil_of_weight_eq_zero hw]
    simp
  · rintro rfl
    exact ⟨[], LusztigFree.weight_nil, by simp⟩

/-- The part of weight `n α_i` is the `A₀`-line through the divided power `θ_i^(n)`. -/
theorem latticePart_single (i : I) (n : ℕ) :
    latticePart C (Finsupp.single i n) = Submodule.span Crystal.regularAtZero
      {dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (theta C i) n} := by
  rw [latticePart_eq_span, ← kashiwaraF_monomial_replicate]
  congr 1
  ext x
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [LusztigFree.eq_replicate_of_weight_eq_single hw]
    rfl
  · rintro rfl
    exact ⟨List.replicate n i, LusztigFree.weight_replicate i n, rfl⟩

/-- The square `θ_i²` does not lie in the part of weight `2 α_i`, although it has this weight:
it is `(q_i + q_i⁻¹) θ_i^(2)`, which has a pole at `q = 0`. -/
theorem theta_sq_not_mem (i : I) : theta C i ^ 2 ∉ latticePart C (Finsupp.single i 2) := fun h =>
  theta_sq_not_mem_monomialSpan C i h.1

/-- The generator `θ_i` lies in `L(∞)` but not in the part of weight `0`. -/
theorem theta_not_mem_zero (i : I) :
    theta C i ∈ crystalLattice C ∧ theta C i ∉ latticePart C 0 := by
  have h1 : theta C i ∈ latticePart C (Finsupp.single i 1) := by
    rw [latticePart_single, dividedPower_one]
    exact Submodule.mem_span_singleton_self _
  refine ⟨h1.1, fun h0 => theta_ne_zero C i ?_⟩
  exact Submodule.disjoint_def.mp ((iSupIndep_latticePart C).pairwiseDisjoint
    (show (0 : I →₀ ℕ) ≠ Finsupp.single i 1 by simp [eq_comm])) _ h0 h1

end Published3.QuantumCrystalLatticePartSanity
