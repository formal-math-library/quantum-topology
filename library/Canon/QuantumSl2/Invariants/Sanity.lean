/-
Tests for the invariants of quantum `sl₂` in the tensor powers of the fundamental module.
-/
import Canon.QuantumSl2.Invariants
import Canon.Lemmas.QuantumSl2.FourthRootModule
import Canon.Lemmas.QuantumSl2.TensorFour

namespace QuantumSl2

namespace InvariantsSanity

open CategoryTheory MonoidalCategory

universe u

variable {k : Type u} [Field k] {q : kˣ}

/-- A vector is invariant exactly when `E` and `F` kill it and `K` fixes it. -/
theorem mem_invariants_iff (X : WeightModuleB q) (v : X.ι → k) :
    v ∈ X.invariants ↔ X.E.mulVec v = 0 ∧ X.F.mulVec v = 0 ∧ X.K.mulVec v = v :=
  WeightModuleB.mem_ker_inf_iff X v

/-- `K⁻¹` fixes the invariant vectors too, so every generator acts on them through the counit. -/
theorem Kinv_mulVec_of_mem (X : WeightModuleB q) {v : X.ι → k} (hv : v ∈ X.invariants) :
    X.Kinv.mulVec v = v := by
  have h := ((mem_invariants_iff X v).mp hv).2.2
  calc X.Kinv.mulVec v = X.Kinv.mulVec (X.K.mulVec v) := by rw [h]
    _ = v := by rw [Matrix.mulVec_mulVec, WeightModuleB.Kinv_mul_K, Matrix.one_mulVec]

/-- A morphism of weight modules sends invariant vectors to invariant vectors. -/
theorem mulVec_mem_invariants {X Y : WeightModuleB q} (f : X ⟶ Y) {v : X.ι → k}
    (hv : v ∈ X.invariants) : f.1.mulVec v ∈ Y.invariants := by
  obtain ⟨hE, hF, hK⟩ := (mem_invariants_iff X v).mp hv
  refine (mem_invariants_iff Y _).mpr ⟨?_, ?_, ?_⟩
  · rw [Matrix.mulVec_mulVec, ← WeightModuleB.hom_mul_E, ← Matrix.mulVec_mulVec, hE,
      Matrix.mulVec_zero]
  · rw [Matrix.mulVec_mulVec, ← WeightModuleB.hom_mul_F, ← Matrix.mulVec_mulVec, hF,
      Matrix.mulVec_zero]
  · rw [Matrix.mulVec_mulVec, ← WeightModuleB.hom_mul_K, ← Matrix.mulVec_mulVec, hK]

/-- The morphisms from the unit module to `X` are the invariant vectors supported on the basis
vectors of weight `0`. -/
theorem exists_hom_iff (X : WeightModuleB q) (v : X.ι → k) :
    (∃ f : 𝟙_ (WeightModuleB q) ⟶ X, ∀ i, f.1 i () = v i) ↔
      v ∈ X.invariants ∧ ∀ i, v i ≠ 0 → X.wt i = 0 := by
  constructor
  · rintro ⟨f, hf⟩
    have hwt : ∀ i, v i ≠ 0 → X.wt i = 0 := fun i hi =>
      WeightModuleB.hom_wt f (i := i) (j := ()) (by rwa [hf])
    have hE : X.E * f.1 = 0 := (WeightModuleB.hom_mul_E f).symm.trans (Matrix.mul_zero _)
    have hF : X.F * f.1 = 0 := (WeightModuleB.hom_mul_F f).symm.trans (Matrix.mul_zero _)
    refine ⟨(mem_invariants_iff X v).mpr ⟨funext fun i => ?_, funext fun i => ?_,
      funext fun i => ?_⟩, hwt⟩
    · have h := congrFun (congrFun hE i) ()
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, hf] using h
    · have h := congrFun (congrFun hF i) ()
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, hf] using h
    · rw [WeightModuleB.K, Matrix.mulVec_diagonal]
      by_cases hi : v i = 0
      · rw [hi, mul_zero]
      · rw [hwt i hi, zpow_zero, Units.val_one, one_mul]
  · rintro ⟨hv, hwt⟩
    obtain ⟨hE, hF, -⟩ := (mem_invariants_iff X v).mp hv
    refine ⟨⟨Matrix.of fun i _ => v i, ?_, ?_, fun i _ hi => hwt i hi⟩, fun i => rfl⟩
    · refine (Matrix.mul_zero _).trans (Matrix.ext fun i u => ?_)
      have h := congrFun hE i
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using h.symm
    · refine (Matrix.mul_zero _).trans (Matrix.ext fun i u => ?_)
      have h := congrFun hF i
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using h.symm

/-- When `q` is not a root of unity, the invariant vectors of `X` are exactly the morphisms from
the unit module to `X`. -/
theorem mem_invariants_iff_exists_hom (hq : ∀ n : ℤ, q ^ n = 1 → n = 0) (X : WeightModuleB q)
    (v : X.ι → k) :
    v ∈ X.invariants ↔ ∃ f : 𝟙_ (WeightModuleB q) ⟶ X, ∀ i, f.1 i () = v i := by
  rw [exists_hom_iff]
  refine ⟨fun hv => ⟨hv, fun i hi => hq _ ?_⟩, fun h => h.1⟩
  have h := congrFun ((mem_invariants_iff X v).mp hv).2.2 i
  rw [WeightModuleB.K, Matrix.mulVec_diagonal] at h
  exact Units.ext (mul_right_cancel₀ hi (h.trans (one_mul _).symm))

/-- When `q` is not a root of unity, `Inv(n)` is the space of morphisms from the unit module to
`V^{⊗2n}`. -/
theorem mem_invSpace_iff_exists_hom (hq : ∀ n : ℤ, q ^ n = 1 → n = 0) (n : ℕ)
    (v : (BraidRep.tensorPow (stdModule q) (2 * n)).ι → k) :
    v ∈ invSpace q n ↔
      ∃ f : 𝟙_ (WeightModuleB q) ⟶ BraidRep.tensorPow (stdModule q) (2 * n),
        ∀ i, f.1 i () = v i :=
  mem_invariants_iff_exists_hom hq _ v

/-- The fundamental module has no invariant vector but `0`. -/
theorem invariants_stdModule : (stdModule q).invariants = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun v hv => ?_
  obtain ⟨hE, hF, -⟩ := (mem_invariants_iff _ v).mp hv
  have h0 := congrFun hF (1 : Fin 2)
  have h1 := congrFun hE (0 : Fin 2)
  rw [stdModule_F_mulVec_one] at h0
  rw [stdModule_E_mulVec_zero] at h1
  funext i
  exact (stdModule_forall (P := fun i => v i = 0)).mpr ⟨h0, h1⟩ i

/-- `Inv(0)` is the whole unit module. -/
theorem invSpace_zero : invSpace q 0 = ⊤ := by
  refine eq_top_iff.mpr fun v _ => (mem_invariants_iff _ v).mpr ⟨Matrix.zero_mulVec _,
    Matrix.zero_mulVec _, ?_⟩
  funext u
  rw [WeightModuleB.K, Matrix.mulVec_diagonal]
  exact (by simp : ((q ^ (0 : ℤ) : kˣ) : k) * v u = v u)

/-- `Inv(0)` is one-dimensional. -/
theorem finrank_invSpace_zero : Module.finrank k (invSpace q 0) = 1 := by
  rw [invSpace_zero, finrank_top]
  exact (Module.finrank_pi k).trans Fintype.card_unit

/-- `Inv(1)` in coordinates: the vectors `a (v₁ ⊗ v₀ - q v₀ ⊗ v₁)` of `V ⊗ V`. -/
theorem mem_invSpace_one_iff (v : (BraidRep.tensorPow (stdModule q) (2 * 1)).ι → k) :
    v ∈ invSpace q 1 ↔
      v ((0 : Fin 2), (0 : Fin 2), ()) = 0 ∧ v ((1 : Fin 2), (1 : Fin 2), ()) = 0 ∧
        v ((0 : Fin 2), (1 : Fin 2), ()) = -(q : k) * v ((1 : Fin 2), (0 : Fin 2), ()) := by
  refine (mem_invariants_iff _ v).trans ?_
  refine (and_congr (tensorSq_E_mulVec_eq_zero_iff v)
    (and_congr (tensorSq_F_mulVec_eq_zero_iff v) (tensorSq_K_mulVec_eq_iff v))).trans ?_
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨h3, -⟩, -⟩
    exact ⟨h3, h2, (eq_neg_of_add_eq_zero_right h1).trans (neg_mul _ _).symm⟩
  · rintro ⟨h1, h2, h3⟩
    have h4 : (q : k) * v ((1 : Fin 2), (0 : Fin 2), ()) +
        v ((0 : Fin 2), (1 : Fin 2), ()) = 0 := by
      rw [h3]
      ring
    exact ⟨⟨h4, h2⟩, ⟨h1, (add_comm _ _).trans h4⟩,
      (congrArg _ h1).trans ((mul_zero _).trans h1.symm),
      (congrArg _ h2).trans ((mul_zero _).trans h2.symm)⟩

/-- The vector `v₁ ⊗ v₀ - q v₀ ⊗ v₁` of `V ⊗ V`, in coordinates. -/
def cup (q : kˣ) : (BraidRep.tensorPow (stdModule q) (2 * 1)).ι → k :=
  fun p => ![![0, -(q : k)], ![1, 0]] p.1 p.2.1

/-- The vector `v₁ ⊗ v₀ - q v₀ ⊗ v₁` is invariant. -/
theorem cup_mem_invSpace_one : cup q ∈ invSpace q 1 :=
  (mem_invSpace_one_iff _).mpr ⟨rfl, rfl, by simp [cup]⟩

/-- `Inv(1)` is one-dimensional, spanned by `v₁ ⊗ v₀ - q v₀ ⊗ v₁`. -/
theorem finrank_invSpace_one : Module.finrank k (invSpace q 1) = 1 := by
  refine (finrank_eq_one_iff_of_nonzero' (⟨cup q, cup_mem_invSpace_one⟩ : invSpace q 1)
    (fun h => one_ne_zero (α := k) (congrFun (congrArg Subtype.val h)
      ((1 : Fin 2), (0 : Fin 2), ())))).mpr fun w => ?_
  obtain ⟨h1, h2, h3⟩ := (mem_invSpace_one_iff w.1).mp w.2
  refine ⟨w.1 ((1 : Fin 2), (0 : Fin 2), ()), Subtype.ext (funext ?_)⟩
  refine std_prod_forall.mpr ⟨std_prod_forall.mpr ⟨unit_forall.mpr ?_, unit_forall.mpr ?_⟩,
    std_prod_forall.mpr ⟨unit_forall.mpr ?_, unit_forall.mpr ?_⟩⟩
  · exact (congrArg (w.1 ((1 : Fin 2), (0 : Fin 2), ()) * ·)
      (rfl : cup q ((0 : Fin 2), (0 : Fin 2), ()) = 0)).trans ((mul_zero _).trans h1.symm)
  · exact (congrArg (w.1 ((1 : Fin 2), (0 : Fin 2), ()) * ·)
      (rfl : cup q ((0 : Fin 2), (1 : Fin 2), ()) = -(q : k))).trans
        ((mul_comm _ _).trans h3.symm)
  · exact (congrArg (w.1 ((1 : Fin 2), (0 : Fin 2), ()) * ·)
      (rfl : cup q ((1 : Fin 2), (0 : Fin 2), ()) = 1)).trans (mul_one _)
  · exact (congrArg (w.1 ((1 : Fin 2), (0 : Fin 2), ()) * ·)
      (rfl : cup q ((1 : Fin 2), (1 : Fin 2), ()) = 0)).trans ((mul_zero _).trans h2.symm)

/-- The vector `v₀ ⊗ v₁` of `V ⊗ V` is not invariant: `E` sends it to `v₀ ⊗ v₀`. -/
theorem single_notMem_invSpace_one :
    (fun p => ![![0, 1], ![0, 0]] p.1 p.2.1 :
      (BraidRep.tensorPow (stdModule q) (2 * 1)).ι → k) ∉ invSpace q 1 := by
  intro h
  have h3 := ((mem_invSpace_one_iff _).mp h).2.2
  simp at h3

/-- `Inv(2)` is two-dimensional when `q ^ 2 ≠ 1`: the second Catalan number, the number of
crossingless matchings of four points. -/
theorem finrank_invSpace_two (hq : (q : k) ^ 2 ≠ 1) : Module.finrank k (invSpace q 2) = 2 :=
  finrank_tensorFour_invariants hq

/-- Over `ℚ` at `q = 2`, the space `Inv(2)` is two-dimensional. -/
theorem finrank_invSpace_two_two :
    Module.finrank ℚ (invSpace (Units.mk0 (2 : ℚ) two_ne_zero) 2) = 2 :=
  finrank_invSpace_two (by norm_num)

/-- At the fourth root of unity `q = i`, on the one-dimensional module of weight `2` the generators
`E` and `F` kill every vector. -/
theorem fourthRootModule_E_F_mulVec (v : fourthRootModule.ι → ℂ) :
    fourthRootModule.E.mulVec v = 0 ∧ fourthRootModule.F.mulVec v = 0 :=
  ⟨Matrix.zero_mulVec v, Matrix.zero_mulVec v⟩

/-- At the fourth root of unity `q = i`, the one-dimensional module of weight `2` has no invariant
vector but `0`, although `E` and `F` kill every vector: `K` acts on it by `-1`. -/
theorem invariants_fourthRootModule : fourthRootModule.invariants = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun v hv => ?_
  have h := ((mem_invariants_iff _ v).mp hv).2.2
  rw [fourthRootModule_K_mulVec] at h
  exact self_eq_neg.mp h.symm

/-- The classical case `q = 1` over `ℚ`: the two-dimensional module of `sl₂` has no invariant
vector but `0`. -/
theorem invariants_stdModule_one : (stdModule (1 : ℚˣ)).invariants = ⊥ :=
  invariants_stdModule

/-- The classical case `q = 1` over `ℚ`: `Inv(0)` is the whole unit module. -/
theorem invSpace_zero_one : invSpace (1 : ℚˣ) 0 = ⊤ :=
  invSpace_zero

/-- The classical case `q = 1` over `ℚ`: `Inv(1)` is one-dimensional. -/
theorem finrank_invSpace_one_one : Module.finrank ℚ (invSpace (1 : ℚˣ) 1) = 1 :=
  finrank_invSpace_one

end InvariantsSanity

end QuantumSl2
