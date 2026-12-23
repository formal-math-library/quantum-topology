import Canon.Lemmas.Links2.TraceDimension
import Canon.Lemmas.VonNeumann.TraceUnique
import Canon.Published2.GNS.Trace
import Canon.Published2.TraceDimension
import Canon.Subfactor.Index
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Action
import Mathlib.RingTheory.Finiteness.Projective

/-!
# Tests for the dimension of a module over an algebra with a trace

* Link: the Jones index of `N ⊆ M` is the dimension of `M` over `N`.
* It is finite exactly for the finitely generated projective modules.
* Values: `n` for the free module of rank `n`, `τ e` for the left ideal of an idempotent `e`, and
  `1 / n` for the column vectors of length `n` over the `n × n` matrices.
-/

namespace Published2.TraceDimensionSanity

open scoped ENNReal

section General

variable {A : Type*} [Ring A] [Algebra ℂ A] (τ : A →ₗ[ℂ] ℂ)

/-- It is finite exactly for the finitely generated projective modules. -/
theorem traceDimension_ne_top_iff (V : Type*) [AddCommGroup V] [Module A V] :
    traceDimension τ V ≠ ∞ ↔ Module.Finite A V ∧ Module.Projective A V := by
  rw [ne_eq, traceDimension_eq_top_iff, not_not]
  constructor
  · rintro ⟨n, x, f, hf⟩
    have h : Fintype.linearCombination A x ∘ₗ LinearMap.pi f = LinearMap.id :=
      LinearMap.ext fun v => by simpa [Fintype.linearCombination_apply] using hf v
    exact ⟨Module.Finite.of_surjective (Fintype.linearCombination A x)
      (LinearMap.surjective_of_comp_eq_id _ _ h), .of_split _ _ h⟩
  · rintro ⟨_, _⟩
    obtain ⟨n, p, hp⟩ := Module.Finite.exists_fin' A V
    obtain ⟨s, hs⟩ := Module.projective_lifting_property p LinearMap.id hp
    refine ⟨n, fun i => p (Pi.single i 1), fun i => LinearMap.proj i ∘ₗ s, fun v => ?_⟩
    conv_rhs => rw [← LinearMap.id_apply (R := A) v, ← hs, LinearMap.comp_apply,
      pi_eq_sum_univ' (s v)]
    simp

/-- The free module of rank `n` has dimension `n`. -/
theorem traceDimension_free (hτ : ∀ a b, τ (a * b) = τ (b * a)) (h1 : τ 1 = 1) (n : ℕ) :
    traceDimension τ (Fin n → A) = n := by
  rw [traceDimension_eq hτ (x := fun i => Pi.single i 1) (f := LinearMap.proj)]
  · simp [h1]
  · intro v
    simpa using (pi_eq_sum_univ' v).symm

/-- The left ideal of an idempotent `e` has the dimension `τ e`. -/
theorem traceDimension_range (hτ : ∀ a b, τ (a * b) = τ (b * a)) {e : A} (he : e * e = e) :
    traceDimension τ (LinearMap.range (LinearMap.toSpanSingleton A A e)) =
      ENNReal.ofReal (τ e).re := by
  let x : LinearMap.range (LinearMap.toSpanSingleton A A e) := ⟨e, 1, one_smul A e⟩
  rw [traceDimension_eq hτ (ι := Unit) (x := fun _ => x) (f := fun _ => Submodule.subtype _)]
  · simp [x]
  · rintro ⟨_, a, rfl⟩
    ext
    simp [x, mul_assoc, he]

end General

/-- The column vectors of length `n` have dimension `1 / n` over the `n × n` matrices. -/
theorem traceDimension_column (n : ℕ) [NeZero n] :
    traceDimension ((n : ℂ)⁻¹ • Matrix.traceLinearMap (Fin n) ℂ ℂ) (Fin n → ℂ) = (n : ℝ≥0∞)⁻¹ := by
  let f : (Fin n → ℂ) →ₗ[Matrix (Fin n) (Fin n) ℂ] Matrix (Fin n) (Fin n) ℂ :=
    { toFun v := Matrix.vecMulVec v (Pi.single 0 1)
      map_add' v w := Matrix.add_vecMulVec v w _
      map_smul' a v := (Matrix.mul_vecMulVec a v _).symm }
  rw [traceDimension_eq (ι := Unit) (x := fun _ => Pi.single 0 1) (f := fun _ => f)]
  · simp [f, ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 (NeZero.pos n))]
  · intro a b
    simp [Matrix.trace_mul_comm a b]
  · intro v
    ext i
    simp [f, Matrix.vecMulVec]

section Index

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H}

/-- A von Neumann algebra `M` as a left module over a subalgebra `N`. -/
def leftModule (h : N ≤ M) : Submodule N.toStarSubalgebra (H →L[ℂ] H) where
  carrier := M
  add_mem' := add_mem
  zero_mem' := zero_mem M
  smul_mem' a _ hx := mul_mem (h a.2) hx

open Classical in
/-- Link. The Jones index of `N ⊆ M` is the dimension of `M` over `N`. -/
theorem jonesIndex_eq (hNM : N ≤ M) (hN : N.IsFactorB) {τ : (H →L[ℂ] H) → ℂ} (hτ : N.IsTrace τ) :
    VonNeumannAlgebra.jonesIndex N M =
      traceDimension (TracialState.ofIsTrace hτ).toLinearMap (leftModule hNM) := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun n => le_iInf fun x => le_iInf fun f => le_iInf fun hf => ?_
    let g (i : Fin n) (y : H →L[ℂ] H) : H →L[ℂ] H := if h : y ∈ M then f i ⟨y, h⟩ else 0
    have hg (i : Fin n) {y : H →L[ℂ] H} (h : y ∈ M) : g i y = f i ⟨y, h⟩ := dif_pos h
    refine iInf_le_of_le n (iInf_le_of_le (fun i => x i) (iInf_le_of_le g (iInf_le_of_le τ
      (iInf_le_of_le ⟨fun i => (x i).2, fun i y hy => ?_, fun i y hy z hz => ?_,
        fun i a ha y hy => ?_, fun y hy => ?_⟩ (iInf_le_of_le hτ ?_)))))
    · rw [hg i hy]
      exact (f i _).2
    · rw [hg i hy, hg i hz, hg i (add_mem hy hz)]
      exact congrArg Subtype.val (map_add (f i) ⟨y, hy⟩ ⟨z, hz⟩)
    · rw [hg i hy, hg i (mul_mem (hNM ha) hy)]
      exact congrArg Subtype.val (map_smul (f i) ⟨a, ha⟩ ⟨y, hy⟩)
    · have h := congrArg Subtype.val (hf ⟨y, hy⟩)
      simp only [AddSubmonoidClass.coe_finsetSum] at h
      refine (Finset.sum_congr rfl fun i _ => ?_).trans h
      rw [hg i hy]
      rfl
    · refine le_of_eq (congrArg (fun z : ℂ => ENNReal.ofReal z.re)
        (Finset.sum_congr rfl fun i _ => ?_))
      rw [hg i (x i).2]
      rfl
  · refine le_iInf fun n => le_iInf fun b => le_iInf fun f => le_iInf fun τ' => le_iInf fun hf =>
      le_iInf fun hτ' => ?_
    obtain ⟨hb, hfN, hadd, hmul, hsum⟩ := hf
    refine iInf_le_of_le n (iInf_le_of_le (fun i => ⟨b i, hb i⟩) (iInf_le_of_le (fun i =>
      { toFun y := ⟨f i y, hfN i y y.2⟩
        map_add' y z := Subtype.ext (hadd i y y.2 z z.2)
        map_smul' a y := Subtype.ext (hmul i a a.2 y y.2) }) (iInf_le_of_le (fun y => ?_) ?_)))
    · refine Subtype.ext (Eq.trans ?_ (hsum y y.2))
      simp only [AddSubmonoidClass.coe_finsetSum]
      rfl
    · refine le_of_eq (congrArg (fun z : ℂ => ENNReal.ofReal z.re)
        (Finset.sum_congr rfl fun i _ => ?_))
      exact (hτ.eq_of_isFactor hN hτ' (hfN i _ (hb i))).symm

end Index

end Published2.TraceDimensionSanity
