/-
Tests for trace vectors.
-/
import Canon.Lemmas.LambdaLattice.PrincipalGraph
import Canon.Lemmas.Subfactor.BratteliVectors
import Canon.Published2.Bratteli.TraceVector

/-!
# Tests for trace vectors

The values on minimal projections and the restriction to a subalgebra; the principal graph of a
λ-lattice; full matrix algebras, which have a single class; and commutative algebras.
-/

namespace Published2.Bratteli.TraceVectorSanity

open LambdaLattice Matrix Module
open scoped ComplexOrder

section

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {B : StarSubalgebra ℂ 𝔄}

/-- The class of a minimal projection. -/
def mk (p : 𝔄) (hp : IsMinimalProjection B p) : MinimalClass B :=
  Quot.mk _ ⟨p, hp⟩

/-- Value. The entry at the class of `p` is the trace of `p`. -/
theorem traceVector_mk {tr : 𝔄 →ₗ[ℂ] ℂ} (h : ∀ x ∈ B, ∀ y ∈ B, tr (x * y) = tr (y * x)) (p : 𝔄)
    (hp : IsMinimalProjection B p) : traceVector B tr h (mk p hp) = tr p :=
  rfl

/-- Property. If a trace of an algebra is restricted to a subalgebra, the entry at a class of the
subalgebra is the sum of the entries at the classes of the minimal projections of the larger algebra
into which a projection of the class decomposes. -/
theorem traceVector_mk_eq_sum {C : StarSubalgebra ℂ 𝔄} (hBC : B ≤ C) {tr : 𝔄 →ₗ[ℂ] ℂ}
    (h : ∀ x ∈ C, ∀ y ∈ C, tr (x * y) = tr (y * x)) {ι : Type*} (s : Finset ι) {p : 𝔄} {q : ι → 𝔄}
    (hp : IsMinimalProjection B p) (hq : ∀ i, IsMinimalProjection C (q i))
    (hpq : p = ∑ i ∈ s, q i) :
    traceVector B tr (fun x hx y hy => h x (hBC hx) y (hBC hy)) (mk p hp) =
      ∑ i ∈ s, traceVector C tr h (mk (q i) (hq i)) := by
  rw [traceVector_mk, hpq, map_sum]
  rfl

/-- Property. A vertex of depth `k` of the principal graph of a λ-lattice is a class of minimal
projections of the algebra `A 0 k`; its weight in the eigenvector of the graph is `d ^ k` times the
entry of the trace vector. -/
theorem traceWeight_eq (L : LambdaLattice 𝔄) (v : L.PrincipalVertex) :
    L.traceWeight v = L.modulus ^ v.1 *
      (traceVector (L.alg 0 v.1) L.tr (fun x _ y _ => L.tr_mul_comm x y)
        (mk v.2.out.1 v.2.out.2.1)).re :=
  rfl

end

/-! ### Full matrix algebras -/

section

variable {n : ℕ} {p : Matrix (Fin n) (Fin n) ℂ}

/-- The minimal projections of the full matrix algebra are the orthogonal projections onto lines:
the matrices `u u*` with a unit vector `u`. -/
theorem isMinimalProjection_top_iff :
    IsMinimalProjection (⊤ : StarSubalgebra ℂ (Matrix (Fin n) (Fin n) ℂ)) p ↔
      ∃ u : Fin n → ℂ, star u ⬝ᵥ u = 1 ∧ p = vecMulVec u (star u) := by
  constructor
  · rintro ⟨-, hp, hp0, hmin⟩
    -- a unit vector in the range of the projection
    obtain ⟨w, hw⟩ : ∃ w, p *ᵥ w ≠ 0 := by
      by_contra h
      push Not at h
      exact hp0 (Matrix.ext_of_mulVec_single fun i => by rw [h, zero_mulVec])
    obtain ⟨u, hu1, hpu⟩ : ∃ u : Fin n → ℂ, star u ⬝ᵥ u = 1 ∧ p *ᵥ u = u := by
      set x := p *ᵥ w with hx
      have hpx : p *ᵥ x = x := by rw [hx, mulVec_mulVec, hp.isIdempotentElem.eq]
      obtain ⟨hre, him⟩ := Complex.pos_iff.mp (dotProduct_star_self_pos_iff.mpr hw)
      have hr : star x ⬝ᵥ x = ((√(star x ⬝ᵥ x).re : ℝ) : ℂ) ^ 2 := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt hre.le]
        exact Complex.ext rfl him.symm
      have hr0 : ((√(star x ⬝ᵥ x).re : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hre).ne'
      refine ⟨((√(star x ⬝ᵥ x).re : ℝ) : ℂ)⁻¹ • x, ?_, by rw [mulVec_smul, hpx]⟩
      rw [star_smul, smul_dotProduct, dotProduct_smul, star_inv₀, Complex.star_def,
        Complex.conj_ofReal, smul_eq_mul, smul_eq_mul]
      nth_rw 3 [hr]
      field_simp
    have hup : star u ᵥ* p = star u := by
      have h := congrArg star hpu
      rwa [star_mulVec, ← star_eq_conjTranspose, hp.isSelfAdjoint.star_eq] at h
    obtain ⟨c, hc⟩ := hmin (vecMulVec u (star u)) trivial
    rw [mul_vecMulVec, vecMulVec_mul, hpu, hup] at hc
    have hc1 : c = 1 := by
      have h1 := congrArg (fun y => star u ⬝ᵥ (y *ᵥ u)) hc
      simpa [vecMulVec_mulVec, hu1, smul_mulVec, hpu] using h1.symm
    exact ⟨u, hu1, by rw [hc, hc1, one_smul]⟩
  · rintro ⟨u, hu, rfl⟩
    refine ⟨trivial, ⟨?_, ?_⟩, ?_, fun x _ => ⟨star u ⬝ᵥ (x *ᵥ u), ?_⟩⟩
    · rw [IsIdempotentElem, vecMulVec_mul_vecMulVec, hu, one_smul]
    · rw [IsSelfAdjoint, star_eq_conjTranspose, conjTranspose_vecMulVec, star_star]
    · intro h
      have h1 := congrArg (fun y => star u ⬝ᵥ (y *ᵥ u)) h
      simp [vecMulVec_mulVec, hu] at h1
    · rw [vecMulVec_mul, vecMulVec_mul_vecMulVec, dotProduct_mulVec, vecMulVec_smul]

/-- Value. A full matrix algebra has a single class of minimal projections. -/
theorem subsingleton_minimalClass :
    Subsingleton (MinimalClass (⊤ : StarSubalgebra ℂ (Matrix (Fin n) (Fin n) ℂ))) := by
  refine ⟨fun a b => ?_⟩
  induction a using Quot.ind with | _ p => ?_
  induction b using Quot.ind with | _ q => ?_
  obtain ⟨u, hu, hp⟩ := isMinimalProjection_top_iff.mp p.2
  obtain ⟨w, hw, hq⟩ := isMinimalProjection_top_iff.mp q.2
  refine Quot.sound ⟨vecMulVec w (star u), trivial, ?_, ?_⟩
  · rw [star_eq_conjTranspose, conjTranspose_vecMulVec, star_star, vecMulVec_mul_vecMulVec, hw,
      one_smul, hp]
  · rw [star_eq_conjTranspose, conjTranspose_vecMulVec, star_star, vecMulVec_mul_vecMulVec, hu,
      one_smul, hq]

/-- Value. The entry of the normalised trace of the algebra of `n × n` matrices is `1 / n`. -/
theorem traceVector_normalised
    (a : MinimalClass (⊤ : StarSubalgebra ℂ (Matrix (Fin n) (Fin n) ℂ))) :
    traceVector ⊤ ((n : ℂ)⁻¹ • traceLinearMap (Fin n) ℂ ℂ)
      (fun x _ y _ => by simp [trace_mul_comm x y]) a = 1 / n := by
  induction a using Quot.ind with | _ p => ?_
  obtain ⟨u, hu, hp⟩ := isMinimalProjection_top_iff.mp p.2
  refine (traceVector_mk _ p.1 p.2).trans ?_
  rw [hp, LinearMap.smul_apply, traceLinearMap_apply, trace_vecMulVec, dotProduct_comm, hu,
    smul_eq_mul, mul_one, one_div]

end

/-! ### Commutative algebras -/

section

variable {k : ℕ}

/-- The minimal projections of the algebra of functions on a finite set are the indicator functions
of the points. -/
theorem isMinimalProjection_pi_iff {p : Fin k → ℂ} :
    IsMinimalProjection (⊤ : StarSubalgebra ℂ (Fin k → ℂ)) p ↔ ∃ i, p = Pi.single i 1 := by
  constructor
  · rintro ⟨-, hp, hp0, hmin⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hp0
    have hpi : p i = 1 := by
      have h := congrFun hp.isIdempotentElem.eq i
      exact mul_right_cancel₀ hi (h.trans (one_mul _).symm)
    obtain ⟨c, hc⟩ := hmin (Pi.single i 1) trivial
    have hc1 : c = 1 := by simpa [hpi] using (congrFun hc i).symm
    refine ⟨i, funext fun j => ?_⟩
    rcases eq_or_ne j i with rfl | hj
    · simp [hpi]
    · simpa [hc1, hj] using (congrFun hc j).symm
  · rintro ⟨i, rfl⟩
    refine ⟨trivial, ⟨?_, ?_⟩, by simp, fun x _ => ⟨x i, ?_⟩⟩
    all_goals ext j; rcases eq_or_ne j i with rfl | hj <;> simp [*]

/-- Value. The entry of the trace `x ↦ ∑ i, a i * x i` at the point `i` is `a i`.  So the algebra of
functions on a set of `k` points has `k` classes with independent entries. -/
theorem traceVector_single (a : Fin k → ℂ) (i : Fin k) :
    traceVector ⊤ (Fintype.linearCombination ℂ a) (fun x _ y _ => by rw [mul_comm])
      (mk (Pi.single i 1) (isMinimalProjection_pi_iff.mpr ⟨i, rfl⟩)) = a i := by
  simp [traceVector_mk, Fintype.linearCombination_apply_single]

end

end Published2.Bratteli.TraceVectorSanity
