import Canon.Published2.ChargedStateSum
import Canon.QuantumHyperbolic.StateSum.Sanity

/-!
# Tests for the state sum of a charged triangulation

* Divided by `N` to the number of vertices, the state sum of a charged D-triangulation, with the
  roots chosen in common for all tetrahedra, is `QuantumHyperbolic.stateSum`, if these roots are
  common determinations, as they are where no modulus is `-1`.
* For `N = 1` it is `1`.
* On the sphere glued from two tetrahedra along all their faces it is `N ^ 2`, the trace of an
  identity.
* One factor on the three roots of a tetrahedron is harmless, but the change of one single root is
  not.
-/

namespace Published2.ChargedStateSumSanity

open ChargedStateSum QuantumHyperbolic TuraevViro SpineCalculus.DoubledSphere

universe u

/-- The quantum hyperbolic state sum is the state sum of the charged tetrahedra of a
D-triangulation with their common roots, normalised by the number of vertices, if no root has to be
turned. -/
theorem quantumHyperbolic_stateSum_eq {W : Type u} [TopologicalSpace W] {L : Set W} {x₀ : W}
    {ρ : FundamentalGroup W x₀ →* PSL2} (T : DTriangulation W L ρ) (N : ℕ) [NeZero N]
    (μ : TopManifold.ROrientation ℤ 3 W) (h : ∀ t, T.turn N μ t = 1) :
    QuantumHyperbolic.stateSum T N μ = ((N : ℂ) ^ Nat.card T.tri.Vertex)⁻¹ *
      stateSum T.tri N (T.chargedTetrahedron μ) (T.roots N μ) := by
  simp only [QuantumHyperbolic.stateSum, h]
  rfl

section General

variable {M : Type u} [TopologicalSpace M] (T : GluedTetrahedra M)

/-- For `N = 1` there is one state, and every factor is `1`. -/
theorem stateSum_one (D : T.Tet → ChargedTetrahedron) (q : ∀ t, (D t).Roots 1) :
    stateSum T 1 D q = 1 := by
  classical
  have hz : (default : ZMod 1) = 0 := Subsingleton.elim _ _
  simp [ChargedStateSum.stateSum, symDilog, matrixDilog, matrixDilogInv, omega, dilogH, dilogG, hz]

/-- A factor that multiplies the three roots of a tetrahedron does not matter. -/
theorem stateSum_eq_of_smul (N : ℕ) [NeZero N] (D : T.Tet → ChargedTetrahedron)
    (q q' : ∀ t, (D t).Roots N) (l : T.Tet → ℂ) (hl : ∀ t, l t ≠ 0)
    (hq : ∀ t i, (q' t).root i = l t * (q t).root i) : stateSum T N D q' = stateSum T N D q :=
  Finset.sum_congr rfl fun _ _ => Finset.prod_congr rfl fun t _ => by
    first
    | exact MatrixDilogarithmTest.symDilog_eq_of_smul N (D t) (q t) (q' t) (hl t) (hq t) _ _ _ _
    | apply MatrixDilogarithmTest.symDilog_eq_of_smul <;>
        first
        | exact hl t
        | exact hq t
        | (intro i; simpa [ChargedTetrahedron.Roots.turn] using hq t i)

end General

/-- The moduli of the doubled tetrahedron are `3 / 4`, `4` and `-1 / 3`, none of them `-1`. -/
theorem modulus_dTriangulation_ne (x₀ : S3) (t : Bool) (j : Fin 3) :
    (dTriangulation x₀).modulus t j ≠ -1 := by
  change -numerator (dTriangulation x₀) t (j + 1) / numerator (dTriangulation x₀) t (j + 2) ≠ -1
  rw [StateSumTest.numerator_dTriangulation x₀ t]
  fin_cases j <;> simp <;> norm_num

/-- On the sphere glued from two tetrahedra along all their faces the state sum is `N ^ 2`. -/
theorem stateSum_doubledSphere (x₀ : S3) (μ : TopManifold.ROrientation ℤ 3 S3) (N : ℕ) [NeZero N]
    (hN : Odd N) :
    stateSum (dTriangulation x₀).tri N ((dTriangulation x₀).chargedTetrahedron μ)
      ((dTriangulation x₀).roots N μ) = (N : ℂ) ^ 2 := by
  have h := StateSumTest.stateSum_dTriangulation x₀ μ N hN
  rw [quantumHyperbolic_stateSum_eq (dTriangulation x₀) N μ fun t =>
      (StateSumTest.turn_eq_one (dTriangulation x₀) N μ t (modulus_dTriangulation_ne x₀ t)).2,
    show Nat.card (dTriangulation x₀).tri.Vertex = 4 from StateSumTest.card_vertex] at h
  have h0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  rw [inv_mul_eq_iff_eq_mul₀ (pow_ne_zero 4 h0)] at h
  rw [h]
  field_simp

/-- The roots of the tetrahedra are tied to each other: other roots of the same numerators can
change the `2N`-th power of the state sum. -/
theorem exists_roots_stateSum_ne (x₀ : S3) (μ : TopManifold.ROrientation ℤ 3 S3) (N : ℕ) [NeZero N]
    (hN : Odd N) (hN3 : 1 < N) :
    ∃ q : ∀ t, ((dTriangulation x₀).chargedTetrahedron μ t).Roots N,
      (∀ t i, (q t).root i ^ N = ((dTriangulation x₀).roots N μ t).root i ^ N) ∧
        stateSum (dTriangulation x₀).tri N ((dTriangulation x₀).chargedTetrahedron μ) q ^ (2 * N) ≠
          stateSum (dTriangulation x₀).tri N ((dTriangulation x₀).chargedTetrahedron μ)
            ((dTriangulation x₀).roots N μ) ^ (2 * N) := by
  obtain ⟨q, u, h1, h2⟩ : ∃ (q : ∀ t, ((dTriangulation x₀).chargedTetrahedron μ t).Roots N)
      (u : (dTriangulation x₀).tri.Tet → Fin 3 → rootsOfUnity N ℂ),
      (∀ t i, (q t).numerator i = numerator (dTriangulation x₀) t i) ∧
        StateSumTest.stateSumAt (dTriangulation x₀) q u ^ (2 * N) ≠
          QuantumHyperbolic.stateSum (dTriangulation x₀) N μ ^ (2 * N) := by
    have S := StateSumTest.stateSum_one_root_changed x₀ μ N hN hN3
    first
    | obtain ⟨q, h1, h2⟩ := S
      refine ⟨_, _, fun t i => ?_, h2⟩
      first
      | exact ((q t).determination_pow ((q t).numerator i)).symm.trans (h1 t i)
      | exact h1 t i
      | exact congrFun (h1 t) i
      | rfl
    | obtain ⟨q, u, h1, h2⟩ := S
      refine ⟨_, _, fun t i => ?_, h2⟩
      first
      | exact ((q t).turn_pow (u t) i).symm.trans (h1 t i)
      | exact ((q t).determination_pow ((q t).numerator i)).symm.trans (h1 t i)
      | exact h1 t i
      | exact congrFun (h1 t) i
      | rfl
    | obtain ⟨u, h2⟩ := S
      exact ⟨(dTriangulation x₀).roots N μ, u, fun _ _ => rfl, h2⟩
  have hinj : ∀ t, Function.Injective (q t).numerator := fun t => by
    rw [show (q t).numerator = numerator (dTriangulation x₀) t from funext (h1 t)]
    exact StateSumTest.numerator_injective (dTriangulation x₀) t (modulus_dTriangulation_ne x₀ t)
  -- the numerators being distinct, the turned roots are common determinations too
  have hex : ∀ t, ∃ r : ((dTriangulation x₀).chargedTetrahedron μ t).Roots N,
      r.root = (q t).turn (u t) := fun t =>
    ⟨{ q t with
        determination := Function.extend (q t).numerator ((q t).turn (u t)) (q t).determination
        determination_pow := fun p => by
          by_cases h : ∃ i, (q t).numerator i = p
          · obtain ⟨i, rfl⟩ := h
            rw [(hinj t).extend_apply, (q t).turn_pow]
          · rw [Function.extend_apply' _ _ _ h, (q t).determination_pow] },
      funext ((hinj t).extend_apply ((q t).turn (u t)) (q t).determination)⟩
  choose r hr using hex
  have hs : ∀ t (α β γ δ : ZMod N),
      symDilog N ((dTriangulation x₀).chargedTetrahedron μ t) (q t) α β γ δ (u t) =
        symDilog N ((dTriangulation x₀).chargedTetrahedron μ t) (r t) α β γ δ := by
    intro t α β γ δ
    have ht : (r t).turn 1 = (q t).turn (u t) := by
      rw [← hr t]
      exact funext fun i => by simp [ChargedTetrahedron.Roots.turn]
    simp only [symDilog, ht]
  have e : StateSumTest.stateSumAt (dTriangulation x₀) q u =
      ((N : ℂ) ^ Nat.card (dTriangulation x₀).tri.Vertex)⁻¹ *
        ChargedStateSum.stateSum (dTriangulation x₀).tri N
          ((dTriangulation x₀).chargedTetrahedron μ) r := by
    simp only [StateSumTest.stateSumAt, hs]
    rfl
  refine ⟨r, fun t i => ?_, fun h => h2 ?_⟩
  · rw [hr t, (q t).turn_pow, h1 t i]
    exact (((dTriangulation x₀).roots N μ t).determination_pow
      (numerator (dTriangulation x₀) t i)).symm
  · rw [e, quantumHyperbolic_stateSum_eq (dTriangulation x₀) N μ fun t =>
        (StateSumTest.turn_eq_one (dTriangulation x₀) N μ t (modulus_dTriangulation_ne x₀ t)).2,
      mul_pow, mul_pow, h]

end Published2.ChargedStateSumSanity
