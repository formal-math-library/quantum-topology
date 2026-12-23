import Canon.Other.Proofs.Lemmas.Subfactor.RowData
import Canon.Other.Proofs.Subfactor.LatticeRow
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The first row of a standard λ-lattice as row data

The trace-preserving expectation on a finite dimensional subalgebra exists, so the axioms on
`e x e` apply; the dimension axiom gives the push-down.

## Main results

* `Canon.Subfactor.StandardLambdaLattice.isRowData_row`, `isTracialMarkovTower_row`
-/

noncomputable section

open scoped ComplexOrder

namespace Canon.Subfactor.StandardLambdaLattice

variable (L : StandardLambdaLattice)

theorem exists_isTraceExpectation (i j : ℕ) (x : L.Alg) :
    ∃ y, IsTraceExpectation L.tr (L.alg i j) x y := by
  have := L.finiteDimensional i j
  let g : L.alg i j →ₗ[ℂ] Module.Dual ℂ (L.alg i j) :=
    LinearMap.mk₂ ℂ (fun y z : L.alg i j => L.tr ((z : L.Alg) * y))
      (fun y y' z => by simp [mul_add]) (fun c y z => by simp)
      (fun y z z' => by simp [add_mul]) (fun c y z => by simp)
  have hinj : Function.Injective g := (injective_iff_map_eq_zero g).2 fun y hy => by
    by_contra hne
    have hpos := L.tr_star_mul_self_pos y fun h => hne (Subtype.ext h)
    have h0 : L.tr (star (y : L.Alg) * y) = 0 :=
      congrArg (fun f : Module.Dual ℂ (L.alg i j) => f (star y)) hy
    exact absurd h0 hpos.ne'
  obtain ⟨y, hy⟩ := ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).1 hinj) ((L.tr.comp (LinearMap.mulRight ℂ x)).comp
      (L.alg i j).toSubalgebra.val.toLinearMap)
  exact ⟨y, y.2, fun z hz =>
    congrArg (fun f : Module.Dual ℂ (L.alg i j) => f ⟨z, hz⟩) hy⟩

theorem eq_zero_of_mul_proj_eq_zero {n : ℕ} {y : L.Alg} (hy : y ∈ L.alg 0 (n + 1))
    (h : y * L.proj n = 0) : y = 0 := by
  by_contra hne
  have h1 := L.tr_mul_proj_right n _ (mul_mem (star_mem hy) hy)
  rw [mul_assoc, h, mul_zero, map_zero] at h1
  exact (L.tr_star_mul_self_pos y hne).ne'
    ((mul_eq_zero.1 h1.symm).resolve_left (Complex.ofReal_ne_zero.2 L.lam_pos.ne'))

/-- The first row of a standard λ-lattice is row data. -/
theorem isRowData_row : IsRowData (L.rowProj 0) (L.rowIncl 0) (L.rowTr 0) L.lam where
  pos := L.lam_pos
  trace_mul_comm k x y := L.tr_mul_comm x y
  trace_pos k x hx := L.tr_star_mul_self_pos x fun h => hx (Subtype.ext h)
  trace_map k x := rfl
  isStarProjection k :=
    ⟨Subtype.ext (L.isStarProjection_proj (0 + k)).isIdempotentElem.eq,
      Subtype.ext (L.isStarProjection_proj (0 + k)).isSelfAdjoint.star_eq⟩
  commute k r := Subtype.ext
    (L.commute 0 (0 + k) (0 + k) (0 + (k + 2)) le_rfl r r.2 (L.proj (0 + k))
      (L.proj_mem (0 + k))).eq.symm
  mul_succ_mul k := Subtype.ext (L.proj_mul_proj_succ_mul_proj (0 + k))
  pushdown k x := by
    let f : L.alg 0 (0 + k + 1) →ₗ[ℂ] L.Alg :=
      (LinearMap.mulRight ℂ (L.proj (0 + k))).comp
        (L.alg 0 (0 + k + 1)).toSubalgebra.val.toLinearMap
    have hf : Function.Injective f := (injective_iff_map_eq_zero f).2 fun y hy =>
      Subtype.ext (L.eq_zero_of_mul_proj_eq_zero y.2 hy)
    have := L.finiteDimensional 0 (0 + k + 2)
    have : FiniteDimensional ℂ (L.alg 0 (0 + k + 2)).toSubalgebra.toSubmodule := this
    have hle : LinearMap.range f ≤ (L.alg 0 (0 + k + 2)).toSubalgebra.toSubmodule.map
        (LinearMap.mulRight ℂ (L.proj (0 + k))) := by
      rintro _ ⟨y, rfl⟩
      exact ⟨y, L.alg_mono _ _ _ _ le_rfl (Nat.le_succ _) y.2, rfl⟩
    have heq := Submodule.eq_of_le_of_finrank_eq hle <| by
      rw [LinearMap.finrank_range_of_inj hf, L.finrank_mul_proj 0 (0 + k) (Nat.zero_le _)]
    have hx : (x : L.Alg) * L.proj (0 + k) ∈ LinearMap.range f :=
      heq ▸ ⟨x, x.2, rfl⟩
    obtain ⟨y, hy⟩ := hx
    exact ⟨y, Subtype.ext hy.symm⟩
  corner k y := by
    obtain ⟨z, hz⟩ := L.exists_isTraceExpectation 0 (0 + k) y
    exact ⟨⟨z, hz.1⟩,
      Subtype.ext (L.proj_mul_mul_proj_right 0 (0 + k) (Nat.zero_le _) y y.2 z hz)⟩
  markov k y := L.tr_mul_proj_right (0 + k) y y.2

/-- The first row of a standard λ-lattice is a tracial Markov tower. -/
theorem isTracialMarkovTower_row :
    IsTracialMarkovTower (L.rowProj 0) (L.rowIncl 0) (L.rowTr 0) L.lam where
  __ := L.isRowData_row
  finiteDimensional k := L.finiteDimensional 0 (0 + k)
  trace_one _ := L.tr_one
  succ_mul_succ k := Subtype.ext (L.proj_succ_mul_proj_mul_proj_succ (0 + k))
  proj_mul_mul_proj := L.isRowData_row.exists_expectation

end Canon.Subfactor.StandardLambdaLattice
