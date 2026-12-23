import Canon.Other.Proofs.Subfactor.L2

/-!
# Double commutants of increasing families of ⋆-algebras

The double commutant of the union of an increasing family of unital ⋆-algebras of operators moves
every vector into the closure of its orbit under the family; in the standard representation of a
finite von Neumann algebra a family dense in the norm of the trace has every left multiplication
in its double commutant.

## Main results

* `Canon.apply_mem_closure_of_mem_centralizer_centralizer`
* `Canon.FiniteVonNeumannAlgebra.leftMul_mem_centralizer_centralizer`
-/

open scoped InnerProductSpace ComplexOrder
open Filter Topology

universe u

namespace Canon

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- An operator in the double commutant of an increasing union of unital ⋆-algebras moves every
vector into the closure of its orbit. -/
theorem apply_mem_closure_of_mem_centralizer_centralizer
    {A : ℕ → StarSubalgebra ℂ (H →L[ℂ] H)} (hA : Monotone A) {T : H →L[ℂ] H}
    (hT : T ∈ Set.centralizer (Set.centralizer (⋃ n, (A n : Set (H →L[ℂ] H))))) (v : H) :
    T v ∈ closure (⋃ n, (fun a : H →L[ℂ] H => a v) '' (A n : Set (H →L[ℂ] H))) := by
  let W : ℕ → Submodule ℂ H := fun n => (A n).toSubalgebra.toSubmodule.map
    (ContinuousLinearMap.apply ℂ H v).toLinearMap
  have hW : Monotone W := fun m n h => Submodule.map_mono fun x hx => hA h hx
  let K : Submodule ℂ H := (⨆ n, W n).topologicalClosure
  have hcoe : ((⨆ n, W n : Submodule ℂ H) : Set H) =
      ⋃ n, (fun a : H →L[ℂ] H => a v) '' (A n : Set (H →L[ℂ] H)) := by
    rw [Submodule.coe_iSup_of_directed _ hW.directed_le]
    rfl
  have : CompleteSpace K := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hmaps : ∀ {m} {a : H →L[ℂ] H}, a ∈ A m → ∀ x ∈ K, a x ∈ K := by
    intro m a ha x hx
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hx ⊢
    refine map_mem_closure a.continuous hx fun y hy => ?_
    rw [hcoe] at hy ⊢
    obtain ⟨n, b, hb, rfl⟩ := Set.mem_iUnion.1 hy
    exact Set.mem_iUnion.2 ⟨max m n, a * b,
      mul_mem (hA (le_max_left m n) ha) (hA (le_max_right m n) hb), rfl⟩
  have hP : K.starProjection ∈ Set.centralizer (⋃ n, (A n : Set (H →L[ℂ] H))) := by
    rintro a ⟨-, ⟨n, rfl⟩, ha⟩
    refine ContinuousLinearMap.ext fun x => ?_
    show a (K.starProjection x) = K.starProjection (a x)
    refine (K.eq_starProjection_of_mem_of_inner_eq_zero (hmaps ha _ (by simp)) fun w hw => ?_).symm
    rw [← map_sub, ← ContinuousLinearMap.adjoint_inner_right,
      ← ContinuousLinearMap.star_eq_adjoint]
    exact K.starProjection_inner_eq_zero x _ (hmaps (star_mem ha) _ hw)
  have hv : v ∈ K := Submodule.le_topologicalClosure _ (le_iSup W 0 ⟨1, one_mem (A 0), rfl⟩)
  have h : T v = K.starProjection (T v) := by
    have := congrArg (fun S : H →L[ℂ] H => S v) (hT _ hP)
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      Submodule.starProjection_eq_self_iff.2 hv] at this
    exact this.symm
  rw [← hcoe, ← Submodule.topologicalClosure_coe, h]
  exact Submodule.starProjection_apply_mem _ _

namespace FiniteVonNeumannAlgebra

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M]

/-- Left multiplications lie in the double commutant of every set dense for the norm of the
trace. -/
theorem leftMul_mem_centralizer_centralizer {U : Set M}
    (hd : ∀ x : M, ∀ ε > (0 : ℝ), ∃ a ∈ U, twoNorm (x - a) < ε) (x : M) :
    leftMul x ∈ Set.centralizer (Set.centralizer (leftMul '' U)) := by
  intro T hT
  choose a ha hlt using fun n : ℕ => hd x (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  have hlim : Tendsto (fun n => toL2 (a n)) atTop (𝓝 (toL2 x)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n =>
        ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    rw [norm_sub_rev, ← map_sub, norm_toL2]
    exact (hlt n).le
  have hstar : Tendsto (fun n => toL2 (star (a n))) atTop (𝓝 (toL2 (star x))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero] at hlim ⊢
    refine hlim.congr fun n => ?_
    rw [← map_sub, ← map_sub, ← star_sub, norm_toL2_star]
  have key : ∀ (y : ℕ → M) (z : M) (b : M),
      Tendsto (fun n => toL2 (y n)) atTop (𝓝 (toL2 z)) →
      Tendsto (fun n => leftMul (y n) (toL2 b)) atTop (𝓝 (leftMul z (toL2 b))) := by
    intro y z b h
    simp only [leftMul_toL2, ← rightMul_toL2]
    exact ((rightMul b).continuous.tendsto _).comp h
  refine ContinuousLinearMap.ext fun ξ => congrFun (denseRange_toL2.equalizer
    (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _) (funext fun b => ?_)) ξ
  refine denseRange_toL2.eq_of_inner_left ℂ fun c => ?_
  show ⟪T (leftMul x (toL2 b)), toL2 c⟫_ℂ = ⟪leftMul x (T (toL2 b)), toL2 c⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_right (leftMul x),
    ← ContinuousLinearMap.star_eq_adjoint, ← map_star]
  refine tendsto_nhds_unique
    (((T.continuous.tendsto _).comp (key a x b hlim)).inner tendsto_const_nhds)
    ((tendsto_const_nhds.inner (key (fun n => star (a n)) (star x) c hstar)).congr fun n => ?_)
  rw [map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  exact congrArg (fun S : L2 M →L[ℂ] L2 M => ⟪S (toL2 b), toL2 c⟫_ℂ) (hT _ ⟨a n, ha n, rfl⟩)

end FiniteVonNeumannAlgebra

end Canon
