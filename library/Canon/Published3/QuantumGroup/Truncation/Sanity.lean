/-
Tests of the truncations of the h-adic quantum group.
-/
import Canon.Lemmas.QuantumGroup.UhHopf
import Canon.Published3.QuantumGroup.Truncation

/-!
# The quantum group `U_h(𝔤)` modulo a power of `h`, tested

* The reduction modulo `h^N` is onto, and its kernel is the set of multiples of `h^N`.
* In the truncation `h^N` is zero, and no smaller power of `h` is; for `N = 0` the truncation is
  zero.
* `U_h(𝔤)` is the inverse limit of the truncations.
* The truncation has the presentation of `U_h(𝔤)` with the further relation `h^N = 0`.
* The counit vanishes at the generators, is the only algebra map that does, and satisfies the law of
  a counit.
-/

namespace Published3.TruncationSanity

open PowerSeries QuantumGroup DrinfeldJimbo
open scoped TensorProduct

variable {k : Type*} [CommRing k] [Algebra ℚ k] {I : Type*} {C : CartanDatum I} {t : k⟦X⟧} {N : ℕ}

/-- Property: the reduction is onto. -/
theorem truncate_surjective : Function.Surjective (truncate k C t N) :=
  Hadic.Truncation.mk_surjective k _ N

/-- Property: the kernel of the reduction is the set of multiples of `h^N`. -/
theorem truncate_eq_zero_iff {x : UhB k C t} :
    truncate k C t N x = 0 ↔ ∃ y, (X ^ N : k⟦X⟧) • y = x :=
  Hadic.Truncation.mk_eq_zero_iff k

/-- Value: in the truncation `h^N` is zero. -/
theorem X_pow_smul (x : Truncation k C t N) : (X ^ N : k⟦X⟧) • x = 0 :=
  Hadic.Truncation.pow_smul k _ N x

/-- Value: the counit of the class of `x` is the class of the counit of `x`. -/
theorem truncationCounit_truncate (x : UhB k C t) :
    truncationCounit k C t N (truncate k C t N x) =
      algebraMap k⟦X⟧ (Hadic.TruncatedSeries k N) (UhB.counit k C t x) :=
  Hadic.Truncation.counit_mk k N _ x

/-- Value: in the truncation no smaller power of `h` is zero. -/
theorem X_pow_smul_one_ne_zero [Nontrivial k] {m : ℕ} (hm : m < N) :
    (X ^ m : k⟦X⟧) • (1 : Truncation k C t N) ≠ 0 := fun h => by
  have h1 := congrArg (truncationCounit k C t N)
    ((map_smul (truncate k C t N) (X ^ m : k⟦X⟧) 1).trans ((congrArg _ (map_one _)).trans h))
  rw [truncationCounit_truncate, map_smul, map_one, map_zero, smul_eq_mul, mul_one] at h1
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq_zero_iff_mem.1 h1)
  have h2 := congrArg (coeff m) ha
  rw [coeff_mul_X_pow', if_neg (by omega), coeff_X_pow_self] at h2
  exact zero_ne_one h2

/-- Value: for `N = 0` the truncation is zero. -/
theorem subsingleton_truncation_zero : Subsingleton (Truncation k C t 0) :=
  subsingleton_of_forall_eq 0 fun x => by
    have h := X_pow_smul x
    rwa [pow_zero, one_smul] at h

/-- Property: `U_h(𝔤)` is the inverse limit of its truncations. -/
theorem existsUnique_truncate_eq (x : ∀ N, Truncation k C t N)
    (hx : ∀ m n, m ≤ n → ∃ u, truncate k C t m u = x m ∧ truncate k C t n u = x n) :
    ∃! u : UhB k C t, ∀ N, truncate k C t N u = x N := by
  obtain ⟨u, hu⟩ := (Hadic.toCompletion_bijective k (UhB k C t)).2 ⟨x, fun m n h => by
    obtain ⟨u, hm, hn⟩ := hx m n h
    rw [← hm, ← hn]
    rfl⟩
  refine ⟨u, fun N => congrFun (congrArg Subtype.val hu) N, fun v hv => ?_⟩
  exact Hadic.Truncation.eq_of_forall_mk_eq k fun N =>
    (hv N).trans (congrFun (congrArg Subtype.val hu) N).symm

/-- Property: the truncation has the presentation of `U_h(𝔤)` with the further relation
`h^N = 0`. -/
theorem existsUnique_algHom {B : Type*} [Ring B] [Algebra k⟦X⟧ B]
    [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) B] (hB : ∀ b : B, (X ^ N : k⟦X⟧) • b = 0)
    (e f h : I → B) (hr : ∀ r ∈ UhB.relators k t C, UhB.preEval k e f h r = 0) :
    ∃! ψ : Truncation k C t N →ₐ[k⟦X⟧] B,
      (∀ i, ψ (truncate k C t N (UhB.E k C t i)) = e i) ∧
      (∀ i, ψ (truncate k C t N (UhB.F k C t i)) = f i) ∧
      ∀ i, ψ (truncate k C t N (UhB.H k C t i)) = h i := by
  refine ⟨Ideal.Quotient.liftₐ (Hadic.powIdeal k (UhB k C t) N) (UhB.lift k C t e f h hr)
    fun a ha => ?_, ⟨UhB.lift_E _ _ _ hr, UhB.lift_F _ _ _ hr, UhB.lift_H _ _ _ hr⟩, fun ψ hψ => ?_⟩
  · obtain ⟨y, rfl⟩ := (Hadic.mem_powIdeal k _).1 ha
    rw [map_smul, hB]
  · have h1 : ψ.comp (truncate k C t N) = UhB.lift k C t e f h hr :=
      UhB.hom_ext (fun i => (hψ.1 i).trans (UhB.lift_E _ _ _ hr i).symm)
        (fun i => (hψ.2.1 i).trans (UhB.lift_F _ _ _ hr i).symm)
        fun i => (hψ.2.2 i).trans (UhB.lift_H _ _ _ hr i).symm
    refine AlgHom.ext fun x => ?_
    obtain ⟨u, rfl⟩ := truncate_surjective x
    exact DFunLike.congr_fun h1 u

/-- Value: the counit vanishes at the classes of the generators. -/
theorem truncationCounit_generator (i : I) :
    truncationCounit k C t N (truncate k C t N (UhB.E k C t i)) = 0 ∧
      truncationCounit k C t N (truncate k C t N (UhB.F k C t i)) = 0 ∧
      truncationCounit k C t N (truncate k C t N (UhB.H k C t i)) = 0 := by
  simp only [truncationCounit_truncate, UhB.counit, UhB.lift_E, UhB.lift_F, UhB.lift_H, map_zero,
    and_self]

/-- Property: the counit is the only algebra map that vanishes at the classes of the generators. -/
theorem eq_truncationCounit
    {ε : Truncation k C t N →ₐ[Hadic.TruncatedSeries k N] Hadic.TruncatedSeries k N}
    (hE : ∀ i, ε (truncate k C t N (UhB.E k C t i)) = 0)
    (hF : ∀ i, ε (truncate k C t N (UhB.F k C t i)) = 0)
    (hH : ∀ i, ε (truncate k C t N (UhB.H k C t i)) = 0) : ε = truncationCounit k C t N := by
  have _ := Hadic.isAdicComplete_of_pow_smul_eq_zero k N
    (Hadic.pow_smul_eq_zero_of_isScalarTower k N (M := Hadic.TruncatedSeries k N))
  have h : (ε.restrictScalars k⟦X⟧).comp (truncate k C t N) =
      ((truncationCounit k C t N).restrictScalars k⟦X⟧).comp (truncate k C t N) :=
    UhB.hom_ext (fun i => (hE i).trans (truncationCounit_generator i).1.symm)
      (fun i => (hF i).trans (truncationCounit_generator i).2.1.symm)
      fun i => (hH i).trans (truncationCounit_generator i).2.2.symm
  refine AlgHom.ext fun x => ?_
  obtain ⟨u, rfl⟩ := truncate_surjective x
  exact DFunLike.congr_fun h u

/-- Property: the law `(ε ⊗ id) Δ = id` of a counit, for the coproduct of the truncation. -/
theorem truncationCounit_comul (x : Truncation k C t N) :
    (truncationCounit k C t N).toLinearMap.rTensor (Truncation k C t N)
        (Hadic.Truncation.comul k N (UhB.comul k C t) x) =
      1 ⊗ₜ[Hadic.TruncatedSeries k N] x := by
  obtain ⟨u, rfl⟩ := truncate_surjective x
  exact Hadic.Truncation.counit_rTensor_comul_mk k N (UhB.isBialgebra k C t) u

end Published3.TruncationSanity
