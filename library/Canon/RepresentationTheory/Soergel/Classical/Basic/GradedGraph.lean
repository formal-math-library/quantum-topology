import Canon.RepresentationTheory.Soergel.Classical.Basic
import Canon.RepresentationTheory.Soergel.Bimodule.Standard

universe u w₁ w₂

open Module TensorProduct

namespace CoxeterMatrix.Realization

variable {B : Type u} {M : CoxeterMatrix B} {k : Type w₁} {h : Type w₂} [CommRing k]
  [AddCommGroup h] [Module k h] [Module.Free k h] [Module.Finite k h] (P : M.Realization k h)
  {W : Type*} [Group W] (cs : CoxeterSystem M W)

local notation "𝓡" => SymmetricAlgebra k (Dual k h)
local notation "𝒜" => SymmetricAlgebra.evenGrading k (Dual k h)

omit [Module.Free k h] [Module.Finite k h] in
/-- The degree-`n` piece of `doubledGrading` is that of `evenGrading`, for `n : ℕ`.
See more: Soergel, *Kazhdan–Lusztig polynomials and indecomposable bimodules over polynomial
rings*, Notation 3.3.
Catalogue: rt-con-graded-r-bimodule-r-regular-functions-graph. -/
theorem doubledGrading_eq_evenGrading (n : ℕ) :
    SymmetricAlgebra.doubledGrading k (Dual k h) n = 𝒜 n := by
  rw [SymmetricAlgebra.doubledGrading, SymmetricAlgebra.evenGrading]
  by_cases hn : Even n
  · rw [if_pos hn, if_pos ⟨Int.natCast_nonneg n, (Int.even_coe_nat n).2 hn⟩, Int.toNat_natCast]
  · rw [if_neg hn, if_neg fun h' ↦ hn ((Int.even_coe_nat n).1 h'.2)]

/-- `x ∈ W` preserves degrees: `x(𝒜ᵢ) ⊆ 𝒜ᵢ`.
See more: Soergel, *Kazhdan–Lusztig polynomials and indecomposable bimodules over polynomial
rings*, Notation 3.3.
Catalogue: rt-con-graded-r-bimodule-r-regular-functions-graph. -/
theorem polyAction_mem_evenGrading (x : W) {i : ℤ} {r : 𝓡} (hr : r ∈ 𝒜 i) :
    P.polyAction cs x r ∈ 𝒜 i := by
  rw [SymmetricAlgebra.evenGrading] at hr ⊢
  split_ifs at hr ⊢
  · have hle : (LinearMap.range (SymmetricAlgebra.ι k (Dual k h))).map
        (P.polyAction cs x).toLinearMap ≤
          LinearMap.range (SymmetricAlgebra.ι k (Dual k h)) := by
      rintro _ ⟨_, ⟨φ, rfl⟩, rfl⟩
      simp only [AlgHom.toLinearMap_apply, polyAction, SymmetricAlgebra.lift_ι_apply,
        LinearMap.comp_apply, LinearMap.mem_range_self]
    have hm := Submodule.mem_map_of_mem (f := (P.polyAction cs x).toLinearMap) hr
    rw [Submodule.map_pow] at hm
    exact pow_le_pow_left' hle _ hm
  · rw [Submodule.mem_bot] at hr ⊢; rw [hr, map_zero]

/-- `f ⊗ g` with `f ∈ 𝒜ₐ`, `g ∈ 𝒜_b` lies in the degree-`(a + b)` piece of `R(A)`.
See more: Soergel, *Kazhdan–Lusztig polynomials and indecomposable bimodules over polynomial
rings*, Notation 3.3.
Catalogue: rt-con-graded-r-bimodule-r-regular-functions-graph. -/
theorem mk_tmul_mem_graphBimoduleGrading (A : Set W) {a b : ℤ} {f g : 𝓡} (hf : f ∈ 𝒜 a)
    (hg : g ∈ 𝒜 b) :
    (Ideal.Quotient.mk (P.graphIdeal cs A) (f ⊗ₜ[k] g) : P.graphBimodule cs A) ∈
      P.graphBimoduleGrading cs A (a + b) := by
  by_cases ha : 0 ≤ a
  · by_cases hb : 0 ≤ b
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le ha
      obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hb
      rw [← doubledGrading_eq_evenGrading] at hf hg
      exact AddSubgroup.subset_closure ⟨m, n, f, g, hf, hg, rfl, rfl⟩
    · rw [SymmetricAlgebra.evenGrading, if_neg fun h' ↦ hb h'.1, Submodule.mem_bot] at hg
      rw [hg, tmul_zero, map_zero]; exact zero_mem _
  · rw [SymmetricAlgebra.evenGrading, if_neg fun h' ↦ ha h'.1, Submodule.mem_bot] at hf
    rw [hf, zero_tmul, map_zero]; exact zero_mem _

/-- An element of the degree-`i` piece of `R(A)` lifts to `F ∈ R ⊗ R` with `f · x(g)` of degree
`i` for every `x ∈ W` (applied to `F`).
See more: Soergel, *Kazhdan–Lusztig polynomials and indecomposable bimodules over polynomial
rings*, Notation 3.3.
Catalogue: rt-con-graded-r-bimodule-r-regular-functions-graph. -/
theorem exists_lift_of_mem_graphBimoduleGrading (A : Set W) {i : ℤ} {m : P.graphBimodule cs A}
    (hm : m ∈ P.graphBimoduleGrading cs A i) :
    ∃ F : 𝓡 ⊗[k] 𝓡, (Ideal.Quotient.mk (P.graphIdeal cs A) F : P.graphBimodule cs A) = m ∧
      ∀ x : W, Algebra.TensorProduct.productMap (AlgHom.id k 𝓡) (P.polyAction cs x) F ∈ 𝒜 i := by
  induction hm using AddSubgroup.closure_induction with
  | mem m hm =>
    obtain ⟨a, b, f, g, hf, hg, hab, rfl⟩ := hm
    refine ⟨f ⊗ₜ[k] g, rfl, fun x ↦ ?_⟩
    rw [doubledGrading_eq_evenGrading] at hf hg
    rw [Algebra.TensorProduct.productMap_apply_tmul, AlgHom.id_apply, ← hab]
    exact SetLike.mul_mem_graded hf (P.polyAction_mem_evenGrading cs x hg)
  | zero => exact ⟨0, map_zero _, fun x ↦ by rw [map_zero]; exact zero_mem _⟩
  | add m n _ _ hm hn =>
    obtain ⟨F, hF, hF'⟩ := hm
    obtain ⟨G, hG, hG'⟩ := hn
    exact ⟨F + G, by rw [map_add, hF, hG]; rfl,
      fun x ↦ by rw [map_add]; exact add_mem (hF' x) (hG' x)⟩
  | neg m _ hm =>
    obtain ⟨F, hF, hF'⟩ := hm
    exact ⟨-F, by rw [map_neg, hF]; rfl, fun x ↦ by rw [map_neg]; exact neg_mem (hF' x)⟩

open Classical in
/-- Every element of `R(A)` is a sum of elements of the pieces.
See more: Soergel, *Kazhdan–Lusztig polynomials and indecomposable bimodules over polynomial
rings*, Notation 3.3.
Catalogue: rt-con-graded-r-bimodule-r-regular-functions-graph. -/
theorem graphBimoduleGrading_surjective (A : Set W) :
    Function.Surjective (DirectSum.coeAddMonoidHom (P.graphBimoduleGrading cs A)) := by
  obtain ⟨π, hπ⟩ : ∃ π : 𝓡 ⊗[k] 𝓡 →+ P.graphBimodule cs A,
      ∀ F, π F = Ideal.Quotient.mk (P.graphIdeal cs A) F :=
    ⟨{ toFun := fun F ↦ Ideal.Quotient.mk (P.graphIdeal cs A) F
       map_zero' := map_zero _
       map_add' := map_add _ }, fun _ ↦ rfl⟩
  intro m
  obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective m
  rw [← hπ F]
  induction F using TensorProduct.induction_on with
  | zero => exact ⟨0, by rw [map_zero, map_zero]⟩
  | add F G hF hG =>
    obtain ⟨x, hx⟩ := hF
    obtain ⟨y, hy⟩ := hG
    exact ⟨x + y, by rw [map_add, map_add, hx, hy]⟩
  | tmul f g =>
    have e : f ⊗ₜ[k] g = ∑ a ∈ (DirectSum.decompose 𝒜 f).support,
        ∑ b ∈ (DirectSum.decompose 𝒜 g).support,
          GradedRing.proj 𝒜 a f ⊗ₜ[k] GradedRing.proj 𝒜 b g := by
      conv_lhs => rw [← DirectSum.sum_support_decompose 𝒜 f,
        ← DirectSum.sum_support_decompose 𝒜 g]
      rw [sum_tmul]
      exact Finset.sum_congr rfl fun a _ ↦ by
        rw [tmul_sum]
        exact Finset.sum_congr rfl fun b _ ↦ by
          rw [GradedRing.proj_apply, GradedRing.proj_apply]
    have hp : ∀ (a : ℤ) (r : 𝓡), GradedRing.proj 𝒜 a r ∈ 𝒜 a := fun a r ↦ by
      rw [GradedRing.proj_apply]; exact SetLike.coe_mem _
    refine ⟨∑ a ∈ (DirectSum.decompose 𝒜 f).support, ∑ b ∈ (DirectSum.decompose 𝒜 g).support,
      DirectSum.of (fun i ↦ P.graphBimoduleGrading cs A i) (a + b)
        ⟨π (GradedRing.proj 𝒜 a f ⊗ₜ[k] GradedRing.proj 𝒜 b g), by
          rw [hπ]
          exact P.mk_tmul_mem_graphBimoduleGrading cs A (hp a f) (hp b g)⟩, ?_⟩
    refine (map_sum _ _ _).trans (Eq.trans ?_ (congrArg π e).symm)
    refine Eq.trans ?_ (map_sum π _ _).symm
    refine Finset.sum_congr rfl fun a _ ↦ (map_sum _ _ _).trans ?_
    refine Eq.trans ?_ (map_sum π _ _).symm
    exact Finset.sum_congr rfl fun b _ ↦ DirectSum.coeAddMonoidHom_of _ _ _

/-- The pieces of `R(A)` form an internal direct sum (the ideal of `Gr(A)` is homogeneous).
See more: Soergel, *Kazhdan–Lusztig polynomials and indecomposable bimodules over polynomial
rings*, Notation 3.3.
Catalogue: rt-con-graded-r-bimodule-r-regular-functions-graph. -/
theorem graphBimoduleGrading_isInternal (A : Set W) :
    DirectSum.IsInternal (P.graphBimoduleGrading cs A) := by
  classical
  constructor
  · rw [injective_iff_map_eq_zero]
    intro d hd
    choose F hF using fun i ↦ P.exists_lift_of_mem_graphBimoduleGrading cs A (d i).2
    rw [DirectSum.coeAddMonoidHom_eq_dfinsuppSum, DFinsupp.sum] at hd
    have hI : ∑ i ∈ d.support, F i ∈ P.graphIdeal cs A := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum]
      exact (Finset.sum_congr rfl fun i _ ↦ (hF i).1).trans hd
    refine DFinsupp.ext fun j ↦ ?_
    by_cases hj : j ∈ d.support
    · refine Subtype.ext ((hF j).1.symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 ?_))
      simp only [graphIdeal, Submodule.mem_iInf, RingHom.mem_ker] at hI ⊢
      intro x hx
      have h0 := congrArg (GradedRing.proj 𝒜 j) (hI x hx)
      rw [map_sum, map_sum, map_zero, Finset.sum_eq_single j] at h0
      · rwa [GradedRing.proj_apply, DirectSum.decompose_of_mem_same _ ((hF j).2 x)] at h0
      · intro i _ hij
        rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_ne _ ((hF i).2 x) hij]
      · exact fun h' ↦ (h' hj).elim
    · exact DFinsupp.notMem_support_iff.1 hj
  · exact P.graphBimoduleGrading_surjective cs A

/-- `c • [F] = [c F]` in `R(A) = (R ⊗ R)/I(Gr(A))`.
See more: Soergel, *Kazhdan–Lusztig polynomials and indecomposable bimodules over polynomial
rings*, Notation 3.3.
Catalogue: rt-con-graded-r-bimodule-r-regular-functions-graph. -/
theorem smul_mk_graphBimodule (A : Set W) (c F : 𝓡 ⊗[k] 𝓡) :
    c • (Ideal.Quotient.mk (P.graphIdeal cs A) F : P.graphBimodule cs A) =
      Ideal.Quotient.mk (P.graphIdeal cs A) (c * F) := by
  show (c • Ideal.Quotient.mk (P.graphIdeal cs A) F : (𝓡 ⊗[k] 𝓡) ⧸ P.graphIdeal cs A) = _
  rw [← Ideal.Quotient.mk_eq_mk, ← Submodule.Quotient.mk_smul, smul_eq_mul]; rfl

/-- The left action has degree zero on `R(A)`: `𝒜ᵢ · R(A)ⱼ ⊆ R(A)ᵢ₊ⱼ`.
See more: Soergel, *Kazhdan–Lusztig polynomials and indecomposable bimodules over polynomial
rings*, Notation 3.3.
Catalogue: rt-con-graded-r-bimodule-r-regular-functions-graph. -/
theorem tmul_one_smul_mem_graphBimoduleGrading (A : Set W) {i j : ℤ} {r : 𝓡}
    {m : P.graphBimodule cs A} (hr : r ∈ 𝒜 i) (hm : m ∈ P.graphBimoduleGrading cs A j) :
    (r ⊗ₜ[k] (1 : 𝓡)) • m ∈ P.graphBimoduleGrading cs A (i + j) := by
  induction hm using AddSubgroup.closure_induction with
  | mem m hm =>
    obtain ⟨a, b, f, g, hf, hg, hab, rfl⟩ := hm
    rw [doubledGrading_eq_evenGrading] at hf hg
    refine (P.smul_mk_graphBimodule cs A _ _).symm ▸ ?_
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← hab, ← add_assoc]
    exact P.mk_tmul_mem_graphBimoduleGrading cs A (SetLike.mul_mem_graded hr hf) hg
  | zero => rw [smul_zero]; exact zero_mem _
  | add m n _ _ hm hn => rw [smul_add]; exact add_mem hm hn
  | neg m _ hm => rw [smul_neg]; exact neg_mem hm

/-- The right action has degree zero on `R(A)`: `R(A)ⱼ · 𝒜ᵢ ⊆ R(A)ⱼ₊ᵢ`.
See more: Soergel, *Kazhdan–Lusztig polynomials and indecomposable bimodules over polynomial
rings*, Notation 3.3.
Catalogue: rt-con-graded-r-bimodule-r-regular-functions-graph. -/
theorem one_tmul_smul_mem_graphBimoduleGrading (A : Set W) {i j : ℤ} {r : 𝓡}
    {m : P.graphBimodule cs A} (hr : r ∈ 𝒜 i) (hm : m ∈ P.graphBimoduleGrading cs A j) :
    ((1 : 𝓡) ⊗ₜ[k] r) • m ∈ P.graphBimoduleGrading cs A (j + i) := by
  induction hm using AddSubgroup.closure_induction with
  | mem m hm =>
    obtain ⟨a, b, f, g, hf, hg, hab, rfl⟩ := hm
    rw [doubledGrading_eq_evenGrading] at hf hg
    refine (P.smul_mk_graphBimodule cs A _ _).symm ▸ ?_
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_comm r g, ← hab, add_assoc]
    exact P.mk_tmul_mem_graphBimoduleGrading cs A hf (SetLike.mul_mem_graded hg hr)
  | zero => rw [smul_zero]; exact zero_mem _
  | add m n _ _ hm hn => rw [smul_add]; exact add_mem hm hn
  | neg m _ hm => rw [smul_neg]; exact neg_mem hm

/-- See more: Soergel, *Kazhdan–Lusztig polynomials and indecomposable bimodules over polynomial
rings*, Notation 3.3.
Catalogue: rt-con-graded-r-bimodule-r-regular-functions-graph. -/
theorem isGrading_graphBimoduleGrading (A : Set W) :
    Bimodule.IsGrading 𝒜 ((ModuleCat.restrictScalars (Algebra.TensorProduct.map (AlgHom.id k 𝓡)
      (AlgEquiv.toOpposite k 𝓡).symm.toAlgHom).toRingHom).obj (P.graphBimodule cs A))
      (P.graphBimoduleGrading cs A) where
  isInternal := P.graphBimoduleGrading_isInternal cs A
  left_mem := fun {i j r m} hr hm ↦ by
    have e : (Algebra.TensorProduct.map (AlgHom.id k 𝓡)
        (AlgEquiv.toOpposite k 𝓡).symm.toAlgHom) (r ⊗ₜ[k] (1 : 𝓡ᵐᵒᵖ)) = r ⊗ₜ[k] (1 : 𝓡) := by
      rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one]
    have := P.tmul_one_smul_mem_graphBimoduleGrading cs A hr hm
    rw [← e] at this
    exact this
  right_mem := fun {i j r m} hr hm ↦ by
    have e : (Algebra.TensorProduct.map (AlgHom.id k 𝓡)
        (AlgEquiv.toOpposite k 𝓡).symm.toAlgHom) ((1 : 𝓡) ⊗ₜ[k] MulOpposite.op r) =
          (1 : 𝓡) ⊗ₜ[k] r := by
      rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]; rfl
    have := P.one_tmul_smul_mem_graphBimoduleGrading cs A hr hm
    rw [← e] at this
    exact this

/-- `R(A) = R(Gr(A))` as a graded `R`-bimodule, `Gr(A) = ⋃_{x ∈ A} {(xλ, λ)}`: the quotient
`graphBimodule` of `R ⊗ R` by the ideal of `Gr(A)` (`graphIdeal`), an `R ⊗ Rᵐᵒᵖ`-module through
`f ⊗ op g ↦ f ⊗ g`, with the pieces `graphBimoduleGrading` (`f ⊗ g` in degree `deg f + deg g`,
`𝔥^*` in degree two). Here `V = 𝔥` is the representation of a realization, `k` any commutative
ring and `A ⊆ W` any set; the source takes any finite-dimensional representation of any group over
an infinite field and `A` finite, where `graphIdeal` is the ideal of functions vanishing on `Gr(A)`.
Not claimed: finite generation on either side (the source's `R(A) ∈ R_V` for `A` finite).
See more: Soergel, *Kazhdan–Lusztig polynomials and indecomposable bimodules over polynomial
rings*, Notation 3.3.
Catalogue: rt-con-graded-r-bimodule-r-regular-functions-graph. -/
noncomputable def gradedGraphBimodule (A : Set W) : GradedBimodule.{max w₁ w₂, max w₁ w₂} 𝒜 where
  bimod := (ModuleCat.restrictScalars (Algebra.TensorProduct.map (AlgHom.id k 𝓡)
    (AlgEquiv.toOpposite k 𝓡).symm.toAlgHom).toRingHom).obj (P.graphBimodule cs A)
  grading := P.graphBimoduleGrading cs A
  isGrading := P.isGrading_graphBimoduleGrading cs A

end CoxeterMatrix.Realization
