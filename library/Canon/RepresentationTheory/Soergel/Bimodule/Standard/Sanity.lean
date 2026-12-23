import Canon.RepresentationTheory.Soergel.Bimodule.Standard
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis

universe u

open Module TensorProduct CategoryTheory MonoidalCategory

namespace CoxeterMatrix.Realization

variable {B : Type*} {M : CoxeterMatrix B} {k h : Type u} [CommRing k] [AddCommGroup h]
  [Module k h] [Module.Free k h] [Module.Finite k h] (P : M.Realization k h) {W : Type*} [Group W]
  (cs : CoxeterSystem M W)

local notation "𝓡" => SymmetricAlgebra k (Dual k h)
local notation "𝒜" => SymmetricAlgebra.evenGrading k (Dual k h)
local notation "ια" => SymmetricAlgebra.ι k (Dual k h)

/-- The element `f ∈ R` of `R_x[ν]`.
Catalogue: rt-con-standard-bimodule. -/
def ofPoly (x : W) (ν : ℤ) (f : 𝓡) : (P.gradedStandardBimodule cs x ν).bimod := f

/-- The object `x` of `StdBim₀`.
Catalogue: rt-def-ungraded-category-stdbim0. -/
abbrev stdBim0Obj (x : W) : P.StdBim0 cs := x

/-- The polynomial underlying an element of `R_x[ν]`.
Catalogue: rt-con-standard-bimodule. -/
def toPoly {x : W} {ν : ℤ} (m : (P.gradedStandardBimodule cs x ν).bimod) : 𝓡 := m

/-- `(a ⊗ op b) · f = a f x(b)` in `R_x[ν]`.
Catalogue: rt-con-standard-bimodule. -/
theorem smul_ofPoly (x : W) (ν : ℤ) (a b f : 𝓡) :
    (a ⊗ₜ[k] MulOpposite.op b) • P.ofPoly cs x ν f =
      P.ofPoly cs x ν (a * P.polyAction cs x b * f) :=
  rfl

/-- `1 ∈ W` acts trivially on `R`.
Catalogue: rt-con-standard-bimodule. -/
theorem polyAction_one' : P.polyAction cs 1 = AlgHom.id k 𝓡 := by
  apply SymmetricAlgebra.algHom_ext
  refine LinearMap.ext fun φ ↦ ?_
  show P.polyAction cs 1 (ια φ) = ια φ
  simp only [polyAction, SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply, inv_one, map_one]
  exact congrArg _ (LinearMap.ext fun v ↦ rfl)

/-- The action on `R` is a left action.
Catalogue: rt-con-standard-bimodule. -/
theorem polyAction_mul' (w w' : W) :
    P.polyAction cs (w * w') = (P.polyAction cs w).comp (P.polyAction cs w') := by
  apply SymmetricAlgebra.algHom_ext
  refine LinearMap.ext fun φ ↦ ?_
  show P.polyAction cs (w * w') (ια φ) = P.polyAction cs w (P.polyAction cs w' (ια φ))
  simp only [polyAction, SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply]
  congr 1
  refine LinearMap.ext fun v ↦ ?_
  simp only [mul_inv_rev, map_mul, LinearMap.dualMap_apply, End.mul_apply]

/-- `s (s f) = f`.
Catalogue: rt-con-standard-bimodule. -/
theorem polyAction_simple_simple (s : B) (r : 𝓡) :
    P.polyAction cs (cs.simple s) (P.polyAction cs (cs.simple s) r) = r := by
  rw [← AlgHom.comp_apply, ← polyAction_mul', cs.simple_mul_simple_self, polyAction_one',
    AlgHom.id_apply]

/-- `s · α_s = -α_s`.
Catalogue: rt-con-standard-bimodule. -/
theorem polyAction_simple_root' (s : B) :
    P.polyAction cs (cs.simple s) (ια (P.root s)) = -ια (P.root s) := by
  simp only [polyAction, SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply,
    CoxeterSystem.inv_simple, representation_simple]
  rw [← map_neg]
  congr 1
  ext v
  rw [LinearMap.dualMap_apply, Module.preReflection_apply, map_sub, map_smul, P.root_coroot,
    smul_eq_mul, LinearMap.neg_apply]
  ring

/-- Every element of `R_x` is supported on `Gr(x)`: `Γ_A R_x = R_x` for `x ∈ A`.
Catalogue: rt-def-filtered-object. -/
theorem supportSubmodule_standardBimodule' (x : W) (A : Set W) (hx : x ∈ A) :
    P.supportSubmodule cs (P.StandardBimodule cs x) A = ⊤ := by
  refine eq_top_iff.2 fun m _ ↦ ?_
  have hker : (RingHom.ker (Algebra.TensorProduct.productMap (AlgHom.id k 𝓡)
      (P.polyAction cs x)) : Set (𝓡 ⊗[k] 𝓡)) ⊆
      Ideal.torsionOf (𝓡 ⊗[k] 𝓡) (P.StandardBimodule cs x) m := fun r hr ↦ by
    rw [SetLike.mem_coe, RingHom.mem_ker] at hr
    rw [SetLike.mem_coe, Ideal.mem_torsionOf_iff]
    change Algebra.TensorProduct.productMap (AlgHom.id k 𝓡) (P.polyAction cs x) r *
      (show 𝓡 from m) = 0
    rw [hr, zero_mul]
  refine (PrimeSpectrum.zeroLocus_anti_mono hker).trans ?_
  unfold graphLocus
  exact Set.subset_biUnion_of_mem (u := fun y ↦ PrimeSpectrum.zeroLocus (RingHom.ker
    (Algebra.TensorProduct.productMap (AlgHom.id k 𝓡) (P.polyAction cs y)) : Set (𝓡 ⊗[k] 𝓡))) hx

omit [Module.Free k h] [Module.Finite k h] in
/-- `𝔥^*` sits in degree 2 of `R`.
Catalogue: rt-con-standard-bimodule. -/
theorem ι_mem_evenGrading_two (φ : Dual k h) : ια φ ∈ 𝒜 2 := by
  rw [SymmetricAlgebra.evenGrading, if_pos ⟨by norm_num, 1, rfl⟩,
    show (2 : ℤ).toNat / 2 = 1 from rfl, pow_one]
  exact LinearMap.mem_range_self _ φ

omit [Module.Free k h] [Module.Finite k h] in
/-- `R` has nothing in degree 1.
Catalogue: rt-con-standard-bimodule. -/
theorem evenGrading_one : 𝒜 1 = ⊥ := by
  rw [SymmetricAlgebra.evenGrading, if_neg (by decide)]

/-- In `R_x[ν]` the generator `1` has degree `-ν` (`M[ν]^i = M^{i+ν}`).
Catalogue: rt-con-standard-bimodule. -/
theorem one_mem_gradedStandardBimodule (x : W) (ν : ℤ) :
    P.ofPoly cs x ν 1 ∈ (P.gradedStandardBimodule cs x ν).grading (-ν) := by
  change (1 : 𝓡) ∈ 𝒜 (-ν + ν)
  rw [neg_add_cancel]
  exact SetLike.one_mem_graded _

/-- The right action on `R_s` is twisted: `1 · α_s = s(α_s) = -α_s`.
Catalogue: rt-con-standard-bimodule. -/
theorem tmul_op_root_smul_one (s : B) :
    ((1 : 𝓡) ⊗ₜ[k] MulOpposite.op (ια (P.root s)) • P.ofPoly cs (cs.simple s) 0 1) =
      P.ofPoly cs (cs.simple s) 0 (-ια (P.root s)) := by
  change 1 * P.polyAction cs (cs.simple s) (ια (P.root s)) * 1 = -ια (P.root s)
  rw [polyAction_simple_root', one_mul, mul_one]

/-- `StdBim₀` is the 2-groupoid: there is no nonzero degree-0 map `R_s → R_1` (`2 ≠ 0`, `k` a
domain).
Catalogue: rt-def-ungraded-category-stdbim0. -/
theorem stdBim0_hom_simple_one [IsDomain k] (h2 : (2 : k) ≠ 0) (s : B)
    (f : P.stdBim0Obj cs (cs.simple s) ⟶ P.stdBim0Obj cs 1) (m : 𝓡) :
    P.toPoly cs (f.hom.hom.hom (P.ofPoly cs (cs.simple s) 0 m)) = 0 := by
  set φ := f.hom.hom.hom
  set c := P.toPoly cs (φ (P.ofPoly cs (cs.simple s) 0 1))
  have hcφ : φ (P.ofPoly cs (cs.simple s) 0 1) = P.ofPoly cs 1 0 c := rfl
  have hc : c ∈ (1 : Submodule k 𝓡) := by
    have h0 : c ∈ 𝒜 (0 + 0) := f.hom.map_mem (i := 0) (m := P.ofPoly cs (cs.simple s) 0 1)
      (by change (1 : 𝓡) ∈ 𝒜 0; exact SetLike.one_mem_graded 𝒜)
    rwa [add_zero, SymmetricAlgebra.evenGrading, if_pos ⟨le_rfl, 0, rfl⟩,
      show (0 : ℤ).toNat / 2 = 0 from rfl, pow_zero] at h0
  obtain ⟨a, ha⟩ := Submodule.mem_one.1 hc
  have key : ∀ n : 𝓡, φ (P.ofPoly cs (cs.simple s) 0 n) = P.ofPoly cs 1 0 (n * c) := fun n ↦ by
    have h1 := φ.map_smul (n ⊗ₜ[k] MulOpposite.op (1 : 𝓡)) (P.ofPoly cs (cs.simple s) 0 1)
    rw [smul_ofPoly, hcφ, smul_ofPoly] at h1
    simp only [map_one, mul_one] at h1
    exact h1
  have htw := φ.map_smul ((1 : 𝓡) ⊗ₜ[k] MulOpposite.op (ια (P.root s)))
    (P.ofPoly cs (cs.simple s) 0 1)
  rw [smul_ofPoly, hcφ, smul_ofPoly, key] at htw
  have htw' : 1 * P.polyAction cs (cs.simple s) (ια (P.root s)) * 1 * c =
      1 * P.polyAction cs 1 (ια (P.root s)) * c := htw
  rw [polyAction_simple_root', polyAction_one', AlgHom.id_apply] at htw'
  simp only [one_mul, mul_one] at htw'
  rw [← ha] at htw'
  let ev : 𝓡 →ₐ[k] k := SymmetricAlgebra.lift (Module.Dual.eval k h (P.coroot s))
  have hev : ev (ια (P.root s)) = 2 := by
    simp only [ev, SymmetricAlgebra.lift_ι_apply, Module.Dual.eval_apply, P.root_coroot]
  have he := congrArg ev htw'
  rw [map_mul, map_mul, map_neg, hev, AlgHom.commutes, Algebra.algebraMap_self,
    RingHom.id_apply] at he
  have h4 : (2 : k) * (2 * a) = 0 := by
    calc (2 : k) * (2 * a) = 2 * a - -2 * a := by ring
      _ = 0 := by rw [he, sub_self]
  have ha0 : a = 0 := by
    rcases mul_eq_zero.1 h4 with h | h
    · exact absurd h h2
    · exact (mul_eq_zero.1 h).resolve_left h2
  rw [key m]
  change m * c = 0
  rw [← ha, ha0, map_zero, mul_zero]

/-- `End_{StdBim₀}(x) = k`: every degree-0 endomorphism of `R_x` is multiplication by a scalar.
Catalogue: rt-def-ungraded-category-stdbim0. -/
theorem stdBim0_end_eq_scalar (x : W) (f : P.stdBim0Obj cs x ⟶ P.stdBim0Obj cs x) :
    ∃ c : k, ∀ m : 𝓡,
      P.toPoly cs (f.hom.hom.hom (P.ofPoly cs x 0 m)) = algebraMap k 𝓡 c * m := by
  set φ := f.hom.hom.hom
  set c := P.toPoly cs (φ (P.ofPoly cs x 0 1))
  have hcφ : φ (P.ofPoly cs x 0 1) = P.ofPoly cs x 0 c := rfl
  have hc : c ∈ (1 : Submodule k 𝓡) := by
    have h0 : c ∈ 𝒜 (0 + 0) := f.hom.map_mem (i := 0) (m := P.ofPoly cs x 0 1)
      (by change (1 : 𝓡) ∈ 𝒜 0; exact SetLike.one_mem_graded 𝒜)
    rwa [add_zero, SymmetricAlgebra.evenGrading, if_pos ⟨le_rfl, 0, rfl⟩,
      show (0 : ℤ).toNat / 2 = 0 from rfl, pow_zero] at h0
  obtain ⟨a, ha⟩ := Submodule.mem_one.1 hc
  refine ⟨a, fun m ↦ ?_⟩
  have h1 := φ.map_smul (m ⊗ₜ[k] MulOpposite.op (1 : 𝓡)) (P.ofPoly cs x 0 1)
  rw [smul_ofPoly, hcφ, smul_ofPoly] at h1
  simp only [map_one, mul_one] at h1
  rw [h1]
  change m * c = algebraMap k 𝓡 a * m
  rw [← ha, mul_comm]

/-- In `R_s ∈ BimodCat k R` the right action is twisted: `1 · α_s = s(α_s) = -α_s`.
Catalogue: rt-con-standard-bimodule. -/
theorem standardBimod_rightAct_root (s : B) :
    BimodCat.rightAct (P.standardBimod cs (cs.simple s)) (MulOpposite.op (ια (P.root s)))
      (P.ofPoly cs (cs.simple s) 0 1) = P.ofPoly cs (cs.simple s) 0 (-ια (P.root s)) := by
  change 1 * P.polyAction cs (cs.simple s) (ια (P.root s)) * 1 = -ια (P.root s)
  rw [polyAction_simple_root', one_mul, mul_one]

/-- The empty expression gives the unit `R`.
Catalogue: rt-con-standard-bimodule. -/
theorem exprBimod_nil : P.exprBimod cs [] = 𝟙_ (BimodCat k 𝓡) :=
  rfl

/-- `R_{(s, t)} = R_s ⊗ (R_t ⊗ R)`: the letters are tensored left to right.
Catalogue: rt-con-standard-bimodule. -/
theorem exprBimod_pair (s t : B) :
    P.exprBimod cs [s, t] =
      P.standardBimod cs (cs.simple s) ⊗ (P.standardBimod cs (cs.simple t) ⊗ 𝟙_ (BimodCat k 𝓡)) :=
  rfl

/-- `Δ_s = R_s[-1]` has its generator in degree `1`.
Catalogue: rt-def-standard-object-x. -/
theorem one_mem_standardObject_simple (s : B) :
    P.ofPoly cs (cs.simple s) (-(cs.length (cs.simple s) : ℤ)) 1 ∈
      (P.standardObject cs (cs.simple s)).grading 1 := by
  change (1 : 𝓡) ∈ 𝒜 (1 + -((cs.length (cs.simple s) : ℕ) : ℤ))
  rw [cs.length_simple, Nat.cast_one, add_neg_cancel]
  exact SetLike.one_mem_graded _

/-- `∇_s = R_s[1]` has its generator in degree `-1`.
Catalogue: rt-def-costandard-object-x. -/
theorem one_mem_costandardObject_simple (s : B) :
    P.ofPoly cs (cs.simple s) (cs.length (cs.simple s)) 1 ∈
      (P.costandardObject cs (cs.simple s)).grading (-1) := by
  change (1 : 𝓡) ∈ 𝒜 (-1 + ((cs.length (cs.simple s) : ℕ) : ℤ))
  rw [cs.length_simple, Nat.cast_one, neg_add_cancel]
  exact SetLike.one_mem_graded _

/-- `Δ_1 = ∇_1 = R_1` (`ℓ(1) = 0`).
Catalogue: rt-def-costandard-object-x. -/
theorem standardObject_one_eq_costandardObject_one :
    P.standardObject cs 1 = P.costandardObject cs 1 := by
  simp only [standardObject, costandardObject, CoxeterSystem.length_one, Nat.cast_zero, neg_zero]

/-- `Γ^{≥i} R_x = R_x` when `i ≤ ℓ(x)`.
Catalogue: rt-def-filtered-object. -/
theorem gammaLengthGE_standardBimodule (x : W) (i : ℤ) (hi : i ≤ cs.length x) :
    P.gammaLengthGE cs (P.StandardBimodule cs x) i = ⊤ :=
  P.supportSubmodule_standardBimodule' cs x _ hi

/-- `Γ^{≤i} R_x = R_x` when `ℓ(x) ≤ i`.
Catalogue: rt-def-filtered-object-2. -/
theorem gammaLengthLE_standardBimodule (x : W) (i : ℤ) (hi : (cs.length x : ℤ) ≤ i) :
    P.gammaLengthLE cs (P.StandardBimodule cs x) i = ⊤ :=
  P.supportSubmodule_standardBimodule' cs x _ hi

/-- A `Δ`-filtered bimodule has its `i`-th `Γ^{≥}`-subquotient a sum of `R_x[ν]`, `ℓ(x) = i`.
Catalogue: rt-def-filtered-object. -/
theorem IsDeltaFiltered.subquotient {G : GradedBimodule.{u, u} 𝒜}
    (hG : P.IsDeltaFiltered cs G) (i : ℤ) :
    P.IsStdSubquotient cs (N := G.commBimod) (fun d ↦ (G.grading d : Set G.bimod))
      (P.gammaLengthGE cs G.commBimod (i + 1)) (P.gammaLengthGE cs G.commBimod i)
      {x | (cs.length x : ℤ) = i} :=
  hG.2 i

/-- A `∇`-filtered bimodule has its `i`-th `Γ^{≤}`-subquotient a sum of `R_x[ν]`, `ℓ(x) = i`.
Catalogue: rt-def-filtered-object-2. -/
theorem IsNablaFiltered.subquotient {G : GradedBimodule.{u, u} 𝒜}
    (hG : P.IsNablaFiltered cs G) (i : ℤ) :
    P.IsStdSubquotient cs (N := G.commBimod) (fun d ↦ (G.grading d : Set G.bimod))
      (P.gammaLengthLE cs G.commBimod (i - 1)) (P.gammaLengthLE cs G.commBimod i)
      {x | (cs.length x : ℤ) = i} :=
  hG.2 i

/-- `f ↦ s(f)` is a degree-0 right `R`-linear map `R_s → R`, hence lies in `D(R_s)`.
Catalogue: rt-def-dual-r-bimodule. -/
theorem polyAction_mem_dual (s : B) :
    ((P.polyAction cs (cs.simple s)).toRingHom.toAddMonoidHom : Bimodule.AddDual (𝓡 ⊗[k] 𝓡) 𝓡
      (P.gradedStandardBimodule cs (cs.simple s) 0).commBimod) ∈
      (P.gradedStandardBimodule cs (cs.simple s) 0).dual := by
  refine Submodule.subset_span (show _ ∧ _ from ⟨fun r m ↦ ?_, 0, fun d m hm ↦ ?_⟩)
  · change P.polyAction cs (cs.simple s) (1 * P.polyAction cs (cs.simple s) r * (show 𝓡 from m)) =
      P.polyAction cs (cs.simple s) (show 𝓡 from m) * r
    rw [map_mul, map_mul, map_one, one_mul, polyAction_simple_simple, mul_comm]
  · have hr := (P.gradedStandardBimodule cs (cs.simple s) 0).isGrading.right_mem (i := d + 0)
      (j := 0) (r := (show 𝓡 from m))
      (m := P.ofPoly cs (cs.simple s) 0 1) hm
      (by change (1 : 𝓡) ∈ 𝒜 0; exact SetLike.one_mem_graded 𝒜)
    change 1 * P.polyAction cs (cs.simple s) (show 𝓡 from m) * 1 ∈ 𝒜 (0 + (d + 0) + 0) at hr
    rw [one_mul, mul_one, zero_add, add_zero, add_zero] at hr
    change P.polyAction cs (cs.simple s) (show 𝓡 from m) ∈ 𝒜 (d + 0)
    rw [add_zero]; exact hr

/-- Multiplication by `α ∈ 𝔥^*` is a degree-2 right `R`-linear map `R_1 → R`, hence in `D(R_1)`.
Catalogue: rt-def-dual-r-bimodule. -/
theorem mulLeft_mem_dual (φ : Dual k h) :
    (AddMonoidHom.mulLeft (ια φ) : Bimodule.AddDual (𝓡 ⊗[k] 𝓡) 𝓡
      (P.gradedStandardBimodule cs (1 : W) 0).commBimod) ∈
      (P.gradedStandardBimodule cs (1 : W) 0).dual := by
  refine Submodule.subset_span (show _ ∧ _ from ⟨fun r m ↦ ?_, 2, fun d m hm ↦ ?_⟩)
  · change ια φ * (1 * P.polyAction cs 1 r * (show 𝓡 from m)) = ια φ * (show 𝓡 from m) * r
    rw [polyAction_one', AlgHom.id_apply, one_mul]
    ring
  · have hm' : (show 𝓡 from m) ∈ 𝒜 (d + 0) := hm
    have := SetLike.mul_mem_graded (ι_mem_evenGrading_two φ) hm'
    rw [add_zero, add_comm] at this
    exact this

omit [Module.Free k h] [Module.Finite k h] in
/-- `DB` is the span of its pieces: `Hom^• = ⊕ₙ Hom^n`.
Catalogue: rt-def-dual-r-bimodule. -/
theorem dual_eq_span_dualPiece (G : GradedBimodule.{u, u} 𝒜) :
    G.dual = Submodule.span (𝓡 ⊗[k] 𝓡) (⋃ n, (G.dualPiece n : Set _)) := by
  refine congrArg _ (Set.ext fun f ↦ ?_)
  simp only [Set.mem_iUnion, SetLike.mem_coe]
  exact ⟨fun ⟨h1, n, h2⟩ ↦ ⟨n, h1, h2⟩, fun ⟨n, h1, h2⟩ ↦ ⟨h1, n, h2⟩⟩

/-- Multiplication by `α ∈ 𝔥^*` lies in the degree-2 piece `Hom^2` of `D(R_1)`.
Catalogue: rt-def-dual-r-bimodule. -/
theorem mulLeft_mem_dualPiece_two (φ : Dual k h) :
    (AddMonoidHom.mulLeft (ια φ) : Bimodule.AddDual (𝓡 ⊗[k] 𝓡) 𝓡
      (P.gradedStandardBimodule cs (1 : W) 0).commBimod) ∈
      (P.gradedStandardBimodule cs (1 : W) 0).dualPiece 2 := by
  refine ⟨fun r m ↦ ?_, fun d m hm ↦ ?_⟩
  · change ια φ * (1 * P.polyAction cs 1 r * (show 𝓡 from m)) = ια φ * (show 𝓡 from m) * r
    rw [polyAction_one', AlgHom.id_apply, one_mul]
    ring
  · have hm' : (show 𝓡 from m) ∈ 𝒜 (d + 0) := hm
    have := SetLike.mul_mem_graded (ι_mem_evenGrading_two φ) hm'
    rw [add_zero, add_comm] at this
    exact this

/-- `Γ^y R_x = 0` for `x ≠ y`.
Catalogue: rt-not-pointwise-truncations-y-b-y-b-y-b-special-bimodule. -/
theorem subsingleton_gammaPoint_standardBimodule (x y : W) (hxy : x ≠ y) :
    Subsingleton (P.gammaPoint cs (P.StandardBimodule cs x) y) := by
  have htop := P.supportSubmodule_standardBimodule' cs x {z | z ≠ y} hxy
  refine ⟨fun a b ↦ ?_⟩
  induction a using Submodule.Quotient.induction_on
  induction b using Submodule.Quotient.induction_on
  rw [Submodule.Quotient.eq, htop]
  exact Submodule.mem_top

/-- `Γ^≤_y R_x = 0` for `x < y`.
Catalogue: rt-not-pointwise-truncations-y-b-y-b-y-b-special-bimodule. -/
theorem gammaPointLE_standardBimodule_of_lt (x y : W) (hxy : cs.BruhatLE x y) (hne : x ≠ y) :
    P.gammaPointLE cs (P.StandardBimodule cs x) y = ⊥ := by
  have htop : P.gammaLT cs (P.StandardBimodule cs x) y = ⊤ :=
    P.supportSubmodule_standardBimodule' cs x _ ⟨hxy, hne⟩
  refine eq_bot_iff.2 ?_
  rintro _ ⟨v, -, rfl⟩
  rw [Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, htop]
  exact Submodule.mem_top

/-- `Γ^≥_y R_x = 0` for `y < x`.
Catalogue: rt-not-pointwise-truncations-y-b-y-b-y-b-special-bimodule. -/
theorem gammaPointGE_standardBimodule_of_lt (x y : W) (hyx : cs.BruhatLE y x) (hne : y ≠ x) :
    P.gammaPointGE cs (P.StandardBimodule cs x) y = ⊥ := by
  have htop : P.gammaGT cs (P.StandardBimodule cs x) y = ⊤ :=
    P.supportSubmodule_standardBimodule' cs x _ ⟨hyx, hne.symm⟩
  refine eq_bot_iff.2 ?_
  rintro _ ⟨v, -, rfl⟩
  rw [Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, htop]
  exact Submodule.mem_top

/-- `R_x` and `R_x[ν]` (via `commBimod`) are the same `R ⊗ R`-module.
Catalogue: rt-con-standard-bimodule. -/
noncomputable def stdToCommBimod (x : W) (ν : ℤ) :
    P.StandardBimodule cs x ≃ₗ[𝓡 ⊗[k] 𝓡] (P.gradedStandardBimodule cs x ν).commBimod where
  toFun m := m
  invFun m := m
  map_add' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  map_smul' r m := by
    have e : (Algebra.TensorProduct.productMap (AlgHom.id k 𝓡) (P.polyAction cs x)) =
        (Algebra.TensorProduct.productMap (AlgHom.id k 𝓡)
          ((P.polyAction cs x).comp (AlgEquiv.toOpposite k 𝓡).symm.toAlgHom)).comp
          (Algebra.TensorProduct.map (AlgHom.id k 𝓡) (AlgEquiv.toOpposite k 𝓡).toAlgHom) :=
      Algebra.TensorProduct.ext' fun _ _ ↦ rfl
    change Algebra.TensorProduct.productMap (AlgHom.id k 𝓡) (P.polyAction cs x) r *
      (show 𝓡 from m) = _
    rw [e]; rfl

/-- The one-summand decomposition `R_x[ν] ≅ R_x[ν]`: `R_x[ν] ∈ StdBim`.
Catalogue: rt-con-standard-bimodule. -/
noncomputable def stdDecompositionSelf (x : W) (ν : ℤ) :
    P.StdDecomposition cs (P.gradedStandardBimodule cs x ν).commBimod
      (fun d ↦ ((P.gradedStandardBimodule cs x ν).grading d :
        Set (P.gradedStandardBimodule cs x ν).bimod)) where
  n := 1
  x _ := x
  ν _ := ν
  equiv := (LinearEquiv.funUnique (Fin 1) (𝓡 ⊗[k] 𝓡) _).trans (P.stdToCommBimod cs x ν)
  map_piece d := by
    ext q
    constructor
    · rintro ⟨f, hf, rfl⟩; exact hf 0
    · intro hq
      exact ⟨fun _ ↦ q, fun _ ↦ hq, rfl⟩

/-- `R_x[ν]` has a one-summand decomposition whose summand is `R_x` with shift `ν`.
Catalogue: rt-con-standard-bimodule. -/
theorem exists_stdDecomposition_gradedStandardBimodule (x : W) (ν : ℤ) :
    ∃ D : P.StdDecomposition cs (P.gradedStandardBimodule cs x ν).commBimod
      (fun d ↦ ((P.gradedStandardBimodule cs x ν).grading d :
        Set (P.gradedStandardBimodule cs x ν).bimod)), D.n = 1 ∧ ∀ j, D.x j = x ∧ D.ν j = ν :=
  ⟨{ n := 1
     x := fun _ ↦ x
     ν := fun _ ↦ ν
     equiv := (LinearEquiv.funUnique (Fin 1) (𝓡 ⊗[k] 𝓡) _).trans (P.stdToCommBimod cs x ν)
     map_piece := fun d ↦ by
       ext q
       constructor
       · rintro ⟨f, hf, rfl⟩; exact hf 0
       · intro hq
         exact ⟨fun _ ↦ q, fun _ ↦ hq, rfl⟩ }, rfl, fun _ ↦ ⟨rfl, rfl⟩⟩

/-- The empty decomposition (`n = 0`) of a subsingleton module.
Catalogue: rt-con-standard-bimodule. -/
noncomputable def stdDecompositionOfSubsingleton {Q : Type*} [AddCommGroup Q]
    [Module (𝓡 ⊗[k] 𝓡) Q] [Subsingleton Q] (piece : ℤ → Set Q) (h0 : ∀ d, (0 : Q) ∈ piece d) :
    P.StdDecomposition cs Q piece where
  n := 0
  x := Fin.elim0
  ν := Fin.elim0
  equiv := LinearEquiv.ofSubsingleton _ _
  map_piece d := by
    ext q
    rw [Subsingleton.elim q 0]
    exact ⟨fun _ ↦ h0 d, fun _ ↦ ⟨0, fun j ↦ j.elim0, Subsingleton.elim _ _⟩⟩

/-- Degenerate case: a graded bimodule with subsingleton carrier lies in `StdBim` (empty sum).
Catalogue: rt-con-standard-bimodule. -/
theorem exists_stdDecomposition_of_subsingleton (G : GradedBimodule.{u, u} 𝒜)
    [Subsingleton G.bimod] :
    ∃ D : P.StdDecomposition cs G.commBimod (fun d ↦ (G.grading d : Set G.bimod)), D.n = 0 :=
  haveI : Subsingleton G.commBimod := ‹Subsingleton G.bimod›
  ⟨P.stdDecompositionOfSubsingleton cs _ fun d ↦ (G.grading d).zero_mem, rfl⟩

/-- A decomposition of `N` is one of the subquotient `V / (U ∩ V)` when `U = 0`, `V = N`.
Catalogue: rt-def-filtered-object. -/
noncomputable def StdDecomposition.subquotient {N : Type*} [AddCommGroup N]
    [Module (𝓡 ⊗[k] 𝓡) N] {g : ℤ → Set N} (D : P.StdDecomposition cs N g)
    (U V : Submodule (𝓡 ⊗[k] 𝓡) N) (hU : U = ⊥) (hV : V = ⊤) :
    P.StdDecomposition cs (V.map U.mkQ) (subquotientPiece g U V) where
  n := D.n
  x := D.x
  ν := D.ν
  equiv := D.equiv.trans ((U.quotEquivOfEqBot hU).symm.trans ((LinearEquiv.ofTop ⊤ rfl).symm.trans
    (LinearEquiv.ofEq _ _ (by rw [hV, Submodule.map_top, Submodule.range_mkQ]))))
  map_piece d := by
    ext q
    constructor
    · rintro ⟨f, hf, rfl⟩
      refine ⟨D.equiv f, by rw [hV]; exact Submodule.mem_top, ?_, rfl⟩
      rw [← D.map_piece d]
      exact ⟨f, hf, rfl⟩
    · rintro ⟨v, -, hv, hq⟩
      rw [← D.map_piece d] at hv
      obtain ⟨f, hf, rfl⟩ := hv
      exact ⟨f, hf, Subtype.ext hq⟩

/-- The empty decomposition of `V / (U ∩ V)` when `V ≤ U`.
Catalogue: rt-def-filtered-object. -/
noncomputable def stdDecompositionSubquotientOfLE {N : Type*} [AddCommGroup N]
    [Module (𝓡 ⊗[k] 𝓡) N] (g : ℤ → Set N) (hg : ∀ d, (0 : N) ∈ g d)
    (U V : Submodule (𝓡 ⊗[k] 𝓡) N) (hVU : V ≤ U) :
    P.StdDecomposition cs (V.map U.mkQ) (subquotientPiece g U V) :=
  haveI : Subsingleton (V.map U.mkQ) := ⟨fun a b ↦ by
    obtain ⟨_, ⟨va, hva, rfl⟩⟩ := a
    obtain ⟨_, ⟨vb, hvb, rfl⟩⟩ := b
    refine Subtype.ext ?_
    change U.mkQ va = U.mkQ vb
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero U).2 (hVU hva),
      (Submodule.Quotient.mk_eq_zero U).2 (hVU hvb)]⟩
  P.stdDecompositionOfSubsingleton cs _ fun d ↦ ⟨0, zero_mem V, hg d, map_zero _⟩

/-- `V / (U ∩ V)` is a (empty) sum of standard bimodules when `V ≤ U`.
Catalogue: rt-def-filtered-object. -/
theorem isStdSubquotient_of_le {N : Type*} [AddCommGroup N] [Module (𝓡 ⊗[k] 𝓡) N]
    (g : ℤ → Set N) (hg : ∀ d, (0 : N) ∈ g d) (U V : Submodule (𝓡 ⊗[k] 𝓡) N) (hVU : V ≤ U)
    (S : Set W) : P.IsStdSubquotient cs g U V S :=
  ⟨P.stdDecompositionSubquotientOfLE cs g hg U V hVU, fun j ↦ j.elim0⟩

/-- `Γ_A` is monotone in `A`.
Catalogue: rt-def-filtered-object. -/
theorem supportSubmodule_mono (N : Type*) [AddCommGroup N] [Module (𝓡 ⊗[k] 𝓡) N] {A A' : Set W}
    (hA : A ⊆ A') : P.supportSubmodule cs N A ≤ P.supportSubmodule cs N A' :=
  fun _ hn ↦ hn.trans (Set.biUnion_subset_biUnion_left hA)

/-- `Γ_∅ N = 0`.
Catalogue: rt-def-filtered-object. -/
theorem supportSubmodule_eq_bot_of_eq_empty (N : Type*) [AddCommGroup N] [Module (𝓡 ⊗[k] 𝓡) N] {A : Set W}
    (hA : A = ∅) : P.supportSubmodule cs N A = ⊥ := by
  refine eq_bot_iff.2 fun n hn ↦ ?_
  have he : PrimeSpectrum.zeroLocus (Ideal.torsionOf (𝓡 ⊗[k] 𝓡) N n : Set (𝓡 ⊗[k] 𝓡)) = ∅ :=
    Set.subset_empty_iff.1 (hn.trans fun p hp ↦ by
      rw [graphLocus, Set.mem_iUnion₂] at hp
      obtain ⟨x, hx, -⟩ := hp
      rw [hA] at hx
      exact absurd hx (Set.notMem_empty x))
  have h1 := (Ideal.eq_top_iff_one _).1 (PrimeSpectrum.zeroLocus_empty_iff_eq_top.1 he)
  rw [Ideal.mem_torsionOf_iff, one_smul] at h1
  exact (Submodule.mem_bot _).2 h1

/-- `Γ_A` of `R_x[ν]` (via `commBimod`) is `Γ_A` of `R_x`.
Catalogue: rt-def-filtered-object. -/
theorem mem_supportSubmodule_commBimod_iff (x : W) (ν : ℤ) (A : Set W)
    (m : (P.gradedStandardBimodule cs x ν).commBimod) :
    m ∈ P.supportSubmodule cs (P.gradedStandardBimodule cs x ν).commBimod A ↔
      (P.stdToCommBimod cs x ν).symm m ∈ P.supportSubmodule cs (P.StandardBimodule cs x) A := by
  have ht : Ideal.torsionOf (𝓡 ⊗[k] 𝓡) _ m = Ideal.torsionOf (𝓡 ⊗[k] 𝓡)
      (P.StandardBimodule cs x) ((P.stdToCommBimod cs x ν).symm m) := by
    ext r
    rw [Ideal.mem_torsionOf_iff, Ideal.mem_torsionOf_iff, ← map_smul,
      LinearEquiv.map_eq_zero_iff]
  change PrimeSpectrum.zeroLocus _ ⊆ _ ↔ PrimeSpectrum.zeroLocus _ ⊆ _
  rw [ht]

/-- `Γ_A R_x[ν] = R_x[ν]` for `x ∈ A`.
Catalogue: rt-def-filtered-object. -/
theorem supportSubmodule_commBimod_eq_top (x : W) (ν : ℤ) {A : Set W} (hx : x ∈ A) :
    P.supportSubmodule cs (P.gradedStandardBimodule cs x ν).commBimod A = ⊤ :=
  eq_top_iff.2 fun m _ ↦ (P.mem_supportSubmodule_commBimod_iff cs x ν A m).2
    ((P.supportSubmodule_standardBimodule' cs x A hx).symm ▸ Submodule.mem_top)

/-- `Γ_A R_x[ν] = 0` when `Γ_A R_x = 0`.
Catalogue: rt-def-filtered-object. -/
theorem supportSubmodule_commBimod_eq_bot (x : W) (ν : ℤ) {A : Set W}
    (h : P.supportSubmodule cs (P.StandardBimodule cs x) A = ⊥) :
    P.supportSubmodule cs (P.gradedStandardBimodule cs x ν).commBimod A = ⊥ := by
  refine eq_bot_iff.2 fun m hm ↦ ?_
  have h' := (P.mem_supportSubmodule_commBimod_iff cs x ν A m).1 hm
  rw [h, Submodule.mem_bot, LinearEquiv.map_eq_zero_iff] at h'
  exact (Submodule.mem_bot _).2 h'

/-- Degenerate case: a graded bimodule with subsingleton carrier is `Δ`-filtered.
Catalogue: rt-def-filtered-object. -/
theorem isDeltaFiltered_of_subsingleton (G : GradedBimodule.{u, u} 𝒜) [Subsingleton G.bimod] :
    P.IsDeltaFiltered cs G := by
  have : Subsingleton G.commBimod := ‹Subsingleton G.bimod›
  refine ⟨⟨∅, eq_top_iff.2 fun (m : G.commBimod) _ ↦ ?_⟩, fun i ↦ ?_⟩
  · rw [Subsingleton.elim m 0]; exact zero_mem _
  refine P.isStdSubquotient_of_le cs (N := G.commBimod) _ (fun d ↦ (G.grading d).zero_mem) _ _
    (fun (v : G.commBimod) _ ↦ ?_) _
  rw [Subsingleton.elim v 0]; exact zero_mem _

/-- Degenerate case: a graded bimodule with subsingleton carrier is `∇`-filtered.
Catalogue: rt-def-filtered-object-2. -/
theorem isNablaFiltered_of_subsingleton (G : GradedBimodule.{u, u} 𝒜) [Subsingleton G.bimod] :
    P.IsNablaFiltered cs G := by
  have : Subsingleton G.commBimod := ‹Subsingleton G.bimod›
  refine ⟨⟨∅, eq_top_iff.2 fun (m : G.commBimod) _ ↦ ?_⟩, fun i ↦ ?_⟩
  · rw [Subsingleton.elim m 0]; exact zero_mem _
  refine P.isStdSubquotient_of_le cs (N := G.commBimod) _ (fun d ↦ (G.grading d).zero_mem) _ _
    (fun (v : G.commBimod) _ ↦ ?_) _
  rw [Subsingleton.elim v 0]; exact zero_mem _

/-- The realization of `A₁` on `𝔥 = ℚ`: `α_s^∨ = 1`, `α_s = 2 · id`.
Catalogue: rt-con-standard-bimodule. -/
def a1Rat : (CoxeterMatrix.A 1).Realization ℚ ℚ where
  coroot _ := 1
  root _ := 2 • LinearMap.id
  root_coroot _ := by simp
  isLiftable i i' := by
    rw [Subsingleton.elim i' i, (CoxeterMatrix.A 1).diagonal i, pow_one]
    exact LinearMap.ext fun v ↦ Module.involutive_preReflection (by simp) v
  twoColorQuantum_eq_zero s t hst := (hst (Subsingleton.elim s t)).elim

/-- The Coxeter system `(S₂, {s})` of type `A₁`.
Catalogue: rt-con-standard-bimodule. -/
abbrev csA1 : CoxeterSystem (CoxeterMatrix.A 1) (CoxeterMatrix.A 1).Group :=
  (CoxeterMatrix.A 1).toCoxeterSystem

/-- The standard object `Δ_s = R_s[-ℓ(s)] = R_s[-1]` of type `A₁` over `ℚ`.
Catalogue: rt-def-standard-object-x. -/
noncomputable abbrev deltaSA1 : GradedBimodule (SymmetricAlgebra.evenGrading ℚ (Dual ℚ ℚ)) :=
  a1Rat.standardObject csA1 (csA1.simple 0)

/-- The graded pieces `Δ_sᵈ = R^{d-1}` of `Δ_s` (type `A₁`, `ℚ`), as sets.
Catalogue: rt-def-standard-object-x. -/
abbrev deltaSA1Piece (d : ℤ) : Set deltaSA1.bimod := (deltaSA1.grading d : Set deltaSA1.bimod)

/-- `Δ_s = R_s[-1] ∈ StdBim` for `A₁` over `ℚ`, `R = ℚ[α_s]`: the graded isomorphism
`R_s[-1] ≅ Δ_s` with one summand (`n = 1`, `x₀ = s`, `ν₀ = -1`).
Catalogue: rt-con-standard-bimodule. -/
noncomputable def stdDecompositionDeltaA1 :
    a1Rat.StdDecomposition csA1 deltaSA1.commBimod deltaSA1Piece :=
  a1Rat.stdDecompositionSelf _ _ _

/-- `Δ_s` as an object of `StdBim` (type `A₁`, `ℚ`).
Catalogue: rt-con-standard-bimodule. -/
noncomputable def deltaSA1StdBim : a1Rat.StdBim csA1 := ⟨deltaSA1, ⟨stdDecompositionDeltaA1⟩⟩

/-- The costandard object `∇_s = R_s[ℓ(s)] = R_s[1]` of type `A₁` over `ℚ`.
Catalogue: rt-def-costandard-object-x. -/
noncomputable abbrev nablaSA1 : GradedBimodule (SymmetricAlgebra.evenGrading ℚ (Dual ℚ ℚ)) :=
  a1Rat.costandardObject csA1 (csA1.simple 0)

/-- `W = {1, s}` in type `A₁`.
Catalogue: rt-def-filtered-object. -/
theorem csA1_eq_one_or_simple (w : (CoxeterMatrix.A 1).Group) : w = 1 ∨ w = csA1.simple 0 := by
  refine csA1.simple_induction_left (p := fun w ↦ w = 1 ∨ w = csA1.simple 0) w (Or.inl rfl)
    fun w i hw ↦ ?_
  rw [Subsingleton.elim i 0]
  rcases hw with rfl | rfl
  · exact Or.inr (mul_one _)
  · exact Or.inl (csA1.simple_mul_simple_self 0)

/-- Every element of `W` has length at most `1` in type `A₁`.
Catalogue: rt-def-filtered-object. -/
theorem csA1_length_le_one (w : (CoxeterMatrix.A 1).Group) : csA1.length w ≤ 1 := by
  rcases csA1_eq_one_or_simple w with rfl | rfl
  · rw [CoxeterSystem.length_one]; exact zero_le_one
  · rw [CoxeterSystem.length_simple]

/-- `Γ^{≤0} R_s = Γ_{{1}} R_s = 0` in type `A₁` over `ℚ`: `α_s ⊗ 1 - 1 ⊗ α_s` vanishes on `Gr(1)`
and acts on `R_s` by `2α_s`, a non-zero-divisor.
Catalogue: rt-def-filtered-object-2. -/
theorem supportSubmodule_standardBimodule_simple_lengthLE_zero :
    a1Rat.supportSubmodule csA1 (a1Rat.StandardBimodule csA1 (csA1.simple 0))
      {x | (csA1.length x : ℤ) ≤ 0} = ⊥ := by
  refine eq_bot_iff.2 fun m hm ↦ ?_
  set α := SymmetricAlgebra.ι ℚ (Dual ℚ ℚ) (a1Rat.root 0)
  have hsub : a1Rat.graphLocus csA1 {x | (csA1.length x : ℤ) ≤ 0} ⊆
      PrimeSpectrum.zeroLocus (RingHom.ker (Algebra.TensorProduct.productMap
        (AlgHom.id ℚ (SymmetricAlgebra ℚ (Dual ℚ ℚ))) (a1Rat.polyAction csA1 1)) : Set _) := by
    intro p hp
    rw [graphLocus, Set.mem_iUnion₂] at hp
    obtain ⟨x, hx, hp⟩ := hp
    change ((csA1.length x : ℕ) : ℤ) ≤ 0 at hx
    rwa [csA1.length_eq_zero_iff.1 (by omega : csA1.length x = 0)] at hp
  have hu : α ⊗ₜ[ℚ] 1 - 1 ⊗ₜ[ℚ] α ∈ RingHom.ker (Algebra.TensorProduct.productMap
      (AlgHom.id ℚ (SymmetricAlgebra ℚ (Dual ℚ ℚ))) (a1Rat.polyAction csA1 1)) := by
    rw [RingHom.mem_ker, map_sub, Algebra.TensorProduct.productMap_apply_tmul,
      Algebra.TensorProduct.productMap_apply_tmul, polyAction_one']
    simp only [AlgHom.id_apply, mul_one, one_mul, sub_self]
  obtain ⟨n, hn⟩ := (PrimeSpectrum.zeroLocus_subset_zeroLocus_iff _ _).1 (hm.trans hsub) hu
  rw [Ideal.mem_torsionOf_iff] at hn
  change Algebra.TensorProduct.productMap (AlgHom.id ℚ _) (a1Rat.polyAction csA1 (csA1.simple 0))
    ((α ⊗ₜ[ℚ] 1 - 1 ⊗ₜ[ℚ] α) ^ n) * (show SymmetricAlgebra ℚ (Dual ℚ ℚ) from m) = 0 at hn
  have hs : a1Rat.polyAction csA1 (csA1.simple 0) α = -α := polyAction_simple_root' a1Rat csA1 0
  rw [map_pow, map_sub, Algebra.TensorProduct.productMap_apply_tmul,
    Algebra.TensorProduct.productMap_apply_tmul, hs] at hn
  simp only [map_one, AlgHom.id_apply, mul_one, one_mul, sub_neg_eq_add] at hn
  have hα : α + α ≠ 0 := by
    intro h0
    have h2 := congrArg (SymmetricAlgebra.lift (Module.Dual.eval ℚ ℚ (a1Rat.coroot 0))) h0
    simp only [map_add, map_zero, α, SymmetricAlgebra.lift_ι_apply, Module.Dual.eval_apply,
      a1Rat.root_coroot] at h2
    norm_num at h2
  exact (Submodule.mem_bot _).2 ((mul_eq_zero.1 hn).resolve_left (pow_ne_zero n hα))

/-- `Γ^{≥i} R_s[ν] = R_s[ν]` for `i ≤ 1` in type `A₁`.
Catalogue: rt-def-filtered-object. -/
theorem gammaLengthGE_simpleA1_eq_top (ν : ℤ) {i : ℤ} (hi : i ≤ 1) :
    a1Rat.gammaLengthGE csA1 (a1Rat.gradedStandardBimodule csA1 (csA1.simple 0) ν).commBimod i =
      ⊤ :=
  a1Rat.supportSubmodule_commBimod_eq_top csA1 _ ν
    (show i ≤ ((csA1.length (csA1.simple 0) : ℕ) : ℤ) by rw [csA1.length_simple]; exact_mod_cast hi)

/-- `Γ^{≥i} N = 0` for `i ≥ 2` in type `A₁` (no element has length `≥ 2`).
Catalogue: rt-def-filtered-object. -/
theorem gammaLengthGE_A1_eq_bot (N : Type*) [AddCommGroup N]
    [Module (SymmetricAlgebra ℚ (Dual ℚ ℚ) ⊗[ℚ] SymmetricAlgebra ℚ (Dual ℚ ℚ)) N] {i : ℤ}
    (hi : 2 ≤ i) : a1Rat.gammaLengthGE csA1 N i = ⊥ :=
  a1Rat.supportSubmodule_eq_bot_of_eq_empty csA1 N (Set.eq_empty_of_forall_notMem fun x hx ↦ by
    have := csA1_length_le_one x
    change i ≤ ((csA1.length x : ℕ) : ℤ) at hx
    omega)

/-- `Γ^{≤i} R_s[ν] = R_s[ν]` for `i ≥ 1` in type `A₁`.
Catalogue: rt-def-filtered-object-2. -/
theorem gammaLengthLE_simpleA1_eq_top (ν : ℤ) {i : ℤ} (hi : 1 ≤ i) :
    a1Rat.gammaLengthLE csA1 (a1Rat.gradedStandardBimodule csA1 (csA1.simple 0) ν).commBimod i =
      ⊤ :=
  a1Rat.supportSubmodule_commBimod_eq_top csA1 _ ν
    (show ((csA1.length (csA1.simple 0) : ℕ) : ℤ) ≤ i by rw [csA1.length_simple]; exact_mod_cast hi)

/-- `Γ^{≤i} R_s[ν] = 0` for `i ≤ 0` in type `A₁` over `ℚ`.
Catalogue: rt-def-filtered-object-2. -/
theorem gammaLengthLE_simpleA1_eq_bot (ν : ℤ) {i : ℤ} (hi : i ≤ 0) :
    a1Rat.gammaLengthLE csA1 (a1Rat.gradedStandardBimodule csA1 (csA1.simple 0) ν).commBimod i =
      ⊥ :=
  eq_bot_iff.2 ((a1Rat.supportSubmodule_mono csA1 _ fun x (hx : (csA1.length x : ℤ) ≤ i) ↦
    (show (csA1.length x : ℤ) ≤ 0 by omega)).trans (a1Rat.supportSubmodule_commBimod_eq_bot csA1 _ ν
      supportSubmodule_standardBimodule_simple_lengthLE_zero).le)

/-- `(Δ_s : Δ_s[ν]) = 0` for `ν ≠ 0` (type `A₁`, `ℚ`): `Δ_s` itself is `R_s[-1] = Δ_s[0]`.
Catalogue: rt-def-standard-object-x. -/
theorem standardMultiplicity_deltaSA1_of_ne (ν : ℤ) (hν : ν ≠ 0) :
    a1Rat.standardMultiplicity csA1 deltaSA1 (csA1.simple 0) ν = 0 := by
  obtain ⟨D, -, hD⟩ := a1Rat.exists_stdDecomposition_gradedStandardBimodule csA1 (csA1.simple 0)
    (-(csA1.length (csA1.simple 0) : ℤ))
  apply Nat.eq_zero_of_le_zero
  apply Nat.sInf_le
  refine ⟨StdDecomposition.subquotient a1Rat csA1 D _ _ (gammaLengthGE_A1_eq_bot _ ?_)
    (gammaLengthGE_simpleA1_eq_top _ ?_), ?_⟩
  · rw [csA1.length_simple]; norm_num
  · rw [csA1.length_simple]; norm_num
  · refine (Nat.card_eq_zero.2 (Or.inl ⟨fun ⟨j, hj⟩ ↦ ?_⟩)).symm
    have hj2 : D.ν j = _ := hj.2
    rw [(hD j).2, csA1.length_simple] at hj2
    omega

/-- `(∇_s : ∇_s[ν]) = 0` for `ν ≠ 0` (type `A₁`, `ℚ`): `∇_s` itself is `R_s[1] = ∇_s[0]`.
Catalogue: rt-def-costandard-object-x. -/
theorem costandardMultiplicity_nablaSA1_of_ne (ν : ℤ) (hν : ν ≠ 0) :
    a1Rat.costandardMultiplicity csA1 nablaSA1 (csA1.simple 0) ν = 0 := by
  obtain ⟨D, -, hD⟩ := a1Rat.exists_stdDecomposition_gradedStandardBimodule csA1 (csA1.simple 0)
    (csA1.length (csA1.simple 0) : ℤ)
  apply Nat.eq_zero_of_le_zero
  apply Nat.sInf_le
  refine ⟨StdDecomposition.subquotient a1Rat csA1 D _ _ (gammaLengthLE_simpleA1_eq_bot _ ?_)
    (gammaLengthLE_simpleA1_eq_top _ ?_), ?_⟩
  · rw [csA1.length_simple]; norm_num
  · rw [csA1.length_simple]; norm_num
  · refine (Nat.card_eq_zero.2 (Or.inl ⟨fun ⟨j, hj⟩ ↦ ?_⟩)).symm
    have hj2 : D.ν j = _ := hj.2
    rw [(hD j).2, csA1.length_simple] at hj2
    omega

/-- `Δ_s ∈ F_Δ` (type `A₁`, `ℚ`): `Γ^{≥1} Δ_s = Δ_s`, `Γ^{≥2} Δ_s = 0`.
Catalogue: rt-def-filtered-object. -/
theorem deltaSA1_isDeltaFiltered : a1Rat.IsDeltaFiltered csA1 deltaSA1 := by
  refine ⟨⟨{csA1.simple 0}, a1Rat.supportSubmodule_commBimod_eq_top csA1 _ _
    (Finset.mem_coe.2 (Finset.mem_singleton_self _))⟩, fun i ↦ ?_⟩
  have hg : ∀ d, (0 : deltaSA1.commBimod) ∈ (deltaSA1.grading d : Set deltaSA1.bimod) :=
    fun d ↦ (deltaSA1.grading d).zero_mem
  rcases lt_trichotomy i 1 with hi | rfl | hi
  · refine a1Rat.isStdSubquotient_of_le csA1 _ hg _ _ ?_ _
    exact le_top.trans_eq (gammaLengthGE_simpleA1_eq_top _ (by omega : i + 1 ≤ 1)).symm
  · obtain ⟨D, -, hD⟩ := a1Rat.exists_stdDecomposition_gradedStandardBimodule csA1
      (csA1.simple 0) (-(csA1.length (csA1.simple 0) : ℤ))
    refine ⟨StdDecomposition.subquotient a1Rat csA1 D _ _ (gammaLengthGE_A1_eq_bot _ le_rfl)
      (gammaLengthGE_simpleA1_eq_top _ le_rfl), fun j ↦ ?_⟩
    change ((csA1.length (D.x j) : ℕ) : ℤ) = 1
    rw [(hD j).1, csA1.length_simple, Nat.cast_one]
  · refine a1Rat.isStdSubquotient_of_le csA1 _ hg _ _ ?_ _
    exact (gammaLengthGE_A1_eq_bot _ (by omega : 2 ≤ i)).trans_le bot_le

/-- `∇_s ∈ F_∇` (type `A₁`, `ℚ`): `Γ^{≤1} ∇_s = ∇_s`, `Γ^{≤0} ∇_s = 0`.
Catalogue: rt-def-filtered-object-2. -/
theorem nablaSA1_isNablaFiltered : a1Rat.IsNablaFiltered csA1 nablaSA1 := by
  refine ⟨⟨{csA1.simple 0}, a1Rat.supportSubmodule_commBimod_eq_top csA1 _ _
    (Finset.mem_coe.2 (Finset.mem_singleton_self _))⟩, fun i ↦ ?_⟩
  have hg : ∀ d, (0 : nablaSA1.commBimod) ∈ (nablaSA1.grading d : Set nablaSA1.bimod) :=
    fun d ↦ (nablaSA1.grading d).zero_mem
  rcases lt_trichotomy i 1 with hi | rfl | hi
  · refine a1Rat.isStdSubquotient_of_le csA1 _ hg _ _ ?_ _
    exact (gammaLengthLE_simpleA1_eq_bot _ (by omega : i ≤ 0)).trans_le bot_le
  · obtain ⟨D, -, hD⟩ := a1Rat.exists_stdDecomposition_gradedStandardBimodule csA1
      (csA1.simple 0) (csA1.length (csA1.simple 0) : ℤ)
    refine ⟨StdDecomposition.subquotient a1Rat csA1 D _ _
      (gammaLengthLE_simpleA1_eq_bot _ (by norm_num)) (gammaLengthLE_simpleA1_eq_top _ le_rfl),
      fun j ↦ ?_⟩
    change ((csA1.length (D.x j) : ℕ) : ℤ) = 1
    rw [(hD j).1, csA1.length_simple, Nat.cast_one]
  · refine a1Rat.isStdSubquotient_of_le csA1 _ hg _ _ ?_ _
    exact le_top.trans_eq (gammaLengthLE_simpleA1_eq_top _ (by omega : 1 ≤ i - 1)).symm

end CoxeterMatrix.Realization
