import Canon.RepresentationTheory.Smooth.NilpotentOrbit
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.Algebra.Lie.Matrix
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Algebra.Field.ZMod

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

open RootPairing Polynomial

namespace NilpotentOrbitSanity

theorem lie_eq_zero_of_comm {L : Type*} [CommRing L] (x y : L) : ⁅x, y⁆ = 0 := by
  rw [LieRing.of_associative_ring_bracket, mul_comm, sub_self]

/-- An `O`-submodule of a commutative `O`-algebra as a Lie subalgebra. -/
def commSubalgebra {O L : Type*} [CommRing O] [CommRing L] [Algebra O L] (p : Submodule O L) :
    LieSubalgebra O L :=
  { p with lie_mem' := fun {x y} _ _ => by rw [lie_eq_zero_of_comm]; exact p.zero_mem }

/-- The trace on a Lie subalgebra `K` of a submodule, as a Lie ideal of the abelian `K`. -/
def commIdeal {O L : Type*} [CommRing O] [CommRing L] [Algebra O L] (K : LieSubalgebra O L)
    (p : Submodule O L) : LieIdeal O K :=
  { p.comap (K : Submodule O L).subtype with
    lie_mem := fun {x m} _ => by
      show ((⁅x, m⁆ : K) : L) ∈ p
      rw [LieSubalgebra.coe_bracket, lie_eq_zero_of_comm]; exact p.zero_mem }

theorem mem_lieSpan_of_eq {O L : Type*} [CommRing O] [CommRing L] [Algebra O L] {s : Set L}
    {p : Submodule O L} (hs : s = p) (x : L) : x ∈ LieSubalgebra.lieSpan O L s ↔ x ∈ p := by
  subst hs
  exact ⟨fun h => (LieSubalgebra.lieSpan_le (K := commSubalgebra p)).2 (fun y hy => hy) h,
    fun h => LieSubalgebra.subset_lieSpan h⟩

theorem not_mem_lieSpan {O L : Type*} [CommRing O] [CommRing L] [Algebra O L] {s : Set L}
    {p : Submodule O L} (hs : s ⊆ p) {x : L} (hx : x ∉ p) : x ∉ LieSubalgebra.lieSpan O L s :=
  fun h => hx ((LieSubalgebra.lieSpan_le (K := commSubalgebra p)).2 hs h)

theorem mem_lieSpan_ideal_of_eq {O L : Type*} [CommRing O] [CommRing L] [Algebra O L]
    (K : LieSubalgebra O L) {s : Set L} {p : Submodule O L} (hs : s = p) (z : K) :
    z ∈ LieSubmodule.lieSpan O K (Subtype.val ⁻¹' s) ↔ (z : L) ∈ p := by
  subst hs
  exact ⟨fun h => (LieSubmodule.lieSpan_le (N := commIdeal K p)).2 (fun y hy => hy) h,
    fun h => LieSubmodule.subset_lieSpan h⟩

theorem not_mem_lieSpan_ideal {O L : Type*} [CommRing O] [CommRing L] [Algebra O L]
    (K : LieSubalgebra O L) {s : Set L} {p : Submodule O L} (hs : s ⊆ p) (z : K)
    (hz : (z : L) ∉ p) : z ∉ LieSubmodule.lieSpan O K (Subtype.val ⁻¹' s) :=
  fun h => hz ((LieSubmodule.lieSpan_le (N := commIdeal K p)).2 (fun _ hy => hs hy) h)

/-- The roots `±2·id` of `SL₂`. -/
def a1Root : Bool ↪ Module.Dual ℝ ℝ :=
  ⟨fun b => if b then (2 : ℝ) • LinearMap.id else -((2 : ℝ) • LinearMap.id), by
    intro a b h
    cases a <;> cases b <;> first | rfl | (have := LinearMap.congr_fun h 1; norm_num at this)⟩

@[simp] theorem a1Root_apply (b : Bool) :
    a1Root b = if b then (2 : ℝ) • LinearMap.id else -((2 : ℝ) • LinearMap.id) := rfl

/-- The coroots `±1` of `SL₂`. -/
def a1Coroot : Bool ↪ ℝ :=
  ⟨fun b => if b then 1 else -1, by
    intro a b h
    cases a <;> cases b <;> first | rfl | norm_num at h⟩

@[simp] theorem a1Coroot_apply (b : Bool) : a1Coroot b = if b then 1 else -1 := rfl

/-- The root pairing of `SL₂` over `ℝ`: `M = ℝ*`, `N = ℝ`, roots `±2·id`,
coroots `±1`. -/
def a1 : RootPairing Bool ℝ (Module.Dual ℝ ℝ) ℝ where
  toLinearMap := LinearMap.id
  isPerfPair_toLinearMap := LinearMap.IsPerfPair.id
  root := a1Root
  coroot := a1Coroot
  root_coroot_two i := by cases i <;> norm_num
  reflectionPerm _ := Equiv.swap true false
  reflectionPerm_root i j := by cases i <;> cases j <;> ext <;> norm_num
  reflectionPerm_coroot i j := by cases i <;> cases j <;> norm_num

@[simp] theorem a1_root'_true (x : ℝ) : a1.root' true x = 2 * x := by
  simp [a1, RootPairing.root']

@[simp] theorem a1_root'_false (x : ℝ) : a1.root' false x = -(2 * x) := by
  simp [a1, RootPairing.root']

theorem a1_root' (b : Bool) (x : ℝ) : a1.root' b x = if b then 2 * x else -(2 * x) := by
  cases b <;> simp

/-- The root pairing of a rank-one torus: no roots. -/
def torus : RootPairing Empty ℝ (Module.Dual ℝ ℝ) ℝ where
  toLinearMap := LinearMap.id
  isPerfPair_toLinearMap := LinearMap.IsPerfPair.id
  root := ⟨Empty.elim, fun a => a.elim⟩
  coroot := ⟨Empty.elim, fun a => a.elim⟩
  root_coroot_two i := i.elim
  reflectionPerm _ := Equiv.refl _
  reflectionPerm_root i := i.elim
  reflectionPerm_coroot i := i.elim

variable (p : ℕ) [hp : Fact p.Prime]

/-- The Chevalley lattices of `𝔤𝔩₁(ℚ_p)`: `𝔞_m = p^m ℤ_p`, no roots. -/
def gl1Lattices : torus.AffineRootLattices ℤ_[p] ℚ_[p] where
  rootLattice i := i.elim
  torusLattice m := Submodule.span ℤ_[p] {(p : ℚ_[p]) ^ m}
  rootLattice_succ_le i := i.elim
  torusLattice_succ_le m := by
    rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
      Submodule.mem_span_singleton]
    refine ⟨(p : ℤ_[p]), ?_⟩
    rw [Algebra.smul_def, PadicInt.algebraMap_apply, PadicInt.coe_natCast,
      zpow_add_one₀ (Nat.cast_ne_zero.2 hp.out.ne_zero), mul_comm]
  lie_torus_torus _ _ x _ y _ := lie_eq_zero_of_comm x y
  lie_torus_root _ i := i.elim
  lie_root_root i := i.elim

theorem smul_one_padic (a : ℤ_[p]) : a • (1 : ℚ_[p]) = a := by
  rw [Algebra.smul_def, mul_one, PadicInt.algebraMap_apply]

theorem mem_span_one_iff (x : ℚ_[p]) : x ∈ Submodule.span ℤ_[p] {(1 : ℚ_[p])} ↔ ‖x‖ ≤ 1 := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    rw [smul_one_padic, ← PadicInt.norm_def]
    exact PadicInt.norm_le_one a
  · intro hx
    exact ⟨⟨x, hx⟩, (smul_one_padic p _).trans rfl⟩

theorem mem_span_p_iff (x : ℚ_[p]) : x ∈ Submodule.span ℤ_[p] {(p : ℚ_[p])} ↔ ‖x‖ < 1 := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    rw [Algebra.smul_def, PadicInt.algebraMap_apply, norm_mul, ← PadicInt.norm_def]
    calc ‖a‖ * ‖(p : ℚ_[p])‖ ≤ 1 * ‖(p : ℚ_[p])‖ :=
          mul_le_mul_of_nonneg_right (PadicInt.norm_le_one a) (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact Padic.norm_p_lt_one
  · intro hx
    obtain ⟨c, hc⟩ := (PadicInt.norm_lt_one_iff_dvd ⟨x, hx.le⟩).1 hx
    refine ⟨c, ?_⟩
    rw [Algebra.smul_def, PadicInt.algebraMap_apply, mul_comm]
    have := congrArg (fun z : ℤ_[p] => (z : ℚ_[p])) hc
    simpa [PadicInt.coe_mul, PadicInt.coe_natCast] using this.symm

theorem mem_gl1_facetLattice (F : Set ℝ) (x : ℚ_[p]) :
    x ∈ (gl1Lattices p).facetLattice F ↔ ‖x‖ ≤ 1 := by
  rw [AffineRootLattices.facetLattice, mem_lieSpan_of_eq (p := Submodule.span ℤ_[p] {1})
    (by simp [gl1Lattices]), mem_span_one_iff]

theorem mem_gl1_facetLatticePlus (F : Set ℝ) (z : (gl1Lattices p).facetLattice F) :
    z ∈ (gl1Lattices p).facetLatticePlus F ↔ ‖(z : ℚ_[p])‖ < 1 := by
  rw [AffineRootLattices.facetLatticePlus, mem_lieSpan_ideal_of_eq _
    (p := Submodule.span ℤ_[p] {(p : ℚ_[p])}) (by simp [gl1Lattices]), mem_span_p_iff]

/-- For `𝔤𝔩₁(ℚ_p)`, `L_F = ℤ_p/pℤ_p ≠ 0`: `1 ∈ 𝔤_F` and `1 ∉ 𝔤_F^+`. -/
theorem gl1_facetLieAlgebra_nontrivial (F : Set ℝ) :
    (1 : ℚ_[p]) ∈ (gl1Lattices p).facetLattice F ∧
      ∀ z : (gl1Lattices p).facetLattice F, (z : ℚ_[p]) = 1 →
        z ∉ (gl1Lattices p).facetLatticePlus F := by
  refine ⟨(mem_gl1_facetLattice p F 1).2 (by simp), fun z hz h => ?_⟩
  rw [mem_gl1_facetLatticePlus, hz] at h
  simp at h

/-- Toy lattices of `a1` in the abelian `ℤ`-Lie algebra `ℤ[X]`. -/
def a1Toy : a1.AffineRootLattices ℤ ℤ[X] where
  rootLattice b m := if m ≤ 0 then Submodule.span ℤ {if b then X else X ^ 2} else ⊥
  torusLattice m := if m ≤ 0 then Submodule.span ℤ {1} else ⊥
  rootLattice_succ_le b m := by
    split_ifs <;> first | exact le_rfl | exact bot_le | omega
  torusLattice_succ_le m := by
    split_ifs <;> first | exact le_rfl | exact bot_le | omega
  lie_torus_torus _ _ x _ y _ := lie_eq_zero_of_comm x y
  lie_torus_root _ _ _ x _ y _ := by rw [lie_eq_zero_of_comm]; exact zero_mem _
  lie_root_root _ _ _ _ x _ y _ := by rw [lie_eq_zero_of_comm]; exact zero_mem _

theorem mem_a1Toy_root {b : Bool} {m : ℤ} {w : ℤ[X]} (hw : w ∈ a1Toy.rootLattice b m) :
    w = 0 ∨ (m ≤ 0 ∧ ∃ c : ℤ, c • (if b then X else X ^ 2) = w) := by
  change w ∈ (if m ≤ 0 then Submodule.span ℤ {if b then X else X ^ 2} else ⊥ :
    Submodule ℤ ℤ[X]) at hw
  by_cases hm : m ≤ 0
  · rw [if_pos hm] at hw
    exact Or.inr ⟨hm, Submodule.mem_span_singleton.1 hw⟩
  · rw [if_neg hm, Submodule.mem_bot] at hw
    exact Or.inl hw

/-- At the vertex `x = 0` of `SL₂`: `𝔤_{α+0} ∋ X` lies in `𝔤_0` but not in `𝔤_0^+`
(`ψ ≥ 0` for `𝔤_x`, `ψ > 0` for `𝔤_x^+`). -/
theorem a1Toy_vertex :
    (X : ℤ[X]) ∈ a1Toy.facetLattice {0} ∧
      ∀ z : a1Toy.facetLattice {0}, (z : ℤ[X]) = X → z ∉ a1Toy.facetLatticePlus {0} := by
  refine ⟨LieSubalgebra.subset_lieSpan (Or.inr ?_), fun z hz => ?_⟩
  · simp only [Set.mem_iUnion]
    refine ⟨true, 0, fun x hx => by simp_all [a1_root'], ?_⟩
    simp [a1Toy, Submodule.mem_span_singleton_self]
  · refine not_mem_lieSpan_ideal _ (p := LinearMap.ker (lcoeff ℤ 1)) ?_ z (by simp [hz])
    rintro w (hw | hw)
    · simp [a1Toy] at hw; simp [hw]
    · simp only [Set.mem_iUnion] at hw
      obtain ⟨b, m, hm, hw⟩ := hw
      have h0 := hm 0 rfl
      simp only [map_zero, zero_add] at h0
      rcases mem_a1Toy_root hw with rfl | ⟨hm0, -⟩
      · exact (LinearMap.ker (lcoeff ℤ 1)).zero_mem
      · exact absurd (show (0 : ℝ) < 0 from h0.trans_le (by exact_mod_cast hm0)) (lt_irrefl 0)

/-- Clay's normalisation at `x = -1/4` (in the B-negative base alcove `-1 < 2x < 0`): the lattice
`𝔤_{α+0}` of the B-positive `α` (`⟨α, x⟩ = -1/2`) is not in `𝔤_x`, that of `-α` is. -/
theorem a1Toy_baseAlcove :
    (X : ℤ[X]) ∉ a1Toy.facetLattice {-1/4} ∧ (X ^ 2 : ℤ[X]) ∈ a1Toy.facetLattice {-1/4} := by
  refine ⟨not_mem_lieSpan (p := LinearMap.ker (lcoeff ℤ 1)) ?_ (by simp), ?_⟩
  · rintro w (hw | hw)
    · rw [SetLike.mem_coe] at hw
      change w ∈ (if (0 : ℤ) ≤ 0 then Submodule.span ℤ {(1 : ℤ[X])} else ⊥ :
        Submodule ℤ ℤ[X]) at hw
      rw [if_pos le_rfl] at hw
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
      exact (LinearMap.ker (lcoeff ℤ 1)).smul_mem c (by simp [Polynomial.coeff_one])
    · simp only [Set.mem_iUnion] at hw
      obtain ⟨b, m, hm, hw⟩ := hw
      have h := hm (-1/4) rfl
      rcases mem_a1Toy_root hw with rfl | ⟨hm0, c, rfl⟩
      · exact (LinearMap.ker (lcoeff ℤ 1)).zero_mem
      · cases b
        · simp [coeff_X_pow]
        · rw [a1_root', if_pos rfl] at h
          have : (m : ℝ) ≤ 0 := by exact_mod_cast hm0
          exfalso
          linarith
  · refine LieSubalgebra.subset_lieSpan (Or.inr ?_)
    simp only [Set.mem_iUnion]
    refine ⟨false, 0, fun x hx => ?_, ?_⟩
    · rw [Set.mem_singleton_iff] at hx; subst hx; rw [a1_root']; norm_num
    · simp [a1Toy, Submodule.mem_span_singleton_self]

/-- Test (`GL₁`, `Ad` trivial): `𝔤_0 = {x ∈ ℚ_p | v(x) ≥ 0}`. -/
theorem gl1_compactElements (Γ : Type*) [Group Γ] [MulAction Γ ℚ_[p]]
    (htriv : ∀ (g : Γ) (x : ℚ_[p]), g • x = x) :
    (gl1Lattices p).compactElements Γ (Set.univ : Set ℝ) = {x | ‖x‖ ≤ 1} := by
  ext x
  constructor
  · intro h
    obtain ⟨g, y, hy, rfl⟩ := Set.mem_iUnion.1 h
    obtain ⟨z, -, hz⟩ := Set.mem_iUnion₂.1 hy
    dsimp only
    rw [htriv]
    exact (mem_gl1_facetLattice p {z} y).1 hz
  · intro hx
    exact Set.mem_iUnion.2 ⟨1, x, Set.mem_iUnion₂.2 ⟨0, by simp,
      (mem_gl1_facetLattice p {0} x).2 hx⟩, htriv 1 x⟩

/-- `𝔤_0` is `Ad(G)`-stable. -/
theorem smul_compactElements {ι M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N]
    [Module ℝ N] [TopologicalSpace N] [IsTopologicalAddGroup N] [ContinuousSMul ℝ N] [T2Space N]
    [FiniteDimensional ℝ N] {P : RootPairing ι ℝ M N} {O L : Type*} [CommRing O]
    [LieRing L] [LieAlgebra O L] (A : P.AffineRootLattices O L) (Γ : Type*) [Group Γ]
    [MulAction Γ L] (C : Set N) (g : Γ) :
    (g • ·) '' A.compactElements Γ C = A.compactElements Γ C := by
  simp only [AffineRootLattices.compactElements, Set.image_iUnion, Set.image_image, smul_smul]
  ext x
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨h, hx⟩; exact ⟨g * h, hx⟩
  · rintro ⟨h, hx⟩; exact ⟨g⁻¹ * h, by rwa [mul_inv_cancel_left]⟩

/-- Test (`GL₁`, `Ad` trivial): `𝔤_{0+} = {x ∈ ℚ_p | v(x) > 0}`. -/
theorem gl1_topologicallyNilpotentElements (Γ : Type*) [Group Γ] [MulAction Γ ℚ_[p]]
    (htriv : ∀ (g : Γ) (x : ℚ_[p]), g • x = x) :
    (gl1Lattices p).topologicallyNilpotentElements Γ (Set.univ : Set ℝ) = {x | ‖x‖ < 1} := by
  ext x
  constructor
  · intro h
    obtain ⟨g, y, hy, rfl⟩ := Set.mem_iUnion.1 h
    obtain ⟨z, -, w, hw, rfl⟩ := Set.mem_iUnion₂.1 hy
    dsimp only
    rw [htriv]
    exact (mem_gl1_facetLatticePlus p {z} w).1 hw
  · intro hx
    refine Set.mem_iUnion.2 ⟨1, x, Set.mem_iUnion₂.2 ⟨0, by simp, ?_⟩, htriv 1 x⟩
    exact ⟨⟨x, (mem_gl1_facetLattice p {0} x).2 hx.le⟩,
      (mem_gl1_facetLatticePlus p {0} _).2 hx, rfl⟩

/-- `𝔤_{0+} ⊆ 𝔤_0`. -/
theorem topologicallyNilpotentElements_subset {ι M N : Type*} [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] [TopologicalSpace N] [IsTopologicalAddGroup N]
    [ContinuousSMul ℝ N] [T2Space N] [FiniteDimensional ℝ N] {P : RootPairing ι ℝ M N} {O L : Type*}
    [CommRing O] [LieRing L] [LieAlgebra O L] (A : P.AffineRootLattices O L) (Γ : Type*)
    [Group Γ] [MulAction Γ L] (C : Set N) :
    A.topologicallyNilpotentElements Γ C ⊆ A.compactElements Γ C := by
  refine Set.iUnion_mono fun g => Set.image_mono (Set.iUnion₂_mono fun x _ => ?_)
  rintro _ ⟨z, -, rfl⟩
  exact z.2

section SL2

open Matrix

/-- `𝔰𝔩₂(ℚ_p)` as a `ℤ_p`-Lie algebra: the trace-zero matrices. -/
def slTwo : LieSubalgebra ℤ_[p] (Matrix (Fin 2) (Fin 2) ℚ_[p]) where
  carrier := {A | A.trace = 0}
  add_mem' {A B} hA hB := by
    simp only [Set.mem_ofPred_eq, trace_add] at *; rw [hA, hB, add_zero]
  zero_mem' := trace_zero _ _
  smul_mem' c {A} hA := by
    simp only [Set.mem_ofPred_eq, trace_smul] at *; rw [hA, smul_zero]
  lie_mem' {A B} _ _ := by
    simp only [Set.mem_ofPred_eq, Ring.lie_def, trace_sub, trace_mul_comm A B, sub_self]

/-- `p^m E ∈ 𝔰𝔩₂(ℚ_p)`. -/
def slTwoE (m : ℤ) : slTwo p := ⟨!![0, (p : ℚ_[p]) ^ m; 0, 0], by simp [slTwo, trace_fin_two]⟩

/-- `p^m F ∈ 𝔰𝔩₂(ℚ_p)`. -/
def slTwoF (m : ℤ) : slTwo p := ⟨!![0, 0; (p : ℚ_[p]) ^ m, 0], by simp [slTwo, trace_fin_two]⟩

/-- `p^m H ∈ 𝔰𝔩₂(ℚ_p)`. -/
def slTwoH (m : ℤ) : slTwo p :=
  ⟨!![(p : ℚ_[p]) ^ m, 0; 0, -(p : ℚ_[p]) ^ m], by simp [slTwo, trace_fin_two]⟩

theorem slTwo_p_ne_zero : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero

theorem slTwo_zpow_add (m n : ℤ) :
    (p : ℚ_[p]) ^ (m + n) = (p : ℚ_[p]) ^ m * (p : ℚ_[p]) ^ n :=
  zpow_add₀ (slTwo_p_ne_zero p) m n

theorem slTwo_coe_two : ((2 : ℤ_[p]) : ℚ_[p]) = 2 := by
  simpa using PadicInt.coe_natCast (p := p) 2

theorem slTwo_lie_coe (x y : slTwo p) :
    ((⁅x, y⁆ : slTwo p) : Matrix (Fin 2) (Fin 2) ℚ_[p]) =
      (x : Matrix (Fin 2) (Fin 2) ℚ_[p]) * (y : Matrix (Fin 2) (Fin 2) ℚ_[p]) - y * x := by
  rw [LieSubalgebra.coe_bracket, Ring.lie_def]

theorem slTwo_smul_coe (c : ℤ_[p]) (x : slTwo p) :
    ((c • x : slTwo p) : Matrix (Fin 2) (Fin 2) ℚ_[p]) = c • (x : Matrix _ _ _) := rfl

theorem slTwo_lie_H_E (m n : ℤ) : ⁅slTwoH p m, slTwoE p n⁆ = (2 : ℤ_[p]) • slTwoE p (m + n) := by
  apply Subtype.ext
  rw [slTwo_lie_coe, slTwo_smul_coe]
  ext i j
  fin_cases i <;> fin_cases j
  all_goals simp [slTwoH, slTwoE, Algebra.smul_def, slTwo_coe_two, slTwo_zpow_add]
  all_goals ring

theorem slTwo_lie_H_F (m n : ℤ) : ⁅slTwoH p m, slTwoF p n⁆ = (-2 : ℤ_[p]) • slTwoF p (m + n) := by
  apply Subtype.ext
  rw [slTwo_lie_coe, slTwo_smul_coe]
  ext i j
  fin_cases i <;> fin_cases j
  all_goals simp [slTwoH, slTwoF, Algebra.smul_def, slTwo_coe_two, slTwo_zpow_add]
  all_goals ring

theorem slTwo_lie_E_F (m n : ℤ) : ⁅slTwoE p m, slTwoF p n⁆ = (1 : ℤ_[p]) • slTwoH p (m + n) := by
  apply Subtype.ext
  rw [slTwo_lie_coe, slTwo_smul_coe]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [slTwoE, slTwoF, slTwoH, Algebra.smul_def, slTwo_zpow_add, mul_comm]

theorem slTwo_lie_F_E (m n : ℤ) : ⁅slTwoF p m, slTwoE p n⁆ = (-1 : ℤ_[p]) • slTwoH p (m + n) := by
  rw [← lie_skew, slTwo_lie_E_F, neg_one_smul, one_smul, add_comm]

theorem slTwo_lie_E_E (m n : ℤ) : ⁅slTwoE p m, slTwoE p n⁆ = 0 := by
  apply Subtype.ext
  rw [slTwo_lie_coe]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [slTwoE]

theorem slTwo_lie_F_F (m n : ℤ) : ⁅slTwoF p m, slTwoF p n⁆ = 0 := by
  apply Subtype.ext
  rw [slTwo_lie_coe]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [slTwoF]

theorem slTwo_lie_H_H (m n : ℤ) : ⁅slTwoH p m, slTwoH p n⁆ = 0 := by
  apply Subtype.ext
  rw [slTwo_lie_coe]
  ext i j
  fin_cases i <;> fin_cases j
  all_goals simp [slTwoH]
  all_goals ring

theorem slTwo_p_smul_E (m : ℤ) : (p : ℤ_[p]) • slTwoE p m = slTwoE p (m + 1) := by
  apply Subtype.ext; rw [slTwo_smul_coe]; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [slTwoE, Algebra.smul_def, zpow_add_one₀ (slTwo_p_ne_zero p), mul_comm]

theorem slTwo_p_smul_F (m : ℤ) : (p : ℤ_[p]) • slTwoF p m = slTwoF p (m + 1) := by
  apply Subtype.ext; rw [slTwo_smul_coe]; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [slTwoF, Algebra.smul_def, zpow_add_one₀ (slTwo_p_ne_zero p), mul_comm]

theorem slTwo_p_smul_H (m : ℤ) : (p : ℤ_[p]) • slTwoH p m = slTwoH p (m + 1) := by
  apply Subtype.ext; rw [slTwo_smul_coe]; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [slTwoH, Algebra.smul_def, zpow_add_one₀ (slTwo_p_ne_zero p), mul_comm]

theorem slTwo_span_succ_le {u v : slTwo p} (h : (p : ℤ_[p]) • u = v) :
    Submodule.span ℤ_[p] {v} ≤ Submodule.span ℤ_[p] {u} := by
  rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, ← h]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u)

theorem slTwo_lie_mem_span {u w t : slTwo p} {c : ℤ_[p]} (h : ⁅u, w⁆ = c • t) {x y : slTwo p}
    (hx : x ∈ Submodule.span ℤ_[p] {u}) (hy : y ∈ Submodule.span ℤ_[p] {w}) :
    ⁅x, y⁆ ∈ Submodule.span ℤ_[p] {t} := by
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hy
  rw [smul_lie, lie_smul, h]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
    (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self t)))

theorem slTwo_root_add : a1.root true + a1.root false = 0 := by
  change a1Root true + a1Root false = 0
  simp

theorem slTwo_root_add' : a1.root false + a1.root true = 0 := by
  rw [add_comm]; exact slTwo_root_add

/-- The root vector of `𝔤_{α_b + m}`: `p^m F` for `α = 2x`, `p^m E` for `-α`. -/
def slTwoRoot (b : Bool) (m : ℤ) : slTwo p := if b then slTwoF p m else slTwoE p m

/-- The Chevalley lattices of `𝔰𝔩₂(ℚ_p)` over `ℤ_p` for `a1`: `𝔞_m = p^m ℤ_p H`,
`𝔤_{α+m} = p^m ℤ_p F`, `𝔤_{-α+m} = p^m ℤ_p E` (Clay, §3.2, `G = SL₂`). -/
def slTwoLattices : a1.AffineRootLattices ℤ_[p] (slTwo p) where
  rootLattice b m := Submodule.span ℤ_[p] {slTwoRoot p b m}
  torusLattice m := Submodule.span ℤ_[p] {slTwoH p m}
  rootLattice_succ_le b m :=
    slTwo_span_succ_le p (by cases b <;> simp [slTwoRoot, slTwo_p_smul_E, slTwo_p_smul_F])
  torusLattice_succ_le m := slTwo_span_succ_le p (slTwo_p_smul_H p m)
  lie_torus_torus m n x hx y hy := by
    have := slTwo_lie_mem_span p (c := 0) (t := 0) (by rw [slTwo_lie_H_H, smul_zero]) hx hy
    simpa using this
  lie_torus_root m b n x hx y hy := by
    cases b
    · exact slTwo_lie_mem_span p (slTwo_lie_H_E p m n) hx hy
    · exact slTwo_lie_mem_span p (slTwo_lie_H_F p m n) hx hy
  lie_root_root b₁ b₂ m n x hx y hy := by
    cases b₁ <;> cases b₂
    · have := slTwo_lie_mem_span p (c := 0) (t := 0) (by simp [slTwoRoot, slTwo_lie_E_E]) hx hy
      rw [Submodule.span_singleton_eq_bot.2 rfl, Submodule.mem_bot] at this
      rw [this]; exact zero_mem _
    · refine Submodule.mem_sup_right (Submodule.mem_iSup_of_mem slTwo_root_add' ?_)
      exact slTwo_lie_mem_span p (slTwo_lie_E_F p m n) hx hy
    · refine Submodule.mem_sup_right (Submodule.mem_iSup_of_mem slTwo_root_add ?_)
      exact slTwo_lie_mem_span p (slTwo_lie_F_E p m n) hx hy
    · have := slTwo_lie_mem_span p (c := 0) (t := 0) (by simp [slTwoRoot, slTwo_lie_F_F]) hx hy
      rw [Submodule.span_singleton_eq_bot.2 rfl, Submodule.mem_bot] at this
      rw [this]; exact zero_mem _

/-- Clay's B-negative base alcove `C = {-1/2 < x < 0}` of `SL₂`. -/
def baseAlcove : Set ℝ := Set.Ioo (-1 / 2) 0

theorem closure_baseAlcove : closure baseAlcove = Set.Icc (-1 / 2) 0 :=
  closure_Ioo (by norm_num)

theorem slTwo_norm_zpow_le_one {m : ℤ} (hm : 0 ≤ m) : ‖(p : ℚ_[p]) ^ m‖ ≤ 1 := by
  rw [Padic.norm_p_zpow]
  exact zpow_le_one_of_nonpos₀ (by exact_mod_cast hp.out.one_lt.le) (by omega)

theorem slTwo_norm_zpow_lt_one {m : ℤ} (hm : 0 < m) : ‖(p : ℚ_[p]) ^ m‖ < 1 := by
  rw [Padic.norm_p_zpow]
  exact zpow_lt_one_of_neg₀ (by exact_mod_cast hp.out.one_lt) (by omega)

theorem slTwo_lie_entry (x y : slTwo p) (i j : Fin 2) :
    (⁅x, y⁆ : slTwo p).1 i j =
      (x.1 i 0 * y.1 0 j + x.1 i 1 * y.1 1 j) - (y.1 i 0 * x.1 0 j + y.1 i 1 * x.1 1 j) := by
  rw [slTwo_lie_coe, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
    Fin.sum_univ_two]

theorem slTwo_norm_lie_entry_le (x y : slTwo p) (i j : Fin 2) {r : ℝ}
    (h1 : ‖x.1 i 0‖ * ‖y.1 0 j‖ ≤ r) (h2 : ‖x.1 i 1‖ * ‖y.1 1 j‖ ≤ r)
    (h3 : ‖y.1 i 0‖ * ‖x.1 0 j‖ ≤ r) (h4 : ‖y.1 i 1‖ * ‖x.1 1 j‖ ≤ r) :
    ‖(⁅x, y⁆ : slTwo p).1 i j‖ ≤ r := by
  rw [slTwo_lie_entry, sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (by rwa [norm_mul]) (by rwa [norm_mul]))
  · rw [norm_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (by rwa [norm_mul]) (by rwa [norm_mul]))

theorem slTwo_norm_lie_entry_lt (x y : slTwo p) (i j : Fin 2) {r : ℝ}
    (h1 : ‖x.1 i 0‖ * ‖y.1 0 j‖ < r) (h2 : ‖x.1 i 1‖ * ‖y.1 1 j‖ < r)
    (h3 : ‖y.1 i 0‖ * ‖x.1 0 j‖ < r) (h4 : ‖y.1 i 1‖ * ‖x.1 1 j‖ < r) :
    ‖(⁅x, y⁆ : slTwo p).1 i j‖ < r := by
  rw [slTwo_lie_entry, sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
  · exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
      (max_lt (by rwa [norm_mul]) (by rwa [norm_mul]))
  · rw [norm_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
      (max_lt (by rwa [norm_mul]) (by rwa [norm_mul]))

theorem slTwo_norm_smul_entry (c : ℤ_[p]) (x : slTwo p) (i j : Fin 2) :
    ‖(c • x : slTwo p).1 i j‖ ≤ ‖x.1 i j‖ := by
  rw [slTwo_smul_coe, Matrix.smul_apply, Algebra.smul_def, PadicInt.algebraMap_apply, norm_mul,
    ← PadicInt.norm_def]
  exact mul_le_of_le_one_left (norm_nonneg _) c.norm_le_one

theorem slTwo_norm_entry_of_mem_span {v w : slTwo p} (hw : w ∈ Submodule.span ℤ_[p] {v})
    (i j : Fin 2) : ‖w.1 i j‖ ≤ ‖v.1 i j‖ := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
  exact slTwo_norm_smul_entry p c v i j

theorem slTwo_norm_E_entry (m : ℤ) (i j : Fin 2) :
    ‖(slTwoE p m).1 i j‖ ≤ ‖(p : ℚ_[p]) ^ m‖ := by
  fin_cases i <;> fin_cases j <;> simp [slTwoE] <;> positivity

theorem slTwo_norm_F_entry (m : ℤ) (i j : Fin 2) :
    ‖(slTwoF p m).1 i j‖ ≤ ‖(p : ℚ_[p]) ^ m‖ := by
  fin_cases i <;> fin_cases j <;> simp [slTwoF] <;> positivity

theorem slTwo_norm_H_entry (m : ℤ) (i j : Fin 2) :
    ‖(slTwoH p m).1 i j‖ ≤ ‖(p : ℚ_[p]) ^ m‖ := by
  fin_cases i <;> fin_cases j <;> simp [slTwoH] <;> positivity

theorem slTwo_norm_root_entry (b : Bool) (m : ℤ) (i j : Fin 2) :
    ‖(slTwoRoot p b m).1 i j‖ ≤ ‖(p : ℚ_[p]) ^ m‖ := by
  cases b
  · exact slTwo_norm_E_entry p m i j
  · exact slTwo_norm_F_entry p m i j

/-- The integral matrices `𝔰𝔩₂(ℤ_p)`. -/
def slTwoInt : LieSubalgebra ℤ_[p] (slTwo p) where
  carrier := {x | ∀ i j, ‖x.1 i j‖ ≤ 1}
  add_mem' {x y} hx hy i j :=
    (IsUltrametricDist.norm_add_le_max (x.1 i j) (y.1 i j)).trans (max_le (hx i j) (hy i j))
  zero_mem' i j := by
    change ‖(0 : ℚ_[p])‖ ≤ 1
    simp
  smul_mem' c {x} hx i j := (slTwo_norm_smul_entry p c x i j).trans (hx i j)
  lie_mem' {x y} hx hy i j := slTwo_norm_lie_entry_le p x y i j
    (mul_le_one₀ (hx _ _) (norm_nonneg _) (hy _ _)) (mul_le_one₀ (hx _ _) (norm_nonneg _) (hy _ _))
    (mul_le_one₀ (hy _ _) (norm_nonneg _) (hx _ _)) (mul_le_one₀ (hy _ _) (norm_nonneg _) (hx _ _))

/-- The Iwahori subalgebra: integral, with `(1, 0)`-entry in `p ℤ_p`. -/
def slTwoIwahori : LieSubalgebra ℤ_[p] (slTwo p) where
  carrier := {x | x ∈ slTwoInt p ∧ ‖x.1 1 0‖ < 1}
  add_mem' {x y} hx hy := ⟨(slTwoInt p).add_mem hx.1 hy.1,
    (IsUltrametricDist.norm_add_le_max (x.1 1 0) (y.1 1 0)).trans_lt (max_lt hx.2 hy.2)⟩
  zero_mem' := ⟨(slTwoInt p).zero_mem, by change ‖(0 : ℚ_[p])‖ < 1; simp⟩
  smul_mem' c {x} hx := ⟨(slTwoInt p).smul_mem c hx.1,
    (slTwo_norm_smul_entry p c x 1 0).trans_lt hx.2⟩
  lie_mem' {x y} hx hy := ⟨(slTwoInt p).lie_mem hx.1 hy.1, slTwo_norm_lie_entry_lt p x y 1 0
    (mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) hx.2 (hy.1 0 0))
    (mul_lt_one_of_nonneg_of_lt_one_right (hx.1 1 1) (norm_nonneg _) hy.2)
    (mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) hy.2 (hx.1 0 0))
    (mul_lt_one_of_nonneg_of_lt_one_right (hy.1 1 1) (norm_nonneg _) hx.2)⟩

/-- At the vertex `x = 0`: `𝔤_0 ⊆ 𝔰𝔩₂(ℤ_p)`. -/
theorem slTwo_facetLattice_zero_le : (slTwoLattices p).facetLattice {0} ≤ slTwoInt p := by
  rw [AffineRootLattices.facetLattice, LieSubalgebra.lieSpan_le]
  rintro w (hw | hw)
  · intro i j
    exact (slTwo_norm_entry_of_mem_span p hw i j).trans ((slTwo_norm_H_entry p 0 i j).trans
      (slTwo_norm_zpow_le_one p le_rfl))
  · simp only [Set.mem_iUnion] at hw
    obtain ⟨b, m, hm, hw⟩ := hw
    have h0 := hm 0 rfl
    rw [map_zero, zero_add] at h0
    intro i j
    exact (slTwo_norm_entry_of_mem_span p hw i j).trans ((slTwo_norm_root_entry p b m i j).trans
      (slTwo_norm_zpow_le_one p (by exact_mod_cast h0)))

/-- At the point `x = -1/4` of the base alcove: `𝔤_x` lies in the Iwahori subalgebra. -/
theorem slTwo_facetLattice_quarter_le :
    (slTwoLattices p).facetLattice {-1 / 4} ≤ slTwoIwahori p := by
  rw [AffineRootLattices.facetLattice, LieSubalgebra.lieSpan_le]
  rintro w (hw | hw)
  · refine ⟨fun i j => (slTwo_norm_entry_of_mem_span p hw i j).trans
      ((slTwo_norm_H_entry p 0 i j).trans (slTwo_norm_zpow_le_one p le_rfl)), ?_⟩
    exact (slTwo_norm_entry_of_mem_span p hw 1 0).trans_lt (by simp [slTwoH])
  · simp only [Set.mem_iUnion] at hw
    obtain ⟨b, m, hm, hw⟩ := hw
    have h0 := hm (-1 / 4) rfl
    rw [a1_root'] at h0
    cases b
    · simp only [Bool.false_eq_true, if_false] at h0
      have hm0 : 0 ≤ m := by
        have : (-1 : ℝ) < m := by linarith
        have : -1 < m := by exact_mod_cast this
        omega
      refine ⟨fun i j => (slTwo_norm_entry_of_mem_span p hw i j).trans
        ((slTwo_norm_root_entry p false m i j).trans (slTwo_norm_zpow_le_one p hm0)), ?_⟩
      exact (slTwo_norm_entry_of_mem_span p hw 1 0).trans_lt (by simp [slTwoRoot, slTwoE])
    · simp only [if_true] at h0
      have hm0 : 0 < m := by
        have : (0 : ℝ) < m := by linarith
        exact_mod_cast this
      refine ⟨fun i j => (slTwo_norm_entry_of_mem_span p hw i j).trans
        ((slTwo_norm_root_entry p true m i j).trans (slTwo_norm_zpow_le_one p hm0.le)), ?_⟩
      exact (slTwo_norm_entry_of_mem_span p hw 1 0).trans_lt
        ((slTwo_norm_root_entry p true m 1 0).trans_lt (slTwo_norm_zpow_lt_one p hm0))

/-- The matrices with all entries in `p ℤ_p`. -/
def slTwoStrict : Submodule ℤ_[p] (slTwo p) where
  carrier := {x | ∀ i j, ‖x.1 i j‖ < 1}
  add_mem' {x y} hx hy i j :=
    (IsUltrametricDist.norm_add_le_max (x.1 i j) (y.1 i j)).trans_lt (max_lt (hx i j) (hy i j))
  zero_mem' i j := by
    change ‖(0 : ℚ_[p])‖ < 1
    simp
  smul_mem' c {x} hx i j := (slTwo_norm_smul_entry p c x i j).trans_lt (hx i j)

/-- `p 𝔰𝔩₂(ℤ_p) ∩ 𝔤_0` as a Lie ideal of `𝔤_0` at the vertex `x = 0`. -/
def slTwoStrictIdeal : LieIdeal ℤ_[p] ((slTwoLattices p).facetLattice {0}) :=
  { (slTwoStrict p).comap ((slTwoLattices p).facetLattice {0} : Submodule ℤ_[p] (slTwo p)).subtype
    with
    lie_mem := fun {x m} hm => by
      have hx : (x : slTwo p) ∈ slTwoInt p := slTwo_facetLattice_zero_le p x.2
      have hm' : ∀ i j, ‖(m : slTwo p).1 i j‖ < 1 := hm
      show ∀ i j, ‖((⁅x, m⁆ : (slTwoLattices p).facetLattice {0}) : slTwo p).1 i j‖ < 1
      intro i j
      rw [LieSubalgebra.coe_bracket]
      exact slTwo_norm_lie_entry_lt p _ _ i j
        (mul_lt_one_of_nonneg_of_lt_one_right (hx _ _) (norm_nonneg _) (hm' _ _))
        (mul_lt_one_of_nonneg_of_lt_one_right (hx _ _) (norm_nonneg _) (hm' _ _))
        (mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (hm' _ _) (hx _ _))
        (mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (hm' _ _) (hx _ _)) }

/-- At the vertex `x = 0`: `𝔤_0^+ ⊆ p 𝔰𝔩₂(ℤ_p)`. -/
theorem slTwo_facetLatticePlus_zero_le :
    (slTwoLattices p).facetLatticePlus {0} ≤ slTwoStrictIdeal p := by
  rw [AffineRootLattices.facetLatticePlus, LieSubmodule.lieSpan_le]
  rintro z (hz | hz)
  · intro i j
    exact (slTwo_norm_entry_of_mem_span p hz i j).trans_lt ((slTwo_norm_H_entry p 1 i j).trans_lt
      (slTwo_norm_zpow_lt_one p one_pos))
  · simp only [Set.mem_iUnion] at hz
    obtain ⟨b, m, hm, hz⟩ := hz
    have h0 := hm 0 rfl
    rw [map_zero, zero_add] at h0
    intro i j
    exact (slTwo_norm_entry_of_mem_span p hz i j).trans_lt
      ((slTwo_norm_root_entry p b m i j).trans_lt (slTwo_norm_zpow_lt_one p (by exact_mod_cast h0)))

/-- The weights `![![a, b], ![c, d]]` of an entry bound. -/
def slTwoWt (a b c d : ℤ) : Fin 2 → Fin 2 → ℤ := ![![a, b], ![c, d]]

/-- The matrices with `‖X i j‖ ≤ ‖p ^ w i j‖`. -/
def slTwoBox (w : Fin 2 → Fin 2 → ℤ) : Submodule ℤ_[p] (slTwo p) where
  carrier := {x | ∀ i j, ‖x.1 i j‖ ≤ ‖(p : ℚ_[p]) ^ w i j‖}
  add_mem' {x y} hx hy i j :=
    (IsUltrametricDist.norm_add_le_max (x.1 i j) (y.1 i j)).trans (max_le (hx i j) (hy i j))
  zero_mem' i j := by
    change ‖(0 : ℚ_[p])‖ ≤ _
    rw [norm_zero]; exact norm_nonneg _
  smul_mem' c {x} hx i j := (slTwo_norm_smul_entry p c x i j).trans (hx i j)

theorem slTwo_norm_zpow_anti {m n : ℤ} (h : m ≤ n) : ‖(p : ℚ_[p]) ^ n‖ ≤ ‖(p : ℚ_[p]) ^ m‖ := by
  rw [Padic.norm_p_zpow, Padic.norm_p_zpow]
  exact zpow_le_zpow_right₀ (by exact_mod_cast hp.out.one_lt.le) (by omega)

theorem slTwo_norm_zpow_strictAnti {m n : ℤ} (h : m < n) :
    ‖(p : ℚ_[p]) ^ n‖ < ‖(p : ℚ_[p]) ^ m‖ := by
  rw [Padic.norm_p_zpow, Padic.norm_p_zpow]
  exact zpow_lt_zpow_right₀ (by exact_mod_cast hp.out.one_lt) (by omega)

theorem slTwo_norm_mul_le {a b : ℚ_[p]} {m n k : ℤ} (ha : ‖a‖ ≤ ‖(p : ℚ_[p]) ^ m‖)
    (hb : ‖b‖ ≤ ‖(p : ℚ_[p]) ^ n‖) (hk : k ≤ m + n) : ‖a‖ * ‖b‖ ≤ ‖(p : ℚ_[p]) ^ k‖ := by
  calc ‖a‖ * ‖b‖ ≤ ‖(p : ℚ_[p]) ^ m‖ * ‖(p : ℚ_[p]) ^ n‖ :=
        mul_le_mul ha hb (norm_nonneg _) (norm_nonneg _)
    _ = ‖(p : ℚ_[p]) ^ (m + n)‖ := by rw [← norm_mul, slTwo_zpow_add]
    _ ≤ _ := slTwo_norm_zpow_anti p hk

theorem slTwo_lie_mem_box {u v w : Fin 2 → Fin 2 → ℤ}
    (huv : ∀ i k j, w i j ≤ u i k + v k j) (hvu : ∀ i k j, w i j ≤ v i k + u k j)
    {x y : slTwo p} (hx : x ∈ slTwoBox p u) (hy : y ∈ slTwoBox p v) :
    ⁅x, y⁆ ∈ slTwoBox p w := fun i j =>
  slTwo_norm_lie_entry_le p x y i j (slTwo_norm_mul_le p (hx _ _) (hy _ _) (huv _ _ _))
    (slTwo_norm_mul_le p (hx _ _) (hy _ _) (huv _ _ _))
    (slTwo_norm_mul_le p (hy _ _) (hx _ _) (hvu _ _ _))
    (slTwo_norm_mul_le p (hy _ _) (hx _ _) (hvu _ _ _))

theorem slTwo_norm_det_le {w : Fin 2 → Fin 2 → ℤ} {k : ℤ} {Y : slTwo p}
    (hY : Y ∈ slTwoBox p w) (h1 : k ≤ w 0 0 + w 1 1) (h2 : k ≤ w 0 1 + w 1 0) :
    ‖Y.1.det‖ ≤ ‖(p : ℚ_[p]) ^ k‖ := by
  rw [Matrix.det_fin_two, sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_mul]; exact slTwo_norm_mul_le p (hY 0 0) (hY 1 1) h1
  · rw [norm_neg, norm_mul]; exact slTwo_norm_mul_le p (hY 0 1) (hY 1 0) h2

theorem slTwo_ceil_bounds (x : ℝ) :
    0 ≤ ⌈2 * x⌉ + ⌈-(2 * x)⌉ ∧ ⌈2 * x⌉ + ⌈-(2 * x)⌉ ≤ 1 := by
  rw [Int.ceil_neg]
  have h1 := Int.floor_le_ceil (2 * x)
  have h2 := Int.ceil_le_floor_add_one (2 * x)
  omega

/-- The box of `𝔤_x`: weights `0` on the diagonal, `⌈2x⌉` and `⌈-2x⌉` off it. -/
def slTwoBoxAlg (x : ℝ) : LieSubalgebra ℤ_[p] (slTwo p) :=
  { slTwoBox p (slTwoWt 0 ⌈2 * x⌉ ⌈-(2 * x)⌉ 0) with
    lie_mem' := fun {a b} ha hb => by
      have h := slTwo_ceil_bounds x
      refine slTwo_lie_mem_box p ?_ ?_ ha hb <;>
        (intro i k j; fin_cases i <;> fin_cases k <;> fin_cases j <;> simp [slTwoWt] <;> omega) }

theorem slTwoE_mem_facetLattice {x : ℝ} {m : ℤ} (h : 2 * x ≤ m) :
    slTwoE p m ∈ (slTwoLattices p).facetLattice {x} := by
  refine LieSubalgebra.subset_lieSpan (Or.inr ?_)
  simp only [Set.mem_iUnion]
  refine ⟨false, m, fun y hy => ?_, Submodule.mem_span_singleton_self _⟩
  rw [Set.mem_singleton_iff] at hy; subst hy; rw [a1_root'_false]; linarith

theorem slTwoF_mem_facetLattice {x : ℝ} {m : ℤ} (h : -(2 * x) ≤ m) :
    slTwoF p m ∈ (slTwoLattices p).facetLattice {x} := by
  refine LieSubalgebra.subset_lieSpan (Or.inr ?_)
  simp only [Set.mem_iUnion]
  refine ⟨true, m, fun y hy => ?_, Submodule.mem_span_singleton_self _⟩
  rw [Set.mem_singleton_iff] at hy; subst hy; rw [a1_root'_true]; linarith

theorem slTwoH_mem_facetLattice (x : ℝ) (a : ℤ_[p]) :
    a • slTwoH p 0 ∈ (slTwoLattices p).facetLattice {x} :=
  LieSubalgebra.subset_lieSpan (Or.inl (Submodule.smul_mem _ a
    (Submodule.mem_span_singleton_self _)))

theorem slTwoE_mem_facetLatticePlus {x : ℝ} {m : ℤ} (h : 2 * x < m)
    (z : (slTwoLattices p).facetLattice {x}) (hz : (z : slTwo p) = slTwoE p m) :
    z ∈ (slTwoLattices p).facetLatticePlus {x} := by
  refine LieSubmodule.subset_lieSpan (Or.inr ?_)
  simp only [Set.mem_iUnion]
  refine ⟨false, m, fun y hy => ?_, ?_⟩
  · rw [Set.mem_singleton_iff] at hy; subst hy; rw [a1_root'_false]; linarith
  · rw [SetLike.mem_coe, hz]; exact Submodule.mem_span_singleton_self _

theorem slTwoF_mem_facetLatticePlus {x : ℝ} {m : ℤ} (h : -(2 * x) < m)
    (z : (slTwoLattices p).facetLattice {x}) (hz : (z : slTwo p) = slTwoF p m) :
    z ∈ (slTwoLattices p).facetLatticePlus {x} := by
  refine LieSubmodule.subset_lieSpan (Or.inr ?_)
  simp only [Set.mem_iUnion]
  refine ⟨true, m, fun y hy => ?_, ?_⟩
  · rw [Set.mem_singleton_iff] at hy; subst hy; rw [a1_root'_true]; linarith
  · rw [SetLike.mem_coe, hz]; exact Submodule.mem_span_singleton_self _

theorem slTwoH_mem_facetLatticePlus (x : ℝ) (a : ℤ_[p])
    (z : (slTwoLattices p).facetLattice {x}) (hz : (z : slTwo p) = a • slTwoH p 1) :
    z ∈ (slTwoLattices p).facetLatticePlus {x} := by
  refine LieSubmodule.subset_lieSpan (Or.inl ?_)
  rw [SetLike.mem_coe, hz]
  exact Submodule.smul_mem _ a (Submodule.mem_span_singleton_self _)

/-- Every `𝔤_x` lies in its box (`x ∈ ℝ` arbitrary). -/
theorem slTwo_facetLattice_le_box (x : ℝ) :
    (slTwoLattices p).facetLattice {x} ≤ slTwoBoxAlg p x := by
  rw [AffineRootLattices.facetLattice, LieSubalgebra.lieSpan_le]
  rintro w (hw | hw)
  · intro i j
    refine (slTwo_norm_entry_of_mem_span p hw i j).trans ?_
    fin_cases i <;> fin_cases j <;> simp [slTwoH, slTwoWt] <;> positivity
  · simp only [Set.mem_iUnion] at hw
    obtain ⟨b, m, hm, hw⟩ := hw
    have h0 := hm x rfl
    intro i j
    refine (slTwo_norm_entry_of_mem_span p hw i j).trans ?_
    cases b
    · have hc : ⌈2 * x⌉ ≤ m := Int.ceil_le.2 (by rw [a1_root'_false] at h0; linarith)
      fin_cases i <;> fin_cases j <;> simp [slTwoRoot, slTwoE, slTwoWt] <;>
        first | positivity | simpa using slTwo_norm_zpow_anti p hc
    · have hd : ⌈-(2 * x)⌉ ≤ m := Int.ceil_le.2 (by rw [a1_root'_true] at h0; linarith)
      fin_cases i <;> fin_cases j <;> simp [slTwoRoot, slTwoF, slTwoWt] <;>
        first | positivity | simpa using slTwo_norm_zpow_anti p hd

/-- The box of `𝔤_x^+`, as a Lie ideal of `𝔤_x`. -/
def slTwoPlusIdeal (x : ℝ) : LieIdeal ℤ_[p] ((slTwoLattices p).facetLattice {x}) :=
  { (slTwoBox p (slTwoWt 1 (1 - ⌈-(2 * x)⌉) (1 - ⌈2 * x⌉) 1)).comap
      ((slTwoLattices p).facetLattice {x} : Submodule ℤ_[p] (slTwo p)).subtype with
    lie_mem := fun {y m} hm => by
      have hy := slTwo_facetLattice_le_box p x y.2
      have h := slTwo_ceil_bounds x
      show ((⁅y, m⁆ : (slTwoLattices p).facetLattice {x}) : slTwo p) ∈ slTwoBox p _
      rw [LieSubalgebra.coe_bracket]
      refine slTwo_lie_mem_box p (u := slTwoWt 0 ⌈2 * x⌉ ⌈-(2 * x)⌉ 0) ?_ ?_ hy hm <;>
        (intro i k j; fin_cases i <;> fin_cases k <;> fin_cases j <;> simp [slTwoWt] <;> omega) }

theorem mem_slTwoPlusIdeal {x : ℝ} {z : (slTwoLattices p).facetLattice {x}} :
    z ∈ slTwoPlusIdeal p x ↔
      (z : slTwo p) ∈ slTwoBox p (slTwoWt 1 (1 - ⌈-(2 * x)⌉) (1 - ⌈2 * x⌉) 1) := Iff.rfl

/-- Every `𝔤_x^+` lies in its box (`x ∈ ℝ` arbitrary). -/
theorem slTwo_facetLatticePlus_le (x : ℝ) :
    (slTwoLattices p).facetLatticePlus {x} ≤ slTwoPlusIdeal p x := by
  rw [AffineRootLattices.facetLatticePlus, LieSubmodule.lieSpan_le]
  rintro z (hz | hz)
  · rw [SetLike.mem_coe, mem_slTwoPlusIdeal]
    intro i j
    refine (slTwo_norm_entry_of_mem_span p hz i j).trans ?_
    fin_cases i <;> fin_cases j <;> simp [slTwoH, slTwoWt] <;> positivity
  · simp only [Set.mem_iUnion] at hz
    obtain ⟨b, m, hm, hz⟩ := hz
    have h0 := hm x rfl
    rw [SetLike.mem_coe, mem_slTwoPlusIdeal]
    intro i j
    refine (slTwo_norm_entry_of_mem_span p hz i j).trans ?_
    cases b
    · have hc : 1 - ⌈-(2 * x)⌉ ≤ m := by
        have : -m < ⌈-(2 * x)⌉ := Int.lt_ceil.2 (by rw [a1_root'_false] at h0; push_cast; linarith)
        omega
      fin_cases i <;> fin_cases j <;> simp [slTwoRoot, slTwoE, slTwoWt] <;>
        first | positivity | simpa using slTwo_norm_zpow_anti p hc
    · have hd : 1 - ⌈2 * x⌉ ≤ m := by
        have : -m < ⌈2 * x⌉ := Int.lt_ceil.2 (by rw [a1_root'_true] at h0; push_cast; linarith)
        omega
      fin_cases i <;> fin_cases j <;> simp [slTwoRoot, slTwoF, slTwoWt] <;>
        first | positivity | simpa using slTwo_norm_zpow_anti p hd

theorem slTwoH_neg_one_not_mem_facetLattice (x : ℝ) :
    slTwoH p (-1) ∉ (slTwoLattices p).facetLattice {x} := fun h => by
  have h1 : ‖(p : ℚ_[p]) ^ (-1 : ℤ)‖ ≤ ‖(p : ℚ_[p]) ^ (0 : ℤ)‖ :=
    slTwo_facetLattice_le_box p x h 0 0
  exact absurd h1 (not_le.2 (slTwo_norm_zpow_strictAnti p (by norm_num)))

theorem slTwoH_zero_not_mem_facetLatticePlus (x : ℝ) (z : (slTwoLattices p).facetLattice {x})
    (hz : (z : slTwo p) = slTwoH p 0) : z ∉ (slTwoLattices p).facetLatticePlus {x} := fun h => by
  have h1 := (mem_slTwoPlusIdeal p).1 (slTwo_facetLatticePlus_le p x h) 0 0
  rw [hz] at h1
  have h2 : ‖(p : ℚ_[p]) ^ (0 : ℤ)‖ ≤ ‖(p : ℚ_[p]) ^ (1 : ℤ)‖ := h1
  exact absurd h2 (not_le.2 (slTwo_norm_zpow_strictAnti p (by norm_num)))

theorem zero_mem_closure_baseAlcove : (0 : ℝ) ∈ closure baseAlcove := by
  rw [closure_baseAlcove]; exact ⟨by norm_num, le_rfl⟩

theorem quarter_mem_closure_baseAlcove : (-1 / 4 : ℝ) ∈ closure baseAlcove :=
  subset_closure ⟨by norm_num, by norm_num⟩

variable (Γ : Type*) [Group Γ] [MulAction Γ (slTwo p)]

/-- Root-sensitive (`SL₂`, base alcove `C`): `E = p^0 E ∈ 𝔤_{-α+0}` lies in `𝔤_0`, as
`-2x ≥ 0` at `x = 0 ∈ C̄ = [-1/2, 0]`. -/
theorem slTwoE_mem_compactElements :
    slTwoE p 0 ∈ (slTwoLattices p).compactElements Γ baseAlcove :=
  Set.mem_iUnion.2 ⟨1, slTwoE p 0, Set.mem_iUnion₂.2 ⟨0, zero_mem_closure_baseAlcove,
    slTwoE_mem_facetLattice p (by norm_num)⟩, one_smul _ _⟩

/-- Root-sensitive (union over `C̄`): `E + εF ∈ 𝔤_0` for every `ε ∈ ℤ_p` (in particular for a unit),
as both `E ∈ 𝔤_{-α+0}` and `F ∈ 𝔤_{α+0}` lie in `𝔤_x` at the vertex `x = 0 ∈ C̄`. No single
point of the open alcove `C` has both, so an intersection over `C̄` would exclude it. -/
theorem slTwoE_add_smul_F_mem_compactElements (ε : ℤ_[p]) :
    slTwoE p 0 + ε • slTwoF p 0 ∈ (slTwoLattices p).compactElements Γ baseAlcove :=
  Set.mem_iUnion.2 ⟨1, _, Set.mem_iUnion₂.2 ⟨0, zero_mem_closure_baseAlcove,
    add_mem (slTwoE_mem_facetLattice p (by norm_num))
      (LieSubalgebra.smul_mem _ ε (slTwoF_mem_facetLattice p (by norm_num)))⟩, one_smul _ _⟩

/-- Root-sensitive (`SL₂`, base alcove `C`, `Ad` trivial): `p^{-1} H` is not in `𝔤_0`: every `𝔤_x`
(`x ∈ ℝ`) has integral diagonal entries. -/
theorem slTwoH_neg_one_not_mem_compactElements (htriv : ∀ (g : Γ) (x : slTwo p), g • x = x) :
    slTwoH p (-1) ∉ (slTwoLattices p).compactElements Γ baseAlcove := by
  intro h
  obtain ⟨g, y, hy, hgy⟩ := Set.mem_iUnion.1 h
  dsimp only at hgy
  rw [htriv] at hgy
  subst hgy
  obtain ⟨x, -, hx⟩ := Set.mem_iUnion₂.1 hy
  exact slTwoH_neg_one_not_mem_facetLattice p x hx

/-- Root-sensitive (`SL₂`, base alcove `C`): `p E ∈ 𝔤_{-α+1}` lies in `𝔤_{0+}`, as `-2x + 1 > 0`
at `x = 0 ∈ C̄`. -/
theorem slTwoE_one_mem_topologicallyNilpotentElements :
    slTwoE p 1 ∈ (slTwoLattices p).topologicallyNilpotentElements Γ baseAlcove :=
  Set.mem_iUnion.2 ⟨1, slTwoE p 1, Set.mem_iUnion₂.2 ⟨0, zero_mem_closure_baseAlcove,
    ⟨⟨_, slTwoE_mem_facetLattice p (by norm_num)⟩,
      slTwoE_mem_facetLatticePlus p (by norm_num) _ rfl, rfl⟩⟩, one_smul _ _⟩

/-- Root-sensitive (union over `C̄`): `E + pF ∈ 𝔤_{0+}`, as `E ∈ 𝔤_{-α+0}` and `pF ∈ 𝔤_{α+1}` lie
in `𝔤_x^+` at `x = -1/4 ∈ C` (`-2x > 0`, `2x + 1 > 0`). Its eigenvalues `±√p` have valuation
`1/2`; an intersection over `C̄` would exclude it. -/
theorem slTwoE_add_pF_mem_topologicallyNilpotentElements :
    slTwoE p 0 + slTwoF p 1 ∈ (slTwoLattices p).topologicallyNilpotentElements Γ baseAlcove := by
  have hE := slTwoE_mem_facetLattice p (x := -1 / 4) (m := 0) (by norm_num)
  have hF := slTwoF_mem_facetLattice p (x := -1 / 4) (m := 1) (by norm_num)
  refine Set.mem_iUnion.2 ⟨1, _, Set.mem_iUnion₂.2 ⟨-1 / 4, quarter_mem_closure_baseAlcove,
    ⟨⟨_, hE⟩ + ⟨_, hF⟩, add_mem ?_ ?_, rfl⟩⟩, one_smul _ _⟩
  · exact slTwoE_mem_facetLatticePlus p (x := -1 / 4) (m := 0) (by norm_num) _ rfl
  · exact slTwoF_mem_facetLatticePlus p (x := -1 / 4) (m := 1) (by norm_num) _ rfl

/-- Root-sensitive (`SL₂`, `Ad` trivial): `H` is not in `𝔤_{0+}`: every `𝔤_x^+` (`x ∈ ℝ`) has
diagonal entries in `p ℤ_p`. -/
theorem slTwoH_zero_not_mem_topologicallyNilpotentElements
    (htriv : ∀ (g : Γ) (x : slTwo p), g • x = x) :
    slTwoH p 0 ∉ (slTwoLattices p).topologicallyNilpotentElements Γ baseAlcove := by
  intro h
  obtain ⟨g, y, hy, hgy⟩ := Set.mem_iUnion.1 h
  dsimp only at hgy
  rw [htriv] at hgy
  subst hgy
  obtain ⟨x, -, z, hz, hzy⟩ := Set.mem_iUnion₂.1 hy
  exact slTwoH_zero_not_mem_facetLatticePlus p x z hzy hz

end SL2

section SL2Test

open Matrix

variable (p : ℕ) [hp : Fact p.Prime]

/-- `Ad` is conjugation by `GL₂(ℚ_p)`. -/
def IsConjAction [MulAction (GL (Fin 2) ℚ_[p]) (slTwo p)] : Prop :=
  ∀ (g : GL (Fin 2) ℚ_[p]) (X : slTwo p),
    (g • X : slTwo p).1 =
      (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) * X.1 * ((g⁻¹ : GL (Fin 2) ℚ_[p]) : Matrix _ _ ℚ_[p])

theorem det_conj_gl (g : GL (Fin 2) ℚ_[p]) (A : Matrix (Fin 2) (Fin 2) ℚ_[p]) :
    ((g : Matrix (Fin 2) (Fin 2) ℚ_[p]) * A * ((g⁻¹ : GL (Fin 2) ℚ_[p]) : Matrix _ _ ℚ_[p])).det =
      A.det := by
  rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, Units.mul_inv,
    Matrix.det_one, one_mul]

theorem slTwo_trace_entry (X : slTwo p) : X.1 1 1 = -X.1 0 0 := by
  have htr : X.1.trace = 0 := X.2
  rw [Matrix.trace_fin_two] at htr
  linear_combination htr

/-- A trace-zero `X` with a nonzero off-diagonal entry is conjugate to `!![0, -det X / t; t, 0]`
(the matrix of `X` in the basis `v, X v / t`, `v` a standard basis vector). -/
theorem slTwo_exists_conj (X : slTwo p) {t : ℚ_[p]} (ht : t ≠ 0)
    (hbc : X.1 1 0 ≠ 0 ∨ X.1 0 1 ≠ 0) : ∃ g : GL (Fin 2) ℚ_[p],
      (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) * !![0, -X.1.det / t; t, 0] =
        X.1 * (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) := by
  have h11 := slTwo_trace_entry p X
  rcases hbc with hc | hb
  · have hg : (!![1, X.1 0 0 / t; 0, X.1 1 0 / t] : Matrix (Fin 2) (Fin 2) ℚ_[p]).det ≠ 0 := by
      simp [Matrix.det_fin_two_of, hc, ht]
    refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero _ hg, ?_⟩
    change !![1, X.1 0 0 / t; 0, X.1 1 0 / t] * _ = X.1 * !![1, X.1 0 0 / t; 0, X.1 1 0 / t]
    rw [Matrix.det_fin_two, h11]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h11] <;>
      field_simp <;> ring
  · have hg : (!![0, X.1 0 1 / t; 1, -X.1 0 0 / t] : Matrix (Fin 2) (Fin 2) ℚ_[p]).det ≠ 0 := by
      simp [Matrix.det_fin_two_of, hb, ht]
    refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero _ hg, ?_⟩
    change !![0, X.1 0 1 / t; 1, -X.1 0 0 / t] * _ = X.1 * !![0, X.1 0 1 / t; 1, -X.1 0 0 / t]
    rw [Matrix.det_fin_two, h11]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h11] <;>
      field_simp <;> ring

theorem slTwo_companion_coe (a : ℤ_[p]) (m : ℤ) :
    (a • slTwoE p 0 + slTwoF p m : slTwo p).1 = !![0, (a : ℚ_[p]); (p : ℚ_[p]) ^ m, 0] := by
  change (a • slTwoE p 0 : slTwo p).1 + (slTwoF p m).1 = _
  rw [slTwo_smul_coe]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply]
  fin_cases i <;> fin_cases j <;> simp [slTwoE, slTwoF, Algebra.smul_def, PadicInt.algebraMap_apply]

theorem slTwo_norm_div_p_le {x : ℚ_[p]} (hx : ‖x‖ < 1) : ‖x / p‖ ≤ 1 := by
  have h := (Padic.norm_le_pow_iff_norm_lt_pow_add_one x (-1)).2 (by simpa using hx)
  rw [norm_div, Padic.norm_p, div_inv_eq_mul]
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  rw [_root_.zpow_neg_one] at h
  calc ‖x‖ * p ≤ (p : ℝ)⁻¹ * p := mul_le_mul_of_nonneg_right h hp0.le
    _ = 1 := inv_mul_cancel₀ hp0.ne'

theorem slTwo_diag_eq {X : slTwo p} (hc : X.1 1 0 = 0) (hb : X.1 0 1 = 0) (a : ℤ_[p]) (m : ℤ)
    (ha : (a : ℚ_[p]) * (p : ℚ_[p]) ^ m = X.1 0 0) : a • slTwoH p m = X := by
  have h11 := slTwo_trace_entry p X
  apply Subtype.ext
  rw [slTwo_smul_coe]
  ext i j
  simp only [Matrix.smul_apply]
  fin_cases i <;> fin_cases j <;>
    simp [slTwoH, Algebra.smul_def, PadicInt.algebraMap_apply, hb, hc, h11, ← ha]

variable [MulAction (GL (Fin 2) ℚ_[p]) (slTwo p)]

theorem slTwo_smul_eq_of_conj (hAd : IsConjAction p) {X Y : slTwo p} {g : GL (Fin 2) ℚ_[p]}
    {M : Matrix (Fin 2) (Fin 2) ℚ_[p]} (hY : Y.1 = M)
    (hg : (g : Matrix _ _ ℚ_[p]) * M = X.1 * (g : Matrix _ _ ℚ_[p])) :
    g • Y = X := by
  apply Subtype.ext
  change (g • Y : slTwo p).1 = X.1
  rw [hAd g Y, hY, hg, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]

/-- Test (node nt-def-set-of-compact-elements-p-adic-lie-algebra, `GL_n` form at `n = 2`, on the
trace-zero part `𝔰𝔩₂(ℚ_p)`, `Ad` = conjugation by `GL₂(ℚ_p)`): `X ∈ 𝔤_0` iff its eigenvalues
`±√(-det X)` have non-negative valuation, i.e. `‖det X‖ ≤ 1`. -/
theorem test_compactElements (hAd : IsConjAction p) (X : slTwo p) :
    X ∈ (slTwoLattices p).compactElements (GL (Fin 2) ℚ_[p]) baseAlcove ↔
      ‖X.1.det‖ ≤ 1 := by
  constructor
  · intro h
    obtain ⟨g, Y, hY, rfl⟩ := Set.mem_iUnion.1 h
    obtain ⟨x, -, hx⟩ := Set.mem_iUnion₂.1 hY
    rw [hAd g Y, det_conj_gl]
    have h := slTwo_norm_det_le p (k := 0) (slTwo_facetLattice_le_box p x hx) (by simp [slTwoWt])
      (by simpa [slTwoWt] using (slTwo_ceil_bounds x).1)
    simpa using h
  · intro hdet
    by_cases hbc : X.1 1 0 ≠ 0 ∨ X.1 0 1 ≠ 0
    · obtain ⟨g, hg⟩ := slTwo_exists_conj p X one_ne_zero hbc
      let a : ℤ_[p] := ⟨-X.1.det, by rwa [norm_neg]⟩
      refine Set.mem_iUnion.2 ⟨g, a • slTwoE p 0 + slTwoF p 0,
        Set.mem_iUnion₂.2 ⟨0, zero_mem_closure_baseAlcove, ?_⟩,
        slTwo_smul_eq_of_conj p hAd ?_ hg⟩
      · exact add_mem (LieSubalgebra.smul_mem _ a (slTwoE_mem_facetLattice p (by norm_num)))
          (slTwoF_mem_facetLattice p (by norm_num))
      · rw [slTwo_companion_coe]; simp [a]
    · push Not at hbc
      obtain ⟨hc, hb⟩ := hbc
      have h11 := slTwo_trace_entry p X
      have ha : ‖X.1 0 0‖ ≤ 1 := by
        rw [Matrix.det_fin_two, hc, hb, h11] at hdet
        simp only [mul_zero, sub_zero, norm_neg, norm_mul] at hdet
        nlinarith [norm_nonneg (X.1 0 0)]
      let a : ℤ_[p] := ⟨X.1 0 0, ha⟩
      refine Set.mem_iUnion.2 ⟨1, a • slTwoH p 0,
        Set.mem_iUnion₂.2 ⟨0, zero_mem_closure_baseAlcove, slTwoH_mem_facetLattice p 0 _⟩, ?_⟩
      dsimp only
      rw [one_smul]
      exact slTwo_diag_eq p hc hb _ 0 (by simp [a])

/-- Test (node nt-def-topologically-nilpotent-elements, `GL_n` form at `n = 2`, on the trace-zero
part, `Ad` = conjugation by `GL₂(ℚ_p)`): `X ∈ 𝔤_{0+}` iff its eigenvalues `±√(-det X)` have
positive valuation, i.e. `‖det X‖ < 1`. -/
theorem test_topologicallyNilpotentElements (hAd : IsConjAction p) (X : slTwo p) :
    X ∈ (slTwoLattices p).topologicallyNilpotentElements (GL (Fin 2) ℚ_[p]) baseAlcove ↔
      ‖X.1.det‖ < 1 := by
  constructor
  · intro h
    obtain ⟨g, Y, hY, rfl⟩ := Set.mem_iUnion.1 h
    obtain ⟨x, -, z, hz, rfl⟩ := Set.mem_iUnion₂.1 hY
    rw [hAd g _, det_conj_gl]
    have hb := slTwo_ceil_bounds x
    have h := slTwo_norm_det_le p (k := 1)
      ((mem_slTwoPlusIdeal p).1 (slTwo_facetLatticePlus_le p x hz))
      (by simp [slTwoWt]) (by simp [slTwoWt]; omega)
    exact h.trans_lt (by simpa using slTwo_norm_zpow_strictAnti p (m := 0) (n := 1) one_pos)
  · intro hdet
    by_cases hbc : X.1 1 0 ≠ 0 ∨ X.1 0 1 ≠ 0
    · obtain ⟨g, hg⟩ := slTwo_exists_conj p X (slTwo_p_ne_zero p) hbc
      let a : ℤ_[p] := ⟨-X.1.det / p, slTwo_norm_div_p_le p (by rwa [norm_neg])⟩
      have hE := slTwoE_mem_facetLattice p (x := -1 / 4) (m := 0) (by norm_num)
      have hF := slTwoF_mem_facetLattice p (x := -1 / 4) (m := 1) (by norm_num)
      refine Set.mem_iUnion.2 ⟨g, a • slTwoE p 0 + slTwoF p 1,
        Set.mem_iUnion₂.2 ⟨-1 / 4, quarter_mem_closure_baseAlcove,
          ⟨a • ⟨_, hE⟩ + ⟨_, hF⟩, add_mem (SMulMemClass.smul_mem a ?_) ?_, rfl⟩⟩,
        slTwo_smul_eq_of_conj p hAd ?_ hg⟩
      · exact slTwoE_mem_facetLatticePlus p (x := -1 / 4) (m := 0) (by norm_num) _ rfl
      · exact slTwoF_mem_facetLatticePlus p (x := -1 / 4) (m := 1) (by norm_num) _ rfl
      · rw [slTwo_companion_coe]; simp [a]
    · push Not at hbc
      obtain ⟨hc, hb⟩ := hbc
      have h11 := slTwo_trace_entry p X
      have ha : ‖X.1 0 0‖ < 1 := by
        rw [Matrix.det_fin_two, hc, hb, h11] at hdet
        simp only [mul_zero, sub_zero, norm_neg, norm_mul] at hdet
        nlinarith [norm_nonneg (X.1 0 0)]
      let a : ℤ_[p] := ⟨X.1 0 0 / p, slTwo_norm_div_p_le p ha⟩
      have hH := slTwoH_mem_facetLattice p (-1 / 4) (a * p)
      refine Set.mem_iUnion.2 ⟨1, _, Set.mem_iUnion₂.2 ⟨-1 / 4, quarter_mem_closure_baseAlcove,
        ⟨⟨_, hH⟩, slTwoH_mem_facetLatticePlus p _ a _ ?_, rfl⟩⟩, ?_⟩
      · change (a * p) • slTwoH p 0 = a • slTwoH p 1
        rw [mul_smul, slTwo_p_smul_H, zero_add]
      · dsimp only
        rw [one_smul]
        exact slTwo_diag_eq p hc hb _ 0 (by
          rw [zpow_zero, mul_one, PadicInt.coe_mul, PadicInt.coe_natCast]
          exact div_mul_cancel₀ _ (slTwo_p_ne_zero p))

end SL2Test

section SL2Tail

variable (p : ℕ) [hp : Fact p.Prime]

end SL2Tail

/-- The Chevalley lattices of `𝔰𝔩₂(ℚ₃)` over `ℤ₃` for the root pairing `a1` of `SL₂`:
`𝔞_m = 3^m ℤ₃ H`, `𝔤_{α+m} = 3^m ℤ₃ F`, `𝔤_{-α+m} = 3^m ℤ₃ E`.
See more: clay-harmonic-analysis-trace-formula, §3.2, prose (`G = SL₂`, semisimple, `ℤ`-split). -/
def slTwoLatticesThree : a1.AffineRootLattices ℤ_[3] (slTwo 3) :=
  slTwoLattices 3

/-- Non-degeneracy of `slTwoLatticesThree`: at the vertex `x = 0`, `E` lies in `𝔤_0` but not in
`𝔤_0^+` (`L_0 ≠ 0`). -/
theorem slTwoLatticesThree_E_mem :
    slTwoE 3 0 ∈ slTwoLatticesThree.facetLattice {0} ∧
      ∀ z : slTwoLatticesThree.facetLattice {0}, (z : slTwo 3) = slTwoE 3 0 →
        z ∉ slTwoLatticesThree.facetLatticePlus {0} := by
  refine ⟨LieSubalgebra.subset_lieSpan (Or.inr ?_), fun z hz h => ?_⟩
  · simp only [Set.mem_iUnion]
    exact ⟨false, 0, fun x hx => by simp_all [a1_root'], Submodule.mem_span_singleton_self _⟩
  · have h1 : ‖(z : slTwo 3).1 0 1‖ < 1 := slTwo_facetLatticePlus_zero_le 3 h 0 1
    rw [hz] at h1
    simp [slTwoE] at h1

theorem lmul_injective : Function.Injective (Algebra.lmul ℚ ℚ) := fun a b h => by
  simpa using LinearMap.congr_fun h 1

/-- The reductive datum of `GL₁` over `ℚ`: trivial `Ad`, the standard representation, no proper
Levi subalgebra. -/
def gl1Datum : LieAlgebra.ReductiveDatum ℚ ℚˣ ℚ ℚ where
  adjoint _ := LieEquiv.refl
  adjoint_mul _ _ _ := rfl
  rep := (Algebra.lmul ℚ ℚ).toLieHom
  rep_injective := lmul_injective
  isNilpotent_rep_adjoint _ _ := Iff.rfl
  properLevi := ∅
  properLevi_ne_top _ h := h.elim
  map_mem_properLevi _ _ h := h.elim

/-- `GL₁` has exactly one distinguished nilpotent orbit, the trivial one. -/
theorem gl1_distinguishedNilpotentOrbits : gl1Datum.distinguishedNilpotentOrbits = {{0}} := by
  ext O
  simp only [LieAlgebra.ReductiveDatum.distinguishedNilpotentOrbits, Set.mem_ofPred_eq,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨e, he, rfl, -⟩
    have he' : IsNilpotent (Algebra.lmul ℚ ℚ e) := he
    rw [IsNilpotent.map_iff lmul_injective, isNilpotent_iff_eq_zero] at he'
    subst he'
    ext x; simp [gl1Datum]
  · rintro rfl
    refine ⟨0, by rw [map_zero]; exact IsNilpotent.zero, ?_, fun l hl => hl.elim⟩
    ext x; simp [gl1Datum]

/-- Non-instance: an orbit meeting a proper Levi subalgebra is not distinguished. -/
theorem not_mem_distinguished_of_mem_levi {R H 𝔥 V : Type*} [CommRing R] [Group H] [LieRing 𝔥]
    [LieAlgebra R 𝔥] [AddCommGroup V] [Module R V] (D : LieAlgebra.ReductiveDatum R H 𝔥 V)
    {O : Set 𝔥} {l : LieSubalgebra R 𝔥} (hl : l ∈ D.properLevi) {x : 𝔥} (hxO : x ∈ O)
    (hxl : x ∈ l) : O ∉ D.distinguishedNilpotentOrbits := by
  rintro ⟨e, -, -, hd⟩
  exact Set.disjoint_left.1 (hd l hl) hxO hxl

/-- A distinguished orbit is a whole `Ad(H)`-orbit: it is `Ad(h)`-stable. -/
theorem adjoint_image_distinguished {R H 𝔥 V : Type*} [CommRing R] [Group H] [LieRing 𝔥]
    [LieAlgebra R 𝔥] [AddCommGroup V] [Module R V] (D : LieAlgebra.ReductiveDatum R H 𝔥 V)
    {O : Set 𝔥} (hO : O ∈ D.distinguishedNilpotentOrbits) (h : H) : D.adjoint h '' O = O := by
  obtain ⟨e, -, rfl, -⟩ := hO
  ext x
  simp only [Set.mem_image, Set.mem_range]
  constructor
  · rintro ⟨_, ⟨g, rfl⟩, rfl⟩; exact ⟨h * g, D.adjoint_mul h g e⟩
  · rintro ⟨g, rfl⟩
    exact ⟨_, ⟨h⁻¹ * g, rfl⟩, by rw [← D.adjoint_mul, mul_inv_cancel_left]⟩

section GL2

open Matrix

variable (K : Type*) [CommRing K]

/-- The diagonal torus `𝔱 ⊆ 𝔤𝔩₂(K)`. -/
def glTwoTorus : LieSubalgebra K (Matrix (Fin 2) (Fin 2) K) where
  carrier := {A | A 0 1 = 0 ∧ A 1 0 = 0}
  add_mem' {A B} hA hB := ⟨by simp [hA.1, hB.1], by simp [hA.2, hB.2]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' c {A} hA := ⟨by simp [hA.1], by simp [hA.2]⟩
  lie_mem' {A B} hA hB := by
    obtain ⟨a1, a2⟩ := hA
    obtain ⟨b1, b2⟩ := hB
    show ⁅A, B⁆ 0 1 = 0 ∧ ⁅A, B⁆ 1 0 = 0
    constructor <;> simp [Ring.lie_def, mul_apply, Fin.sum_univ_two, a1, a2, b1, b2, mul_comm]

theorem mem_glTwoTorus {A : Matrix (Fin 2) (Fin 2) K} :
    A ∈ glTwoTorus K ↔ A 0 1 = 0 ∧ A 1 0 = 0 := Iff.rfl

/-- `Ad(g)`: conjugation by `g ∈ GL₂(K)`. -/
def glTwoAd (g : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K ≃ₗ⁅K⁆ Matrix (Fin 2) (Fin 2) K :=
  Matrix.lieConj (g : Matrix (Fin 2) (Fin 2) K) inferInstance

theorem glTwoAd_apply (g : GL (Fin 2) K) (A : Matrix (Fin 2) (Fin 2) K) :
    glTwoAd K g A = (g : Matrix (Fin 2) (Fin 2) K) * A * (g : Matrix (Fin 2) (Fin 2) K)⁻¹ :=
  Matrix.lieConj_apply _ _ _

theorem glTwoAd_mul (g h : GL (Fin 2) K) (A : Matrix (Fin 2) (Fin 2) K) :
    glTwoAd K (g * h) A = glTwoAd K g (glTwoAd K h A) := by
  simp only [glTwoAd_apply, Units.val_mul, Matrix.mul_inv_rev, Matrix.mul_assoc]

/-- The proper Levi subalgebras of `𝔤𝔩₂` over `K`: the conjugates of `𝔱`. -/
def glTwoLevi : Set (LieSubalgebra K (Matrix (Fin 2) (Fin 2) K)) :=
  Set.range fun g => (glTwoTorus K).map (glTwoAd K g).toLieHom

theorem isNilpotent_lieEquivMatrix'_symm (A : Matrix (Fin 2) (Fin 2) K) :
    IsNilpotent ((lieEquivMatrix' (R := K) (n := Fin 2)).symm A) ↔ IsNilpotent A := by
  rw [lieEquivMatrix'_symm_apply]
  exact IsNilpotent.map_iff (f := Matrix.toLinAlgEquiv' (R := K) (n := Fin 2))
    (Matrix.toLinAlgEquiv' (R := K) (n := Fin 2)).injective

theorem isNilpotent_units_conj {M : Type*} [MonoidWithZero M] (u : Mˣ) {x : M}
    (hx : IsNilpotent x) : IsNilpotent ((u : M) * x * ↑u⁻¹) := by
  obtain ⟨n, hn⟩ := hx
  exact ⟨n, by rw [Units.conj_pow, hn, mul_zero, zero_mul]⟩

theorem isNilpotent_glTwoAd (g : GL (Fin 2) K) (A : Matrix (Fin 2) (Fin 2) K) :
    IsNilpotent (glTwoAd K g A) ↔ IsNilpotent A := by
  rw [glTwoAd_apply, ← Matrix.coe_units_inv]
  refine ⟨fun h => ?_, isNilpotent_units_conj g⟩
  simpa [mul_assoc] using isNilpotent_units_conj g⁻¹ h

/-- The reductive datum of `GL₂` over a nonzero commutative ring `K`: conjugation, the standard
representation, the conjugates of `𝔱` (the witness module's `gl2DatumOf`). -/
def glTwoDatumOf [Nontrivial K] :
    LieAlgebra.ReductiveDatum K (GL (Fin 2) K) (Matrix (Fin 2) (Fin 2) K) (Fin 2 → K) where
  adjoint := glTwoAd K
  adjoint_mul := glTwoAd_mul K
  rep := (lieEquivMatrix' (R := K) (n := Fin 2)).symm.toLieHom
  rep_injective := (lieEquivMatrix' (R := K) (n := Fin 2)).symm.injective
  isNilpotent_rep_adjoint g A := by
    change IsNilpotent ((lieEquivMatrix' (R := K) (n := Fin 2)).symm (glTwoAd K g A)) ↔
      IsNilpotent ((lieEquivMatrix' (R := K) (n := Fin 2)).symm A)
    rw [isNilpotent_lieEquivMatrix'_symm, isNilpotent_lieEquivMatrix'_symm, isNilpotent_glTwoAd]
  properLevi := glTwoLevi K
  properLevi_ne_top := by
    rintro _ ⟨g, rfl⟩ h
    dsimp only at h
    have hE : glTwoAd K g (Matrix.single 0 1 1) ∈
        (glTwoTorus K).map (glTwoAd K g).toLieHom := by rw [h]; exact LieSubalgebra.mem_top _
    obtain ⟨y, hy, hyE⟩ := (LieSubalgebra.mem_map _ _ _).1 hE
    have : y = Matrix.single 0 1 1 := (glTwoAd K g).injective hyE
    have h01 := ((mem_glTwoTorus K).1 hy).1
    rw [this] at h01
    simp at h01
  map_mem_properLevi := by
    rintro h _ ⟨g, rfl⟩
    refine ⟨h * g, ?_⟩
    ext x
    simp only [LieSubalgebra.mem_map, LieEquiv.coe_toLieHom, glTwoAd_mul]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, rfl⟩

end GL2

section GL2Field

open Matrix

variable (K : Type*) [Field K]

theorem eq_zero_of_mem_glTwoTorus_of_sq {D : Matrix (Fin 2) (Fin 2) K} (hD : D ∈ glTwoTorus K)
    (h2 : D * D = 0) : D = 0 := by
  obtain ⟨h01, h10⟩ := (mem_glTwoTorus K).1 hD
  have h00 := congrFun (congrFun h2 0) 0
  have h11 := congrFun (congrFun h2 1) 1
  simp only [mul_apply, Fin.sum_univ_two, h01, h10, mul_zero, add_zero, zero_add,
    Matrix.zero_apply] at h00 h11
  ext i j
  fin_cases i <;> fin_cases j <;> simp_all

/-- The regular nilpotent orbit, of `E₁₂`, is distinguished in `GL₂(K)`. -/
theorem glTwo_regular_mem_distinguishedNilpotentOrbits :
    Set.range (fun h => (glTwoDatumOf K).adjoint h (Matrix.single 0 1 1)) ∈
      (glTwoDatumOf K).distinguishedNilpotentOrbits := by
  refine ⟨Matrix.single 0 1 1, ?_, rfl, ?_⟩
  · refine ⟨2, ?_⟩
    change (lieEquivMatrix' (R := K) (n := Fin 2)).symm (Matrix.single 0 1 1) ^ 2 = 0
    rw [lieEquivMatrix'_symm_apply, pow_two, Module.End.mul_eq_comp, ← Matrix.toLin'_mul]
    simp
  · rintro _ ⟨g, rfl⟩
    rw [Set.disjoint_left]
    rintro _ ⟨h, rfl⟩ hl
    obtain ⟨D, hD, hDE⟩ := (LieSubalgebra.mem_map _ _ _).1 hl
    simp only [LieEquiv.coe_toLieHom] at hDE
    change glTwoAd K g D = glTwoAd K h (Matrix.single 0 1 1) at hDE
    have hD' : D = glTwoAd K (g⁻¹ * h) (Matrix.single 0 1 1) := by
      rw [glTwoAd_mul, ← hDE, ← glTwoAd_mul, inv_mul_cancel]
      simp [glTwoAd_apply]
    have h2 : D * D = 0 := by
      rw [hD', glTwoAd_apply]
      set P := ((g⁻¹ * h : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)
      have hP : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul _ (by
        rw [← Matrix.isUnit_iff_isUnit_det]; exact (g⁻¹ * h).isUnit)
      calc P * Matrix.single 0 1 1 * P⁻¹ * (P * Matrix.single 0 1 1 * P⁻¹)
          = P * (Matrix.single 0 1 1 * (P⁻¹ * P) * Matrix.single 0 1 1) * P⁻¹ := by
            simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hP, Matrix.mul_one]; simp
    have h0 := eq_zero_of_mem_glTwoTorus_of_sq K hD h2
    rw [h0, map_zero] at hDE
    have := congrFun (congrFun ((glTwoAd K h).injective (hDE.symm.trans
      (map_zero _).symm)) 0) 1
    simp at this

/-- A nilpotent `2 × 2` matrix over a field squares to zero (trace and determinant vanish). -/
theorem mul_self_eq_zero_of_isNilpotent {e : Matrix (Fin 2) (Fin 2) K} (he : IsNilpotent e) :
    e * e = 0 := by
  have htr : e.trace = 0 := (Matrix.isNilpotent_trace_of_isNilpotent he).eq_zero
  have hdet : e.det = 0 := by
    obtain ⟨n, hn⟩ := he
    refine IsNilpotent.eq_zero ⟨n, ?_⟩
    rw [← Matrix.det_pow, hn, Matrix.det_zero]
  rw [Matrix.trace_fin_two] at htr
  rw [Matrix.det_fin_two] at hdet
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two]
  · linear_combination e 0 0 * htr - hdet
  · linear_combination e 0 1 * htr
  · linear_combination e 1 0 * htr
  · linear_combination e 1 1 * htr - hdet

/-- A nonzero square-zero `2 × 2` matrix over a field is conjugate to `E₁₂`. -/
theorem exists_glTwoAd_eq {e : Matrix (Fin 2) (Fin 2) K} (h2 : e * e = 0) (he : e ≠ 0) :
    ∃ g : GL (Fin 2) K, glTwoAd K g (Matrix.single 0 1 1) = e := by
  have key : ∃ g : Matrix (Fin 2) (Fin 2) K, g.det ≠ 0 ∧ g * Matrix.single 0 1 1 = e * g := by
    have h00 := congrFun (congrFun h2 0) 0
    have h01 := congrFun (congrFun h2 0) 1
    have h10 := congrFun (congrFun h2 1) 0
    have h11 := congrFun (congrFun h2 1) 1
    simp only [mul_apply, Fin.sum_univ_two, Matrix.zero_apply] at h00 h01 h10 h11
    by_cases hc : e 1 0 = 0
    · have ha : e 0 0 = 0 := by
        rw [hc, mul_zero, add_zero] at h00; exact mul_self_eq_zero.1 h00
      have hd : e 1 1 = 0 := by
        rw [hc, zero_mul, zero_add] at h11; exact mul_self_eq_zero.1 h11
      have hb : e 0 1 ≠ 0 := by
        intro hb; apply he; ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd]
      refine ⟨!![e 0 1, 0; 0, 1], by simp [Matrix.det_fin_two_of, hb], ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two, ha, hc, hd]
    · refine ⟨!![e 0 0, 1; e 1 0, 0], by simp [Matrix.det_fin_two_of, hc], ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two, h00, h10]
  obtain ⟨g, hg, hge⟩ := key
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero g hg, ?_⟩
  rw [glTwoAd_apply]
  change g * Matrix.single 0 1 1 * g⁻¹ = e
  rw [hge, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hg), Matrix.mul_one]

/-- Test (characterisation 3, `GL_n` form, `n = 2`, over any field): the only distinguished
nilpotent orbit of `GL₂` is the regular one. -/
theorem glTwo_distinguishedNilpotentOrbits :
    (glTwoDatumOf K).distinguishedNilpotentOrbits =
      {Set.range fun h => (glTwoDatumOf K).adjoint h (Matrix.single 0 1 1)} := by
  ext O
  rw [Set.mem_singleton_iff]
  refine ⟨?_, fun h => h ▸ glTwo_regular_mem_distinguishedNilpotentOrbits K⟩
  rintro ⟨e, hn, rfl, hd⟩
  have hn' : IsNilpotent e := (isNilpotent_lieEquivMatrix'_symm K e).1 hn
  have he : e ≠ 0 := by
    rintro rfl
    have hl : (glTwoTorus K).map (glTwoAd K 1).toLieHom ∈ (glTwoDatumOf K).properLevi := ⟨1, rfl⟩
    exact Set.disjoint_left.1 (hd _ hl) ⟨1, map_zero _⟩ (zero_mem _)
  obtain ⟨g, hg⟩ := exists_glTwoAd_eq K (mul_self_eq_zero_of_isNilpotent K hn') he
  change glTwoAd K g (Matrix.single 0 1 1) = e at hg
  ext x
  simp only [Set.mem_range]
  constructor
  · rintro ⟨h, rfl⟩
    refine ⟨h * g, ?_⟩
    change glTwoAd K (h * g) _ = glTwoAd K h e
    rw [glTwoAd_mul, hg]
  · rintro ⟨h, rfl⟩
    refine ⟨h * g⁻¹, ?_⟩
    change glTwoAd K (h * g⁻¹) e = glTwoAd K h _
    rw [← hg, ← glTwoAd_mul, inv_mul_cancel_right]

/-- The reductive datum of `GL₂` over the residue field `𝔽₃`: `GL₂(𝔽₃)` acting on `𝔤𝔩₂(𝔽₃)` by
conjugation, the standard representation on `𝔽₃²`, the proper Levi subalgebras the conjugates of
the diagonal torus; its regular nilpotent orbit is distinguished (`gl2_distinguished_test`).
See more: clay-harmonic-analysis-trace-formula, §4.1, footnote 8. -/
def glTwoDatum : LieAlgebra.ReductiveDatum (ZMod 3) (GL (Fin 2) (ZMod 3))
    (Matrix (Fin 2) (Fin 2) (ZMod 3)) (Fin 2 → ZMod 3) :=
  glTwoDatumOf (ZMod 3)

/-- Test (node `nt-def-distinguished-nilpotent-orbit`, `GL_n` form of characterisation 3) at
`GL₂(𝔽₃)`: the only distinguished nilpotent orbit is the regular one. -/
theorem gl2_distinguished_test :
    glTwoDatum.distinguishedNilpotentOrbits =
      {Set.range fun h => glTwoDatum.adjoint h (Matrix.single 0 1 1)} :=
  glTwo_distinguishedNilpotentOrbits (ZMod 3)

/-- `𝔰𝔩₂(K)`: the trace-zero matrices. -/
def slTwoOver : LieSubalgebra K (Matrix (Fin 2) (Fin 2) K) where
  carrier := {A | A.trace = 0}
  add_mem' {A B} hA hB := by
    simp only [Set.mem_ofPred_eq, trace_add] at *; rw [hA, hB, add_zero]
  zero_mem' := trace_zero _ _
  smul_mem' c {A} hA := by
    simp only [Set.mem_ofPred_eq, trace_smul] at *; rw [hA, smul_zero]
  lie_mem' {A B} _ _ := by
    simp only [Set.mem_ofPred_eq, Ring.lie_def, trace_sub, trace_mul_comm A B, sub_self]

theorem glTwoAd_inv_mul_self (g : GL (Fin 2) K) :
    ((g : Matrix (Fin 2) (Fin 2) K))⁻¹ * (g : Matrix (Fin 2) (Fin 2) K) = 1 :=
  Matrix.nonsing_inv_mul _ (by rw [← Matrix.isUnit_iff_isUnit_det]; exact g.isUnit)

theorem trace_glTwoAd (g : GL (Fin 2) K) (A : Matrix (Fin 2) (Fin 2) K) :
    (glTwoAd K g A).trace = A.trace := by
  rw [glTwoAd_apply, Matrix.trace_mul_comm, ← Matrix.mul_assoc, glTwoAd_inv_mul_self,
    Matrix.one_mul]

theorem glTwoAd_mul_mul (g : GL (Fin 2) K) (A B : Matrix (Fin 2) (Fin 2) K) :
    glTwoAd K g A * glTwoAd K g B = glTwoAd K g (A * B) := by
  simp only [glTwoAd_apply, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc _ (g : Matrix (Fin 2) (Fin 2) K), glTwoAd_inv_mul_self, Matrix.one_mul]

theorem slTwoOver_map (g : GL (Fin 2) K) :
    (slTwoOver K).map (glTwoAd K g : _ →ₗ⁅K⁆ _) = slTwoOver K := by
  ext A
  rw [LieSubalgebra.mem_map]
  constructor
  · rintro ⟨B, hB, rfl⟩
    show (glTwoAd K g B).trace = 0
    rw [trace_glTwoAd]; exact hB
  · intro hA
    refine ⟨glTwoAd K g⁻¹ A, ?_, ?_⟩
    · show (glTwoAd K g⁻¹ A).trace = 0
      rw [trace_glTwoAd]; exact hA
    · change glTwoAd K g (glTwoAd K g⁻¹ A) = A
      rw [← glTwoAd_mul, mul_inv_cancel]
      simp [glTwoAd_apply]

/-- `Ad(g)` on `𝔰𝔩₂(K)`, `g ∈ GL₂(K)`. -/
def slAd (g : GL (Fin 2) K) : slTwoOver K ≃ₗ⁅K⁆ slTwoOver K :=
  (glTwoAd K g).ofSubalgebras _ _ (slTwoOver_map K g)

theorem slAd_coe (g : GL (Fin 2) K) (X : slTwoOver K) :
    ((slAd K g X : slTwoOver K) : Matrix (Fin 2) (Fin 2) K) = glTwoAd K g X := rfl

theorem slAd_mul (g h : GL (Fin 2) K) (X : slTwoOver K) :
    slAd K (g * h) X = slAd K g (slAd K h X) :=
  Subtype.ext (by simp only [slAd_coe, glTwoAd_mul])

/-- The diagonal torus of `𝔰𝔩₂(K)`. -/
def slTwoTorus : LieSubalgebra K (slTwoOver K) := (glTwoTorus K).comap (slTwoOver K).incl

/-- `E` in `𝔰𝔩₂(K)`. -/
def slTwoEOver : slTwoOver K := ⟨Matrix.single 0 1 1, by
  show Matrix.trace _ = 0
  simp⟩

/-- The reductive datum of `SL₂` over a field `K`: `SL₂(K)` acting on `𝔰𝔩₂(K)` by conjugation, the
standard representation on `K²`, the proper Levi subalgebras the `GL₂(K)`-conjugates of the
diagonal torus. -/
def slTwoDatumOf : LieAlgebra.ReductiveDatum K (Matrix.SpecialLinearGroup (Fin 2) K)
    (slTwoOver K) (Fin 2 → K) where
  adjoint h := slAd K (Matrix.SpecialLinearGroup.toGL h)
  adjoint_mul g h x := by rw [map_mul, slAd_mul]
  rep := (lieEquivMatrix' (R := K) (n := Fin 2)).symm.toLieHom.comp (slTwoOver K).incl
  rep_injective := (lieEquivMatrix' (R := K) (n := Fin 2)).symm.injective.comp
    Subtype.val_injective
  isNilpotent_rep_adjoint h x := by
    change IsNilpotent ((lieEquivMatrix' (R := K) (n := Fin 2)).symm
        (glTwoAd K (Matrix.SpecialLinearGroup.toGL h) x)) ↔
      IsNilpotent ((lieEquivMatrix' (R := K) (n := Fin 2)).symm (x : Matrix (Fin 2) (Fin 2) K))
    rw [isNilpotent_lieEquivMatrix'_symm, isNilpotent_lieEquivMatrix'_symm, isNilpotent_glTwoAd]
  properLevi := Set.range fun g => (slTwoTorus K).map (slAd K g).toLieHom
  properLevi_ne_top := by
    rintro _ ⟨g, rfl⟩ h
    dsimp only at h
    have hE : slAd K g (slTwoEOver K) ∈ (slTwoTorus K).map (slAd K g).toLieHom := by
      rw [h]; exact LieSubalgebra.mem_top _
    obtain ⟨y, hy, hyE⟩ := (LieSubalgebra.mem_map _ _ _).1 hE
    have : y = slTwoEOver K := (slAd K g).injective hyE
    have h01 : (y : Matrix (Fin 2) (Fin 2) K) 0 1 = 0 := ((mem_glTwoTorus K).1 hy).1
    rw [this] at h01
    simp [slTwoEOver] at h01
  map_mem_properLevi := by
    rintro h _ ⟨g, rfl⟩
    refine ⟨Matrix.SpecialLinearGroup.toGL h * g, ?_⟩
    ext x
    simp only [LieSubalgebra.mem_map, LieEquiv.coe_toLieHom, slAd_mul]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, rfl⟩

theorem slTwoDatumOf_orbit_eq {h : Matrix.SpecialLinearGroup (Fin 2) K} {x y : slTwoOver K}
    (hxy : (slTwoDatumOf K).adjoint h x = y) :
    (Set.range fun g => (slTwoDatumOf K).adjoint g y) =
      Set.range fun g => (slTwoDatumOf K).adjoint g x := by
  subst hxy
  ext z
  simp only [Set.mem_range]
  constructor
  · rintro ⟨g, rfl⟩; exact ⟨g * h, (slTwoDatumOf K).adjoint_mul g h x⟩
  · rintro ⟨g, rfl⟩
    exact ⟨g * h⁻¹, by rw [← (slTwoDatumOf K).adjoint_mul, inv_mul_cancel_right]⟩

/-- The orbit of a nonzero square-zero `e` is distinguished in `SL₂(K)`. -/
theorem slTwoDatumOf_adjoint_one (x : slTwoOver K) : (slTwoDatumOf K).adjoint 1 x = x :=
  ((slTwoDatumOf K).adjoint 1).injective (by
    have := (slTwoDatumOf K).adjoint_mul 1 1 x
    rw [one_mul] at this
    exact this.symm)

theorem slTwo_orbit_mem_distinguished {e : slTwoOver K}
    (he2 : (e : Matrix (Fin 2) (Fin 2) K) * e = 0) (he : e ≠ 0) :
    (Set.range fun h => (slTwoDatumOf K).adjoint h e) ∈
      (slTwoDatumOf K).distinguishedNilpotentOrbits := by
  refine ⟨e, ?_, rfl, ?_⟩
  · change IsNilpotent ((lieEquivMatrix' (R := K) (n := Fin 2)).symm (e : Matrix (Fin 2) (Fin 2) K))
    rw [isNilpotent_lieEquivMatrix'_symm]
    exact ⟨2, by rw [pow_two, he2]⟩
  · rintro _ ⟨g, rfl⟩
    rw [Set.disjoint_left]
    rintro _ ⟨h, rfl⟩ hl
    obtain ⟨D, hD, hDE⟩ := (LieSubalgebra.mem_map _ _ _).1 hl
    have hDE' : glTwoAd K g D = glTwoAd K (Matrix.SpecialLinearGroup.toGL h) e :=
      congrArg Subtype.val hDE
    have h2 : (D : Matrix (Fin 2) (Fin 2) K) * D = 0 := by
      have : glTwoAd K g ((D : Matrix (Fin 2) (Fin 2) K) * D) = 0 := by
        rw [← glTwoAd_mul_mul, hDE', glTwoAd_mul_mul, he2, map_zero]
      exact (glTwoAd K g).injective (this.trans (map_zero _).symm)
    have h0 : (D : Matrix (Fin 2) (Fin 2) K) = 0 := eq_zero_of_mem_glTwoTorus_of_sq K hD h2
    rw [h0, map_zero] at hDE'
    apply he
    apply Subtype.ext
    exact (glTwoAd K _).injective (hDE'.symm.trans (map_zero _).symm)

/-- The reductive datum of `SL₂` over the residue field `𝔽₃`: `SL₂(𝔽₃)` acting on `𝔰𝔩₂(𝔽₃)` by
conjugation, the standard representation on `𝔽₃²`, the proper Levi subalgebras the
`GL₂(𝔽₃)`-conjugates of the diagonal torus; it has two distinguished nilpotent orbits
(`sl2_distinguished_test`).
See more: clay-harmonic-analysis-trace-formula, §4.1, footnote 8. -/
def slTwoDatum : LieAlgebra.ReductiveDatum (ZMod 3) (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3))
    (slTwoOver (ZMod 3)) (Fin 2 → ZMod 3) :=
  slTwoDatumOf (ZMod 3)

theorem zmod3_ne_zero_cases : ∀ δ : ZMod 3, δ ≠ 0 → δ = 1 ∨ δ = -1 := by decide

theorem zmod3_neg_sq_ne_one : ∀ a : ZMod 3, -(a * a) ≠ 1 := by decide

/-- `-E` is not `SL₂(𝔽₃)`-conjugate to `E`: `-1` is not a square in `𝔽₃`. -/
theorem slTwo_orbit_E_ne_orbit_negE :
    (Set.range fun h => slTwoDatum.adjoint h (slTwoEOver (ZMod 3))) ≠
      Set.range fun h => slTwoDatum.adjoint h (-slTwoEOver (ZMod 3)) := by
  intro hO
  have hmem : -slTwoEOver (ZMod 3) ∈
      Set.range fun h => slTwoDatum.adjoint h (slTwoEOver (ZMod 3)) := by
    rw [hO]; exact ⟨1, slTwoDatumOf_adjoint_one (ZMod 3) _⟩
  obtain ⟨h, hh⟩ := hmem
  have hm : glTwoAd (ZMod 3) (Matrix.SpecialLinearGroup.toGL h) (Matrix.single 0 1 1) =
      -Matrix.single 0 1 1 := congrArg Subtype.val hh
  have hinvP := glTwoAd_inv_mul_self (ZMod 3) (Matrix.SpecialLinearGroup.toGL h)
  rw [glTwoAd_apply] at hm
  set T : Matrix (Fin 2) (Fin 2) (ZMod 3) := ↑(Matrix.SpecialLinearGroup.toGL h)
  have hP : T * Matrix.single 0 1 1 = -Matrix.single 0 1 1 * T := by
    rw [← hm, Matrix.mul_assoc _ _ T, hinvP, Matrix.mul_one]
  have h00 := congrFun (congrFun hP 0) 0
  have h01 := congrFun (congrFun hP 0) 1
  simp [Matrix.mul_apply, Matrix.single_apply] at h00 h01
  have hdet : T.det = 1 := h.2
  exact zmod3_neg_sq_ne_one (T 1 1) (by
    rw [← hdet, Matrix.det_fin_two]; linear_combination (-T 1 1) * h01 + T 0 1 * h00)

/-- Test (node `nt-def-distinguished-nilpotent-orbit`, the `SL₂(f)` half) at `f = 𝔽₃`: there are
exactly two distinguished nilpotent orbits, those of `E` and of `-E` (the non-trivial ones; `-1`
is not a square in `𝔽₃`, so they are distinct). -/
theorem sl2_distinguished_test :
    slTwoDatum.distinguishedNilpotentOrbits =
      {Set.range fun h => slTwoDatum.adjoint h (slTwoEOver (ZMod 3)),
        Set.range fun h => slTwoDatum.adjoint h (-slTwoEOver (ZMod 3))} ∧
    (Set.range fun h => slTwoDatum.adjoint h (slTwoEOver (ZMod 3))) ≠
      Set.range fun h => slTwoDatum.adjoint h (-slTwoEOver (ZMod 3)) := by
  have hE2 : ((slTwoEOver (ZMod 3) : slTwoOver (ZMod 3)) : Matrix (Fin 2) (Fin 2) (ZMod 3)) *
      (slTwoEOver (ZMod 3) : slTwoOver (ZMod 3)) = 0 := by
    simp [slTwoEOver]
  have hE0 : slTwoEOver (ZMod 3) ≠ 0 := fun h => by
    have := congrFun (congrFun (congrArg Subtype.val h) 0) 1
    simp [slTwoEOver] at this
  refine ⟨?_, slTwo_orbit_E_ne_orbit_negE⟩
  ext O
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨e, hn, rfl, hd⟩
    have hn' : IsNilpotent (e : Matrix (Fin 2) (Fin 2) (ZMod 3)) :=
      (isNilpotent_lieEquivMatrix'_symm (ZMod 3) e).1 hn
    have he : e ≠ 0 := by
      rintro rfl
      have hl : (slTwoTorus (ZMod 3)).map (slAd (ZMod 3) 1).toLieHom ∈ slTwoDatum.properLevi :=
        ⟨1, rfl⟩
      exact Set.disjoint_left.1 (hd _ hl) ⟨1, map_zero _⟩ (zero_mem _)
    have he' : (e : Matrix (Fin 2) (Fin 2) (ZMod 3)) ≠ 0 := fun h => he (Subtype.ext h)
    obtain ⟨g, hg⟩ := exists_glTwoAd_eq (ZMod 3) (mul_self_eq_zero_of_isNilpotent (ZMod 3) hn') he'
    have hdet0 : (g : Matrix (Fin 2) (Fin 2) (ZMod 3)).det ≠ 0 := by
      rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det]; exact g.isUnit
    rcases zmod3_ne_zero_cases _ hdet0 with hδ | hδ
    · left
      let h : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3) := ⟨g, hδ⟩
      refine slTwoDatumOf_orbit_eq (ZMod 3) (h := h) (Subtype.ext ?_)
      change glTwoAd (ZMod 3) (Matrix.SpecialLinearGroup.toGL h) _ = _
      rw [show Matrix.SpecialLinearGroup.toGL h = g from Units.ext rfl]
      exact hg
    · right
      let d : Matrix (Fin 2) (Fin 2) (ZMod 3) := !![-1, 0; 0, 1]
      have hd1 : ((g : Matrix (Fin 2) (Fin 2) (ZMod 3)) * d).det = 1 := by
        rw [Matrix.det_mul, hδ]; simp [d, Matrix.det_fin_two_of]
      let h : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3) := ⟨_, hd1⟩
      refine slTwoDatumOf_orbit_eq (ZMod 3) (h := h) (Subtype.ext ?_)
      change glTwoAd (ZMod 3) (Matrix.SpecialLinearGroup.toGL h) (-Matrix.single 0 1 1) = _
      have hdd : d * d = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [d, Matrix.mul_apply, Fin.sum_univ_two]
      have hinv : (↑(Matrix.SpecialLinearGroup.toGL h) : Matrix (Fin 2) (Fin 2) (ZMod 3))⁻¹ =
          d * (g : Matrix (Fin 2) (Fin 2) (ZMod 3))⁻¹ := by
        change ((g : Matrix (Fin 2) (Fin 2) (ZMod 3)) * d)⁻¹ = _
        rw [Matrix.mul_inv_rev, Matrix.inv_eq_left_inv hdd]
      rw [glTwoAd_apply, hinv, ← hg, glTwoAd_apply]
      change (g : Matrix (Fin 2) (Fin 2) (ZMod 3)) * d * _ * (d * _) = _
      have hdE : d * -Matrix.single 0 1 1 * d = Matrix.single 0 1 1 := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [d, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply, Matrix.vecMul,
            dotProduct]
      have hdE' : d * (-Matrix.single 0 1 1 * d) = Matrix.single 0 1 1 := by
        rw [← Matrix.mul_assoc]; exact hdE
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (-Matrix.single 0 1 1) d, ← Matrix.mul_assoc d, hdE']
  · rintro (rfl | rfl)
    · exact slTwo_orbit_mem_distinguished (ZMod 3) hE2 hE0
    · refine slTwo_orbit_mem_distinguished (ZMod 3) ?_ (neg_ne_zero.2 hE0)
      change (-(slTwoEOver (ZMod 3) : Matrix (Fin 2) (Fin 2) (ZMod 3))) * -_ = 0
      rw [neg_mul_neg, hE2]

end GL2Field

section IndexSet

variable {ι M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
  {P : RootPairing ι ℝ M N} {O L : Type*} [CommRing O] [LieRing L] [LieAlgebra O L]
  (A : P.AffineRootLattices O L) {H V : Set N → Type*} [∀ F, Group (H F)]
  [∀ F, AddCommGroup (V F)] [∀ F, Module O (V F)]
  (D : ∀ F, LieAlgebra.ReductiveDatum O (H F) (A.facetLieAlgebra F) (V F))

/-- Agreement: `BruhatTits.IsFacet` for the roots of `P` is the sign-class condition
`∃ x, F = {y | ∀ i m, sign(⟨α_i, y⟩ + m) = sign(⟨α_i, x⟩ + m)}`. -/
theorem isFacet_range_root'_iff (F : Set N) :
    BruhatTits.IsFacet (Set.range P.root') F ↔ ∃ x : N, F = {y | ∀ (i : ι) (m : ℤ),
      SignType.sign (P.root' i y + m) = SignType.sign (P.root' i x + m)} := by
  have key : ∀ x y : N, (∀ ψ ∈ BruhatTits.affineRoots (Set.range P.root'),
      SignType.sign (ψ y) = SignType.sign (ψ x)) ↔ ∀ (i : ι) (m : ℤ),
      SignType.sign (P.root' i y + m) = SignType.sign (P.root' i x + m) := by
    intro x y
    constructor
    · intro h i m
      simpa using h ((P.root' i).toAffineMap + AffineMap.const ℝ N (m : ℝ)) ⟨_, ⟨i, rfl⟩, m, rfl⟩
    · rintro h ψ ⟨_, ⟨i, rfl⟩, m, rfl⟩
      simpa using h i m
  simp only [BruhatTits.IsFacet, key]

/-- Non-instance: the empty set is not a facet. -/
theorem not_isFacet_empty : ¬ BruhatTits.IsFacet (Set.range P.root') (∅ : Set N) := by
  rintro ⟨x, hx⟩
  have : x ∈ (∅ : Set N) := by rw [hx]; intro ψ _; rfl
  exact this

/-- The facet `F` with the zero orbit is in `I^d` when `G_F` has no proper Levi. -/
theorem facet_zero_mem_distinguishedIndexSet (F : Set N)
    (hF : BruhatTits.IsFacet (Set.range P.root') F) (hD : (D F).properLevi = ∅) :
    (⟨F, {0}⟩ : Σ F : Set N, Set (A.facetLieAlgebra F)) ∈ A.distinguishedIndexSet D := by
  refine ⟨hF, 0, ?_, ?_, fun l hl => ?_⟩
  · show IsNilpotent ((D F).rep 0)
    rw [map_zero]; exact IsNilpotent.zero
  · show ({0} : Set (A.facetLieAlgebra F)) = Set.range fun h => (D F).adjoint h 0
    ext z
    constructor
    · intro hz; rw [Set.mem_singleton_iff] at hz; subst hz; exact ⟨1, map_zero _⟩
    · rintro ⟨h, hz⟩; rw [Set.mem_singleton_iff, ← hz]; exact map_zero _
  · have hl' : l ∈ (D F).properLevi := hl
    rw [hD] at hl'
    exact hl'.elim

/-- Non-instance: the empty set is not a facet, so no `(∅, O)` is in `I^d`. -/
theorem empty_not_mem_distinguishedIndexSet (O' : Set (A.facetLieAlgebra ∅)) :
    (⟨∅, O'⟩ : Σ F : Set N, Set (A.facetLieAlgebra F)) ∉ A.distinguishedIndexSet D :=
  fun h => not_isFacet_empty h.1

/-- Non-instance: a pair whose orbit meets a proper Levi of `L_F` is not in `I^d`. -/
theorem not_mem_distinguishedIndexSet_of_levi (F : Set N) (O' : Set (A.facetLieAlgebra F))
    {l : LieSubalgebra O (A.facetLieAlgebra F)} (hl : l ∈ (D F).properLevi)
    {y : A.facetLieAlgebra F}
    (hyO : y ∈ O') (hyl : y ∈ l) :
    (⟨F, O'⟩ : Σ F : Set N, Set (A.facetLieAlgebra F)) ∉ A.distinguishedIndexSet D :=
  fun h => not_mem_distinguished_of_mem_levi (D F) hl hyO hyl h.2

theorem affineSpan_image_congr (w : N ≃ᵃ[ℝ] N) {s t : Set N}
    (h : affineSpan ℝ s = affineSpan ℝ t) : affineSpan ℝ (w '' s) = affineSpan ℝ (w '' t) := by
  have hs := AffineSubspace.map_span w.toAffineMap s
  have ht := AffineSubspace.map_span w.toAffineMap t
  simp only [AffineEquiv.coe_toAffineMap] at hs ht
  rw [← hs, ← ht, h]

/-- A `W̃`-strict family of identifications `ι_w : L_{F₂} ≅ L_{F₁}`, `A(F₁) = A(w F₂)`, with the
unit, inverse and composition laws in `w ∈ W̃` (the models below are built in this
form and pulled back to `Nrm = W̃` by `ofWeyl`). -/
structure WeylFacetIdentification (Λ : AddSubgroup N) where
  /-- The identification `ι_w : L_{F₂} ≅ L_{F₁}` when `A(F₁) = A(w F₂)`. -/
  toFun : ∀ (w : P.apartmentWeylGroup Λ) (F₁ F₂ : Set N),
    BruhatTits.IsFacet (Set.range P.root') F₁ → BruhatTits.IsFacet (Set.range P.root') F₂ →
    affineSpan ℝ F₁ = affineSpan ℝ ((w : N ≃ᵃ[ℝ] N) '' F₂) →
    A.facetLieAlgebra F₂ ≃ₗ⁅O⁆ A.facetLieAlgebra F₁
  /-- `ι_1 = id`. -/
  toFun_one : ∀ F hF h, toFun 1 F F hF hF h = LieEquiv.refl
  /-- `ι_{w⁻¹} = ι_w⁻¹`. -/
  toFun_inv : ∀ w F₁ F₂ h₁ h₂ h h', toFun w⁻¹ F₂ F₁ h₂ h₁ h' = (toFun w F₁ F₂ h₁ h₂ h).symm
  /-- `ι_{ww'} = ι_w ∘ ι_{w'}`. -/
  toFun_mul : ∀ w w' F₁ F₂ F₃ h₁ h₂ h₃ h h' h'',
    toFun (w * w') F₁ F₃ h₁ h₃ h'' = (toFun w' F₂ F₃ h₂ h₃ h').trans (toFun w F₁ F₂ h₁ h₂ h)

variable {A} in
/-- Every `W̃`-strict family pulls back along any `ν : Nrm →* W̃`. -/
def WeylFacetIdentification.ofWeyl {Λ : AddSubgroup N} (ident : WeylFacetIdentification A Λ)
    {Nrm : Type*} [Group Nrm] (ν : Nrm →* P.apartmentWeylGroup Λ) :
    A.FacetIdentification Λ Nrm where
  toWeyl := ν
  toFun n := ident.toFun (ν n)
  toFun_one F hF h := by
    have key : ∀ w (hw : w = 1) h', ident.toFun w F F hF hF h' = LieEquiv.refl := by
      rintro w rfl h'; exact ident.toFun_one F hF h'
    exact key _ (map_one ν) h
  toFun_inv n F₁ F₂ h₁ h₂ h h' := by
    have key : ∀ w (hw : w = (ν n)⁻¹) h'', ident.toFun w F₂ F₁ h₂ h₁ h'' =
        (ident.toFun (ν n) F₁ F₂ h₁ h₂ h).symm := by
      rintro w rfl h''; exact ident.toFun_inv _ F₁ F₂ h₁ h₂ h h''
    exact key _ (map_inv ν n) h'
  toFun_mul n n' F₁ F₂ F₃ h₁ h₂ h₃ h h' h'' := by
    have key : ∀ w (hw : w = ν n * ν n') h''', ident.toFun w F₁ F₃ h₁ h₃ h''' =
        (ident.toFun (ν n') F₂ F₃ h₂ h₃ h').trans (ident.toFun (ν n) F₁ F₂ h₁ h₂ h) := by
      rintro w rfl h'''; exact ident.toFun_mul _ _ F₁ F₂ F₃ h₁ h₂ h₃ h h' h'''
    exact key _ (map_mul ν n n') h''

variable {Λ : AddSubgroup N} {Nrm : Type*} [Group Nrm] (ident : A.FacetIdentification Λ Nrm)

theorem affineSpan_toWeyl_one (F : Set N) :
    affineSpan ℝ F =
      affineSpan ℝ (((ident.toWeyl 1 : P.apartmentWeylGroup Λ) : N ≃ᵃ[ℝ] N) '' F) := by
  rw [map_one, OneMemClass.coe_one, AffineEquiv.coe_one, Set.image_id]

/-- Characterisation item 1: `∼` is an equivalence relation on `I^d`. -/
theorem distinguishedIndexRel_equivalence :
    Equivalence (fun a b : A.distinguishedIndexSet D => A.DistinguishedIndexRel ident a.1 b.1) where
  refl a := by
    obtain ⟨⟨F, O'⟩, hF, -⟩ := a
    have h1 := affineSpan_toWeyl_one A ident F
    refine ⟨hF, hF, 1, h1, ?_⟩
    show O' = ident.toFun 1 F F hF hF h1 '' O'
    rw [ident.toFun_one]
    ext z
    exact ⟨fun hz => ⟨z, hz, rfl⟩, fun ⟨w, hw, hwz⟩ => hwz ▸ hw⟩
  symm {a b} := by
    rintro ⟨ha, hb, n, h, e⟩
    have h' : affineSpan ℝ b.1.1 =
        affineSpan ℝ (((ident.toWeyl n⁻¹ : P.apartmentWeylGroup Λ) : N ≃ᵃ[ℝ] N) '' a.1.1) := by
      rw [affineSpan_image_congr _ h, map_inv, InvMemClass.coe_inv, Set.image_image,
        AffineEquiv.inv_def]
      simp
    refine ⟨hb, ha, n⁻¹, h', ?_⟩
    rw [ident.toFun_inv n a.1.1 b.1.1 ha hb h h', e, Set.image_image]
    simp
  trans {a b c} := by
    rintro ⟨ha, hb, n, h, e⟩ ⟨_, hc, n', h', e'⟩
    have h'' : affineSpan ℝ a.1.1 = affineSpan ℝ
        (((ident.toWeyl (n * n') : P.apartmentWeylGroup Λ) : N ≃ᵃ[ℝ] N) '' c.1.1) := by
      rw [h, affineSpan_image_congr _ h', Set.image_image, map_mul, MulMemClass.coe_mul,
        AffineEquiv.coe_mul]
      rfl
    refine ⟨ha, hc, n * n', h'', ?_⟩
    rw [ident.toFun_mul n n' a.1.1 b.1.1 c.1.1 ha hb hc h h' h'', e, e', Set.image_image]
    rfl

/-- With the empty orbit on the right, `(F, O₁) ∼ (F, ∅)` iff `O₁ = ∅` (the orbit condition is an
equality, not an inclusion). -/
theorem distinguishedIndexRel_empty_iff (F : Set N)
    (hF : BruhatTits.IsFacet (Set.range P.root') F) (O₁ : Set (A.facetLieAlgebra F)) :
    A.DistinguishedIndexRel ident ⟨F, O₁⟩ ⟨F, ∅⟩ ↔ O₁ = ∅ := by
  constructor
  · rintro ⟨_, _, n, h, e⟩
    exact e.trans (Set.image_empty _)
  · rintro rfl
    exact ⟨hF, hF, 1, affineSpan_toWeyl_one A ident F, (Set.image_empty _).symm⟩

/-- Non-instance: a pair whose first entry is not a facet (here `∅`) is related to nothing. -/
theorem not_distinguishedIndexRel_empty (O₁ : Set (A.facetLieAlgebra ∅))
    (q : Σ F : Set N, Set (A.facetLieAlgebra F)) :
    ¬ A.DistinguishedIndexRel ident ⟨∅, O₁⟩ q :=
  fun ⟨hp, _⟩ => not_isFacet_empty hp

/-- Non-instance: pairs whose facets have affine spans matched by no `w ∈ W̃` are not related. -/
theorem not_distinguishedIndexRel_of_affineSpan (p q : Σ F : Set N, Set (A.facetLieAlgebra F))
    (hpq : ∀ w : P.apartmentWeylGroup Λ,
      affineSpan ℝ p.1 ≠ affineSpan ℝ ((w : N ≃ᵃ[ℝ] N) '' q.1)) :
    ¬ A.DistinguishedIndexRel ident p q :=
  fun ⟨_, _, n, h, _⟩ => hpq (ident.toWeyl n) h

end IndexSet

section GL1Ident

/-- With no roots, the only facet of the apartment is the apartment itself. -/
theorem eq_univ_of_isFacet_torus {F : Set ℝ} (hF : BruhatTits.IsFacet (Set.range torus.root') F) :
    F = Set.univ := by
  obtain ⟨x, rfl⟩ := hF
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  rintro ψ ⟨_, ⟨i, -⟩, -⟩
  exact i.elim

/-- The cocharacter lattice `ℤ ⊆ ℝ` of `GL₁`. -/
def gl1Cochar : AddSubgroup ℝ := AddSubgroup.zmultiples 1

/-- The equality `F₁ = F₂` transported to `L_{F₁} ≅ L_{F₂}`. -/
def gl1FacetCast {F₁ F₂ : Set ℝ} (h : F₁ = F₂) :
    (gl1Lattices 3).facetLieAlgebra F₁ ≃ₗ⁅ℤ_[3]⁆ (gl1Lattices 3).facetLieAlgebra F₂ := by
  subst h; exact LieEquiv.refl

theorem gl1FacetCast_symm {F₁ F₂ : Set ℝ} (h : F₁ = F₂) (h' : F₂ = F₁) :
    gl1FacetCast h' = (gl1FacetCast h).symm := by
  subst h; rfl

theorem gl1FacetCast_trans {F₁ F₂ F₃ : Set ℝ} (h : F₁ = F₂) (h' : F₂ = F₃) (h'' : F₁ = F₃) :
    gl1FacetCast h'' = (gl1FacetCast h).trans (gl1FacetCast h') := by
  subst h h'; rfl

/-- The `W̃`-strict identifications for `GL₁(ℚ₃)`, each the cast along `F₁ = F₂` (see
`gl1FacetIdentification`). -/
def gl1WeylIdent : WeylFacetIdentification (gl1Lattices 3) gl1Cochar where
  toFun _ _ _ h₁ h₂ _ := gl1FacetCast ((eq_univ_of_isFacet_torus h₂).trans
    (eq_univ_of_isFacet_torus h₁).symm)
  toFun_one _ _ _ := rfl
  toFun_inv _ _ _ _ _ _ _ := gl1FacetCast_symm _ _
  toFun_mul _ _ _ _ _ _ _ _ _ _ _ := gl1FacetCast_trans _ _ _

/-- DeBacker's identifications `ι_w : L_{F₂}(𝔽₃) ≅ L_{F₁}(𝔽₃)` for `G = GL₁` over `ℚ₃`, with
`W̃ = P.apartmentWeylGroup ℤ` the translations of the apartment `ℝ` by the cocharacter lattice
(the image of `N_G(A) = GL₁(ℚ₃)`, through the valuation). `Ad` is trivial on `𝔤𝔩₁`, and the only
facet is the apartment, with `L = ℤ₃/3ℤ₃ = 𝔽₃`: every `ι_w` is the identity of `𝔽₃`. A
degenerate example (the laws hold by `rfl`); the non-degenerate one is
`slTwoFacetIdentification`.
Stated at `Nrm = W̃`, `ν = id`: the pull-back of the `W̃`-strict `gl1WeylIdent`.
See more: clay-harmonic-analysis-trace-formula, Definition 4.4.2 (`G = GL₁`). -/
def gl1FacetIdentification :
    (gl1Lattices 3).FacetIdentification gl1Cochar (torus.apartmentWeylGroup gl1Cochar) :=
  gl1WeylIdent.ofWeyl (MonoidHom.id _)

/-- `W̃` for `GL₁` contains the translation by `1`, a non-identity element. This does not make
`gl1FacetIdentification` non-degenerate: the apartment has one facet and every `ι_w` is the
identity. -/
theorem gl1_apartmentWeylGroup_translation :
    AffineEquiv.constVAdd ℝ ℝ (1 : ℝ) ∈ torus.apartmentWeylGroup gl1Cochar ∧
      AffineEquiv.constVAdd ℝ ℝ (1 : ℝ) ≠ 1 := by
  refine ⟨Subgroup.mem_sup_right (Subgroup.subset_closure
    ⟨1, AddSubgroup.mem_zmultiples 1, rfl⟩), fun h => ?_⟩
  have := congrArg (fun f : ℝ ≃ᵃ[ℝ] ℝ => f 0) h
  norm_num at this

end GL1Ident

section QuotMap

variable {R K₁ K₂ : Type*} [CommRing R] [LieRing K₁] [LieAlgebra R K₁] [LieRing K₂]
  [LieAlgebra R K₂]

/-- The map `K₁ ⧸ I₁ → K₂ ⧸ I₂` induced by a Lie hom `f` with `f(I₁) ⊆ I₂`. -/
def lieQuotMap (I₁ : LieIdeal R K₁) (I₂ : LieIdeal R K₂) (f : K₁ →ₗ⁅R⁆ K₂)
    (hf : I₁ ≤ I₂.comap f) : K₁ ⧸ I₁ →ₗ⁅R⁆ K₂ ⧸ I₂ :=
  { I₁.toSubmodule.mapQ I₂.toSubmodule (f : K₁ →ₗ[R] K₂)
      (fun z hz => LieIdeal.mem_comap.1 (hf hz)) with
    map_lie' := by
      intro x y
      obtain ⟨x, rfl⟩ := LieSubmodule.Quotient.surjective_mk' I₁ x
      obtain ⟨y, rfl⟩ := LieSubmodule.Quotient.surjective_mk' I₁ y
      rw [LieSubmodule.Quotient.mk'_apply, LieSubmodule.Quotient.mk'_apply,
        ← LieSubmodule.Quotient.mk_bracket]
      simp only [LinearMap.toFun_eq_coe]
      erw [Submodule.mapQ_apply, Submodule.mapQ_apply, Submodule.mapQ_apply]
      rw [LieHom.coe_toLinearMap, LieHom.map_lie]
      exact LieSubmodule.Quotient.mk_bracket I₂ (f x) (f y) }

theorem lieQuotMap_mk (I₁ : LieIdeal R K₁) (I₂ : LieIdeal R K₂) (f : K₁ →ₗ⁅R⁆ K₂)
    (hf : I₁ ≤ I₂.comap f) (x : K₁) :
    lieQuotMap I₁ I₂ f hf (LieSubmodule.Quotient.mk x) = LieSubmodule.Quotient.mk (f x) := rfl

end QuotMap

section FacetMap

variable {ι M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
  {P : RootPairing ι ℝ M N} {O L : Type*} [CommRing O] [LieRing L] [LieAlgebra O L]
  (A : P.AffineRootLattices O L)

/-- The generators of `𝔤_F`. -/
def facetGens (F : Set N) : Set L :=
  (A.torusLattice 0 : Set L) ∪
    ⋃ (i : ι) (m : ℤ) (_ : ∀ x ∈ F, 0 ≤ P.root' i x + m), (A.rootLattice i m : Set L)

/-- The generators of `𝔤_F^+`. -/
def facetGensPlus (F : Set N) : Set L :=
  (A.torusLattice 1 : Set L) ∪
    ⋃ (i : ι) (m : ℤ) (_ : ∀ x ∈ F, 0 < P.root' i x + m), (A.rootLattice i m : Set L)

variable {A} {F₁ F₂ : Set N}

theorem map_mem_facetLattice (ψ : L →ₗ⁅O⁆ L) (h : ∀ y ∈ facetGens A F₂, ψ y ∈ facetGens A F₁)
    {y : L} (hy : y ∈ A.facetLattice F₂) : ψ y ∈ A.facetLattice F₁ := by
  have : A.facetLattice F₂ ≤ (A.facetLattice F₁).comap ψ := by
    rw [AffineRootLattices.facetLattice, LieSubalgebra.lieSpan_le]
    exact fun z hz => LieSubalgebra.subset_lieSpan (h z hz)
  exact this hy

/-- `ψ` restricted to `𝔤_{F₂} → 𝔤_{F₁}`. -/
def facetRestrict (ψ : L →ₗ⁅O⁆ L) (h : ∀ y ∈ facetGens A F₂, ψ y ∈ facetGens A F₁) :
    A.facetLattice F₂ →ₗ⁅O⁆ A.facetLattice F₁ where
  toFun y := ⟨ψ y, map_mem_facetLattice ψ h y.2⟩
  map_add' x y := Subtype.ext (map_add ψ (x : L) y)
  map_smul' c x := Subtype.ext (map_smul ψ c (x : L))
  map_lie' {x y} := Subtype.ext (LieHom.map_lie ψ (x : L) y)

theorem facetLatticePlus_le_comap (ψ : L →ₗ⁅O⁆ L)
    (h : ∀ y ∈ facetGens A F₂, ψ y ∈ facetGens A F₁)
    (h' : ∀ y ∈ facetGensPlus A F₂, ψ y ∈ facetGensPlus A F₁) :
    A.facetLatticePlus F₂ ≤ (A.facetLatticePlus F₁).comap (facetRestrict ψ h) := by
  rw [AffineRootLattices.facetLatticePlus, LieSubmodule.lieSpan_le]
  intro z hz
  rw [SetLike.mem_coe, LieIdeal.mem_comap]
  exact LieSubmodule.subset_lieSpan (show ψ z ∈ facetGensPlus A F₁ from h' z hz)

/-- The map `L_{F₂} → L_{F₁}` induced by `ψ`. -/
def facetQuotMap (ψ : L →ₗ⁅O⁆ L) (h : ∀ y ∈ facetGens A F₂, ψ y ∈ facetGens A F₁)
    (h' : ∀ y ∈ facetGensPlus A F₂, ψ y ∈ facetGensPlus A F₁) :
    A.facetLieAlgebra F₂ →ₗ⁅O⁆ A.facetLieAlgebra F₁ :=
  lieQuotMap _ _ (facetRestrict ψ h) (facetLatticePlus_le_comap ψ h h')

theorem facetQuotMap_mk (ψ : L →ₗ⁅O⁆ L) (h : ∀ y ∈ facetGens A F₂, ψ y ∈ facetGens A F₁)
    (h' : ∀ y ∈ facetGensPlus A F₂, ψ y ∈ facetGensPlus A F₁) (y : A.facetLattice F₂) :
    facetQuotMap ψ h h' (LieSubmodule.Quotient.mk y) =
      LieSubmodule.Quotient.mk ⟨ψ y, map_mem_facetLattice ψ h y.2⟩ := rfl

/-- The identification `L_{F₂} ≅ L_{F₁}` induced by a Lie automorphism `ψ` with inverse `χ`. -/
def facetQuotEquiv (ψ χ : L →ₗ⁅O⁆ L) (h : ∀ y ∈ facetGens A F₂, ψ y ∈ facetGens A F₁)
    (h' : ∀ y ∈ facetGensPlus A F₂, ψ y ∈ facetGensPlus A F₁)
    (k : ∀ y ∈ facetGens A F₁, χ y ∈ facetGens A F₂)
    (k' : ∀ y ∈ facetGensPlus A F₁, χ y ∈ facetGensPlus A F₂)
    (hl : ∀ y, χ (ψ y) = y) (hr : ∀ y, ψ (χ y) = y) :
    A.facetLieAlgebra F₂ ≃ₗ⁅O⁆ A.facetLieAlgebra F₁ :=
  { facetQuotMap ψ h h' with
    invFun := facetQuotMap χ k k'
    left_inv := fun q => by
      obtain ⟨y, rfl⟩ := LieSubmodule.Quotient.surjective_mk' (A.facetLatticePlus F₂) q
      show LieSubmodule.Quotient.mk _ = LieSubmodule.Quotient.mk _
      congr 1
      exact Subtype.ext (hl y)
    right_inv := fun q => by
      obtain ⟨y, rfl⟩ := LieSubmodule.Quotient.surjective_mk' (A.facetLatticePlus F₁) q
      show LieSubmodule.Quotient.mk _ = LieSubmodule.Quotient.mk _
      congr 1
      exact Subtype.ext (hr y) }

theorem facetQuotEquiv_ext {e e' : A.facetLieAlgebra F₂ ≃ₗ⁅O⁆ A.facetLieAlgebra F₁}
    (h : ∀ y : A.facetLattice F₂,
      e (LieSubmodule.Quotient.mk y) = e' (LieSubmodule.Quotient.mk y)) : e = e' := by
  apply LieEquiv.ext
  intro q
  obtain ⟨y, rfl⟩ := LieSubmodule.Quotient.surjective_mk' (A.facetLatticePlus F₂) q
  exact h y

theorem facet_mk_congr {F : Set N} {a b : L} (ha : a ∈ A.facetLattice F)
    (hb : b ∈ A.facetLattice F) (hab : a = b) :
    (LieSubmodule.Quotient.mk ⟨a, ha⟩ : A.facetLieAlgebra F) =
      LieSubmodule.Quotient.mk ⟨b, hb⟩ := by
  subst hab; rfl

end FacetMap

section SL2Ident

open Matrix

variable (p : ℕ) [hp : Fact p.Prime]

/-- The trace-zero matrix `!![a, b; c, -a]`. -/
def slTwoMk (a b c : ℚ_[p]) : slTwo p :=
  ⟨!![a, b; c, -a], by simp [slTwo, trace_fin_two]⟩

@[simp] theorem slTwoMk_00 (a b c : ℚ_[p]) : (slTwoMk p a b c).1 0 0 = a := rfl
@[simp] theorem slTwoMk_01 (a b c : ℚ_[p]) : (slTwoMk p a b c).1 0 1 = b := rfl
@[simp] theorem slTwoMk_10 (a b c : ℚ_[p]) : (slTwoMk p a b c).1 1 0 = c := rfl

theorem slTwo_ext {X Y : slTwo p} (h0 : X.1 0 0 = Y.1 0 0) (h1 : X.1 0 1 = Y.1 0 1)
    (h2 : X.1 1 0 = Y.1 1 0) : X = Y := by
  apply Subtype.ext
  ext i k
  fin_cases i <;> fin_cases k
  · exact h0
  · exact h1
  · exact h2
  · show X.1 1 1 = Y.1 1 1
    rw [slTwo_trace_entry, slTwo_trace_entry, h0]

theorem slTwo_lie_00 (X Y : slTwo p) :
    (⁅X, Y⁆ : slTwo p).1 0 0 = X.1 0 1 * Y.1 1 0 - Y.1 0 1 * X.1 1 0 := by
  rw [slTwo_lie_coe]
  simp [Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem slTwo_lie_01 (X Y : slTwo p) :
    (⁅X, Y⁆ : slTwo p).1 0 1 = 2 * (X.1 0 0 * Y.1 0 1 - Y.1 0 0 * X.1 0 1) := by
  rw [slTwo_lie_coe]
  simp [Matrix.mul_apply, Fin.sum_univ_two, slTwo_trace_entry]
  ring

theorem slTwo_lie_10 (X Y : slTwo p) :
    (⁅X, Y⁆ : slTwo p).1 1 0 = 2 * (Y.1 0 0 * X.1 1 0 - X.1 0 0 * Y.1 1 0) := by
  rw [slTwo_lie_coe]
  simp [Matrix.mul_apply, Fin.sum_univ_two, slTwo_trace_entry]
  ring

theorem slTwo_smul_entry (c : ℤ_[p]) (X : slTwo p) (i k : Fin 2) :
    (c • X).1 i k = (c : ℚ_[p]) * X.1 i k := by
  rw [slTwo_smul_coe]
  simp [Algebra.smul_def]

/-- The entries of `Ψ_{r,j} X`: `Ad(diag(p^j, 1))` for `r = false`, `Ad(diag(p^j, 1) n₀)` with
`n₀ = !![0, 1; -1, 0]` for `r = true`. -/
def slTwoPsiFun : Bool → ℤ → slTwo p → slTwo p
  | false, j, X => slTwoMk p (X.1 0 0) ((p : ℚ_[p]) ^ j * X.1 0 1) ((p : ℚ_[p]) ^ (-j) * X.1 1 0)
  | true, j, X =>
    slTwoMk p (-X.1 0 0) (-((p : ℚ_[p]) ^ j * X.1 1 0)) (-((p : ℚ_[p]) ^ (-j) * X.1 0 1))

theorem slTwo_zpow_mul_neg (j : ℤ) : (p : ℚ_[p]) ^ j * (p : ℚ_[p]) ^ (-j) = 1 := by
  rw [← zpow_add₀ (slTwo_p_ne_zero p), add_neg_cancel, zpow_zero]

/-- The Lie automorphism `Ψ_{r,j}` of `𝔰𝔩₂(ℚ_p)`: conjugation by `diag(p^j, 1)`, preceded for
`r = true` by conjugation by `n₀ = !![0, 1; -1, 0]`. -/
def slTwoPsi (r : Bool) (j : ℤ) : slTwo p →ₗ⁅ℤ_[p]⁆ slTwo p where
  toFun := slTwoPsiFun p r j
  map_add' X Y := by
    cases r <;> apply slTwo_ext <;> simp [slTwoPsiFun] <;> ring
  map_smul' c X := by
    cases r <;> apply slTwo_ext <;> simp [slTwoPsiFun, slTwo_smul_entry] <;> ring
  map_lie' {X Y} := by
    have ht : (p : ℚ_[p]) ^ j ≠ 0 := zpow_ne_zero _ (slTwo_p_ne_zero p)
    cases r <;> apply slTwo_ext <;>
      simp only [slTwoPsiFun, slTwoMk_00, slTwoMk_01, slTwoMk_10, slTwo_lie_00, slTwo_lie_01,
        slTwo_lie_10, _root_.zpow_neg] <;> field_simp <;> ring

theorem slTwoPsi_apply (r : Bool) (j : ℤ) (X : slTwo p) :
    slTwoPsi p r j X = slTwoPsiFun p r j X := rfl

theorem slTwoPsi_comp (a b : Bool) (j j' : ℤ) (X : slTwo p) :
    slTwoPsi p a j (slTwoPsi p b j' X) =
      slTwoPsi p (xor a b) (j + if a then -j' else j') X := by
  have h0 := slTwo_p_ne_zero p
  cases a <;> cases b <;> apply slTwo_ext <;>
    simp [slTwoPsi_apply, slTwoPsiFun, zpow_add₀ h0, _root_.zpow_neg] <;> ring

theorem slTwoPsi_false_zero (X : slTwo p) : slTwoPsi p false 0 X = X := by
  apply slTwo_ext <;> simp [slTwoPsi_apply, slTwoPsiFun]

/-- The inverse shift: `Ψ_{r,j}⁻¹ = Ψ_{r, j⁻}`. -/
def slTwoInvShift (r : Bool) (j : ℤ) : ℤ := if r then j else -j

theorem slTwoPsi_inv (r : Bool) (j : ℤ) (X : slTwo p) :
    slTwoPsi p r (slTwoInvShift r j) (slTwoPsi p r j X) = X := by
  rw [slTwoPsi_comp]
  cases r <;> simp [slTwoInvShift, slTwoPsi_false_zero]

theorem slTwoPsi_inv' (r : Bool) (j : ℤ) (X : slTwo p) :
    slTwoPsi p r j (slTwoPsi p r (slTwoInvShift r j) X) = X := by
  rw [slTwoPsi_comp]
  cases r <;> simp [slTwoInvShift, slTwoPsi_false_zero]

theorem slTwoPsi_H (r : Bool) (j m : ℤ) :
    slTwoPsi p r j (slTwoH p m) = (if r then -1 else 1 : ℤ_[p]) • slTwoH p m := by
  cases r <;> apply slTwo_ext <;> simp [slTwoPsi_apply, slTwoPsiFun, slTwoH]

theorem slTwoPsi_root (r b : Bool) (j m : ℤ) :
    slTwoPsi p r j (slTwoRoot p b m) = (if r then -1 else 1 : ℤ_[p]) •
      slTwoRoot p (xor b r) (if xor b r then m - j else m + j) := by
  have h0 := slTwo_p_ne_zero p
  cases r <;> cases b <;> apply slTwo_ext <;>
    simp [slTwoPsi_apply, slTwoPsiFun, slTwoRoot, slTwoE, slTwoF,
      zpow_add₀ h0, zpow_sub₀ h0, _root_.zpow_neg] <;> ring

theorem slTwoPsi_mem_span {u v y : slTwo p} {r : Bool} {j : ℤ} {c : ℤ_[p]}
    (huv : slTwoPsi p r j u = c • v) (hy : y ∈ Submodule.span ℤ_[p] {u}) :
    slTwoPsi p r j y ∈ Submodule.span ℤ_[p] {v} := by
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
  rw [map_smul, huv, smul_smul]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)

/-- The affine map `x ↦ ±x + j/2` of the apartment `ℝ` (`-` for `r = true`). -/
def slTwoAff (r : Bool) (j : ℤ) (x : ℝ) : ℝ := (if r then -x else x) + j / 2

theorem slTwoAff_comp (a b : Bool) (j j' : ℤ) (x : ℝ) :
    slTwoAff a j (slTwoAff b j' x) = slTwoAff (xor a b) (j + if a then -j' else j') x := by
  cases a <;> cases b <;> simp [slTwoAff] <;> ring

theorem slTwoAff_root (r b : Bool) (j m : ℤ) (x : ℝ) :
    a1.root' (xor b r) (slTwoAff r j x) + ((if xor b r then m - j else m + j : ℤ) : ℝ) =
      a1.root' b x + m := by
  cases r <;> cases b <;> simp [slTwoAff] <;> ring

theorem slTwoPsi_gens (r : Bool) (j : ℤ) (F : Set ℝ) :
    ∀ y ∈ facetGens (slTwoLattices p) F,
      slTwoPsi p r j y ∈ facetGens (slTwoLattices p) (slTwoAff r j '' F) := by
  rintro y (hy | hy)
  · exact Or.inl (slTwoPsi_mem_span p (slTwoPsi_H p r j 0) hy)
  · simp only [Set.mem_iUnion] at hy
    obtain ⟨b, m, hm, hy⟩ := hy
    refine Or.inr (Set.mem_iUnion.2 ⟨xor b r, Set.mem_iUnion.2 ⟨if xor b r then m - j else m + j,
      Set.mem_iUnion.2 ⟨?_, slTwoPsi_mem_span p (slTwoPsi_root p r b j m) hy⟩⟩⟩)
    rintro _ ⟨x, hx, rfl⟩
    rw [slTwoAff_root]
    exact hm x hx

theorem slTwoPsi_gensPlus (r : Bool) (j : ℤ) (F : Set ℝ) :
    ∀ y ∈ facetGensPlus (slTwoLattices p) F,
      slTwoPsi p r j y ∈ facetGensPlus (slTwoLattices p) (slTwoAff r j '' F) := by
  rintro y (hy | hy)
  · exact Or.inl (slTwoPsi_mem_span p (slTwoPsi_H p r j 1) hy)
  · simp only [Set.mem_iUnion] at hy
    obtain ⟨b, m, hm, hy⟩ := hy
    refine Or.inr (Set.mem_iUnion.2 ⟨xor b r, Set.mem_iUnion.2 ⟨if xor b r then m - j else m + j,
      Set.mem_iUnion.2 ⟨?_, slTwoPsi_mem_span p (slTwoPsi_root p r b j m) hy⟩⟩⟩)
    rintro _ ⟨x, hx, rfl⟩
    rw [slTwoAff_root]
    exact hm x hx

theorem slTwoAff_inv_image (r : Bool) (j : ℤ) (F : Set ℝ) :
    slTwoAff r (slTwoInvShift r j) '' (slTwoAff r j '' F) = F := by
  rw [Set.image_image]
  convert Set.image_id F using 2 with x
  rw [slTwoAff_comp]
  cases r <;> simp [slTwoInvShift, slTwoAff]

/-- The identification `L_{F₂} ≅ L_{F₁}` induced by `Ψ_{r,j}` when `x ↦ ±x + j/2` carries `F₂`
onto `F₁`. -/
def slTwoIota (r : Bool) (j : ℤ) (F₁ F₂ : Set ℝ) (h : slTwoAff r j '' F₂ = F₁) :
    (slTwoLattices p).facetLieAlgebra F₂ ≃ₗ⁅ℤ_[p]⁆ (slTwoLattices p).facetLieAlgebra F₁ :=
  facetQuotEquiv (slTwoPsi p r j) (slTwoPsi p r (slTwoInvShift r j))
    (by subst h; exact slTwoPsi_gens p r j F₂) (by subst h; exact slTwoPsi_gensPlus p r j F₂)
    (by subst h; have := slTwoPsi_gens p r (slTwoInvShift r j) (slTwoAff r j '' F₂)
        rwa [slTwoAff_inv_image] at this)
    (by subst h; have := slTwoPsi_gensPlus p r (slTwoInvShift r j) (slTwoAff r j '' F₂)
        rwa [slTwoAff_inv_image] at this)
    (slTwoPsi_inv p r j) (slTwoPsi_inv' p r j)

theorem slTwoIota_mk (r : Bool) (j : ℤ) (F₁ F₂ : Set ℝ) (h : slTwoAff r j '' F₂ = F₁)
    (y : (slTwoLattices p).facetLattice F₂) :
    ∃ hy, slTwoIota p r j F₁ F₂ h (LieSubmodule.Quotient.mk y) =
      LieSubmodule.Quotient.mk ⟨slTwoPsi p r j y, hy⟩ := ⟨_, rfl⟩

theorem slTwoAff_image_comp {a b : Bool} {j j' : ℤ} {F₁ F₂ F₃ : Set ℝ}
    (h : slTwoAff a j '' F₂ = F₁) (h' : slTwoAff b j' '' F₃ = F₂) :
    slTwoAff (xor a b) (j + if a then -j' else j') '' F₃ = F₁ := by
  subst h h'
  rw [Set.image_image]
  congr 1
  funext x
  exact (slTwoAff_comp a b j j' x).symm

theorem slTwoAff_image_inv {r : Bool} {j : ℤ} {F₁ F₂ : Set ℝ} (h : slTwoAff r j '' F₂ = F₁) :
    slTwoAff r (slTwoInvShift r j) '' F₁ = F₂ := by
  subst h
  exact slTwoAff_inv_image r j F₂

theorem slTwo_sign_eq {a b : ℝ} {k : ℤ} (ha : (k : ℝ) < a) (ha' : a < k + 1) (hb : (k : ℝ) < b)
    (hb' : b < k + 1) (m : ℤ) : SignType.sign (a + m) = SignType.sign (b + m) := by
  rcases le_or_gt 0 (k + m) with h | h
  · have h' : (0 : ℝ) ≤ k + m := by exact_mod_cast h
    rw [sign_pos (by linarith), sign_pos (by linarith)]
  · have h0 : k + m + 1 ≤ 0 := by omega
    have h' : (k : ℝ) + m + 1 ≤ 0 := by exact_mod_cast h0
    rw [sign_neg (by linarith), sign_neg (by linarith)]

theorem a1_isFacet {F : Set ℝ} (hF : BruhatTits.IsFacet (Set.range a1.root') F) :
    (∃ n : ℤ, F = {(n : ℝ) / 2}) ∨ ∃ k : ℤ, F = Set.Ioo ((k : ℝ) / 2) ((k + 1) / 2) := by
  rw [isFacet_range_root'_iff] at hF
  obtain ⟨x, rfl⟩ := hF
  have h1 : ((⌊2 * x⌋ : ℤ) : ℝ) ≤ 2 * x := Int.floor_le _
  have h2 : 2 * x < ((⌊2 * x⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
  generalize ⌊2 * x⌋ = n at h1 h2
  by_cases he : (n : ℝ) = 2 * x
  · left
    refine ⟨n, ?_⟩
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro hy
      have := hy true (-n)
      simp only [a1_root'_true, Int.cast_neg] at this
      rw [← he, add_neg_cancel, sign_zero, sign_eq_zero_iff] at this
      linarith
    · rintro rfl b m
      rw [show (n : ℝ) / 2 = x by linarith]
  · right
    have h1' : (n : ℝ) < 2 * x := lt_of_le_of_ne h1 he
    refine ⟨n, ?_⟩
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_Ioo]
    constructor
    · intro hy
      have e1 := hy true (-n)
      have e2 := hy true (-(n + 1))
      simp only [a1_root'_true] at e1 e2
      push_cast at e1 e2
      rw [sign_pos (by linarith : (0 : ℝ) < 2 * x + -n), sign_eq_one_iff] at e1
      rw [sign_neg (by linarith : 2 * x + -((n : ℝ) + 1) < 0), sign_eq_neg_one_iff] at e2
      constructor <;> linarith
    · rintro ⟨hy1, hy2⟩ b m
      cases b
      · simp only [a1_root'_false]
        exact slTwo_sign_eq (k := -(n + 1)) (by push_cast; linarith) (by push_cast; linarith)
          (by push_cast; linarith) (by push_cast; linarith) m
      · simp only [a1_root'_true]
        exact slTwo_sign_eq (k := n) (by linarith) (by linarith) h1' (by linarith) m

theorem a1_isFacet_zero : BruhatTits.IsFacet (Set.range a1.root') ({0} : Set ℝ) := by
  rw [isFacet_range_root'_iff]
  refine ⟨0, ?_⟩
  ext y
  simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq]
  constructor
  · rintro rfl b m
    rfl
  · intro hy
    have := hy true 0
    simp only [a1_root'_true, Int.cast_zero, add_zero, mul_zero, sign_zero,
      sign_eq_zero_iff] at this
    linarith

theorem isFacet_nonempty {Φ : Set (Module.Dual ℝ ℝ)} {F : Set ℝ} (hF : BruhatTits.IsFacet Φ F) :
    F.Nonempty := by
  obtain ⟨x, rfl⟩ := hF
  exact ⟨x, fun _ _ => rfl⟩

theorem a1_facet_close {F : Set ℝ} (hF : BruhatTits.IsFacet (Set.range a1.root') F) {x y : ℝ}
    (hx : x ∈ F) (hy : y ∈ F) : |x - y| < 1 / 2 := by
  rcases a1_isFacet hF with ⟨n, rfl⟩ | ⟨k, rfl⟩
  · rw [Set.mem_singleton_iff] at hx hy
    rw [hx, hy, sub_self, abs_zero]
    norm_num
  · obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨hy1, hy2⟩ := hy
    rw [abs_sub_lt_iff]
    constructor <;> linarith

/-- The shift `j` carrying a facet onto a facet is unique: facets are non-empty and of diameter
`< 1/2`. -/
theorem slTwo_shift_unique {F₁ F₂ : Set ℝ} (h₁ : BruhatTits.IsFacet (Set.range a1.root') F₁)
    (h₂ : BruhatTits.IsFacet (Set.range a1.root') F₂) {r : Bool} {j j' : ℤ}
    (h : slTwoAff r j '' F₂ = F₁) (h' : slTwoAff r j' '' F₂ = F₁) : j = j' := by
  obtain ⟨x, hx⟩ := isFacet_nonempty h₂
  have ha : slTwoAff r j x ∈ F₁ := by rw [← h]; exact Set.mem_image_of_mem _ hx
  have hb : slTwoAff r j' x ∈ F₁ := by rw [← h']; exact Set.mem_image_of_mem _ hx
  have hd := a1_facet_close h₁ ha hb
  have he : slTwoAff r j x - slTwoAff r j' x = ((j - j' : ℤ) : ℝ) / 2 := by
    cases r <;> simp [slTwoAff] <;> ring
  rw [he, abs_lt] at hd
  obtain ⟨hd1, hd2⟩ := hd
  have e1 : ((j - j' : ℤ) : ℝ) < 1 := by linarith
  have e2 : (-1 : ℝ) < ((j - j' : ℤ) : ℝ) := by linarith
  have e1' : j - j' < 1 := by exact_mod_cast e1
  have e2' : -1 < j - j' := by exact_mod_cast e2
  omega

theorem slTwo_affineSpan_singleton_ne {x a b : ℝ} {S : Set ℝ} (ha : a ∈ S) (hb : b ∈ S)
    (hab : a ≠ b) : affineSpan ℝ ({x} : Set ℝ) ≠ affineSpan ℝ S := by
  intro h
  have h1 : a ∈ affineSpan ℝ ({x} : Set ℝ) := by rw [h]; exact subset_affineSpan ℝ S ha
  have h2 : b ∈ affineSpan ℝ ({x} : Set ℝ) := by rw [h]; exact subset_affineSpan ℝ S hb
  rw [AffineSubspace.mem_affineSpan_singleton] at h1 h2
  exact hab (h1.trans h2.symm)

theorem slTwoAff_image_Ioo (r : Bool) (j k k' : ℤ) (hk : (if r then j - k - 1 else k + j) = k') :
    slTwoAff r j '' Set.Ioo ((k : ℝ) / 2) ((k + 1) / 2) =
      Set.Ioo ((k' : ℝ) / 2) ((k' + 1) / 2) := by
  subst hk
  ext y
  cases r
  · simp only [slTwoAff, Bool.false_eq_true, ↓reduceIte, Set.mem_image, Set.mem_Ioo]
    push_cast
    constructor
    · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
      constructor <;> linarith
    · rintro ⟨h1, h2⟩
      exact ⟨y - j / 2, ⟨by linarith, by linarith⟩, by ring⟩
  · simp only [slTwoAff, ↓reduceIte, Set.mem_image, Set.mem_Ioo]
    push_cast
    constructor
    · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
      constructor <;> linarith
    · rintro ⟨h1, h2⟩
      exact ⟨j / 2 - y, ⟨by linarith, by linarith⟩, by ring⟩

/-- For facets `F₁, F₂` with `A(F₁) = A(w F₂)` and either orientation `r`, some `x ↦ ±x + j/2`
carries `F₂` onto `F₁`: both are vertices, or both are alcoves. -/
theorem slTwo_exists_shift {F₁ F₂ : Set ℝ} (h₁ : BruhatTits.IsFacet (Set.range a1.root') F₁)
    (h₂ : BruhatTits.IsFacet (Set.range a1.root') F₂) (w : ℝ ≃ᵃ[ℝ] ℝ)
    (h : affineSpan ℝ F₁ = affineSpan ℝ (w '' F₂)) (r : Bool) :
    ∃ j : ℤ, slTwoAff r j '' F₂ = F₁ := by
  rcases a1_isFacet h₁ with ⟨n₁, rfl⟩ | ⟨k₁, rfl⟩ <;>
    rcases a1_isFacet h₂ with ⟨n₂, rfl⟩ | ⟨k₂, rfl⟩
  · refine ⟨n₁ - (if r then -n₂ else n₂), ?_⟩
    rw [Set.image_singleton]
    congr 1
    cases r <;> simp [slTwoAff] <;> ring
  · exfalso
    refine slTwo_affineSpan_singleton_ne (a := w ((k₂ : ℝ) / 2 + 1 / 8))
      (b := w ((k₂ : ℝ) / 2 + 3 / 8))
      (Set.mem_image_of_mem _ (show (k₂ : ℝ) / 2 + 1 / 8 ∈ Set.Ioo ((k₂ : ℝ) / 2) ((k₂ + 1) / 2)
        from ⟨by linarith, by linarith⟩))
      (Set.mem_image_of_mem _ (show (k₂ : ℝ) / 2 + 3 / 8 ∈ Set.Ioo ((k₂ : ℝ) / 2) ((k₂ + 1) / 2)
        from ⟨by linarith, by linarith⟩)) (fun he => ?_) h
    have := w.injective he
    linarith
  · exfalso
    rw [Set.image_singleton] at h
    refine slTwo_affineSpan_singleton_ne (a := (k₁ : ℝ) / 2 + 1 / 8) (b := (k₁ : ℝ) / 2 + 3 / 8)
      (S := Set.Ioo ((k₁ : ℝ) / 2) ((k₁ + 1) / 2)) ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ (fun he => ?_) h.symm
    linarith
  · exact ⟨if r then k₁ + k₂ + 1 else k₁ - k₂,
      slTwoAff_image_Ioo r _ k₂ k₁ (by cases r <;> simp; omega)⟩

/-- The orientation of an affine automorphism of `ℝ`: `true` iff it reverses order. -/
def affSgn (w : ℝ ≃ᵃ[ℝ] ℝ) : Bool := decide (w 1 < w 0)

theorem aff_apply (w : ℝ ≃ᵃ[ℝ] ℝ) (x : ℝ) : w x = (w 1 - w 0) * x + w 0 := by
  have h := w.toAffineMap.apply_lineMap (0 : ℝ) 1 x
  simp only [AffineMap.lineMap_apply_module, AffineEquiv.coe_toAffineMap, smul_eq_mul] at h
  rw [show (1 - x) * 0 + x * 1 = x by ring] at h
  rw [h]
  ring

theorem affSgn_mul (w w' : ℝ ≃ᵃ[ℝ] ℝ) : affSgn (w * w') = xor (affSgn w) (affSgn w') := by
  have hs : (w * w') 1 - (w * w') 0 = (w 1 - w 0) * (w' 1 - w' 0) := by
    simp only [AffineEquiv.coe_mul, Function.comp_apply]
    rw [aff_apply w (w' 1), aff_apply w (w' 0)]
    ring
  have key : ∀ v : ℝ ≃ᵃ[ℝ] ℝ, affSgn v = decide (v 1 - v 0 < 0) := fun v => by
    simp [affSgn, sub_neg]
  have hw : w 1 - w 0 ≠ 0 := sub_ne_zero.2 (fun h => one_ne_zero (w.injective h))
  have hw' : w' 1 - w' 0 ≠ 0 := sub_ne_zero.2 (fun h => one_ne_zero (w'.injective h))
  rw [key, key, key, hs]
  rcases hw.lt_or_gt with h | h <;> rcases hw'.lt_or_gt with h' | h'
  · simp [h, h', not_lt.2 (mul_pos_of_neg_of_neg h h').le]
  · simp [h, not_lt.2 h'.le, mul_neg_of_neg_of_pos h h']
  · simp [not_lt.2 h.le, h', mul_neg_of_pos_of_neg h h']
  · simp [not_lt.2 h.le, not_lt.2 h'.le, not_lt.2 (mul_pos h h').le]

theorem affSgn_one : affSgn 1 = false := by
  rw [affSgn, decide_eq_false_iff_not]
  simp

theorem affSgn_inv (w : ℝ ≃ᵃ[ℝ] ℝ) : affSgn w⁻¹ = affSgn w := by
  have := affSgn_mul w w⁻¹
  rw [mul_inv_cancel, affSgn_one] at this
  revert this
  cases affSgn w <;> cases affSgn w⁻¹ <;> simp

/-- The coroot lattice `ℤ ⊆ ℝ` of `SL₂`. -/
def slTwoCoroot : AddSubgroup ℝ := AddSubgroup.zmultiples 1

/-- The shift `j` for which `x ↦ ±x + j/2`, with the orientation of `w`, carries `F₂` onto `F₁`. -/
def slTwoShift {F₁ F₂ : Set ℝ} (h₁ : BruhatTits.IsFacet (Set.range a1.root') F₁)
    (h₂ : BruhatTits.IsFacet (Set.range a1.root') F₂) (w : ℝ ≃ᵃ[ℝ] ℝ)
    (h : affineSpan ℝ F₁ = affineSpan ℝ (w '' F₂)) : ℤ :=
  Classical.choose (slTwo_exists_shift h₁ h₂ w h (affSgn w))

theorem slTwoShift_spec {F₁ F₂ : Set ℝ} (h₁ : BruhatTits.IsFacet (Set.range a1.root') F₁)
    (h₂ : BruhatTits.IsFacet (Set.range a1.root') F₂) (w : ℝ ≃ᵃ[ℝ] ℝ)
    (h : affineSpan ℝ F₁ = affineSpan ℝ (w '' F₂)) :
    slTwoAff (affSgn w) (slTwoShift h₁ h₂ w h) '' F₂ = F₁ :=
  Classical.choose_spec (slTwo_exists_shift h₁ h₂ w h (affSgn w))

theorem slTwoIota_eq {r r' : Bool} {j j' : ℤ} {F₁ F₂ : Set ℝ}
    (h₁ : BruhatTits.IsFacet (Set.range a1.root') F₁)
    (h₂ : BruhatTits.IsFacet (Set.range a1.root') F₂) (h : slTwoAff r j '' F₂ = F₁)
    (h' : slTwoAff r' j' '' F₂ = F₁) (hr : r = r') :
    slTwoIota p r j F₁ F₂ h = slTwoIota p r' j' F₁ F₂ h' := by
  subst hr
  obtain rfl := slTwo_shift_unique h₁ h₂ h h'
  rfl

theorem slTwoIota_refl (F : Set ℝ) (h : slTwoAff false 0 '' F = F) :
    slTwoIota p false 0 F F h = LieEquiv.refl := by
  apply facetQuotEquiv_ext
  intro y
  obtain ⟨hy, e⟩ := slTwoIota_mk p false 0 F F h y
  rw [e]
  exact facet_mk_congr hy y.2 (slTwoPsi_false_zero p y)

theorem slTwoIota_symm (r : Bool) (j : ℤ) (F₁ F₂ : Set ℝ) (h : slTwoAff r j '' F₂ = F₁)
    (h' : slTwoAff r (slTwoInvShift r j) '' F₁ = F₂) :
    (slTwoIota p r j F₁ F₂ h).symm = slTwoIota p r (slTwoInvShift r j) F₂ F₁ h' := by
  apply facetQuotEquiv_ext
  intro y
  obtain ⟨hy, e⟩ := slTwoIota_mk p r (slTwoInvShift r j) F₂ F₁ h' y
  rw [e]
  rfl

theorem slTwoIota_trans (a b : Bool) (j j' : ℤ) (F₁ F₂ F₃ : Set ℝ) (h : slTwoAff a j '' F₂ = F₁)
    (h' : slTwoAff b j' '' F₃ = F₂)
    (h'' : slTwoAff (xor a b) (j + if a then -j' else j') '' F₃ = F₁) :
    (slTwoIota p b j' F₂ F₃ h').trans (slTwoIota p a j F₁ F₂ h) =
      slTwoIota p (xor a b) (j + if a then -j' else j') F₁ F₃ h'' := by
  apply facetQuotEquiv_ext
  intro y
  obtain ⟨hy, e⟩ := slTwoIota_mk p b j' F₂ F₃ h' y
  obtain ⟨hy'', e''⟩ := slTwoIota_mk p _ _ F₁ F₃ h'' y
  rw [LieEquiv.trans_apply, e, e'']
  obtain ⟨hy', e'⟩ := slTwoIota_mk p a j F₁ F₂ h ⟨_, hy⟩
  rw [e']
  exact facet_mk_congr _ _ (slTwoPsi_comp p a b j j' y)

/-- `ι_w : L_{F₂} ≅ L_{F₁}` for `SL₂(ℚ_p)` (see `slTwoFacetIdentification`). -/
def slTwoIdent (w : a1.apartmentWeylGroup slTwoCoroot) (F₁ F₂ : Set ℝ)
    (h₁ : BruhatTits.IsFacet (Set.range a1.root') F₁)
    (h₂ : BruhatTits.IsFacet (Set.range a1.root') F₂)
    (h : affineSpan ℝ F₁ = affineSpan ℝ ((w : ℝ ≃ᵃ[ℝ] ℝ) '' F₂)) :
    (slTwoLattices p).facetLieAlgebra F₂ ≃ₗ⁅ℤ_[p]⁆ (slTwoLattices p).facetLieAlgebra F₁ :=
  slTwoIota p (affSgn w) (slTwoShift h₁ h₂ w h) F₁ F₂ (slTwoShift_spec h₁ h₂ w h)

theorem slTwoIdent_one (F : Set ℝ) (hF : BruhatTits.IsFacet (Set.range a1.root') F)
    (h : affineSpan ℝ F = affineSpan ℝ (((1 : a1.apartmentWeylGroup slTwoCoroot) :
      ℝ ≃ᵃ[ℝ] ℝ) '' F)) :
    slTwoIdent p 1 F F hF hF h = LieEquiv.refl := by
  have h0 : slTwoAff false 0 '' F = F := by
    convert Set.image_id F using 2 with x
    simp [slTwoAff]
  rw [slTwoIdent, slTwoIota_eq p hF hF _ h0 (by rw [OneMemClass.coe_one, affSgn_one])]
  exact slTwoIota_refl p F h0

theorem slTwoIdent_inv (w : a1.apartmentWeylGroup slTwoCoroot) (F₁ F₂ : Set ℝ)
    (h₁ : BruhatTits.IsFacet (Set.range a1.root') F₁)
    (h₂ : BruhatTits.IsFacet (Set.range a1.root') F₂)
    (h : affineSpan ℝ F₁ = affineSpan ℝ ((w : ℝ ≃ᵃ[ℝ] ℝ) '' F₂))
    (h' : affineSpan ℝ F₂ = affineSpan ℝ (((w⁻¹ : a1.apartmentWeylGroup slTwoCoroot) :
      ℝ ≃ᵃ[ℝ] ℝ) '' F₁)) :
    slTwoIdent p w⁻¹ F₂ F₁ h₂ h₁ h' = (slTwoIdent p w F₁ F₂ h₁ h₂ h).symm := by
  rw [slTwoIdent, slTwoIdent, slTwoIota_symm p _ _ F₁ F₂ _
    (slTwoAff_image_inv (slTwoShift_spec h₁ h₂ w h))]
  exact slTwoIota_eq p h₂ h₁ _ _ (by rw [InvMemClass.coe_inv, affSgn_inv])

theorem slTwoIdent_mul (w w' : a1.apartmentWeylGroup slTwoCoroot) (F₁ F₂ F₃ : Set ℝ)
    (h₁ : BruhatTits.IsFacet (Set.range a1.root') F₁)
    (h₂ : BruhatTits.IsFacet (Set.range a1.root') F₂)
    (h₃ : BruhatTits.IsFacet (Set.range a1.root') F₃)
    (h : affineSpan ℝ F₁ = affineSpan ℝ ((w : ℝ ≃ᵃ[ℝ] ℝ) '' F₂))
    (h' : affineSpan ℝ F₂ = affineSpan ℝ ((w' : ℝ ≃ᵃ[ℝ] ℝ) '' F₃))
    (h'' : affineSpan ℝ F₁ = affineSpan ℝ (((w * w' : a1.apartmentWeylGroup slTwoCoroot) :
      ℝ ≃ᵃ[ℝ] ℝ) '' F₃)) :
    slTwoIdent p (w * w') F₁ F₃ h₁ h₃ h'' =
      (slTwoIdent p w' F₂ F₃ h₂ h₃ h').trans (slTwoIdent p w F₁ F₂ h₁ h₂ h) := by
  rw [slTwoIdent, slTwoIdent, slTwoIdent, slTwoIota_trans p _ _ _ _ F₁ F₂ F₃ _ _
    (slTwoAff_image_comp (slTwoShift_spec h₁ h₂ w h) (slTwoShift_spec h₂ h₃ w' h'))]
  exact slTwoIota_eq p h₁ h₃ _ _ (by rw [MulMemClass.coe_mul, affSgn_mul])

/-- The `W̃`-strict identifications `ι_w` for `SL₂(ℚ_p)` (see
`slTwoFacetIdentification`). -/
def slTwoWeylIdent : WeylFacetIdentification (slTwoLattices p) slTwoCoroot where
  toFun := slTwoIdent p
  toFun_one := slTwoIdent_one p
  toFun_inv := slTwoIdent_inv p
  toFun_mul := slTwoIdent_mul p

/-- DeBacker's identifications `ι_w : L_{F₂}(𝔽_p) ≅ L_{F₁}(𝔽_p)` for `G = SL₂` over `ℚ_p`, with
`Λ = ℤ` the coroot lattice, so `W̃ = {x ↦ ±x + k}` is infinite dihedral. `ι_w` is induced by
`Ψ_{r,j}`, where `r` is the orientation of `w` and `j` is the unique integer for which
`x ↦ ±x + j/2` carries `F₂` onto `F₁`. `Ψ_{r,j}` is `Ad(diag(p^j, 1))`, preceded by
`Ad(n₀)`, `n₀ = !![0, 1; -1, 0]`, when `r = true`. At vertices, `j = 2k` for `w = (x ↦ ±x + k)`,
so `ι_w` is `Ad(n_w)` with `n_w = diag(p^k, p^{-k}) n₀^r`. On alcoves `L_C = 𝔽_p H`, and `ι_w` is
`Ad(n_w)` followed by the canonical `L_{wC} ≅ L_C` (`H ↦ H`): `[H] ↦ ±[H]`, the sign of the
linear part of `w`. The laws hold strictly: the orientations multiply and the shift is unique.
Stated at `Nrm = W̃`, `ν = id`: the pull-back of the `W̃`-strict `slTwoWeylIdent`.
See more: clay-harmonic-analysis-trace-formula, Definition 4.4.2 (`G = SL₂`). -/
def slTwoFacetIdentification :
    (slTwoLattices p).FacetIdentification slTwoCoroot (a1.apartmentWeylGroup slTwoCoroot) :=
  (slTwoWeylIdent p).ofWeyl (MonoidHom.id _)

/-- The reflection `s = s_{α,0} : x ↦ -x` of the apartment, in `W̃`. -/
def slTwoReflection : a1.apartmentWeylGroup slTwoCoroot :=
  ⟨a1.flip.affineReflection true 0,
    Subgroup.mem_sup_left (Subgroup.subset_closure ⟨(true, 0), rfl⟩)⟩

theorem slTwoReflection_apply (x : ℝ) : (slTwoReflection : ℝ ≃ᵃ[ℝ] ℝ) x = -x := by
  simp [slTwoReflection, RootPairing.reflection_apply, a1]
  ring

theorem slTwoReflection_affineSpan :
    affineSpan ℝ ({0} : Set ℝ) =
      affineSpan ℝ ((slTwoReflection : ℝ ≃ᵃ[ℝ] ℝ) '' ({0} : Set ℝ)) := by
  rw [Set.image_singleton, slTwoReflection_apply, neg_zero]

theorem slTwoE_mem_zero : slTwoE p 0 ∈ (slTwoLattices p).facetLattice {0} :=
  slTwoE_mem_facetLattice p (by norm_num)

theorem slTwoF_mem_zero : slTwoF p 0 ∈ (slTwoLattices p).facetLattice {0} :=
  slTwoF_mem_facetLattice p (by norm_num)

/-- At the vertex `x = 0`, `ι_s` is `Ad(n₀)`, `n₀ = !![0, 1; -1, 0]`: it sends `[E]` to `[-F]`. -/
theorem slTwoFacetIdentification_vertex :
    (slTwoFacetIdentification p).toFun slTwoReflection {0} {0} a1_isFacet_zero a1_isFacet_zero
      slTwoReflection_affineSpan (LieSubmodule.Quotient.mk ⟨slTwoE p 0, slTwoE_mem_zero p⟩) =
      LieSubmodule.Quotient.mk ⟨-slTwoF p 0, neg_mem (slTwoF_mem_zero p)⟩ := by
  have h0 : slTwoAff true 0 '' ({0} : Set ℝ) = {0} := by simp [slTwoAff]
  have hs : affSgn (slTwoReflection : ℝ ≃ᵃ[ℝ] ℝ) = true := by
    simp [affSgn, slTwoReflection_apply]
  show slTwoIdent p slTwoReflection {0} {0} a1_isFacet_zero a1_isFacet_zero
    slTwoReflection_affineSpan _ = _
  rw [slTwoIdent, slTwoIota_eq p a1_isFacet_zero a1_isFacet_zero _ h0 hs]
  obtain ⟨hy, e⟩ := slTwoIota_mk p true 0 {0} {0} h0 ⟨slTwoE p 0, slTwoE_mem_zero p⟩
  rw [e]
  refine facet_mk_congr _ _ ?_
  apply slTwo_ext <;> simp [slTwoPsi_apply, slTwoPsiFun, slTwoE, slTwoF]

/-- In `L_0 = 𝔰𝔩₂(𝔽_p)`, `[E] ≠ [-F]`: `E + F ∉ 𝔤_0^+ ⊆ p 𝔰𝔩₂(ℤ_p)`. -/
theorem slTwo_mk_E_ne_mk_negF :
    (LieSubmodule.Quotient.mk ⟨slTwoE p 0, slTwoE_mem_zero p⟩ :
      (slTwoLattices p).facetLieAlgebra {0}) ≠
      LieSubmodule.Quotient.mk ⟨-slTwoF p 0, neg_mem (slTwoF_mem_zero p)⟩ := by
  intro h
  have h1 := (Submodule.Quotient.eq _).1 h
  have h2 := slTwo_facetLatticePlus_zero_le p h1 0 1
  simp [slTwoE, slTwoF] at h2

/-- Non-degeneracy of `slTwoFacetIdentification`: the apartment has more than one facet, and at the
vertex `x = 0` the identification `ι_s` of the reflection `s : x ↦ -x` is not the identity of
`L_0 = 𝔰𝔩₂(𝔽_p)`. -/
theorem slTwoFacetIdentification_ne_refl :
    (slTwoFacetIdentification p).toFun slTwoReflection {0} {0} a1_isFacet_zero a1_isFacet_zero
      slTwoReflection_affineSpan ≠ LieEquiv.refl := by
  intro h
  have := slTwoFacetIdentification_vertex p
  rw [h] at this
  exact slTwo_mk_E_ne_mk_negF p this

/-- A related pair on the `SL₂` model: `({0}, {[-F]}) ∼ ({0}, {[E]})` through `s`, although
`[-F] ≠ [E]`. -/
theorem slTwo_distinguishedIndexRel_vertex :
    (slTwoLattices p).DistinguishedIndexRel (slTwoFacetIdentification p)
      ⟨{0}, {LieSubmodule.Quotient.mk ⟨-slTwoF p 0, neg_mem (slTwoF_mem_zero p)⟩}⟩
      ⟨{0}, {LieSubmodule.Quotient.mk ⟨slTwoE p 0, slTwoE_mem_zero p⟩}⟩ :=
  ⟨a1_isFacet_zero, a1_isFacet_zero, slTwoReflection, slTwoReflection_affineSpan, by
    rw [Set.image_singleton, slTwoFacetIdentification_vertex]⟩

/-- Characterisation item 1 on the `SL₂(ℚ_p)` model: `∼` is an equivalence relation on `I^d`, for
every family `D` of reductive data on the `L_F`. -/
theorem slTwo_distinguishedIndexRel_equivalence {H V : Set ℝ → Type*} [∀ F, Group (H F)]
    [∀ F, AddCommGroup (V F)] [∀ F, Module ℤ_[p] (V F)]
    (D : ∀ F, LieAlgebra.ReductiveDatum ℤ_[p] (H F) ((slTwoLattices p).facetLieAlgebra F) (V F)) :
    Equivalence (fun a b : (slTwoLattices p).distinguishedIndexSet D =>
      (slTwoLattices p).DistinguishedIndexRel (slTwoFacetIdentification p) a.1 b.1) :=
  distinguishedIndexRel_equivalence (slTwoLattices p) D (slTwoFacetIdentification p)

/-- DeBacker's identifications for `G = SL₂` over `ℚ₃` (`slTwoFacetIdentification` at `p = 3`).
See more: clay-harmonic-analysis-trace-formula, Definition 4.4.2 (`G = SL₂`, semisimple, split). -/
def slTwoFacetIdentificationThree :
    (slTwoLattices 3).FacetIdentification slTwoCoroot (a1.apartmentWeylGroup slTwoCoroot) :=
  slTwoFacetIdentification 3

end SL2Ident

end NilpotentOrbitSanity
