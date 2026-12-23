import Canon.RepresentationTheory.Smooth.IntertwiningOperator
import Canon.RepresentationTheory.Smooth.Parahoric
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Topology.Algebra.Group.Matrix

open MeasureTheory
open scoped MatrixGroups

noncomputable section

namespace Matrix.SpecialLinearGroup

variable (k : Type*) [NormedField k] [IsUltrametricDist k]

/-- The isomorphism `a ↦ diag(a, a⁻¹)` of `k^×` onto the diagonal torus `A`.
See more: casselman-admissible-representations, §9.1, unnumbered.
Catalogue: nt-con-standard-subgroups-of-sl2-k-for-the-unramified-principal-ser. -/
def diagUnits : kˣ →* SL(2, k) where
  toFun a := ⟨!![(a : k), 0; 0, ((a⁻¹ : kˣ) : k)], by simp⟩
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' a b := Subtype.ext <| by
    change _ = (_ : Matrix (Fin 2) (Fin 2) k) * _
    ext i j; fin_cases i <;> fin_cases j <;> simp [mul_comm]

/-- `A^- = {diag(a, a⁻¹) : 0 < |a| ≤ 1}`.
See more: casselman-admissible-representations, §9.1, unnumbered.
Catalogue: nt-con-standard-subgroups-of-sl2-k-for-the-unramified-principal-ser. -/
def antidominantTorus : Set SL(2, k) := diagUnits k '' {a | ‖(a : k)‖ ≤ 1}

/-- `x ↦ n(x) = (1 x; 0 1)`, onto the upper unipotent subgroup `N`.
See more: casselman-admissible-representations, §9.1, unnumbered.
Catalogue: nt-con-standard-subgroups-of-sl2-k-for-the-unramified-principal-ser. -/
def upperUnipotentHom : Multiplicative k →* SL(2, k) where
  toFun x := ⟨!![1, x.toAdd; 0, 1], by simp⟩
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' x y := Subtype.ext <| by
    change _ = (_ : Matrix (Fin 2) (Fin 2) k) * _
    ext i j; fin_cases i <;> fin_cases j <;> simp [add_comm]

/-- The standard parabolic `P = AN`: the upper-triangular matrices, `c = 0`.
See more: casselman-admissible-representations, §9.1, unnumbered.
Catalogue: nt-con-standard-subgroups-of-sl2-k-for-the-unramified-principal-ser. -/
def borelSubgroup : Subgroup SL(2, k) where
  carrier := {g | g 1 0 = 0}
  mul_mem' {a b} ha hb := by simp_all [coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  one_mem' := by simp
  inv_mem' {a} ha := by simp_all [coe_inv, adjugate_fin_two]

/-- The Weyl element `w = (0 1; -1 0)`, so that `W = N(A)/A = {1, w}`.
See more: casselman-admissible-representations, §9.1, unnumbered.
Catalogue: nt-con-standard-subgroups-of-sl2-k-for-the-unramified-principal-ser. -/
def casselmanWeylElement : SL(2, k) := ⟨!![0, 1; -1, 0], by simp⟩

/-- `K = G(O) = SL₂(O)`: the matrices all of whose entries have `|·| ≤ 1`.
See more: casselman-admissible-representations, §9.1, unnumbered.
Catalogue: nt-con-standard-subgroups-of-sl2-k-for-the-unramified-principal-ser. -/
def integralSubgroup : Subgroup SL(2, k) where
  carrier := {g | ∀ i j, ‖g i j‖ ≤ 1}
  mul_mem' {a b} ha hb i j := by
    rw [coe_mul, mul_apply, Fin.sum_univ_two]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_) <;> rw [norm_mul] <;>
      exact mul_le_one₀ (ha _ _) (norm_nonneg _) (hb _ _)
  one_mem' i j := by fin_cases i <;> fin_cases j <;> simp
  inv_mem' {a} ha i j := by
    rw [coe_inv, adjugate_fin_two]; fin_cases i <;> fin_cases j <;> simpa using ha _ _

/-- The Iwahori subgroup `B ⊆ K` of the matrices upper triangular mod `η`: `|c| < 1`.
See more: casselman-admissible-representations, §9.2, unnumbered.
Catalogue: nt-con-explicit-bases-k-1-w-of-isk-and-isb-and-the-projection-ps. -/
def iwahoriSubgroup : Subgroup SL(2, k) where
  carrier := {g | (∀ i j, ‖g i j‖ ≤ 1) ∧ ‖g 1 0‖ < 1}
  mul_mem' {a b} ha hb := by
    refine ⟨fun i j => ?_, ?_⟩ <;> rw [coe_mul, mul_apply, Fin.sum_univ_two]
    · refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_) <;> rw [norm_mul] <;>
        exact mul_le_one₀ (ha.1 _ _) (norm_nonneg _) (hb.1 _ _)
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_) <;> rw [norm_mul]
    · exact (mul_le_of_le_one_right (norm_nonneg _) (hb.1 0 0)).trans_lt ha.2
    · exact (mul_le_of_le_one_left (norm_nonneg _) (ha.1 1 1)).trans_lt hb.2
  one_mem' := ⟨fun i j => by fin_cases i <;> fin_cases j <;> simp, by simp⟩
  inv_mem' {a} ha := by
    refine ⟨fun i j => ?_, ?_⟩ <;> rw [coe_inv, adjugate_fin_two]
    · fin_cases i <;> fin_cases j <;> simpa using ha.1 _ _
    · simpa using ha.2

/-- `ν^s : x ↦ |x|^s` on `k^× ≅ A`, complex powers of the modulus `ν = |·| = δ_P^{1/2}`.
See more: casselman-admissible-representations, §9.1, unnumbered.
Catalogue: nt-con-the-modulus-character-and-the-unramified-characters-of-a-for. -/
def modulusPow (s : ℂ) : kˣ →* ℂˣ where
  toFun x := Units.mk0 (((‖(x : k)‖ : ℝ) : ℂ) ^ s) (by simp [Complex.cpow_eq_zero_iff])
  map_one' := by ext; simp
  map_mul' x y := by
    ext; simp [Complex.mul_cpow_ofReal_nonneg (norm_nonneg (x : k)) (norm_nonneg (y : k))]

/-- The torus part `p = (a b; 0 a⁻¹) ↦ a` of `P`, through which characters of `A` extend to `P`.
See more: casselman-admissible-representations, §9.1, unnumbered.
Catalogue: nt-con-the-modulus-character-and-the-unramified-characters-of-a-for. -/
def borelTorusPart : borelSubgroup k →* kˣ where
  toFun g :=
    have h : (g : SL(2, k)) 1 0 = 0 := g.2
    have hd : (g : SL(2, k)) 0 0 * (g : SL(2, k)) 1 1 = 1 := by
      have := (g : SL(2, k)).2; rw [det_fin_two, h, mul_zero, sub_zero] at this; exact this
    ⟨(g : SL(2, k)) 0 0, (g : SL(2, k)) 1 1, hd, by rw [mul_comm]; exact hd⟩
  map_one' := Units.ext (by simp)
  map_mul' a b := Units.ext (by
    have h : (b : SL(2, k)) 1 0 = 0 := b.2
    simp [coe_mul, Matrix.mul_apply, Fin.sum_univ_two, h])

/-- `sgn_nr : η^n u ↦ (-1)^n`, the character `ν^{πi/log q}` for `q = |η|⁻¹`, `η` a uniformiser.
See more: casselman-admissible-representations, §9.1, unnumbered.
Catalogue: nt-not-unramified-quadratic-character. -/
def unramifiedQuadraticCharacter (η : kˣ) : kˣ →* ℂˣ :=
  modulusPow k (Real.pi * Complex.I / (Real.log ‖(η : k)‖⁻¹ : ℂ))

/-- The space of `I_s = i_P^G ν^s = Ind_P^G ν^{s+1}`: smooth `f` with `f(pg) = ν^{s+1}(a) f(g)`.
See more: casselman-admissible-representations, §9.2, unnumbered.
Catalogue: nt-not-unramified-principal-series-representation. -/
def principalSeriesSpace (s : ℂ) : Submodule ℂ (SL(2, k) → ℂ) :=
  (borelSubgroup k).smoothInductionSpace (Representation.twist
    (Representation.trivial ℂ _ ℂ) ((modulusPow k (s + 1)).comp (borelTorusPart k)))

/-- The unramified principal series `I_s`: `G = SL₂(k)` acting by right translation.
See more: casselman-admissible-representations, §9.2, unnumbered.
Catalogue: nt-not-unramified-principal-series-representation. -/
def principalSeries (s : ℂ) : Representation ℂ SL(2, k) (principalSeriesSpace k s) :=
  (borelSubgroup k).smoothInducedRep _

/-- `φ_K(nak) = ν^{s+1}(a)`: at `g` with bottom row `(c, d)`, `max(|c|, |d|)^{-(s+1)}`.
See more: casselman-admissible-representations, §9.2, unnumbered.
Catalogue: nt-con-explicit-bases-k-1-w-of-isk-and-isb-and-the-projection-ps. -/
def sphericalVector (s : ℂ) (g : SL(2, k)) : ℂ :=
  ((max ‖g 1 0‖ ‖g 1 1‖ : ℝ) : ℂ) ^ (-(s + 1))

/-- `φ_1(nak) = ν^{s+1}(a)` for `k ∈ B`, else `0`: `|d|^{-(s+1)}` if `|c| < |d|`, else `0`.
See more: casselman-admissible-representations, §9.2, unnumbered.
Catalogue: nt-con-explicit-bases-k-1-w-of-isk-and-isb-and-the-projection-ps. -/
def iwahoriVectorOne (s : ℂ) (g : SL(2, k)) : ℂ :=
  if ‖g 1 0‖ < ‖g 1 1‖ then ((‖g 1 1‖ : ℝ) : ℂ) ^ (-(s + 1)) else 0

/-- `φ_w(nak) = ν^{s+1}(a)` for `k ∈ BwB`, else `0`: `|c|^{-(s+1)}` if `|d| ≤ |c|`, else `0`.
See more: casselman-admissible-representations, §9.2, unnumbered.
Catalogue: nt-con-explicit-bases-k-1-w-of-isk-and-isb-and-the-projection-ps. -/
def iwahoriVectorW (s : ℂ) (g : SL(2, k)) : ℂ :=
  if ‖g 1 1‖ ≤ ‖g 1 0‖ then ((‖g 1 0‖ : ℝ) : ℂ) ^ (-(s + 1)) else 0

/-- The subspace `I_{w,s} ⊆ I_s` of the functions supported in the big cell `PwP`.
See more: casselman-admissible-representations, §9.3, unnumbered.
Catalogue: nt-con-the-subspace-iw-s-the-functional-w-s-and-the-operator-dw-s. -/
def bigCellSubspace (s : ℂ) : Submodule ℂ (principalSeriesSpace k s) where
  carrier := {f | Function.support f.1 ⊆
    DoubleCoset.doubleCoset (casselmanWeylElement k) (borelSubgroup k) (borelSubgroup k)}
  zero_mem' := by simp
  add_mem' hf hf' := (Function.support_add _ _).trans (Set.union_subset hf hf')
  smul_mem' c f hf := (Function.support_const_smul_subset c f.1).trans hf

/-- `Φ(nawn₁) = ν^{-s+1}(a)` on `PwP`: `|c|^{s-1}` where `c ≠ 0`, and `0` off `PwP`.
See more: casselman-admissible-representations, §9.3, unnumbered.
Catalogue: nt-con-the-subspace-iw-s-the-functional-w-s-and-the-operator-dw-s. -/
def bigCellKernel (s : ℂ) (g : SL(2, k)) : ℂ :=
  if ‖g 1 0‖ = 0 then 0 else ((‖g 1 0‖ : ℝ) : ℂ) ^ (s - 1)

/-- The projection `P_s f(x) = ∫_P ν^{-s+1}(a) f(px) dp` from `C_c^∞(G)` to `I_s`.
See more: casselman-admissible-representations, §9.2, unnumbered.
Catalogue: nt-con-explicit-bases-k-1-w-of-isk-and-isb-and-the-projection-ps. -/
def principalSeriesProjection [MeasurableSpace SL(2, k)] (μ : Measure (borelSubgroup k)) (s : ℂ)
    (f : SL(2, k) → ℂ) (x : SL(2, k)) : ℂ :=
  ∫ p, (modulusPow k (-s + 1) (borelTorusPart k p) : ℂ) * f (p * x) ∂μ

/-- `Λ_{w,s}(f) = ∫_N f(wn) dn`, with `dn = dx` for `n = n(x)`.
See more: casselman-admissible-representations, §9.3, unnumbered.
Catalogue: nt-con-the-subspace-iw-s-the-functional-w-s-and-the-operator-dw-s. -/
def bigCellFunctional [MeasurableSpace k] (μ : Measure k) (f : SL(2, k) → ℂ) : ℂ :=
  ∫ x, f (casselmanWeylElement k * upperUnipotentHom k (.ofAdd x)) ∂μ

/-- `D_{w,s} = Λ_{w,s} ∘ P_s : C_c^∞(PwP) → ν^{-s+1}`.
See more: casselman-admissible-representations, §9.3, unnumbered.
Catalogue: nt-con-the-subspace-iw-s-the-functional-w-s-and-the-operator-dw-s. -/
def bigCellOperator [MeasurableSpace SL(2, k)] [MeasurableSpace k] (μP : Measure (borelSubgroup k))
    (μN : Measure k) (s : ℂ) (f : SL(2, k) → ℂ) : ℂ :=
  bigCellFunctional k μN (principalSeriesProjection k μP s f)

/-- `T_{w,s} : I_s → I_{-s}`, `s` regular: the `G`-map with `T_{w,s} f(1) = Λ_{w,s} f` on `I_{w,s}`.
See more: casselman-admissible-representations, §9.3, unnumbered.
Catalogue: nt-con-standard-intertwining-operator-2. -/
structure StandardIntertwiningOperator [MeasurableSpace k] (μ : Measure k) (s : ℂ) where
  /-- `s` is regular: `ν^s ≠ ν^{-s}`. -/ regular : modulusPow k s ≠ modulusPow k (-s)
  /-- The `G`-morphism `I_s → I_{-s}`. -/
  toIntertwiningMap : (principalSeries k s).IntertwiningMap (principalSeries k (-s))
  /-- `T_{w,s} f(1) = Λ_{w,s}(f)` on `I_{w,s}`. -/
  apply_one : ∀ f ∈ bigCellSubspace k s, (toIntertwiningMap f).1 1 = bigCellFunctional k μ f.1

/-- The basis `f_{1,s}, f_{w,s}` of `I_s^B` dual to `Λ_1 : f ↦ f(1)` and `Λ_w : f ↦ T_{w,s} f(1)`.
See more: casselman-admissible-representations, §9.4, unnumbered.
Catalogue: nt-con-the-dual-basis-f1-s-fw-s-of-isb-for-sl2-k. -/
structure IwahoriDualBasis [MeasurableSpace k] {μ : Measure k} {s : ℂ}
    (T : StandardIntertwiningOperator k μ s) where
  /-- `f_{1,s}`. -/ fOne : principalSeriesSpace k s
  /-- `f_{w,s}`. -/ fW : principalSeriesSpace k s
  /-- `f_{1,s} ∈ I_s^B`. -/
  fOne_fixed : ∀ b ∈ iwahoriSubgroup k, principalSeries k s b fOne = fOne
  /-- `f_{w,s} ∈ I_s^B`. -/ fW_fixed : ∀ b ∈ iwahoriSubgroup k, principalSeries k s b fW = fW
  /-- `Λ_1(f_{1,s}) = 1`. -/ fOne_one : fOne.1 1 = 1
  /-- `Λ_1(f_{w,s}) = 0`. -/ fW_one : fW.1 1 = 0
  /-- `Λ_w(f_{1,s}) = 0`. -/ intertwining_fOne : (T.toIntertwiningMap fOne).1 1 = 0
  /-- `Λ_w(f_{w,s}) = 1`. -/ intertwining_fW : (T.toIntertwiningMap fW).1 1 = 1

end Matrix.SpecialLinearGroup
