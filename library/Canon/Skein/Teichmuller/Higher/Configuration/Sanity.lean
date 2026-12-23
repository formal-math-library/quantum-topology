import Canon.Skein.Teichmuller.Higher.Configuration
import Canon.Topology.FiberBundle.Associated
import Mathlib.Algebra.Field.Rat
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Constructions
import Mathlib.Topology.FiberBundle.Constructions

open Module Matrix
open scoped LinearAlgebra.Projectivization

universe u

noncomputable section

namespace VolumeForm.Sanity

/-- The standard volume form on `Kⁿ`, the determinant of the rows. -/
def std (K : Type*) [Field K] (n : ℕ) : VolumeForm K (Fin n → K) n where
  form := (Pi.basisFun K (Fin n)).det
  finrank_eq := Module.finrank_fin_fun K
  ne_zero := (Pi.basisFun K (Fin n)).det_ne_zero

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] {n : ℕ}

/-- On `K²` with the standard volume form, `Δ(a, b) = a₀ b₁ − a₁ b₀`.
Catches a determinant evaluated on the reversed tuple (the opposite sign). -/
theorem det_std_two (a b : Fin 2 → K) : (std K 2).det ![a, b] = a 0 * b 1 - a 1 * b 0 := by
  simp only [VolumeForm.det, std]
  rw [Pi.basisFun_det_apply, Matrix.det_fin_two]
  simp

/-- A volume form does not vanish on any basis (it trivialises `det V*`).
Catches a volume form allowed to be zero. -/
theorem det_basis_ne_zero (ω : VolumeForm K V n) (b : Basis (Fin n) K V) : ω.det b ≠ 0 := by
  intro h
  apply ω.ne_zero
  rw [ω.form.eq_smul_basis_det b]
  simp only [VolumeForm.det] at h
  rw [h, zero_smul]

/-- Degenerate case `n = 0`: a `0`-dimensional volume form exists exactly when `finrank K V = 0`
(`V = 0`), with the `FiniteDimensional` instance passed explicitly. Catches `VolumeForm` without
the `[FiniteDimensional K V]` binder, under which `VolumeForm K V 0` is inhabited for every
infinite-dimensional `V` through `finrank`'s junk value `0`. -/
theorem nonempty_volumeForm_zero_iff {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] (h : FiniteDimensional K V) :
    Nonempty (@VolumeForm K V _ _ _ h 0) ↔ Module.finrank K V = 0 := by
  refine ⟨fun ⟨ω⟩ => ω.finrank_eq, fun hV => ⟨⟨AlternatingMap.constOfIsEmpty K V
    (Fin 0) 1, hV, fun h0 => one_ne_zero
      (congrArg (fun f : V [⋀^Fin 0]→ₗ[K] K => f Fin.elim0) h0)⟩⟩⟩

/-- The defining property `⟨a × b, c⟩ = Δ(a, b, c)`. Catches swapped factors. -/
theorem cross_apply_eq_det (ω : VolumeForm K V 3) (a b c : V) :
    ω.cross a b c = ω.det ![a, b, c] := by
  simp [cross, VolumeForm.det]

/-- On `K³` with the standard volume form, `⟨a × b, c⟩ = (a ×₃ b) ⬝ᵥ c` for Mathlib's
`crossProduct`. Catches swapped factors (the opposite sign). -/
theorem cross_std (a b c : Fin 3 → K) : (std K 3).cross a b c = crossProduct a b ⬝ᵥ c := by
  rw [cross_apply_eq_det]
  simp only [VolumeForm.det, std]
  rw [Pi.basisFun_det_apply, Matrix.det_fin_three]
  simp [cross_apply, dotProduct, Fin.sum_univ_three]
  ring

/-- `⟨ω*, ω⟩ = 1`: for every basis `b` of `V`, `ω*(b*) · ω(b) = 1`, `b*` the dual basis.
Catches the dual form scaled by `ω(b)` instead of `ω(b)⁻¹`, or not normalised. -/
theorem dual_det_dualBasis_mul (ω : VolumeForm K V n) (b : Basis (Fin n) K V) :
    ω.dual.det b.dualBasis * ω.det b = 1 := by
  have hb : ω.form b ≠ 0 := det_basis_ne_zero ω b
  simp only [VolumeForm.det, dual, AlternatingMap.smul_apply, smul_eq_mul]
  set c := Module.finBasisOfFinrankEq K V ω.finrank_eq
  have hD : c.dualBasis.det b.dualBasis = b.det c := by
    rw [Basis.det_apply, Basis.det_apply, ← Matrix.det_transpose (b.toMatrix c)]
    congr 1
    ext i j
    simp [Basis.toMatrix_apply]
  have hc : ω.form c = ω.form b * b.det c := by
    conv_lhs => rw [ω.form.eq_smul_basis_det b]
    simp
  have hbc : b.det c ≠ 0 := (b.isUnit_det c).ne_zero
  rw [hD, hc]
  field_simp

/-- The dual of the standard volume form on `K³` is `1` on the standard dual basis. -/
theorem dual_std_dualBasis : (std K 3).dual.det (Pi.basisFun K (Fin 3)).dualBasis = 1 := by
  have h := dual_det_dualBasis_mul (std K 3) (Pi.basisFun K (Fin 3))
  simp only [VolumeForm.det, std, Basis.det_self, mul_one] at h ⊢
  exact h

end VolumeForm.Sanity

namespace Projectivization.Sanity

open VolumeForm.Sanity

section CrossRatio

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- `Δ(a v, b w) = a b Δ(v, w)`. -/
theorem det_units_smul (ω : VolumeForm K V 2) (a b : Kˣ) (v w : V) :
    ω.det ![a • v, b • w] = (a * b : K) * ω.det ![v, w] := by
  have h : ![a • v, b • w] = fun i => ![(a : K), (b : K)] i • ![v, w] i := by
    funext i; fin_cases i <;> rfl
  rw [h]
  simp [VolumeForm.det, AlternatingMap.map_smul_univ, Fin.prod_univ_two]

/-- `r⁺` computed on arbitrary nonzero representatives (independence of the representatives).
Catches a formula that is not homogeneous in each point. -/
theorem crossRatio_mk (ω : VolumeForm K V 2) (v₁ v₂ v₃ v₄ : V) (h₁ : v₁ ≠ 0) (h₂ : v₂ ≠ 0)
    (h₃ : v₃ ≠ 0) (h₄ : v₄ ≠ 0) :
    crossRatio ω (mk K v₁ h₁) (mk K v₂ h₂) (mk K v₃ h₃) (mk K v₄ h₄) =
      ω.det ![v₁, v₂] * ω.det ![v₃, v₄] / (ω.det ![v₁, v₄] * ω.det ![v₂, v₃]) := by
  obtain ⟨a₁, e₁⟩ := exists_smul_eq_mk_rep K v₁ h₁
  obtain ⟨a₂, e₂⟩ := exists_smul_eq_mk_rep K v₂ h₂
  obtain ⟨a₃, e₃⟩ := exists_smul_eq_mk_rep K v₃ h₃
  obtain ⟨a₄, e₄⟩ := exists_smul_eq_mk_rep K v₄ h₄
  rw [crossRatio, ← e₁, ← e₂, ← e₃, ← e₄, det_units_smul, det_units_smul, det_units_smul,
    det_units_smul]
  have hu : ((a₁ : K) * a₂ * a₃ * a₄) ≠ 0 := by simp
  rw [← mul_div_mul_left (ω.det ![v₁, v₂] * ω.det ![v₃, v₄]) _ hu]
  congr 1 <;> ring

/-- Degenerate case `x₁ = x₂`: `r⁺(x, x, y, z) = 0`, the classical extended value
(`Δ(v, v) = 0` in the numerator). Catches the classical ordering, which gives `1`. -/
theorem crossRatio_self_left (ω : VolumeForm K V 2) (x y z : ℙ K V) :
    crossRatio ω x x y z = 0 := by
  have h : ω.det ![x.rep, x.rep] = 0 :=
    ω.form.map_eq_zero_of_eq ![x.rep, x.rep] (i := 0) (j := 1) rfl (by decide)
  rw [crossRatio, h, zero_mul, zero_div]

/-- Degenerate case `x₁ = x₄`: the denominator `Δ(v₁, v₄)` vanishes and `r⁺(x, y, z, x)` is the
documented junk value `0` (classically `∞`). -/
theorem crossRatio_self_outer (ω : VolumeForm K V 2) (x y z : ℙ K V) :
    crossRatio ω x y z x = 0 := by
  have h : ω.det ![x.rep, x.rep] = 0 :=
    ω.form.map_eq_zero_of_eq ![x.rep, x.rep] (i := 0) (j := 1) rfl (by decide)
  rw [crossRatio, h, zero_mul, div_zero]

end CrossRatio

theorem vec_ne_zero_one {K : Type*} [Field K] (z : K) : ![z, 1] ≠ 0 :=
  fun h => by simpa using congrFun h 1

theorem vec_one_zero_ne {K : Type*} [Field K] : ![(1 : K), 0] ≠ 0 :=
  fun h => by simpa using congrFun h 0

/-- The point `∞ = [1 : 0]` of `P¹(K)`. -/
def infty (K : Type*) [Field K] : ℙ K (Fin 2 → K) := mk K ![1, 0] vec_one_zero_ne

/-- The point `z = [z : 1]` of `P¹(K)`. -/
def affinePt {K : Type*} [Field K] (z : K) : ℙ K (Fin 2 → K) := mk K ![z, 1] (vec_ne_zero_one z)

variable {K : Type*} [Field K]

/-- `r⁺(∞, −1, 0, t) = t`. Catches the classical ordering
`Δ(v₁,v₃)Δ(v₂,v₄) / (Δ(v₁,v₄)Δ(v₂,v₃))`, which gives `1 + t`, and an inverted ratio. -/
theorem crossRatio_infty_neg_one_zero (t : K) :
    crossRatio (std K 2) (infty K) (affinePt (-1)) (affinePt 0) (affinePt t) = t := by
  simp only [infty, affinePt]
  rw [crossRatio_mk]
  simp [det_std_two]

/-- `r⁺(∞, 0, 1, x) = x − 1` (so `r(∞, 0, 1, x) = x` is in another
normalisation). Catches the classical ordering, which gives `x`. -/
theorem crossRatio_infty_zero_one (x : K) :
    crossRatio (std K 2) (infty K) (affinePt 0) (affinePt 1) (affinePt x) = x - 1 := by
  simp only [infty, affinePt]
  rw [crossRatio_mk]
  simp [det_std_two]
  ring

/-- Test for the sign: `r(∞, −1, 0, t) = −t`. Catches a signed cross-ratio without the sign. -/
theorem signedCrossRatio_infty_neg_one_zero (t : K) :
    signedCrossRatio (std K 2) (infty K) (affinePt (-1)) (affinePt 0) (affinePt t) = -t := by
  rw [signedCrossRatio, crossRatio_infty_neg_one_zero]

/-- `r(∞, 0, 1, x) = 1 − x`. Catches a signed cross-ratio without the sign. -/
theorem signedCrossRatio_infty_zero_one (x : K) :
    signedCrossRatio (std K 2) (infty K) (affinePt 0) (affinePt 1) (affinePt x) = 1 - x := by
  rw [signedCrossRatio, crossRatio_infty_zero_one]
  ring

section TripleRatio

variable {V : Type*} [AddCommGroup V] [Module K V]

/-- The flag `([v], [f])` from representatives with `f v = 0`. -/
def flagOf (v : V) (f : Dual K V) (hv : v ≠ 0) (hf : f ≠ 0) (h : f v = 0) :
    PointHyperplaneFlag K V where
  point := mk K v hv
  hyperplane := mk K f hf
  incident := by
    obtain ⟨a, ha⟩ := exists_smul_eq_mk_rep K v hv
    obtain ⟨b, hb⟩ := exists_smul_eq_mk_rep K f hf
    rw [← ha, ← hb]
    simp [Units.smul_def, h]

/-- `r₃⁺` computed on arbitrary representatives (independence of the representatives).
Catches a formula that is not homogeneous in each vector and covector. -/
theorem tripleRatio_flagOf (v₁ v₂ v₃ : V) (f₁ f₂ f₃ : Dual K V) (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0)
    (hv₃ : v₃ ≠ 0) (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0) (hf₃ : f₃ ≠ 0) (h₁ : f₁ v₁ = 0)
    (h₂ : f₂ v₂ = 0) (h₃ : f₃ v₃ = 0) :
    tripleRatio (flagOf v₁ f₁ hv₁ hf₁ h₁) (flagOf v₂ f₂ hv₂ hf₂ h₂) (flagOf v₃ f₃ hv₃ hf₃ h₃) =
      f₁ v₂ * f₂ v₃ * f₃ v₁ / (f₁ v₃ * f₂ v₁ * f₃ v₂) := by
  obtain ⟨a₁, e₁⟩ := exists_smul_eq_mk_rep K v₁ hv₁
  obtain ⟨a₂, e₂⟩ := exists_smul_eq_mk_rep K v₂ hv₂
  obtain ⟨a₃, e₃⟩ := exists_smul_eq_mk_rep K v₃ hv₃
  obtain ⟨b₁, g₁⟩ := exists_smul_eq_mk_rep K f₁ hf₁
  obtain ⟨b₂, g₂⟩ := exists_smul_eq_mk_rep K f₂ hf₂
  obtain ⟨b₃, g₃⟩ := exists_smul_eq_mk_rep K f₃ hf₃
  simp only [tripleRatio, flagOf, ← e₁, ← e₂, ← e₃, ← g₁, ← g₂, ← g₃, Units.smul_def,
    LinearMap.smul_apply, map_smul, smul_eq_mul]
  have hu : ((a₁ : K) * a₂ * a₃ * b₁ * b₂ * b₃) ≠ 0 := by simp
  rw [← mul_div_mul_left (f₁ v₂ * f₂ v₃ * f₃ v₁) _ hu]
  congr 1 <;> ring

/-- Degenerate case `F₁ = F₂`: `r₃⁺(F, F, G) = 0`, the documented value on non-generic triples
(`⟨f, v⟩ = 0` in the numerator). Catches a triple ratio dropping the factor `⟨f₁, v₂⟩`. -/
theorem tripleRatio_self_left (F G : PointHyperplaneFlag K V) : tripleRatio F F G = 0 := by
  rw [tripleRatio, F.incident, zero_mul, zero_mul, zero_div]

/-- Degenerate case `F₁ = F₂`: `r₃(F, F, G) = 0`, as for `r₃⁺`. -/
theorem signedTripleRatio_self_left (F G : PointHyperplaneFlag K V) :
    signedTripleRatio F F G = 0 := by
  rw [signedTripleRatio, tripleRatio_self_left, neg_zero]

end TripleRatio

/-- The covector `x ↦ w ⬝ᵥ x` on `K³`. -/
def dotCov (w : Fin 3 → K) : Dual K (Fin 3 → K) where
  toFun x := w ⬝ᵥ x
  map_add' x y := by simp [dotProduct_add]
  map_smul' c x := by simp

@[simp] theorem dotCov_apply (w x : Fin 3 → K) : dotCov w x = w ⬝ᵥ x := rfl

/-- The flag `([e₁], [x₂ − x₃])` in `K³`. -/
def flag₁ (K : Type*) [Field K] : PointHyperplaneFlag K (Fin 3 → K) :=
  flagOf ![1, 0, 0] (dotCov ![0, 1, -1]) (fun h => by simpa using congrFun h 0)
    (fun h => by simpa [dotProduct, Fin.sum_univ_three] using LinearMap.congr_fun h ![0, 1, 0])
    (by simp [dotProduct, Fin.sum_univ_three])

/-- The flag `([e₂], [x₁ − x₃])` in `K³`. -/
def flag₂ (K : Type*) [Field K] : PointHyperplaneFlag K (Fin 3 → K) :=
  flagOf ![0, 1, 0] (dotCov ![1, 0, -1]) (fun h => by simpa using congrFun h 1)
    (fun h => by simpa [dotProduct, Fin.sum_univ_three] using LinearMap.congr_fun h ![1, 0, 0])
    (by simp [dotProduct, Fin.sum_univ_three])

/-- The flag `([e₃], [t x₁ + x₂])` in `K³`. -/
def flag₃ (t : K) : PointHyperplaneFlag K (Fin 3 → K) :=
  flagOf ![0, 0, 1] (dotCov ![t, 1, 0]) (fun h => by simpa using congrFun h 2)
    (fun h => by simpa [dotProduct, Fin.sum_univ_three] using LinearMap.congr_fun h ![0, 1, 0])
    (by simp [dotProduct, Fin.sum_univ_three])

/-- The triple ratio takes every value: `r₃⁺(F₁, F₂, F₃(t)) = t` for the flags above
(`⟨f₁,v₂⟩⟨f₂,v₃⟩⟨f₃,v₁⟩ = −t`, `⟨f₁,v₃⟩⟨f₂,v₁⟩⟨f₃,v₂⟩ = −1`). Catches the inverted ratio and the
reversed cyclic order (both give `1/t`). -/
theorem tripleRatio_flags (t : K) : tripleRatio (flag₁ K) (flag₂ K) (flag₃ t) = t := by
  simp only [flag₁, flag₂, flag₃]
  rw [tripleRatio_flagOf]
  simp [dotProduct, Fin.sum_univ_three]

/-- `r₃(F₁, F₂, F₃(t)) = −t`. Catches a signed triple ratio without the sign. -/
theorem signedTripleRatio_flags (t : K) :
    signedTripleRatio (flag₁ K) (flag₂ K) (flag₃ t) = -t := by
  rw [signedTripleRatio, tripleRatio_flags]

/-- Non-instance: `[e₁]` does not lie on the hyperplane `[e₁*]` (`e₁*(e₁) = 1`), so no flag has
them as point and hyperplane. Catches a flag structure without the incidence law. -/
theorem not_exists_flag_e₁ :
    ¬ ∃ F : PointHyperplaneFlag K (Fin 2 → K), F.point = mk K ![1, 0] vec_one_zero_ne ∧
      F.hyperplane =
        mk K (LinearMap.proj 0) (fun h => by simpa using LinearMap.congr_fun h ![1, 0]) := by
  rintro ⟨F, hp, hH⟩
  have h := F.incident
  rw [hp, hH] at h
  obtain ⟨a, ha⟩ := exists_smul_eq_mk_rep K ![(1 : K), 0] vec_one_zero_ne
  obtain ⟨b, hb⟩ := exists_smul_eq_mk_rep K (LinearMap.proj 0 : Dual K (Fin 2 → K))
    (fun h => by simpa using LinearMap.congr_fun h ![1, 0])
  rw [← ha, ← hb] at h
  simp [Units.smul_def] at h

end Projectivization.Sanity

namespace PrincipalBundle.Sanity

open Bundle CategoryTheory TopologicalSpace

/-- The trivial principal `G`-bundle `B × G → B` for a discrete group `G`, acted on by
right multiplication. -/
abbrev trivialBundle (G : Type) [Group G] [TopologicalSpace G] [DiscreteTopology G] (B : Type)
    [TopologicalSpace B] : PrincipalBundle.{0} G B :=
  letI : MulAction Gᵐᵒᵖ (TotalSpace G (Trivial B G)) :=
    { smul := fun g p ↦ ⟨p.1, (p.2 : G) * g.unop⟩
      one_smul := fun ⟨b, x⟩ ↦ by
        change (⟨b, x * MulOpposite.unop 1⟩ : TotalSpace G (Trivial B G)) = ⟨b, x⟩
        rw [MulOpposite.unop_one, mul_one]
      mul_smul := fun g h ⟨b, x⟩ ↦ by
        change (⟨b, x * (g * h).unop⟩ : TotalSpace G (Trivial B G)) = ⟨b, x * h.unop * g.unop⟩
        rw [MulOpposite.unop_mul, mul_assoc] }
  { E := TotalSpace G (Trivial B G)
    continuousSMul := ⟨by
      have hp : Continuous fun q : Gᵐᵒᵖ × TotalSpace G (Trivial B G) =>
          Trivial.homeomorphProd B G q.2 :=
        (Trivial.homeomorphProd B G).continuous.comp continuous_snd
      have hm : Continuous fun q : G × G => q.1 * q.2 := continuous_of_discreteTopology
      exact ((Trivial.homeomorphProd B G).symm.continuous.comp <|
        (continuous_fst.comp hp).prodMk (hm.comp ((continuous_snd.comp hp).prodMk
          (MulOpposite.continuous_unop.comp continuous_fst)))).congr fun _ => rfl⟩
    proj := TotalSpace.proj
    proj_smul := fun _ _ ↦ rfl
    exists_trivialization := fun b ↦
      ⟨Trivial.trivialization B G, Set.mem_univ b, fun _ _ _ ↦ rfl⟩ }

/-- The one-point space. -/
abbrev pt : TopCat.{0} := TopCat.of PUnit

/-- The trivial `ℤ`-local system over a point. -/
abbrev trivialZ : PrincipalBundle.{0} (Multiplicative ℤ) pt := trivialBundle (Multiplicative ℤ) pt

/-- `ℤ` acting on `ℚ` by `n ↦ 2ⁿ`. -/
def twoPow : Representation ℚ (Multiplicative ℤ) ℚ where
  toFun n := ((2 : ℚ) ^ n.toAdd) • LinearMap.id
  map_one' := by ext; simp
  map_mul' a b := by
    ext
    simp [zpow_add₀ (two_ne_zero' ℚ)]
    ring

/-- For `ρ(n) = 2ⁿ` on the trivial `ℤ`-bundle over a point, a section satisfies
`s(p·1) = 2⁻¹ s(p)`. Catches the convention `s(p·g) = ρ(g) s(p)` (giving `2`) and a definition
without the equivariance condition. -/
theorem equivariantSections_twoPow (s : {p : trivialZ.E // trivialZ.proj p ∈ (⊤ : Opens pt)} → ℚ)
    (hs : s ∈ trivialZ.equivariantSections twoPow ⊤) (b : pt) :
    s ⟨⟨b, Multiplicative.ofAdd 1⟩, trivial⟩ = 2⁻¹ * s ⟨⟨b, 1⟩, trivial⟩ := by
  have h := hs.2 (Multiplicative.ofAdd 1) ⟨b, 1⟩ trivial
  refine h.trans ?_
  simp [twoPow]

/-- Non-instance: a nonzero constant is not a section for `ρ(n) = 2ⁿ`. Catches a definition
without the equivariance condition. -/
theorem const_not_mem_equivariantSections :
    (fun _ => (1 : ℚ)) ∉ trivialZ.equivariantSections twoPow ⊤ := by
  intro h
  have := h.2 (Multiplicative.ofAdd 1) ⟨PUnit.unit, 1⟩ trivial
  norm_num [twoPow] at this

variable {k : Type u} [Field k] {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
  {X : TopCat.{u}} {V : Type u} [AddCommGroup V] [Module k V]

/-- Degenerate case: over the empty open set the presheaf of sections of `L_ρ` is zero.
Catches a presheaf whose sections do not depend on the open set. -/
theorem associatedPresheaf_bot_subsingleton (P : PrincipalBundle.{u} G X)
    (ρ : Representation k G V) : Subsingleton ((P.associatedPresheaf ρ).obj (Opposite.op ⊥)) := by
  change Subsingleton (P.equivariantSections ρ ⊥)
  exact ⟨fun s t => Subtype.ext (funext fun p => absurd p.2 (by simp))⟩

/-- `L_ρ` is the sheafification of the presheaf of equivariant sections: a map from that
presheaf to a sheaf factors through `toSheafify` and a map out of `L_ρ`. Catches a sheaf
built from another presheaf (for instance that of the trivial representation). -/
theorem associatedSheaf_lift (P : PrincipalBundle.{u} G X) (ρ : Representation k G V)
    (F : X.Sheaf (ModuleCat.{u} k)) (f : P.associatedPresheaf ρ ⟶ F.obj) :
    ∃ g : P.associatedSheaf ρ ⟶ F,
      toSheafify (Opens.grothendieckTopology X) (P.associatedPresheaf ρ) ≫ g.hom = f :=
  ⟨ObjectProperty.homMk (sheafifyLift _ f F.property), toSheafify_sheafifyLift _ f F.property⟩

/-- The presheaf of equivariant sections is a sheaf: compatible sections over `Uᵢ` glue uniquely
to a section over `⋃ Uᵢ` (local constancy and equivariance are local on the base, since
`π(p·g) = π(p)`). Catches a presheaf whose sections are cut out by a non-local condition. -/
theorem associatedPresheaf_isSheaf (P : PrincipalBundle.{u} G X) (ρ : Representation k G V) :
    (P.associatedPresheaf ρ).IsSheaf := by
  have hproj : Continuous P.proj := continuous_iff_continuousAt.2 fun p => by
    obtain ⟨e, he, -⟩ := P.exists_trivialization (P.proj p)
    exact e.continuousAt_proj (e.mem_source.2 he)
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι U sf hsf
  have hc : ∀ i j (q : P.E) (hi : P.proj q ∈ U i) (hj : P.proj q ∈ U j),
      (sf i).1 ⟨q, hi⟩ = (sf j).1 ⟨q, hj⟩ := fun i j q hi hj =>
    congrArg (fun s : P.equivariantSections ρ (U i ⊓ U j) => s.1 ⟨q, hi, hj⟩) (hsf i j)
  let idx : {p : P.E // P.proj p ∈ iSup U} → ι := fun p => (Opens.mem_iSup.mp p.2).choose
  have hidx : ∀ p, P.proj p.1 ∈ U (idx p) := fun p => (Opens.mem_iSup.mp p.2).choose_spec
  let f : {p : P.E // P.proj p ∈ iSup U} → V := fun p => (sf (idx p)).1 ⟨p.1, hidx p⟩
  have key : ∀ i p (h : P.proj p.1 ∈ U i), f p = (sf i).1 ⟨p.1, h⟩ := fun i p h =>
    hc _ _ _ _ _
  have hloc : IsLocallyConstant f := by
    rw [IsLocallyConstant.iff_exists_open]
    intro x
    obtain ⟨W', hW', hxW', hW'c⟩ :=
      (IsLocallyConstant.iff_exists_open _).1 (sf (idx x)).2.1 ⟨x.1, hidx x⟩
    obtain ⟨A, hA, rfl⟩ := isOpen_induced_iff.mp hW'
    refine ⟨Subtype.val ⁻¹' (A ∩ P.proj ⁻¹' U (idx x)),
      (hA.inter ((U (idx x)).isOpen.preimage hproj)).preimage continuous_subtype_val,
      ⟨hxW', hidx x⟩, fun y hy => ?_⟩
    rw [key (idx x) y hy.2]
    exact hW'c ⟨y.1, hy.2⟩ hy.1
  have heq : ∀ (g : G) (p : P.E) (hp : P.proj p ∈ iSup U),
      f ⟨MulOpposite.op g • p, by rw [P.proj_smul]; exact hp⟩ = ρ g⁻¹ (f ⟨p, hp⟩) := by
    intro g p hp
    rw [key (idx ⟨p, hp⟩) _ (by rw [P.proj_smul]; exact hidx ⟨p, hp⟩)]
    exact (sf (idx ⟨p, hp⟩)).2.2 g p (hidx ⟨p, hp⟩)
  refine ⟨(⟨f, hloc, heq⟩ : P.equivariantSections ρ (iSup U)), fun i => ?_, fun t ht => ?_⟩
  · exact Subtype.ext (funext fun q => key i ⟨q.1, _⟩ q.2)
  · refine Subtype.ext (funext fun q => ?_)
    exact (congrArg (fun s : P.equivariantSections ρ (U (idx q)) => s.1 ⟨q.1, hidx q⟩)
      (ht (idx q)) :)

/-- The sections of `L_ρ` over `U` are the equivariant sections over `U`: `toSheafify` is an
isomorphism, since `associatedPresheaf P ρ` is a sheaf. Catches a sheaf built from another
presheaf (for instance that of the trivial representation). -/
theorem associatedSheaf_obj_iso (P : PrincipalBundle.{u} G X) (ρ : Representation k G V)
    (U : Opens X) :
    Nonempty ((P.associatedSheaf ρ).obj.obj (Opposite.op U) ≅
      ModuleCat.of k (P.equivariantSections ρ U)) := by
  have := isIso_toSheafify _ (associatedPresheaf_isSheaf P ρ)
  exact ⟨(asIso ((toSheafify (Opens.grothendieckTopology X) (P.associatedPresheaf ρ)).app
    (Opposite.op U))).symm⟩

end PrincipalBundle.Sanity

namespace PrincipalBundle.Sanity

open CategoryTheory TopologicalSpace

variable {G : Type*} [Group G] [TopologicalSpace G] {X : TopCat.{u}} {V : Type u}

/-- Every point of the base has a point of `P` over it. -/
theorem borel_exists_proj_eq (P : PrincipalBundle.{u} G X) (b : X) : ∃ p : P.E, P.proj p = b := by
  obtain ⟨e, hb, -⟩ := P.exists_trivialization b
  exact ⟨e.toOpenPartialHomeomorph.symm (b, 1), e.proj_symm_apply' hb⟩

/-- Two points of `P` in the same fibre differ by the action of `G`. -/
theorem borel_exists_smul_eq (P : PrincipalBundle.{u} G X) {p q : P.E}
    (h : P.proj q = P.proj p) : ∃ g : G, q = MulOpposite.op g • p := by
  obtain ⟨e, hb, he⟩ := P.exists_trivialization (P.proj p)
  have hp : p ∈ e.source := e.mem_source.2 hb
  have hq : q ∈ e.source := e.mem_source.2 (h ▸ hb)
  have hgp : MulOpposite.op ((e p).2⁻¹ * (e q).2) • p ∈ e.source :=
    e.mem_source.2 (by rw [P.proj_smul]; exact hb)
  refine ⟨(e p).2⁻¹ * (e q).2, e.injOn hq hgp ?_⟩
  calc e q = (P.proj q, (e q).2) := (e.mk_proj_snd hq).symm
    _ = (P.proj (MulOpposite.op ((e p).2⁻¹ * (e q).2) • p),
        (e (MulOpposite.op ((e p).2⁻¹ * (e q).2) • p)).2) := by
      rw [he p hp, P.proj_smul, h, mul_inv_cancel_left]
    _ = e (MulOpposite.op ((e p).2⁻¹ * (e q).2) • p) := e.mk_proj_snd hgp

/-- The action of `G` on `P` is free. -/
theorem borel_eq_one_of_smul_eq (P : PrincipalBundle.{u} G X) {p : P.E} {g : G}
    (h : MulOpposite.op g • p = p) : g = 1 := by
  obtain ⟨e, hb, he⟩ := P.exists_trivialization (P.proj p)
  have h' := he p (e.mem_source.2 hb) g
  rw [h] at h'
  exact mul_left_cancel (h'.symm.trans (mul_one _).symm)

/-- The relation defining `P ×_G F` is an equivalence relation. -/
theorem borel_equivalence (P : PrincipalBundle.{u} G X) (F : Type*) [MulAction G F] :
    Equivalence (P.AssociatedRel F) where
  refl x := ⟨1, by rw [MulOpposite.op_one, one_smul, inv_one, one_smul]⟩
  symm := by
    rintro ⟨a, f⟩ _ ⟨g, rfl⟩
    refine ⟨g⁻¹, ?_⟩
    rw [smul_smul, ← MulOpposite.op_mul, mul_inv_cancel, MulOpposite.op_one, one_smul, inv_inv,
      smul_inv_smul]
  trans := by
    rintro ⟨a, f⟩ _ _ ⟨g, rfl⟩ ⟨h, rfl⟩
    refine ⟨g * h, ?_⟩
    rw [smul_smul, smul_smul, ← MulOpposite.op_mul, _root_.mul_inv_rev]

/-- `[p·g, g⁻¹ v] = [p, v]`. -/
theorem borel_mk_smul (P : PrincipalBundle.{u} G X) [MulAction G V] (p : P.E) (v : V) (g : G) :
    Associated.mk P (MulOpposite.op g • p, g⁻¹ • v) = Associated.mk P (p, v) :=
  (Quot.sound ⟨g, rfl⟩).symm

/-- `[p, v] = [p, w]` only if `v = w`. -/
theorem borel_mk_inj (P : PrincipalBundle.{u} G X) [MulAction G V] {p : P.E} {v w : V}
    (h : Associated.mk P (p, v) = Associated.mk P (p, w)) : v = w := by
  obtain ⟨g, hg⟩ := (borel_equivalence P V).eqvGen_iff.1 (Quot.eqvGen_exact h)
  have h1 : MulOpposite.op g • p = p := (congrArg Prod.fst hg).symm
  have h2 : w = g⁻¹ • v := congrArg Prod.snd hg
  rw [borel_eq_one_of_smul_eq P h1, inv_one, one_smul] at h2
  exact h2.symm

/-- For `V` discrete, `(p, v) ↦ [p, v]` is an open map. -/
theorem borel_isOpenMap_mk [DiscreteTopology G] (P : PrincipalBundle.{u} G X)
    [TopologicalSpace V] [DiscreteTopology V] [MulAction G V] :
    IsOpenMap (Associated.mk P : P.E × V → P.Associated V) := by
  intro W hW
  have hpre : Associated.mk P ⁻¹' (Associated.mk P '' W) =
      ⋃ g : G, (fun y : P.E × V => (MulOpposite.op g • y.1, g⁻¹ • y.2)) ⁻¹' W := by
    ext y
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨x, hx, hxy⟩
      obtain ⟨g, hg⟩ := (borel_equivalence P V).symm
        ((borel_equivalence P V).eqvGen_iff.1 (Quot.eqvGen_exact hxy))
      exact ⟨g, hg ▸ hx⟩
    · rintro ⟨g, hg⟩
      exact ⟨_, hg, borel_mk_smul P y.1 y.2 g⟩
  have hO : IsOpen (Associated.mk P ⁻¹' (Associated.mk P '' W)) := by
    rw [hpre]
    exact isOpen_iUnion fun g => hW.preimage
      (((continuous_const_smul _).comp continuous_fst).prodMk
        (continuous_of_discreteTopology.comp continuous_snd))
  exact isQuotientMap_quot_mk.isOpen_preimage.1 hO

/-- The projection of `P` is continuous. -/
theorem borel_continuous_proj (P : PrincipalBundle.{u} G X) : Continuous P.proj :=
  continuous_iff_continuousAt.2 fun p => by
    obtain ⟨e, he, -⟩ := P.exists_trivialization (P.proj p)
    exact e.continuousAt_proj (e.mem_source.2 he)

/-- Agreement with the Borel construction: for `V` discrete with `G` acting through `ρ`, the
equivariant sections over `U` correspond bijectively to the continuous sections over `U` of
`Associated.proj : P ×_G V → X`, `s ↔ τ` with `τ (π p) = [p, s p]`. Catches a section space
cut out by another equivariance convention, or without local constancy. -/
theorem equivariantSections_bijective_borel {k : Type u} [Field k] [DiscreteTopology G]
    [AddCommGroup V] [Module k V] [TopologicalSpace V] [DiscreteTopology V] [MulAction G V]
    (P : PrincipalBundle.{u} G X) (ρ : Representation k G V)
    (hρ : ∀ (g : G) (v : V), g • v = ρ g v) (U : Opens X) :
    (∀ s : P.equivariantSections ρ U,
      ∃! τ : {τ : U → P.Associated V // Continuous τ ∧ ∀ u : U, Associated.proj (τ u) = u},
        ∀ (p : P.E) (hp : P.proj p ∈ U),
          τ.1 ⟨P.proj p, hp⟩ = Associated.mk P (p, s.1 ⟨p, hp⟩)) ∧
    (∀ τ : {τ : U → P.Associated V // Continuous τ ∧ ∀ u : U, Associated.proj (τ u) = u},
      ∃! s : P.equivariantSections ρ U,
        ∀ (p : P.E) (hp : P.proj p ∈ U),
          τ.1 ⟨P.proj p, hp⟩ = Associated.mk P (p, s.1 ⟨p, hp⟩)) := by
  have hproj := borel_continuous_proj P
  constructor
  · intro s
    choose pt hpt using fun u : U => borel_exists_proj_eq P u.1
    have hptU : ∀ u : U, P.proj (pt u) ∈ U := fun u => (hpt u).symm ▸ u.2
    let τ : U → P.Associated V := fun u => Associated.mk P (pt u, s.1 ⟨pt u, hptU u⟩)
    have key : ∀ (p : P.E) (hp : P.proj p ∈ U),
        τ ⟨P.proj p, hp⟩ = Associated.mk P (p, s.1 ⟨p, hp⟩) := by
      intro p hp
      obtain ⟨g, hg⟩ := borel_exists_smul_eq P (p := p) (q := pt ⟨P.proj p, hp⟩) (hpt _)
      have hs : s.1 ⟨pt ⟨P.proj p, hp⟩, hptU _⟩ = ρ g⁻¹ (s.1 ⟨p, hp⟩) := by
        rw [← s.2.2 g p hp]
        exact congrArg s.1 (Subtype.ext hg)
      show Associated.mk P (pt _, s.1 ⟨pt _, hptU _⟩) = _
      rw [hs, ← hρ, hg]
      exact borel_mk_smul P p _ g
    have hτc : Continuous τ := by
      have hsc : Continuous s.1 := s.2.1.continuous
      let f : {p : P.E // P.proj p ∈ U} → P.Associated V :=
        fun p => Associated.mk P (p.1, s.1 p)
      have hf : Continuous f := continuous_quot_mk.comp (continuous_subtype_val.prodMk hsc)
      rw [continuous_def]
      intro O hO
      rw [isOpen_iff_mem_nhds]
      intro u hu
      have hmem : (⟨pt u, hptU u⟩ : {p : P.E // P.proj p ∈ U}) ∈ f ⁻¹' O := hu
      obtain ⟨M, hM, hMO⟩ := (mem_nhds_subtype _ _ _).1 ((hO.preimage hf).mem_nhds hmem)
      have hN : M ∩ P.proj ⁻¹' U ∈ nhds (pt u) :=
        Filter.inter_mem hM ((U.isOpen.preimage hproj).mem_nhds (hptU u))
      obtain ⟨e, hb, -⟩ := P.exists_trivialization (P.proj (pt u))
      have himg : P.proj '' (M ∩ P.proj ⁻¹' U) ∈ nhds (u : X) := by
        rw [← hpt u, ← e.map_proj_nhds (e.mem_source.2 hb)]
        exact Filter.image_mem_map hN
      refine Filter.mem_of_superset (continuous_subtype_val.continuousAt.preimage_mem_nhds himg) ?_
      rintro ⟨x, hxU⟩ ⟨p, ⟨hpM, hpU⟩, rfl⟩
      show τ ⟨P.proj p, hxU⟩ ∈ O
      rw [key p hxU]
      exact hMO (show (⟨p, hxU⟩ : {p : P.E // P.proj p ∈ U}).1 ∈ M from hpM)
    refine ⟨⟨τ, hτc, fun u => hpt u⟩, key, ?_⟩
    rintro ⟨τ', hτ'c, hτ'p⟩ hτ'
    refine Subtype.ext (funext fun u => ?_)
    obtain ⟨x, hx⟩ := u
    obtain ⟨p, rfl⟩ := borel_exists_proj_eq P x
    exact (hτ' p hx).trans (key p hx).symm
  · rintro ⟨τ, hτc, hτp⟩
    have hex : ∀ p : {p : P.E // P.proj p ∈ U},
        ∃ v : V, τ ⟨P.proj p.1, p.2⟩ = Associated.mk P (p.1, v) := by
      rintro ⟨p, hp⟩
      obtain ⟨⟨q, w⟩, hqw⟩ := Quot.exists_rep (τ ⟨P.proj p, hp⟩)
      have hq : P.proj q = P.proj p := by
        have h := hτp ⟨P.proj p, hp⟩
        rw [← hqw] at h
        exact h
      obtain ⟨g, rfl⟩ := borel_exists_smul_eq P hq
      refine ⟨g • w, ?_⟩
      rw [← hqw, ← borel_mk_smul P p (g • w) g, inv_smul_smul]
      rfl
    choose sf hsf using hex
    have hsf' : ∀ (p : P.E) (hp : P.proj p ∈ U),
        τ ⟨P.proj p, hp⟩ = Associated.mk P (p, sf ⟨p, hp⟩) := fun p hp => hsf ⟨p, hp⟩
    have hmem : sf ∈ P.equivariantSections ρ U := by
      refine ⟨?_, fun g p hp => ?_⟩
      · rw [IsLocallyConstant.iff_exists_open]
        rintro ⟨p₀, hp₀⟩
        obtain ⟨e, hb, he⟩ := P.exists_trivialization (P.proj p₀)
        let N : Set P.E := (e.source ∩ (fun p => (e p).2) ⁻¹' {(e p₀).2}) ∩ P.proj ⁻¹' U
        have hN : IsOpen N :=
          ((continuous_snd.comp_continuousOn e.toOpenPartialHomeomorph.continuousOn
            ).isOpen_inter_preimage e.open_source (isOpen_discrete _)).inter
            (U.isOpen.preimage hproj)
        let O : Set (P.Associated V) := Associated.mk P '' (N ×ˢ {sf ⟨p₀, hp₀⟩})
        have hO : IsOpen O := borel_isOpenMap_mk P _ (hN.prod (isOpen_discrete _))
        refine ⟨Subtype.val ⁻¹' N ∩
            (fun p : {p : P.E // P.proj p ∈ U} => (⟨P.proj p.1, p.2⟩ : U)) ⁻¹' (τ ⁻¹' O),
          (hN.preimage continuous_subtype_val).inter ((hO.preimage hτc).preimage
            ((hproj.comp continuous_subtype_val).subtype_mk _)),
          ⟨⟨⟨e.mem_source.2 hb, rfl⟩, hp₀⟩, ?_⟩, ?_⟩
        · show τ ⟨P.proj p₀, hp₀⟩ ∈ O
          rw [hsf' p₀ hp₀]
          exact ⟨(p₀, _), ⟨⟨⟨e.mem_source.2 hb, rfl⟩, hp₀⟩, rfl⟩, rfl⟩
        · rintro ⟨p, hp⟩ ⟨⟨⟨hpe, hpc⟩, -⟩, hτO⟩
          obtain ⟨⟨q, w⟩, ⟨⟨⟨-, hqc⟩, -⟩, hw⟩, hqτ⟩ := hτO
          have hq : P.proj q = P.proj p := by
            have h := hτp ⟨P.proj p, hp⟩
            rw [← hqτ] at h
            exact h
          obtain ⟨g, rfl⟩ := borel_exists_smul_eq P hq
          have hqc' : (e (MulOpposite.op g • p)).2 = (e p₀).2 := hqc
          have hpc' : (e p).2 = (e p₀).2 := hpc
          have hg : g = 1 := by
            have h1 := he p hpe g
            rw [hqc', hpc'] at h1
            exact mul_left_cancel (h1.symm.trans (mul_one _).symm)
          subst hg
          have hw' : w = sf ⟨p₀, hp₀⟩ := hw
          subst hw'
          rw [MulOpposite.op_one, one_smul] at hqτ
          exact borel_mk_inj P ((hsf' p hp).symm.trans hqτ.symm)
      · have hq' : P.proj (MulOpposite.op g • p) ∈ U := by rw [P.proj_smul]; exact hp
        have h3 : τ ⟨P.proj (MulOpposite.op g • p), hq'⟩ = τ ⟨P.proj p, hp⟩ :=
          congrArg τ (Subtype.ext (P.proj_smul _ _))
        rw [← hρ]
        exact borel_mk_inj P ((hsf' _ hq').symm.trans
          (h3.trans ((hsf' p hp).trans (borel_mk_smul P p _ g).symm)))
    refine ⟨⟨sf, hmem⟩, hsf', ?_⟩
    rintro ⟨s', hs'⟩ hs'p
    refine Subtype.ext (funext fun q => ?_)
    obtain ⟨p, hp⟩ := q
    exact borel_mk_inj P ((hs'p p hp).symm.trans (hsf' p hp))

/-- The presheaf of sections of `L_ρ` for `ρ(n) = 2ⁿ` on the trivial `ℤ`-bundle over a point has,
over the whole space, the section `⟨b, n⟩ ↦ 2⁻ⁿ`, which is not zero. Catches a presheaf of
sections that is zero (or junk) inside the domain. -/
theorem associatedPresheaf_top_twoPow :
    ∃ s : (trivialZ.associatedPresheaf twoPow).obj (Opposite.op ⊤),
      ∀ p : {p : trivialZ.E // trivialZ.proj p ∈ (⊤ : Opens pt)},
        (show trivialZ.equivariantSections twoPow ⊤ from s).1 p =
          (2 : ℚ) ^ (-(p.1.2 : Multiplicative ℤ).toAdd) := by
  have hd : DiscreteTopology {p : trivialZ.E // trivialZ.proj p ∈ (⊤ : Opens pt)} := by
    have : DiscreteTopology trivialZ.E :=
      (Bundle.Trivial.homeomorphProd pt (Multiplicative ℤ)).isEmbedding.discreteTopology
    infer_instance
  refine ⟨⟨fun p => (2 : ℚ) ^ (-(p.1.2 : Multiplicative ℤ).toAdd),
    IsLocallyConstant.of_discrete _, fun g p hp => ?_⟩, fun p => rfl⟩
  change (2 : ℚ) ^ (-((p.2 : Multiplicative ℤ) * g).toAdd) =
    ((2 : ℚ) ^ (g⁻¹).toAdd) • (2 : ℚ) ^ (-(p.2 : Multiplicative ℤ).toAdd)
  rw [toAdd_mul, toAdd_inv, smul_eq_mul, ← zpow_add₀ (two_ne_zero' ℚ)]
  ring_nf

end PrincipalBundle.Sanity

namespace VolumeForm.Sanity

/-- The standard volume form on `ℚ²`: the determinant of the two vectors (Fock–Goncharov, §9,
`∆_ω(v₁, v₂) = ⟨v₁ ∧ v₂, ω⟩` for `ω` the standard generator of `det (ℚ²)*`), the volume form of
every `SL₂`-local system's fibre. Every parameter is concrete (`K = ℚ`, `V = ℚ²`, `n = 2`). -/
def stdTwoRat : VolumeForm ℚ (Fin 2 → ℚ) 2 := std ℚ 2

/-- `∆(e₀, e₁) = 1` for the standard volume form on `ℚ²`. Catches a zero form. -/
theorem stdTwoRat_det_std : stdTwoRat.det ![![1, 0], ![0, 1]] = 1 := by
  show (std ℚ 2).det ![![1, 0], ![0, 1]] = 1
  rw [det_std_two]
  norm_num

/-- `∆(e₁, e₀) = -1`: the model is alternating, not symmetric. -/
theorem stdTwoRat_det_swap : stdTwoRat.det ![![0, 1], ![1, 0]] = -1 := by
  show (std ℚ 2).det ![![0, 1], ![1, 0]] = -1
  rw [det_std_two]
  norm_num

/-- `∆(e₀, e₀) = 0`: a repeated vector has determinant `0`. -/
theorem stdTwoRat_det_repeat : stdTwoRat.det ![![1, 0], ![1, 0]] = 0 := by
  show (std ℚ 2).det ![![1, 0], ![1, 0]] = 0
  rw [det_std_two]
  norm_num

/-- The model takes the value `1` on the standard basis of `ℚ²` (`det_basis_ne_zero`
specialised). -/
theorem stdTwoRat_det_basisFun : stdTwoRat.det (Pi.basisFun ℚ (Fin 2)) = 1 := by
  simp only [stdTwoRat, VolumeForm.det, std, Basis.det_self]

end VolumeForm.Sanity

namespace Projectivization.Sanity

/-- The flag `([e₀], [x₁])` of `P¹(ℚ)`: the point `∞ = [1 : 0]` with the hyperplane (point) `x₁ = 0`
through it, a pair `(v, f)` with `⟨f, v⟩ = 0` as in Fock–Goncharov §9 (p. 135). Every parameter
is concrete (`K = ℚ`, `V = ℚ²`). -/
def flagE0 : PointHyperplaneFlag ℚ (Fin 2 → ℚ) :=
  flagOf ![1, 0] (LinearMap.proj 1) vec_one_zero_ne
    (fun h => by simpa using LinearMap.congr_fun h ![0, 1]) (by simp)

/-- The flag `([e₁], [x₀])` of `P¹(ℚ)`: the point `0 = [0 : 1]` with the hyperplane `x₀ = 0`. -/
def flagE1 : PointHyperplaneFlag ℚ (Fin 2 → ℚ) :=
  flagOf ![0, 1] (LinearMap.proj 0) (vec_ne_zero_one 0)
    (fun h => by simpa using LinearMap.congr_fun h ![1, 0]) (by simp)

/-- The point of `flagE0` is `∞`, that of `flagE1` is `0`. -/
theorem flagE0_point : flagE0.point = infty ℚ := rfl

theorem flagE1_point : flagE1.point = affinePt 0 := rfl

/-- The two flags have distinct points, so the carrier `P¹(ℚ)` admits two distinct flags.
Catches a carrier with a single point. -/
theorem flagE0_point_ne_flagE1_point : flagE0.point ≠ flagE1.point := by
  change mk ℚ ![(1 : ℚ), 0] vec_one_zero_ne ≠ mk ℚ ![0, 1] (vec_ne_zero_one 0)
  rw [Ne, mk_eq_mk_iff']
  rintro ⟨a, ha⟩
  have h := congrFun ha 0
  simp at h

/-- The two flags have distinct hyperplanes. Catches a carrier with a single hyperplane. -/
theorem flagE0_hyperplane_ne_flagE1_hyperplane : flagE0.hyperplane ≠ flagE1.hyperplane := by
  change mk ℚ (LinearMap.proj 1 : Dual ℚ (Fin 2 → ℚ)) _ ≠ mk ℚ (LinearMap.proj 0) _
  rw [Ne, mk_eq_mk_iff']
  rintro ⟨a, ha⟩
  have h := LinearMap.congr_fun ha ![0, 1]
  simp at h

/-- The source's own object: a flag in `P²(ℚ)`, `([e₁], [x₂ − x₃])` (the helper `flag₁` at
`K = ℚ`). Together with `flagP2₂`, `flagP2₃` a generic triple with triple ratio `2`. -/
def flagP2₁ : PointHyperplaneFlag ℚ (Fin 3 → ℚ) := flag₁ ℚ

/-- The flag `([e₂], [x₁ − x₃])` of `P²(ℚ)`. -/
def flagP2₂ : PointHyperplaneFlag ℚ (Fin 3 → ℚ) := flag₂ ℚ

/-- The flag `([e₃], [2 x₁ + x₂])` of `P²(ℚ)`. -/
def flagP2₃ : PointHyperplaneFlag ℚ (Fin 3 → ℚ) := flag₃ 2

/-- `r₃⁺(flagP2₁, flagP2₂, flagP2₃) = 2`, so the triple is generic (nonzero denominator)
and the triple ratio is a nonzero coordinate on it, as in Fock–Goncharov (9.8). -/
theorem tripleRatio_flagP2 : tripleRatio flagP2₁ flagP2₂ flagP2₃ = 2 := tripleRatio_flags 2

theorem tripleRatio_flagP2_ne_zero : tripleRatio flagP2₁ flagP2₂ flagP2₃ ≠ 0 := by
  rw [tripleRatio_flagP2]
  norm_num

end Projectivization.Sanity

