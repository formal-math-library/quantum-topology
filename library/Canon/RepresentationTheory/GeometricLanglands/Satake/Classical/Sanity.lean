import Canon.AlgebraicGeometry.Group.Reductive.Pinning.GL2
import Canon.RepresentationTheory.GeometricLanglands.Satake.Classical
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.MetricSpace.Ultra.Basic

noncomputable section

open Matrix
open scoped MatrixGroups TensorProduct

namespace SatakeClassicalSanity

section Lattice

variable (R : Type) [CommRing R] (n : ℕ)

/-- The inclusion `R[[t]]^n → R((t))^n`. -/
def stdMap : (Fin n → PowerSeries R) →ₗ[PowerSeries R] (Fin n → LaurentSeries R) :=
  LinearMap.pi fun i => Algebra.linearMap (PowerSeries R) (LaurentSeries R) ∘ₗ LinearMap.proj i

theorem stdMap_injective : Function.Injective (stdMap R n) := fun v w h =>
  funext fun i => HahnSeries.ofPowerSeries_injective
    (congr_fun h i : HahnSeries.ofPowerSeries ℤ R (v i) = HahnSeries.ofPowerSeries ℤ R (w i))

/-- The standard lattice `R[[t]]^n` is an `R`-family of lattices (for `R = k`, `Λ₀`).
Catches a span condition taken over `R[[t]]` (`Λ = R((t))^n`), which `R[[t]]^n` fails.
Catalogue: rt-def-family-lattices. -/
theorem standard_latticeFamily :
    ∃ L : LaurentSeries.LatticeFamily R n, L.carrier = LinearMap.range (stdMap R n) := by
  let e := LinearEquiv.ofInjective (stdMap R n) (stdMap_injective R n)
  refine ⟨⟨LinearMap.range (stdMap R n), ⟨Module.Finite.iff_fg.mp (Module.Finite.equiv e), ?_⟩,
    Module.Projective.of_equiv' e⟩, rfl⟩
  refine eq_top_iff.mpr fun v _ => ?_
  rw [pi_eq_sum_univ v]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span
    (LinearMap.mem_range.mpr ⟨fun j => if i = j then 1 else 0, ?_⟩))
  funext j
  by_cases h : i = j <;> simp [stdMap, h]

/-- Test instance: the standard lattice `ℚ[[t]]^2 ⊆ ℚ((t))^2`.
Catches a structure with no inhabitant in rank two over a field.
Catalogue: rt-def-family-lattices. -/
theorem latticeFamily_rat_two : Nonempty (LaurentSeries.LatticeFamily ℚ 2) :=
  let ⟨L, _⟩ := standard_latticeFamily ℚ 2
  ⟨L⟩

/-- Non-instance: the zero submodule of `R((t))^1` is not a family of lattices (`R ≠ 0`).
Catches a dropped or vacuous condition `Λ ⊗ R((t)) = R((t))^n`.
Catalogue: rt-def-family-lattices. -/
theorem bot_not_latticeFamily [Nontrivial R] :
    ¬ ∃ L : LaurentSeries.LatticeFamily R 1, L.carrier = ⊥ := by
  rintro ⟨L, hL⟩
  have h : (1 : Fin 1 → LaurentSeries R) ∈ (⊤ : Submodule (LaurentSeries R) _) :=
    Submodule.mem_top
  rw [← L.isLattice.span_eq_top, hL, Submodule.bot_coe, Submodule.span_zero_singleton,
    Submodule.mem_bot] at h
  exact one_ne_zero h

end Lattice

section GmExtension

variable {R : Type} [CommRing R]

/-- `diag(t, 1) ∈ GL₂(R)`. -/
def diagT (t : Rˣ) : GL (Fin 2) R :=
  ⟨!![(t : R), 0; 0, 1], !![((t⁻¹ : Rˣ) : R), 0; 0, 1], by simp [one_fin_two],
    by simp [one_fin_two]⟩

/-- `t ↦ diag(t, 1)`. -/
def diagHom : Rˣ →* GL (Fin 2) R where
  toFun := diagT
  map_one' := GeneralLinearGroup.ext fun i j => by
    fin_cases i <;> fin_cases j <;> simp [diagT]
  map_mul' s t := GeneralLinearGroup.ext fun i j => by
    fin_cases i <;> fin_cases j <;> simp [diagT, Matrix.mul_apply, Fin.sum_univ_two]

theorem det_diagHom (t : Rˣ) : GeneralLinearGroup.det (diagHom t) = t :=
  Units.ext (by simp [diagHom, diagT, GeneralLinearGroup.det, det_fin_two_of])

/-- `2ρ(s) = diag(s, s⁻¹) ∈ SL₂(R)`. -/
def twoRhoSL2 : Rˣ →* SL(2, R) where
  toFun s := ⟨!![(s : R), 0; 0, ((s⁻¹ : Rˣ) : R)], by simp [det_fin_two_of]⟩
  map_one' := SpecialLinearGroup.ext _ _ fun i j => by
    fin_cases i <;> fin_cases j <;> simp
  map_mul' s t := Subtype.ext (show !![((s * t : Rˣ) : R), 0; 0, (((s * t)⁻¹ : Rˣ) : R)] =
      !![(s : R), 0; 0, ((s⁻¹ : Rˣ) : R)] * !![(t : R), 0; 0, ((t⁻¹ : Rˣ) : R)] by
    rw [mul_fin_two]; simp [mul_comm])

theorem coe_diagHom (t : Rˣ) : (diagHom t : Matrix (Fin 2) (Fin 2) R) = !![(t : R), 0; 0, 1] :=
  rfl

theorem coe_twoRhoSL2 (s : Rˣ) :
    (twoRhoSL2 s : Matrix (Fin 2) (Fin 2) R) = !![(s : R), 0; 0, ((s⁻¹ : Rˣ) : R)] := rfl

/-- `D g D⁻¹` for `g ∈ SL₂(R)`, `D ∈ GL₂(R)`. -/
def conjSLAux (D : GL (Fin 2) R) (g : SL(2, R)) : SL(2, R) :=
  ⟨((D * SpecialLinearGroup.toGL g * D⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R),
    congrArg Units.val (show GeneralLinearGroup.det (D * SpecialLinearGroup.toGL g * D⁻¹) = 1 by
      rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm, SpecialLinearGroup.coeToGL_det])⟩

theorem toGL_conjSLAux (D : GL (Fin 2) R) (g : SL(2, R)) :
    SpecialLinearGroup.toGL (conjSLAux D g) = D * SpecialLinearGroup.toGL g * D⁻¹ :=
  Units.ext rfl

/-- Conjugation of `SL₂(R)` by `D ∈ GL₂(R)`. -/
def conjSL (D : GL (Fin 2) R) : MulAut SL(2, R) where
  toFun := conjSLAux D
  invFun := conjSLAux D⁻¹
  left_inv g := SpecialLinearGroup.toGL_injective (by simp only [toGL_conjSLAux]; group)
  right_inv g := SpecialLinearGroup.toGL_injective (by simp only [toGL_conjSLAux]; group)
  map_mul' g h := SpecialLinearGroup.toGL_injective (by
    simp only [map_mul, toGL_conjSLAux]; group)

/-- `t ↦ Ad(diag(t, 1))`, the `ρ_ad`-action on `SL₂`. -/
def adDiag : Rˣ →* MulAut SL(2, R) where
  toFun t := conjSL (diagHom t)
  map_one' := MulEquiv.ext fun g => SpecialLinearGroup.toGL_injective (by
    change SpecialLinearGroup.toGL (conjSLAux (diagHom 1) g) = SpecialLinearGroup.toGL g
    rw [toGL_conjSLAux, map_one]; group)
  map_mul' s t := MulEquiv.ext fun g => SpecialLinearGroup.toGL_injective (by
    change SpecialLinearGroup.toGL (conjSLAux (diagHom (s * t)) g) =
      SpecialLinearGroup.toGL (conjSLAux (diagHom s) (conjSLAux (diagHom t) g))
    simp only [toGL_conjSLAux, map_mul]; group)

/-- `Ad(diag(s², 1)) = Ad(diag(s, s⁻¹))` on `SL₂`. -/
theorem adDiag_sq (s : Rˣ) : adDiag (s ^ 2) = MulAut.conj (twoRhoSL2 s) :=
  MulEquiv.ext fun g => SpecialLinearGroup.toGL_injective (by
    change SpecialLinearGroup.toGL (conjSLAux (diagHom (s ^ 2)) g) =
      SpecialLinearGroup.toGL (twoRhoSL2 s * g * (twoRhoSL2 s)⁻¹)
    rw [toGL_conjSLAux, ← map_inv diagHom, ← map_inv twoRhoSL2, map_mul, map_mul]
    have hs : (s : R) * ((s⁻¹ : Rˣ) : R) = 1 := Units.mul_inv s
    refine GeneralLinearGroup.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;>
      simp only [Units.val_mul, SpecialLinearGroup.coe_GL_coe_matrix, coe_diagHom, coe_twoRhoSL2,
        Matrix.mul_apply, Fin.sum_univ_two] <;>
      simp [Units.val_pow_eq_pow_val] <;>
      first
        | ring1
        | linear_combination
            ((g : Matrix (Fin 2) (Fin 2) R) 0 0 * (s : R) * ((s⁻¹ : Rˣ) : R)) * hs
        | linear_combination (-(g : Matrix (Fin 2) (Fin 2) R) 1 1) * hs)

/-- Test, on `R`-points (the source states this for the group scheme `SL₂`, whose coordinate
Hopf algebra is in neither Mathlib nor Canon): `SL₂(R) ⋊ Rˣ ≅ GL₂(R)`, `(g, t) ↦ g · diag(t, 1)`,
for `t` acting by `Ad(diag(t, 1))`, the action satisfying `ρ_ad(s²) = Ad(2ρ(s))` (`adDiag_sq`).
Catalogue: rt-con-group-t-gm. -/
theorem sl2_extension_gl2 : Nonempty (SL(2, R) ⋊[adDiag] Rˣ ≃* GL (Fin 2) R) := by
  refine ⟨MulEquiv.ofBijective (SemidirectProduct.lift (φ := adDiag)
    SpecialLinearGroup.toGL diagHom fun t => MonoidHom.ext fun g => toGL_conjSLAux (diagHom t) g)
    ⟨?_, fun A => ?_⟩⟩
  · refine (injective_iff_map_eq_one _).mpr fun x hx => ?_
    replace hx : SpecialLinearGroup.toGL x.left * diagHom x.right = 1 := hx
    have hdet := congrArg GeneralLinearGroup.det hx
    rw [map_mul, SpecialLinearGroup.coeToGL_det, one_mul, map_one, det_diagHom] at hdet
    rw [hdet, map_one, mul_one] at hx
    exact SemidirectProduct.ext (SpecialLinearGroup.toGL_injective (hx.trans (map_one _).symm))
      hdet
  · let t := GeneralLinearGroup.det A
    have hg : GeneralLinearGroup.det (A * (diagHom t)⁻¹) = 1 := by
      rw [map_mul, map_inv, mul_inv_eq_one, det_diagHom]
    let g : SL(2, R) := ⟨((A * (diagHom t)⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R),
      by exact congrArg Units.val hg⟩
    have hg' : SpecialLinearGroup.toGL g = A * (diagHom t)⁻¹ := Units.ext rfl
    refine ⟨⟨g, t⟩, ?_⟩
    change SpecialLinearGroup.toGL g * diagHom t = A
    rw [hg', inv_mul_cancel_right]

end GmExtension

section GL2Action

open ReductivePinningSanity.GL2 HopfAlgebra LaurentPolynomial

variable (k : Type) [CommRing k]

/-- `k[GL₂] → k[T, T⁻¹]`, `x ↦ diag(T, T⁻¹)`. -/
def twoRhoAlgHom : GL2 k →ₐ[k] LaurentPolynomial k :=
  liftGL2 ![![T 1, 0], ![0, T (-1)]] (by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, mul_zero, sub_zero]
    exact (isUnit_T 1).mul (isUnit_T (-1)))

theorem twoRhoAlgHom_x (i j : Fin 2) :
    twoRhoAlgHom k (x i j) = ![![T 1, 0], ![0, T (-1)]] i j :=
  liftGL2_x _ _ i j

/-- `2ρ = α^∨ : 𝔾_m → GL₂`, `s ↦ diag(s, s⁻¹)`, as a bialgebra map. -/
def twoRhoGL2 : GL2 k →ₐc[k] LaurentPolynomial k :=
  BialgHom.ofAlgHom (twoRhoAlgHom k)
    (algHom_ext fun i j => by
      rw [AlgHom.comp_apply, twoRhoAlgHom_x, counit_x]
      fin_cases i <;> fin_cases j <;> simp [Bialgebra.counitAlgHom_apply])
    (algHom_ext fun i j => by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, twoRhoAlgHom_x, comul_x]
      fin_cases i <;> fin_cases j <;>
        simp [Fin.sum_univ_two, twoRhoAlgHom_x, Bialgebra.comulAlgHom_apply])

variable {k} {R : Type} [CommRing R] [Algebra k R]

/-- The point of `GL₂(R)` with matrix `v`. -/
def matPoint (v : Fin 2 → Fin 2 → R) (hv : IsUnit (v 0 0 * v 1 1 - v 0 1 * v 1 0)) :
    Points k (GL2 k) R :=
  Points.ofAlgHom k (GL2 k) (liftGL2 v hv)

theorem matPoint_val (v : Fin 2 → Fin 2 → R) (hv : IsUnit (v 0 0 * v 1 1 - v 0 1 * v 1 0))
    (i j : Fin 2) : (matPoint (k := k) v hv).val.ofConv (x i j) = v i j :=
  liftGL2_x v hv i j

/-- `diag(t, 1) ∈ GL₂(R)`. -/
def diagPoint (t : Rˣ) : Points k (GL2 k) R :=
  matPoint ![![(t : R), 0], ![0, 1]] (by simp)

/-- The scalar `s ∈ GL₂(R)`. -/
def scalarPoint (s : Rˣ) : Points k (GL2 k) R :=
  matPoint ![![(s : R), 0], ![0, (s : R)]] (by simpa using (s * s).isUnit)

/-- The unipotent `[[1, 1], [0, 1]] ∈ GL₂(R)`. -/
def uPoint : Points k (GL2 k) R :=
  matPoint ![![1, 1], ![0, 1]] (by simp)

theorem ofCocharacter_val (s : Rˣ) (i j : Fin 2) :
    (Points.ofCocharacter (twoRhoGL2 k) s).val.ofConv (x i j) =
      ![![(s : R), 0], ![0, ((s⁻¹ : Rˣ) : R)]] i j := by
  change eval₂ (algebraMap k R) s (twoRhoAlgHom k (x i j)) = _
  rw [twoRhoAlgHom_x]
  fin_cases i <;> fin_cases j <;> simp [eval₂_T]

theorem pointsMap_val {R' : Type} [CommRing R'] [Algebra k R'] (φ : R →ₐ[k] R')
    (p : Points k (GL2 k) R) (h : GL2 k) :
    (pointsMap k (GL2 k) φ p).val.ofConv h = φ (p.val.ofConv h) := rfl

/-- `t ↦ diag(t, 1)`. -/
def diagPointHom : Rˣ →* Points k (GL2 k) R :=
  MonoidHom.mk' diagPoint fun s t => point_ext fun i j => by
    rw [mul_val]
    simp only [diagPoint, matPoint_val, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp

theorem scalarPoint_comm (s : Rˣ) (p : Points k (GL2 k) R) :
    scalarPoint s * p = p * scalarPoint s := point_ext fun i j => by
  rw [mul_val, mul_val]
  simp only [scalarPoint, matPoint_val, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [mul_comm]

theorem diagPoint_sq (s : Rˣ) :
    diagPoint (s ^ 2) = scalarPoint s * Points.ofCocharacter (twoRhoGL2 k) s :=
  point_ext fun i j => by
    rw [mul_val]
    simp only [diagPoint, scalarPoint, matPoint_val, ofCocharacter_val, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [sq]

variable (k) in
/-- The `ρ_ad`-action `t ↦ Ad(diag(t, 1))` on `GL₂`, natural in `R`. -/
def rhoAdGL2 : RhoAdAction k (GL2 k) (twoRhoGL2 k) where
  toAut := fun R _ _ => MulAut.conj.comp diagPointHom
  sq_eq_conj := fun R _ _ s => by
    have hz : MulAut.conj (scalarPoint (k := k) s) = 1 := MulEquiv.ext fun p => by
      rw [MulAut.conj_apply, scalarPoint_comm, mul_inv_cancel_right, MulAut.one_apply]
    rw [MonoidHom.comp_apply, show diagPointHom (s ^ 2) = diagPoint (k := k) (s ^ 2) from rfl,
      diagPoint_sq, map_mul, hz, one_mul]
  natural := fun φ t g => by
    have hd : pointsMap k (GL2 k) φ (diagPointHom t) = diagPointHom (Units.map (φ : _ →* _) t) :=
      point_ext fun i j => by
        rw [pointsMap_val]
        simp only [diagPointHom, MonoidHom.mk'_apply, diagPoint, matPoint_val]
        fin_cases i <;> fin_cases j <;> simp
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, MulAut.conj_apply, MulAut.conj_apply,
      map_mul, map_mul, map_inv, hd]

/-- `Ad(2ρ(s))` moves `[[1, 1], [0, 1]]` when `s ≠ s⁻¹`. -/
theorem conj_ofCocharacter_uPoint (s : Rˣ) (hs : (s : R) ≠ ((s⁻¹ : Rˣ) : R)) :
    MulAut.conj (Points.ofCocharacter (twoRhoGL2 k) s) uPoint ≠ uPoint := by
  intro h
  rw [MulAut.conj_apply] at h
  have h' : Points.ofCocharacter (twoRhoGL2 k) s * uPoint =
      uPoint * Points.ofCocharacter (twoRhoGL2 k) s := by
    rw [← mul_inv_eq_iff_eq_mul, h]
  have h01 := congrArg (fun p : Points k (GL2 k) R => p.val.ofConv (x 0 1)) h'
  simp only [mul_val, Fin.sum_univ_two, uPoint, matPoint_val, ofCocharacter_val] at h01
  exact hs (by simpa using h01)

/-- Test instance: the `ρ_ad`-action `t ↦ Ad(diag(t, 1))` on `GL₂` over `ℚ`, with
`2ρ(s) = diag(s, s⁻¹)`.
Catches the law pinned at `s` rather than `s²` (`2ρ` taken for `ρ_ad`), under which
`diag(t, 1)` is not a witness.
Catalogue: rt-con-group-t-gm. -/
theorem rhoAdAction_gl2_rat : Nonempty (RhoAdAction ℚ (GL2 ℚ) (twoRhoGL2 ℚ)) :=
  ⟨rhoAdGL2 ℚ⟩

/-- Non-instance: over `ℚ`, the trivial action of `𝔾_m` on `GL₂` is not through `ρ_ad`.
Catches a dropped or vacuous law `ρ_ad(s²) = Ad(2ρ(s))` (any `𝔾_m`-action accepted).
Catalogue: rt-con-group-t-gm. -/
theorem trivial_not_rhoAd :
    ¬ ∃ a : RhoAdAction ℚ (GL2 ℚ) (twoRhoGL2 ℚ), a.toAut ℚ = 1 := by
  rintro ⟨a, ha⟩
  let s : ℚˣ := Units.mk0 2 two_ne_zero
  have h0 := a.sq_eq_conj ℚ s
  rw [ha, MonoidHom.one_apply] at h0
  refine conj_ofCocharacter_uPoint (k := ℚ) s (by norm_num [s]) ?_
  rw [← h0]
  rfl

/-- Characterisation (uniqueness): naturality in `R` pins `ρ_ad(-1) = Ad(diag(-1, 1)) ≠ 1` on
`GL₂(ℚ)`, though `-1` is not a square in `ℚ` (pass to `ℂ`, where `-1 = i²`).
Catches an action constrained ring by ring only (naturality dropped), which admits
`t ↦ Ad(diag(|t|, 1))`, trivial at `t = -1`.
Catalogue: rt-con-group-t-gm. -/
theorem rhoAd_neg_one_ne_one (a : RhoAdAction ℚ (GL2 ℚ) (twoRhoGL2 ℚ)) :
    a.toAut ℚ (-1) ≠ 1 := by
  intro h
  let φ : ℚ →ₐ[ℚ] ℂ := Algebra.ofId ℚ ℂ
  let i : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero
  have hn := a.natural φ (-1) uPoint
  rw [h, MulAut.one_apply] at hn
  have hu : pointsMap ℚ (GL2 ℚ) φ uPoint = (uPoint : Points ℚ (GL2 ℚ) ℂ) :=
    point_ext fun i j => by
      rw [pointsMap_val]
      simp only [uPoint, matPoint_val]
      fin_cases i <;> fin_cases j <;> simp
  have hi : Units.map (φ : ℚ →* ℂ) (-1) = i ^ 2 :=
    Units.ext (by simp [i, φ, sq])
  rw [hu, hi, a.sq_eq_conj ℂ i] at hn
  refine conj_ofCocharacter_uPoint (k := ℚ) i ?_ hn.symm
  intro h'
  have := congrArg Complex.im h'
  simp [i, Complex.inv_I] at this
  norm_num at this

/-- Characterisation: `Ĝ^T = Ĝ ⋊ 𝔾_m` is not the direct product: in `Ĝ^T(ℚ)` for `Ĝ = GL₂`,
`(1, 4)` and `([[1, 1], [0, 1]], 1)` do not commute (`4 = 2²` acts by `Ad(diag(2, 1/2))`).
Catches an `Extension` that ignores the action (the direct product `Ĝ × 𝔾_m`).
Catalogue: rt-con-group-t-gm. -/
theorem extension_not_directProduct (a : RhoAdAction ℚ (GL2 ℚ) (twoRhoGL2 ℚ)) :
    (SemidirectProduct.inr (Units.mk0 2 two_ne_zero ^ 2) : a.Extension ℚ) *
        SemidirectProduct.inl uPoint ≠
      SemidirectProduct.inl uPoint * SemidirectProduct.inr (Units.mk0 2 two_ne_zero ^ 2) := by
  intro h
  have h1 : (SemidirectProduct.inl (a.toAut ℚ (Units.mk0 2 two_ne_zero ^ 2) uPoint) :
      a.Extension ℚ) = SemidirectProduct.inl uPoint := by
    rw [SemidirectProduct.inl_aut, h, map_inv, mul_inv_cancel_right]
  have h2 := SemidirectProduct.inl_injective h1
  rw [a.sq_eq_conj ℚ] at h2
  exact conj_ofCocharacter_uPoint (k := ℚ) _ (by norm_num) h2

end GL2Action

section Polynomial

open Module

/-- Characterisation: `g ↦ (p ↦ p ∘ ρ(g)⁻¹)` is a left action on `R(V)`.
Catches `ρ(g)` in place of `ρ(g⁻¹)` (a right action).
Catalogue: rt-def-polynomial-ring-invariant-subring-dual-lie-algebra. -/
theorem polynomialFunctionAction_mul {K : Type} [CommRing K] {Γ : Type} [Group Γ] {V : Type}
    [AddCommGroup V] [Module K V] (ρ : Representation K Γ V) (g h : Γ) :
    ρ.polynomialFunctionAction (g * h) =
      (ρ.polynomialFunctionAction g).comp (ρ.polynomialFunctionAction h) := by
  refine SymmetricAlgebra.algHom_ext (LinearMap.ext fun ℓ => ?_)
  show ρ.polynomialFunctionAction (g * h) (SymmetricAlgebra.ι K _ ℓ) =
    ρ.polynomialFunctionAction g (ρ.polynomialFunctionAction h (SymmetricAlgebra.ι K _ ℓ))
  simp only [Representation.polynomialFunctionAction, SymmetricAlgebra.lift_ι_apply,
    LinearMap.comp_apply]
  congr 1
  refine LinearMap.ext fun x => ?_
  simp [_root_.mul_inv_rev, map_mul]

/-- Degenerate: for the trivial group action every polynomial function is invariant.
Catches an invariant subring that is too small (e.g. only the constants).
Catalogue: rt-def-polynomial-ring-invariant-subring-dual-lie-algebra. -/
theorem polynomialFunctionInvariants_trivial (K : Type) [CommRing K] (Γ : Type) [Group Γ]
    (V : Type) [AddCommGroup V] [Module K V] :
    (Representation.trivial K Γ V).polynomialFunctionInvariants = ⊤ := by
  refine eq_top_iff.mpr fun p _ =>
    Algebra.mem_iInf.mpr fun g => (AlgHom.mem_equalizer _ _ _).mpr ?_
  have : (Representation.trivial K Γ V).polynomialFunctionAction g = AlgHom.id K _ :=
    SymmetricAlgebra.algHom_ext (LinearMap.ext fun ℓ => by
      simp [Representation.polynomialFunctionAction])
  rw [this]

/-- The scaling representation of `ℚˣ` on `ℚ`. -/
def scaling : Representation ℚ ℚˣ ℚ where
  toFun u := (u : ℚ) • LinearMap.id
  map_one' := LinearMap.ext fun x => by simp
  map_mul' a b := LinearMap.ext fun x => by
    simp only [Units.val_mul, Module.End.mul_apply, LinearMap.smul_apply, LinearMap.id_apply,
      smul_eq_mul]
    ring

/-- Non-instance: the coordinate `x ↦ x` on `ℚ` is not invariant under scaling.
Catches a carrier `J(V) = R(V)` recording the whole ring instead of the invariants.
Catalogue: rt-def-polynomial-ring-invariant-subring-dual-lie-algebra. -/
theorem coordinate_not_invariant :
    SymmetricAlgebra.ι ℚ (Dual ℚ ℚ) LinearMap.id ∉ scaling.polynomialFunctionInvariants := by
  intro h
  have h2 := (AlgHom.mem_equalizer _ _ _).mp (Algebra.mem_iInf.mp h (Units.mk0 2 two_ne_zero))
  have h3 := congrArg (SymmetricAlgebra.lift (Dual.eval ℚ ℚ 1)) h2
  simp [Representation.polynomialFunctionAction, scaling] at h3

/-- Characterisation: linear functions have degree one.
Catches a grading shifted upward (degree `d` = products of `d + 1` linear functions).
Catalogue: rt-def-polynomial-ring-invariant-subring-dual-lie-algebra. -/
theorem linear_mem_degree_one (K : Type) [CommRing K] (V : Type) [AddCommGroup V] [Module K V]
    (ℓ : Dual K V) :
    SymmetricAlgebra.ι K (Dual K V) ℓ ∈ PolynomialFunctions.degree K V 1 := by
  rw [PolynomialFunctions.degree, pow_one]
  exact LinearMap.mem_range_self _ ℓ

/-- Non-instance: the constant `1` is not of degree one.
Catches a grading shifted downward (degree `1` = the constants).
Catalogue: rt-def-polynomial-ring-invariant-subring-dual-lie-algebra. -/
theorem one_not_mem_degree_one (K : Type) [CommRing K] [Nontrivial K] (V : Type)
    [AddCommGroup V] [Module K V] :
    (1 : PolynomialFunctions K V) ∉ PolynomialFunctions.degree K V 1 := by
  rw [PolynomialFunctions.degree, pow_one]
  intro h
  obtain ⟨ℓ, hℓ⟩ := LinearMap.mem_range.mp h
  have := congrArg (SymmetricAlgebra.algebraMapInv (R := K) (M := Dual K V)) hℓ
  rw [SymmetricAlgebra.algebraMapInv_ι, map_one] at this
  exact zero_ne_one this

/-- The conjugation representation `x ↦ g x g⁻¹` of `GL₂(ℚ)` on `𝔤𝔩₂(ℚ)`, the adjoint
representation of `^LG = GL₂` on `^L𝔤 = 𝔤𝔩₂`. -/
def adGL2 : Representation ℚ (GL (Fin 2) ℚ) (Matrix (Fin 2) (Fin 2) ℚ) where
  toFun g :=
    { toFun := fun x => (g : Matrix (Fin 2) (Fin 2) ℚ) * x * ((g⁻¹ : GL (Fin 2) ℚ) : Matrix _ _ ℚ)
      map_add' := fun x y => by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c x => by simp }
  map_one' := LinearMap.ext fun x => by simp
  map_mul' g h := LinearMap.ext fun x => by
    simp [Matrix.mul_assoc, Module.End.mul_apply]

/-- Characterisation (the source's case `^L𝔤 = 𝔤𝔩₂`, `ρ = Ad`): the trace is an invariant
polynomial function of degree one, `tr ∈ J(𝔤𝔩₂) ∩ R(𝔤𝔩₂)_1`.
Catches an action by `ρ(g)` on the wrong side (`ℓ ↦ ℓ ∘ ρ(g)` composed twice) losing invariance,
and an invariant subring cut down to the constants.
Catalogue: rt-def-polynomial-ring-invariant-subring-dual-lie-algebra. -/
theorem trace_mem_invariants_adGL2 :
    SymmetricAlgebra.ι ℚ _ (Matrix.traceLinearMap (Fin 2) ℚ ℚ) ∈
        adGL2.polynomialFunctionInvariants ∧
      SymmetricAlgebra.ι ℚ _ (Matrix.traceLinearMap (Fin 2) ℚ ℚ) ∈
        PolynomialFunctions.degree ℚ (Matrix (Fin 2) (Fin 2) ℚ) 1 := by
  refine ⟨Algebra.mem_iInf.mpr fun g => (AlgHom.mem_equalizer _ _ _).mpr ?_,
    linear_mem_degree_one ℚ _ _⟩
  simp only [Representation.polynomialFunctionAction, SymmetricAlgebra.lift_ι_apply,
    LinearMap.comp_apply, AlgHom.id_apply]
  congr 1
  refine LinearMap.ext fun x => ?_
  simp only [LinearMap.dualMap_apply, Matrix.traceLinearMap_apply, adGL2, MonoidHom.coe_mk,
    OneHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, inv_inv]
  rw [Matrix.trace_mul_cycle, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul]

/-- Non-instance (the source's case `^L𝔤 = 𝔤𝔩₂`, `ρ = Ad`): the matrix coordinate `x ↦ x₀₁` is
not invariant under conjugation by `GL₂(ℚ)` (`diag(2, 1)` scales it).
Catches a carrier `J = R` recording the whole ring instead of the invariants.
Catalogue: rt-def-polynomial-ring-invariant-subring-dual-lie-algebra. -/
theorem coordinate_not_mem_invariants_adGL2 :
    SymmetricAlgebra.ι ℚ _ (Matrix.entryLinearMap ℚ ℚ (0 : Fin 2) (1 : Fin 2)) ∉
      adGL2.polynomialFunctionInvariants := by
  intro h
  have h2 := (AlgHom.mem_equalizer _ _ _).mp
    (Algebra.mem_iInf.mp h (diagHom (Units.mk0 (2 : ℚ) two_ne_zero)))
  have h3 := congrArg (SymmetricAlgebra.lift
    (Module.Dual.eval ℚ (Matrix (Fin 2) (Fin 2) ℚ) (Matrix.single 0 1 1))) h2
  simp only [Representation.polynomialFunctionAction, SymmetricAlgebra.lift_ι_apply,
    LinearMap.comp_apply, AlgHom.id_apply, LinearMap.dualMap_apply, Module.Dual.eval_apply,
    adGL2, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, inv_inv,
    Matrix.entryLinearMap_apply, ← map_inv, coe_diagHom] at h3
  simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.single_apply] at h3

end Polynomial

section ClassFunctions

/-- Agreement: for a cocommutative `A` (`Ĝ` commutative, e.g. `𝔾_m`) every function is a class
function. Catches `Δf = f ⊗ 1` (translation invariants, only the constants) for `Δf = τΔf`.
Catalogue: rt-con-geometric-construction-s-isomorphism-h-g-q-r-q. -/
theorem classFunctions_eq_top_of_isCocomm (Ω : Type) [CommRing Ω] (A : Type) [CommRing A]
    [HopfAlgebra Ω A] [Coalgebra.IsCocomm Ω A] : HopfAlgebra.classFunctions Ω A = ⊤ :=
  eq_top_iff.mpr fun x _ => (AlgHom.mem_equalizer _ _ x).mpr (Coalgebra.comm_comul (R := Ω) x).symm

/-- On the split torus `𝔾_m = Spec ℚ[T, T⁻¹]` every function is a class function
(`R(𝔾_m) ⊗ ℚ = ℚ[X^*(𝔾_m)]`). Catches `Δf = f ⊗ 1`, under which only the constants remain.
Catalogue: rt-con-geometric-construction-s-isomorphism-h-g-q-r-q. -/
theorem classFunctions_gm : HopfAlgebra.classFunctions ℚ (LaurentPolynomial ℚ) = ⊤ :=
  classFunctions_eq_top_of_isCocomm ℚ _

end ClassFunctions

end SatakeClassicalSanity
