import Canon.Skein.Teichmuller.ChekhovFock.Graph
import Canon.Skein.Teichmuller.ChekhovFock.Graph.Sanity
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

noncomputable section

open Complex Filter Topology CombinatorialMap ChekhovFockGraphSanity
open scoped Matrix ContDiff

namespace QT.Witnesses.Skein.Teichmuller.ChekhovFock.Graph

/-- The Weil–Petersson bracket of the thrice-punctured sphere `theta 2` vanishes identically. -/
theorem pants_weilPetersson_eq_zero (α β : (theta 2).Edge) :
    (theta 2).weilPetersson α β = 0 := by
  obtain ⟨p, rfl⟩ := Quotient.exists_rep α
  obtain ⟨q, rfl⟩ := Quotient.exists_rep β
  have hp : (Quotient.mk _ p : (theta 2).Edge) = (theta 2).edge (p.1, 0) :=
    (theta_edge_eq_iff 2 p (p.1, 0)).2 rfl
  have hq : (Quotient.mk _ q : (theta 2).Edge) = (theta 2).edge (q.1, 0) :=
    (theta_edge_eq_iff 2 q (q.1, 0)).2 rfl
  rw [hp, hq, theta_weilPetersson]
  generalize p.1 = a
  generalize q.1 = b
  revert a b
  decide

/-- The shear coordinate `z_e` as a continuous function on `ℝ^{edges}` of `theta 2`. -/
def pantsCoord (e : (theta 2).Edge) : C((theta 2).Edge → ℝ, ℂ) :=
  ⟨fun z => (z e : ℂ), continuous_ofReal.comp (continuous_apply e)⟩

/-- `T^ħ(theta 2) → C(ℝ^{edges}, ℂ)`, `Z_e ↦ z_e` (well defined: the bracket vanishes). -/
def pantsAlgHom (ħ : ℝ) : (theta 2).ChekhovFockAlgebra ħ →ₐ[ℂ] C((theta 2).Edge → ℝ, ℂ) :=
  RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ pantsCoord, by
    rintro _ _ ⟨α, β, rfl, rfl⟩
    simp [pants_weilPetersson_eq_zero, mul_comm]⟩

theorem pantsAlgHom_gen (ħ : ℝ) (e : (theta 2).Edge) :
    pantsAlgHom ħ ((theta 2).chekhovFockGen ħ e) = pantsCoord e :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

/-- The generators of `T^ħ(Γ)` are self-adjoint. -/
theorem star_chekhovFockGen (Γ : CombinatorialMap) (ħ : ℝ) (α : Γ.Edge) :
    star (Γ.chekhovFockGen ħ α) = Γ.chekhovFockGen ħ α := by
  let : Algebra ℂ (Γ.ChekhovFockAlgebra ħ)ᵐᵒᵖ := Algebra.compHom _ (starRingEnd ℂ)
  have hg : ChekhovFockAlgebra.starRingHom Γ ħ (Γ.chekhovFockGen ħ α) =
      MulOpposite.op (Γ.chekhovFockGen ħ α) :=
    (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)
  exact congrArg MulOpposite.unop hg

/-- `pantsAlgHom` as a ∗-map. -/
def pantsStarAlgHom (ħ : ℝ) :
    (theta 2).ChekhovFockAlgebra ħ →⋆ₐ[ℂ] C((theta 2).Edge → ℝ, ℂ) :=
  { pantsAlgHom ħ with
    map_star' := by
      intro x
      obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective ℂ _ x
      induction x using FreeAlgebra.induction with
      | grade0 r =>
        simp only [AlgHom.toFun_eq_coe, AlgHom.commutes, ← algebraMap_star_comm]
      | grade1 α =>
        show pantsAlgHom ħ (star ((theta 2).chekhovFockGen ħ α)) =
          star (pantsAlgHom ħ ((theta 2).chekhovFockGen ħ α))
        rw [star_chekhovFockGen, pantsAlgHom_gen]
        ext z
        simp [pantsCoord]
      | mul a b ha hb =>
        simp only [AlgHom.toFun_eq_coe, map_mul, star_mul] at ha hb ⊢
        rw [ha, hb]
      | add a b ha hb =>
        simp only [AlgHom.toFun_eq_coe, map_add, star_add] at ha hb ⊢
        rw [ha, hb] }

/-- Smooth functions as continuous functions. -/
def smoothToContinuous : smoothFunctions →⋆ₐ[ℂ] C(ℝ, ℂ) where
  toFun f := ⟨f, ((contDiff_infty_iff_deriv.1 f.2).1).continuous⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

/-- Degenerate: for the thrice-punctured sphere (`theta 2`, whose Chekhov–Fock algebra is
commutative) at `ħ = 1`, `T^ħ` acts on the continuous functions of the shear coordinates,
`Z_e ↦ z_e`, and `f ↦ f(z_α)` is a calculus of `Z_α` (`α` the edge `0`); covariance holds
trivially, both sides vanishing. -/
def pantsGeneratorCalculus :
    (theta 2).GeneratorCalculus 1 ((theta 2).edge (0, 0)) C((theta 2).Edge → ℝ, ℂ) where
  toStarAlgHom := pantsStarAlgHom 1
  eval := (ContinuousMap.compStarAlgHom' ℂ ℂ ⟨fun z => z ((theta 2).edge (0, 0)),
    continuous_apply _⟩).comp smoothToContinuous
  eval_coord := by
    show _ = pantsAlgHom 1 _
    rw [pantsAlgHom_gen]
    rfl
  eval_comm β f := by
    rw [mul_comm, sub_self, pants_weilPetersson_eq_zero]
    simp only [Int.cast_zero, mul_zero, ofReal_zero, zero_mul]
    exact (zero_smul ℂ (_ : C((theta 2).Edge → ℝ, ℂ))).symm

/-- Linear operators on the smooth functions `ℝ → ℂ`. -/
abbrev Op : Type := Module.End ℂ smoothFunctions

/-- Right cancellation in `Op`, from its additive group (instance search does not find it). -/
instance : IsRightCancelAdd Op :=
  ⟨fun a b c h => LinearMap.ext fun f =>
    add_right_cancel (by simpa only [LinearMap.add_apply] using LinearMap.congr_fun h f)⟩

theorem smooth_differentiable (f : smoothFunctions) : Differentiable ℝ (f : ℝ → ℂ) :=
  (contDiff_infty_iff_deriv.1 f.2).1

/-- `d/dx` on smooth functions. -/
def dOp : Op where
  toFun := smoothDeriv
  map_add' f g := Subtype.ext (funext fun x =>
    deriv_add (smooth_differentiable f x) (smooth_differentiable g x))
  map_smul' c f := Subtype.ext (funext fun x => deriv_const_smul c (smooth_differentiable f x))

/-- Multiplication by a smooth function. -/
abbrev mulOp : smoothFunctions →ₐ[ℂ] Op := Algebra.lmul ℂ smoothFunctions

/-- The coordinate `x` as a smooth function. -/
def coordFn : smoothFunctions :=
  ⟨((↑) : ℝ → ℂ), show ContDiff ℝ ∞ ((↑) : ℝ → ℂ) from ofRealCLM.contDiff⟩

/-- The operator `x`. -/
abbrev xOp : Op := mulOp coordFn

/-- Leibniz: `[d/dx, g] = g'`. -/
theorem dOp_mulOp (g : smoothFunctions) :
    dOp * mulOp g - mulOp g * dOp = mulOp (smoothDeriv g) := by
  refine LinearMap.ext fun f => Subtype.ext (funext fun x => ?_)
  show deriv (fun y => (g : ℝ → ℂ) y * (f : ℝ → ℂ) y) x - (g : ℝ → ℂ) x * deriv (f : ℝ → ℂ) x =
    deriv (g : ℝ → ℂ) x * (f : ℝ → ℂ) x
  linear_combination
    ((smooth_differentiable g x).hasDerivAt.mul (smooth_differentiable f x).hasDerivAt).deriv

theorem smoothDeriv_coordFn : smoothDeriv coordFn = 1 :=
  Subtype.ext (funext fun x => by
    show deriv (fun y : ℝ => (y : ℂ)) x = 1
    simpa using ((hasDerivAt_id x).ofReal_comp).deriv)

/-- `[d/dx, x] = 1`. -/
theorem dOp_xOp : dOp * xOp - xOp * dOp = 1 := by
  rw [dOp_mulOp, smoothDeriv_coordFn, map_one]

theorem mulOp_comm (f g : smoothFunctions) : mulOp f * mulOp g = mulOp g * mulOp f := by
  rw [← map_mul, ← map_mul, show f * g = g * f from Subtype.ext (mul_comm _ _)]

/-- `[p x + q d/dx, p' x + q' d/dx] = q p' - p q'`. -/
theorem comm_linear (p q p' q' : ℂ) :
    (p • xOp + q • dOp) * (p' • xOp + q' • dOp) =
      (p' • xOp + q' • dOp) * (p • xOp + q • dOp) + algebraMap ℂ Op (q * p' - p * q') := by
  rw [Algebra.algebraMap_eq_smul_one]
  simp only [add_mul, mul_add, smul_mul_smul_comm]
  linear_combination (norm := module) (q * p' - p * q') • dOp_xOp

/-- `[p x + q d/dx, f] = q f'`. -/
theorem comm_mulOp (p q : ℂ) (f : smoothFunctions) :
    (p • xOp + q • dOp) * mulOp f - mulOp f * (p • xOp + q • dOp) = q • mulOp (smoothDeriv f) := by
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
  linear_combination (norm := module) q • dOp_mulOp f + p • mulOp_comm coordFn f

/-- Complex conjugation of operators, `T ↦ (f ↦ conj (T (conj f)))`. -/
def conjOp (T : Op) : Op where
  toFun f := star (T (star f))
  map_add' f g := by simp only [star_add, map_add]
  map_smul' c f := by simp only [star_smul, map_smul, star_star, RingHom.id_apply]

theorem conjOp_apply (T : Op) (f : smoothFunctions) : conjOp T f = star (T (star f)) := rfl

theorem conjOp_conjOp (T : Op) : conjOp (conjOp T) = T :=
  LinearMap.ext fun f => by simp only [conjOp_apply, star_star]

theorem conjOp_mul (T U : Op) : conjOp (T * U) = conjOp T * conjOp U :=
  LinearMap.ext fun f => by simp only [conjOp_apply, Module.End.mul_apply, star_star]

theorem conjOp_add (T U : Op) : conjOp (T + U) = conjOp T + conjOp U :=
  LinearMap.ext fun f => by simp only [conjOp_apply, LinearMap.add_apply, star_add]

theorem conjOp_smul (c : ℂ) (T : Op) : conjOp (c • T) = star c • conjOp T :=
  LinearMap.ext fun f => by simp only [conjOp_apply, LinearMap.smul_apply, star_smul]

theorem conjOp_algebraMap (c : ℂ) : conjOp (algebraMap ℂ Op c) = algebraMap ℂ Op (star c) :=
  LinearMap.ext fun f => by
    simp only [conjOp_apply, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
      Module.End.one_apply, star_smul, star_star]

theorem conjOp_one : conjOp 1 = 1 := by
  simpa only [map_one, star_one] using conjOp_algebraMap 1

theorem conjOp_mulOp (g : smoothFunctions) : conjOp (mulOp g) = mulOp (star g) :=
  LinearMap.ext fun f => by
    show star (g * star f) = star g * f
    rw [star_mul, star_star]
    exact Subtype.ext (mul_comm _ _)

theorem conjOp_zero : conjOp 0 = 0 :=
  LinearMap.ext fun f => by simp [conjOp_apply]

theorem smoothDeriv_star (f : smoothFunctions) : smoothDeriv (star f) = star (smoothDeriv f) :=
  Subtype.ext (funext fun x => ((smooth_differentiable f x).hasDerivAt.star).deriv)

theorem conjOp_dOp : conjOp dOp = dOp :=
  LinearMap.ext fun f => by
    show star (smoothDeriv (star f)) = smoothDeriv f
    rw [smoothDeriv_star, star_star]

theorem star_coordFn : star coordFn = coordFn :=
  Subtype.ext (funext fun x => conj_ofReal x)

/-- The ∗-double `End × Endᵐᵒᵖ` of the operators on smooth functions, `(T, U)^* = (Ū, T̄)`:
`D ↦ (D, Dᵗ)` embeds the differential operators, its star restricting to the formal adjoint. -/
abbrev Dbl : Type := Op × Opᵐᵒᵖ

instance : StarRing Dbl where
  star x := (conjOp x.2.unop, MulOpposite.op (conjOp x.1))
  star_involutive x := by simp only [MulOpposite.unop_op, conjOp_conjOp, MulOpposite.op_unop]
  star_mul x y := by
    simp only [Prod.fst_mul, Prod.snd_mul, MulOpposite.unop_mul, conjOp_mul, MulOpposite.op_mul,
      Prod.mk_mul_mk]
  star_add x y := by
    simp only [Prod.fst_add, Prod.snd_add, MulOpposite.unop_add, conjOp_add, MulOpposite.op_add,
      Prod.mk_add_mk]

theorem dbl_star_fst (x : Dbl) : (star x).1 = conjOp x.2.unop := rfl

theorem dbl_star_snd (x : Dbl) : (star x).2 = MulOpposite.op (conjOp x.1) := rfl

/-- A representation `ρ` of a ∗-algebra on smooth functions, doubled to a ∗-map into `Dbl`:
`x ↦ (ρ x, conj ρ(x^*))`. -/
def dbl {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] (ρ : A →ₐ[ℂ] Op) :
    A →⋆ₐ[ℂ] Dbl where
  toFun x := (ρ x, MulOpposite.op (conjOp (ρ (star x))))
  map_one' := by simp only [star_one, map_one, conjOp_one, MulOpposite.op_one, Prod.mk_eq_one,
    and_self]
  map_mul' x y := by
    simp only [map_mul, star_mul, conjOp_mul, MulOpposite.op_mul, Prod.mk_mul_mk]
  map_zero' := by
    simp only [star_zero, map_zero, conjOp_zero, MulOpposite.op_zero]
    rfl
  map_add' x y := by
    simp only [map_add, star_add, conjOp_add, MulOpposite.op_add, Prod.mk_add_mk]
  commutes' c := by
    simp only [Prod.algebraMap_apply, MulOpposite.algebraMap_apply, ← algebraMap_star_comm,
      AlgHom.commutes, conjOp_algebraMap, star_star]
  map_star' x := by
    simp only [star_star]
    exact Prod.ext (conjOp_conjOp _).symm rfl

theorem dbl_apply {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    (ρ : A →ₐ[ℂ] Op) (x : A) : dbl ρ x = (ρ x, MulOpposite.op (conjOp (ρ (star x)))) := rfl

/-- The coefficient of `x` in the image of `Z_i`. -/
def coefX (i : Fin 3) : ℂ := ![1, 0, -1] i

/-- The coefficient of `d/dx` in the image of `Z_i`, `K = 4πiħ`. -/
def coefD (ħ : ℝ) (i : Fin 3) : ℂ :=
  ![0, -(((4 * Real.pi * ħ : ℝ) : ℂ) * I), ((4 * Real.pi * ħ : ℝ) : ℂ) * I] i

/-- The image `coefX i • x + coefD i • d/dx` of `Z_i`. -/
def labelOp (ħ : ℝ) (i : Fin 3) : Op := coefX i • xOp + coefD ħ i • dOp

/-- The images of the generators on the edges of `theta 1`. -/
def torusOp (ħ : ℝ) : (theta 1).Edge → Op :=
  Quotient.lift (fun p => labelOp ħ p.1) fun p q h =>
    congrArg (labelOp ħ) ((theta_edge_eq_iff 1 p q).1 (Quotient.sound h))

theorem torusOp_edge (ħ : ℝ) (a : Fin 3) : torusOp ħ ((theta 1).edge (a, 0)) = labelOp ħ a := rfl

theorem theta_one_edge_surj (α : (theta 1).Edge) : ∃ a : Fin 3, (theta 1).edge (a, 0) = α := by
  obtain ⟨p, rfl⟩ := Quotient.exists_rep α
  exact ⟨p.1, (theta_edge_eq_iff 1 (p.1, 0) p).2 rfl⟩

/-- The Weil–Petersson bracket of the once-punctured torus, `{z_i, z_{i+1}} = 2`. -/
def torusWP (a b : Fin 3) : ℤ := ![![0, 2, -2], ![-2, 0, 2], ![2, -2, 0]] a b

theorem torus_weilPetersson_eq (a b : Fin 3) :
    (theta 1).weilPetersson ((theta 1).edge (a, 0)) ((theta 1).edge (b, 0)) = torusWP a b := by
  rw [theta_weilPetersson]; revert a b; decide

/-- `T^ħ(theta 1)` acting on smooth functions by differential operators. -/
def torusAlgHom (ħ : ℝ) : (theta 1).ChekhovFockAlgebra ħ →ₐ[ℂ] Op :=
  RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ (torusOp ħ), by
    rintro _ _ ⟨α, β, rfl, rfl⟩
    obtain ⟨a, rfl⟩ := theta_one_edge_surj α
    obtain ⟨b, rfl⟩ := theta_one_edge_surj β
    simp only [map_mul, map_add, FreeAlgebra.lift_ι_apply, AlgHom.commutes, torusOp_edge,
      torus_weilPetersson_eq, labelOp]
    rw [comm_linear, ← map_mul]
    congr 2
    fin_cases a <;> fin_cases b <;> simp [coefX, coefD, torusWP] <;> ring⟩

theorem torusAlgHom_gen (ħ : ℝ) (e : (theta 1).Edge) :
    torusAlgHom ħ ((theta 1).chekhovFockGen ħ e) = torusOp ħ e :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

theorem conjOp_labelOp (ħ : ℝ) (b : Fin 3) :
    conjOp (labelOp ħ b) = coefX b • xOp + (-coefD ħ b) • dOp := by
  rw [labelOp, conjOp_add, conjOp_smul, conjOp_smul, conjOp_mulOp, star_coordFn, conjOp_dOp]
  congr 2
  · fin_cases b <;> simp [coefX]
  · fin_cases b <;> simp [coefD, conj_ofReal]

/-- Model: the once-punctured torus (`theta 1`, `{z_i, z_{i+1}} = 2`, nonzero bracket) at any `ħ`:
`T^ħ` acts on smooth functions by the formally self-adjoint differential operators
`Z_0 ↦ x`, `Z_1 ↦ -4πiħ d/dx`, `Z_2 ↦ 4πiħ d/dx - x` (the Heisenberg, Schrödinger
representation), inside the ∗-double `Dbl` where the star is the formal adjoint, and
`f ↦ f(x)` is the calculus of `Z_0`, covariant by Leibniz: `[Z_β, f(x)] = 2πiħ {z_β, z_0} f'(x)`.
Compare the Schrödinger representation `X = 2πiħ ∂/∂z`, `Y = z` in the proof of C.7
(chekhov-fock-quantum-teichmuller, §4.2, p. 15). -/
def torusGeneratorCalculus (ħ : ℝ) :
    (theta 1).GeneratorCalculus ħ ((theta 1).edge (0, 0)) Dbl where
  toStarAlgHom := dbl (torusAlgHom ħ)
  eval := dbl mulOp
  eval_coord := by
    have hl : labelOp ħ 0 = xOp := by
      simp only [labelOp, coefX, coefD, Matrix.cons_val_zero, one_smul, zero_smul, add_zero]
    show dbl mulOp coordFn = _
    rw [dbl_apply, dbl_apply, star_coordFn, star_chekhovFockGen, torusAlgHom_gen, torusOp_edge,
      hl]
  eval_comm β f := by
    obtain ⟨b, rfl⟩ := theta_one_edge_surj β
    have hs : coefD ħ b = (((2 * Real.pi * ħ *
        (theta 1).weilPetersson ((theta 1).edge (b, 0)) ((theta 1).edge (0, 0)) : ℝ) : ℂ) * I) := by
      rw [torus_weilPetersson_eq]
      fin_cases b <;> simp [coefD, torusWP] <;> ring
    rw [← hs]
    simp only [dbl_apply, star_chekhovFockGen, torusAlgHom_gen, torusOp_edge, conjOp_labelOp,
      conjOp_mulOp, star_star, Prod.mk_mul_mk, Prod.mk_sub_mk, Prod.smul_mk,
      ← MulOpposite.op_mul, ← MulOpposite.op_sub, ← MulOpposite.op_smul]
    refine Prod.ext (comm_mulOp _ _ f) (congrArg MulOpposite.op ?_)
    linear_combination (norm := module) -comm_mulOp (coefX b) (-coefD ħ b) f

/-- The lattice `ℤ²` of Fourier modes. -/
abbrev Lat : Type := Fin 2 → ℤ

/-- The vector space `V` of the noncommutative torus: finite combinations of modes `e_m`. -/
abbrev QTorus : Type := Lat →₀ ℂ

/-- The symplectic pairing `ω(m, n) = m₀ n₁ - m₁ n₀` on `ℤ²`. -/
def omega (m n : Lat) : ℤ := m 0 * n 1 - m 1 * n 0

/-- The twist `e^{πiħ ω(m, n)}` of the product. -/
def tw (ħ : ℝ) (m n : Lat) : ℂ := cexp (((Real.pi * ħ * omega m n : ℝ) : ℂ) * I)

/-- The product `e_m ⋆_ħ e_n = e^{πiħ ω(m,n)} e_{m+n}`. -/
def mulQ (ħ : ℝ) : QTorus →ₗ[ℂ] QTorus →ₗ[ℂ] QTorus :=
  Finsupp.linearCombination ℂ fun m =>
    Finsupp.linearCombination ℂ fun n => Finsupp.single (m + n) (tw ħ m n)

theorem mulQ_single (ħ : ℝ) (m n : Lat) (x y : ℂ) :
    mulQ ħ (Finsupp.single m x) (Finsupp.single n y) =
      Finsupp.single (m + n) (x * y * tw ħ m n) := by
  simp [mulQ, Finsupp.linearCombination_single, Finsupp.smul_single, mul_assoc]

theorem tw_cocycle (ħ : ℝ) (m n k : Lat) :
    tw ħ m n * tw ħ (m + n) k = tw ħ n k * tw ħ m (n + k) := by
  simp only [tw, ← Complex.exp_add]
  congr 1
  simp only [omega, Pi.add_apply]
  push_cast
  ring

theorem tw_zero_left (ħ : ℝ) (n : Lat) : tw ħ 0 n = 1 := by simp [tw, omega]

theorem tw_zero_right (ħ : ℝ) (n : Lat) : tw ħ n 0 = 1 := by simp [tw, omega]

theorem mulQ_assoc (ħ : ℝ) (a b c : QTorus) :
    mulQ ħ (mulQ ħ a b) c = mulQ ħ a (mulQ ħ b c) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a a' ha ha' => simp [ha, ha']
  | single m x =>
  induction b using Finsupp.induction_linear with
  | zero => simp
  | add b b' hb hb' => simp [hb, hb']
  | single n y =>
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' hc hc' => simp [hc, hc']
  | single k z =>
    simp only [mulQ_single, add_assoc]
    congr 1
    linear_combination x * y * z * tw_cocycle ħ m n k

theorem mulQ_one (ħ : ℝ) (a : QTorus) :
    mulQ ħ (Finsupp.single 0 1) a = a ∧ mulQ ħ a (Finsupp.single 0 1) = a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a a' ha ha' => simp [ha.1, ha.2, ha'.1, ha'.2]
  | single m x => simp [mulQ_single, tw_zero_left, tw_zero_right]

/-- The star `e_m^* = e_{-m}`, coefficients conjugated. -/
def starQ : QTorus →ₗ⋆[ℂ] QTorus where
  toFun v := Finsupp.equivMapDomain (Equiv.neg Lat) (v.mapRange (starRingEnd ℂ) (map_zero _))
  map_add' a b := by ext m; simp
  map_smul' c a := by ext m; simp

theorem starQ_single (m : Lat) (x : ℂ) :
    starQ (Finsupp.single m x) = Finsupp.single (-m) (starRingEnd ℂ x) := by
  simp [starQ, Finsupp.mapRange_single, Finsupp.equivMapDomain_single]

theorem starQ_starQ (a : QTorus) : starQ (starQ a) = a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a a' ha ha' => simp [ha, ha']
  | single m x => simp [starQ_single]

theorem conj_tw (ħ : ℝ) (m n : Lat) : starRingEnd ℂ (tw ħ m n) = tw ħ (-n) (-m) := by
  simp only [tw, ← Complex.exp_conj, map_mul, conj_ofReal, conj_I]
  congr 1
  simp only [omega, Pi.neg_apply]
  push_cast
  ring

theorem starQ_mulQ (ħ : ℝ) (a b : QTorus) :
    starQ (mulQ ħ a b) = mulQ ħ (starQ b) (starQ a) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a a' ha ha' => simp [ha, ha']
  | single m x =>
  induction b using Finsupp.induction_linear with
  | zero => simp
  | add b b' hb hb' => simp [hb, hb']
  | single n y =>
    simp only [mulQ_single, starQ_single, map_mul, conj_tw, neg_add_rev]
    congr 1
    ring

theorem contDiff_tw (m n : Lat) {k : WithTop ℕ∞} : ContDiff ℝ k fun ħ => tw ħ m n := by
  exact ((ofRealCLM.contDiff.comp ((contDiff_const.mul contDiff_id).mul contDiff_const)).mul
    contDiff_const).cexp

theorem contDiff_mulQ (ℓ : Module.Dual ℂ QTorus) (a b : QTorus) {k : WithTop ℕ∞} :
    ContDiff ℝ k fun ħ => ℓ (mulQ ħ a b) := by
  induction a using Finsupp.induction_linear with
  | zero => simpa using contDiff_const
  | add a a' ha ha' => simpa using ha.add ha'
  | single m x =>
  induction b using Finsupp.induction_linear with
  | zero => simpa using contDiff_const
  | add b b' hb hb' => simpa using hb.add hb'
  | single n y =>
    have h : (fun ħ => ℓ (mulQ ħ (Finsupp.single m x) (Finsupp.single n y))) =
        fun ħ => x * y * tw ħ m n * ℓ (Finsupp.single (m + n) 1) := funext fun ħ => by
      rw [mulQ_single, ← Finsupp.smul_single_one, map_smul, smul_eq_mul]
    rw [h]
    exact (contDiff_const.mul (contDiff_tw m n)).mul contDiff_const

/-- The Poisson bracket `{e_m, e_n} = ω(m, n) e_{m+n}` on modes. -/
def brQ : QTorus →ₗ[ℂ] QTorus →ₗ[ℂ] QTorus :=
  Finsupp.linearCombination ℂ fun m =>
    Finsupp.linearCombination ℂ fun n => Finsupp.single (m + n) (omega m n : ℂ)

theorem brQ_single (m n : Lat) (x y : ℂ) :
    brQ (Finsupp.single m x) (Finsupp.single n y) =
      Finsupp.single (m + n) (x * y * omega m n) := by
  simp [brQ, Finsupp.linearCombination_single, Finsupp.smul_single, mul_assoc]

/-- The limit `(e^{iθħ} - e^{-iθħ}) / (2πiħ) → θ / π` behind the bracket. -/
theorem tendsto_tw_sub (m n : Lat) :
    Tendsto (fun ħ : ℝ => (((2 * Real.pi * ħ : ℝ) : ℂ) * I)⁻¹ * (tw ħ m n - tw ħ n m))
      (𝓝[>] 0) (𝓝 (omega m n : ℂ)) := by
  have hnm : ∀ ħ, tw ħ n m = cexp (((Real.pi * ħ * (-(omega m n : ℝ)) : ℝ) : ℂ) * I) :=
    fun ħ => by simp only [tw, omega]; push_cast; ring_nf
  have hd (c : ℝ) : HasDerivAt (fun t : ℝ => cexp (((Real.pi * t * c : ℝ) : ℂ) * I))
      (cexp (((Real.pi * 0 * c : ℝ) : ℂ) * I) * (((Real.pi * 1 * c : ℝ) : ℂ) * I)) 0 :=
    ((((hasDerivAt_id (0 : ℝ)).const_mul Real.pi).mul_const c).ofReal_comp.mul_const I).cexp
  have hD := (hasDerivAt_iff_tendsto_slope_zero.1
    ((hd (omega m n : ℝ)).sub (hd (-(omega m n : ℝ))))).mono_left
    (nhdsWithin_mono _ fun t (ht : 0 < t) => ht.ne')
  have h2 := hD.const_mul (((2 * Real.pi : ℝ) : ℂ) * I)⁻¹
  have hv : (((2 * Real.pi : ℝ) : ℂ) * I)⁻¹ *
      (cexp (((Real.pi * 0 * (omega m n : ℝ) : ℝ) : ℂ) * I) *
          (((Real.pi * 1 * (omega m n : ℝ) : ℝ) : ℂ) * I) -
        cexp (((Real.pi * 0 * (-(omega m n : ℝ)) : ℝ) : ℂ) * I) *
          (((Real.pi * 1 * (-(omega m n : ℝ)) : ℝ) : ℂ) * I)) = (omega m n : ℂ) := by
    have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    simp only [mul_zero, zero_mul, ofReal_zero, Complex.exp_zero, one_mul]
    push_cast
    field_simp
    ring
  rw [hv] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [tw, hnm]
  simp only [Pi.sub_apply, zero_add, mul_zero, zero_mul, ofReal_zero, Complex.exp_zero, sub_self,
    sub_zero, real_smul]
  push_cast
  ring

theorem tendsto_bracket (ℓ : Module.Dual ℂ QTorus) (a b : QTorus) :
    Tendsto (fun ħ : ℝ => ℓ ((((2 * Real.pi * ħ : ℝ) : ℂ) * I)⁻¹ • (mulQ ħ a b - mulQ ħ b a)))
      (𝓝[>] 0) (𝓝 (ℓ (brQ a b))) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a a' ha ha' =>
    simp only [map_add, LinearMap.add_apply, add_sub_add_comm, smul_add]
    exact ha.add ha'
  | single m x =>
  induction b using Finsupp.induction_linear with
  | zero => simp
  | add b b' hb hb' =>
    simp only [map_add, LinearMap.add_apply, add_sub_add_comm, smul_add]
    exact hb.add hb'
  | single n y =>
    have h := (tendsto_tw_sub m n).mul_const (x * y * ℓ (Finsupp.single (m + n) 1))
    have e : ℓ (brQ (Finsupp.single m x) (Finsupp.single n y)) =
        omega m n * (x * y * ℓ (Finsupp.single (m + n) 1)) := by
      rw [brQ_single, ← Finsupp.smul_single_one (m + n), map_smul, smul_eq_mul]
      ring
    rw [e]
    refine h.congr fun ħ => ?_
    rw [mulQ_single, mulQ_single, add_comm n m, ← Finsupp.single_sub, Finsupp.smul_single]
    conv_rhs => rw [← Finsupp.smul_single_one (m + n), map_smul, smul_eq_mul]
    ring

theorem brQ_antisymm (a b : QTorus) : brQ a b = -brQ b a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a a' ha ha' => simp [ha, ha', add_comm]
  | single m x =>
  induction b using Finsupp.induction_linear with
  | zero => simp
  | add b b' hb hb' => simp [hb, hb', add_comm]
  | single n y =>
    rw [brQ_single, brQ_single, add_comm n m, ← Finsupp.single_neg]
    congr 1
    simp only [omega]
    push_cast
    ring

theorem brQ_self (a : QTorus) : brQ a a = 0 := by
  have h := brQ_antisymm a a
  have h2 : (2 : ℂ) • brQ a a = 0 := by rw [two_smul]; nth_rw 1 [h]; exact neg_add_cancel _
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

theorem brQ_jacobi (a b c : QTorus) :
    brQ a (brQ b c) = brQ (brQ a b) c + brQ b (brQ a c) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a a' ha ha' => simp only [map_add, LinearMap.add_apply, ha, ha']; abel
  | single m x =>
  induction b using Finsupp.induction_linear with
  | zero => simp
  | add b b' hb hb' => simp only [map_add, LinearMap.add_apply, hb, hb']; abel
  | single n y =>
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' hc hc' => simp only [map_add, hc, hc']; abel
  | single k z =>
    simp only [brQ_single]
    rw [show n + (m + k) = m + (n + k) by abel, show m + n + k = m + (n + k) by abel,
      ← Finsupp.single_add]
    congr 1
    simp only [omega, Pi.add_apply]
    push_cast
    ring

theorem brQ_leibniz (a b c : QTorus) :
    brQ a (mulQ 0 b c) = mulQ 0 (brQ a b) c + mulQ 0 b (brQ a c) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a a' ha ha' => simp only [map_add, LinearMap.add_apply, ha, ha']; abel
  | single m x =>
  induction b using Finsupp.induction_linear with
  | zero => simp
  | add b b' hb hb' => simp only [map_add, LinearMap.add_apply, hb, hb']; abel
  | single n y =>
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' hc hc' => simp only [map_add, hc, hc']; abel
  | single k z =>
    simp only [brQ_single, mulQ_single]
    rw [show n + (m + k) = m + n + k by abel, show m + (n + k) = m + n + k by abel,
      ← Finsupp.single_add]
    congr 1
    simp only [tw, omega, Pi.add_apply, mul_zero, zero_mul, ofReal_zero, Complex.exp_zero]
    push_cast
    ring

/-- `SL(2, ℤ)` acting on the modes through the matrix action on `ℤ²`. -/
def actQ (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) : QTorus ≃ₗ[ℂ] QTorus :=
  Finsupp.domLCongr (Matrix.SpecialLinearGroup.toLin' g).toEquiv

theorem actQ_single (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) (m : Lat) (x : ℂ) :
    actQ g (Finsupp.single m x) = Finsupp.single ((g : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ m) x := by
  simp [actQ, Matrix.SpecialLinearGroup.toLin'_apply]

theorem omega_mulVec (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) (m n : Lat) :
    omega ((g : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ m) ((g : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ n) =
      omega m n := by
  have h := g.prop
  rw [Matrix.det_fin_two] at h
  simp only [omega, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  linear_combination (m 0 * n 1 - m 1 * n 0) * h

theorem actQ_mulQ (ħ : ℝ) (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) (a b : QTorus) :
    actQ g (mulQ ħ a b) = mulQ ħ (actQ g a) (actQ g b) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a a' ha ha' => simp [ha, ha']
  | single m x =>
  induction b using Finsupp.induction_linear with
  | zero => simp
  | add b b' hb hb' => simp [hb, hb']
  | single n y =>
    simp only [mulQ_single, actQ_single, Matrix.mulVec_add, tw, omega_mulVec]

theorem actQ_starQ (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) (a : QTorus) :
    actQ g (starQ a) = starQ (actQ g a) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a a' ha ha' => simp [ha, ha']
  | single m x => simp only [starQ_single, actQ_single, Matrix.mulVec_neg]

theorem actQ_mul (g h : Matrix.SpecialLinearGroup (Fin 2) ℤ) (a : QTorus) :
    actQ (g * h) a = actQ g (actQ h a) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a a' ha ha' => simp [ha, ha']
  | single m x =>
    simp only [actQ_single, Matrix.SpecialLinearGroup.coe_mul, Matrix.mulVec_mulVec]

theorem actQ_one (a : QTorus) : actQ 1 a = a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a a' ha ha' => simp [ha, ha']
  | single m x => simp only [actQ_single, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec]

/-- Points of the plane `ℝ²`, the universal cover of the torus `ℝ² / 2πℤ²` (a type synonym
carrying the action of `SL(2, ℤ)`). -/
abbrev Plane : Type := Fin 2 → ℝ

/-- `SL(2, ℤ)` acts on the plane by `x ↦ x g⁻¹` (row vectors), dual to the action on modes. -/
instance : MulAction (Matrix.SpecialLinearGroup (Fin 2) ℤ) Plane where
  smul g x := Matrix.vecMul (α := ℝ) x
    ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) g⁻¹ :
      Matrix.SpecialLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)
  one_smul x := by
    show Matrix.vecMul (α := ℝ) x _ = x
    rw [inv_one, map_one, Matrix.SpecialLinearGroup.coe_one]
    exact Matrix.vecMul_one (x : Fin 2 → ℝ)
  mul_smul g h x := by
    show Matrix.vecMul (α := ℝ) x _ = Matrix.vecMul (Matrix.vecMul (α := ℝ) x _) _
    rw [mul_inv_rev, map_mul, Matrix.SpecialLinearGroup.coe_mul]
    exact (Matrix.vecMul_vecMul (x : Fin 2 → ℝ) _ _).symm

theorem smul_plane_apply (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) (x : Plane) (i : Fin 2) :
    (g • x : Fin 2 → ℝ) i = ∑ j, (x : Fin 2 → ℝ) j * ((g⁻¹ : Matrix.SpecialLinearGroup _ ℤ) j i :
      ℝ) := rfl

/-- The pairing `m · x` of a mode with a point. -/
def pair (m : Lat) (x : Plane) : ℝ :=
  (m 0 : ℝ) * (x : Fin 2 → ℝ) 0 + (m 1 : ℝ) * (x : Fin 2 → ℝ) 1

/-- The character `e_m(x) = e^{i m·x}`. -/
def chi (m : Lat) (x : Plane) : ℂ := cexp ((pair m x : ℂ) * I)

/-- `ω`-free identities of the characters: `e_{m+n} = e_m e_n`. -/
theorem chi_add (m n : Lat) : chi (m + n) = chi m * chi n := by
  funext x
  simp only [chi, Pi.mul_apply, ← Complex.exp_add, pair, Pi.add_apply]
  congr 1
  push_cast
  ring

theorem chi_zero : chi 0 = 1 := by
  funext x
  simp [chi, pair]

theorem chi_neg (m : Lat) : chi (-m) = star (chi m) := by
  funext x
  simp only [chi, Pi.star_apply, star_def, ← Complex.exp_conj, map_mul, conj_ofReal, conj_I,
    pair, Pi.neg_apply]
  congr 1
  push_cast
  ring

theorem chi_mulVec (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) (m : Lat) (x : Plane) :
    chi ((g : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ m) x = chi m (g⁻¹ • x) := by
  simp only [chi, pair, smul_plane_apply, inv_inv, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  congr 2
  push_cast
  ring

/-- The characters as monoid homomorphisms on `Multiplicative ℝ²` (helper, for Dedekind). -/
def chiHom (m : Lat) : Multiplicative (Fin 2 → ℝ) →* ℂ where
  toFun x := chi m (Multiplicative.toAdd x)
  map_one' := by
    show chi m (0 : Fin 2 → ℝ) = 1
    simp [chi, pair]
  map_mul' x y := by
    show chi m (Multiplicative.toAdd x + Multiplicative.toAdd y : Fin 2 → ℝ) =
      chi m (Multiplicative.toAdd x) * chi m (Multiplicative.toAdd y)
    simp only [chi, ← Complex.exp_add, pair, Pi.add_apply]
    congr 1
    push_cast
    ring

theorem chiHom_injective : Function.Injective chiHom := by
  intro m n h
  by_contra hmn
  have hd : ∃ i, m i ≠ n i := by
    by_contra h'
    push Not at h'
    exact hmn (funext h')
  obtain ⟨i, hi⟩ := hd
  have hi' : ((m i - n i : ℤ) : ℝ) ≠ 0 := by exact_mod_cast sub_ne_zero.2 hi
  let x : Fin 2 → ℝ := Pi.single i (Real.pi / ((m i - n i : ℤ) : ℝ))
  have hx : pair m x = pair n x + Real.pi := by
    fin_cases i <;> simp [x, pair] at hi' ⊢ <;> field_simp <;> ring
  have h1 := DFunLike.congr_fun h (Multiplicative.ofAdd x)
  simp only [chiHom, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, chi, hx] at h1
  push_cast at h1
  rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I] at h1
  have : cexp ((pair n x : ℂ) * I) * 2 = 0 := by linear_combination -h1
  simp at this

theorem chi_linearIndependent : LinearIndependent ℂ chi := by
  have h := (linearIndependent_monoidHom (Multiplicative (Fin 2 → ℝ)) ℂ).comp chiHom
    chiHom_injective
  have hf : Function.Injective (LinearMap.funLeft ℂ ℂ
      (fun x : Plane => Multiplicative.ofAdd (x : Fin 2 → ℝ))) :=
    LinearMap.funLeft_injective_of_surjective _ _ _ fun y => ⟨Multiplicative.toAdd y, rfl⟩
  exact h.map' _ (LinearMap.ker_eq_bot.2 hf)

/-- The Fourier map `V → (ℝ² → ℂ)`, `e_m ↦ e^{i m·x}`. -/
def fourier : QTorus →ₗ[ℂ] Plane → ℂ := Finsupp.linearCombination ℂ chi

theorem fourier_single (m : Lat) (x : ℂ) : fourier (Finsupp.single m x) = x • chi m := by
  simp [fourier, Finsupp.linearCombination_single]

theorem fourier_mulQ_zero (a b : QTorus) : fourier (mulQ 0 a b) = fourier a * fourier b := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a a' ha ha' => simp [ha, ha', add_mul]
  | single m x =>
  induction b using Finsupp.induction_linear with
  | zero => simp
  | add b b' hb hb' => simp [hb, hb', mul_add]
  | single n y =>
    rw [mulQ_single, fourier_single, fourier_single, fourier_single, chi_add]
    simp only [tw, mul_zero, zero_mul, ofReal_zero, Complex.exp_zero, mul_one]
    rw [smul_mul_smul_comm]

theorem fourier_one : fourier (Finsupp.single 0 1) = 1 := by
  rw [fourier_single, chi_zero, one_smul]

theorem fourier_starQ (a : QTorus) : fourier (starQ a) = star (fourier a) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a a' ha ha' => simp [ha, ha']
  | single m x =>
    rw [starQ_single, fourier_single, fourier_single, chi_neg, star_smul]
    rfl

/-- The trigonometric polynomials on the plane (functions on the torus): the range of
`fourier`, a ∗-subalgebra of `ℝ² → ℂ`. -/
def torusFunctions : StarSubalgebra ℂ (Plane → ℂ) where
  carrier := Set.range fourier
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨mulQ 0 a b, fourier_mulQ_zero a b⟩
  one_mem' := ⟨_, fourier_one⟩
  add_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, map_add _ a b⟩
  zero_mem' := ⟨0, map_zero _⟩
  algebraMap_mem' c := ⟨Finsupp.single 0 c, by
    rw [fourier_single, chi_zero, Algebra.algebraMap_eq_smul_one]⟩
  star_mem' := by
    rintro _ ⟨a, rfl⟩
    exact ⟨starQ a, fourier_starQ a⟩

/-- `fourier` into `torusFunctions`. -/
def classicalMap : QTorus →ₗ[ℂ] torusFunctions where
  toFun v := ⟨fourier v, v, rfl⟩
  map_add' a b := Subtype.ext (map_add fourier a b)
  map_smul' c a := Subtype.ext (map_smul fourier c a)

/-- `A_0 ≅ F`: the Fourier isomorphism of `V` with the trigonometric polynomials. -/
def classicalEquiv : QTorus ≃ₗ[ℂ] torusFunctions :=
  LinearEquiv.ofBijective classicalMap
    ⟨fun _ _ h => chi_linearIndependent (congrArg Subtype.val h),
      fun ⟨_, a, rfl⟩ => ⟨a, rfl⟩⟩

theorem classicalEquiv_coe (a : QTorus) : (classicalEquiv a : Plane → ℂ) = fourier a := rfl

theorem classicalEquiv_mul (a b : QTorus) :
    classicalEquiv (mulQ 0 a b) = classicalEquiv a * classicalEquiv b :=
  Subtype.ext (fourier_mulQ_zero a b)

/-- The Poisson bracket of the torus on `F`, transported from `{e_m, e_n} = ω(m, n) e_{m+n}`:
the bracket of the invariant symplectic form (`{e_m, e_n}` of `dx₀ ∧ dx₁`, up to sign). -/
def torusPoisson : PoissonAlgebra ℂ torusFunctions where
  bracket := (brQ.compr₂ classicalEquiv.toLinearMap).compl₁₂ classicalEquiv.symm.toLinearMap
    classicalEquiv.symm.toLinearMap
  bracket_self a := by simp [brQ_self]
  jacobi a b c := by
    simp only [LinearMap.compl₁₂_apply, LinearMap.compr₂_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply]
    rw [← map_add, brQ_jacobi]
  leibniz a b c := by
    obtain ⟨b, rfl⟩ := classicalEquiv.surjective b
    obtain ⟨c, rfl⟩ := classicalEquiv.surjective c
    simp only [LinearMap.compl₁₂_apply, LinearMap.compr₂_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply, ← classicalEquiv_mul]
    rw [← map_add, brQ_leibniz]

theorem fourier_actQ (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) (a : QTorus) (x : Plane) :
    fourier (actQ g a) x = fourier a (g⁻¹ • x) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a a' ha ha' => simp [ha, ha']
  | single m y =>
    rw [actQ_single, fourier_single, fourier_single, Pi.smul_apply, Pi.smul_apply, chi_mulVec]

/-- The model: the noncommutative torus, the `SL(2, ℤ)`-equivariant deformation quantization of
the symplectic torus `ℝ² / 2πℤ²` (trigonometric polynomials, bracket `{e_m, e_n} = ω(m,n) e_{m+n}`):
`e_m ⋆_ħ e_n = e^{πiħ ω(m,n)} e_{m+n}`, `e_m^* = e_{-m}`, `g · e_m = e_{g m}` — the mapping class
group of the once-punctured torus acting on its quantum torus.
Compare Rieffel's noncommutative torus as a strict deformation quantization of the torus
(frohman-gelca-torus, §3, pp. 3-4). -/
def noncommutativeTorus :
    EquivariantDeformationQuantization (Matrix.SpecialLinearGroup (Fin 2) ℤ) torusFunctions
      torusPoisson QTorus where
  mul := mulQ
  one := Finsupp.single 0 1
  star _ := starQ
  mul_assoc ħ _ := mulQ_assoc ħ
  one_mul_one ħ _ := mulQ_one ħ
  star_star _ _ := starQ_starQ
  star_mul ħ _ := starQ_mulQ ħ
  smooth ℓ a b := (contDiff_mulQ ℓ a b).contDiffOn
  act _ := actQ
  act_mul ħ _ := actQ_mulQ ħ
  act_star _ _ := actQ_starQ
  act_one ħ _ := ⟨_, _, (mulQ_one ħ _).1, (mulQ_one ħ _).1, fun a => by
    rw [actQ_one, (mulQ_one ħ a).1, (mulQ_one ħ a).2]⟩
  act_mul_act ħ _ g h := ⟨_, _, (mulQ_one ħ _).1, (mulQ_one ħ _).1, fun a => by
    rw [actQ_mul, (mulQ_one ħ _).1, (mulQ_one ħ _).2]⟩
  classical := classicalEquiv
  classical_mul := classicalEquiv_mul
  classical_one := Subtype.ext fourier_one
  classical_star a := Subtype.ext (fourier_starQ a)
  classical_act g a x := fourier_actQ g a x
  bracket ℓ a b := by
    simpa [torusPoisson] using tendsto_bracket ℓ a b

end QT.Witnesses.Skein.Teichmuller.ChekhovFock.Graph
