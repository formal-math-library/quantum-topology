import Canon.Lemmas.ComplementaryLemmas.CutSurface.SignedVector
import Canon.Lemmas.ComplementaryLemmas.CutSurface.Winding
import Canon.Lemmas.ComplementaryLemmas.CyclicSet.PuncturedTorusAxis
import Canon.Skein.Teichmuller.FockGoncharov.CyclicSet
import Canon.Skein.Teichmuller.FockGoncharov.PositiveConfiguration.Sanity
import Canon.Skein.Teichmuller.Higher.Completion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Order.Circular.ZMod
import Mathlib.Topology.Category.TopCat.Limits.Basic

noncomputable section

namespace HigherTeichmuller.Sanity

open Set Filter Topology CategoryTheory MulAction HigherTeichmuller
open scoped Manifold NNReal

universe u

/-- The holes are ends of the surface: the circles around a hole leave every compact set. -/
theorem exists_forall_collar_notMem (S' : CutSurface.{u}) (j : S'.Hole) {K : Set S'.carrier}
    (hK : IsCompact K) : ∃ r₀ : ℝ≥0, ∀ (z : Circle) (r : ℝ≥0), r₀ < r → S'.collar j (z, r) ∉ K := by
  have h1 : IsCompact ((fun x : Circle × ℝ≥0 => S'.collar j x) ⁻¹' K) :=
    (S'.isClosedEmbedding_collar.comp (.sigmaMk (i := j))).isCompact_preimage hK
  obtain ⟨r₀, h⟩ := (h1.image continuous_snd).bddAbove
  exact ⟨r₀, fun z r hr hz => (h ⟨(z, r), hz, rfl⟩).not_gt hr⟩

/-- A compact surface has no holes. -/
theorem isEmpty_hole (S' : CutSurface.{u}) [CompactSpace S'.carrier] : IsEmpty S'.Hole :=
  ⟨fun j => by
    obtain ⟨r₀, h⟩ := exists_forall_collar_notMem S' j isCompact_univ
    exact h 1 (r₀ + 1) (by simp) (mem_univ _)⟩

/-- All ends of the surface are holes: a surface without holes is compact. -/
theorem compactSpace_of_isEmpty_hole (S' : CutSurface.{u}) [IsEmpty S'.Hole] :
    CompactSpace S'.carrier :=
  ⟨by simpa using S'.isCompact_core⟩

/-- There are finitely many holes. -/
theorem finite_hole (S' : CutSurface.{u}) : Finite S'.Hole := by
  have h := S'.isClosedEmbedding_collar.isCompact_preimage S'.isCompact_core
  obtain ⟨t, ht⟩ := h.elim_finite_subcover (fun j => range (Sigma.mk j))
    (fun j => isOpen_range_sigmaMk) fun x _ => mem_iUnion.2 ⟨x.1, x.2, rfl⟩
  refine Set.finite_univ_iff.1 (t.finite_toSet.subset fun j _ => ?_)
  have hj : (⟨j, (1, 0)⟩ : Σ _ : S'.Hole, Circle × ℝ≥0) ∈
      (fun x : Σ _ : S'.Hole, Circle × ℝ≥0 => S'.collar x.1 x.2) ⁻¹'
        (⋃ j, S'.collar j '' {x | 0 < x.2})ᶜ := by
    intro hm
    obtain ⟨i, x, hx, e⟩ := mem_iUnion.1 hm
    have := S'.isClosedEmbedding_collar.injective (a₁ := ⟨i, x⟩) (a₂ := ⟨j, (1, 0)⟩) e
    obtain rfl : i = j := congrArg Sigma.fst this
    obtain rfl : x = (1, 0) := eq_of_heq (Sigma.mk.inj this).2
    exact absurd hx (lt_irrefl (0 : ℝ≥0))
  obtain ⟨i, hi, y, hy⟩ := mem_iUnion₂.1 (ht hj)
  obtain rfl : i = j := congrArg Sigma.fst hy
  exact hi

/-- Unitriangular matrices are unipotent. -/
theorem isUnipotent_of_val_eq {g : GL (Fin 2) ℂ} {a : ℂ}
    (h : (g : Matrix (Fin 2) (Fin 2) ℂ) = !![1, a; 0, 1]) : g.IsUnipotent := by
  refine ⟨2, ?_⟩
  rw [h]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_two]

/-- A conjugate of a unipotent matrix is unipotent. -/
theorem isUnipotent_conj {m : ℕ} {K : Type*} [Field K] {g : GL (Fin m) K} (h : GL (Fin m) K)
    (hg : g.IsUnipotent) : (h * g * h⁻¹).IsUnipotent := by
  obtain ⟨n, hn⟩ := hg
  refine ⟨n, ?_⟩
  have key : ((h * g * h⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) - 1 =
      (h : Matrix (Fin m) (Fin m) K) * ((g : Matrix (Fin m) (Fin m) K) - 1) *
        ((h⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) := by
    rw [mul_sub, sub_mul, mul_one, ← Units.val_mul, ← Units.val_mul, ← Units.val_mul, mul_inv_cancel,
      Units.val_one]
  rw [key, Units.conj_pow, hn, mul_zero, zero_mul]

/-- A change of basis moves the flags: a framed local system with flags `β_j` is isomorphic to one with
flags `g β_j`. -/
theorem exists_isIso_smul {S' : CutSurface.{u}} {m : ℕ} {K : Type*} [Field K]
    {G : Subgroup (GL (Fin m) K)} {B : Type*} [MulAction G B] (a : UnipotentFramedLocalSystem S' G B)
    (g : G) : ∃ b : UnipotentFramedLocalSystem S' G B, a.IsIso b ∧
      ∀ j, b.framing j = g • a.framing j := by
  have h {x y : S'.carrier} (γ : Path x y) :
      monodromy (a.ρ ⋙ SingleObj.mapHom _ _ (MulAut.conj g).toMonoidHom) γ =
        g * monodromy a.ρ γ * g⁻¹ := rfl
  refine ⟨⟨a.ρ ⋙ SingleObj.mapHom _ _ (MulAut.conj g).toMonoidHom, fun j => g • a.framing j,
    fun j => ?_, fun j hj => ?_⟩, ⟨fun _ => g, fun x y γ => h γ, fun _ => rfl⟩, fun _ => rfl⟩
  · rw [h, mul_smul, inv_smul_smul, mul_smul, a.framing_fixed]
  · rw [h]
    exact isUnipotent_conj _ (a.isUnipotent j hj)

/-- A local system that is trivialised at the holes has no monodromy around them: the flag at a hole is
fixed by the monodromy. -/
theorem monodromy_eq_one_of_framing {S' : CutSurface.{u}} {m : ℕ} {K : Type*} [Field K]
    {G : Subgroup (GL (Fin m) K)} (F : UnipotentFramedLocalSystem S' G G) (j : S'.Hole) :
    monodromy F.ρ (S'.peripheral j) = 1 :=
  mul_eq_right.1 (F.framing_fixed j)

/-- A twisted local system is not constant, unless `s_G = 1`: it sees the circles in the fibres. -/
theorem eq_one_of_forall_monodromy_eq_one {S' : CutSurface.{u}} {m : ℕ} {K : Type*} [Field K]
    {G : Subgroup (GL (Fin m) K)} {A : Type*} [MulAction G A] {s : G}
    (F : UnipotentDecoratedLocalSystem S' G A s) (v : S'.tangent)
    (h : ∀ (x y : S'.tangent) (γ : Path x y), monodromy F.ρ γ = 1) : s = 1 := by
  let w : ℂ := v.1.2
  have hw : w ≠ 0 := v.2
  rw [← F.twisted v (show ℂ from Complex.I * w), h]
  refine LinearIndependent.pair_iff.2 fun a b hab => ?_
  have hab' : ((a : ℂ) + b * Complex.I) * w = 0 := by
    have e : a • w + b • (Complex.I * w) = 0 := hab
    rw [Complex.real_smul, Complex.real_smul] at e
    linear_combination e
  have h0 := (mul_eq_zero.1 hab').resolve_right hw
  exact ⟨by simpa using congrArg Complex.re h0, by simpa using congrArg Complex.im h0⟩

section Annulus

open ComplementaryLemmas.Annulus Manifold.PuncturedTangentBundle

/-- `exp(π i b) [[1, a], [0, 1]]`. -/
def upperMat (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Complex.exp (Real.pi * Complex.I * b) • !![1, (a : ℂ); 0, 1]

theorem upperMat_mul (a b a' b' : ℝ) :
    upperMat a b * upperMat a' b' = upperMat (a + a') (b + b') := by
  simp only [upperMat, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.exp_add]
  congr 1
  · congr 1; push_cast; ring
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]; ring

theorem upperMat_zero_zero : upperMat 0 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [upperMat]

/-- `(a, b) ↦ exp(π i b) [[1, a], [0, 1]]`, a homomorphism `ℝ² → GL₂(ℂ)`. -/
def upperHom : Multiplicative ℝ × Multiplicative ℝ →* GL (Fin 2) ℂ where
  toFun w := ⟨upperMat w.1.toAdd w.2.toAdd, upperMat (-w.1.toAdd) (-w.2.toAdd),
    by rw [upperMat_mul, add_neg_cancel, add_neg_cancel, upperMat_zero_zero],
    by rw [upperMat_mul, neg_add_cancel, neg_add_cancel, upperMat_zero_zero]⟩
  map_one' := Units.ext upperMat_zero_zero
  map_mul' w w' := Units.ext (by simp [upperMat_mul])

/-- The group `GL₂(ℂ)`, as a subgroup of itself. -/
abbrev G2 : Subgroup (GL (Fin 2) ℂ) := ⊤

/-- `upperHom` with values in `G2`. -/
def upperHom' : Multiplicative ℝ × Multiplicative ℝ →* G2 :=
  upperHom.codRestrict G2 fun _ => Subgroup.mem_top _

/-- The matrix of an element of `G2`. -/
abbrev mat (g : G2) : Matrix (Fin 2) (Fin 2) ℂ := ((g : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)

theorem inv_entries {g : GL (Fin 2) ℂ} (h : (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0) :
    ((g⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 ∧
      ((g⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0
        = 1 ∧
      ((g⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 1 1 * (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1
        = 1 := by
  have e00 := congrFun (congrFun (Units.inv_mul g) 0) 0
  have e10 := congrFun (congrFun (Units.inv_mul g) 1) 0
  have e11 := congrFun (congrFun (Units.inv_mul g) 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, h, mul_zero, add_zero, Matrix.one_apply_eq,
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)] at e00 e10 e11
  have hg : (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 ≠ 0 := right_ne_zero_of_mul_eq_one e00
  have h10 : ((g⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 :=
    (mul_eq_zero.1 e10).resolve_right hg
  exact ⟨h10, e00, by simpa [h10] using e11⟩

/-- The stabiliser of the flag `⟨e₁⟩`. -/
def borel : Subgroup G2 where
  carrier := {g | mat g 1 0 = 0}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    simp [mat, Matrix.mul_apply, Fin.sum_univ_two, ha, hb]
  one_mem' := by simp [mat]
  inv_mem' {g} h := (inv_entries (g := (g : GL (Fin 2) ℂ)) h).1

/-- The unipotent radical `U` of `borel`: upper unitriangular matrices. -/
def unipotentRadical : Subgroup G2 where
  carrier := {g | mat g 1 0 = 0 ∧ mat g 0 0 = 1 ∧ mat g 1 1 = 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    simp [mat, Matrix.mul_apply, Fin.sum_univ_two, ha, hb]
  one_mem' := by simp [mat]
  inv_mem' {g} h := by
    obtain ⟨h1, h2, h3⟩ := inv_entries (g := (g : GL (Fin 2) ℂ)) h.1
    simp only [h.2.1, h.2.2, mul_one] at h2 h3
    exact ⟨h1, h2, h3⟩

theorem upperHom'_mem_borel (w : Multiplicative ℝ × Multiplicative ℝ) : upperHom' w ∈ borel := by
  change (upperMat _ _) 1 0 = 0
  simp [upperMat]

theorem upperHom'_mem_unipotentRadical (a : Multiplicative ℝ) :
    upperHom' (a, 1) ∈ unipotentRadical := by
  refine ⟨upperHom'_mem_borel _, ?_, ?_⟩ <;> change (upperMat _ _) _ _ = 1 <;> simp [upperMat]

theorem isUnipotent_upperHom (a : Multiplicative ℝ) : (upperHom (a, 1)).IsUnipotent :=
  ⟨2, by
    change (upperMat _ _ - 1) ^ 2 = 0
    ext i j
    fin_cases i <;> fin_cases j <;> simp [upperMat, sq, Matrix.mul_apply, Fin.sum_univ_two]⟩

/-- `s_G = −1 ∈ GL₂(ℂ)`. -/
def sG : G2 := ⟨-1, Subgroup.mem_top _⟩

theorem exp_pi_mul_odd (n : ℤ) :
    Complex.exp (Real.pi * Complex.I * ((2 * n + 1 : ℝ) : ℂ)) = -1 := by
  have h : (Real.pi * Complex.I * ((2 * n + 1 : ℝ) : ℂ) : ℂ) =
      Real.pi * Complex.I + n * (2 * Real.pi * Complex.I) := by push_cast; ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_pi_mul_I]

theorem upperHom'_fibre (n : ℤ) : upperHom' (.ofAdd 0, .ofAdd (2 * n + 1)) = sG := by
  refine Subtype.ext (Units.ext ?_)
  change upperMat 0 (2 * n + 1) = -1
  rw [upperMat, exp_pi_mul_odd]
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem smul_mk_one {H : Type*} [Group H] {K : Subgroup H} {g : H} (hg : g ∈ K) :
    g • (QuotientGroup.mk 1 : H ⧸ K) = QuotientGroup.mk 1 := by
  rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, QuotientGroup.eq]
  simpa using K.inv_mem hg

/-- The annulus, as the punctured plane `ℂˣ`: a surface with two holes, at the origin and at
infinity, with `P` selecting the `l`-boundary ones. -/
def annulusCut (P : Bool → Prop) : CutSurface.{0} where
  carrier := ℂˣ
  Hole := Bool
  IsLBoundary := P
  collar := collar
  isClosedEmbedding_collar := isClosedEmbedding_collar
  isCompact_core := isCompact_core
  contMDiff_collar := contMDiff_collar
  mfderiv_collar_ne_zero := mfderiv_collar_ne_zero

/-- The annulus is a surface with two holes. -/
theorem exists_card_hole_eq_two : ∃ S' : CutSurface.{0}, Nat.card S'.Hole = 2 :=
  ⟨annulusCut fun _ => True, by
    change Nat.card Bool = 2
    simp⟩

/-- The angle of the foot point of a nonzero tangent vector of the punctured plane. -/
def footAngle : C(Manifold.PuncturedTangentBundle 𝓘(ℝ, ℂ) ℂˣ, Circ) := coreAngle.comp proj

/-- The angle from the radial direction to a nonzero tangent vector of the punctured plane. -/
def frameAngle : C(Manifold.PuncturedTangentBundle 𝓘(ℝ, ℂ) ℂˣ, Circ) :=
  turn.comp (direction 𝓘(ℝ, ℂ) ℂˣ) - footAngle

variable {P : Bool → Prop}

theorem peripheralLift_annulusCut (b : Bool) :
    ComplementaryLemmas.peripheralLift (annulusCut P) b =
      tangentLift (I := 𝓘(ℝ, ℂ)) (unitsCircleThrough (radius (height b 0)))
        (contMDiff_unitsCircleThrough _) (mfderiv_unitsCircleThrough_ne_zero _) := rfl

/-- The peripheral loops of the annulus wind once around the origin. -/
theorem windNum_footAngle_loop (b : Bool) :
    windNum (.mk (((annulusCut P).loop b).map footAngle.continuous)) = 1 := by
  refine (windNum_loop _ ⟨fun t => t + angleLift (coreAngle (radius (height b 0))), by fun_prop⟩
    fun t => ?_).trans (by simp)
  change ((t + angleLift (coreAngle (radius (height b 0))) : ℝ) : Circ) =
    coreAngle (unitsCircleThrough (radius (height b 0)) (Circle.exp (2 * Real.pi * t)))
  rw [coreAngle_unitsCircleThrough, turn_exp, AddCircle.coe_add, coe_angleLift]

/-- Their velocity keeps its angle to the radial direction. -/
theorem windNum_frameAngle_loop (b : Bool) :
    windNum (.mk (((annulusCut P).loop b).map frameAngle.continuous)) = 0 := by
  let i : Circle := ⟨Complex.I, by simp [Submonoid.unitSphere]⟩
  have h : ∀ z, frameAngle (ComplementaryLemmas.peripheralLift (annulusCut P) b z) = turn i := fun z => by
    set u := radius (height b 0)
    have hd : direction 𝓘(ℝ, ℂ) ℂˣ (tangentLift (I := 𝓘(ℝ, ℂ)) (unitsCircleThrough u)
        (contMDiff_unitsCircleThrough u) (mfderiv_unitsCircleThrough_ne_zero u) z) =
        i * unitsDirection (unitsCircleThrough u z) := by
      apply Circle.ext
      rw [coe_direction, vector_tangentLift_unitsCircleThrough, Circle.coe_mul]
      change (u : ℂ) * z * Complex.I / ((‖(u : ℂ) * z * Complex.I‖ : ℝ) : ℂ) =
        Complex.I * ((u : ℂ) * z / ((‖(u : ℂ) * z‖ : ℝ) : ℂ))
      rw [norm_mul, Complex.norm_I, mul_one]
      ring
    refine (congrArg (fun w => turn w - turn (unitsDirection (unitsCircleThrough u z))) hd).trans ?_
    rw [turn_mul, add_sub_cancel_right]
  exact windNum_eq_zero _ fun t => (h _).trans (h 1).symm

/-- The circle in a fibre turns an odd number of times (once, in one of the two directions). -/
theorem exists_windNum_frameAngle_fibreCircle (v : Manifold.PuncturedTangentBundle 𝓘(ℝ, ℂ) ℂˣ)
    (e : TangentSpace 𝓘(ℝ, ℂ) v.1.1) (h : LinearIndependent ℝ ![v.1.2, e]) :
    ∃ n : ℤ, windNum (.mk ((FundamentalGroup.circleLoop (Surface.fibreCircle v e h)).map
      frameAngle.continuous)) = 2 * n + 1 := by
  refine exists_windNum_eq_odd _ fun s t hst => ?_
  have ht : Circle.exp (2 * Real.pi * t) = -Circle.exp (2 * Real.pi * s) := by
    have : 2 * Real.pi * (t : ℝ) = 2 * Real.pi * s + Real.pi := by rw [hst]; ring
    rw [this, Circle.exp_add]
    apply Circle.ext
    simp
  change turn (direction 𝓘(ℝ, ℂ) ℂˣ (Surface.fibreCircle v e h (Circle.exp (2 * Real.pi * t)))) -
      coreAngle v.1.1 = turn (direction 𝓘(ℝ, ℂ) ℂˣ
        (Surface.fibreCircle v e h (Circle.exp (2 * Real.pi * s)))) - coreAngle v.1.1 + _
  rw [ht, Surface.direction_fibreCircle_neg, turn_neg]
  abel

theorem windNum_footAngle_fibreCircle (v : Manifold.PuncturedTangentBundle 𝓘(ℝ, ℂ) ℂˣ)
    (e : TangentSpace 𝓘(ℝ, ℂ) v.1.1) (h : LinearIndependent ℝ ![v.1.2, e]) :
    windNum (.mk ((FundamentalGroup.circleLoop (Surface.fibreCircle v e h)).map
      footAngle.continuous)) = 0 :=
  windNum_eq_zero _ fun _ => rfl

/-- The local system `γ ↦ [[1, w(γ)], [0, 1]]`, `w` the winding number around the core. -/
def annulusLocalSystem (P : Bool → Prop) :
    FundamentalGroupoid (annulusCut P).carrier ⥤ SingleObj G2 :=
  windFunctor coreAngle ⋙ SingleObj.mapHom _ _ (upperHom'.comp (MonoidHom.inl _ _))

/-- The framed unipotent local system with monodromy `[[1, 1], [0, 1]]` around the two ends and the
flag `⟨e₁⟩` at both. -/
def annulusFramed (P : Bool → Prop) :
    UnipotentFramedLocalSystem (annulusCut P) G2 (G2 ⧸ borel) where
  ρ := annulusLocalSystem P
  framing _ := QuotientGroup.mk 1
  framing_fixed _ := smul_mk_one (upperHom'_mem_borel _)
  isUnipotent _ _ := isUnipotent_upperHom _

/-- The monodromy of `annulusFramed` around each end is the parabolic `[[1, 1], [0, 1]]`. -/
theorem monodromy_annulusFramed_core (P : Bool → Prop) (b : Bool) :
    monodromy (annulusFramed P).ρ ((annulusCut P).peripheral b) = upperHom' (.ofAdd 1, 1) := by
  change upperHom' (.ofAdd (windNum (.mk (((annulusCut P).loop b).map footAngle.continuous))), 1) = _
  rw [windNum_footAngle_loop]

/-- The twisted local system on the nonzero tangent vectors: `γ ↦ exp(π i w₂) [[1, w₁], [0, 1]]`,
`w₁` the winding around the core, `w₂` the winding of the vector against the radial direction. -/
def annulusTwisted (P : Bool → Prop) :
    FundamentalGroupoid (annulusCut P).tangent ⥤ SingleObj G2 :=
  windPairFunctor footAngle frameAngle ⋙ SingleObj.mapHom _ _ upperHom'

theorem monodromy_annulusTwisted {P : Bool → Prop} {x y : (annulusCut P).tangent}
    (γ : Path x y) : monodromy (annulusTwisted P) γ =
      upperHom' (.ofAdd (windNum (.mk (γ.map footAngle.continuous))),
        .ofAdd (windNum (.mk (γ.map frameAngle.continuous)))) :=
  rfl

/-- The monodromy of `annulusTwisted` along the tangential lift of each end is the parabolic
`[[1, 1], [0, 1]]`. -/
theorem monodromy_annulusTwisted_loop (P : Bool → Prop) (b : Bool) :
    monodromy (annulusTwisted P) ((annulusCut P).loop b) = upperHom' (.ofAdd 1, 1) := by
  rw [monodromy_annulusTwisted, windNum_footAngle_loop, windNum_frameAngle_loop]
  rfl

/-- The decorated twisted unipotent local system: monodromy `s = −1` around each fibre,
`[[1, 1], [0, 1]]` along the tangential lifts of the ends, decoration `[1] ∈ GL₂/U` at each end
inherited from the surface. -/
def annulusDecorated (P : Bool → Prop) :
    UnipotentDecoratedLocalSystem (annulusCut P) G2 (G2 ⧸ unipotentRadical) sG where
  ρ := annulusTwisted P
  twisted v e h := by
    obtain ⟨n, hn⟩ := exists_windNum_frameAngle_fibreCircle v e h
    exact (congrArg upperHom' (Prod.ext
      (congrArg Multiplicative.ofAdd (windNum_footAngle_fibreCircle v e h))
      (congrArg Multiplicative.ofAdd hn))).trans (upperHom'_fibre n)
  decoration _ := QuotientGroup.mk 1
  decoration_fixed j :=
    (congrArg (· • (QuotientGroup.mk 1 : G2 ⧸ unipotentRadical))
      (monodromy_annulusTwisted_loop P j.1)).trans
        (smul_mk_one (upperHom'_mem_unipotentRadical (.ofAdd 1)))
  isUnipotent j _ :=
    (congrArg (fun g : G2 => (g : GL (Fin 2) ℂ).IsUnipotent)
      (monodromy_annulusTwisted_loop P j)).mpr (isUnipotent_upperHom (.ofAdd 1))

/-- `t ↦ diag(eᵗ, 1)`, a homomorphism `ℝ → GL₂(ℂ)`. -/
def expDiag : Multiplicative ℝ →* G2 where
  toFun t := ⟨⟨Matrix.diagonal ![(Real.exp t.toAdd : ℂ), 1],
    Matrix.diagonal ![(Real.exp (-t.toAdd) : ℂ), 1], by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; ext i; fin_cases i <;> simp [← Complex.exp_add], by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; ext i; fin_cases i <;> simp [← Complex.exp_add]⟩,
    Subgroup.mem_top _⟩
  map_one' := by
    refine Subtype.ext (Units.ext ?_)
    change Matrix.diagonal _ = 1
    rw [← Matrix.diagonal_one]; congr 1; ext i; fin_cases i <;> simp
  map_mul' a b := by
    refine Subtype.ext (Units.ext ?_)
    change Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
    rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i
    fin_cases i <;> simp [Complex.exp_add]

/-- The local system `γ ↦ diag(e^{w(γ)}, 1)` on the annulus, `w` the winding around the core. -/
def expLocalSystem (P : Bool → Prop) : FundamentalGroupoid (annulusCut P).carrier ⥤ SingleObj G2 :=
  windFunctor coreAngle ⋙ SingleObj.mapHom _ _ expDiag

theorem monodromy_expLocalSystem_core (P : Bool → Prop) :
    monodromy (expLocalSystem P) ((annulusCut P).peripheral true) = expDiag (.ofAdd 1) :=
  congrArg (fun w : ℝ => expDiag (.ofAdd w)) (windNum_footAngle_loop true)

/-- `diag(e, 1)` is not unipotent. -/
theorem not_isUnipotent_diag_exp_one :
    ¬Matrix.GeneralLinearGroup.IsUnipotent (((expDiag (.ofAdd 1) : G2) : GL (Fin 2) ℂ)) := by
  rintro ⟨k, hk⟩
  change (Matrix.diagonal ![(Real.exp 1 : ℂ), 1] - 1) ^ k = 0 at hk
  rw [← Matrix.diagonal_one, Matrix.diagonal_sub, Matrix.diagonal_pow] at hk
  have h0 := congrFun (congrFun hk 0) 0
  simp only [Matrix.diagonal_apply_eq, Pi.pow_apply,
    Matrix.zero_apply, Matrix.cons_val_zero] at h0
  have h1 : (Real.exp 1 : ℂ) = 1 := sub_eq_zero.1 (pow_eq_zero_iff'.1 h0).1
  exact one_ne_zero (Real.exp_eq_one_iff 1 |>.1 (Complex.ofReal_eq_one.1 h1))

/-- On the annulus with both ends `l`-boundary components, the local system with monodromy
`diag(e, 1)` (not unipotent) around an end carries no unipotent framed structure. -/
theorem not_exists_unipotentFramed_expLocalSystem (B : Type) [MulAction G2 B] :
    ¬∃ F : UnipotentFramedLocalSystem (annulusCut fun _ => True) G2 B,
      F.ρ = expLocalSystem fun _ => True := by
  rintro ⟨F, hF⟩
  have h := F.isUnipotent true trivial
  rw [hF, monodromy_expLocalSystem_core] at h
  exact not_isUnipotent_diag_exp_one h

/-- The permutation matrix `w = [[0, 1], [1, 0]]`; `w B` is the flag `⟨e₂⟩`. -/
def swapMat : G2 :=
  ⟨⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two], by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩,
    Subgroup.mem_top _⟩

theorem swapMat_inv : swapMat⁻¹ = swapMat := inv_eq_of_mul_eq_one_right (Subtype.ext (Units.ext (by
  change !![(0 : ℂ), 1; 1, 0] * !![0, 1; 1, 0] = 1
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])))

/-- `w⁻¹ [[1, 1], [0, 1]] w = [[1, 0], [1, 1]]` is not upper triangular. -/
theorem conj_swapMat_not_mem_borel :
    (swapMat * (upperHom' (.ofAdd 1, 1))⁻¹ * swapMat)⁻¹ ∉ borel := by
  intro h
  rw [mul_inv_rev, mul_inv_rev, inv_inv, swapMat_inv, ← mul_assoc] at h
  change mat (swapMat * upperHom' (.ofAdd 1, 1) * swapMat) 1 0 = 0 at h
  simp [mat, swapMat, upperHom', upperHom, upperMat, Matrix.mul_apply, Fin.sum_univ_two] at h

/-- With the parabolic monodromy `[[1, 1], [0, 1]]` around an end of the annulus, the flag `⟨e₂⟩`
is not fixed, so it is not a framing. -/
theorem not_exists_unipotentFramed_swap_flag (P : Bool → Prop) :
    ¬∃ F : UnipotentFramedLocalSystem (annulusCut P) G2 (G2 ⧸ borel),
      F.ρ = annulusLocalSystem P ∧ F.framing true = QuotientGroup.mk swapMat := by
  rintro ⟨F, hρ, hf⟩
  have h := F.framing_fixed true
  rw [hρ, hf, show monodromy (annulusLocalSystem P) ((annulusCut P).peripheral true) = _ from
    monodromy_annulusFramed_core P true, MulAction.Quotient.smul_mk, smul_eq_mul,
    QuotientGroup.eq, mul_inv_rev, swapMat_inv] at h
  exact conj_swapMat_not_mem_borel (borel.inv_mem h)

/-- With both ends of the annulus inherited from the surface, the twisted local system
`annulusTwisted` is decorated by `U ∈ GL₂/U` at the end `true` (`annulusDecorated`), but not by
`w U`: the tangential-lift monodromy `[[1, 1], [0, 1]]` does not fix it. -/
theorem unipotentDecorated_annulusTwisted_decoration :
    (∃ F : UnipotentDecoratedLocalSystem (annulusCut fun _ => False) G2 (G2 ⧸ unipotentRadical) sG,
      F.ρ = annulusTwisted _ ∧ F.decoration ⟨true, not_false⟩ = QuotientGroup.mk 1) ∧
    ¬∃ F : UnipotentDecoratedLocalSystem (annulusCut fun _ => False) G2 (G2 ⧸ unipotentRadical) sG,
      F.ρ = annulusTwisted _ ∧ F.decoration ⟨true, not_false⟩ = QuotientGroup.mk swapMat := by
  refine ⟨⟨annulusDecorated _, rfl, rfl⟩, ?_⟩
  rintro ⟨F, hρ, hd⟩
  have h := F.decoration_fixed ⟨true, not_false⟩
  rw [hρ, hd, monodromy_annulusTwisted_loop, MulAction.Quotient.smul_mk, smul_eq_mul,
    QuotientGroup.eq, mul_inv_rev, swapMat_inv] at h
  exact conj_swapMat_not_mem_borel (unipotentRadical.inv_mem h).1

/-- `exp(π i b) diag(eᵃ, 1)`. -/
def twistExpMat (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Complex.exp (Real.pi * Complex.I * b) • Matrix.diagonal ![(Real.exp a : ℂ), 1]

theorem twistExpMat_mul (a b a' b' : ℝ) :
    twistExpMat a b * twistExpMat a' b' = twistExpMat (a + a') (b + b') := by
  simp only [twistExpMat, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.exp_add,
    Matrix.diagonal_mul_diagonal]
  congr 1
  · congr 1; push_cast; ring
  · congr 1; ext i; fin_cases i <;> simp [Real.exp_add]

theorem twistExpMat_zero_zero : twistExpMat 0 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [twistExpMat]

/-- `(a, b) ↦ exp(π i b) diag(eᵃ, 1)`, a homomorphism `ℝ² → GL₂(ℂ)`. -/
def twistExpHom : Multiplicative ℝ × Multiplicative ℝ →* G2 where
  toFun w := ⟨⟨twistExpMat w.1.toAdd w.2.toAdd, twistExpMat (-w.1.toAdd) (-w.2.toAdd),
    by rw [twistExpMat_mul, add_neg_cancel, add_neg_cancel, twistExpMat_zero_zero],
    by rw [twistExpMat_mul, neg_add_cancel, neg_add_cancel, twistExpMat_zero_zero]⟩,
    Subgroup.mem_top _⟩
  map_one' := Subtype.ext (Units.ext twistExpMat_zero_zero)
  map_mul' w w' := Subtype.ext (Units.ext (by
    change twistExpMat _ _ = twistExpMat _ _ * twistExpMat _ _
    rw [twistExpMat_mul]; rfl))

/-- The twisted local system `γ ↦ exp(π i w₂) diag(e^{w₁}, 1)` on the unit tangent bundle of the
annulus, `w₁` the winding around the core, `w₂` the winding of the tangent direction. -/
def annulusTwistedExp (P : Bool → Prop) :
    FundamentalGroupoid (annulusCut P).tangent ⥤ SingleObj G2 :=
  windPairFunctor footAngle frameAngle ⋙ SingleObj.mapHom _ _ twistExpHom

theorem monodromy_annulusTwistedExp {P : Bool → Prop} {x y : (annulusCut P).tangent}
    (γ : Path x y) : monodromy (annulusTwistedExp P) γ =
      twistExpHom (.ofAdd (windNum (.mk (γ.map footAngle.continuous))),
        .ofAdd (windNum (.mk (γ.map frameAngle.continuous)))) :=
  rfl

theorem twistExpHom_fibre (n : ℤ) : twistExpHom (.ofAdd 0, .ofAdd (2 * n + 1)) = sG := by
  refine Subtype.ext (Units.ext ?_)
  change twistExpMat 0 (2 * n + 1) = -1
  rw [twistExpMat, exp_pi_mul_odd]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The monodromy of `annulusTwistedExp` around the circle in each fibre is `s_G = −1`. -/
theorem monodromy_annulusTwistedExp_fibre (P : Bool → Prop) (v : (annulusCut P).tangent)
    (e : TangentSpace 𝓘(ℝ, ℂ) v.1.1) (h : LinearIndependent ℝ ![v.1.2, e]) :
    monodromy (annulusTwistedExp P) (FundamentalGroup.circleLoop (Surface.fibreCircle v e h)) =
      sG := by
  obtain ⟨n, hn⟩ := exists_windNum_frameAngle_fibreCircle v e h
  exact (congrArg twistExpHom (Prod.ext
    (congrArg Multiplicative.ofAdd (windNum_footAngle_fibreCircle v e h))
    (congrArg Multiplicative.ofAdd hn))).trans (twistExpHom_fibre n)

/-- The monodromy of `annulusTwistedExp` along the tangential lift of an end is `diag(e, 1)`, which
is not unipotent. -/
theorem not_isUnipotent_annulusTwistedExp_loop (P : Bool → Prop) (b : Bool) :
    ¬((monodromy (annulusTwistedExp P) ((annulusCut P).loop b) : G2) :
      GL (Fin 2) ℂ).IsUnipotent := by
  have e : twistExpHom (.ofAdd 1, .ofAdd 0) = expDiag (.ofAdd 1) :=
    Subtype.ext (Units.ext (by
      change twistExpMat 1 0 = Matrix.diagonal _
      simp [twistExpMat]))
  rw [monodromy_annulusTwistedExp, windNum_footAngle_loop, windNum_frameAngle_loop, e]
  exact not_isUnipotent_diag_exp_one

/-- With both ends of the annulus `l`-boundary components, the local system
`γ ↦ exp(π i w₂) diag(e^{w₁}, 1)` has monodromy `s_G = −1` around each fibre, but its monodromy
`diag(e, 1)` along the tangential lift of an end is not unipotent, so it carries no twisted
unipotent decorated structure. -/
theorem unipotentDecorated_annulusTwistedExp (A : Type) [MulAction G2 A] :
    ¬∃ F : UnipotentDecoratedLocalSystem (annulusCut fun _ => True) G2 A sG,
      F.ρ = annulusTwistedExp fun _ => True := by
  rintro ⟨F, hF⟩
  have h := F.isUnipotent true trivial
  rw [hF] at h
  exact not_isUnipotent_annulusTwistedExp_loop _ true h

/-- The parabolic `[[1, 1], [0, 1]]` is not the identity. -/
theorem upperHom'_ne_one : upperHom' (.ofAdd 1, 1) ≠ 1 := by
  intro h
  have e := congrFun (congrFun (congrArg mat h) 0) 1
  change upperMat 1 0 0 1 = (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 1 at e
  simp [upperMat] at e

/-- Monodromy `1` along a loop is invariant under gauge: `η(x) g η(x)⁻¹ = 1` iff `g = 1`. -/
theorem monodromy_eq_one_congr {X : Type*} [TopologicalSpace X] {H : Type*} [Group H]
    {ρ ρ' : FundamentalGroupoid X ⥤ SingleObj H} (η : X → H)
    (hη : ∀ (x y : X) (γ : Path x y), monodromy ρ' γ = η y * monodromy ρ γ * (η x)⁻¹)
    {x : X} (γ : Path x x) : monodromy ρ γ = 1 ↔ monodromy ρ' γ = 1 := by
  rw [hη, conj_eq_one_iff]

/-- The constant local system has trivial monodromy. -/
theorem monodromy_const {X : Type*} [TopologicalSpace X] {H : Type*} [Group H] {x y : X}
    (γ : Path x y) :
    monodromy ((Functor.const (FundamentalGroupoid X)).obj (SingleObj.star H)) γ = 1 :=
  rfl

/-- The constant local system `γ ↦ 1` on the annulus, framed by the flag `⟨e₁⟩` at both ends. -/
def annulusTrivialFramed (P : Bool → Prop) :
    UnipotentFramedLocalSystem (annulusCut P) G2 (G2 ⧸ borel) where
  ρ := (Functor.const _).obj (SingleObj.star _)
  framing _ := QuotientGroup.mk 1
  framing_fixed _ := one_smul _ _
  isUnipotent _ _ := ⟨1, by rw [monodromy_const]; simp⟩

/-- On the annulus with both ends `l`-boundary components, `X^un` has at least two points: the
parabolic `annulusFramed` is not gauge-equivalent to the constant local system framed by `⟨e₁⟩`
(the monodromy around an end being `1` is gauge-invariant). -/
theorem nontrivial_unipotentFramedModuli_annulus :
    Nontrivial (unipotentFramedModuli (annulusCut fun _ => True) G2 (G2 ⧸ borel)) := by
  let f : unipotentFramedModuli (annulusCut fun _ => True) G2 (G2 ⧸ borel) → Prop :=
    Quot.lift (fun F => monodromy F.ρ ((annulusCut fun _ => True).peripheral true) = 1)
      fun _ _ ⟨η, hη, _⟩ => propext (monodromy_eq_one_congr η hη _)
  refine ⟨Quot.mk _ (annulusFramed _), Quot.mk _ (annulusTrivialFramed _), fun h => ?_⟩
  have e : f (Quot.mk _ (annulusTrivialFramed _)) := monodromy_const _
  rw [← h] at e
  exact upperHom'_ne_one ((monodromy_annulusFramed_core _ true).symm.trans e)

/-- The twisted local system `γ ↦ exp(π i w₂)` on the nonzero tangent vectors of the annulus, `w₂`
the winding against the radial direction (the core winding of `annulusTwisted` dropped). -/
def annulusFibreTwisted (P : Bool → Prop) :
    FundamentalGroupoid (annulusCut P).tangent ⥤ SingleObj G2 :=
  windFunctor frameAngle ⋙ SingleObj.mapHom _ _ (upperHom'.comp (MonoidHom.inr _ _))

/-- The monodromy of `annulusFibreTwisted` along the tangential lift of an end is `1`. -/
theorem monodromy_annulusFibreTwisted_loop (P : Bool → Prop) (j : Bool) :
    monodromy (annulusFibreTwisted P) ((annulusCut P).loop j) = 1 :=
  (congrArg (fun w : ℝ => upperHom' (1, .ofAdd w)) (windNum_frameAngle_loop j)).trans
    upperHom'.map_one

/-- With both ends `l`-boundary components (so no decorations), `annulusFibreTwisted` is a twisted
unipotent local system: monodromy `s_G = −1` around each fibre, `1` along the tangential lifts. -/
def annulusFibreDecorated :
    UnipotentDecoratedLocalSystem (annulusCut fun _ => True) G2 (G2 ⧸ unipotentRadical) sG where
  ρ := annulusFibreTwisted _
  twisted v e h := by
    obtain ⟨n, hn⟩ := exists_windNum_frameAngle_fibreCircle v e h
    exact (congrArg (fun w : ℝ => upperHom' (1, .ofAdd w)) hn).trans (upperHom'_fibre n)
  decoration j := absurd trivial j.2
  decoration_fixed j := absurd trivial j.2
  isUnipotent j _ := by
    rw [monodromy_annulusFibreTwisted_loop _ j]
    exact ⟨1, by simp⟩

/-- On the annulus with both ends `l`-boundary components, `A^un` has at least two points:
`annulusDecorated` (tangential-lift monodromy `[[1, 1], [0, 1]]`) is not gauge-equivalent to
`annulusFibreDecorated` (tangential-lift monodromy `1`). -/
theorem nontrivial_unipotentDecoratedModuli_annulus :
    Nontrivial (unipotentDecoratedModuli (annulusCut fun _ => True) G2
      (G2 ⧸ unipotentRadical) sG) := by
  let f : unipotentDecoratedModuli (annulusCut fun _ => True) G2 (G2 ⧸ unipotentRadical) sG →
      Prop :=
    Quot.lift (fun F => monodromy F.ρ ((annulusCut fun _ => True).loop true) = 1)
      fun _ _ ⟨η, hη, _⟩ => propext (monodromy_eq_one_congr η hη _)
  refine ⟨Quot.mk _ (annulusDecorated _), Quot.mk _ annulusFibreDecorated, fun h => ?_⟩
  have e : f (Quot.mk _ annulusFibreDecorated) := monodromy_annulusFibreTwisted_loop _ true
  rw [← h] at e
  exact upperHom'_ne_one ((monodromy_annulusTwisted_loop _ true).symm.trans e)

/-- `T² − l`, for `l` one simple closed curve: the annulus, both ends `l`-boundary components. -/
def torusCut_prepWitness : CutSurface.{0} := annulusCut fun _ => True

/-- On `T² − l`, the `GL₂(ℂ)`-local system with parabolic monodromy `[[1, 1], [0, 1]]` (unipotent, not
the identity) around both `l`-boundary components, framed by `⟨e₁⟩ ∈ GL₂/B`. -/
def tFramed_prepWitness :
    UnipotentFramedLocalSystem torusCut_prepWitness G2 (G2 ⧸ borel) :=
  annulusFramed fun _ => True

/-- On the nonzero tangent vectors of `T² − l`, the twisted `GL₂(ℂ)`-local system with monodromy
`s_G = −1` around each fibre and `[[1, 1], [0, 1]]` along the tangential lifts of the two
`l`-boundary components. -/
def tDec_prepWitness :
    UnipotentDecoratedLocalSystem torusCut_prepWitness G2 (G2 ⧸ unipotentRadical) sG :=
  annulusDecorated fun _ => True

/-- Every element of the unipotent radical of the Borel subgroup of `GL₂(ℂ)` is unipotent. -/
theorem isUnipotent_of_mem_unipotentRadical (g : G2) (hg : g ∈ unipotentRadical) :
    ((g : G2) : GL (Fin 2) ℂ).IsUnipotent := by
  obtain ⟨h10, h00, h11⟩ := hg
  refine ⟨2, ?_⟩
  change (mat g - 1) ^ 2 = 0
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sq, Matrix.mul_apply, Fin.sum_univ_two, h10, h00, h11, Matrix.one_apply]

/-- With decorations in `A = G/U`, as in the source, the monodromy along the tangential lift of every
hole is unipotent, at the holes inherited from `S` too. -/
theorem isUnipotent_loop_of_decorated_quotient {S' : CutSurface.{u}} {m : ℕ} {K : Type*}
    [Field K] {G : Subgroup (GL (Fin m) K)} {U : Subgroup G}
    (hU : ∀ u ∈ U, ((u : G) : GL (Fin m) K).IsUnipotent) {s : G}
    (F : UnipotentDecoratedLocalSystem S' G (G ⧸ U) s) (j : S'.Hole) :
    ((monodromy F.ρ (S'.loop j) : G) : GL (Fin m) K).IsUnipotent := by
  by_cases hj : S'.IsLBoundary j
  · exact F.isUnipotent j hj
  · have hfix := F.decoration_fixed ⟨j, hj⟩
    obtain ⟨h, hh⟩ := QuotientGroup.mk_surjective (F.decoration ⟨j, hj⟩)
    rw [← hh, MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.eq] at hfix
    set g : G := monodromy F.ρ (S'.loop j)
    have hc : h⁻¹ * g * h ∈ U := by
      have := U.inv_mem hfix
      simpa [mul_inv_rev, mul_assoc] using this
    obtain ⟨n, hn⟩ := hU _ hc
    refine ⟨n, ?_⟩
    set v : GL (Fin m) K := (h : GL (Fin m) K)
    have key : (((h⁻¹ * g * h : G) : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) - 1 =
        ((v⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) *
          (((g : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) - 1) *
            (v : Matrix (Fin m) (Fin m) K) := by
      simp [v, mul_sub, sub_mul, mul_assoc]
    rw [key, Units.conj_pow'] at hn
    have := congrArg (fun x => (v : Matrix (Fin m) (Fin m) K) * x *
      ((v⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)) hn
    simpa [mul_assoc] using this

/-- For `A` a point the decoration says nothing, and the monodromy at a hole inherited from `S` need
not be unipotent. -/
theorem exists_unipotentDecorated_point_not_isUnipotent :
    ∃ F : UnipotentDecoratedLocalSystem (annulusCut fun _ => False) G2 PUnit sG,
      ¬((monodromy F.ρ ((annulusCut fun _ => False).loop true) : G2) :
        GL (Fin 2) ℂ).IsUnipotent :=
  ⟨{ ρ := annulusTwistedExp _
     twisted := monodromy_annulusTwistedExp_fibre _
     decoration := fun _ => PUnit.unit
     decoration_fixed := fun _ => rfl
     isUnipotent := fun _ h => absurd h not_false },
    not_isUnipotent_annulusTwistedExp_loop _ true⟩

end Annulus

local instance {n : ℕ} (a b c : Fin n) : Decidable (sbtw a b c) :=
  inferInstanceAs (Decidable (a < b ∧ b < c ∨ b < c ∧ c < a ∨ c < a ∧ a < b))

/-- Collapse the diagonal `{0, 2}` (`true`) or `{1, 3}` (`false`) of the square to a point. -/
def diagCollapse : Bool → Fin 4 → Fin 4
  | true, x => if x = 2 then 0 else x
  | false, x => if x = 3 then 1 else x

/-- A diagonal glues at most two points, and does not cross itself. -/
theorem diagCollapse_laws (d : Bool) :
    (∀ a b c : Fin 4, diagCollapse d a = diagCollapse d b → diagCollapse d a = diagCollapse d c →
      a = b ∨ a = c ∨ b = c) ∧
    ∀ a b c e : Fin 4, diagCollapse d a = diagCollapse d b → diagCollapse d c = diagCollapse d e →
      ¬(sbtw a c b ∧ sbtw b e a) := by
  cases d <;> decide

/-- The half-turn `c ↦ c + 2` of the square: it preserves the diagonal `{0, 2}` and swaps its two
petals `{[0], [1]}` and `{[0], [3]}`. -/
def halfTurn : Equiv.Perm (Fin 4) := Equiv.addRight 2

/-- The group generated by the half-turn, acting on the square. -/
abbrev halfTurnGroup : Subgroup (Equiv.Perm (Fin 4)) := Subgroup.zpowers halfTurn

theorem eq_one_or_eq_halfTurn {γ : Equiv.Perm (Fin 4)} (h : γ ∈ halfTurnGroup) :
    γ = 1 ∨ γ = halfTurn := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 h
  have h2 : halfTurn ^ (2 : ℤ) = 1 := by decide
  rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
  · exact Or.inl (by rw [zpow_mul, h2, one_zpow])
  · exact Or.inr (by rw [zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one])

/-- The square, i.e. the disc with four marked boundary points, `G∞ = Fin 4` in its cyclic order,
under the trivial group or the half-turn, with the simple laminations of this cyclic set: `none`, the
empty one, and the two diagonals `some true = {0, 2}`, `some false = {1, 3}`; a diagonal glues its
endpoints. -/
def squareLaminated (H : Subgroup (Equiv.Perm (Fin 4))) (hH : H ≤ halfTurnGroup) :
    LaminatedCyclicSet (Fin 4) H where
  sbtw_smul γ a b c h := by
    change sbtw ((γ : Equiv.Perm (Fin 4)) a) ((γ : Equiv.Perm (Fin 4)) b)
      ((γ : Equiv.Perm (Fin 4)) c)
    rcases eq_one_or_eq_halfTurn (hH γ.2) with e | e <;> rw [e]
    · exact h
    · revert a b c; decide
  Lamination := Option Bool
  empty := none
  glue
    | none => ⊥
    | some b => Setoid.ker (diagCollapse b)
  glue_injective := by
    have h (f : Bool → Fin 4 → Fin 4) (b : Bool) (x y : Fin 4) (hxy : x ≠ y) (he : f b x = f b y) :
        (⊥ : Setoid (Fin 4)) ≠ Setoid.ker (f b) := fun e =>
      hxy ((Setoid.ext_iff.1 e x y).2 he)
    rintro (_ | _ | _) (_ | _ | _) e
    · rfl
    · exact absurd e (h diagCollapse false 1 3 (by decide) rfl)
    · exact absurd e (h diagCollapse true 0 2 (by decide) rfl)
    · exact absurd e.symm (h diagCollapse false 1 3 (by decide) rfl)
    · rfl
    · exact absurd (show diagCollapse true 1 = diagCollapse true 3 from
        (Setoid.ext_iff.1 e 1 3).1 rfl) (by decide)
    · exact absurd e.symm (h diagCollapse true 0 2 (by decide) rfl)
    · exact absurd (show diagCollapse false 0 = diagCollapse false 2 from
        (Setoid.ext_iff.1 e 0 2).1 rfl) (by decide)
    · rfl
  glue_empty := rfl
  glue_smul l γ a b h := by
    rcases eq_one_or_eq_halfTurn (hH γ.2) with e | e
    · obtain rfl : γ = 1 := Subtype.ext e
      exact (one_smul H a).symm ▸ (one_smul H b).symm ▸ h
    · cases l with
      | none => exact congrArg (fun c => γ • c) h
      | some d =>
        change diagCollapse d ((γ : Equiv.Perm (Fin 4)) a) =
          diagCollapse d ((γ : Equiv.Perm (Fin 4)) b)
        change diagCollapse d a = diagCollapse d b at h
        rw [e]
        revert d a b; decide
  glue_pair l a b c hab hac := by
    cases l with
    | none => exact Or.inl hab
    | some d => exact (diagCollapse_laws d).1 a b c hab hac
  glue_nonCrossing l a b c e hab hce := by
    cases l with
    | none =>
      obtain rfl : a = b := hab
      exact fun h => sbtw_irrefl_left_right h.1
    | some d => exact (diagCollapse_laws d).2 a b c e hab hce

/-- A lifted lamination may not cross its translates: under the quarter-turn `c ↦ c + 1` of the
square no lamination glues `0` and `2`, as it would glue `1` and `3` too. -/
theorem not_glue_quarterTurn
    (L : LaminatedCyclicSet (Fin 4) (Subgroup.zpowers (Equiv.addRight (1 : Fin 4))))
    (l : L.Lamination) : ¬L.glue l 0 2 := fun h =>
  L.glue_nonCrossing l 0 2 1 3 h
    (L.glue_smul l ⟨_, Subgroup.mem_zpowers _⟩ 0 2 h) (by decide)

/-- No lamination is listed twice: a cyclic set with one point has a single lamination. -/
theorem subsingleton_lamination (π : Type) [Group π] [MulAction π (Fin 1)]
    (L : LaminatedCyclicSet (Fin 1) π) : Subsingleton L.Lamination :=
  ⟨fun l l' => L.glue_injective (Setoid.ext fun a b => by
    obtain rfl : a = b := Subsingleton.elim a b
    exact iff_of_true (Setoid.refl' _ a) (Setoid.refl' _ a))⟩

/-- `π` preserves the cyclic order: the exchange of two of three points is no symmetry. -/
theorem isEmpty_laminated_swap :
    IsEmpty (LaminatedCyclicSet (Fin 3) (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1))) := by
  refine ⟨fun L => ?_⟩
  have h : sbtw (Equiv.swap (0 : Fin 3) 1 0) (Equiv.swap (0 : Fin 3) 1 1) (Equiv.swap (0 : Fin 3) 1 2) :=
    L.sbtw_smul ⟨_, Subgroup.mem_zpowers _⟩ 0 1 2 (by decide)
  revert h
  decide

theorem not_isSeparated_bot {C : Type*} [CircularOrder C] (x y : C) :
    ¬IsSeparated (⊥ : Setoid C) x y := by
  rintro ⟨a, b, hab, h, -⟩
  obtain rfl : a = b := hab
  exact sbtw_irrefl_left_right h

theorem isRegion_bot_iff {C : Type*} [CircularOrder C] (R : Set C) :
    IsRegion (⊥ : Setoid C) R ↔ R = univ := by
  have hP : ∀ S : Set C, ∀ x ∈ S, ∀ y ∈ S, ¬IsSeparated (⊥ : Setoid C) x y :=
    fun _ x _ y _ => not_isSeparated_bot x y
  constructor
  · intro h
    exact eq_univ_of_univ_subset (h.2 (hP univ) (subset_univ R))
  · rintro rfl
    exact ⟨hP univ, fun _ _ _ => subset_univ _⟩

/-- With nothing glued, the cacti set has the single petal `univ`. -/
theorem cactiPieces_bot {C : Type*} [CircularOrder C] : cactiPieces (⊥ : Setoid C) = {univ} := by
  ext μ
  simp only [cactiPieces, isRegion_bot_iff, mem_ofPred_eq, exists_eq_left, mem_singleton_iff]
  rw [image_univ_of_surjective Quotient.mk_surjective, eq_comm]

section Empty

variable {C : Type u} [CircularOrder C] {G B : Type*} [Group G] [MulAction G B] {π : Type*} [Group π]
  [MulAction π C] {Pos : ∀ k : ℕ, (Fin k → C) → Set (configurationSpace G B (Fin k))}
  (L : LaminatedCyclicSet C π)

theorem univ_mem_cactiPieces : (univ : Set (Quotient (L.glue L.empty))) ∈
    cactiPieces (L.glue L.empty) := by
  rw [L.glue_empty, cactiPieces_bot]
  exact mem_singleton _

theorem eq_univ_of_mem_cactiPieces {μ : Set (Quotient (L.glue L.empty))}
    (hμ : μ ∈ cactiPieces (L.glue L.empty)) : μ = univ := by
  revert μ
  rw [L.glue_empty, cactiPieces_bot]
  exact fun h => h

theorem out_mk_empty (c : C) : (Quotient.mk (L.glue L.empty) c).out = c := by
  have hb (a b : C) (h : L.glue L.empty a b) : a = b := by
    rw [L.glue_empty, Setoid.bot_def] at h
    exact h
  exact hb _ _ (Quotient.mk_out c)

theorem comap_comap {C C' C'' : Type*} (f : C'' → C') (g : C' → C) (x : configurationSpace G B C) :
    configurationSpace.comap f (configurationSpace.comap g x) = configurationSpace.comap (g ∘ f) x := by
  induction x using Quotient.inductionOn
  rfl

/-- A point of `C` as a point of the only petal. -/
def toPetal (c : C) : (univ : Set (Quotient (L.glue L.empty))) := ⟨Quotient.mk _ c, mem_univ _⟩

/-- The configuration on `C` of a point of the cell of the empty lamination. -/
def ofCell (x : L.Cell Pos L.empty) : configurationSpace G B C :=
  configurationSpace.comap (toPetal L) (x.1 ⟨univ, univ_mem_cactiPieces L⟩)

theorem ofCell_mem (x : L.Cell Pos L.empty) : ofCell L x ∈ positiveFixedConfigurations C Pos π := by
  obtain ⟨x, hpos, heq⟩ := x
  constructor
  · intro k y hy hc
    have h := hpos ⟨univ, univ_mem_cactiPieces L⟩ k (fun i => ⟨y i, mem_univ _⟩) (fun i j h => hy ?_) hc
    · unfold ofCell
      rw [comap_comap]
      exact h
    · have e := congrArg (fun z : (univ : Set (Quotient (L.glue L.empty))) => z.1.out) h
      simpa [out_mk_empty] using e
  · intro γ
    have h := congrArg (configurationSpace.comap fun c : C => (⟨c, mem_univ _⟩ :
      {c // Quotient.mk (L.glue L.empty) c ∈ univ})) (heq γ⁻¹ ⟨univ, univ_mem_cactiPieces L⟩
        ⟨univ, univ_mem_cactiPieces L⟩ fun _ _ => mem_univ _)
    rw [comap_comap, comap_comap] at h
    unfold ofCell
    rw [comap_comap]
    exact h

theorem toCompletion_ofCell (x : L.Cell Pos L.empty) :
    L.toCompletion ⟨ofCell L x, ofCell_mem L x⟩ = ⟨L.empty, x⟩ := by
  refine congrArg (Sigma.mk L.empty) (Subtype.ext (funext fun ⟨μ, hμ⟩ => ?_))
  obtain rfl := eq_univ_of_mem_cactiPieces L hμ
  change configurationSpace.comap _ (ofCell L x) = _
  unfold ofCell
  rw [comap_comap]
  have : (toPetal L ∘ fun y : (univ : Set (Quotient (L.glue L.empty))) => y.1.out) = id :=
    funext fun y => Subtype.ext (Quotient.out_eq _)
  rw [this]
  generalize x.1 _ = z
  induction z using Quotient.inductionOn
  rfl

/-- The cell of the empty lamination is `X⁺` itself. -/
theorem range_toCompletion : range (L.toCompletion (Pos := Pos)) = {p | p.1 = L.empty} := by
  ext ⟨l, x⟩
  constructor
  · rintro ⟨ψ, h⟩
    exact (congrArg Sigma.fst h).symm
  · rintro rfl
    exact ⟨_, toCompletion_ofCell L x⟩

theorem ofCell_toCompletion (ψ : positiveFixedConfigurations C Pos π) :
    ofCell L (L.toCompletion ψ).2 = ψ.1 := by
  change configurationSpace.comap _ (configurationSpace.comap _ _) = _
  rw [comap_comap]
  have : ((fun y : (univ : Set (Quotient (L.glue L.empty))) => y.1.out) ∘ toPetal L) = id :=
    funext fun c => out_mk_empty L c
  rw [this]
  generalize ψ.1 = z
  induction z using Quotient.inductionOn
  rfl

/-- The points of `X⁺` are distinct in the completion. -/
theorem toCompletion_injective : Function.Injective (L.toCompletion (Pos := Pos)) := fun ψ ψ' h => by
  have h' : (L.toCompletion ψ).2 = (L.toCompletion ψ').2 := eq_of_heq (Sigma.mk.inj h).2
  refine Subtype.ext ?_
  rw [← ofCell_toCompletion L ψ, h', ofCell_toCompletion]

variable [TopologicalSpace B]

theorem continuous_comap {C C' : Type*} (f : C' → C) :
    Continuous (configurationSpace.comap (G := G) (X := B) f) :=
  Continuous.quotient_map' (continuous_pi fun c => continuous_apply (f c)) _

/-- `X⁺` is an open subspace of its completion. -/
theorem isOpenEmbedding_toCompletion : IsOpenEmbedding (L.toCompletion (Pos := Pos)) := by
  refine .of_continuous_injective_isOpenMap ?_ (toCompletion_injective L) ?_
  · refine continuous_def.2 fun U hU => ?_
    obtain ⟨V, hV, hVU⟩ := (@isOpen_induced_iff _ _ _ _ _).1 (hU.1 L.empty)
    have hc : Continuous fun (ψ : positiveFixedConfigurations C Pos π)
        (μ : cactiPieces (L.glue L.empty)) =>
          configurationSpace.comap (fun y : μ.1 => y.1.out) ψ.1 :=
      continuous_pi fun μ => (continuous_comap _).comp continuous_subtype_val
    have : L.toCompletion ⁻¹' U = (fun ψ : positiveFixedConfigurations C Pos π =>
        (L.toCompletion ψ).2.1) ⁻¹' V := by
      ext ψ
      exact (Set.ext_iff.1 hVU (L.toCompletion ψ).2).symm
    rw [this]
    exact hV.preimage hc
  · intro W hW
    obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hW
    have hU (x : L.Cell Pos L.empty) : (⟨L.empty, x⟩ : L.Completion Pos) ∈
        L.toCompletion '' (Subtype.val ⁻¹' V) ↔ ofCell L x ∈ V := by
      constructor
      · rintro ⟨ψ, hψ, h⟩
        obtain rfl : (L.toCompletion ψ).2 = x := eq_of_heq (Sigma.mk.inj h).2
        rw [ofCell_toCompletion]
        exact hψ
      · intro h
        exact ⟨⟨_, ofCell_mem L x⟩, h, toCompletion_ofCell L x⟩
    refine ⟨fun l => ?_, fun l x hx ψ hψ => ?_⟩
    · by_cases hl : l = L.empty
      · subst hl
        refine (@isOpen_induced_iff _ _ _ _ _).2 ⟨(fun x : CactiCell G B (L.glue L.empty) =>
          configurationSpace.comap (toPetal L) (x ⟨univ, univ_mem_cactiPieces L⟩)) ⁻¹' V,
          hV.preimage ((continuous_comap _).comp (continuous_apply _)), ?_⟩
        ext x
        exact (hU x).symm
      · have : Sigma.mk l ⁻¹' (L.toCompletion '' (Subtype.val ⁻¹' V)) = (∅ : Set (L.Cell Pos l)) := by
          refine eq_empty_iff_forall_notMem.2 ?_
          rintro x ⟨ψ, -, h⟩
          exact hl (congrArg Sigma.fst h).symm
        exact this ▸ @isOpen_empty _ (_)
    · obtain rfl : L.empty = l := by
        obtain ⟨ψ, -, h⟩ := hx
        exact congrArg Sigma.fst h
      rw [hU] at hx
      obtain ⟨-, f, hf, φ, hφ, ht⟩ := hψ ⟨univ, univ_mem_cactiPieces L⟩
      let i (c : C) : {c // Quotient.mk (L.glue L.empty) c ∈ univ} := ⟨c, mem_univ _⟩
      have hi : Continuous fun g : {c // Quotient.mk (L.glue L.empty) c ∈ univ} → B =>
          (configurationSpace.mk (g ∘ i) : configurationSpace G B C) :=
        continuous_quotient_mk'.comp (continuous_pi fun c => continuous_apply (i c))
      have hV' := (hi.tendsto _).comp ht (hV.mem_nhds (show configurationSpace.mk _ ∈ V by
        unfold ofCell at hx
        rw [← hφ] at hx
        exact hx))
      filter_upwards [hV'] with n hn
      refine ⟨ψ n, ?_, rfl⟩
      have e := congrArg (configurationSpace.comap i) (hf n)
      rw [comap_comap] at e
      have : configurationSpace.comap (Subtype.val ∘ i) (ψ n).1 = (ψ n).1 := by
        generalize (ψ n).1 = z
        induction z using Quotient.inductionOn
        rfl
      rw [this] at e
      rw [mem_preimage, ← e]
      exact hn

/-- Constant sequences of points of `X⁺` are convergent, along the empty lamination. -/
theorem isConvergent_const (ψ : positiveFixedConfigurations C Pos π) : L.IsConvergent fun _ => ψ := by
  refine ⟨L.empty, (L.toCompletion ψ).2.1, fun μ => ⟨(L.toCompletion ψ).2.2.1 μ, ?_⟩⟩
  obtain ⟨ψ, hψ⟩ := ψ
  induction ψ using Quotient.inductionOn with | h a => ?_
  refine ⟨fun _ c => a c.1, fun _ => rfl, fun y => a y.1.out, rfl, ?_⟩
  convert tendsto_const_nhds using 2
  exact funext fun c => congrArg a (out_mk_empty L c.1)

end Empty

/-- A constant map is not positive when distinct points are counted positive. -/
theorem not_isPositiveAlong_const :
    ¬IsPositiveAlong (G := ℝˣ) (fun k _ => {ψ | ∃ f : Fin k → ℝ, configurationSpace.mk f = ψ ∧
      Function.Injective f}) (id : Fin 2 → Fin 2) id (configurationSpace.mk fun _ => (1 : ℝ)) := by
  intro h
  obtain ⟨f, hf, hinj⟩ := h 2 id Function.injective_id fun i j l hij hjl => by omega
  obtain ⟨g, rfl⟩ := Quotient.exact hf
  exact absurd (hinj (a₁ := 0) (a₂ := 1) rfl) (by decide)

/-- Without decorated points, positivity is that of the flags. -/
theorem mem_decoratedPositive_empty {C : Type u} [CircularOrder C] {G B A : Type*} [Group G]
    [MulAction G B] [MulAction G A] {flag : A → B}
    {PosB : ∀ k : ℕ, Set (configurationSpace G B (Fin k))}
    {PosA : ∀ k : ℕ, Set (configurationSpace G A (Fin k))} (h0 : PosA 0 = univ) {k : ℕ}
    (p : Fin k → C) (f : Fin k → B) :
    configurationSpace.mk (Sum.inl ∘ f) ∈
      ComplementaryLemmas.decoratedPositive ∅ flag PosB PosA k p ↔ configurationSpace.mk f ∈ PosB k := by
  constructor
  · rintro ⟨f', hf', -, hB, -⟩
    obtain ⟨g, rfl⟩ := Quotient.exact hf'
    have : (configurationSpace.mk (Sum.elim id flag ∘ (g • (Sum.inl ∘ f : Fin k → B ⊕ A))) :
        configurationSpace G B (Fin k)) = configurationSpace.mk f := Quotient.sound ⟨g, rfl⟩
    exact this ▸ hB
  · intro h
    refine ⟨_, rfl, fun i => by simp, h, fun m i a hi ha => ?_⟩
    cases m with
    | zero => exact h0 ▸ mem_univ _
    | succ m => exact absurd (congrFun ha 0) (by simp)

/-- Two points that collide have no positive limit: `[(1, 1 + 1/(n+1))]` does not converge when
distinct points are counted positive. -/
theorem not_configurationTendsto_collide (ψ' : configurationSpace ℝˣ ℝ (Fin 2)) :
    ¬ConfigurationTendsto {ψ | ∃ f : Fin 2 → ℝ, configurationSpace.mk f = ψ ∧ f 0 ≠ f 1} id
      (fun n => configurationSpace.mk ![1, 1 + 1 / ((n : ℝ) + 1)]) ψ' := by
  rintro ⟨⟨f', hf', hne⟩, f, hf, φ, hφ, ht⟩
  have hn (n : ℕ) : f n 1 = (1 + 1 / ((n : ℝ) + 1)) * f n 0 := by
    obtain ⟨g, hg⟩ := Quotient.exact (hf n)
    rw [← hg]
    simp [Units.smul_def]
    ring
  have t0 := tendsto_pi_nhds.1 ht 0
  have t1 := tendsto_pi_nhds.1 ht 1
  have t1' : Tendsto (fun n => f n 1) atTop (𝓝 ((1 + 0) * φ 0)) := by
    simp_rw [hn]
    exact (tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat).mul t0
  have e : φ 1 = φ 0 := by simpa using tendsto_nhds_unique t1 t1'
  obtain ⟨g, rfl⟩ := Quotient.exact (hφ.trans hf'.symm)
  exact hne (smul_left_cancel g e.symm)

/-- Under the collapse `Fin 2 → Unit`, `[(1, 1 + 1/(n+1))]` converges to the configuration `[1]`
(every configuration on `Unit` counted positive). -/
theorem configurationTendsto_collapse :
    ConfigurationTendsto (G := ℝˣ) univ (fun _ : Fin 2 => ())
      (fun n => Quotient.mk _ ![1, 1 + 1 / ((n : ℝ) + 1)]) (Quotient.mk _ fun _ => (1 : ℝ)) := by
  refine ⟨trivial, fun n => ![1, 1 + 1 / ((n : ℝ) + 1)], fun _ => rfl, fun _ => 1, rfl, ?_⟩
  refine tendsto_pi_nhds.2 fun i => ?_
  fin_cases i
  · simp
  · simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1

/-- The constant `[(1, 2)]` does not converge to `[1]` under the collapse: no limit factors. -/
theorem not_configurationTendsto_collapse_const :
    ¬ConfigurationTendsto (G := ℝˣ) univ (fun _ : Fin 2 => ()) (fun _ => Quotient.mk _ ![1, 2])
      (Quotient.mk _ fun _ => (1 : ℝ)) := by
  rintro ⟨-, f, hf, φ, hφ, ht⟩
  have h2 : ∀ n, f n 1 = 2 * f n 0 := fun n => by
    obtain ⟨g, hg⟩ := Quotient.exact (hf n)
    rw [← hg]
    simp [Units.smul_def]
    ring
  have t0 : Tendsto (fun n => f n 0) atTop (𝓝 (φ ())) := tendsto_pi_nhds.1 ht 0
  have t1 : Tendsto (fun n => f n 1) atTop (𝓝 (φ ())) := tendsto_pi_nhds.1 ht 1
  have t1' : Tendsto (fun n => f n 1) atTop (𝓝 (2 * φ ())) := by
    simp_rw [h2]; exact t0.const_mul 2
  have hz : φ () = 0 := by linarith [tendsto_nhds_unique t1 t1']
  obtain ⟨g, hg⟩ := Quotient.exact hφ
  have hg' : (g : ℝ) = φ () := by rw [← hg]; simp [Units.smul_def]
  exact g.ne_zero (hg'.trans hz)

/-- For `SL_{n+1}` and `Pos = positiveConfigurations n`, positivity on a cyclic set `C` is the
library's positivity of maps `C → B(ℝ)` (FG Definition 1.5). -/
theorem isPositiveAlong_iff_isPositiveMap {C : Type} [CircularOrder C] (n : ℕ)
    (β : C → Matrix.SpecialLinearGroup.FlagVariety n ℝ) :
    IsPositiveAlong (fun k _ => Matrix.SpecialLinearGroup.positiveConfigurations n k) (id : C → C) id
      (configurationSpace.mk β) ↔ Matrix.SpecialLinearGroup.IsPositiveMap n β :=
  Iff.rfl

/-- A lamination of a cyclic set glues at most two points together: no `LaminatedCyclicSet` on
`Fin 3` has a lamination gluing all three points. -/
theorem glue_ne_top {π : Type*} [Group π] [MulAction π (Fin 3)] (L : LaminatedCyclicSet (Fin 3) π)
    (l : L.Lamination) : L.glue l ≠ ⊤ := by
  intro h
  have h' : ∀ a b : Fin 3, L.glue l a b := fun a b => by rw [h]; exact trivial
  have := L.glue_pair l 0 1 2 (h' 0 1) (h' 0 2)
  revert this; decide

/-- The leaves of a lamination do not cross: no lamination of a `LaminatedCyclicSet` on `Fin 4`
glues both diagonals `{0, 2}` and `{1, 3}` of the square. -/
theorem not_glue_crossing_diagonals {π : Type*} [Group π] [MulAction π (Fin 4)]
    (L : LaminatedCyclicSet (Fin 4) π) (l : L.Lamination) : ¬(L.glue l 0 2 ∧ L.glue l 1 3) :=
  fun h => L.glue_nonCrossing l 0 2 1 3 h.1 h.2 (by decide)

/-- The gluing of the diagonal `{0, 2}` of the square. -/
abbrev diagGlue : Setoid (Fin 4) := Setoid.ker (diagCollapse true)

local instance (a b : Fin 4) : Decidable (diagGlue a b) :=
  inferInstanceAs (Decidable (diagCollapse true a = diagCollapse true b))

theorem isSeparated_diagGlue (x y : Fin 4) :
    IsSeparated diagGlue x y ↔ x = 1 ∧ y = 3 ∨ x = 3 ∧ y = 1 := by
  unfold IsSeparated
  revert x y
  decide

theorem isRegion_diagGlue_iff (R : Set (Fin 4)) :
    IsRegion diagGlue R ↔ R = {1}ᶜ ∨ R = {3}ᶜ := by
  have hP : ∀ S : Set (Fin 4), (∀ x ∈ S, ∀ y ∈ S, ¬IsSeparated diagGlue x y) ↔
      ¬(1 ∈ S ∧ 3 ∈ S) := by
    intro S
    simp only [isSeparated_diagGlue]
    constructor
    · rintro h ⟨h1, h3⟩
      exact h 1 h1 3 h3 (Or.inl ⟨rfl, rfl⟩)
    · rintro h x hx y hy (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      exacts [h ⟨hx, hy⟩, h ⟨hy, hx⟩]
  have hc : ∀ a : Fin 4, a ∈ ({1, 3} : Set (Fin 4)) → IsRegion diagGlue ({a}ᶜ) := by
    intro a ha
    refine ⟨(hP _).2 fun h => ?_, fun S hS hsub x hx => ?_⟩
    · rcases ha with rfl | rfl
      exacts [h.1 rfl, h.2 rfl]
    · rintro rfl
      rcases ha with rfl | rfl
      exacts [(hP S).1 hS ⟨hx, hsub (show (3 : Fin 4) ∈ ({1}ᶜ : Set (Fin 4)) by decide)⟩,
        (hP S).1 hS ⟨hsub (show (1 : Fin 4) ∈ ({3}ᶜ : Set (Fin 4)) by decide), hx⟩]
  constructor
  · intro h
    by_cases h1 : (1 : Fin 4) ∈ R
    · have h3 : (3 : Fin 4) ∉ R := fun h3 => (hP R).1 h.1 ⟨h1, h3⟩
      exact Or.inr (le_antisymm (fun x hx (hx3 : x = 3) => h3 (hx3 ▸ hx))
        (h.2 (hc 3 (by simp)).1 fun x hx (hx3 : x = 3) => h3 (hx3 ▸ hx)))
    · exact Or.inl (le_antisymm (fun x hx (hx1 : x = 1) => h1 (hx1 ▸ hx))
        (h.2 (hc 1 (by simp)).1 fun x hx (hx1 : x = 1) => h1 (hx1 ▸ hx)))
  · rintro (rfl | rfl)
    exacts [hc 1 (by simp), hc 3 (by simp)]

/-- The square glued along the diagonal `{0, 2}` is a cactus with the two petals `{[0], [1]}` and
`{[0], [3]}`; the transversal pair `{[1], [3]}` is not a petal. -/
theorem cactiPieces_squareLaminated_diag :
    cactiPieces diagGlue =
      {{Quotient.mk _ 0, Quotient.mk _ 1}, {Quotient.mk _ 0, Quotient.mk _ 3}} := by
  have himg : ∀ (a : Fin 4) (S : Set (Quotient diagGlue)),
      (∀ x : Fin 4, (∃ y, y ≠ a ∧ diagGlue y x) ↔ Quotient.mk diagGlue x ∈ S) →
      Quotient.mk diagGlue '' {a}ᶜ = S := by
    intro a S h
    ext q
    induction q using Quotient.inductionOn with | h x => ?_
    rw [← h x]
    simp only [mem_image, mem_compl_iff, mem_singleton_iff, Quotient.eq]
  have h3 : Quotient.mk diagGlue '' {3}ᶜ = {Quotient.mk _ 0, Quotient.mk _ 1} := himg 3 _ (by
    intro x
    simp only [mem_insert_iff, mem_singleton_iff, Quotient.eq]
    revert x; decide)
  have h1 : Quotient.mk diagGlue '' {1}ᶜ = {Quotient.mk _ 0, Quotient.mk _ 3} := himg 1 _ (by
    intro x
    simp only [mem_insert_iff, mem_singleton_iff, Quotient.eq]
    revert x; decide)
  ext μ
  simp only [cactiPieces, isRegion_diagGlue_iff, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨R, rfl | rfl, rfl⟩
    exacts [Or.inr h1, Or.inl h3]
  · rintro (rfl | rfl)
    exacts [⟨_, Or.inr rfl, h3⟩, ⟨_, Or.inl rfl, h1⟩]

/-- A cyclic set with an action of `π` by automorphisms, and the empty lamination alone. -/
def emptyLaminated {C : Type u} [CircularOrder C] {π : Type*} [Group π] [MulAction π C]
    (h : ∀ (γ : π) (a b c : C), sbtw a b c → sbtw (γ • a) (γ • b) (γ • c)) :
    LaminatedCyclicSet C π where
  sbtw_smul := h
  Lamination := PUnit
  empty := PUnit.unit
  glue _ := ⊥
  glue_injective _ _ _ := rfl
  glue_empty := rfl
  glue_smul _ γ _ _ hab := congrArg (fun c => γ • c) hab
  glue_pair _ _ _ _ hab _ := Or.inl hab
  glue_nonCrossing _ a b _ _ hab _ := by
    obtain rfl : a = b := hab
    exact fun h => sbtw_irrefl_left_right h.1

/-- Toy positivity: a configuration of `k` points is positive when its points are distinct. -/
def distinctPos {C : Type*} (G B : Type*) [Group G] [MulAction G B] (k : ℕ) (_ : Fin k → C) :
    Set (configurationSpace G B (Fin k)) :=
  {ψ | ∃ f : Fin k → B, configurationSpace.mk f = ψ ∧ Function.Injective f}

theorem mem_positiveFixedConfigurations_of_injective {C : Type} [CircularOrder C] {G B : Type*}
    [Group G] [MulAction G B] (f : C → B) (hf : Function.Injective f) :
    configurationSpace.mk f ∈
      positiveFixedConfigurations C (distinctPos G B) (⊥ : Subgroup (Equiv.Perm C)) := by
  refine ⟨fun k x hx _ => ⟨f ∘ x, rfl, hf.comp hx⟩, fun γ => ?_⟩
  have hγ : ((γ⁻¹ : (⊥ : Subgroup (Equiv.Perm C))) : Equiv.Perm C) = 1 :=
    Subgroup.mem_bot.1 (γ⁻¹).2
  change configurationSpace.mk (fun c => f (((γ⁻¹ : (⊥ : Subgroup _)) : Equiv.Perm C) c)) = _
  rw [hγ]
  rfl

/-- The trivial group preserves the cyclic order. -/
theorem sbtw_smul_bot {C : Type*} [CircularOrder C] (γ : (⊥ : Subgroup (Equiv.Perm C))) (a b c : C)
    (h : sbtw a b c) : sbtw (γ • a) (γ • b) (γ • c) := by
  obtain rfl : γ = 1 := Subsingleton.elim _ _
  simpa using h

/-- Three points under the trivial group, with the empty lamination alone. -/
def triangleLaminated : LaminatedCyclicSet (Fin 3) (⊥ : Subgroup (Equiv.Perm (Fin 3))) :=
  emptyLaminated sbtw_smul_bot

/-- Two of three points colliding, `[(2, 2 + 1/(n+1), 4)]`, as points of `X⁺` for `ℝˣ` acting on
`ℝ` with distinct points counted positive. -/
def collideSeq (n : ℕ) :
    positiveFixedConfigurations (Fin 3) (distinctPos ℝˣ ℝ) (⊥ : Subgroup (Equiv.Perm (Fin 3))) :=
  ⟨_, mem_positiveFixedConfigurations_of_injective ![2, 2 + 1 / ((n : ℝ) + 1), 4] (by
    have h0 : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
    have h1 : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
    intro i j h
    fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> linarith)⟩

/-- For the non-trivial group `ℝˣ` acting on `ℝ`, the sequence in which two points collide is not
convergent: the limit would have to be positive (distinct points), and scaling cannot separate
the colliding pair. -/
theorem not_isConvergent_collideSeq : ¬triangleLaminated.IsConvergent collideSeq := by
  rintro ⟨l, x, hx⟩
  obtain ⟨hpos, f, hf, φ, hφ, ht⟩ := hx ⟨univ, univ_mem_cactiPieces triangleLaminated⟩
  let c : Fin 3 → {c // Quotient.mk (triangleLaminated.glue l) c ∈ (univ : Set _)} :=
    fun i => ⟨i, mem_univ _⟩
  have hne : φ ⟨_, (c 0).2⟩ ≠ φ ⟨_, (c 1).2⟩ := by
    have hinj : Function.Injective ((fun d : {c // Quotient.mk (triangleLaminated.glue l) c ∈
        (univ : Set _)} => (⟨_, d.2⟩ : (univ : Set _))) ∘ ![c 0, c 1]) := by
      intro i j h
      have e : (![c 0, c 1] i).1 = (![c 0, c 1] j).1 := Quotient.exact (congrArg Subtype.val h)
      fin_cases i <;> fin_cases j <;> first | rfl | simp [c] at e
    obtain ⟨h, hh, hinj'⟩ := hpos 2 ![c 0, c 1] hinj fun i j k hij hjk => by
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hij hjk
    rw [← hφ] at hh
    obtain ⟨g, hg⟩ := Quotient.exact hh
    intro e
    have := hinj' (a₁ := 0) (a₂ := 1) (by
      rw [← hg]; simp only [Pi.smul_apply, Function.comp_apply]; congr 1)
    exact absurd this (by decide)
  have hrat : ∀ n, 2 * f n (c 1) = (2 + 1 / ((n : ℝ) + 1)) * f n (c 0) := fun n => by
    obtain ⟨g, hg⟩ := Quotient.exact (hf n)
    rw [← hg]
    simp [Units.smul_def, c]
    ring
  have t0 := tendsto_pi_nhds.1 ht (c 0)
  have t1 := tendsto_pi_nhds.1 ht (c 1)
  have l1 : Tendsto (fun n => 2 * f n (c 1)) atTop (𝓝 (2 * φ ⟨_, (c 1).2⟩)) := t1.const_mul 2
  have l2 : Tendsto (fun n => 2 * f n (c 1)) atTop (𝓝 ((2 + 0) * φ ⟨_, (c 0).2⟩)) := by
    simp_rw [hrat]
    exact (tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat).mul t0
  have := tendsto_nhds_unique l1 l2
  exact hne (by linarith)

/-- A sequence of `X⁺` converging along `l` to `x` converges to `⟨l, x⟩` in the completion. -/
theorem tendsto_toCompletion {C : Type u} [CircularOrder C] {G B : Type*} [Group G]
    [MulAction G B] [TopologicalSpace B] {π : Type*} [Group π] [MulAction π C]
    {Pos : ∀ k : ℕ, (Fin k → C) → Set (configurationSpace G B (Fin k))}
    (L : LaminatedCyclicSet C π) (l : L.Lamination) (x : L.Cell Pos l)
    (ψ : ℕ → positiveFixedConfigurations C Pos π)
    (h : TendstoCell Pos (L.glue l) (fun n => (ψ n).1) x.1) :
    Tendsto (fun n => L.toCompletion (ψ n)) atTop (𝓝 ⟨l, x⟩) :=
  tendsto_nhds.2 fun _ hU hx => hU.2 l x hx ψ h

/-- `[(0, 2, 1/(n+1), 3)]` on the square: the points `0` and `2` collide. -/
def squareSeq (n : ℕ) :
    positiveFixedConfigurations (Fin 4) (distinctPos ℝˣ ℝ) (⊥ : Subgroup (Equiv.Perm (Fin 4))) :=
  ⟨_, mem_positiveFixedConfigurations_of_injective ![0, 2, 1 / ((n : ℝ) + 1), 3] (by
    have h0 : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
    have h1 : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
    intro i j h
    fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> linarith)⟩

/-- The limit on `C / diagonal`: `[0] = [2] ↦ 0`, `[1] ↦ 2`, `[3] ↦ 3`. -/
def diagValue : Quotient diagGlue → ℝ :=
  Quotient.lift ![0, 2, 0, 3] fun a b (h : diagCollapse true a = diagCollapse true b) => by
    fin_cases a <;> fin_cases b <;> first | exact absurd h (by decide) | simp

theorem diagValue_injective : Function.Injective diagValue := by
  intro p q
  induction p using Quotient.inductionOn with | h a => ?_
  induction q using Quotient.inductionOn with | h b => ?_
  intro h
  refine Quotient.sound (show diagCollapse true a = diagCollapse true b from ?_)
  change ![(0 : ℝ), 2, 0, 3] a = ![(0 : ℝ), 2, 0, 3] b at h
  fin_cases a <;> fin_cases b <;> first | rfl | norm_num at h

/-- The point of the cell of the diagonal `{0, 2}` with value `diagValue` on each petal. -/
def diagLimit : (squareLaminated ⊥ bot_le).Cell (distinctPos ℝˣ ℝ) (some true) :=
  ⟨fun μ => configurationSpace.mk fun y : μ.1 => diagValue y.1,
    fun _ k x hx _ => ⟨_, rfl, diagValue_injective.comp fun i j h => hx (Subtype.ext h)⟩,
    fun γ μ ν h => by
      have hγ : ((γ : (⊥ : Subgroup (Equiv.Perm (Fin 4)))) : Equiv.Perm (Fin 4)) = 1 :=
        Subgroup.mem_bot.1 γ.2
      change configurationSpace.mk (fun c : {c // _} => diagValue (Quotient.mk _
        (((γ : (⊥ : Subgroup _)) : Equiv.Perm (Fin 4)) c.1))) = _
      rw [hγ]
      rfl⟩

/-- Along the diagonal `{0, 2}` of the square, the sequence in which `0` and `2` collide converges
in the completion to the point `diagLimit` of the diagonal's cell. -/
theorem tendsto_squareSeq_diagLimit :
    Tendsto (fun n => (squareLaminated ⊥ bot_le).toCompletion (squareSeq n)) atTop
      (𝓝 ⟨some true, diagLimit⟩) := by
  refine tendsto_toCompletion _ _ _ _ fun μ => ⟨diagLimit.2.1 μ, fun n c =>
    ![0, 2, 1 / ((n : ℝ) + 1), 3] c.1, fun _ => rfl, fun y => diagValue y.1, rfl, ?_⟩
  refine tendsto_pi_nhds.2 fun ⟨c, hc⟩ => ?_
  change Tendsto (fun n : ℕ => ![0, 2, 1 / ((n : ℝ) + 1), 3] c) atTop (𝓝 (![0, 2, 0, 3] c))
  fin_cases c
  · exact tendsto_const_nhds
  · exact tendsto_const_nhds
  · exact tendsto_one_div_add_atTop_nhds_zero_nat
  · exact tendsto_const_nhds

/-- The permutations of the square under which `f` is invariant. -/
def invariantPerms (f : Fin 4 → ℝ) : Subgroup (Equiv.Perm (Fin 4)) where
  carrier := {σ | ∀ c, f (σ c) = f c}
  mul_mem' {σ τ} hσ hτ c := (hσ (τ c)).trans (hτ c)
  one_mem' _ := rfl
  inv_mem' {σ} hσ c := by
    change f (σ⁻¹ c) = f c
    rw [← hσ (σ⁻¹ c)]
    simp

/-- Limit data on the diagonal's cell with value `w [c]` at each point of each petal. -/
def cellOfValue (w : Quotient diagGlue → ℝ) : CactiCell ℝˣ ℝ diagGlue :=
  fun μ => configurationSpace.mk fun y : μ.1 => w y.1

theorem injOn_petals {w : Quotient diagGlue → ℝ} (h1 : w (Quotient.mk _ 0) ≠ w (Quotient.mk _ 1))
    (h3 : w (Quotient.mk _ 0) ≠ w (Quotient.mk _ 3)) (μ : cactiPieces diagGlue) :
    InjOn w μ.1 := by
  obtain ⟨μ, hμ⟩ := μ
  rw [cactiPieces_squareLaminated_diag] at hμ
  simp only [mem_insert_iff, mem_singleton_iff] at hμ
  rcases hμ with rfl | rfl
  · exact injOn_pair.2 fun h => absurd h h1
  · exact injOn_pair.2 fun h => absurd h h3

theorem cellOfValue_mem_piecePositive {w : Quotient diagGlue → ℝ}
    (hw : ∀ μ : cactiPieces diagGlue, InjOn w μ.1) (μ : cactiPieces diagGlue) :
    cellOfValue w μ ∈ piecePositive (distinctPos ℝˣ ℝ) diagGlue μ.1 :=
  fun _ x hx _ => ⟨_, rfl, fun i j h => hx (Subtype.ext (hw μ (x i).2 (x j).2 h))⟩

theorem isEquivariantCell_cellOfValue {π : Type*} [Group π] [MulAction π (Fin 4)]
    {w : Quotient diagGlue → ℝ}
    (hw : ∀ (γ : π) c, w (Quotient.mk _ (γ • c)) = w (Quotient.mk _ c)) :
    IsEquivariantCell π (cellOfValue w) := fun γ μ ν h => by
  change configurationSpace.mk (fun c : {c // _} => w (Quotient.mk _ (γ • c.1))) =
    configurationSpace.mk (fun c : {c // _} => w (Quotient.mk _ c.1))
  simp only [hw]

/-- `[0] = [2] ↦ 1`, `[1] ↦ 2`, `[3] ↦ 2`: invariant under the half-turn. -/
def halfTurnValue : Quotient diagGlue → ℝ :=
  Quotient.lift ![1, 2, 1, 2] fun a b (h : diagCollapse true a = diagCollapse true b) => by
    fin_cases a <;> fin_cases b <;> first | exact absurd h (by decide) | simp

/-- `[0] = [2] ↦ 1`, `[1] ↦ 2`, `[3] ↦ 3`: no scaling takes its values `(1, 3)` on `{[0], [3]}` to
its values `(1, 2)` on `{[0], [1]}`. -/
def skewValue : Quotient diagGlue → ℝ :=
  Quotient.lift ![1, 2, 1, 3] fun a b (h : diagCollapse true a = diagCollapse true b) => by
    fin_cases a <;> fin_cases b <;> first | exact absurd h (by decide) | simp

theorem halfTurn_mem_invariantPerms : halfTurn ∈ invariantPerms ![1, 2, 1, 2] := by
  intro c
  fin_cases c <;> rfl

/-- Under the half-turn, the positive limit data `[0] ↦ 1, [1] ↦ 2, [3] ↦ 2` on the petals of the
diagonal `{0, 2}` is a point of the diagonal's cell. -/
theorem exists_cell_halfTurnValue :
    ∃ x : (squareLaminated halfTurnGroup le_rfl).Cell (distinctPos ℝˣ ℝ) (some true),
      x.1 = cellOfValue halfTurnValue :=
  ⟨⟨cellOfValue halfTurnValue,
    cellOfValue_mem_piecePositive (injOn_petals
      (by change (1 : ℝ) ≠ 2; norm_num)
      (by change (1 : ℝ) ≠ 2; norm_num)),
    isEquivariantCell_cellOfValue fun γ c =>
      (Subgroup.zpowers_le.2 halfTurn_mem_invariantPerms γ.2 : ∀ c, _) c⟩, rfl⟩

/-- Under the half-turn, the positive limit data `[0] ↦ 1, [1] ↦ 2, [3] ↦ 3` on the petals of the
diagonal `{0, 2}` is not a point of the diagonal's cell: the half-turn carries the petal
`{[0], [1]}` to `{[0], [3]}`, and no scaling takes `(1, 3)` to `(1, 2)`. -/
theorem not_exists_cell_skewValue :
    (∀ μ, cellOfValue skewValue μ ∈ piecePositive (distinctPos ℝˣ ℝ) diagGlue μ.1) ∧
    ¬∃ x : (squareLaminated halfTurnGroup le_rfl).Cell (distinctPos ℝˣ ℝ) (some true),
      x.1 = cellOfValue skewValue := by
  refine ⟨cellOfValue_mem_piecePositive (injOn_petals
    (by change (1 : ℝ) ≠ 2; norm_num)
    (by change (1 : ℝ) ≠ 3; norm_num)), ?_⟩
  rintro ⟨⟨x, -, hE⟩, rfl⟩
  have hmem : ∀ μ ∈ ({{Quotient.mk _ 0, Quotient.mk _ 1}, {Quotient.mk _ 0, Quotient.mk _ 3}} :
      Set (Set (Quotient diagGlue))), μ ∈ cactiPieces diagGlue := fun μ hμ => by
    rwa [cactiPieces_squareLaminated_diag]
  let μ₁ : cactiPieces diagGlue := ⟨_, hmem _ (Or.inl rfl)⟩
  let μ₃ : cactiPieces diagGlue := ⟨_, hmem _ (Or.inr rfl)⟩
  let γ : halfTurnGroup := ⟨halfTurn, Subgroup.mem_zpowers halfTurn⟩
  have hγ : ∀ c, Quotient.mk diagGlue c ∈ μ₁.1 → Quotient.mk diagGlue (γ • c) ∈ μ₃.1 := by
    intro c hc
    change Quotient.mk diagGlue (c + 2) ∈ ({Quotient.mk _ 0, Quotient.mk _ 3} : Set _)
    change Quotient.mk diagGlue c ∈ ({Quotient.mk _ 0, Quotient.mk _ 1} : Set _) at hc
    simp only [mem_insert_iff, mem_singleton_iff, Quotient.eq] at hc ⊢
    revert c hc; decide
  have e := hE γ μ₁ μ₃ hγ
  change configurationSpace.mk (fun c : {c // _} => skewValue (Quotient.mk _ (c.1 + 2))) =
    configurationSpace.mk (fun c : {c // _} => skewValue (Quotient.mk _ c.1)) at e
  obtain ⟨g, hg⟩ := Quotient.exact e
  have e0 : (g : ℝ) * 1 = 1 := congrFun hg ⟨0, Or.inl rfl⟩
  have e1 : (g : ℝ) * 2 = 3 := congrFun hg ⟨1, Or.inr rfl⟩
  linarith

/-- `[0] = [2] ↦ 1`, `[1] ↦ a`, `[3] ↦ 3` on the petals of the diagonal `{0, 2}`. -/
def skewLineValue (a : ℝ) : Quotient diagGlue → ℝ :=
  Quotient.lift ![1, a, 1, 3] fun x y (h : diagCollapse true x = diagCollapse true y) => by
    fin_cases x <;> fin_cases y <;> first | exact absurd h (by decide) | simp

/-- The point `[0] ↦ 1, [1] ↦ a, [3] ↦ 3` of the cell of the diagonal `{0, 2}` (trivial `π`). -/
def skewCell (a : ℝ) (ha : a ≠ 1) :
    (squareLaminated ⊥ bot_le).Cell (distinctPos ℝˣ ℝ) (some true) :=
  ⟨cellOfValue (skewLineValue a),
    cellOfValue_mem_piecePositive (injOn_petals (by change (1 : ℝ) ≠ a; exact fun h => ha h.symm)
      (by change (1 : ℝ) ≠ 3; norm_num)),
    isEquivariantCell_cellOfValue fun γ c => by
      have hγ : ((γ : (⊥ : Subgroup (Equiv.Perm (Fin 4)))) : Equiv.Perm (Fin 4)) = 1 :=
        Subgroup.mem_bot.1 γ.2
      change _ = _
      simp only [Subgroup.smul_def, hγ, Equiv.Perm.smul_def, Equiv.Perm.coe_one, id]⟩

/-- `skewCell a` as a point of the completion. -/
def skewPt (a : ℝ) (ha : a ≠ 1) :
    (squareLaminated ⊥ bot_le).Completion (distinctPos ℝˣ ℝ) :=
  ⟨some true, skewCell a ha⟩

theorem two_add_one_div_ne_one (n : ℕ) : (2 + 1 / ((n : ℝ) + 1)) ≠ 1 := by
  have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  linarith

/-- Within the cell of the diagonal `{0, 2}`, the points `[0] ↦ 1, [1] ↦ 2 + 1/(n+1), [3] ↦ 3`
converge in the completion to `[0] ↦ 1, [1] ↦ 2, [3] ↦ 3`: the cells of non-empty laminations are
not discrete. -/
theorem tendsto_skewPt :
    Tendsto (fun n : ℕ => skewPt (2 + 1 / ((n : ℝ) + 1)) (two_add_one_div_ne_one n)) atTop
      (𝓝 (skewPt 2 (by norm_num))) := by
  refine tendsto_nhds.2 fun U hU hx => ?_
  obtain ⟨V, hV, hVU⟩ := (@isOpen_induced_iff _ _ _ _ _).1 (hU.1 (some true))
  have hc : Tendsto (fun n : ℕ => cellOfValue (skewLineValue (2 + 1 / ((n : ℝ) + 1)))) atTop
      (𝓝 (cellOfValue (skewLineValue 2))) := by
    refine tendsto_pi_nhds.2 fun μ => (continuous_quotient_mk'.tendsto _).comp ?_
    refine tendsto_pi_nhds.2 fun y => ?_
    obtain ⟨q, hq⟩ := y
    induction q using Quotient.inductionOn with | h c => ?_
    change Tendsto (fun n : ℕ => ![1, 2 + 1 / ((n : ℝ) + 1), 1, 3] c) atTop
      (𝓝 (![1, 2, 1, 3] c))
    fin_cases c
    · exact tendsto_const_nhds
    · simpa using (tendsto_const_nhds (x := (2 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
  have h2 : cellOfValue (skewLineValue 2) ∈ V :=
    (Set.ext_iff.1 hVU (skewCell 2 (by norm_num))).2 hx
  filter_upwards [hc (hV.mem_nhds h2)] with n hn
  exact (Set.ext_iff.1 hVU (skewCell _ (two_add_one_div_ne_one n))).1 hn

/-- The cell condition is `π`-equivariance petal by petal. On the square glued along the diagonal
`{0, 2}`, under the half-turn `c ↦ c + 2`, the limit data `[0] ↦ 1`, `[1] ↦ 2`, `[3] ↦ 4` is not
equivariant: the half-turn carries the petal `{[0], [1]}` to `{[0], [3]}`, and no scaling takes
`(1, 4)` to `(1, 2)`. (A condition imposed only for `γ` carrying all of `C` into one petal would be
vacuous here, as no petal is everything.)
Catalogue: qt-def-completions-b-x-g-s-and-b-a-g-s-of-the-higher-teichm-ller-sp. -/
theorem not_isEquivariantCell_halfTurn_skew :
    ¬IsEquivariantCell (G := ℝˣ) (B := ℝ) (Subgroup.zpowers (Equiv.addRight (2 : Fin 4)))
      (r := Setoid.ker fun x : Fin 4 => if x = 2 then 0 else x)
      fun μ => MulAction.configurationSpace.mk fun y : μ.1 =>
        Quotient.lift (fun c : Fin 4 => (((if c = 2 then 0 else c : Fin 4) : ℕ) : ℝ) + 1)
          (fun _ _ h => congrArg (fun c : Fin 4 => ((c : ℕ) : ℝ) + 1) h) y.1 := by
  intro hE
  have hmem : ∀ μ ∈ ({{Quotient.mk _ 0, Quotient.mk _ 1}, {Quotient.mk _ 0, Quotient.mk _ 3}} :
      Set (Set (Quotient diagGlue))), μ ∈ cactiPieces diagGlue := fun μ hμ => by
    rwa [cactiPieces_squareLaminated_diag]
  let μ₁ : cactiPieces diagGlue := ⟨_, hmem _ (Or.inl rfl)⟩
  let μ₃ : cactiPieces diagGlue := ⟨_, hmem _ (Or.inr rfl)⟩
  let γ : Subgroup.zpowers (Equiv.addRight (2 : Fin 4)) := ⟨_, Subgroup.mem_zpowers _⟩
  have hγ : ∀ c, Quotient.mk diagGlue c ∈ μ₁.1 → Quotient.mk diagGlue (γ • c) ∈ μ₃.1 := by
    intro c hc
    change Quotient.mk diagGlue (c + 2) ∈ ({Quotient.mk _ 0, Quotient.mk _ 3} : Set _)
    change Quotient.mk diagGlue c ∈ ({Quotient.mk _ 0, Quotient.mk _ 1} : Set _) at hc
    simp only [mem_insert_iff, mem_singleton_iff, Quotient.eq] at hc ⊢
    revert c hc; decide
  have e := hE γ μ₁ μ₃ hγ
  change MulAction.configurationSpace.mk (fun c : {c // _} =>
      (((if c.1 + 2 = 2 then 0 else c.1 + 2 : Fin 4) : ℕ) : ℝ) + 1) =
    MulAction.configurationSpace.mk (fun c : {c // _} =>
      (((if c.1 = 2 then 0 else c.1 : Fin 4) : ℕ) : ℝ) + 1) at e
  obtain ⟨g, hg⟩ := Quotient.exact e
  have e0 := congrFun hg ⟨0, Or.inl rfl⟩
  have e1 := congrFun hg ⟨1, Or.inr rfl⟩
  norm_num [Units.smul_def] at e0 e1
  rw [e0] at e1
  norm_num at e1
  exact absurd e1 (by decide)

/-- For a surjective `p : C → C'` this is convergence as printed: the limit `L` of the representatives
exists, takes equal values at points with the same image, and the map `C' → B` that it induces
represents `ψ'`. -/
theorem configurationTendsto_iff_of_surjective {G B C C' : Type*} [Group G] [MulAction G B]
    [TopologicalSpace B] {Pos : Set (configurationSpace G B C')} {p : C → C'}
    (hp : Function.Surjective p) (ψ : ℕ → configurationSpace G B C)
    (ψ' : configurationSpace G B C') :
    ConfigurationTendsto Pos p ψ ψ' ↔ ψ' ∈ Pos ∧ ∃ f : ℕ → C → B,
      (∀ n, configurationSpace.mk (f n) = ψ n) ∧ ∃ L : C → B, Tendsto f atTop (𝓝 L) ∧
        (∀ c c', p c = p c' → L c = L c') ∧
          configurationSpace.mk (L ∘ Function.surjInv hp) = ψ' := by
  constructor
  · rintro ⟨hpos, f, hf, φ, hφ, ht⟩
    refine ⟨hpos, f, hf, φ ∘ p, ht, fun c c' h => by simp [h], ?_⟩
    rw [← hφ]
    congr 1
    funext c'
    simp [Function.surjInv_eq hp]
  · rintro ⟨hpos, f, hf, L, ht, hfac, hrep⟩
    refine ⟨hpos, f, hf, L ∘ Function.surjInv hp, hrep, ?_⟩
    convert ht using 2
    funext c
    exact hfac _ _ (Function.surjInv_eq hp (p c))

/-- The source's `p` is surjective. For `p : Unit → Fin 2` the limit is not unique: the constant
sequence `[1]` converges to `[(1, 1)]` and to `[(1, 2)]`. -/
theorem configurationTendsto_two_limits_of_not_surjective :
    ConfigurationTendsto (G := ℝˣ) univ (fun _ : Unit => (0 : Fin 2))
        (fun _ => configurationSpace.mk fun _ => (1 : ℝ)) (configurationSpace.mk ![1, 1]) ∧
      ConfigurationTendsto (G := ℝˣ) univ (fun _ : Unit => (0 : Fin 2))
        (fun _ => configurationSpace.mk fun _ => (1 : ℝ)) (configurationSpace.mk ![1, 2]) ∧
      (configurationSpace.mk ![1, 1] : configurationSpace ℝˣ ℝ (Fin 2)) ≠
        configurationSpace.mk ![1, 2] := by
  refine ⟨⟨trivial, fun _ _ => 1, fun _ => rfl, ![1, 1], rfl, tendsto_const_nhds⟩,
    ⟨trivial, fun _ _ => 1, fun _ => rfl, ![1, 2], rfl, tendsto_const_nhds⟩, fun h => ?_⟩
  obtain ⟨g, hg⟩ := Quotient.exact h
  have e0 := congrFun hg 0
  have e1 := congrFun hg 1
  simp [Units.smul_def] at e0 e1
  rw [e0] at e1
  norm_num at e1

section Surface

open ComplementaryLemmas.CyclicSet
open scoped goldenRatio

/-- `a` and `b` are the ends of a lift to `ℍ` of one of the closed geodesics `L` on the surface
`ℍ/Γ`: the two fixed points of a conjugate of an element of `L`. -/
def IsLift {Γ : Subgroup (GL (Fin 2) ℝ)} (L : Set Γ) (a b : Γ.extendedFareySet) : Prop :=
  a ≠ b ∧ ∃ γ ∈ L, ∃ g : Γ, γ • g • a = g • a ∧ γ • g • b = g • b

/-- `r` glues the ends of the lifts of finitely many closed geodesics on `ℍ/Γ`, which are simple and
disjoint. -/
structure IsGeodesicGluing {Γ : Subgroup (GL (Fin 2) ℝ)} (r : Setoid Γ.extendedFareySet) :
    Prop where
  exists_geodesics : ∃ L : Set Γ, L.Finite ∧ (∀ γ ∈ L, (γ : GL (Fin 2) ℝ).IsHyperbolic) ∧
    ∀ a b, r a b ↔ a = b ∨ IsLift L a b
  pair : ∀ a b c, r a b → r a c → a = b ∨ a = c ∨ b = c
  nonCrossing : ∀ a b c d, r a b → r c d → ¬(sbtw a c b ∧ sbtw b d a)

/-- The surface `S = ℍ/Γ` with its simple laminations: finite families of disjoint simple closed
geodesics, each recorded by the ends of their lifts to `ℍ`. -/
def surfaceLaminated (Γ : Subgroup (GL (Fin 2) ℝ)) (hΓ : ∀ γ ∈ Γ, 0 < γ.det.val) :
    LaminatedCyclicSet Γ.extendedFareySet Γ where
  sbtw_smul γ _ _ _ h := (sbtw_smul (hΓ γ.1 γ.2)).2 h
  Lamination := {r : Setoid Γ.extendedFareySet // IsGeodesicGluing r}
  empty := ⟨⊥, ⟨∅, finite_empty, fun _ h => h.elim, fun a b =>
    ⟨Or.inl, fun h => h.resolve_right fun ⟨_, _, h, _⟩ => h⟩⟩, fun _ _ _ h _ => Or.inl h,
    fun a b c d h _ hs => by
      obtain rfl : a = b := h
      exact sbtw_irrefl_left_right hs.1⟩
  glue r := r.1
  glue_injective := Subtype.val_injective
  glue_empty := rfl
  glue_smul r γ a b h := by
    obtain ⟨L, -, -, hL⟩ := r.2.exists_geodesics
    rw [hL] at h ⊢
    refine h.imp (congrArg _) fun ⟨hab, δ, hδ, g, ha, hb⟩ =>
      ⟨fun e => hab (smul_left_cancel γ e), δ, hδ, g * γ⁻¹, ?_, ?_⟩
    · rw [mul_smul, inv_smul_smul, ha]
    · rw [mul_smul, inv_smul_smul, hb]
  glue_pair r := r.2.pair
  glue_nonCrossing r := r.2.nonCrossing

theorem det_puncturedTorusGroup_pos : ∀ γ ∈ puncturedTorusGroup, 0 < γ.det.val := fun γ h => by
  rw [det_eq_one_of_mem h]
  exact one_pos

theorem goldenRatio_ne_goldenConj : (φ : OnePoint ℝ) ≠ (ψ : ℝ) := fun h => by
  have := OnePoint.coe_injective h
  linarith [Real.goldenRatio_pos, Real.goldenConj_neg]

/-- The fixed points of `A = (2, 1; 1, 1)` are the ends of its axis. -/
theorem eq_golden_of_smul_eq {x : OnePoint ℝ} (h : puncturedTorusA • x = x) :
    x = (φ : ℝ) ∨ x = (ψ : ℝ) := by
  induction x using OnePoint.rec with
  | infty =>
    rw [OnePoint.smul_infty_eq_self_iff] at h
    norm_num [puncturedTorusA] at h
  | coe x =>
    rw [smul_coe_eq_coe_iff] at h
    have h' : (x - φ) * (x - ψ) = 0 := by
      have e1 := Real.goldenRatio_add_goldenConj
      have e2 := Real.goldenRatio_mul_goldenConj
      simp [puncturedTorusA] at h
      linear_combination -h - x * e1 + e2
    rcases mul_eq_zero.1 h' with h | h
    · exact Or.inl (congrArg _ (sub_eq_zero.1 h))
    · exact Or.inr (congrArg _ (sub_eq_zero.1 h))

/-- The closed geodesic of `A` on the once-punctured torus. -/
abbrev torusCurve : Set puncturedTorusGroup := {⟨_, puncturedTorusA_mem⟩}

/-- The lifts of the closed geodesic of `A` are the translates of the axis of `A`. -/
theorem exists_smul_eq_golden {a b : puncturedTorusGroup.extendedFareySet}
    (h : IsLift torusCurve a b) :
    ∃ g ∈ puncturedTorusGroup, g • a.1 = (φ : ℝ) ∧ g • b.1 = (ψ : ℝ) ∨
      g • a.1 = (ψ : ℝ) ∧ g • b.1 = (φ : ℝ) := by
  obtain ⟨hab, _, rfl, g, ha, hb⟩ := h
  have ha' := eq_golden_of_smul_eq (congrArg Subtype.val ha)
  have hb' := eq_golden_of_smul_eq (congrArg Subtype.val hb)
  have hne : (g • a).1 ≠ (g • b).1 := fun e => hab (smul_left_cancel g (Subtype.ext e))
  refine ⟨g, g.2, ?_⟩
  rcases ha' with ha' | ha' <;> rcases hb' with hb' | hb'
  · exact absurd (ha'.trans hb'.symm) hne
  · exact Or.inl ⟨ha', hb'⟩
  · exact Or.inr ⟨ha', hb'⟩
  · exact absurd (ha'.trans hb'.symm) hne

/-- Two lifts of this geodesic with a common end agree. -/
theorem eq_of_isLift {a b c : puncturedTorusGroup.extendedFareySet} (hb : IsLift torusCurve a b)
    (hc : IsLift torusCurve a c) : b = c := by
  obtain ⟨g, hg, hgab⟩ := exists_smul_eq_golden hb
  obtain ⟨k, hk, hkac⟩ := exists_smul_eq_golden hc
  have hm : k * g⁻¹ ∈ puncturedTorusGroup := mul_mem hk (inv_mem hg)
  have e (x : OnePoint ℝ) : (k * g⁻¹) • g • x = k • x := by rw [mul_smul, inv_smul_smul]
  refine Subtype.ext (smul_left_cancel k ?_)
  rw [← e]
  have ea := e a.1
  have hne := goldenRatio_ne_goldenConj
  rcases hgab with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hkac with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    rw [h1, h3] at ea <;> rw [h2, h4] <;>
    rcases smul_golden_eq hm (by simp only [ea, true_or, or_true]) with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
    simp_all

/-- Two lifts of this geodesic do not cross: it is simple. -/
theorem not_crossing_of_isLift {a b c d : puncturedTorusGroup.extendedFareySet}
    (h : IsLift torusCurve a b) (h' : IsLift torusCurve c d) : ¬(sbtw a c b ∧ sbtw b d a) := by
  intro hs
  obtain ⟨g, hg, hab⟩ := exists_smul_eq_golden h
  obtain ⟨k, hk, hcd⟩ := exists_smul_eq_golden h'
  have hm : g * k⁻¹ ∈ puncturedTorusGroup := mul_mem hg (inv_mem hk)
  have e (x : OnePoint ℝ) : (g * k⁻¹) • k • x = g • x := by rw [mul_smul, inv_smul_smul]
  have hc := e c.1
  have hd := e d.1
  have h1 := (sbtw_smul (det_puncturedTorusGroup_pos g hg)).2 hs.1
  have h2 := (sbtw_smul (det_puncturedTorusGroup_pos g hg)).2 hs.2
  have := not_sbtw_smul_golden hm
  rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases hcd with ⟨hc', hd'⟩ | ⟨hc', hd'⟩ <;>
    rw [ha, hb, ← hc, hc'] at h1 <;> rw [ha, hb, ← hd, hd'] at h2
  · exact this.1 ⟨h1, h2⟩
  · exact this.2 ⟨h1, h2⟩
  · exact this.2 ⟨h2, h1⟩
  · exact this.1 ⟨h2, h1⟩

theorem IsLift.symm {Γ : Subgroup (GL (Fin 2) ℝ)} {L : Set Γ} {a b : Γ.extendedFareySet}
    (h : IsLift L a b) : IsLift L b a :=
  ⟨h.1.symm, h.2.imp fun _ ⟨hγ, g, ha, hb⟩ => ⟨hγ, g, hb, ha⟩⟩

/-- The gluing of the ends of the lifts of the closed geodesic of `A`. -/
def torusGluing : Setoid puncturedTorusGroup.extendedFareySet where
  r a b := a = b ∨ IsLift torusCurve a b
  iseqv :=
    { refl := fun _ => Or.inl rfl
      symm := fun h => h.imp Eq.symm IsLift.symm
      trans := by
        rintro a b c (rfl | hab) (rfl | hbc)
        exacts [Or.inl rfl, Or.inr hbc, Or.inr hab, Or.inl (eq_of_isLift hab.symm hbc)] }

/-- The once-punctured torus `ℍ/Γ`, `Γ` generated by `A = (2, 1; 1, 1)` and `B = (1, 1; 1, 2)`, has a
simple lamination that is not empty: the closed geodesic of `A`. Its lift contains the pair of the
golden ratio and its conjugate. -/
theorem exists_glue_goldenRatio :
    ∃ (l : (surfaceLaminated _ det_puncturedTorusGroup_pos).Lamination)
      (a b : puncturedTorusGroup.extendedFareySet),
      a.1 = (φ : ℝ) ∧ b.1 = (ψ : ℝ) ∧ (surfaceLaminated _ det_puncturedTorusGroup_pos).glue l a b := by
  have hmem (x : ℝ) (hx : puncturedTorusA • (x : OnePoint ℝ) = x) :
      (x : OnePoint ℝ) ∈ puncturedTorusGroup.extendedFareySet :=
    Or.inr ⟨_, puncturedTorusA_mem, det_puncturedTorusGroup_pos _ puncturedTorusA_mem,
      isHyperbolic_puncturedTorusA, hx⟩
  refine ⟨⟨torusGluing, ⟨torusCurve, finite_singleton _,
    fun γ h => h ▸ isHyperbolic_puncturedTorusA, fun _ _ => Iff.rfl⟩, ?_, ?_⟩,
    ⟨_, hmem _ puncturedTorusA_smul_goldenRatio⟩, ⟨_, hmem _ puncturedTorusA_smul_goldenConj⟩,
    rfl, rfl, Or.inr ⟨fun e => goldenRatio_ne_goldenConj (congrArg Subtype.val e), _, rfl, 1, ?_, ?_⟩⟩
  · rintro a b c (rfl | hb) (rfl | hc)
    exacts [Or.inl rfl, Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr (eq_of_isLift hb hc))]
  · rintro a b c d (rfl | h) (rfl | h') hs
    · exact sbtw_irrefl_left_right hs.1
    · exact sbtw_irrefl_left_right hs.1
    · exact sbtw_asymm hs.1 hs.2
    · exact not_crossing_of_isLift h h' hs
  · rw [one_smul]
    exact Subtype.ext puncturedTorusA_smul_goldenRatio
  · rw [one_smul]
    exact Subtype.ext puncturedTorusA_smul_goldenConj

end Surface

section Decorated

open ComplementaryLemmas.SignedVector Matrix.SpecialLinearGroup Matrix.SpecialLinearGroup.FourPointPrep

/-- Matrices whose first columns are the vectors `(1, 0)`, `(0, -1)`, `(-1, -1)`, `(-2, -1)`. -/
def squareMatrix : Fin 4 → SLR :=
  ![1, -(unitri 0 * W ℝ), -(unitri 1 * W ℝ), -(unitri (1 + 1) * W ℝ)]

/-- The vector at `q`, seen from `p`: past the end of the list the sign changes. -/
def vectorFrom (p q : Fin 4) : SLR := if p ≤ q then squareMatrix q else -squareMatrix q

theorem isClockwise_vectorFrom {p q r : Fin 4} (h : sbtw p q r ∨ p = q ∧ q ≠ r) :
    IsClockwise (vectorFrom p q) (vectorFrom p r) := by
  have e (a : ℝ) : ((unitri a * W ℝ : SLR) : Matrix (Fin 2) (Fin 2) ℝ) = !![a, -1; 1, 0] :=
    unitri_mul_W a
  fin_cases p <;> fin_cases q <;> fin_cases r <;> first
    | exact absurd h (by decide)
    | (simp [IsClockwise, vectorFrom, squareMatrix, e])

theorem coe_vectorFrom (p q : Fin 4) : (vectorFrom p q : SignedFlag) = squareMatrix q := by
  unfold vectorFrom
  split_ifs
  · rfl
  · refine QuotientGroup.eq.2 ?_
    have : (-squareMatrix q)⁻¹ * squareMatrix q = -1 := by
      rw [inv_mul_eq_iff_eq_mul]
      simp
    rw [this]
    constructor <;> simp

/-- The `A`-spaces are not empty: with affine flags up to `s_G` the square has a positive decorated
configuration for `SL₂(ℝ)`. -/
theorem nonempty_decorated_square :
    (positiveFixedConfigurations (Fin 4) (ComplementaryLemmas.decoratedPositive univ lineOf
      (positiveConfigurations 1) vectorPositive) (⊥ : Subgroup (Equiv.Perm (Fin 4)))).Nonempty := by
  refine ⟨configurationSpace.mk fun i => Sum.inr (squareMatrix i : SignedFlag), ?_, fun γ => ?_⟩
  · intro k x hx hs
    refine ⟨fun i => Sum.inr (squareMatrix (x i) : SignedFlag), rfl, fun i => by simp, ?_, ?_⟩
    · have e : ∀ i, lineOf (squareMatrix i) = beta 1 i := fun i => by
        fin_cases i
        · rfl
        all_goals
          refine (flag_eq_iff _ _).2 ?_
          simp [squareMatrix, mul_comm]
      change configurationSpace.mk (fun i => lineOf (squareMatrix (x i))) ∈ _
      rw [show (fun i => lineOf (squareMatrix (x i))) = beta 1 ∘ x from funext fun i => e (x i)]
      exact isPositiveMap_beta one_pos k x hx hs
    · intro m i a hi ha
      have ha' : a = fun j => (squareMatrix (x (i j)) : SignedFlag) :=
        funext fun j => (Sum.inr_injective (congrFun ha j)).symm
      subst ha'
      cases m with
      | zero => exact ⟨fun j => j.elim0, congrArg _ (funext fun j => j.elim0), fun j => j.elim0⟩
      | succ m =>
        refine ⟨fun j => vectorFrom (x (i 0)) (x (i j)),
          congrArg _ (funext fun j => coe_vectorFrom _ _), fun j l hjl => isClockwise_vectorFrom ?_⟩
        rcases eq_or_ne j 0 with rfl | hj
        · exact Or.inr ⟨rfl, fun h => hjl.ne (hi.injective (hx h))⟩
        · exact Or.inl (hs _ _ _ (hi (Fin.pos_iff_ne_zero.2 hj)) (hi hjl))
  · obtain rfl : γ = 1 := Subsingleton.elim _ _
    simp
    rfl

/-- The stabiliser `U` of the vector `e₁`. -/
def vectorStabilizer : Subgroup SLR where
  carrier := {g | g.1 1 0 = 0 ∧ g.1 0 0 = 1}
  mul_mem' {a b} ha hb := by
    refine ⟨?_, ?_⟩ <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ha.1, ha.2, hb.1, hb.2]
  one_mem' := by simp
  inv_mem' {g} h := by
    have hd : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact g.2
    rw [h.1, h.2] at hd
    refine ⟨?_, ?_⟩ <;> simp [Matrix.adjugate_fin_two, h.1]
    linarith

/-- Elements of one coset of `U` have the same first column. -/
theorem column_eq {g h : SLR} (e : (g : SLR ⧸ vectorStabilizer) = h) :
    g.1 0 0 = h.1 0 0 ∧ g.1 1 0 = h.1 1 0 := by
  obtain ⟨u, hu, rfl⟩ : ∃ u ∈ vectorStabilizer, h = g * u :=
    ⟨g⁻¹ * h, QuotientGroup.eq.1 e, by group⟩
  refine ⟨?_, ?_⟩ <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hu.1, hu.2]

/-- The turn from one vector to another is invariant under `SL₂(ℝ)`. -/
theorem isClockwise_mul_iff (c g h : SLR) : IsClockwise (c * g) (c * h) ↔ IsClockwise g h := by
  have hc : c.1 0 0 * c.1 1 1 - c.1 0 1 * c.1 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact c.2
  have e : (c * g).1 0 0 * (c * h).1 1 0 - (c * g).1 1 0 * (c * h).1 0 0 =
      g.1 0 0 * h.1 1 0 - g.1 1 0 * h.1 0 0 := by
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination (g.1 0 0 * h.1 1 0 - g.1 1 0 * h.1 0 0) * hc
  unfold IsClockwise
  rw [← sub_neg, e, sub_neg]

/-- Without the division by `s_G` there is no positive decorated configuration at all: for vectors
that are not taken up to sign, two points would have to turn clockwise in both orders. -/
theorem isEmpty_decorated_of_vector (flag : SLR ⧸ vectorStabilizer → FlagVariety 1 ℝ) :
    positiveFixedConfigurations (Fin 4) (ComplementaryLemmas.decoratedPositive univ flag
      (positiveConfigurations 1) fun k => {ψ | ∃ g : Fin k → SLR,
        configurationSpace.mk (fun i => (g i : SLR ⧸ vectorStabilizer)) = ψ ∧
          ∀ i j, i < j → IsClockwise (g i) (g j)}) (⊥ : Subgroup (Equiv.Perm (Fin 4))) = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun ψ hψ => ?_
  induction ψ using Quotient.inductionOn with | h f => ?_
  have key : ∀ x : Fin 2 → Fin 4, Function.Injective x → ∃ (c : SLR) (g : Fin 2 → SLR),
      (∀ i, c • f (x i) = Sum.inr (g i : SLR ⧸ vectorStabilizer)) ∧ IsClockwise (g 0) (g 1) := by
    intro x hx
    obtain ⟨f', hf', hR, -, hA⟩ := hψ.1 2 x hx fun i j l hij hjl => by omega
    have hR' : ∀ i, ∃ a, f' i = Sum.inr a := fun i => Sum.isRight_iff.1 ((hR i).2 (mem_univ _))
    choose a ha using hR'
    obtain ⟨g, hg, hcl⟩ := hA 2 id a strictMono_id (funext ha)
    obtain ⟨c, hc⟩ := (mk_eq_mk_iff _ _).1 hf'
    obtain ⟨d, hd⟩ := (mk_eq_mk_iff _ _).1 hg
    refine ⟨d * c, g, fun i => ?_, hcl 0 1 (by decide)⟩
    have h1 : c • f (x i) = f' i := congrFun hc i
    have h2 : d • a i = (g i : SLR ⧸ vectorStabilizer) := congrFun hd i
    rw [mul_smul, h1, ha, ← h2]
    rfl
  obtain ⟨c, g, hg, h1⟩ := key ![0, 1] (by decide)
  obtain ⟨d, h, hh, h2⟩ := key ![1, 0] (by decide)
  have e (p : Fin 4) (u v : SLR) (hu : c • f p = Sum.inr (u : SLR ⧸ vectorStabilizer))
      (hv : d • f p = Sum.inr (v : SLR ⧸ vectorStabilizer)) :
      ((c * d⁻¹ * v : SLR) : SLR ⧸ vectorStabilizer) = u := by
    have h3 : (c * d⁻¹) • d • f p = Sum.inr (u : SLR ⧸ vectorStabilizer) := by
      rw [mul_smul, inv_smul_smul, hu]
    rw [hv] at h3
    exact Sum.inr_injective h3
  have e0 := column_eq (e 0 _ _ (hg 0) (hh 1))
  have e1 := column_eq (e 1 _ _ (hg 1) (hh 0))
  have h3 := (isClockwise_mul_iff (c * d⁻¹) (h 0) (h 1)).2 h2
  unfold IsClockwise at h1 h3
  rw [e0.1, e0.2, e1.1, e1.2] at h3
  linarith

end Decorated

end HigherTeichmuller.Sanity
