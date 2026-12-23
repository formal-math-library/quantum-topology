import Canon.Skein.Teichmuller.Universal
import Canon.Skein.Teichmuller.Higher.Positive
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Order.Circular.ZMod
import Canon.Skein.Teichmuller.Penner

noncomputable section

open Matrix Filter Topology OnePoint SymplecticPlane MulAction Matrix.SpecialLinearGroup
open scoped MatrixGroups LinearAlgebra.Projectivization

namespace UniversalSanity

/-- `e₀ = (1, 0) ≠ 0`. -/
theorem ne10 : (![1, 0] : Fin 2 → ℝ) ≠ 0 := fun e => by simpa using congrFun e 0

/-- `(1, 1) ≠ 0`. -/
theorem ne11 : (![1, 1] : Fin 2 → ℝ) ≠ 0 := fun e => by simpa using congrFun e 0

/-- `e₁ = (0, 1) ≠ 0`. -/
theorem ne01 : (![0, 1] : Fin 2 → ℝ) ≠ 0 := fun e => by simpa using congrFun e 1

/-- A strictly cyclically ordered triple consists of distinct points. -/
theorem sbtw_ne {α : Type*} [CircularOrder α] {a b c : α} (h : sbtw a b c) :
    a ≠ b ∧ b ≠ c ∧ a ≠ c :=
  ⟨fun e => by subst e; exact sbtw_irrefl_left h, fun e => by subst e; exact sbtw_irrefl_right h,
    fun e => by subst e; exact sbtw_irrefl_left_right h⟩

/-- `0, 1, ∞` are in cyclic order on `P¹(ℝ)`. -/
theorem sbtw_zero_one_infty_real :
    sbtw ((0 : ℝ) : OnePoint ℝ) ((1 : ℝ) : OnePoint ℝ) ∞ := by
  show ((0 : ℝ) : WithTop ℝ) < ((1 : ℝ) : WithTop ℝ) ∧ ((1 : ℝ) : WithTop ℝ) < ⊤ ∨ _
  exact Or.inl ⟨by simp, by simp⟩

/-- `0, 1, ∞` are in cyclic order on `P¹(ℚ)`. -/
theorem sbtw_zero_one_infty_rat :
    sbtw ((0 : ℚ) : OnePoint ℚ) ((1 : ℚ) : OnePoint ℚ) ∞ := by
  show ((0 : ℚ) : WithTop ℚ) < ((1 : ℚ) : WithTop ℚ) ∧ ((1 : ℚ) : WithTop ℚ) < ⊤ ∨ _
  exact Or.inl ⟨by simp, by simp⟩

/-- Test (normalisation): `ω(e₀, e₁) = 1`; a sign-flipped `ω` fails.
Catalogue: qt-def-quadratic-form-on-s-v2-induced-by-a-symplectic-form. -/
theorem omega_basis : omega ![1, 0] ![0, 1] = 1 := by
  simp [omega]

/-- Characterisation: `ω` is alternating, `ω(v, v) = 0`; a symmetric form fails.
Catalogue: qt-def-quadratic-form-on-s-v2-induced-by-a-symplectic-form. -/
theorem omega_self (v : Fin 2 → ℝ) : omega v v = 0 := by
  unfold omega; ring

/-- Test (FG's defining formula):
`(v₁·v₂, v₃·v₄) = ½(ω(v₁,v₃)ω(v₂,v₄) + ω(v₁,v₄)ω(v₂,v₃))`.
Catalogue: qt-def-quadratic-form-on-s-v2-induced-by-a-symplectic-form. -/
theorem symplecticSquareForm_symmetricProduct (v₁ v₂ v₃ v₄ : Fin 2 → ℝ) :
    symplecticSquareForm (symmetricProduct v₁ v₂) (symmetricProduct v₃ v₄) =
      (1 / 2) * (omega v₁ v₃ * omega v₂ v₄ + omega v₁ v₄ * omega v₂ v₃) := by
  simp [symplecticSquareForm, symmetricProduct, omega, vecMulVec_apply]
  ring

/-- Test (11.1): `(s(v), s(w)) = ω(v, w)²`, and each `s(v)` is isotropic.
Catalogue: qt-def-quadratic-form-on-s-v2-induced-by-a-symplectic-form. -/
theorem symplecticSquareForm_square (v w : Fin 2 → ℝ) :
    symplecticSquareForm (square v) (square w) = omega v w ^ 2 ∧
      symplecticSquareForm (square v) (square v) = 0 := by
  refine ⟨?_, ?_⟩ <;>
    simp [symplecticSquareForm, square, symmetricProduct, omega, vecMulVec_apply] <;> ring

/-- Non-instance: `−s(e₀)` lies on the other nappe, not on `Q⁺`.
Catalogue: qt-def-the-isotropic-cone-q-and-its-identification-with-rp. -/
theorem neg_square_not_mem : -square ![1, 0] ∉ isotropicHalfCone := by
  rintro ⟨v, -, h⟩
  have := congrArg (fun P : symmetricSquare => (P : Matrix (Fin 2) (Fin 2) ℝ) 0 0) h
  simp [square, symmetricProduct, vecMulVec_apply] at this
  nlinarith [sq_nonneg (v 0)]

/-- Degenerate non-instance: the apex `0` of the cone is not in `Q⁺` (`s(v) = 0` forces `v = 0`,
read on the diagonal entries `v₀²`, `v₁²`).
Catalogue: qt-def-the-isotropic-cone-q-and-its-identification-with-rp. -/
theorem zero_not_mem_isotropicHalfCone : (0 : symmetricSquare) ∉ isotropicHalfCone := by
  rintro ⟨v, hv, h⟩
  have h0 := congrArg (fun P : symmetricSquare => (P : Matrix (Fin 2) (Fin 2) ℝ) 0 0) h
  have h1 := congrArg (fun P : symmetricSquare => (P : Matrix (Fin 2) (Fin 2) ℝ) 1 1) h
  simp only [square, symmetricProduct, one_div, smul_add, Fin.isValue, Matrix.add_apply,
    Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, ZeroMemClass.coe_zero, Matrix.zero_apply,
    add_self_eq_zero, mul_eq_zero, inv_eq_zero, OfNat.ofNat_ne_zero, or_self, false_or] at h0 h1
  exact hv (by
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, h0, Pi.zero_apply]
    · simp only [Fin.mk_one, Fin.isValue, h1, Pi.zero_apply])

/-- Characterisation: the projection `Q⁺ → PV₂` sends `s(v)` to the line of `v`.
Catalogue: qt-def-the-isotropic-cone-q-and-its-identification-with-rp. -/
theorem coneProjection_square (v : Fin 2 → ℝ) (hv : v ≠ 0) :
    coneProjection ⟨square v, v, hv, rfl⟩ = Projectivization.mk ℝ v hv := by
  unfold coneProjection
  split_ifs with h
  · have h0 : v 0 = 0 := by
      simp [square, symmetricProduct, vecMulVec_apply] at h
      nlinarith [sq_nonneg (v 0)]
    have h1 : v 1 ≠ 0 := fun h1 => hv (by ext i; fin_cases i <;> simp [h0, h1])
    refine (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).2 ⟨(v 1)⁻¹, ?_⟩
    ext i; fin_cases i <;> simp [h0, h1]
  · refine (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).2 ⟨v 0, ?_⟩
    ext i; fin_cases i <;> simp [square, symmetricProduct, vecMulVec_apply] <;> ring

/-- Test (orientation): the lines of `e₀`, `e₀ + e₁`, `e₁` are met in this order
counterclockwise.
Catalogue: qt-def-the-isotropic-cone-q-and-its-identification-with-rp. -/
theorem sbtw_lines : sbtw (Projectivization.mk ℝ ![1, 0] ne10)
    (Projectivization.mk ℝ ![1, 1] ne11) (Projectivization.mk ℝ ![0, 1] ne01) := by
  change sbtw ((equivProjectivization ℝ).symm (Projectivization.mk ℝ ![0, 1] ne01))
    ((equivProjectivization ℝ).symm (Projectivization.mk ℝ ![1, 1] ne11))
    ((equivProjectivization ℝ).symm (Projectivization.mk ℝ ![1, 0] ne10))
  rw [equivProjectivization_symm_apply_mk, equivProjectivization_symm_apply_mk,
    equivProjectivization_symm_apply_mk]
  simpa using sbtw_zero_one_infty_real

/-- The points `s(e₀)`, `s(e₀ + e₁)`, `s(e₁)` of `Q⁺`. -/
def standardTriple : Fin 3 → isotropicHalfCone :=
  ![⟨square ![1, 0], _, ne10, rfl⟩, ⟨square ![1, 1], _, ne11, rfl⟩,
    ⟨square ![0, 1], _, ne01, rfl⟩]

/-- Instance: `(s(e₀), s(e₀ + e₁), s(e₁))` is a positive configuration.
Catalogue: qt-def-positive-cyclic-configurations-of-points-on-the-cone-q. -/
theorem isPositiveConeTuple_standardTriple : IsPositiveConeTuple standardTriple := by
  have hs := sbtw_lines
  rw [← coneProjection_square _ ne10, ← coneProjection_square _ ne11,
    ← coneProjection_square _ ne01] at hs
  obtain ⟨hab, hbc, hac⟩ := sbtw_ne hs
  refine ⟨fun i j h => ?_, fun i j k hij hjk => ?_⟩
  · fin_cases i <;> fin_cases j <;> first | rfl | (simp [standardTriple] at h; first
      | exact absurd h hab | exact absurd h.symm hab | exact absurd h hbc
      | exact absurd h.symm hbc | exact absurd h hac | exact absurd h.symm hac)
  · fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [standardTriple] at hij hjk ⊢
    exact hs

/-- Non-instance: the reversed triple `(s(e₁), s(e₀ + e₁), s(e₀))` is not positive.
Catalogue: qt-def-positive-cyclic-configurations-of-points-on-the-cone-q. -/
theorem not_isPositiveConeTuple_reverse :
    ¬IsPositiveConeTuple ![standardTriple 2, standardTriple 1, standardTriple 0] := by
  intro h
  have hs := isPositiveConeTuple_standardTriple.2 0 1 2 (by decide) (by decide)
  exact not_sbtw_of_btw hs.btw (h.2 0 1 2 (by decide) (by decide))

/-- Degenerate non-instance: a repeated point `(q, q)` is not a positive configuration.
Catalogue: qt-def-positive-cyclic-configurations-of-points-on-the-cone-q. -/
theorem not_isPositiveConeTuple_const (q : isotropicHalfCone) : ¬IsPositiveConeTuple ![q, q] :=
  fun h => absurd (h.1 (a₁ := 0) (a₂ := 1) rfl) (by decide)

/-- Instance: the class of the standard triple lies in `Conf⁺₃(Q⁺)`, and its cyclic class in
`CConf⁺₃(Q⁺)`; a space read with the clockwise labelling fails.
Catalogue: qt-def-positive-cyclic-configurations-of-points-on-the-cone-q. -/
theorem mk_standardTriple_mem :
    configurationSpace.mk (G := SL(2, ℝ)) standardTriple ∈ positiveConeConfigurations 3 ∧
      Quot.mk _ (configurationSpace.mk (G := SL(2, ℝ)) standardTriple) ∈
        positiveCyclicConeConfigurations 3 :=
  ⟨⟨_, isPositiveConeTuple_standardTriple, rfl⟩,
    ⟨_, ⟨_, isPositiveConeTuple_standardTriple, rfl⟩, rfl⟩⟩

/-- Instance: the ray of `(1, 1)` is rational (its unit vector is not: `S¹(ℚ)` is not the set
of rational points of the unit circle).
Catalogue: qt-con-double-cover-s-1-r-p-1-r-by-rays-its-rational-points-s-1-q-a. -/
theorem ray_one_one_mem_ratPoints : rayOfNeZero ℝ _ ne11 ∈ Module.Ray.ratPoints := by
  refine ⟨![1, 1], fun e => by simpa using congrFun e 0, ?_⟩
  congr 1
  ext i; fin_cases i <;> simp

/-- Test (orientation): the ray of `e₁` is at angle `π/2`, counterclockwise from `e₀`.
Catalogue: qt-con-double-cover-s-1-r-p-1-r-by-rays-its-rational-points-s-1-q-a. -/
theorem ccwAngle_ray_e1 :
    Module.Ray.ccwAngle (rayOfNeZero ℝ _ ne01) = ((Real.pi / 2 : ℝ) : Real.Angle) := by
  change Module.Ray.vectorAngle ![0, 1] = _
  have : (⟨(![0, 1] : Fin 2 → ℝ) 0, (![0, 1] : Fin 2 → ℝ) 1⟩ : ℂ) = Complex.I :=
    Complex.ext (by simp) (by simp)
  rw [Module.Ray.vectorAngle, this, Complex.arg_I]

/-- Characterisation: the antipodal involution is a deck transformation of `S¹(ℝ) → P¹(ℝ)`.
Catalogue: qt-con-double-cover-s-1-r-p-1-r-by-rays-its-rational-points-s-1-q-a. -/
theorem toProjectivization_neg (r : Module.Ray ℝ (Fin 2 → ℝ)) :
    Module.Ray.toProjectivization (-r) = Module.Ray.toProjectivization r := by
  induction r using Module.Ray.ind with
  | h v hv =>
    rw [neg_rayOfNeZero]
    exact (Projectivization.mk_eq_mk_iff ℝ _ _ _ hv).2 ⟨-1, by simp; rfl⟩

/-- Characterisation: `S¹(ℚ)` is stable under the antipodal involution `s`; a set of rays not
closed under `s` fails.
Catalogue: qt-con-double-cover-s-1-r-p-1-r-by-rays-its-rational-points-s-1-q-a. -/
theorem ratPoints_neg {r : Module.Ray ℝ (Fin 2 → ℝ)} (hr : r ∈ Module.Ray.ratPoints) :
    -r ∈ Module.Ray.ratPoints := by
  obtain ⟨v, hv, rfl⟩ := hr
  have hv' : (fun i => ((-v) i : ℝ)) ≠ 0 := by
    intro h; apply hv; ext i; simpa using congrFun h i
  refine ⟨-v, hv', ?_⟩
  rw [neg_rayOfNeZero]
  congr 1
  ext i; simp

/-- `(1, √2) ≠ 0`. -/
theorem ne_sqrt2 : (![1, Real.sqrt 2] : Fin 2 → ℝ) ≠ 0 := fun e => by simpa using congrFun e 0

/-- Non-instance: the ray of slope `√2` is not rational; `S¹(ℚ) = S¹(ℝ)` fails.
Catalogue: qt-con-double-cover-s-1-r-p-1-r-by-rays-its-rational-points-s-1-q-a. -/
theorem sqrt2_ray_not_mem_ratPoints : rayOfNeZero ℝ _ ne_sqrt2 ∉ Module.Ray.ratPoints := by
  rintro ⟨v, hv, h⟩
  rw [ray_eq_iff] at h
  obtain ⟨r₁, r₂, h₁, h₂, he⟩ := h.exists_pos hv ne_sqrt2
  have e0 := congrFun he 0
  have e1 := congrFun he 1
  simp at e0 e1
  have hv0 : (v 0 : ℝ) ≠ 0 := by
    intro h0; rw [h0] at e0; linarith
  have key : (v 1 : ℝ) = √2 * v 0 :=
    mul_left_cancel₀ h₁.ne' (by rw [e1, ← e0]; ring)
  apply irrational_sqrt_two.ne_rat (v 1 / v 0)
  push_cast
  rw [key]
  field_simp

/-- The cast `ℚ² → ℝ²` of a vector. -/
def castVec (v : Fin 2 → ℚ) : Fin 2 → ℝ := fun i => (v i : ℝ)

/-- The cast of a nonzero vector is nonzero. -/
theorem castVec_ne_zero {v : Fin 2 → ℚ} (hv : v ≠ 0) : castVec v ≠ 0 := fun h =>
  hv (funext fun i => by simpa [castVec] using congrFun h i)

/-- Base change of rays `ℚ² → ℝ²`, `[v]₊ ↦ [v]₊`, on the library's earlier `S¹(ℚ)`
(`HigherTeichmuller.RationalRay` of `Canon.Skein.Teichmuller.Higher.Positive`). -/
def rationalRayToReal : HigherTeichmuller.RationalRay → Module.Ray ℝ (Fin 2 → ℝ) :=
  Quotient.lift (fun v : RayVector ℚ (Fin 2 → ℚ) => rayOfNeZero ℝ _ (castVec_ne_zero v.2))
    fun v w h => by
      obtain ⟨r₁, r₂, h₁, h₂, e⟩ := SameRay.exists_pos (show SameRay ℚ v.1 w.1 from h) v.2 w.2
      refine (ray_eq_iff _ _).2 (Or.inr (Or.inr ⟨r₁, r₂, by exact_mod_cast h₁,
        by exact_mod_cast h₂, funext fun i => ?_⟩))
      have := congrFun e i
      simp only [Pi.smul_apply, smul_eq_mul] at this
      simp only [castVec, Pi.smul_apply, smul_eq_mul]
      exact_mod_cast this

/-- Characterisation (agreement with the library's `S¹(ℚ)`): `ratPoints` is exactly the image
of `HigherTeichmuller.RationalRay = Module.Ray ℚ ℚ²` under base change of rays `ℚ² → ℝ²`; a
`ratPoints` missing rational rays, or containing an irrational one, fails.
Catalogue: qt-con-double-cover-s-1-r-p-1-r-by-rays-its-rational-points-s-1-q-a. -/
theorem ratPoints_eq_range_rationalRayToReal :
    Module.Ray.ratPoints = Set.range rationalRayToReal := by
  ext r
  constructor
  · rintro ⟨v, hv, rfl⟩
    have hv' : v ≠ 0 := by rintro rfl; exact hv (funext fun i => by simp)
    exact ⟨rayOfNeZero ℚ v hv', rfl⟩
  · rintro ⟨s, rfl⟩
    induction s using Module.Ray.ind with
    | h v hv => exact ⟨v, castVec_ne_zero hv, rfl⟩

/-- Instance: in the cyclic set `Fin 5` ordered `0, 1, 2, 3, 4`, `2` is on the arc between `1`
and `4` outside of `0`.
Catalogue: qt-def-arc-between-two-points-of-a-cyclic-set-outside-a-third. -/
theorem two_mem_arcOutside : (2 : Fin 5) ∈ CircularOrder.arcOutside 0 1 4 :=
  ⟨Or.inl ⟨by decide, by decide⟩, Or.inl ⟨by decide, by decide⟩,
    Or.inr (Or.inr ⟨by decide, by decide⟩), Or.inr (Or.inl ⟨by decide, by decide⟩)⟩

/-- Degenerate non-instance: `a` is never on the arc outside of `a`.
Catalogue: qt-def-arc-between-two-points-of-a-cyclic-set-outside-a-third. -/
theorem not_mem_arcOutside_self {α : Type*} [CircularOrder α] (a b c : α) :
    a ∉ CircularOrder.arcOutside a b c :=
  fun h => sbtw_irrefl_left_right h.1

/-- Characterisation: the arc between `b` and `c` outside `a` is empty unless `(a, b, c)` is
cyclically ordered; an arc forgetting `a` (`{d | sbtw b d c}`) fails.
Catalogue: qt-def-arc-between-two-points-of-a-cyclic-set-outside-a-third. -/
theorem sbtw_of_mem_arcOutside {α : Type*} [CircularOrder α] {a b c d : α}
    (h : d ∈ CircularOrder.arcOutside a b c) : sbtw a b c := by
  obtain ⟨-, -, -, h4⟩ := h
  exact sbtw_cyclic_left h4

/-- Degenerate: on a finite cyclic set there is no compatible sequence, so every map is
semi-continuous from the left.
Catalogue: qt-def-semi-continuity-from-the-left-right-of-a-map-or-configuratio. -/
theorem isSemicontinuousLeft_of_finite {α β : Type*} [CircularOrder α] [Finite α]
    [TopologicalSpace β] (φ : α → β) : CircularOrder.IsSemicontinuousLeft φ := by
  intro c hc
  exfalso
  refine not_injective_infinite_finite c fun i j hij => ?_
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have := hc i j (j + 1) h (Nat.lt_succ_self j)
    rw [hij] at this
    exact sbtw_irrefl_left this
  · have := hc j i (i + 1) h (Nat.lt_succ_self i)
    rw [hij] at this
    exact sbtw_irrefl_left this

/-- Non-instance: `ℚ ↪ ℝ` is not semi-continuous from the left (`ℚ` cyclically ordered as a
line): along `0, 1, 2, …` it diverges.
Catalogue: qt-def-semi-continuity-from-the-left-right-of-a-map-or-configuratio. -/
theorem not_isSemicontinuousLeft_cast :
    ¬@CircularOrder.IsSemicontinuousLeft ℚ ℝ (LinearOrder.toCircularOrder ℚ) _
      ((↑) : ℚ → ℝ) := by
  intro h
  obtain ⟨x, hx⟩ := h (fun n => (n : ℚ)) fun i j k hij hjk =>
    Or.inl ⟨by exact_mod_cast hij, by exact_mod_cast hjk⟩
  have ht : Tendsto (fun n : ℕ => ((n : ℚ) : ℝ)) atTop atTop := by
    simpa using tendsto_natCast_atTop_atTop
  exact not_tendsto_nhds_of_tendsto_atTop ht x hx

/-- Characterisation: semi-continuity from the right is the left notion along sequences met
in the OPPOSITE cyclic order; a right notion that forgets the reversal fails.
Catalogue: qt-def-semi-continuity-from-the-left-right-of-a-map-or-configuratio. -/
theorem isSemicontinuousRight_iff {α β : Type*} [CircularOrder α] [TopologicalSpace β]
    (φ : α → β) : CircularOrder.IsSemicontinuousRight φ ↔ ∀ c : ℕ → α,
      (∀ i j k, i < j → j < k → sbtw (c k) (c j) (c i)) →
        ∃ x, Tendsto (φ ∘ c) atTop (𝓝 x) :=
  Iff.rfl

/-- Degenerate: on a finite cyclic set a configuration of flags is semi-continuous from the
left exactly when it is positive; a notion dropping positivity fails.
Catalogue: qt-def-semi-continuity-from-the-left-right-of-a-map-or-configuratio. -/
theorem isSemicontinuousLeftConfiguration_fin_iff (n : ℕ)
    (x : configurationSpace (SpecialLinearGroup (Fin (n + 1)) ℝ) (FlagVariety n ℝ) (Fin 5)) :
    IsSemicontinuousLeftConfiguration n x ↔ x ∈ positiveMapConfigurations n (Fin 5) := by
  refine ⟨And.left, fun h => ⟨h, ?_⟩⟩
  obtain ⟨β, -, rfl⟩ := h
  exact ⟨β, rfl, isSemicontinuousLeft_of_finite β⟩

/-- Degenerate: on a finite cyclic set a configuration of flags is semi-continuous from the
right exactly when it is positive for the order of `C` ITSELF (only the semi-continuity is read
in the opposite order); a right notion dropping positivity, or asking positivity for the
opposite order (`IsSemicontinuousLeftConfiguration` with `o.reverse`), fails.
Catalogue: qt-def-semi-continuity-from-the-left-right-of-a-map-or-configuratio. -/
theorem isSemicontinuousRightConfiguration_fin_iff (n : ℕ)
    (x : configurationSpace (SpecialLinearGroup (Fin (n + 1)) ℝ) (FlagVariety n ℝ) (Fin 5)) :
    IsSemicontinuousRightConfiguration n x ↔ x ∈ positiveMapConfigurations n (Fin 5) := by
  refine ⟨And.left, fun h => ⟨h, ?_⟩⟩
  obtain ⟨β, -, rfl⟩ := h
  exact ⟨β, rfl, @isSemicontinuousLeft_of_finite _ _ (CircularOrder.reverse inferInstance) _ _ β⟩

section PositiveComponent

open Projectivization

/-- The standard lift `(t, 1)` or `(1, 0)` of a point of `P¹(ℝ)`. -/
def rep (x : OnePoint ℝ) : Fin 2 → ℝ := x.elim ![1, 0] fun t => ![t, 1]

/-- The standard lift is nonzero. -/
theorem rep_ne_zero (x : OnePoint ℝ) : rep x ≠ 0 := by
  induction x using OnePoint.rec with
  | infty => exact ne10
  | coe t => exact fun e => by simpa [rep] using congrFun e 1

/-- Mathlib's chart sends `x` to the line of its standard lift. -/
theorem equivProjectivization_eq_mk (x : OnePoint ℝ) :
    equivProjectivization ℝ x = mk ℝ (rep x) (rep_ne_zero x) := by
  induction x using OnePoint.rec <;> rfl

/-- `ω(a u, b v) = a b ω(u, v)`. -/
theorem omega_smul (a b : ℝ) (u v : Fin 2 → ℝ) : omega (a • u) (b • v) = a * b * omega u v := by
  simp only [omega, Pi.smul_apply, smul_eq_mul]; ring

/-- `ω(g u, g v) = det g · ω(u, v)`. -/
theorem omega_gl_smul (g : GL (Fin 2) ℝ) (u v : Fin 2 → ℝ) :
    omega (g • u) (g • v) = (g : Matrix (Fin 2) (Fin 2) ℝ).det * omega u v := by
  simp [omega, Units.smul_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]
  ring

/-- If `(a, b, c)` is cyclically ordered on `P¹(ℝ)`, then
`ω(a, b) ω(b, c) ω(c, a) > 0` on the standard lifts. -/
theorem omega_prod_pos_of_sbtw {a b c : OnePoint ℝ} (h : sbtw a b c) :
    0 < omega (rep a) (rep b) * omega (rep b) (rep c) * omega (rep c) (rep a) := by
  change (a.elim ⊤ (↑) : WithTop ℝ) < b.elim ⊤ (↑) ∧ (b.elim ⊤ (↑) : WithTop ℝ) < c.elim ⊤ (↑) ∨
    (b.elim ⊤ (↑) : WithTop ℝ) < c.elim ⊤ (↑) ∧ (c.elim ⊤ (↑) : WithTop ℝ) < a.elim ⊤ (↑) ∨
    (c.elim ⊤ (↑) : WithTop ℝ) < a.elim ⊤ (↑) ∧ (a.elim ⊤ (↑) : WithTop ℝ) < b.elim ⊤ (↑) at h
  induction a using OnePoint.rec <;> induction b using OnePoint.rec <;>
    induction c using OnePoint.rec <;>
    simp [rep, omega] at h ⊢ <;>
    first
    | (rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        nlinarith [mul_pos (mul_pos (sub_pos.2 h1) (sub_pos.2 h2)) (sub_pos.2 (h1.trans h2))])
    | linarith

/-- If the lines `[u], [v], [w]` are met counterclockwise, `ω(u, v) ω(v, w) ω(w, u) < 0`
(each lift occurs twice, so the sign does not depend on the lifts). -/
theorem omega_prod_neg_of_sbtw_mk {u v w : Fin 2 → ℝ} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (h : sbtw (mk ℝ u hu) (mk ℝ v hv) (mk ℝ w hw)) : omega u v * omega v w * omega w u < 0 := by
  have key : ∀ (u : Fin 2 → ℝ) (hu : u ≠ 0), ∃ (x : OnePoint ℝ) (a : ℝˣ),
      (a : ℝ) • rep x = u ∧ mk ℝ u hu = equivProjectivization ℝ x := by
    intro u hu
    refine ⟨(equivProjectivization ℝ).symm (mk ℝ u hu), ?_⟩
    have hx := (equivProjectivization_eq_mk ((equivProjectivization ℝ).symm (mk ℝ u hu))).symm
    rw [Equiv.apply_symm_apply] at hx
    obtain ⟨a, ha⟩ := (mk_eq_mk_iff ℝ _ _ _ _).1 hx.symm
    exact ⟨a, ha, by rw [Equiv.apply_symm_apply]⟩
  obtain ⟨x, a, rfl, hx⟩ := key u hu
  obtain ⟨y, b, rfl, hy⟩ := key v hv
  obtain ⟨z, c, rfl, hz⟩ := key w hw
  rw [hx, hy, hz] at h
  change sbtw ((equivProjectivization ℝ).symm (equivProjectivization ℝ z))
    ((equivProjectivization ℝ).symm (equivProjectivization ℝ y))
    ((equivProjectivization ℝ).symm (equivProjectivization ℝ x)) at h
  simp only [Equiv.symm_apply_apply] at h
  have hp := omega_prod_pos_of_sbtw h
  have hsq : 0 < ((a : ℝ) * b * c) ^ 2 :=
    lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 (by simp)).symm
  rw [omega_smul, omega_smul, omega_smul]
  have e : (a : ℝ) * b * omega (rep x) (rep y) * ((b : ℝ) * c * omega (rep y) (rep z)) *
      ((c : ℝ) * a * omega (rep z) (rep x)) = -(((a : ℝ) * b * c) ^ 2 *
        (omega (rep z) (rep y) * omega (rep y) (rep x) * omega (rep x) (rep z))) := by
    simp only [omega]; ring
  rw [e, neg_lt_zero]
  exact mul_pos hsq hp

/-- `ω(u, v) = 0` forces `[u] = [v]`. -/
theorem mk_eq_mk_of_omega_eq_zero {u v : Fin 2 → ℝ} (hu : u ≠ 0) (hv : v ≠ 0)
    (h : omega u v = 0) : mk ℝ u hu = mk ℝ v hv := by
  rw [omega] at h
  refine (mk_eq_mk_iff' ℝ _ _ _ _).2 ?_
  by_cases h0 : v 0 = 0
  · have h1 : v 1 ≠ 0 := fun h1 => hv (by ext i; fin_cases i <;> simp [h0, h1])
    have hu0 : u 0 = 0 := by
      rw [h0, mul_zero, sub_zero] at h
      exact (mul_eq_zero.1 h).resolve_right h1
    refine ⟨u 1 / v 1, ?_⟩
    ext i; fin_cases i <;> simp [h0, hu0]; field_simp
  · refine ⟨u 0 / v 0, ?_⟩
    ext i; fin_cases i
    · simp [h0]
    · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, div_eq_iff h0]
      linarith

/-- The triple `([e₀], [e₀ + e₁], [e₁])`, counterclockwise. -/
def stdLines : Fin 3 → ℙ ℝ (Fin 2 → ℝ) := ![mk ℝ _ ne10, mk ℝ _ ne11, mk ℝ _ ne01]

/-- `PGL₂(ℝ)` is `3`-transitive on `P¹(ℝ)`: every class of three distinct points is
the class of `([e₀], [e₀ + e₁], [e₁])`. -/
theorem mk_eq_mk_stdLines {x : Fin 3 → ℙ ℝ (Fin 2 → ℝ)} (hx : Function.Injective x) :
    (Quotient.mk'' x : orbitRel.Quotient PGL(2, ℝ) (Fin 3 → ℙ ℝ (Fin 2 → ℝ))) =
      Quotient.mk'' stdLines := by
  set u := (x 0).rep
  set w := (x 1).rep
  set v := (x 2).rep
  have hne : ∀ {i j : Fin 3}, i ≠ j → omega (x i).rep (x j).rep ≠ 0 := by
    intro i j hij h
    exact hij (hx (by rw [← mk_rep (x i), ← mk_rep (x j)]; exact mk_eq_mk_of_omega_eq_zero _ _ h))
  have huv : omega u v ≠ 0 := hne (i := 0) (j := 2) (by decide)
  have hwv : omega w v ≠ 0 := hne (i := 1) (j := 2) (by decide)
  have huw : omega u w ≠ 0 := hne (i := 0) (j := 1) (by decide)
  set a := omega w v / omega u v
  set b := omega u w / omega u v
  have ha : a ≠ 0 := div_ne_zero hwv huv
  have hb : b ≠ 0 := div_ne_zero huw huv
  let G : Matrix (Fin 2) (Fin 2) ℝ := !![a * u 0, b * v 0; a * u 1, b * v 1]
  have hG : G.det ≠ 0 := by
    have : G.det = a * b * omega u v := by simp [G, det_fin_two, omega]; ring
    rw [this]; exact mul_ne_zero (mul_ne_zero ha hb) huv
  refine Quotient.sound
    ⟨ProjGenLinGroup.mk (GeneralLinearGroup.mkOfDetNeZero G hG), funext fun i => ?_⟩
  change (_ • stdLines) i = x i
  rw [Pi.smul_apply, ← mk_rep (x i)]
  have hc : ∀ k, a * u k + b * v k = w k := by
    intro k
    simp only [a, b]
    field_simp
    fin_cases k <;> simp only [omega, Fin.zero_eta, Fin.mk_one] <;> ring
  fin_cases i
  · refine (mk_eq_mk_iff' ℝ _ _ _ _).2 ⟨a, ?_⟩
    ext k; fin_cases k <;> simp [G, Units.smul_def, u]
  · refine (mk_eq_mk_iff' ℝ _ _ _ _).2 ⟨1, ?_⟩
    ext k; fin_cases k <;> simp [G, Units.smul_def, w, ← hc]
  · refine (mk_eq_mk_iff' ℝ _ _ _ _).2 ⟨b, ?_⟩
    ext k; fin_cases k <;> simp [G, Units.smul_def, v]

/-- `M_{0,3}(ℝ)` is a point, so the quotient by `PGL₂(ℝ)` is taken; a space of
configurations not divided by `PGL₂(ℝ)` fails.
Catalogue: qt-def-positive-real-component-m0-n-3-0-r. -/
theorem subsingleton_moduliSpacePointsLine_zero : (moduliSpacePointsLine 0 ℝ).Subsingleton := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact (mk_eq_mk_stdLines hx).trans (mk_eq_mk_stdLines hy).symm

/-- Instance: the class of `([e₀], [e₀ + e₁], [e₁])` lies in `M⁰_{0,3}(ℝ)`.
Catalogue: qt-def-positive-real-component-m0-n-3-0-r. -/
theorem mem_positiveRealComponent_zero :
    (Quotient.mk'' stdLines : orbitRel.Quotient PGL(2, ℝ) (Fin 3 → ℙ ℝ (Fin 2 → ℝ))) ∈
      moduliSpacePointsLine.positiveRealComponent 0 := by
  obtain ⟨h01, h12, h02⟩ := sbtw_ne sbtw_lines
  refine ⟨stdLines, fun i j h => ?_, rfl, fun i j k hij hjk => ?_⟩
  · fin_cases i <;> fin_cases j <;> first | rfl | (simp [stdLines] at h; first
      | exact absurd h h01 | exact absurd h.symm h01 | exact absurd h h12
      | exact absurd h.symm h12 | exact absurd h h02 | exact absurd h.symm h02)
  · fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hij hjk ⊢
    exact sbtw_lines

/-- Degenerate: `M⁰_{0,3}(ℝ)` is all of `M_{0,3}(ℝ)` (three distinct points are always in one
of the two cyclic orders, and a reflection exchanges them).
Catalogue: qt-def-positive-real-component-m0-n-3-0-r. -/
theorem positiveRealComponent_zero :
    moduliSpacePointsLine.positiveRealComponent 0 = moduliSpacePointsLine 0 ℝ := by
  ext c
  refine ⟨fun h => ?_, fun ⟨x, hx, hc⟩ => ?_⟩
  · obtain ⟨x, hx, hc, -⟩ := h
    exact ⟨x, hx, hc⟩
  rw [← hc, show (Quotient.mk'' x : orbitRel.Quotient PGL(2, ℝ) (Fin 3 → ℙ ℝ (Fin 2 → ℝ))) =
    Quotient.mk'' stdLines from mk_eq_mk_stdLines hx]
  exact mem_positiveRealComponent_zero

/-- The configuration `(0, 2, 1, ∞)` of `P¹(ℝ)`, in `PV₂` through the standard lifts. -/
def config0213 : Fin 4 → ℙ ℝ (Fin 2 → ℝ) := fun i =>
  mk ℝ (rep (![((0 : ℝ) : OnePoint ℝ), ((2 : ℝ) : OnePoint ℝ), ((1 : ℝ) : OnePoint ℝ), ∞] i))
    (rep_ne_zero _)

/-- `config0213` is `(0, 2, 1, ∞)` read through Mathlib's chart. -/
theorem config0213_eq (i : Fin 4) : config0213 i = equivProjectivization ℝ
    (![((0 : ℝ) : OnePoint ℝ), ((2 : ℝ) : OnePoint ℝ), ((1 : ℝ) : OnePoint ℝ), ∞] i) :=
  (equivProjectivization_eq_mk _).symm

/-- Non-instance: the class of `(0, 2, 1, ∞)` is not in `M⁰_{0,4}(ℝ)`: `(0, 2, 1)` and `(0, 1, ∞)`
have opposite orientations, and `ω`-products change sign uniformly under `GL₂(ℝ)`; a component
without the cyclic-order condition fails.
Catalogue: qt-def-positive-real-component-m0-n-3-0-r. -/
theorem not_mem_positiveRealComponent_0213 :
    (Quotient.mk'' config0213 : orbitRel.Quotient PGL(2, ℝ) (Fin 4 → ℙ ℝ (Fin 2 → ℝ))) ∉
      moduliSpacePointsLine.positiveRealComponent 1 := by
  rintro ⟨y, -, hy, hcyc⟩
  obtain ⟨g, rfl⟩ : y ∈ orbit PGL(2, ℝ) config0213 := Quotient.exact hy
  induction g using ProjGenLinGroup.induction_on with
  | mk G =>
  set r := fun i : Fin 4 =>
    rep (![((0 : ℝ) : OnePoint ℝ), ((2 : ℝ) : OnePoint ℝ), ((1 : ℝ) : OnePoint ℝ), ∞] i)
  have hr : ∀ i, (ProjGenLinGroup.mk G • config0213) i =
      mk ℝ (G • r i) ((smul_ne_zero_iff_ne G).2 (rep_ne_zero _)) := fun i => rfl
  have h1 := hcyc 0 1 2 (by decide) (by decide)
  have h2 := hcyc 0 2 3 (by decide) (by decide)
  beta_reduce at h1 h2
  rw [hr, hr, hr] at h1 h2
  have p1 := omega_prod_neg_of_sbtw_mk _ _ _ h1
  have p2 := omega_prod_neg_of_sbtw_mk _ _ _ h2
  simp only [omega_gl_smul] at p1 p2
  simp [r, rep, omega] at p1 p2
  nlinarith [p1, p2]

end PositiveComponent

/-- Non-instance: a constant map `P¹(ℚ) → P¹(ℝ)` does not respect the cyclic orders.
Catalogue: qt-def-universal-teichmuller-space. -/
theorem not_isCyclicMap_const :
    ¬CircularOrder.IsCyclicMap (fun _ : OnePoint ℚ => (∞ : OnePoint ℝ)) :=
  fun h => sbtw_irrefl _ (h sbtw_zero_one_infty_rat)

/-- Instance: the inclusion `P¹(ℚ) ↪ P¹(ℝ)` respects the cyclic orders (the base point of
`X⁺`).
Catalogue: qt-def-universal-teichmuller-space. -/
theorem isCyclicMap_ratCast : CircularOrder.IsCyclicMap (OnePoint.map ((↑) : ℚ → ℝ)) := by
  have hm : ∀ x y : WithTop ℚ, x < y → WithTop.map ((↑) : ℚ → ℝ) x < WithTop.map (↑) y := by
    intro x y h
    induction x using WithTop.recTopCoe <;> induction y using WithTop.recTopCoe <;> simp_all
  intro a b c h
  induction a using OnePoint.rec <;> induction b using OnePoint.rec <;>
    induction c using OnePoint.rec <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  all_goals first
    | exact Or.inl ⟨hm _ _ h1, hm _ _ h2⟩
    | exact Or.inr (Or.inl ⟨hm _ _ h1, hm _ _ h2⟩)
    | exact Or.inr (Or.inr ⟨hm _ _ h1, hm _ _ h2⟩)

/-- Instance: `X⁺` is nonempty (the class of `P¹(ℚ) ↪ P¹(ℝ)`).
Catalogue: qt-def-universal-teichmuller-space. -/
theorem nonempty_universalTeichmullerSpace : Nonempty UniversalTeichmullerSpace :=
  ⟨Quotient.mk _ ⟨_, isCyclicMap_ratCast⟩⟩

/-- Characterisation: `X⁺` is a space of `PGL₂(ℝ)`-orbits: a cyclic map and its Möbius
translate are the same point; a space of maps not divided by `PGL₂(ℝ)` fails.
Catalogue: qt-def-universal-teichmuller-space. -/
theorem universalTeichmullerSpace_mk_smul (g : GL (Fin 2) ℝ) (β : OnePoint ℚ → OnePoint ℝ)
    (hβ : CircularOrder.IsCyclicMap β) (hgβ : CircularOrder.IsCyclicMap (g • β)) :
    (Quotient.mk _ ⟨g • β, hgβ⟩ : UniversalTeichmullerSpace) = Quotient.mk _ ⟨β, hβ⟩ :=
  Quotient.sound ⟨g, rfl⟩

/-- A decorated map is antipodally equivariant, `α(s p) = −α(p)` (47); a projection of
the definition. -/
theorem IsDecoratedMap.map_neg {α : Module.Ray.ratPoints → Fin 2 → ℝ} (h : IsDecoratedMap α)
    (p q : Module.Ray.ratPoints) (hq : (q : Module.Ray ℝ (Fin 2 → ℝ)) = -p) : α q = -α p :=
  h.2.1 p q hq

/-- Degenerate non-instance: the zero map `S¹(ℚ) → ℝ²` is not decorated (it does not land in
`ℝ² − 0`).
Catalogue: qt-def-universal-decorated-teichmuller-space. -/
theorem not_isDecoratedMap_zero : ¬IsDecoratedMap 0 :=
  fun h => h.1 ⟨_, ray_one_one_mem_ratPoints⟩ rfl

/-- Characterisation (Penner's λ-lengths are coordinates): `ω(α p, α q)` is a function on
`A⁺`; a quotient by `GL₂(ℝ)` (which rescales `ω`) fails.
Catalogue: qt-def-universal-decorated-teichmuller-space. -/
theorem omega_eq_of_mk_eq {α β : Module.Ray.ratPoints → Fin 2 → ℝ} (hα : IsDecoratedMap α)
    (hβ : IsDecoratedMap β)
    (h : (Quotient.mk _ ⟨α, hα⟩ : UniversalDecoratedTeichmullerSpace) = Quotient.mk _ ⟨β, hβ⟩)
    (p q : Module.Ray.ratPoints) : omega (α p) (α q) = omega (β p) (β q) := by
  obtain ⟨g, hg⟩ := Quotient.exact h
  change g • β = α at hg
  rw [← hg]
  have hdet := g.2
  rw [Matrix.det_fin_two] at hdet
  simp only [Pi.smul_apply, Matrix.SpecialLinearGroup.smul_def, Matrix.smul_eq_mulVec,
    Matrix.mulVec_fin_two, omega, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination (β p 0 * β q 1 - β p 1 * β q 0) * hdet

/-- Non-instance: the constant map `p ↦ e₀` is nowhere zero but not decorated (it fails
`α(s p) = −α(p)`, (47)).
Catalogue: qt-def-universal-decorated-teichmuller-space. -/
theorem not_isDecoratedMap_const : ¬IsDecoratedMap fun _ => (![1, 0] : Fin 2 → ℝ) := by
  intro h
  have hp := ray_one_one_mem_ratPoints
  have := h.2.1 ⟨_, hp⟩ ⟨_, ratPoints_neg hp⟩ rfl
  have := congrFun this 0
  simp at this
  linarith

/-- The unit vector at angle `θ`. -/
def unitAt (θ : Real.Angle) : Fin 2 → ℝ := ![θ.cos, θ.sin]

/-- The angle of `unitAt θ` is `θ`. -/
theorem vectorAngle_unitAt (θ : Real.Angle) : Module.Ray.vectorAngle (unitAt θ) = θ := by
  have : (⟨unitAt θ 0, unitAt θ 1⟩ : ℂ) = θ.cos + θ.sin * Complex.I :=
    Complex.ext (by simp [unitAt]) (by simp [unitAt])
  change ((Complex.arg ⟨unitAt θ 0, unitAt θ 1⟩ : ℝ) : Real.Angle) = θ
  rw [this, Complex.arg_cos_add_sin_mul_I_coe_angle]

/-- `unitAt θ ≠ 0`. -/
theorem unitAt_ne_zero (θ : Real.Angle) : unitAt θ ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [unitAt] at h0 h1
  have := Real.Angle.cos_sq_add_sin_sq θ
  rw [h0, h1] at this
  norm_num at this

/-- The antipodal involution rotates the angle of a ray by `π`. -/
theorem ccwAngle_neg (r : Module.Ray ℝ (Fin 2 → ℝ)) :
    (-r).ccwAngle = r.ccwAngle + (Real.pi : Real.Angle) := by
  induction r using Module.Ray.ind with
  | h v hv =>
    rw [neg_rayOfNeZero]
    have hz : (⟨v 0, v 1⟩ : ℂ) ≠ 0 := by
      intro h; apply hv; ext i; fin_cases i
      · simpa using congrArg Complex.re h
      · simpa using congrArg Complex.im h
    have e : (⟨(-v) 0, (-v) 1⟩ : ℂ) = -⟨v 0, v 1⟩ := Complex.ext (by simp) (by simp)
    change ((Complex.arg ⟨(-v) 0, (-v) 1⟩ : ℝ) : Real.Angle) =
      ((Complex.arg ⟨v 0, v 1⟩ : ℝ) : Real.Angle) + (Real.pi : Real.Angle)
    rw [e, Complex.arg_neg_coe_angle hz]

/-- `p ↦` the unit vector of the ray `p`. -/
def unitDecoration (p : Module.Ray.ratPoints) : Fin 2 → ℝ :=
  unitAt (p : Module.Ray ℝ (Fin 2 → ℝ)).ccwAngle

/-- The unit vectors of the rays form a decorated map. -/
theorem isDecoratedMap_unitDecoration : IsDecoratedMap unitDecoration := by
  refine ⟨fun p => unitAt_ne_zero _, fun p q h => ?_, fun p q r h => ?_⟩
  · simp only [unitDecoration, h, ccwAngle_neg, unitAt]
    ext i; fin_cases i <;> simp [Real.Angle.cos_add_pi, Real.Angle.sin_add_pi]
  · simpa only [unitDecoration, vectorAngle_unitAt] using h

/-- Instance: `A⁺` is nonempty, the class of `α p :=` the unit vector of the ray `p`.
Catalogue: qt-def-universal-decorated-teichmuller-space. -/
theorem nonempty_universalDecoratedTeichmullerSpace :
    Nonempty UniversalDecoratedTeichmullerSpace :=
  ⟨Quotient.mk _ ⟨unitDecoration, isDecoratedMap_unitDecoration⟩⟩

/-- Value fact: the symmetric matrix `!![1, 2; 2, 3]` lies in `S²V₂` and the non-symmetric
`!![0, 1; 0, 0]` does not; the junk submodules `⊥` and `⊤` both fail.
Catalogue: qt-def-quadratic-form-on-s-v2-induced-by-a-symplectic-form. -/
theorem symmetricSquare_mem_not_mem :
    (!![1, 2; 2, 3] : Matrix (Fin 2) (Fin 2) ℝ) ∈ symmetricSquare ∧
      (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) ∉ symmetricSquare := by
  refine ⟨?_, fun h => ?_⟩
  · show (!![1, 2; 2, 3] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ = !![1, 2; 2, 3]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  · have h' : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ = !![0, 1; 0, 0] := h
    simpa using congrFun (congrFun h' 0) 1

/-- Value fact: the ray of `e₀` is sent to the line `[e₀]`, and the rays of `e₀` and `e₁` to
different lines; a constant map `S¹(ℝ) → P¹(ℝ)` fails.
Catalogue: qt-con-double-cover-s-1-r-p-1-r-by-rays-its-rational-points-s-1-q-a. -/
theorem toProjectivization_ray_e0 :
    Module.Ray.toProjectivization (rayOfNeZero ℝ _ ne10) = Projectivization.mk ℝ _ ne10 ∧
      Module.Ray.toProjectivization (rayOfNeZero ℝ _ ne10) ≠
        Module.Ray.toProjectivization (rayOfNeZero ℝ _ ne01) := by
  refine ⟨rfl, fun h => ?_⟩
  change Projectivization.mk ℝ _ ne10 = Projectivization.mk ℝ _ ne01 at h
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).1 h
  simpa using congrFun ha 0

end UniversalSanity
