import Canon.Algebra.Vertex.Orbifold.Modular
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

noncomputable section

open Complex MvPolynomial Orbifold

namespace QT.Witnesses.Algebra.Vertex.Orbifold.Modular

/-- The oscillator Fock space: `Sum.inl k`, `Sum.inr k` are the `k`-th left and right creation
operators (`a_{-(k+1)}` in the untwisted sector, `a_{-(k+1/2)}` in the twisted one).
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §6.1, p. 92.
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
abbrev Fock : Type := MvPolynomial (ℕ ⊕ ℕ) ℂ

/-- The untwisted sector `H₁` of `S¹/ℤ₂`: a Fock space in each momentum-winding sector `(n, m)`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §6.1, p. 92.
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
abbrev UntwistedSpace : Type := ℤ × ℤ →₀ Fock

/-- The `r`-twisted sector `H_r` of `S¹/ℤ₂`: a (half-integer moded) Fock space on the ground state
`σᵢ` of each of the two fixed points `i : Fin 2` of `φ ↦ -φ` on the circle.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §5.4 and §6.1.
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
abbrev TwistedSpace : Type := Fin 2 →₀ Fock

/-- The state space `H₁ ⊕ H_r` of the non-local model, on which the twist fields act.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eq. (5.82).
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
abbrev Space : Type := UntwistedSpace × TwistedSpace

/-- The reflection `r`, the generator of `ℤ/2`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §5.4.
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
abbrev refl₂ : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1

/-- Every element of `ℤ/2` is `1` or `r`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §5.4.
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
lemma eq_one_or_eq_refl₂ (h : Multiplicative (ZMod 2)) : h = 1 ∨ h = refl₂ := by
  revert h; decide

/-- `r ≠ 1`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §5.4.
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
lemma refl₂_ne_one : refl₂ ≠ 1 := by decide

/-- `r² = 1`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §5.4.
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
lemma refl₂_mul_refl₂ : refl₂ * refl₂ = 1 := by decide

/-- `φ ↦ -φ` on oscillators: every creation operator to its negative.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §6.1, p. 92.
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
def oscFlip : Fock ≃ₐ[ℂ] Fock :=
  AlgEquiv.ofAlgHom (aeval fun i => -X i) (aeval fun i => -X i)
    (algHom_ext fun i => by simp) (algHom_ext fun i => by simp)

/-- The oscillator flip fixes the Fock vacuum component.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §6.1, p. 92.
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
lemma coeff_zero_oscFlip (p : Fock) : coeff 0 (oscFlip p) = coeff 0 p := by
  rw [← constantCoeff_eq]
  change constantCoeff (aeval (fun i => -X i) p) = constantCoeff p
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i _ => simp

/-- The reflection `R₁(r)` on the untwisted sector: `(n, m) ↦ (-n, -m)`, oscillators negated.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §6.1, eqs. (6.9)-(6.11).
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
def reflection : UntwistedSpace ≃ₗ[ℂ] UntwistedSpace :=
  (Finsupp.mapRange.linearEquiv oscFlip.toLinearEquiv).trans
    (Finsupp.domLCongr (Equiv.neg (ℤ × ℤ)))

/-- The true action `R_r(r)` of the reflection on the twisted sector: oscillators negated, the
fixed-point ground states `σᵢ` fixed.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §5.4.
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
def twistedReflection : TwistedSpace ≃ₗ[ℂ] TwistedSpace :=
  Finsupp.mapRange.linearEquiv oscFlip.toLinearEquiv

/-- Multiplication by a unit, applied.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eqs. (5.79)-(5.81).
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
lemma smulOfUnit_apply (u : ℂˣ) (x : TwistedSpace) : LinearEquiv.smulOfUnit u x = u • x := rfl

/-- The inverse of multiplication by a unit, applied.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eqs. (5.79)-(5.81).
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
lemma smulOfUnit_symm_apply (u : ℂˣ) (x : TwistedSpace) :
    (LinearEquiv.smulOfUnit u).symm x = u⁻¹ • x := rfl

/-- The lift `R'(h) = R₁(h) ⊕ σ(r|h)⁻¹ R_r(h)` of `h ∈ ℤ/2` to `H₁ ⊕ H_r`, with the twisted-sector
action redefined by the gauge-fixed `ℤ₂` phase `σ = cyclicCocycle 2 1` (projective: `R'(r)²` is
`1 ⊕ -1`).
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eqs. (5.79)-(5.81), (5.108).
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
def lift (h : Multiplicative (ZMod 2)) : Space ≃ₗ[ℂ] Space :=
  if h = 1 then LinearEquiv.refl ℂ Space
  else reflection.prodCongr
    (twistedReflection.trans (LinearEquiv.smulOfUnit (cyclicCocycle 2 1 refl₂ h)⁻¹))

/-- The untwisted vacuum `|0⟩`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §6.1, p. 92.
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
def vacuum : Space := (Finsupp.single 0 1, 0)

/-- The twisted ground state `|σ₁⟩` of the first fixed point.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §5.4.
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
def groundState : Space := (0, Finsupp.single 0 1)

/-- The vacuum coordinate `⟨0|`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §6.1, p. 92.
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
def vacuumCoord : Space →ₗ[ℂ] ℂ :=
  lcoeff ℂ 0 ∘ₗ Finsupp.lapply 0 ∘ₗ LinearMap.fst ℂ UntwistedSpace TwistedSpace

/-- The ground-state coordinate `⟨σ₁|`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §5.4.
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
def groundCoord : Space →ₗ[ℂ] ℂ :=
  lcoeff ℂ 0 ∘ₗ Finsupp.lapply 0 ∘ₗ LinearMap.snd ℂ UntwistedSpace TwistedSpace

/-- The component `|σ₁⟩⟨0|` of the twist field, `H₁ → H_r`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eq. (5.82).
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
def twistIn : Module.End ℂ Space := vacuumCoord.smulRight groundState

/-- The component `|0⟩⟨σ₁|` of the twist field, `H_r → H₁`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eq. (5.82).
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
def twistOut : Module.End ℂ Space := groundCoord.smulRight vacuum

/-- The twist fields `φ₁ = 1` and `φ_r = |σ₁⟩⟨0| + |0⟩⟨σ₁|`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eq. (5.82).
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
def twistField (g : Multiplicative (ZMod 2)) : Module.End ℂ Space :=
  if g = 1 then 1 else twistIn + twistOut

/-- The action of `h` on operators: conjugation by the projective lift `R'(h)`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eqs. (5.79)-(5.82).
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
def act (h : Multiplicative (ZMod 2)) : Module.End ℂ Space →ₐ[ℂ] Module.End ℂ Space :=
  ((lift h).conjAlgEquiv ℂ).toAlgHom

/-- The phase `c_g(h₁, h₂) = (δ₂σ)(g|h₁, h₂)⁻¹` of the gauge-fixed `ℤ₂` phase `σ`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eqs. (5.79)-(5.81), (5.108).
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
def phase (g h₁ h₂ : Multiplicative (ZMod 2)) : ℂˣ :=
  (coboundary₂ (cyclicCocycle 2 1) g (h₁, h₂))⁻¹

/-- `σ(1|h) = 1`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §5.4, p. 84, eq. (5.108).
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
lemma cyclicCocycle_one_left (h : Multiplicative (ZMod 2)) : cyclicCocycle 2 1 1 h = 1 := by
  ext; simp [cyclicCocycle]

/-- `σ(g|1) = 1`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §5.4, p. 84, eq. (5.108).
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
lemma cyclicCocycle_one_right (g : Multiplicative (ZMod 2)) : cyclicCocycle 2 1 g 1 = 1 := by
  ext; simp [cyclicCocycle]

/-- `σ(r|r) = e^{2πi/4} = i`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §5.4, p. 84, eq. (5.108).
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
lemma cyclicCocycle_refl₂ : (cyclicCocycle 2 1 refl₂ refl₂ : ℂ) = I := by
  have h1 : (1 : ZMod 2).val = 1 := rfl
  simp only [cyclicCocycle, Units.val_mk0, toAdd_ofAdd, h1]
  convert exp_pi_div_two_mul_I using 2
  push_cast
  ring

/-- The phase on `φ₁` is trivial.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eqs. (5.79)-(5.81).
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
lemma phase_one (h₁ h₂ : Multiplicative (ZMod 2)) : phase 1 h₁ h₂ = 1 := by
  simp [phase, coboundary₂, cyclicCocycle_one_left]

/-- The phase on `φ_r` is `-1` at `(r, r)`: the action on `φ_r` is genuinely projective.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eqs. (5.79)-(5.81), (5.108).
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
theorem phase_refl₂ : (phase refl₂ refl₂ refl₂ : ℂ) = -1 := by
  simp [phase, coboundary₂, refl₂_mul_refl₂, cyclicCocycle_one_right, cyclicCocycle_refl₂]

/-- Conjugating a rank-one operator `|v⟩⟨f|` gives `|e v⟩⟨f ∘ e⁻¹|`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eq. (5.82).
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
lemma conj_smulRight (e : Space ≃ₗ[ℂ] Space) (f : Space →ₗ[ℂ] ℂ) (v : Space) :
    e.conjAlgEquiv ℂ (f.smulRight v) = (f ∘ₗ e.symm.toLinearMap).smulRight (e v) :=
  LinearMap.ext fun x => by simp [LinearEquiv.conjAlgEquiv_apply]

/-- `R'(h)|0⟩ = |0⟩`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §6.1.
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
lemma lift_vacuum (h : Multiplicative (ZMod 2)) : lift h vacuum = vacuum := by
  rcases eq_one_or_eq_refl₂ h with rfl | rfl
  · simp [lift]
  · simp [lift, vacuum, reflection, oscFlip]

/-- `R'(h)|σ₁⟩ = σ(r|h)⁻¹ |σ₁⟩`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eqs. (5.79)-(5.81).
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
lemma lift_groundState (h : Multiplicative (ZMod 2)) :
    lift h groundState = ((cyclicCocycle 2 1 refl₂ h)⁻¹ : ℂˣ) • groundState := by
  rcases eq_one_or_eq_refl₂ h with rfl | rfl
  · simp [lift, cyclicCocycle_one_right]
  · simp [lift, groundState, twistedReflection, oscFlip, smulOfUnit_apply]

/-- `⟨0| R'(h)⁻¹ = ⟨0|`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §6.1.
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
lemma vacuumCoord_lift_symm (h : Multiplicative (ZMod 2)) :
    vacuumCoord ∘ₗ (lift h).symm.toLinearMap = vacuumCoord := by
  rcases eq_one_or_eq_refl₂ h with rfl | rfl
  · simp [lift]
  · refine LinearMap.ext fun x => ?_
    have := coeff_zero_oscFlip (oscFlip.symm (x.1 0))
    simp only [AlgEquiv.apply_symm_apply] at this
    simp [lift, vacuumCoord, reflection, ← this]

/-- `⟨σ₁| R'(h)⁻¹ = σ(r|h) ⟨σ₁|`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eqs. (5.79)-(5.81).
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
lemma groundCoord_lift_symm (h : Multiplicative (ZMod 2)) :
    groundCoord ∘ₗ (lift h).symm.toLinearMap = (cyclicCocycle 2 1 refl₂ h : ℂ) • groundCoord := by
  rcases eq_one_or_eq_refl₂ h with rfl | rfl
  · simp [lift, cyclicCocycle_one_right]
  · refine LinearMap.ext fun x => ?_
    have := coeff_zero_oscFlip (oscFlip.symm (x.2 0))
    simp only [AlgEquiv.apply_symm_apply] at this
    simp only [lift, refl₂_ne_one, if_false, LinearEquiv.prodCongr_symm, LinearEquiv.trans_symm,
      LinearEquiv.coe_coe, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.prodCongr_apply,
      LinearEquiv.trans_apply, smulOfUnit_symm_apply, groundCoord, LinearMap.snd_apply,
      Finsupp.lapply_apply, lcoeff_apply, inv_inv, Units.smul_def, twistedReflection,
      Finsupp.mapRange.linearEquiv_symm, Finsupp.mapRange.linearEquiv_apply, Finsupp.mapRange_apply,
      map_smul, smul_eq_mul, LinearMap.smul_apply]
    exact congrArg _ this.symm

/-- `act h` is conjugation by `R'(h)`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eqs. (5.79)-(5.82).
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
lemma act_apply (h : Multiplicative (ZMod 2)) (f : Module.End ℂ Space) :
    act h f = (lift h).conjAlgEquiv ℂ f := rfl

/-- `h · |σ₁⟩⟨0| = σ(r|h)⁻¹ |σ₁⟩⟨0|`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eqs. (5.79)-(5.82).
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
lemma act_twistIn (h : Multiplicative (ZMod 2)) :
    act h twistIn = ((cyclicCocycle 2 1 refl₂ h)⁻¹ : ℂˣ) • twistIn := by
  rw [act_apply, twistIn, conj_smulRight, vacuumCoord_lift_symm, lift_groundState]
  exact LinearMap.ext fun x => by simp [smul_comm _ (vacuumCoord x)]

/-- `h · |0⟩⟨σ₁| = σ(r|h) |0⟩⟨σ₁|`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eqs. (5.79)-(5.82).
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
lemma act_twistOut (h : Multiplicative (ZMod 2)) :
    act h twistOut = (cyclicCocycle 2 1 refl₂ h : ℂ) • twistOut := by
  rw [act_apply, twistOut, conj_smulRight, groundCoord_lift_symm, lift_vacuum]
  exact LinearMap.ext fun x => by simp [mul_smul]

/-- The projective law on `φ_r`, case by case over `ℤ/2 × ℤ/2`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eqs. (5.79)-(5.82).
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
lemma act_act_refl₂ (h₁ h₂ : Multiplicative (ZMod 2)) :
    act h₁ (act h₂ (twistIn + twistOut)) =
      (phase refl₂ h₁ h₂ : ℂ) • act (h₁ * h₂) (twistIn + twistOut) := by
  simp only [map_add, map_smul, act_twistIn, act_twistOut, smul_add, smul_smul, Units.smul_def]
  rcases eq_one_or_eq_refl₂ h₁ with rfl | rfl <;> rcases eq_one_or_eq_refl₂ h₂ with rfl | rfl <;>
    simp [phase, coboundary₂, refl₂_mul_refl₂, cyclicCocycle_one_right, cyclicCocycle_refl₂]

/-- The sign of an element of `ℤ/2`: `1` at `1` and `-1` at `r`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §5.4.
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
def twistSign (g : Multiplicative (ZMod 2)) : ℂ := if g = 1 then 1 else -1

/-- The elements of an algebra that commute (`g = 1`) or anticommute (`g = r`) with `p`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eq. (5.82).
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
def sectorOf {A : Type*} [Ring A] [Algebra ℂ A] (p : A) (g : Multiplicative (ZMod 2)) :
    Submodule ℂ A where
  carrier := {x | p * x = twistSign g • (x * p)}
  add_mem' {x y} hx hy := by
    have hx' : p * x = twistSign g • (x * p) := hx
    have hy' : p * y = twistSign g • (y * p) := hy
    change p * (x + y) = twistSign g • ((x + y) * p)
    rw [mul_add, add_mul, smul_add, hx', hy']
  zero_mem' := by
    change p * 0 = twistSign g • (0 * p)
    rw [mul_zero, zero_mul, smul_zero]
  smul_mem' c x hx := by
    have hx' : p * x = twistSign g • (x * p) := hx
    change p * (c • x) = twistSign g • (c • x * p)
    rw [mul_smul_comm, hx', smul_mul_assoc, smul_comm]

section SectorOf

variable {A : Type*} [Ring A] [Algebra ℂ A] {p x y : A} {g : Multiplicative (ZMod 2)}

private lemma mem_sectorOf_one : x ∈ sectorOf p 1 ↔ p * x = x * p := by
  change p * x = twistSign 1 • (x * p) ↔ _
  rw [twistSign, if_pos rfl, one_smul]

private lemma mem_sectorOf_refl₂ : x ∈ sectorOf p refl₂ ↔ p * x = -(x * p) := by
  change p * x = twistSign refl₂ • (x * p) ↔ _
  rw [twistSign, if_neg refl₂_ne_one, neg_one_smul]

private lemma iSupIndep_sectorOf (hp : p * p = 1) : iSupIndep (sectorOf p) := by
  have hd : Disjoint (sectorOf p 1) (sectorOf p refl₂) := by
    refine Submodule.disjoint_def.mpr fun x h1 hr => ?_
    have h : x * p = -(x * p) := (mem_sectorOf_one.1 h1).symm.trans (mem_sectorOf_refl₂.1 hr)
    have h2 : (2 : ℂ) • (x * p) = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.mpr h
    have h3 : x * p = 0 := by
      rw [← inv_smul_smul₀ (two_ne_zero : (2 : ℂ) ≠ 0) (x * p), h2, smul_zero]
    calc x = x * p * p := by rw [mul_assoc, hp, mul_one]
      _ = 0 := by rw [h3, zero_mul]
  intro g
  rcases eq_one_or_eq_refl₂ g with rfl | rfl
  · refine hd.mono_right (iSup₂_le fun j hj => ?_)
    rcases eq_one_or_eq_refl₂ j with rfl | rfl
    · exact (hj rfl).elim
    · exact le_rfl
  · refine hd.symm.mono_right (iSup₂_le fun j hj => ?_)
    rcases eq_one_or_eq_refl₂ j with rfl | rfl
    · exact le_rfl
    · exact (hj rfl).elim

private lemma iSup_sectorOf (hp : p * p = 1) : ⨆ g, sectorOf p g = ⊤ := by
  refine eq_top_iff.mpr fun x _ => ?_
  have e1 : p * (p * x * p) = x * p := by rw [← mul_assoc, ← mul_assoc, hp, one_mul]
  have e2 : p * x * p * p = p * x := by rw [mul_assoc (p * x) p p, hp, mul_one]
  have h1 : (2 : ℂ)⁻¹ • (x + p * x * p) ∈ sectorOf p 1 :=
    Submodule.smul_mem _ _ (mem_sectorOf_one.2 (by rw [mul_add, add_mul, e1, e2, add_comm]))
  have h2 : (2 : ℂ)⁻¹ • (x - p * x * p) ∈ sectorOf p refl₂ :=
    Submodule.smul_mem _ _ (mem_sectorOf_refl₂.2 (by rw [mul_sub, sub_mul, e1, e2, neg_sub]))
  have e : (2 : ℂ)⁻¹ • (x + p * x * p) + (2 : ℂ)⁻¹ • (x - p * x * p) = x := by
    rw [← smul_add, add_add_sub_cancel, ← two_smul ℂ x,
      inv_smul_smul₀ (two_ne_zero : (2 : ℂ) ≠ 0)]
  have h := Submodule.add_mem _ (le_iSup (sectorOf p) 1 h1) (le_iSup (sectorOf p) refl₂ h2)
  rw [e] at h
  exact h

private lemma one_mem_sectorOf : (1 : A) ∈ sectorOf p 1 :=
  mem_sectorOf_one.2 (by rw [mul_one, one_mul])

private lemma mul_mem_sectorOf (hx : x ∈ sectorOf p 1) (hy : y ∈ sectorOf p g) :
    x * y ∈ sectorOf p g ∧ y * x ∈ sectorOf p g := by
  have hx' : p * x = x * p := mem_sectorOf_one.1 hx
  have hy' : p * y = twistSign g • (y * p) := hy
  constructor
  · change p * (x * y) = twistSign g • (x * y * p)
    rw [← mul_assoc, hx', mul_assoc x p y, hy', mul_smul_comm, ← mul_assoc]
  · change p * (y * x) = twistSign g • (y * x * p)
    rw [← mul_assoc, hy', smul_mul_assoc, mul_assoc y p x, hx', ← mul_assoc]

private lemma map_mem_sectorOf {F : A →ₐ[ℂ] A} (hF : F p = p) (hx : x ∈ sectorOf p g) :
    F x ∈ sectorOf p g := by
  have hx' : p * x = twistSign g • (x * p) := hx
  have h : F (p * x) = F (twistSign g • (x * p)) := congrArg F hx'
  rw [map_mul, map_smul, map_mul, hF] at h
  exact h

private lemma mul_mul_of_mem_sectorOf (hp : p * p = 1) (hx : x ∈ sectorOf p g) :
    p * x * p = twistSign g • x := by
  have hx' : p * x = twistSign g • (x * p) := hx
  rw [hx', smul_mul_assoc, mul_assoc, hp, mul_one]

end SectorOf

/-- The operator `1 ⊕ -1` on `H₁ ⊕ H_r`. The operators that commute with it keep the two sectors,
those that anticommute with it exchange them.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eq. (5.82).
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
def parity : Module.End ℂ Space := LinearMap.prodMap LinearMap.id (-LinearMap.id)

private lemma parity_apply (x : Space) : parity x = (x.1, -x.2) := rfl

private lemma parity_parity (x : Space) : parity (parity x) = x :=
  Prod.ext rfl (neg_neg x.2)

private lemma parity_mul_self : parity * parity = 1 :=
  LinearMap.ext fun x => parity_parity x

private lemma oscFlip_oscFlip (p : Fock) : oscFlip (oscFlip p) = p :=
  oscFlip.apply_symm_apply p

private lemma reflection_apply (x : UntwistedSpace) (n : ℤ × ℤ) :
    reflection x n = oscFlip (x (-n)) := rfl

private lemma reflection_reflection (x : UntwistedSpace) : reflection (reflection x) = x :=
  Finsupp.ext fun n => by rw [reflection_apply, reflection_apply, oscFlip_oscFlip, neg_neg]

private lemma twistedReflection_apply (x : TwistedSpace) (i : Fin 2) :
    twistedReflection x i = oscFlip (x i) := rfl

private lemma twistedReflection_twistedReflection (x : TwistedSpace) :
    twistedReflection (twistedReflection x) = x :=
  Finsupp.ext fun i => by
    rw [twistedReflection_apply, twistedReflection_apply, oscFlip_oscFlip]

private lemma lift_refl₂_apply (x : Space) :
    lift refl₂ x =
      (reflection x.1, ((cyclicCocycle 2 1 refl₂ refl₂)⁻¹ : ℂˣ) • twistedReflection x.2) := by
  rw [lift, if_neg refl₂_ne_one]
  rfl

/-- `R'(r)² = 1 ⊕ -1`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eqs. (5.79)-(5.81), (5.108).
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
lemma lift_refl₂_lift_refl₂ (x : Space) : lift refl₂ (lift refl₂ x) = parity x := by
  have hu : (((cyclicCocycle 2 1 refl₂ refl₂)⁻¹ : ℂˣ) : ℂ) *
      (((cyclicCocycle 2 1 refl₂ refl₂)⁻¹ : ℂˣ) : ℂ) = -1 := by
    rw [Units.val_inv_eq_inv_val, cyclicCocycle_refl₂, inv_I, neg_mul_neg, I_mul_I]
  have h : ((cyclicCocycle 2 1 refl₂ refl₂)⁻¹ : ℂˣ) • twistedReflection
      (((cyclicCocycle 2 1 refl₂ refl₂)⁻¹ : ℂˣ) • twistedReflection x.2) = -x.2 := by
    rw [Units.smul_def, Units.smul_def, map_smul, twistedReflection_twistedReflection, smul_smul,
      hu]
    exact neg_one_smul ℂ x.2
  rw [lift_refl₂_apply, lift_refl₂_apply]
  exact Prod.ext (reflection_reflection x.1) h

private lemma lift_parity (h : Multiplicative (ZMod 2)) (x : Space) :
    lift h (parity x) = parity (lift h x) := by
  rcases eq_one_or_eq_refl₂ h with rfl | rfl
  · simp [lift]
  · rw [← lift_refl₂_lift_refl₂, ← lift_refl₂_lift_refl₂]

private lemma act_apply_apply (h : Multiplicative (ZMod 2)) (f : Module.End ℂ Space) (x : Space) :
    act h f x = lift h (f ((lift h).symm x)) := by
  simp [act_apply, LinearEquiv.conjAlgEquiv_apply]

private lemma act_one_apply (f : Module.End ℂ Space) : act 1 f = f :=
  LinearMap.ext fun x => by simp [act, lift]

private lemma act_parity (h : Multiplicative (ZMod 2)) : act h parity = parity :=
  LinearMap.ext fun x => by
    rw [act_apply_apply, lift_parity, LinearEquiv.apply_symm_apply]

private lemma act_refl₂_act_refl₂ (f : Module.End ℂ Space) :
    act refl₂ (act refl₂ f) = parity * f * parity :=
  LinearMap.ext fun x => by
    have h : (lift refl₂).symm ((lift refl₂).symm x) = parity x := by
      rw [LinearEquiv.symm_apply_eq, LinearEquiv.symm_apply_eq, lift_refl₂_lift_refl₂,
        parity_parity]
    change act refl₂ (act refl₂ f) x = parity (f (parity x))
    rw [act_apply_apply, act_apply_apply, h, lift_refl₂_lift_refl₂]

private lemma phase_one_left (g h : Multiplicative (ZMod 2)) : phase g 1 h = 1 := by
  simp [phase, coboundary₂, cyclicCocycle_one_right]

private lemma phase_one_right (g h : Multiplicative (ZMod 2)) : phase g h 1 = 1 := by
  simp [phase, coboundary₂, cyclicCocycle_one_right]

private lemma phase_refl₂_refl₂ (g : Multiplicative (ZMod 2)) :
    (phase g refl₂ refl₂ : ℂ) = twistSign g := by
  rcases eq_one_or_eq_refl₂ g with rfl | rfl
  · rw [phase_one, twistSign, if_pos rfl, Units.val_one]
  · rw [phase_refl₂, twistSign, if_neg refl₂_ne_one]

/-- The projective law on all `g`-twisted operators.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eqs. (5.79)-(5.82).
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
lemma act_act_of_mem (g h₁ h₂ : Multiplicative (ZMod 2)) (x : Module.End ℂ Space)
    (hx : x ∈ sectorOf parity g) :
    act h₁ (act h₂ x) = (phase g h₁ h₂ : ℂ) • act (h₁ * h₂) x := by
  rcases eq_one_or_eq_refl₂ h₁ with rfl | rfl
  · rw [act_one_apply, phase_one_left, one_mul, Units.val_one]
    exact (one_smul ℂ _).symm
  · rcases eq_one_or_eq_refl₂ h₂ with rfl | rfl
    · rw [act_one_apply, phase_one_right, mul_one, Units.val_one]
      exact (one_smul ℂ _).symm
    · rw [act_refl₂_act_refl₂, phase_refl₂_refl₂, refl₂_mul_refl₂, act_one_apply]
      exact mul_mul_of_mem_sectorOf parity_mul_self hx

private lemma act_mem_sectorOf (g h : Multiplicative (ZMod 2)) (x : Module.End ℂ Space)
    (hx : x ∈ sectorOf parity g) : act h x ∈ sectorOf parity (h * g * h⁻¹) := by
  rw [mul_inv_cancel_comm]
  exact map_mem_sectorOf (act_parity h) hx

private lemma parity_groundState : parity groundState = -groundState := by
  simp [parity_apply, groundState]

private lemma parity_vacuum : parity vacuum = vacuum := by
  simp [parity_apply, vacuum]

private lemma vacuumCoord_parity (x : Space) : vacuumCoord (parity x) = vacuumCoord x := rfl

private lemma groundCoord_parity (x : Space) : groundCoord (parity x) = -groundCoord x := by
  simp [parity_apply, groundCoord]

/-- `φ_g` is `g`-twisted.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eq. (5.82).
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
lemma twistField_mem (g : Multiplicative (ZMod 2)) : twistField g ∈ sectorOf parity g := by
  rcases eq_one_or_eq_refl₂ g with rfl | rfl
  · rw [twistField, if_pos rfl]
    exact one_mem_sectorOf
  · rw [twistField, if_neg refl₂_ne_one]
    refine mem_sectorOf_refl₂.2 (LinearMap.ext fun x => ?_)
    change parity (vacuumCoord x • groundState + groundCoord x • vacuum) =
      -(vacuumCoord (parity x) • groundState + groundCoord (parity x) • vacuum)
    have hneg : (-groundCoord x) • vacuum = -(groundCoord x • vacuum) := by
      first
        | exact neg_smul _ _
        | exact eq_neg_of_add_eq_zero_left (by rw [← add_smul, neg_add_cancel, zero_smul])
        | exact Prod.ext (Finsupp.ext fun i => neg_smul (groundCoord x) (vacuum.1 i))
            (Finsupp.ext fun i => neg_smul (groundCoord x) (vacuum.2 i))
    rw [map_add, map_smul, map_smul, parity_groundState, parity_vacuum, vacuumCoord_parity,
      groundCoord_parity, smul_neg, hneg, neg_add, neg_neg]

/-- `|σ₁⟩ ≠ 0`, so `φ_r ≠ 0`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §5.4.
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
theorem groundState_ne_zero : groundState ≠ 0 := by
  simp [groundState, Prod.ext_iff]

/-- `φ_g ≠ 0`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eq. (5.82).
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
lemma twistField_ne_zero (g : Multiplicative (ZMod 2)) : twistField g ≠ 0 := by
  intro h
  rcases eq_one_or_eq_refl₂ g with rfl | rfl
  · have hv : vacuum ≠ 0 := by simp [vacuum, Prod.ext_iff]
    rw [twistField, if_pos rfl] at h
    exact hv (LinearMap.congr_fun h vacuum)
  · have hv : twistField refl₂ vacuum = groundState := by
      simp [twistField, twistIn, twistOut, vacuumCoord, groundCoord, vacuum]
    exact groundState_ne_zero (hv.symm.trans (LinearMap.congr_fun h vacuum))

/-- The twist fields of the `c = 1` orbifold `S¹/ℤ₂`: `φ₁ = 1`, `φ_r = |σ₁⟩⟨0| + |0⟩⟨σ₁|` on
`H₁ ⊕ H_r`, `h ∈ ℤ/2` acting by conjugation with the projective lift `R'(h)`, phase
`c_g(h₁, h₂) = (δ₂σ)(g|h₁, h₂)⁻¹` for the gauge-fixed `σ(a|b) = e^{2πiab/4}`. The untwisted
operators keep `H₁` and `H_r`, the `r`-twisted ones exchange them.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §5.4, Eqs. (5.79)-(5.82), (5.108).
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
def s1Z2TwistFields : NonlocalTwistFields ℂ (Multiplicative (ZMod 2)) (Module.End ℂ Space) where
  sector := sectorOf parity
  iSupIndep_sector := iSupIndep_sectorOf parity_mul_self
  iSup_sector := iSup_sectorOf parity_mul_self
  one_mem := one_mem_sectorOf
  mul_mem _ _ hx _ hy := mul_mem_sectorOf hx hy
  φ := twistField
  φ_mem := twistField_mem
  φ_ne_zero := twistField_ne_zero
  act := act
  act_mem := act_mem_sectorOf
  phase := phase
  act_act := act_act_of_mem
  act_one := AlgHom.ext fun f => LinearMap.ext fun x => by simp [act, lift]

/-- The model `s1Z2TwistFields` under a short name.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §5.4, Eqs. (5.79)-(5.82), (5.108).
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
def s1Z2 : NonlocalTwistFields ℂ (Multiplicative (ZMod 2)) (Module.End ℂ Space) :=
  s1Z2TwistFields

/-- `φ_r` creates the twisted ground state from the vacuum: `φ_r |0⟩ = |σ₁⟩`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eq. (5.82).
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
theorem s1Z2TwistFields_φ_vacuum : s1Z2TwistFields.φ refl₂ vacuum = groundState := by
  simp [s1Z2TwistFields, twistField, twistIn, twistOut, vacuumCoord, groundCoord,
    vacuum]

/-- The phase of the model is non-trivial: `c_r(r, r) = -1`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eqs. (5.79)-(5.81), (5.108).
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
theorem s1Z2TwistFields_phase : (s1Z2TwistFields.phase refl₂ refl₂ refl₂ : ℂ) = -1 :=
  phase_refl₂

/-- The reflection acts non-trivially on `φ_r`: `r · φ_r ≠ φ_r`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eqs. (5.79)-(5.82).
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
theorem s1Z2TwistFields_act_ne :
    s1Z2TwistFields.act refl₂ (s1Z2TwistFields.φ refl₂) ≠ s1Z2TwistFields.φ refl₂ := by
  change act refl₂ (twistField refl₂) ≠ twistField refl₂
  rw [twistField, if_neg refl₂_ne_one, map_add, act_twistIn, act_twistOut, Units.smul_def,
    Units.val_inv_eq_inv_val, cyclicCocycle_refl₂, inv_I]
  intro h
  have := congrArg (fun f : Module.End ℂ Space => groundCoord (f vacuum)) h
  simp [twistIn, twistOut, vacuumCoord, groundCoord, vacuum, groundState] at this
  exact absurd (congrArg Complex.re this) (by norm_num)

/-- `h ↦ act h` is not a true action: `r · (r · φ_r) = -φ_r ≠ φ_r = 1 · φ_r`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eqs. (5.79)-(5.82).
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
theorem s1Z2TwistFields_act_act :
    s1Z2TwistFields.act refl₂ (s1Z2TwistFields.act refl₂ (s1Z2TwistFields.φ refl₂)) =
      -s1Z2TwistFields.act 1 (s1Z2TwistFields.φ refl₂) := by
  rw [s1Z2TwistFields.act_act refl₂ refl₂ refl₂ _ (s1Z2TwistFields.φ_mem refl₂), refl₂_mul_refl₂,
    s1Z2TwistFields_phase]
  exact neg_one_smul ℂ (M := Module.End ℂ Space) _

/-- `|σ₁⟩⟨0|` squares to zero.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eq. (5.82).
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
lemma twistIn_mul_self : twistIn * twistIn = 0 :=
  LinearMap.ext fun x => by simp [twistIn, vacuumCoord, groundState]

/-- `|0⟩⟨σ₁|` squares to zero.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eq. (5.82).
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
lemma twistOut_mul_self : twistOut * twistOut = 0 :=
  LinearMap.ext fun x => by simp [twistOut, groundCoord, vacuum]

/-- `φ_r²` is invariant: `h · φ_r² = φ_r²` for every `h` (the phases `σ(r|h)^{∓1}` cancel).
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eq. (5.82).
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
lemma act_twistField_sq (h : Multiplicative (ZMod 2)) :
    act h ((twistIn + twistOut) * (twistIn + twistOut)) =
      (twistIn + twistOut) * (twistIn + twistOut) := by
  have hu : (cyclicCocycle 2 1 refl₂ h : ℂ) ≠ 0 := Units.ne_zero _
  rw [map_mul, map_add, act_twistIn, act_twistOut, Units.smul_def]
  simp only [add_mul, mul_add, smul_mul_smul_comm, twistIn_mul_self, twistOut_mul_self,
    smul_zero, zero_add, add_zero, Units.val_inv_eq_inv_val, inv_mul_cancel₀ hu,
    mul_inv_cancel₀ hu, one_smul]

/-- The triple `φ_{g₁} φ_{g₂} φ_{(g₁g₂)⁻¹}` of the model transforms in a true representation, as
the source requires of the chiral algebra (5.82).
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eq. (5.82).
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
theorem s1Z2TwistFields_isChiralTriple : s1Z2TwistFields.IsChiralTriple := by
  intro g₁ g₂ h₁ h₂ _ _ _ _
  change act h₁ (act h₂ (twistField g₁ * twistField g₂ * twistField (g₁ * g₂)⁻¹)) =
    act (h₁ * h₂) (twistField g₁ * twistField g₂ * twistField (g₁ * g₂)⁻¹)
  have hinv : refl₂⁻¹ = refl₂ := by decide
  have key : twistField g₁ * twistField g₂ * twistField (g₁ * g₂)⁻¹ = 1 ∨
      twistField g₁ * twistField g₂ * twistField (g₁ * g₂)⁻¹ =
        (twistIn + twistOut) * (twistIn + twistOut) := by
    rcases eq_one_or_eq_refl₂ g₁ with rfl | rfl <;> rcases eq_one_or_eq_refl₂ g₂ with rfl | rfl <;>
      simp [twistField, refl₂_mul_refl₂, hinv]
  rcases key with e | e <;> rw [e]
  · simp only [map_one]
  · rw [act_twistField_sq, act_twistField_sq, act_twistField_sq]

end QT.Witnesses.Algebra.Vertex.Orbifold.Modular
