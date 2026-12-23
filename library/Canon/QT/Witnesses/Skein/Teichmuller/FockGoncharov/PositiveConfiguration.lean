import Canon.Skein.Teichmuller.FockGoncharov.PositiveConfiguration
import Mathlib.Order.Circular.ZMod

noncomputable section
open MulAction Matrix Matrix.SpecialLinearGroup CategoryTheory AlgebraicGeometry
open scoped MatrixGroups Pointwise

namespace QT.Witnesses.Skein.Teichmuller.FockGoncharov.PositiveConfiguration

/-- Two tuples define the same configuration iff they differ by one element of `G`. -/
theorem mk_eq_mk_iff {G X C : Type*} [Group G] [MulAction G X] (x y : C → X) :
    configurationSpace.mk (G := G) x = configurationSpace.mk y ↔ ∃ g : G, g • y = x :=
  Quotient.eq

section Flags

variable {K : Type*} [Field K]

/-- The Weyl element `!![0, -1; 1, 0]`. -/
def W (K : Type*) [Field K] : SpecialLinearGroup (Fin 2) K :=
  ⟨!![0, -1; 1, 0], by simp [det_fin_two]⟩

theorem weyl_eq : ((((longestWord 1).map simpleReflectionLift).prod :
    SpecialLinearGroup (Fin (1 + 1)) K) : Matrix (Fin 2) (Fin 2) K) = !![0, -1; 1, 0] := by
  have hw : longestWord 1 = [0] := by decide
  simp only [hw, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  show Matrix.transvection (1 : Fin 2) 0 (1 : K) * Matrix.transvection 0 1 (-1) *
    Matrix.transvection 1 0 1 = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mul_apply, Fin.sum_univ_two, Matrix.transvection, single_apply, one_apply]

theorem minus_eq : flagMinus 1 K = QuotientGroup.mk (W K) := by
  unfold flagMinus
  congr 1
  ext i j
  rw [weyl_eq]
  rfl

/-- `gB⁺ = hB⁺` iff the first columns of `g` and `h` are proportional. -/
theorem flag_eq_iff (a b : SpecialLinearGroup (Fin 2) K) :
    (QuotientGroup.mk a : FlagVariety 1 K) = QuotientGroup.mk b ↔
      (a : Matrix (Fin 2) (Fin 2) K) 0 0 * b 1 0 = a 1 0 * b 0 0 := by
  rw [QuotientGroup.eq]
  have e : ((a⁻¹ * b : SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 1 0 =
      a 0 0 * b 1 0 - a 1 0 * b 0 0 := by
    rw [coe_mul, coe_inv, adjugate_fin_two]
    simp [mul_apply, Fin.sum_univ_two]
    ring
  change ((a⁻¹ * b : SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K).BlockTriangular id
    ↔ _
  constructor
  · intro h
    have := h (show id (0 : Fin 2) < id 1 by decide)
    rw [e] at this
    linear_combination this
  · intro h i j hij
    fin_cases i <;> fin_cases j
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact e.trans (by linear_combination h)
    · exact absurd hij (by decide)

/-- `aB⁺` and `bB⁺` are opposite when the first columns of `a` and `b` are independent. -/
theorem isOpposite_mk_of_det (a b : SpecialLinearGroup (Fin 2) K)
    (h : (a : Matrix (Fin 2) (Fin 2) K) 0 0 * b 1 0 - a 1 0 * b 0 0 ≠ 0) :
    FlagVariety.IsOpposite (QuotientGroup.mk a : FlagVariety 1 K) (QuotientGroup.mk b) := by
  set d := (a : Matrix (Fin 2) (Fin 2) K) 0 0 * b 1 0 - a 1 0 * b 0 0 with hd
  let g : SpecialLinearGroup (Fin 2) K := ⟨!![a 0 0, b 0 0 / d; a 1 0, b 1 0 / d], by
    rw [det_fin_two_of]; field_simp; ring⟩
  refine ⟨g, ?_, ?_⟩
  · rw [flagPlus, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, flag_eq_iff]
    simp [g]
    ring
  · rw [minus_eq, MulAction.Quotient.smul_mk, smul_eq_mul, flag_eq_iff, coe_mul]
    simp [g, W, mul_apply, Fin.sum_univ_two]
    field_simp

theorem isOpposite_plus_minus' : FlagVariety.IsOpposite (flagPlus 1 K) (flagMinus 1 K) :=
  ⟨1, one_smul _ _, one_smul _ _⟩

/-- `(B⁻, B⁺)` is an opposite pair, via the Weyl element (opposition is not one-sided). -/
theorem isOpposite_minus_plus : FlagVariety.IsOpposite (flagMinus 1 K) (flagPlus 1 K) := by
  rw [minus_eq, flagPlus]
  exact isOpposite_mk_of_det _ _ (by simp [W])

end Flags

theorem le_two_of_strictMono {k : ℕ} {r : Fin k → Fin 2} (hr : StrictMono r) : k ≤ 2 := by
  simpa using Fintype.card_le_of_injective r hr.injective

theorem strictMono_fin_one (f : Fin 1 → Fin 2) : StrictMono f :=
  fun a b h => absurd h (by rw [Subsingleton.elim a b]; exact lt_irrefl b)

theorem strictMono_zero {r : Fin 2 → Fin 2} (hr : StrictMono r) : r 0 = 0 := by
  have h1 := (r 1).isLt
  have h2 : (r 0).val < (r 1).val := hr (show (0 : Fin 2) < 1 by decide)
  exact Fin.ext (by show (r 0).val = 0; omega)

theorem strictMono_one {r : Fin 2 → Fin 2} (hr : StrictMono r) : r 1 = 1 := by
  have h1 := (r 1).isLt
  have h2 : (r 0).val < (r 1).val := hr (show (0 : Fin 2) < 1 by decide)
  exact Fin.ext (by show (r 1).val = 1; omega)

theorem tput_fin_two {A : Matrix (Fin 2) (Fin 2) ℝ} (h10 : A 1 0 = 0) (h00 : 0 < A 0 0)
    (h01 : 0 < A 0 1) (h11 : 0 < A 1 1) : A.IsTotallyPositiveUpperTriangular := by
  refine ⟨fun i j hij => ?_, fun k r c hr hc hB => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all
  · have hk := le_two_of_strictMono hr
    interval_cases k
    · rw [det_isEmpty]; norm_num
    · obtain ⟨B, hBt, hBd⟩ := hB
      rw [det_unique] at hBd ⊢
      simp only [submatrix_apply] at hBd ⊢
      generalize r default = i at hBd ⊢
      generalize c default = j at hBd ⊢
      fin_cases i <;> fin_cases j
      · exact h00
      · exact h01
      · exact absurd (hBt (show id (0 : Fin 2) < id 1 by decide)) hBd
      · exact h11
    · rw [det_fin_two]
      simp only [submatrix_apply, strictMono_zero hr, strictMono_one hr, strictMono_zero hc,
        strictMono_one hc, h10, mul_zero, sub_zero]
      exact mul_pos h00 h11

/-- The upper unitriangular matrix `!![1, a; 0, 1]`. -/
def unitri (a : ℝ) : SpecialLinearGroup (Fin 2) ℝ := ⟨!![1, a; 0, 1], by simp [det_fin_two]⟩

theorem unitri_mem_positive : unitri 1 ∈ positiveUpperUnipotent := by
  refine ⟨fun i => by fin_cases i <;> rfl,
    tput_fin_two (by simp [unitri]) (by simp [unitri]) (by simp [unitri]) (by simp [unitri])⟩

theorem coe_W (K : Type*) [Field K] :
    ((W K : SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) = !![0, -1; 1, 0] := rfl

theorem unitri_mul_W (a : ℝ) :
    ((unitri a * W ℝ : SpecialLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![a, -1; 1, 0] := by
  rw [coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [unitri, W, mul_apply, Fin.sum_univ_two]

theorem tuple_three (u : ℕ → SpecialLinearGroup (Fin 2) ℝ) :
    (positiveFlagTuple 1 u : Fin 3 → FlagVariety 1 ℝ) =
      ![flagPlus 1 ℝ, flagMinus 1 ℝ, u 0 • flagMinus 1 ℝ] := by
  funext i
  fin_cases i <;> simp [positiveFlagTuple]

/-- Every configuration of one flag is positive (the degenerate case `k = 1`). -/
theorem isPositive_fin_one
    (c : configurationSpace (SpecialLinearGroup (Fin 2) ℝ) (FlagVariety 1 ℝ) (Fin 1)) :
    IsPositiveConfiguration 1 c := by
  induction c using Quotient.ind with | _ x => ?_
  obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (x 0)
  refine ⟨fun _ => unitri 1, fun _ => unitri_mem_positive, (mk_eq_mk_iff _ _).2 ⟨a⁻¹, ?_⟩⟩
  funext i
  rw [Subsingleton.elim i 0]
  show a⁻¹ • x 0 = flagPlus 1 ℝ
  rw [← ha]
  show (QuotientGroup.mk (a⁻¹ * a) : FlagVariety 1 ℝ) = QuotientGroup.mk 1
  rw [inv_mul_cancel]

theorem isPositive_fin_zero
    (c : configurationSpace (SpecialLinearGroup (Fin 2) ℝ) (FlagVariety 1 ℝ) (Fin 0)) :
    IsPositiveConfiguration 1 c :=
  ⟨fun _ => unitri 1, fun _ => unitri_mem_positive,
    Quotient.inductionOn c fun _ => congrArg _ (Subsingleton.elim _ _)⟩

/-- `(B⁺, B⁻, x₁(1)B⁻)`, `x₁(1) = !![1, 1; 0, 1] ∈ U⁺(ℝ>0)`, is positive. -/
theorem isPositive_standard : IsPositiveConfiguration 1
    (configurationSpace.mk ![flagPlus 1 ℝ, flagMinus 1 ℝ, unitri 1 • flagMinus 1 ℝ]) :=
  ⟨fun _ => unitri 1, fun _ => unitri_mem_positive, by rw [tuple_three]⟩

/-- `(B⁺, B⁻, x₁(1)B⁻) ∈ Conf⁺_3(B)`. -/
theorem positiveConfigurations_three :
    configurationSpace.mk ![flagPlus 1 ℝ, flagMinus 1 ℝ, unitri 1 • flagMinus 1 ℝ] ∈
        positiveConfigurations 1 3 :=
  isPositive_standard

/-- `Conf⁺_1(B)` is everything. -/
theorem positiveConfigurations_one : positiveConfigurations 1 1 = Set.univ :=
  Set.eq_univ_of_forall isPositive_fin_one

/-- An entry on or above the diagonal of a matrix in `U⁺(ℝ>0)` of `SL_2` is positive. -/
theorem pos_entry_of_tput {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsTotallyPositiveUpperTriangular)
    (i j : Fin 2) (hij : i ≤ j) : 0 < A i j := by
  have h := hA.2 1 (fun _ => i) (fun _ => j) (strictMono_fin_one _) (strictMono_fin_one _)
    ⟨!![1, 1; 0, 1], fun a b hab => by fin_cases a <;> fin_cases b <;> simp_all, by
      rw [det_unique]; fin_cases i <;> fin_cases j <;> simp_all⟩
  rwa [det_unique] at h

/-- A pair of opposite flags is a positive configuration (`k = 2`). -/
theorem isPositive_of_isOpposite (y : Fin 2 → FlagVariety 1 ℝ)
    (h : FlagVariety.IsOpposite (y 0) (y 1)) :
    IsPositiveConfiguration 1 (configurationSpace.mk y) := by
  obtain ⟨g, h0, h1⟩ := h
  refine ⟨fun _ => unitri 1, fun _ => unitri_mem_positive, (mk_eq_mk_iff _ _).2 ⟨g⁻¹, ?_⟩⟩
  funext i
  fin_cases i
  · exact (congrArg (g⁻¹ • ·) h0.symm).trans (inv_smul_smul g _)
  · exact ((congrArg (g⁻¹ • ·) h1.symm).trans (inv_smul_smul g _)).trans
      (by simp [positiveFlagTuple])

/-- The cyclic order of `P¹(ℝ)` is that of `WithTop ℝ` (`∞` after every real number). -/
theorem sbtw_onePoint_iff (a b c : OnePoint ℝ) : sbtw a b c ↔
    (a.elim ⊤ (↑) < b.elim (⊤ : WithTop ℝ) (↑) ∧ b.elim ⊤ (↑) < c.elim (⊤ : WithTop ℝ) (↑) ∨
      b.elim ⊤ (↑) < c.elim (⊤ : WithTop ℝ) (↑) ∧ c.elim ⊤ (↑) < a.elim (⊤ : WithTop ℝ) (↑) ∨
      c.elim ⊤ (↑) < a.elim (⊤ : WithTop ℝ) (↑) ∧ a.elim ⊤ (↑) < b.elim (⊤ : WithTop ℝ) (↑)) :=
  Iff.rfl

/-- The three-point cyclic set `{∞, 0, 1} ⊆ P¹(ℝ)`. -/
abbrev ThreePt : Type :=
  {x : OnePoint ℝ // x = OnePoint.infty ∨ x = ((0 : ℝ) : OnePoint ℝ) ∨ x = ((1 : ℝ) : OnePoint ℝ)}

/-- The map `P¹(ℝ) → B`, `∞ ↦ B⁺`, `0 ↦ B⁻`, `t ↦ x₁(a)B⁻` for `t ≠ 0`. -/
noncomputable def iotaThree (a : ℝ) (x : OnePoint ℝ) : FlagVariety 1 ℝ :=
  x.elim (flagPlus 1 ℝ) fun t => if t = 0 then flagMinus 1 ℝ else unitri a • flagMinus 1 ℝ

/-- The map `{∞, 0, 1} → B`, `∞ ↦ B⁺`, `0 ↦ B⁻`, `1 ↦ x₁(a)B⁻`. -/
noncomputable def betaThree (a : ℝ) (x : ThreePt) : FlagVariety 1 ℝ := iotaThree a x.1

theorem iotaThree_infty (a : ℝ) : iotaThree a OnePoint.infty = QuotientGroup.mk 1 := rfl

theorem iotaThree_zero (a : ℝ) :
    iotaThree a ((0 : ℝ) : OnePoint ℝ) = QuotientGroup.mk (W ℝ) := by
  simp only [iotaThree, OnePoint.elim_some, if_true, minus_eq]

theorem iotaThree_one (a : ℝ) :
    iotaThree a ((1 : ℝ) : OnePoint ℝ) = QuotientGroup.mk (unitri a * W ℝ) := by
  simp only [iotaThree, OnePoint.elim_some, one_ne_zero, if_false, minus_eq,
    MulAction.Quotient.smul_mk, smul_eq_mul]

/-- `g(aB⁺) = bB⁺` when the first columns of `ga` and `b` are proportional. -/
theorem smul_mk_eq_mk (g a b : SpecialLinearGroup (Fin 2) ℝ)
    (h : ((g * a : SpecialLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * b 1 0 =
      (g * a : SpecialLinearGroup (Fin 2) ℝ) 1 0 * b 0 0) :
    g • (QuotientGroup.mk a : FlagVariety 1 ℝ) = QuotientGroup.mk b := by
  rw [MulAction.Quotient.smul_mk, smul_eq_mul, flag_eq_iff]
  exact h

/-- The Möbius map `t ↦ (t - 1)/t`, sending `(0, 1, ∞)` to `(∞, 0, 1)`. -/
def rotA : SpecialLinearGroup (Fin 2) ℝ := ⟨!![1, -1; 1, 0], by simp [det_fin_two]⟩

/-- The Möbius map `t ↦ 1/(1 - t)`, sending `(1, ∞, 0)` to `(∞, 0, 1)`. -/
def rotB : SpecialLinearGroup (Fin 2) ℝ := ⟨!![0, 1; -1, 1], by simp [det_fin_two]⟩

theorem standard_eq : (![flagPlus 1 ℝ, flagMinus 1 ℝ, unitri 1 • flagMinus 1 ℝ] :
    Fin 3 → FlagVariety 1 ℝ) = ![QuotientGroup.mk 1, QuotientGroup.mk (W ℝ),
      QuotientGroup.mk (unitri 1 * W ℝ)] := by
  rw [minus_eq, MulAction.Quotient.smul_mk, smul_eq_mul]; rfl

/-- A triple moved onto `(B⁺, B⁻, x₁(1)B⁻)` by some `g` is positive. -/
theorem isPositive_of_smul_eq (y : Fin 3 → FlagVariety 1 ℝ) (g : SpecialLinearGroup (Fin 2) ℝ)
    (h : g • y = ![flagPlus 1 ℝ, flagMinus 1 ℝ, unitri 1 • flagMinus 1 ℝ]) :
    IsPositiveConfiguration 1 (configurationSpace.mk y) :=
  ⟨fun _ => unitri 1, fun _ => unitri_mem_positive, by
    rw [tuple_three]; exact (mk_eq_mk_iff _ _).2 ⟨g, h⟩⟩

/-- The three cyclic listings of `{∞, 0, 1}` give positive triples under `iotaThree 1`; the three
reversed listings are not cyclic. -/
theorem isPositive_iotaThree (p q r : OnePoint ℝ)
    (hp : p = OnePoint.infty ∨ p = ((0 : ℝ) : OnePoint ℝ) ∨ p = ((1 : ℝ) : OnePoint ℝ))
    (hq : q = OnePoint.infty ∨ q = ((0 : ℝ) : OnePoint ℝ) ∨ q = ((1 : ℝ) : OnePoint ℝ))
    (hr : r = OnePoint.infty ∨ r = ((0 : ℝ) : OnePoint ℝ) ∨ r = ((1 : ℝ) : OnePoint ℝ))
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hs : sbtw p q r) :
    IsPositiveConfiguration 1
      (configurationSpace.mk ![iotaThree 1 p, iotaThree 1 q, iotaThree 1 r]) := by
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
    rcases hr with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hpq
    | exact absurd rfl hpr
    | exact absurd rfl hqr
    | (rw [sbtw_onePoint_iff] at hs
       simp only [OnePoint.elim_infty, OnePoint.elim_some, WithTop.coe_lt_coe,
         WithTop.coe_lt_top, not_top_lt] at hs
       norm_num at hs
       done)
    | (rw [iotaThree_infty, iotaThree_zero, iotaThree_one, ← standard_eq]
       exact isPositive_standard)
    | (refine isPositive_of_smul_eq _ rotA ?_
       rw [iotaThree_infty, iotaThree_zero, iotaThree_one, standard_eq]
       funext i
       fin_cases i <;> refine smul_mk_eq_mk _ _ _ ?_ <;>
         (simp only [coe_mul, coe_one]; simp [rotA, unitri, W, mul_apply, Fin.sum_univ_two])
       done)
    | (refine isPositive_of_smul_eq _ rotB ?_
       rw [iotaThree_infty, iotaThree_zero, iotaThree_one, standard_eq]
       funext i
       fin_cases i <;> refine smul_mk_eq_mk _ _ _ ?_ <;>
         (simp only [coe_mul, coe_one]; simp [rotB, unitri, W, mul_apply, Fin.sum_univ_two]))

theorem betaThree_isOpposite {a : ℝ} (ha : a ≠ 0) {x y : ThreePt} (hxy : x ≠ y) :
    FlagVariety.IsOpposite (betaThree a x) (betaThree a y) := by
  obtain ⟨x, hx | hx | hx⟩ := x <;> obtain ⟨y, hy | hy | hy⟩ := y <;> subst hx hy <;>
    first
    | exact absurd rfl hxy
    | (simp only [betaThree, iotaThree_infty, iotaThree_zero, iotaThree_one]
       exact isOpposite_mk_of_det _ _ (by
         simp only [coe_mul, coe_one]; simp [unitri, W, mul_apply, Fin.sum_univ_two, ha]))

/-- A positive map on three points: on the cyclic set `{∞, 0, 1} ⊆ P¹(ℝ)`, the map `∞ ↦ B⁺`,
`0 ↦ B⁻`, `1 ↦ x₁(1)B⁻` is positive (its three cyclic listings give positive triples, its pairs
are opposite). -/
theorem isPositiveMap_threePt : IsPositiveMap 1 (betaThree 1) := by
  intro k x hx hs
  have hk : k ≤ 3 := by
    by_contra h
    have h01 := hx.ne (show (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ by simp)
    have h02 := hx.ne (show (⟨0, by omega⟩ : Fin k) ≠ ⟨2, by omega⟩ by simp)
    have h03 := hx.ne (show (⟨0, by omega⟩ : Fin k) ≠ ⟨3, by omega⟩ by simp)
    have h12 := hx.ne (show (⟨1, by omega⟩ : Fin k) ≠ ⟨2, by omega⟩ by simp)
    have h13 := hx.ne (show (⟨1, by omega⟩ : Fin k) ≠ ⟨3, by omega⟩ by simp)
    have h23 := hx.ne (show (⟨2, by omega⟩ : Fin k) ≠ ⟨3, by omega⟩ by simp)
    rcases (x ⟨0, by omega⟩).2 with a | a | a <;> rcases (x ⟨1, by omega⟩).2 with b | b | b <;>
      rcases (x ⟨2, by omega⟩).2 with c | c | c <;> rcases (x ⟨3, by omega⟩).2 with d | d | d <;>
      first
      | exact h01 (Subtype.ext (a.trans b.symm))
      | exact h02 (Subtype.ext (a.trans c.symm))
      | exact h03 (Subtype.ext (a.trans d.symm))
      | exact h12 (Subtype.ext (b.trans c.symm))
      | exact h13 (Subtype.ext (b.trans d.symm))
      | exact h23 (Subtype.ext (c.trans d.symm))
  interval_cases k
  · exact isPositive_fin_zero _
  · exact isPositive_fin_one _
  · exact isPositive_of_isOpposite _ (betaThree_isOpposite one_ne_zero (hx.ne (by decide)))
  · have e : betaThree 1 ∘ x =
        ![iotaThree 1 (x 0).1, iotaThree 1 (x 1).1, iotaThree 1 (x 2).1] := by
      funext i; fin_cases i <;> rfl
    rw [e]
    exact isPositive_iotaThree _ _ _ (x 0).2 (x 1).2 (x 2).2
      (fun h => hx.ne (show (0 : Fin 3) ≠ 1 by decide) (Subtype.ext h))
      (fun h => hx.ne (show (0 : Fin 3) ≠ 2 by decide) (Subtype.ext h))
      (fun h => hx.ne (show (1 : Fin 3) ≠ 2 by decide) (Subtype.ext h))
      (hs 0 1 2 (by decide) (by decide))

/-- The positive chart `𝔾_m⁰ = Spec ℚ[ℤ⁰]` of a configuration space that is a point. -/
abbrev torusZero : PositiveTorus := PositiveTorus.standard 0

/-- `ℝ>0`, the semifield of positive reals. -/
abbrev PosReal : Type := {x : ℝ // 0 < x}

/-- Every element of `ℚ[ℤ⁰]` is a constant. -/
theorem eq_single (a : AddMonoidAlgebra ℚ (Fin 0 →₀ ℤ)) :
    a = AddMonoidAlgebra.single 0 (a.coeff 0) := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun v => ?_)
  rw [Subsingleton.elim v 0, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]

theorem coeff_zero_mul (a b : AddMonoidAlgebra ℚ (Fin 0 →₀ ℤ)) :
    (a * b).coeff 0 = a.coeff 0 * b.coeff 0 := by
  conv_lhs => rw [eq_single a, eq_single b, AddMonoidAlgebra.single_mul_single, add_zero]
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]

theorem coeff_zero_pos {a : AddMonoidAlgebra ℚ (Fin 0 →₀ ℤ)} (ha : a ≠ 0)
    (hn : ∀ v, 0 ≤ a.coeff v) : 0 < a.coeff 0 :=
  lt_of_le_of_ne (hn 0) fun h => ha (by rw [eq_single a, ← h, AddMonoidAlgebra.single_zero])

/-- The function field `ℚ(ℤ⁰)` of `𝔾_m⁰`. -/
abbrev fieldZero : Type := (torusScheme ℚ (Fin 0 →₀ ℤ)).functionField

/-- `ℚ[ℤ⁰] → ℚ(ℤ⁰)`. -/
abbrev algZero : AddMonoidAlgebra ℚ (Fin 0 →₀ ℤ) →+* fieldZero :=
  algebraMap (AddMonoidAlgebra ℚ (Fin 0 →₀ ℤ)) fieldZero

theorem coeff_cross {f : fieldZero} {a b a' b' : AddMonoidAlgebra ℚ (Fin 0 →₀ ℤ)}
    (h : f * algZero b = algZero a) (h' : f * algZero b' = algZero a') :
    a.coeff 0 * b'.coeff 0 = a'.coeff 0 * b.coeff 0 := by
  have e : a * b' = a' * b := IsFractionRing.injective (AddMonoidAlgebra ℚ (Fin 0 →₀ ℤ))
    fieldZero (by rw [map_mul, map_mul, ← h, ← h']; ring)
  rw [← coeff_zero_mul, ← coeff_zero_mul, e]

/-- The value `a/b ∈ ℚ>0` of a positive function `f = a/b` on `𝔾_m⁰`. -/
def ratio (f : torusZero.positiveFunctions) : ℚ :=
  (Classical.choose f.2).coeff 0 / (Classical.choose (Classical.choose_spec f.2)).coeff 0

theorem ratio_eq (f : torusZero.positiveFunctions) {a b : AddMonoidAlgebra ℚ (Fin 0 →₀ ℤ)}
    (hb : 0 < b.coeff 0) (h : (f : fieldZero) * algZero b = algZero a) :
    ratio f = a.coeff 0 / b.coeff 0 := by
  obtain ⟨-, hb₀, -, hnb, hf⟩ := Classical.choose_spec (Classical.choose_spec f.2)
  rw [ratio, div_eq_div_iff (coeff_zero_pos hb₀ hnb).ne' hb.ne']
  exact coeff_cross hf h

theorem ratio_pos (f : torusZero.positiveFunctions) : 0 < ratio f := by
  obtain ⟨ha₀, hb₀, hna, hnb, -⟩ := Classical.choose_spec (Classical.choose_spec f.2)
  exact div_pos (coeff_zero_pos ha₀ hna) (coeff_zero_pos hb₀ hnb)

/-- The `ℝ>0`-point of `𝔾_m⁰`: `a/b ↦ a/b`. -/
def pointZero : torusZero.Point PosReal where
  toFun f := ⟨(ratio f : ℝ), by exact_mod_cast ratio_pos f⟩
  map_add' f g h e := by
    obtain ⟨af, bf, -, hbf, -, hnbf, hf⟩ := f.2
    obtain ⟨ag, bg, -, hbg, -, hnbg, hg⟩ := g.2
    have pf := coeff_zero_pos hbf hnbf
    have pg := coeff_zero_pos hbg hnbg
    have hh : (h : fieldZero) * algZero (bf * bg) = algZero (af * bg + ag * bf) := by
      rw [e, map_mul, map_add, map_mul, map_mul, ← hf, ← hg]; ring
    apply Subtype.ext
    show (ratio h : ℝ) = ratio f + ratio g
    rw [ratio_eq h (by rw [coeff_zero_mul]; positivity) hh, ratio_eq f pf hf, ratio_eq g pg hg,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_zero_mul, coeff_zero_mul,
      coeff_zero_mul]
    push_cast
    field_simp
  map_mul' f g h e := by
    obtain ⟨af, bf, -, hbf, -, hnbf, hf⟩ := f.2
    obtain ⟨ag, bg, -, hbg, -, hnbg, hg⟩ := g.2
    have pf := coeff_zero_pos hbf hnbf
    have pg := coeff_zero_pos hbg hnbg
    have hh : (h : fieldZero) * algZero (bf * bg) = algZero (af * ag) := by
      rw [e, map_mul, map_mul, ← hf, ← hg]; ring
    apply Subtype.ext
    show (ratio h : ℝ) = ratio f * ratio g
    rw [ratio_eq h (by rw [coeff_zero_mul]; positivity) hh, ratio_eq f pf hf, ratio_eq g pg hg,
      coeff_zero_mul, coeff_zero_mul]
    push_cast
    field_simp

/-- The positive constant `q ∈ ℚ>0` as a positive function on `𝔾_m⁰`. -/
def const (q : ℚ) (hq : 0 < q) : torusZero.positiveFunctions := by
  classical
  refine ⟨algZero (AddMonoidAlgebra.single 0 q), .single 0 q, 1,
    AddMonoidAlgebra.single_ne_zero.mpr hq.ne', one_ne_zero, fun m => ?_, fun m => ?_,
    by rw [map_one, mul_one]⟩ <;>
  simp only [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply] <;>
  split_ifs <;> linarith

theorem single_mul_single_zero (p q : ℚ) :
    (AddMonoidAlgebra.single (0 : Fin 0 →₀ ℤ) p) * AddMonoidAlgebra.single 0 q =
      AddMonoidAlgebra.single 0 (p * q) := by
  rw [AddMonoidAlgebra.single_mul_single, add_zero]

/-- An `ℝ>0`-point of `𝔾_m⁰` is the identity on positive constants: on `1`. -/
theorem point_const_one (l : torusZero.Point PosReal) : l.toFun (const 1 one_pos) = 1 := by
  have h := l.map_mul' (const 1 one_pos) (const 1 one_pos) (const 1 one_pos) (by
    show algZero _ = algZero _ * algZero _
    rw [← map_mul, single_mul_single_zero, mul_one])
  exact (mul_left_cancel ((mul_one _).trans h)).symm

/-- An `ℝ>0`-point of `𝔾_m⁰` is the identity on positive integers. -/
theorem point_const_nat (l : torusZero.Point PosReal) (m : ℕ) :
    (l.toFun (const (m + 1) (by positivity)) : ℝ) = m + 1 := by
  induction m with
  | zero =>
    have h := point_const_one l
    simp only [Nat.cast_zero, zero_add] at h ⊢
    rw [h]; rfl
  | succ m ih =>
    have h := l.map_add' (const (m + 1) (by positivity)) (const 1 one_pos)
      (const ((m + 1 : ℕ) + 1) (by positivity)) (by
        show algZero _ = algZero _ + algZero _
        rw [← map_add, ← AddMonoidAlgebra.single_add]; push_cast; rfl)
    rw [h, point_const_one l]
    show (l.toFun (const (m + 1) _) : ℝ) + 1 = _
    rw [ih]; push_cast; ring

/-- An `ℝ>0`-point of `𝔾_m⁰` is the identity on positive constants. -/
theorem point_const (l : torusZero.Point PosReal) (q : ℚ) (hq : 0 < q) :
    (l.toFun (const q hq) : ℝ) = q := by
  have hn : 0 < q.num := Rat.num_pos.2 hq
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (q.num : ℚ) = m + 1 := by
    obtain ⟨m, hm⟩ := Int.eq_succ_of_zero_lt hn
    exact ⟨m, by rw [hm]; push_cast; ring⟩
  obtain ⟨d, hd⟩ : ∃ d : ℕ, (q.den : ℚ) = d + 1 := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero q.den_nz
    exact ⟨d, by rw [hd]; push_cast; ring⟩
  have h := l.map_mul' (const q hq) (const (d + 1) (by positivity)) (const (m + 1) (by positivity))
    (by
      show algZero _ = algZero _ * algZero _
      rw [← map_mul, single_mul_single_zero, ← hm, ← hd, Rat.mul_den_eq_num])
  have h' := congrArg Subtype.val h
  change (l.toFun (const (m + 1) _) : ℝ) =
    (l.toFun (const q hq) : ℝ) * (l.toFun (const (d + 1) _) : ℝ) at h'
  rw [point_const_nat, point_const_nat] at h'
  have hq' : (q : ℝ) = (m + 1) / (d + 1) := by
    rw [← Rat.num_div_den q]
    have hm' : ((q.num : ℚ) : ℝ) = m + 1 := by exact_mod_cast hm
    have hd' : ((q.den : ℚ) : ℝ) = d + 1 := by exact_mod_cast hd
    push_cast at hm' hd' ⊢
    rw [hm', hd']
  rw [hq', eq_div_iff (by positivity)]
  exact h'.symm

/-- Every `ℝ>0`-point of `𝔾_m⁰` takes `f = a/b` to `a/b`. -/
theorem point_eq_ratio (l : torusZero.Point PosReal) (f : torusZero.positiveFunctions) :
    (l.toFun f : ℝ) = ratio f := by
  obtain ⟨a, b, ha, hb, hna, hnb, hf⟩ := f.2
  have pa := coeff_zero_pos ha hna
  have pb := coeff_zero_pos hb hnb
  have h := l.map_mul' f (const _ pb) (const _ pa) (by
    show algZero _ = _ * algZero _
    rw [← eq_single, ← eq_single]; exact hf.symm)
  have h' := congrArg Subtype.val h
  change (l.toFun (const _ pa) : ℝ) = (l.toFun f : ℝ) * (l.toFun (const _ pb) : ℝ) at h'
  rw [point_const, point_const] at h'
  rw [ratio_eq f pb hf, Rat.cast_div, eq_div_iff (by exact_mod_cast pb.ne')]
  exact h'.symm

instance : Subsingleton (torusZero.Point PosReal) :=
  ⟨fun l l' => PositiveTorus.Point.ext (funext fun f =>
    Subtype.ext ((point_eq_ratio l f).trans (point_eq_ratio l' f).symm))⟩

/-- Positivity is inherited along cyclic injections. -/
theorem isPositiveMap_comp {n : ℕ} {C D : Type*} [CircularOrder C] [CircularOrder D]
    {β : C → FlagVariety n ℝ} (hβ : IsPositiveMap n β) (g : D → C) (hg : Function.Injective g)
    (hg' : ∀ a b c, sbtw a b c → sbtw (g a) (g b) (g c)) : IsPositiveMap n (β ∘ g) :=
  fun k x hx hs => hβ k (g ∘ x) (hg.comp hx) fun i j l hij hjl => hg' _ _ _ (hs i j l hij hjl)

/-- For `k ≤ 2` the tuple of Definition 1.4 does not depend on the `u_i`. -/
theorem positiveFlagTuple_eq_of_le_two {k : ℕ} (hk : k ≤ 2)
    (u u' : ℕ → SpecialLinearGroup (Fin 2) ℝ) :
    (positiveFlagTuple 1 u : Fin k → FlagVariety 1 ℝ) = positiveFlagTuple 1 u' := by
  funext i
  have : i.val - 1 = 0 := by omega
  simp only [positiveFlagTuple, this, List.range_zero, List.map_nil]

/-- The diagonal matrix `diag(t, t⁻¹)`. -/
def diagSL (t : ℝ) (ht : t ≠ 0) : SpecialLinearGroup (Fin 2) ℝ :=
  ⟨!![t, 0; 0, t⁻¹], by simp [det_fin_two, ht]⟩

/-- `Conf⁺_3(B)` of `SL_2` is a point: `(B⁺, B⁻, u₀B⁻)` and `(B⁺, B⁻, u₀'B⁻)` are conjugate by
a diagonal matrix. -/
theorem positiveFlagTuple_three_conj (u u' : ℕ → SpecialLinearGroup (Fin 2) ℝ)
    (hu : u 0 ∈ positiveUpperUnipotent) (hu' : u' 0 ∈ positiveUpperUnipotent) :
    configurationSpace.mk (G := SpecialLinearGroup (Fin 2) ℝ)
        (positiveFlagTuple 1 u : Fin 3 → FlagVariety 1 ℝ) =
      configurationSpace.mk (positiveFlagTuple 1 u') := by
  set p := (u' 0 : Matrix (Fin 2) (Fin 2) ℝ) 0 1
  set q := (u' 0 : Matrix (Fin 2) (Fin 2) ℝ) 1 1
  set r := (u 0 : Matrix (Fin 2) (Fin 2) ℝ) 0 1
  set s := (u 0 : Matrix (Fin 2) (Fin 2) ℝ) 1 1
  have hp : 0 < p := pos_entry_of_tput hu'.2 0 1 (by decide)
  have hq : 0 < q := pos_entry_of_tput hu'.2 1 1 le_rfl
  have hr : 0 < r := pos_entry_of_tput hu.2 0 1 (by decide)
  have hs : 0 < s := pos_entry_of_tput hu.2 1 1 le_rfl
  set t := Real.sqrt (q * r / (p * s))
  have ht : 0 < t := Real.sqrt_pos.2 (by positivity)
  have ht2 : t * t = q * r / (p * s) := Real.mul_self_sqrt (by positivity)
  rw [tuple_three, tuple_three, mk_eq_mk_iff]
  refine ⟨diagSL t ht.ne', ?_⟩
  rw [minus_eq, flagPlus]
  funext i
  fin_cases i
  · exact smul_mk_eq_mk _ _ _ (by simp only [coe_mul, coe_one]; simp [diagSL])
  · exact smul_mk_eq_mk _ _ _ (by
      simp only [coe_mul]; simp [diagSL, W, mul_apply, Fin.sum_univ_two])
  · show diagSL t ht.ne' • u' 0 • (QuotientGroup.mk (W ℝ) : FlagVariety 1 ℝ) =
      u 0 • (QuotientGroup.mk (W ℝ) : FlagVariety 1 ℝ)
    rw [MulAction.Quotient.smul_mk, MulAction.Quotient.smul_mk]
    refine smul_mk_eq_mk _ (u' 0 * W ℝ) (u 0 * W ℝ) ?_
    have e1 : ((diagSL t ht.ne' * (u' 0 * W ℝ) : SpecialLinearGroup (Fin 2) ℝ) :
        Matrix (Fin 2) (Fin 2) ℝ) 0 0 = t * p := by
      simp only [coe_mul]; simp [diagSL, W, mul_apply, Fin.sum_univ_two, p]
    have e2 : ((diagSL t ht.ne' * (u' 0 * W ℝ) : SpecialLinearGroup (Fin 2) ℝ) :
        Matrix (Fin 2) (Fin 2) ℝ) 1 0 = t⁻¹ * q := by
      simp only [coe_mul]; simp [diagSL, W, mul_apply, Fin.sum_univ_two, q]
    have e3 : ((u 0 * W ℝ : SpecialLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = s := by
      simp only [coe_mul]; simp [W, mul_apply, Fin.sum_univ_two, s]
    have e4 : ((u 0 * W ℝ : SpecialLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = r := by
      simp only [coe_mul]; simp [W, mul_apply, Fin.sum_univ_two, r]
    rw [e1, e2, e3, e4]
    have key : t * t * (p * s) = q * r := by rw [ht2]; field_simp
    field_simp
    linear_combination key

/-- Two positive maps on a cyclic set with a cyclically ordered listing of `k ≤ 3` points are
`SL_2(ℝ)`-conjugate. -/
theorem mk_eq_of_isPositiveMap {D : Type*} [CircularOrder D] {k : ℕ} (hk : k ≤ 3)
    (x : Fin k → D) (hx : Function.Bijective x)
    (hs : ∀ i j l, i < j → j < l → sbtw (x i) (x j) (x l)) {β β' : D → FlagVariety 1 ℝ}
    (hβ : IsPositiveMap 1 β) (hβ' : IsPositiveMap 1 β') :
    configurationSpace.mk (G := SpecialLinearGroup (Fin 2) ℝ) β = configurationSpace.mk β' := by
  obtain ⟨u, hu, e⟩ := hβ k x hx.1 hs
  obtain ⟨u', hu', e'⟩ := hβ' k x hx.1 hs
  have key : configurationSpace.mk (G := SpecialLinearGroup (Fin 2) ℝ) (β ∘ x) =
      configurationSpace.mk (β' ∘ x) := by
    rw [← e, ← e']
    rcases Nat.lt_or_ge k 3 with h | h
    · rw [positiveFlagTuple_eq_of_le_two (by omega) u u']
    · obtain rfl : k = 3 := by omega
      exact positiveFlagTuple_three_conj u u' (hu 0) (hu' 0)
  obtain ⟨g, hg⟩ := (mk_eq_mk_iff _ _).1 key
  refine (mk_eq_mk_iff _ _).2 ⟨g, funext fun d => ?_⟩
  obtain ⟨i, rfl⟩ := hx.2 d
  exact congrFun hg i

open Classical in
/-- A labelling of `{∞, 0, 1}` by `Fin 3`. -/
def threePtCode (x : ThreePt) : Fin 3 :=
  if x.1 = OnePoint.infty then 0 else if x.1 = ((0 : ℝ) : OnePoint ℝ) then 1 else 2

theorem threePtCode_injective : Function.Injective threePtCode := by
  rintro ⟨x, hx | hx | hx⟩ ⟨y, hy | hy | hy⟩ h <;> subst hx hy <;>
    first
    | rfl
    | simp [threePtCode] at h

/-- The listing `(∞, 0, 1)` of `{∞, 0, 1}`. -/
def threePtList : Fin 3 → ThreePt :=
  ![⟨OnePoint.infty, .inl rfl⟩, ⟨((0 : ℝ) : OnePoint ℝ), .inr (.inl rfl)⟩,
    ⟨((1 : ℝ) : OnePoint ℝ), .inr (.inr rfl)⟩]

theorem threePtCode_list (i : Fin 3) : threePtCode (threePtList i) = i := by
  fin_cases i <;> simp [threePtCode, threePtList]

/-- `Conf⁺_s(B)` is at most a point for every `s ⊆ {∞, 0, 1}`. -/
theorem subsingleton_positiveMapConfigurations (s : Finset ThreePt) :
    Subsingleton (positiveMapConfigurations 1 s) := by
  refine ⟨?_⟩
  rintro ⟨_, β, hβ, rfl⟩ ⟨_, β', hβ', rfl⟩
  refine Subtype.ext ?_
  have hinj : Function.Injective fun x : s => threePtCode x.1 :=
    fun a b h => Subtype.ext (threePtCode_injective h)
  have hcard : Fintype.card s ≤ 3 := by simpa using Fintype.card_le_of_injective _ hinj
  rcases Nat.lt_or_ge (Fintype.card s) 3 with h | h
  · let e := (Fintype.equivFin s).symm
    exact mk_eq_of_isPositiveMap (by omega) e e.bijective
      (fun i j l hij hjl => by have := l.isLt; have := Fin.lt_def.1 hij;
                               have := Fin.lt_def.1 hjl; omega) hβ hβ'
  · have hbij : Function.Bijective fun x : s => threePtCode x.1 :=
      (Fintype.bijective_iff_injective_and_card _).2
        ⟨hinj, by have := Fintype.card_coe s; simp; omega⟩
    have hmem (i : Fin 3) : threePtList i ∈ s := by
      obtain ⟨y, hy⟩ := hbij.2 i
      rw [← threePtCode_list i] at hy
      rw [← threePtCode_injective hy]
      exact y.2
    let x : Fin 3 → s := fun i => ⟨threePtList i, hmem i⟩
    have hxinj : Function.Injective x := fun i j h => by
      rw [← threePtCode_list i, ← threePtCode_list j]
      exact congrArg (fun y : s => threePtCode y.1) h
    refine mk_eq_of_isPositiveMap le_rfl x
      ((Fintype.bijective_iff_injective_and_card _).2
        ⟨hxinj, by have := Fintype.card_coe s; simp; omega⟩) ?_ hβ hβ'
    intro i j l hij hjl
    fin_cases i <;> fin_cases j <;> fin_cases l <;>
      first
      | exact absurd hij (by decide)
      | exact absurd hjl (by decide)
      | (show sbtw (OnePoint.infty : OnePoint ℝ) ((0 : ℝ) : OnePoint ℝ) ((1 : ℝ) : OnePoint ℝ)
         rw [sbtw_onePoint_iff]; simp)

/-- The point of `Conf⁺_s(B)`: the restriction of `∞ ↦ B⁺`, `0 ↦ B⁻`, `1 ↦ x₁(1)B⁻` to `s`. -/
def standardConfiguration (s : Finset ThreePt) : positiveMapConfigurations 1 s :=
  ⟨_, betaThree 1 ∘ Subtype.val,
    isPositiveMap_comp isPositiveMap_threePt _ Subtype.val_injective fun _ _ _ h => h, rfl⟩

/-- The configuration functor of `SL_2` on the cyclic set `{∞, 0, 1} ⊆ P¹(ℝ)` (FG §6.8,
eq. (6.18)): every `Conf_s(B)` is a point with chart `𝔾_m⁰`, every `Res` is `𝟙 𝔾_m⁰`, and
`Conf_s(B)(ℝ>0) = Conf⁺_s(B)` is the class of the positive map `∞ ↦ B⁺`, `0 ↦ B⁻`,
`1 ↦ x₁(1)B⁻` restricted to `s`. -/
def threePointConfigurationFunctor : FlagConfigurationFunctor 1 ThreePt where
  torus _ := torusZero
  res _ _ _ := 𝟙 torusZero
  res_id _ := rfl
  res_comp _ _ _ _ _ _ := (Category.comp_id _).symm
  realPoints s :=
    haveI := subsingleton_positiveMapConfigurations s
    equivOfSubsingletonOfSubsingleton (fun _ => standardConfiguration s) fun _ => pointZero
  realPoints_res {s t} f hf hf' x := by
    have := subsingleton_positiveMapConfigurations s
    show (standardConfiguration s).1 = configurationSpace.comap f (standardConfiguration t).1
    exact congrArg Subtype.val (Subsingleton.elim (standardConfiguration s)
      ⟨_, (betaThree 1 ∘ Subtype.val) ∘ f, isPositiveMap_comp (isPositiveMap_comp
        isPositiveMap_threePt _ Subtype.val_injective fun _ _ _ h => h) f hf hf', rfl⟩)

/-- The function field `ℚ(Λ)` of a torus. -/
abbrev FF (H : PositiveTorus) : Type := (torusScheme ℚ H.Λ).functionField

/-- The constants `ℚ → ℚ(Λ)`. -/
def cst (H : PositiveTorus) : ℚ →+* FF H :=
  (algebraMap (AddMonoidAlgebra ℚ H.Λ) (FF H)).comp AddMonoidAlgebra.singleZeroRingHom

theorem coeff_one_nonneg' {Λ : Type} [AddCommGroup Λ] (v : Λ) :
    0 ≤ (1 : AddMonoidAlgebra ℚ Λ).coeff v := by
  classical
  simp only [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs <;> norm_num

/-- A non-zero Laurent polynomial with non-negative coefficients, as a positive function. -/
def posPoly (H : PositiveTorus) (a : AddMonoidAlgebra ℚ H.Λ) (ha : a ≠ 0)
    (hn : ∀ v, 0 ≤ a.coeff v) : H.positiveFunctions :=
  ⟨algebraMap _ (FF H) a, a, 1, ha, one_ne_zero, hn, coeff_one_nonneg', by rw [map_one, mul_one]⟩

theorem single_nonneg {Λ : Type} [AddCommGroup Λ] (m : Λ) {q : ℚ} (hq : 0 ≤ q) (v : Λ) :
    0 ≤ (AddMonoidAlgebra.single m q).coeff v := by
  classical
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs <;> simp [hq]

/-- The positive constant `q ∈ ℚ>0` on a torus. -/
def constP (H : PositiveTorus) (q : ℚ) (hq : 0 < q) : H.positiveFunctions :=
  posPoly H (.single 0 q) (AddMonoidAlgebra.single_ne_zero.mpr hq.ne') (single_nonneg 0 hq.le)

theorem constP_val (H : PositiveTorus) (q : ℚ) (hq : 0 < q) :
    ((constP H q hq : H.positiveFunctions) : FF H) = cst H q := rfl

/-- A map on positive functions preserving `+`, `×` and valued in non-zero elements of a field
is the identity on positive constants. -/
theorem map_constP {K : Type*} [Field K] (c : ℚ →+* K) (H : PositiveTorus)
    (φ : H.positiveFunctions → K) (hne : ∀ f, φ f ≠ 0)
    (hadd : ∀ f g h : H.positiveFunctions, (h : FF H) = f + g → φ h = φ f + φ g)
    (hmul : ∀ f g h : H.positiveFunctions, (h : FF H) = f * g → φ h = φ f * φ g)
    (q : ℚ) (hq : 0 < q) : φ (constP H q hq) = c q := by
  have h1 : φ (constP H 1 one_pos) = 1 := by
    have h := hmul (constP H 1 one_pos) (constP H 1 one_pos) (constP H 1 one_pos)
      (by rw [constP_val, ← map_mul, mul_one])
    exact (mul_left_cancel₀ (hne _) ((mul_one _).trans h)).symm
  have hnat (m : ℕ) : φ (constP H (m + 1) (by positivity)) = m + 1 := by
    induction m with
    | zero => simpa using h1
    | succ m ih =>
      have h := hadd (constP H (m + 1) (by positivity)) (constP H 1 one_pos)
        (constP H ((m + 1 : ℕ) + 1) (by positivity)) (by
          rw [constP_val, constP_val, constP_val, ← map_add]; push_cast; rfl)
      rw [h, ih, h1]; push_cast; ring
  have hn : 0 < q.num := Rat.num_pos.2 hq
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (q.num : ℚ) = m + 1 := by
    obtain ⟨m, hm⟩ := Int.eq_succ_of_zero_lt hn
    exact ⟨m, by rw [hm]; push_cast; ring⟩
  obtain ⟨d, hd⟩ : ∃ d : ℕ, (q.den : ℚ) = d + 1 := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero q.den_nz
    exact ⟨d, by rw [hd]; push_cast; ring⟩
  have hqd : q * (d + 1) = m + 1 := by rw [← hm, ← hd, Rat.mul_den_eq_num]
  have h := hmul (constP H q hq) (constP H (d + 1) (by positivity))
    (constP H (m + 1) (by positivity)) (by rw [constP_val, constP_val, constP_val, ← map_mul, hqd])
  rw [hnat, hnat] at h
  have hd0 : ((d : K) + 1) ≠ 0 := by
    have : c ((d : ℚ) + 1) ≠ 0 := (map_ne_zero c).2 (by positivity)
    rwa [map_add, map_natCast, map_one] at this
  have hc : c q * ((d : K) + 1) = m + 1 := by
    have := congrArg c hqd
    rwa [map_mul, map_add, map_add, map_natCast, map_natCast, map_one] at this
  exact mul_right_cancel₀ hd0 (h.symm.trans hc.symm)

/-- Such a map on `Q₊(𝔾_m⁰)` is `f ↦ ratio f`. -/
theorem map_eq_ratio {K : Type*} [Field K] (c : ℚ →+* K)
    (φ : torusZero.positiveFunctions → K) (hne : ∀ f, φ f ≠ 0)
    (hadd : ∀ f g h : torusZero.positiveFunctions, (h : FF torusZero) = f + g →
      φ h = φ f + φ g)
    (hmul : ∀ f g h : torusZero.positiveFunctions, (h : FF torusZero) = f * g →
      φ h = φ f * φ g)
    (f : torusZero.positiveFunctions) : φ f = c (ratio f) := by
  obtain ⟨a, b, ha, hb, hna, hnb, hf⟩ := f.2
  have pa := coeff_zero_pos ha hna
  have pb := coeff_zero_pos hb hnb
  have h := hmul f (constP _ _ pb) (constP _ _ pa) (by
    rw [constP_val, constP_val]
    change algZero (.single 0 (a.coeff 0)) = _ * algZero (.single 0 (b.coeff 0))
    rw [← eq_single, ← eq_single]; exact hf.symm)
  rw [map_constP c _ φ hne hadd hmul, map_constP c _ φ hne hadd hmul] at h
  rw [ratio_eq f pb hf, map_div₀]
  have : c (b.coeff 0) ≠ 0 := (map_ne_zero c).2 pb.ne'
  field_simp
  exact h.symm

theorem pullback_eq_cst {H : PositiveTorus} (ψ : H ⟶ torusZero) (f : torusZero.positiveFunctions) :
    ((PositiveMap.pullback ψ f : H.positiveFunctions) : FF H) = cst H (ratio f) :=
  map_eq_ratio (cst H) (fun f => (PositiveMap.pullback ψ f : FF H))
    (fun f => latticeTorus.ne_zero_of_mem_positiveRationalFunctions (PositiveMap.pullback ψ f).2)
    (PositiveMap.map_add' ψ) (PositiveMap.map_mul' ψ) f

/-- There is at most one positive map into `𝔾_m⁰`. -/
instance (H : PositiveTorus) : Subsingleton (H ⟶ torusZero) :=
  ⟨fun ψ ψ' => PositiveMap.ext (funext fun f => Subtype.ext
    ((pullback_eq_cst ψ f).trans (pullback_eq_cst ψ' f).symm))⟩

theorem ratio_add {f g h : torusZero.positiveFunctions} (e : (h : FF torusZero) = f + g) :
    ratio h = ratio f + ratio g := by
  have : (ratio h : ℝ) = ratio f + ratio g := congrArg Subtype.val (pointZero.map_add' f g h e)
  exact_mod_cast this

theorem ratio_mul {f g h : torusZero.positiveFunctions} (e : (h : FF torusZero) = f * g) :
    ratio h = ratio f * ratio g := by
  have : (ratio h : ℝ) = ratio f * ratio g := congrArg Subtype.val (pointZero.map_mul' f g h e)
  exact_mod_cast this

/-- The positive map `H → 𝔾_m⁰` (a point is the final object): `f ↦ ratio f`. -/
def toZero (H : PositiveTorus) : H ⟶ torusZero :=
  show PositiveMap H torusZero from
  { pullback := fun f => constP H (ratio f) (ratio_pos f)
    map_add' := fun f g h e => by
      simp only [constP_val]; rw [ratio_add e, map_add]
    map_mul' := fun f g h e => by
      simp only [constP_val]; rw [ratio_mul e, map_mul] }

/-- The rank-one torus `𝔾_m¹ = Spec ℚ[ℤ¹]`. -/
abbrev torusOne : PositiveTorus := PositiveTorus.standard 1

/-- The generator `e₁ ∈ ℤ¹`. -/
abbrev e1 : Fin 1 →₀ ℤ := Finsupp.single 0 1

/-- The coordinate `X = X^{e₁}` of `𝔾_m¹`. -/
abbrev Xc : torusOne.positiveFunctions := PositiveTorus.character torusOne e1

theorem eq_smul_e1 (m : Fin 1 →₀ ℤ) : m = (m 0) • e1 :=
  Finsupp.ext fun i => by fin_cases i; simp

/-- The character `m ↦ x^{m₀}` of `ℤ¹` at `x ∈ ℝ>0`. -/
def powHom (x : PosReal) : Multiplicative (Fin 1 →₀ ℤ) →* ℝ where
  toFun m := (x : ℝ) ^ (Multiplicative.toAdd m 0)
  map_one' := by simp
  map_mul' a b := by simp [zpow_add₀ x.2.ne']

/-- Evaluation `ℚ[ℤ¹] → ℝ` at `x ∈ ℝ>0`. -/
def ev (x : PosReal) : AddMonoidAlgebra ℚ (Fin 1 →₀ ℤ) →ₐ[ℚ] ℝ :=
  AddMonoidAlgebra.lift ℚ ℝ _ (powHom x)

theorem ev_single (x : PosReal) (m : Fin 1 →₀ ℤ) (q : ℚ) :
    ev x (.single m q) = q * (x : ℝ) ^ (m 0) := by
  rw [ev, AddMonoidAlgebra.lift_single, Rat.smul_def]; rfl

theorem ev_pos (x : PosReal) {a : AddMonoidAlgebra ℚ (Fin 1 →₀ ℤ)} (ha : a ≠ 0)
    (hn : ∀ v, 0 ≤ a.coeff v) : 0 < ev x a := by
  rw [ev, AddMonoidAlgebra.lift_apply, Finsupp.sum]
  have hs : a.coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro h; exact ha (AddMonoidAlgebra.ext h)
  refine Finset.sum_pos (fun m hm => ?_) hs
  have hc : 0 < a.coeff m := lt_of_le_of_ne (hn m) (Ne.symm (Finsupp.mem_support_iff.1 hm))
  rw [Rat.smul_def]
  exact mul_pos (by exact_mod_cast hc) (zpow_pos x.2 _)

/-- The value `ev_x(a)/ev_x(b)` at `x` of a positive function `f = a/b` on `𝔾_m¹`. -/
def evalF (x : PosReal) (f : torusOne.positiveFunctions) : ℝ :=
  ev x (Classical.choose f.2) / ev x (Classical.choose (Classical.choose_spec f.2))

theorem ev_div_eq (x : PosReal) (f : torusOne.positiveFunctions)
    {a b a' b' : AddMonoidAlgebra ℚ (Fin 1 →₀ ℤ)} (hb : ev x b ≠ 0) (hb' : ev x b' ≠ 0)
    (h : (f : FF torusOne) * algebraMap _ _ b = algebraMap _ _ a)
    (h' : (f : FF torusOne) * algebraMap _ _ b' = algebraMap _ _ a') :
    ev x a' / ev x b' = ev x a / ev x b := by
  rw [div_eq_div_iff hb' hb]
  have e : a' * b = a * b' :=
    IsFractionRing.injective (AddMonoidAlgebra ℚ (Fin 1 →₀ ℤ)) (FF torusOne)
      (by rw [map_mul, map_mul, ← h, ← h']; ring)
  have := congrArg (ev x) e
  rwa [map_mul, map_mul] at this

theorem evalF_eq (x : PosReal) (f : torusOne.positiveFunctions)
    {a b : AddMonoidAlgebra ℚ (Fin 1 →₀ ℤ)} (hb : ev x b ≠ 0)
    (h : (f : FF torusOne) * algebraMap _ _ b = algebraMap _ _ a) :
    evalF x f = ev x a / ev x b := by
  obtain ⟨-, hb₀, -, hnb₀, hf⟩ := Classical.choose_spec (Classical.choose_spec f.2)
  exact ev_div_eq x f hb (ev_pos x hb₀ hnb₀).ne' h hf

theorem evalF_pos (x : PosReal) (f : torusOne.positiveFunctions) : 0 < evalF x f := by
  obtain ⟨ha₀, hb₀, hna, hnb, -⟩ := Classical.choose_spec (Classical.choose_spec f.2)
  exact div_pos (ev_pos x ha₀ hna) (ev_pos x hb₀ hnb)

/-- The `ℝ>0`-point of `𝔾_m¹` at `x`: `a/b ↦ a(x)/b(x)`. -/
def evalPoint (x : PosReal) : torusOne.Point PosReal where
  toFun f := ⟨evalF x f, evalF_pos x f⟩
  map_add' f g h e := by
    obtain ⟨af, bf, -, hbf, -, hnbf, hf⟩ := f.2
    obtain ⟨ag, bg, -, hbg, -, hnbg, hg⟩ := g.2
    have pf := ev_pos x hbf hnbf
    have pg := ev_pos x hbg hnbg
    have hh : (h : FF torusOne) * algebraMap _ _ (bf * bg) =
        algebraMap _ _ (af * bg + ag * bf) := by
      rw [e, map_mul, map_add, map_mul, map_mul, ← hf, ← hg]; ring
    apply Subtype.ext
    show evalF x h = evalF x f + evalF x g
    rw [evalF_eq x h (by rw [map_mul]; positivity) hh, evalF_eq x f pf.ne' hf,
      evalF_eq x g pg.ne' hg, map_mul, map_add, map_mul, map_mul]
    field_simp
  map_mul' f g h e := by
    obtain ⟨af, bf, -, hbf, -, hnbf, hf⟩ := f.2
    obtain ⟨ag, bg, -, hbg, -, hnbg, hg⟩ := g.2
    have pf := ev_pos x hbf hnbf
    have pg := ev_pos x hbg hnbg
    have hh : (h : FF torusOne) * algebraMap _ _ (bf * bg) = algebraMap _ _ (af * ag) := by
      rw [e, map_mul, map_mul, ← hf, ← hg]; ring
    apply Subtype.ext
    show evalF x h = evalF x f * evalF x g
    rw [evalF_eq x h (by rw [map_mul]; positivity) hh, evalF_eq x f pf.ne' hf,
      evalF_eq x g pg.ne' hg, map_mul, map_mul]
    field_simp

section Classify

variable (l : torusOne.Point PosReal)

/-- The real value of an `ℝ>0`-point. -/
def lv (f : torusOne.positiveFunctions) : ℝ := ((l.toFun f : PosReal) : ℝ)

theorem lv_add {f g h : torusOne.positiveFunctions} (e : (h : FF torusOne) = f + g) :
    lv l h = lv l f + lv l g := congrArg Subtype.val (l.map_add' f g h e)

theorem lv_mul {f g h : torusOne.positiveFunctions} (e : (h : FF torusOne) = f * g) :
    lv l h = lv l f * lv l g := congrArg Subtype.val (l.map_mul' f g h e)

theorem lv_pos (f : torusOne.positiveFunctions) : 0 < lv l f := (l.toFun f).2

theorem lv_const (q : ℚ) (hq : 0 < q) : lv l (constP torusOne q hq) = q :=
  map_constP (Rat.castHom ℝ) torusOne (lv l) (fun f => (lv_pos l f).ne')
    (fun _ _ _ e => lv_add l e) (fun _ _ _ e => lv_mul l e) q hq

theorem character_add (v w : Fin 1 →₀ ℤ) :
    ((PositiveTorus.character torusOne (v + w) : torusOne.positiveFunctions) : FF torusOne) =
      PositiveTorus.character torusOne v * PositiveTorus.character torusOne w := by
  show algebraMap _ (FF torusOne) _ = algebraMap _ _ _ * algebraMap _ _ _
  rw [← map_mul, AddMonoidAlgebra.single_mul_single, one_mul]

theorem lv_char (k : ℤ) :
    lv l (PositiveTorus.character torusOne (k • e1)) = (lv l Xc) ^ k := by
  induction k using Int.induction_on with
  | zero =>
    rw [zero_smul, zpow_zero]
    have : PositiveTorus.character torusOne 0 = constP torusOne 1 one_pos := Subtype.ext rfl
    rw [this, lv_const]; simp
  | succ k ih =>
    rw [add_smul, one_smul, lv_mul l (character_add _ _), ih, zpow_add_one₀ (lv_pos l Xc).ne']
  | pred k ih =>
    have h := lv_mul l (character_add ((-(k : ℤ) - 1) • e1) e1)
    have hk : (-(k : ℤ) - 1) • e1 + e1 = (-(k : ℤ)) • e1 := by
      rw [sub_smul, one_smul, sub_add_cancel]
    rw [hk, ih] at h
    rw [zpow_sub_one₀ (lv_pos l Xc).ne', h]
    field_simp [(lv_pos l Xc).ne']

theorem lv_monomial (m : Fin 1 →₀ ℤ) (q : ℚ) (hq : 0 < q) :
    lv l (posPoly torusOne (.single m q) (AddMonoidAlgebra.single_ne_zero.mpr hq.ne')
      (single_nonneg m hq.le)) = q * (lv l Xc) ^ (m 0) := by
  have h := lv_mul l (f := constP torusOne q hq) (g := PositiveTorus.character torusOne m)
    (h := posPoly torusOne (.single m q) (AddMonoidAlgebra.single_ne_zero.mpr hq.ne')
      (single_nonneg m hq.le)) (by
      show algebraMap _ (FF torusOne) _ = algebraMap _ _ _ * algebraMap _ _ _
      rw [← map_mul]; congr 1
      change _ = AddMonoidAlgebra.single 0 q * _
      rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one])
  rw [h, lv_const]
  conv_lhs => rw [eq_smul_e1 m]
  rw [lv_char]

theorem lv_poly (a : AddMonoidAlgebra ℚ (Fin 1 →₀ ℤ)) (ha : a ≠ 0) (hn : ∀ v, 0 ≤ a.coeff v) :
    lv l (posPoly torusOne a ha hn) = ev (l.toFun Xc) a := by
  obtain ⟨p⟩ := a
  induction p using Finsupp.induction with
  | zero => exact absurd rfl ha
  | single_add m b f hm hb ih =>
    have hb' : 0 < b := by
      have := hn m
      simp only [Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.notMem_support_iff.1 hm, add_zero] at this
      exact lt_of_le_of_ne this (Ne.symm hb)
    have hsplit : (AddMonoidAlgebra.ofCoeff (Finsupp.single m b + f) :
        AddMonoidAlgebra ℚ (Fin 1 →₀ ℤ)) = .single m b + .ofCoeff f := rfl
    by_cases hf0 : f = 0
    · subst hf0
      have e : (AddMonoidAlgebra.ofCoeff (Finsupp.single m b + 0) :
          AddMonoidAlgebra ℚ (Fin 1 →₀ ℤ)) = .single m b := by rw [add_zero]; rfl
      have hp : posPoly torusOne _ ha hn = posPoly torusOne (.single m b)
          (AddMonoidAlgebra.single_ne_zero.mpr hb) (single_nonneg m hb'.le) :=
        Subtype.ext (congrArg (algebraMap _ (FF torusOne)) e)
      rw [hp, lv_monomial l m b hb', e, ev_single]; rfl
    · have hnf : ∀ v, 0 ≤ (AddMonoidAlgebra.ofCoeff f : AddMonoidAlgebra ℚ _).coeff v := by
        intro v
        by_cases hv : v = m
        · subst hv; show 0 ≤ f v; rw [Finsupp.notMem_support_iff.1 hm]
        · have := hn v
          simpa [Finsupp.single_apply, Ne.symm hv] using this
      have hf0' : (AddMonoidAlgebra.ofCoeff f : AddMonoidAlgebra ℚ (Fin 1 →₀ ℤ)) ≠ 0 :=
        fun h => hf0 (congrArg AddMonoidAlgebra.coeff h)
      have h := lv_add l (f := posPoly torusOne (.single m b)
        (AddMonoidAlgebra.single_ne_zero.mpr hb) (single_nonneg m hb'.le))
        (g := posPoly torusOne (.ofCoeff f) hf0' hnf)
        (h := posPoly torusOne _ ha hn) (by
          show algebraMap _ (FF torusOne) _ = algebraMap _ _ _ + algebraMap _ _ _
          rw [← map_add, hsplit])
      rw [h, lv_monomial l m b hb', ih hf0' hnf, hsplit, map_add, ev_single]; rfl

theorem lv_eq (f : torusOne.positiveFunctions) {a b : AddMonoidAlgebra ℚ (Fin 1 →₀ ℤ)}
    (ha : a ≠ 0) (hb : b ≠ 0) (hna : ∀ v, 0 ≤ a.coeff v) (hnb : ∀ v, 0 ≤ b.coeff v)
    (h : (f : FF torusOne) * algebraMap _ _ b = algebraMap _ _ a) :
    lv l f = ev (l.toFun Xc) a / ev (l.toFun Xc) b := by
  have e := lv_mul l (f := f) (g := posPoly torusOne b hb hnb) (h := posPoly torusOne a ha hna)
    h.symm
  rw [lv_poly, lv_poly] at e
  rw [e, mul_div_assoc, div_self (ev_pos _ hb hnb).ne', mul_one]

end Classify

/-- `𝔾_m¹(ℝ>0) = ℝ>0`, `l ↦ l(X)`. -/
def pointOneEquiv : torusOne.Point PosReal ≃ PosReal where
  toFun l := l.toFun Xc
  invFun := evalPoint
  left_inv l := by
    refine PositiveTorus.Point.ext (funext fun f => Subtype.ext ?_)
    obtain ⟨a, b, ha, hb, hna, hnb, hf⟩ := f.2
    show evalF _ f = lv l f
    rw [lv_eq l f ha hb hna hnb hf, evalF_eq _ f (ev_pos _ hb hnb).ne' hf]
  right_inv x := by
    apply Subtype.ext
    show evalF x Xc = x
    rw [evalF_eq x Xc (b := 1) (a := .single e1 1) (by rw [map_one]; exact one_ne_zero)
      (by rw [map_one, mul_one]; rfl), ev_single, map_one]
    simp

/-- The lattice automorphism `-1` of `ℤ¹`. -/
def negE : (Fin 1 →₀ ℤ) ≃+ (Fin 1 →₀ ℤ) := AddEquiv.neg _

/-- The inversion `X ↦ X⁻¹` of `𝔾_m¹`, a positive map. -/
def invHom : torusOne ⟶ torusOne :=
  show PositiveMap torusOne torusOne from
  { pullback := fun f => ⟨latticeTorus.monomialPullback negE f,
      (PositiveTorus.monomialIso (H₁ := torusOne) (H₂ := torusOne) negE).mapsTo_pullback f.2⟩
    map_add' := fun _ _ _ e => by simp only [e, map_add]
    map_mul' := fun _ _ _ e => by simp only [e, map_mul] }

theorem monomialPullback_negE_negE (z : FF torusOne) :
    latticeTorus.monomialPullback negE (latticeTorus.monomialPullback negE z) = z := by
  have : ((latticeTorus.monomialPullback negE).toRingHom.comp
      (latticeTorus.monomialPullback negE).toRingHom) = RingHom.id (FF torusOne) := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors (AddMonoidAlgebra ℚ (Fin 1 →₀ ℤ)))
      (RingHom.ext fun a => ?_)
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      latticeTorus.monomialPullback_algebraMap, RingHom.id_apply]
    congr 1
    refine AddMonoidAlgebra.ext (Finsupp.ext fun v => ?_)
    simp [AddMonoidAlgebra.domCongr, negE]
  exact congrArg (fun φ : FF torusOne →+* FF torusOne => φ z) this

theorem invHom_invHom : invHom ≫ invHom = 𝟙 torusOne :=
  PositiveMap.ext (funext fun f => Subtype.ext (monomialPullback_negE_negE f))

theorem invHom_X (l : torusOne.Point PosReal) :
    (((PositiveTorus.pointsFunctor PosReal).map invHom l).toFun Xc : ℝ) =
      ((l.toFun Xc : PosReal) : ℝ)⁻¹ := by
  have e : PositiveMap.pullback invHom Xc = PositiveTorus.character torusOne ((-1 : ℤ) • e1) := by
    apply Subtype.ext
    show latticeTorus.monomialPullback negE (algebraMap _ _ _) = algebraMap _ _ _
    rw [latticeTorus.monomialPullback_algebraMap]
    congr 1
    refine AddMonoidAlgebra.ext (Finsupp.ext fun v => ?_)
    simp [AddMonoidAlgebra.domCongr, negE]
  show lv l (PositiveMap.pullback invHom Xc) = _
  rw [e, lv_char, _root_.zpow_neg_one]; rfl

section FourPoint
open Fin.NatCast

/-- `SL_2(ℝ)`. -/
abbrev SLR : Type := SpecialLinearGroup (Fin 2) ℝ

/-- The flag `x₁(z)B⁻`, the point `z` of `ℝ ⊆ P¹(ℝ)`. -/
def pt (z : ℝ) : FlagVariety 1 ℝ := QuotientGroup.mk (unitri z * W ℝ)

/-- The flag `B⁺`, the point `∞` of `P¹(ℝ)`. -/
def inf : FlagVariety 1 ℝ := QuotientGroup.mk 1

theorem mk_eq_pt_iff (a : SLR) (z : ℝ) :
    (QuotientGroup.mk a : FlagVariety 1 ℝ) = pt z ↔
      (a : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = a 1 0 * z := by
  rw [pt, flag_eq_iff, unitri_mul_W]
  simp

theorem mk_eq_inf_iff (a : SLR) :
    (QuotientGroup.mk a : FlagVariety 1 ℝ) = inf ↔ (a : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := by
  rw [inf, flag_eq_iff]
  simp [eq_comm]

/-- The element `!![a, b; c, d]` of `SL_2(ℝ)`. -/
def mat (a b c d : ℝ) (h : a * d - b * c = 1) : SLR :=
  ⟨!![a, b; c, d], by rw [det_fin_two_of]; exact h⟩

theorem smul_pt (g : SLR) (z : ℝ) :
    g • pt z = QuotientGroup.mk (g * (unitri z * W ℝ)) := by
  rw [pt, MulAction.Quotient.smul_mk, smul_eq_mul]

theorem col_pt (g : SLR) (z : ℝ) :
    ((g * (unitri z * W ℝ) : SLR) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = g 0 0 * z + g 0 1 ∧
    ((g * (unitri z * W ℝ) : SLR) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = g 1 0 * z + g 1 1 := by
  rw [coe_mul, unitri_mul_W]
  simp [mul_apply, Fin.sum_univ_two]

theorem mat_smul_pt {a b c d : ℝ} (h : a * d - b * c = 1) {z w : ℝ}
    (e : a * z + b = (c * z + d) * w) : mat a b c d h • pt z = pt w := by
  rw [smul_pt, mk_eq_pt_iff, (col_pt _ _).1, (col_pt _ _).2]
  simpa [mat] using e

theorem mat_smul_pt_inf {a b c d : ℝ} (h : a * d - b * c = 1) {z : ℝ}
    (e : c * z + d = 0) : mat a b c d h • pt z = inf := by
  rw [smul_pt, mk_eq_inf_iff, (col_pt _ _).2]
  simpa [mat] using e

theorem mat_smul_inf {a b c d : ℝ} (h : a * d - b * c = 1) {w : ℝ}
    (e : a = c * w) : mat a b c d h • inf = pt w := by
  rw [inf, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, mk_eq_pt_iff]
  simpa [mat] using e

theorem mat_smul_inf_inf {a b c d : ℝ} (h : a * d - b * c = 1)
    (e : c = 0) : mat a b c d h • inf = inf := by
  show (QuotientGroup.mk (mat a b c d h * 1) : FlagVariety 1 ℝ) = inf
  rw [mul_one, mk_eq_inf_iff]
  simpa [mat] using e

theorem inf_eq : flagPlus 1 ℝ = inf := rfl

theorem minus_eq_pt : flagMinus 1 ℝ = pt 0 := by
  rw [minus_eq, mk_eq_pt_iff]; simp [W]

theorem unitri_smul_minus (a : ℝ) : unitri a • flagMinus 1 ℝ = pt a := by
  rw [minus_eq, MulAction.Quotient.smul_mk, smul_eq_mul]; rfl

theorem unitri_mem_positive' {a : ℝ} (ha : 0 < a) : unitri a ∈ positiveUpperUnipotent := by
  refine ⟨fun i => by fin_cases i <;> rfl,
    tput_fin_two (by simp [unitri]) (by simp [unitri]) (by simp [unitri, ha]) (by simp [unitri])⟩

/-- The sequence `u₀ = x₁(a)`, `u_j = x₁(b)` (`j ≥ 1`). -/
def uab (a b : ℝ) : ℕ → SLR := fun j => if j = 0 then unitri a else unitri b

theorem uab_mem {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (j : ℕ) :
    uab a b j ∈ positiveUpperUnipotent := by
  unfold uab; split_ifs
  exacts [unitri_mem_positive' ha, unitri_mem_positive' hb]

theorem tuple_uab_three (a b : ℝ) :
    (positiveFlagTuple 1 (uab a b) : Fin 3 → FlagVariety 1 ℝ) = ![inf, pt 0, pt a] := by
  funext i
  fin_cases i
  · simp [positiveFlagTuple, inf_eq]
  · simp [positiveFlagTuple, minus_eq_pt]
  · simp [positiveFlagTuple, uab, unitri_smul_minus]

theorem tuple_uab_four (a b : ℝ) :
    (positiveFlagTuple 1 (uab a b) : Fin 4 → FlagVariety 1 ℝ) =
      ![inf, pt 0, pt a, pt (a + b)] := by
  funext i
  fin_cases i
  · simp [positiveFlagTuple, inf_eq]
  · simp [positiveFlagTuple, minus_eq_pt]
  · simp [positiveFlagTuple, uab, unitri_smul_minus]
  · simp [positiveFlagTuple, uab, List.range_succ, minus_eq, MulAction.Quotient.smul_mk]
    rw [mk_eq_pt_iff, coe_mul, coe_mul]
    simp [unitri, W, mul_apply, Fin.sum_univ_two]
    ring

theorem pos_three {y : Fin 3 → FlagVariety 1 ℝ} (g : SLR) {a : ℝ} (ha : 0 < a)
    (h : g • y = ![inf, pt 0, pt a]) : IsPositiveConfiguration 1 (configurationSpace.mk y) :=
  ⟨uab a a, uab_mem ha ha, (mk_eq_mk_iff _ _).2 ⟨g, h.trans (tuple_uab_three a a).symm⟩⟩

theorem pos_four {y : Fin 4 → FlagVariety 1 ℝ} (g : SLR) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : g • y = ![inf, pt 0, pt a, pt (a + b)]) :
    IsPositiveConfiguration 1 (configurationSpace.mk y) :=
  ⟨uab a b, uab_mem ha hb, (mk_eq_mk_iff _ _).2 ⟨g, h.trans (tuple_uab_four a b).symm⟩⟩

/-- The Möbius map `z ↦ (z - q)/((q - p)(z - p))`, sending `(p, q, ∞)` to `(∞, 0, 1/(q - p))`. -/
def mob (p q : ℝ) (h : p ≠ q) : SLR :=
  mat (1 / (q - p)) (-q / (q - p)) 1 (-p) (by
    have : q - p ≠ 0 := sub_ne_zero.2 h.symm
    field_simp; ring)

theorem pos_inf_pt_pt {p q : ℝ} (h : p < q) :
    IsPositiveConfiguration 1 (configurationSpace.mk ![inf, pt p, pt q]) := by
  refine pos_three (mat 1 (-p) 0 1 (by ring)) (a := q - p) (by linarith) ?_
  funext i
  fin_cases i
  · exact mat_smul_inf_inf _ rfl
  · exact mat_smul_pt _ (by ring)
  · exact mat_smul_pt _ (by ring)

theorem pos_pt_pt_inf {p q : ℝ} (h : p < q) :
    IsPositiveConfiguration 1 (configurationSpace.mk ![pt p, pt q, inf]) := by
  have hqp : q - p ≠ 0 := by linarith
  refine pos_three (mob p q h.ne) (a := 1 / (q - p)) (by simp; linarith) ?_
  funext i
  fin_cases i
  · exact mat_smul_pt_inf _ (by ring)
  · exact mat_smul_pt _ (by field_simp; ring)
  · exact mat_smul_inf _ (by ring)

theorem pos_pt_inf_pt {p q : ℝ} (h : p < q) :
    IsPositiveConfiguration 1 (configurationSpace.mk ![pt q, inf, pt p]) := by
  have hqp : q - p ≠ 0 := by linarith
  refine pos_three (mat 0 (-1) 1 (-q) (by ring)) (a := 1 / (q - p)) (by simp; linarith) ?_
  funext i
  fin_cases i
  · exact mat_smul_pt_inf _ (by ring)
  · exact mat_smul_inf _ (by ring)
  · exact mat_smul_pt _ (by field_simp; ring)

theorem pos_pt_pt_pt {p q z : ℝ} (hpq : p ≠ q) (hzp : z ≠ p)
    (hw : 0 < (z - q) / ((q - p) * (z - p))) :
    IsPositiveConfiguration 1 (configurationSpace.mk ![pt p, pt q, pt z]) := by
  have hqp : q - p ≠ 0 := sub_ne_zero.2 hpq.symm
  have hzp' : z - p ≠ 0 := sub_ne_zero.2 hzp
  refine pos_three (mob p q hpq) hw ?_
  funext i
  fin_cases i
  · exact mat_smul_pt_inf _ (by ring)
  · exact mat_smul_pt _ (by field_simp; ring)
  · exact mat_smul_pt _ (by field_simp; ring)

theorem isOpposite_pt_pt {p q : ℝ} (h : p ≠ q) : FlagVariety.IsOpposite (pt p) (pt q) :=
  isOpposite_mk_of_det _ _ (by rw [unitri_mul_W, unitri_mul_W]; simpa [sub_eq_zero] using h)

theorem isOpposite_inf_pt (p : ℝ) : FlagVariety.IsOpposite inf (pt p) :=
  isOpposite_mk_of_det _ _ (by rw [unitri_mul_W]; simp)

theorem isOpposite_pt_inf (p : ℝ) : FlagVariety.IsOpposite (pt p) inf :=
  isOpposite_mk_of_det _ _ (by rw [unitri_mul_W]; simp)

/-- The positive map `0 ↦ B⁺ = ∞`, `1 ↦ B⁻ = 0`, `2 ↦ x₁(1)B⁻ = 1`, `3 ↦ x₁(1 + r)B⁻ = 1 + r` on
the cyclic set `ℤ/4 = Fin 4`: four flags with cross-ratio `r`. -/
def beta (r : ℝ) : Fin 4 → FlagVariety 1 ℝ := ![inf, pt 0, pt 1, pt (1 + r)]

theorem beta_isOpposite {r : ℝ} (hr : 0 < r) {i j : Fin 4} (h : i ≠ j) :
    FlagVariety.IsOpposite (beta r i) (beta r j) := by
  fin_cases i <;> fin_cases j <;> simp only [beta] <;>
    first
    | exact absurd rfl h
    | exact isOpposite_inf_pt _
    | exact isOpposite_pt_inf _
    | exact isOpposite_pt_pt (by simp; linarith)
    | exact isOpposite_pt_pt (by norm_num)

theorem sbtw_fin_iff {k : ℕ} (a b c : Fin k) :
    sbtw a b c ↔ (a < b ∧ b < c ∨ b < c ∧ c < a ∨ c < a ∧ a < b) := Iff.rfl

theorem rotation_fin4 : ∀ a b c d : Fin 4,
    (a < b ∧ b < c ∨ b < c ∧ c < a ∨ c < a ∧ a < b) →
    (a < b ∧ b < d ∨ b < d ∧ d < a ∨ d < a ∧ a < b) →
    (a < c ∧ c < d ∨ c < d ∧ d < a ∨ d < a ∧ a < c) →
    (b < c ∧ c < d ∨ c < d ∧ d < b ∨ d < b ∧ b < c) →
    b = a + 1 ∧ c = a + 2 ∧ d = a + 3 := by decide

/-- Rotating the four points by one step inverts the cross-ratio: `(0, 1, 1 + r, ∞)` is moved onto
`(∞, 0, 1, 1 + r⁻¹)` by `z ↦ c(z - 1)/z`, `c = (1 + r)/r`. -/
theorem beta_rotate_one {r : ℝ} (hr : 0 < r) :
    ∃ g : SLR, ∀ i : Fin 4, g • beta r (i + 1) = beta r⁻¹ i := by
  set t := Real.sqrt ((1 + r) / r)
  have ht : 0 < t := Real.sqrt_pos.2 (by positivity)
  have ht2 : t * t = (1 + r) / r := Real.mul_self_sqrt (by positivity)
  refine ⟨mat t (-t) t⁻¹ 0 (by field_simp; ring), fun i => ?_⟩
  fin_cases i
  · exact mat_smul_pt_inf _ (by ring)
  · exact mat_smul_pt _ (by ring)
  · change _ • pt (1 + r) = pt 1
    refine mat_smul_pt _ ?_
    field_simp
    field_simp at ht2
    linear_combination ht2
  · change _ • inf = pt (1 + r⁻¹)
    refine mat_smul_inf _ ?_
    field_simp
    field_simp at ht2
    linear_combination ht2

theorem beta_rotate (m : ℕ) : ∀ {r : ℝ}, 0 < r →
    ∃ g : SLR, ∀ i : Fin 4, g • beta r (i + (m : Fin 4)) = beta (if Even m then r else r⁻¹) i := by
  induction m with
  | zero => intro r _; exact ⟨1, fun i => by simp⟩
  | succ m ih =>
    intro r hr
    obtain ⟨g₁, h₁⟩ := beta_rotate_one hr
    obtain ⟨g₂, h₂⟩ := ih (inv_pos.2 hr)
    refine ⟨g₂ * g₁, fun i => ?_⟩
    rw [mul_smul, Nat.cast_succ, ← add_assoc, h₁, h₂]
    congr 1
    rcases Nat.even_or_odd m with h | h
    · simp [h, Nat.even_add_one]
    · simp [Nat.not_even_iff_odd.2 h, Nat.even_add_one]

theorem isPositiveMap_beta {r : ℝ} (hr : 0 < r) : IsPositiveMap 1 (beta r) := by
  intro k x hx hs
  have hk : k ≤ 4 := by simpa using Fintype.card_le_of_injective x hx
  interval_cases k
  · exact isPositive_fin_zero _
  · exact isPositive_fin_one _
  · exact isPositive_of_isOpposite _ (beta_isOpposite hr (hx.ne (by decide)))
  · have e : beta r ∘ x = ![beta r (x 0), beta r (x 1), beta r (x 2)] := by
      funext i; fin_cases i <;> rfl
    have h := hs 0 1 2 (by decide) (by decide)
    rw [e]
    rw [sbtw_fin_iff] at h
    generalize x 0 = a at h ⊢
    generalize x 1 = b at h ⊢
    generalize x 2 = c at h ⊢
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp only [beta] <;>
      first
      | exact absurd h (by decide)
      | exact pos_inf_pt_pt (by linarith)
      | exact pos_pt_pt_inf (by linarith)
      | exact pos_pt_inf_pt (by linarith)
      | exact pos_pt_pt_pt (by intro h; linarith) (by intro h; linarith)
          (by rw [div_pos_iff]; first
                | (left; constructor <;> nlinarith)
                | (right; constructor <;> nlinarith))
  · have h := rotation_fin4 (x 0) (x 1) (x 2) (x 3)
      ((sbtw_fin_iff _ _ _).1 (hs 0 1 2 (by decide) (by decide)))
      ((sbtw_fin_iff _ _ _).1 (hs 0 1 3 (by decide) (by decide)))
      ((sbtw_fin_iff _ _ _).1 (hs 0 2 3 (by decide) (by decide)))
      ((sbtw_fin_iff _ _ _).1 (hs 1 2 3 (by decide) (by decide)))
    have e : beta r ∘ x = fun i => beta r (i + ((x 0).val : Fin 4)) := by
      funext i
      simp only [Function.comp_apply, Fin.cast_val_eq_self]
      fin_cases i
      · simp
      · show beta r (x 1) = beta r (1 + x 0); rw [h.1, add_comm]
      · show beta r (x 2) = beta r (2 + x 0); rw [h.2.1, add_comm]
      · show beta r (x 3) = beta r (3 + x 0); rw [h.2.2, add_comm]
    obtain ⟨g, hg⟩ := beta_rotate (x 0).val hr
    have hr' : 0 < (if Even (x 0).val then r else r⁻¹) := by split_ifs <;> positivity
    rw [e]
    exact pos_four g one_pos hr' (funext fun i => (hg i).trans (by simp [beta]))

theorem smul_inf_eq_inf {g : SLR} (h : g • inf = inf) : (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := by
  have h' : (QuotientGroup.mk (g * 1) : FlagVariety 1 ℝ) = inf := h
  rwa [mul_one, mk_eq_inf_iff] at h'

theorem smul_pt_eq_pt {g : SLR} {z w : ℝ} (h : g • pt z = pt w) :
    (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * z + g 0 1 = (g 1 0 * z + g 1 1) * w := by
  rwa [smul_pt, mk_eq_pt_iff, (col_pt _ _).1, (col_pt _ _).2] at h

/-- The cross-ratio `r` of `beta r` is an invariant: `g • beta r' = beta r` forces `r = r'`. -/
theorem eq_of_smul_beta {g : SLR} {r r' : ℝ} (h : ∀ i, g • beta r' i = beta r i) : r = r' := by
  have h0 := smul_inf_eq_inf (h 0)
  have h1 := smul_pt_eq_pt (h 1)
  have h2 := smul_pt_eq_pt (h 2)
  have h3 := smul_pt_eq_pt (h 3)
  have hd : (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    rw [← det_fin_two]; exact g.2
  rw [h0] at h1 h2 h3 hd
  simp only [zero_mul, zero_add, mul_zero, mul_one, sub_zero] at h1 h2 h3 hd
  rw [h1] at h2 h3
  simp only [add_zero] at h2 h3
  rw [← h2] at h3 hd
  have hne : (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ≠ 0 := fun e => by rw [e] at hd; simp at hd
  have := mul_left_cancel₀ hne h3
  linarith

theorem smul_minus_eq_pt (M : SLR) (h : (M : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ≠ 0) :
    M • flagMinus 1 ℝ = pt ((M : Matrix (Fin 2) (Fin 2) ℝ) 0 1 / M 1 1) := by
  rw [minus_eq, MulAction.Quotient.smul_mk, smul_eq_mul, mk_eq_pt_iff, coe_mul, coe_W]
  simp [mul_apply, Fin.sum_univ_two]
  field_simp

/-- Every positive configuration of four flags is `SL_2(ℝ)`-conjugate to some `beta r`. -/
theorem exists_smul_beta {u : ℕ → SLR} (hu : ∀ j, u j ∈ positiveUpperUnipotent) :
    ∃ r : ℝ, 0 < r ∧ ∃ g : SLR,
      g • (positiveFlagTuple 1 u : Fin 4 → FlagVariety 1 ℝ) = beta r := by
  have hl0 : (u 0 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := (hu 0).2.1 (show (0 : Fin 2) < 1 by decide)
  have a00 := pos_entry_of_tput (hu 0).2 0 0 le_rfl
  have a01 := pos_entry_of_tput (hu 0).2 0 1 (by decide)
  have a11 := pos_entry_of_tput (hu 0).2 1 1 le_rfl
  have b01 := pos_entry_of_tput (hu 1).2 0 1 (by decide)
  have b11 := pos_entry_of_tput (hu 1).2 1 1 le_rfl
  set p := (u 0 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 / (u 0 : Matrix (Fin 2) (Fin 2) ℝ) 1 1
  set q := ((u 0 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * (u 1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 +
      (u 0 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 * (u 1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1) /
    ((u 0 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 * (u 1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1)
  have hp : 0 < p := div_pos a01 a11
  have hpq : p < q := by
    rw [div_lt_div_iff₀ a11 (mul_pos a11 b11)]
    nlinarith [mul_pos (mul_pos a00 b01) a11]
  have e2 : (positiveFlagTuple 1 u : Fin 4 → FlagVariety 1 ℝ) 2 = pt p := by
    simp only [positiveFlagTuple]
    simp only [Fin.isValue, Fin.val_two, OfNat.ofNat_ne_zero, if_false]
    simp [smul_minus_eq_pt _ a11.ne', p]
  have e3 : (positiveFlagTuple 1 u : Fin 4 → FlagVariety 1 ℝ) 3 = pt q := by
    simp only [positiveFlagTuple]
    have h11 : ((u 0 * u 1 : SLR) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ≠ 0 := by
      simp [coe_mul, mul_apply, Fin.sum_univ_two, hl0]; exact ⟨a11.ne', b11.ne'⟩
    simp [List.range_succ, smul_minus_eq_pt _ h11]
    simp [q, mul_apply, Fin.sum_univ_two, hl0]
  set t := Real.sqrt p
  have ht : 0 < t := Real.sqrt_pos.2 hp
  have ht2 : t * t = p := Real.mul_self_sqrt hp.le
  set g := mat t⁻¹ 0 0 t (by field_simp; ring)
  refine ⟨q / p - 1, by rw [sub_pos, one_lt_div hp]; exact hpq, g, funext fun i => ?_⟩
  fin_cases i
  · exact mat_smul_inf_inf _ rfl
  · change g • (positiveFlagTuple 1 u : Fin 4 → FlagVariety 1 ℝ) 1 = beta (q / p - 1) 1
    rw [show (positiveFlagTuple 1 u : Fin 4 → FlagVariety 1 ℝ) 1 = pt 0 by
      simp [positiveFlagTuple, minus_eq_pt]]
    exact mat_smul_pt _ (by simp)
  · change g • (positiveFlagTuple 1 u : Fin 4 → FlagVariety 1 ℝ) 2 = beta (q / p - 1) 2
    rw [e2]
    refine mat_smul_pt _ ?_
    field_simp
    linarith
  · change g • (positiveFlagTuple 1 u : Fin 4 → FlagVariety 1 ℝ) 3 = beta (q / p - 1) 3
    rw [e3]
    refine mat_smul_pt _ ?_
    field_simp
    linear_combination (-q) * ht2

/-- The positive chart of `Conf_s(B)`, `s ⊆ ℤ/4`: `𝔾_m¹` (the cross-ratio) for `s = ℤ/4`, and
`𝔾_m⁰` for `|s| ≤ 3` (then `Conf_s(B)` is a point). -/
def torusFour (s : Finset (Fin 4)) : PositiveTorus :=
  if s = Finset.univ then torusOne else torusZero

theorem torusFour_univ {s : Finset (Fin 4)} (h : s = Finset.univ) : torusFour s = torusOne :=
  if_pos h

theorem torusFour_ne {s : Finset (Fin 4)} (h : s ≠ Finset.univ) : torusFour s = torusZero :=
  if_neg h

theorem hom_eq_of_eq_zero {X Y : PositiveTorus} (h : Y = torusZero) (a b : X ⟶ Y) : a = b := by
  subst h; exact Subsingleton.elim a b

theorem eq_univ_of_injective {s t : Finset (Fin 4)} (hs : s = Finset.univ) (f : s → t)
    (hf : Function.Injective f) : t = Finset.univ := by
  subst hs
  refine Finset.eq_univ_of_card t (le_antisymm (Finset.card_le_univ t) ?_)
  simpa using Fintype.card_le_of_injective f hf

/-- A cyclic self-map of `ℤ/4` is a rotation `a ↦ a + f(0)`. -/
theorem rotation_of_cyclic {s t : Finset (Fin 4)} (hs : s = Finset.univ) (ht : t = Finset.univ)
    (f : s → t) (hf' : ∀ a b c, sbtw a b c → sbtw (f a) (f b) (f c)) (a : s) :
    (f a).1 = a.1 + (f ⟨0, hs ▸ Finset.mem_univ 0⟩).1 := by
  subst hs ht
  have key := fun (i j l : Fin 4) (h : sbtw i j l) =>
    (sbtw_fin_iff _ _ _).1 (hf' ⟨i, Finset.mem_univ i⟩ ⟨j, Finset.mem_univ j⟩
      ⟨l, Finset.mem_univ l⟩ h)
  have h := rotation_fin4 _ _ _ _ (key 0 1 2 (by rw [sbtw_fin_iff]; decide))
    (key 0 1 3 (by rw [sbtw_fin_iff]; decide)) (key 0 2 3 (by rw [sbtw_fin_iff]; decide))
    (key 1 2 3 (by rw [sbtw_fin_iff]; decide))
  obtain ⟨a, ha⟩ := a
  fin_cases a
  · simp
  · exact h.1.trans (add_comm _ _)
  · exact h.2.1.trans (add_comm _ _)
  · exact h.2.2.trans (add_comm _ _)

/-- `Res` on the chart `𝔾_m¹` along a rotation by `m`: `X ↦ X` for `m` even, `X ↦ X⁻¹` for `m`
odd. -/
def rotHom (m : Fin 4) : torusOne ⟶ torusOne :=
  if Even m.val then 𝟙 torusOne else invHom

theorem even_add_fin4 : ∀ a b : Fin 4, (Even (a + b).val ↔ (Even a.val ↔ Even b.val)) := by
  decide

theorem rotHom_add (a b : Fin 4) : rotHom (a + b) = rotHom b ≫ rotHom a := by
  unfold rotHom
  have h := even_add_fin4 a b
  by_cases ha : Even a.val <;> by_cases hb : Even b.val
  · rw [if_pos (h.2 (iff_of_true ha hb)), if_pos ha, if_pos hb, Category.comp_id]
  · rw [if_neg (fun e => hb ((h.1 e).1 ha)), if_pos ha, if_neg hb, Category.comp_id]
  · rw [if_neg (fun e => ha ((h.1 e).2 hb)), if_neg ha, if_pos hb, Category.id_comp]
  · rw [if_pos (h.2 (iff_of_false ha hb)), if_neg ha, if_neg hb, invHom_invHom]

/-- `Res` along a cyclic injection `f : s → t` of subsets of `ℤ/4`. -/
def resFour {s t : Finset (Fin 4)} (f : s → t) (hf : Function.Injective f) :
    torusFour t ⟶ torusFour s :=
  if hs : s = Finset.univ then
    eqToHom (torusFour_univ (eq_univ_of_injective hs f hf)) ≫
      rotHom (f ⟨0, hs ▸ Finset.mem_univ 0⟩).1 ≫ eqToHom (torusFour_univ hs).symm
  else toZero _ ≫ eqToHom (torusFour_ne hs).symm

theorem resFour_id (s : Finset (Fin 4)) :
    resFour (id : s → s) Function.injective_id = 𝟙 (torusFour s) := by
  by_cases hs : s = Finset.univ
  · have h : rotHom ((id (⟨0, hs ▸ Finset.mem_univ 0⟩ : s)).1) = 𝟙 torusOne := by
      simp [rotHom]
    unfold resFour
    rw [dif_pos hs, h]
    simp
  · exact hom_eq_of_eq_zero (torusFour_ne hs) _ _

theorem resFour_comp {s t u : Finset (Fin 4)} (f : s → t) (g : t → u)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hg' : ∀ a b c, sbtw a b c → sbtw (g a) (g b) (g c)) :
    resFour (g ∘ f) (hg.comp hf) = resFour g hg ≫ resFour f hf := by
  by_cases hs : s = Finset.univ
  · have ht := eq_univ_of_injective hs f hf
    have hu := eq_univ_of_injective ht g hg
    unfold resFour
    rw [dif_pos hs, dif_pos ht, dif_pos hs]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [Function.comp_apply, rotation_of_cyclic ht hu g hg', rotHom_add]
    simp only [Category.assoc]
  · exact hom_eq_of_eq_zero (torusFour_ne hs) _ _

/-- The class of `beta r` restricted to `s ⊆ ℤ/4`, a point of `Conf⁺_s(B)`. -/
def confBeta (s : Finset (Fin 4)) (r : PosReal) : positiveMapConfigurations 1 s :=
  ⟨_, beta r.1 ∘ Subtype.val,
    isPositiveMap_comp (isPositiveMap_beta r.2) _ Subtype.val_injective fun _ _ _ h => h, rfl⟩

/-- `Conf⁺_4(B) = ℝ>0` for `SL_2`: `r ↦ [(∞, 0, 1, 1 + r)]` is a bijection. -/
theorem confBeta_bijective : Function.Bijective (confBeta Finset.univ) := by
  refine ⟨fun r r' h => ?_, ?_⟩
  · obtain ⟨g, hg⟩ := (mk_eq_mk_iff _ _).1 (congrArg Subtype.val h)
    exact Subtype.ext (eq_of_smul_beta fun i => congrFun hg ⟨i, Finset.mem_univ i⟩)
  · rintro ⟨_, β, hβ, rfl⟩
    let x : Fin 4 → (Finset.univ : Finset (Fin 4)) := fun i => ⟨i, Finset.mem_univ i⟩
    obtain ⟨u, hu, e⟩ := hβ 4 x (fun i j h => congrArg Subtype.val h)
      (fun i j l hij hjl => (sbtw_fin_iff i j l).2 (Or.inl ⟨hij, hjl⟩))
    obtain ⟨r, hr, g, hg⟩ := exists_smul_beta hu
    obtain ⟨g', hg'⟩ := (mk_eq_mk_iff _ _).1 e
    refine ⟨⟨r, hr⟩, Subtype.ext ((mk_eq_mk_iff _ _).2 ⟨g * g', funext fun a => ?_⟩)⟩
    have h1 := congrFun hg' a.1
    have h2 := congrFun hg a.1
    simp only [Pi.smul_apply, Function.comp_apply] at h1 h2 ⊢
    rw [mul_smul]
    exact (congrArg (g • ·) h1).trans h2

/-- `Conf⁺_s(B)` is a point for `s ⊊ ℤ/4` (at most three flags). -/
theorem subsingleton_conf {s : Finset (Fin 4)} (hs : s ≠ Finset.univ) :
    Subsingleton (positiveMapConfigurations 1 s) := by
  refine ⟨?_⟩
  rintro ⟨_, β, hβ, rfl⟩ ⟨_, β', hβ', rfl⟩
  refine Subtype.ext ?_
  have hk : s.card ≤ 3 := by
    have := Finset.card_lt_card (Finset.ssubset_univ_iff.2 hs)
    simp at this; omega
  let x : Fin s.card → s := fun i => ⟨s.orderEmbOfFin rfl i, s.orderEmbOfFin_mem rfl i⟩
  have hx : Function.Injective x := fun i j h =>
    (s.orderEmbOfFin rfl).injective (congrArg Subtype.val h)
  refine mk_eq_of_isPositiveMap hk x
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨hx, by simp⟩) ?_ hβ hβ'
  intro i j l hij hjl
  exact (sbtw_fin_iff _ _ _).2 (Or.inl ⟨(s.orderEmbOfFin rfl).strictMono hij,
    (s.orderEmbOfFin rfl).strictMono hjl⟩)

/-- `Conf_s(B)(ℝ>0) = Conf⁺_s(B)`: for `s = ℤ/4`, `l ↦ [(∞, 0, 1, 1 + l(X))]`; for `s ⊊ ℤ/4`
the unique map between points. -/
def realPointsFour (s : Finset (Fin 4)) :
    (torusFour s).Point PosReal ≃ positiveMapConfigurations 1 s :=
  if hs : s = Finset.univ then
    (Equiv.cast (congrArg (fun H => H.Point PosReal) (torusFour_univ hs))).trans
      (pointOneEquiv.trans (Equiv.ofBijective (confBeta s) (by subst hs; exact confBeta_bijective)))
  else
    haveI := subsingleton_conf hs
    haveI : Subsingleton ((torusFour s).Point PosReal) := by
      rw [torusFour_ne hs]; infer_instance
    equivOfSubsingletonOfSubsingleton (fun _ => confBeta s ⟨1, one_pos⟩)
      fun _ => cast (congrArg (fun H => H.Point PosReal) (torusFour_ne hs)).symm pointZero

theorem map_eqToHom {H H' : PositiveTorus} (h : H = H') (y : H.Point PosReal) :
    (PositiveTorus.pointsFunctor PosReal).map (eqToHom h) y =
      cast (congrArg (fun K => K.Point PosReal) h) y := by
  subst h; rfl

theorem cast_cast_eq {α β : Type} (h₁ : α = β) (h₂ : β = α) (z : α) :
    cast h₂ (cast h₁ z) = z := by
  subst h₁; rfl

theorem map_eqToHom_comp {A D : PositiveTorus} (h₁ : A = torusOne) (b : torusOne ⟶ torusOne)
    (h₂ : torusOne = D) (z : A.Point PosReal) :
    (PositiveTorus.pointsFunctor PosReal).map (eqToHom h₁ ≫ b ≫ eqToHom h₂) z =
      cast (congrArg (fun K => K.Point PosReal) h₂)
        ((PositiveTorus.pointsFunctor PosReal).map b
          (cast (congrArg (fun K => K.Point PosReal) h₁) z)) := by
  subst h₁ h₂
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

theorem pointOneEquiv_rotHom (m : Fin 4) (y : torusOne.Point PosReal) :
    ((pointOneEquiv ((PositiveTorus.pointsFunctor PosReal).map (rotHom m) y) : PosReal) : ℝ) =
      if Even m.val then ((pointOneEquiv y : PosReal) : ℝ)
      else ((pointOneEquiv y : PosReal) : ℝ)⁻¹ := by
  unfold rotHom
  split_ifs
  · rfl
  · exact invHom_X y

theorem realPointsFour_res {s t : Finset (Fin 4)} (f : s → t) (hf : Function.Injective f)
    (hf' : ∀ a b c, sbtw a b c → sbtw (f a) (f b) (f c)) (x : (torusFour t).Point PosReal) :
    (realPointsFour s ((PositiveTorus.pointsFunctor _).map (resFour f hf) x)).1 =
      configurationSpace.comap f (realPointsFour t x).1 := by
  by_cases hs : s = Finset.univ
  · have ht := eq_univ_of_injective hs f hf
    subst hs ht
    have hrot := rotation_of_cyclic rfl rfl f hf'
    set m := (f ⟨0, Finset.mem_univ 0⟩).1
    unfold realPointsFour resFour
    simp only [↓reduceDIte]
    rw [map_eqToHom_comp]
    simp only [Equiv.trans_apply, Equiv.cast_apply, Equiv.ofBijective_apply]
    set y := cast (congrArg (fun H => H.Point PosReal) (torusFour_univ rfl)) x
    have hm := pointOneEquiv_rotHom m y
    set r := pointOneEquiv y
    set r' := pointOneEquiv ((PositiveTorus.pointsFunctor PosReal).map (rotHom m) y)
    obtain ⟨g, hg⟩ := beta_rotate m.val r.2
    refine (mk_eq_mk_iff _ _).2 ⟨g, funext fun a => ?_⟩
    simp only [Pi.smul_apply, Function.comp_apply]
    rw [hrot a, ← Fin.cast_val_eq_self m, hg]
    congr 1
    rw [← hm]
    exact congrArg (fun w => ((pointOneEquiv w : PosReal) : ℝ)) (cast_cast_eq _ _ _).symm
  · have := subsingleton_conf hs
    have hmem : configurationSpace.comap f (realPointsFour t x).1 ∈
        positiveMapConfigurations 1 s := by
      obtain ⟨β, hβ, e⟩ := (realPointsFour t x).2
      rw [← e]
      exact ⟨β ∘ f, isPositiveMap_comp hβ f hf hf', rfl⟩
    exact congrArg Subtype.val (Subsingleton.elim (realPointsFour s _) ⟨_, hmem⟩)

/-- The configuration functor of `SL_2` on the cyclic set `ℤ/4 = Fin 4` (FG §6.8, eq. (6.18)):
`Conf_{ℤ/4}(B)` has the positive chart `𝔾_m¹` whose coordinate `X` is the cross-ratio `r` of
`(∞, 0, 1, 1 + r)`; `Conf_s(B)` for `s ⊊ ℤ/4` is a point with chart `𝔾_m⁰`; `Res` along a rotation
by `m` is `X ↦ X^{(-1)^m}`, `Res` to a proper subset is the map to the point; and
`Conf_s(B)(ℝ>0) = Conf⁺_s(B)`: every positive configuration of four flags of `SL_2(ℝ)` is the
class of `(∞, 0, 1, 1 + r)` for exactly one `r > 0`. -/
def fourPointConfigurationFunctor : FlagConfigurationFunctor 1 (Fin 4) where
  torus := torusFour
  res f hf _ := resFour f hf
  res_id s := resFour_id s
  res_comp f g hf _ hg hg' := resFour_comp f g hf hg hg'
  realPoints := realPointsFour
  realPoints_res f hf hf' x := realPointsFour_res f hf hf' x

end FourPoint

end QT.Witnesses.Skein.Teichmuller.FockGoncharov.PositiveConfiguration
