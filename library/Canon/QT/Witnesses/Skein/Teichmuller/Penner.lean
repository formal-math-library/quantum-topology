import Canon.Skein.Teichmuller.Penner
import Canon.Skein.Teichmuller.Penner.Sanity


noncomputable section

open Hyperboloid Hyperboloid.FuchsianAction SkeinTeichmullerPennerSanity
open scoped Matrix MatrixGroups

namespace QT.Witnesses.Skein.Teichmuller.Penner


def level2 : Subgroup SL(2, ℤ) where
  carrier := {M | ∃ i j k l : ℤ, M 0 0 = 4 * i + 1 ∧ M 1 1 = 4 * j + 1 ∧ M 0 1 = 2 * k ∧
    M 1 0 = 2 * l}
  one_mem' := ⟨0, 0, 0, 0, by simp⟩
  mul_mem' := by
    rintro M N ⟨i, j, k, l, h00, h11, h01, h10⟩ ⟨i', j', k', l', h00', h11', h01', h10'⟩
    simp only [Set.mem_setOf_eq, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
      Fin.sum_univ_two, h00, h11, h01, h10, h00', h11', h01', h10']
    exact ⟨4 * i * i' + i + i' + k * l', 4 * j * j' + j + j' + l * k',
      4 * i * k' + k' + k * (4 * j' + 1), l * (4 * i' + 1) + (4 * j + 1) * l',
      by ring, by ring, by ring, by ring⟩
  inv_mem' := by
    rintro M ⟨i, j, k, l, h00, h11, h01, h10⟩
    simp only [Set.mem_setOf_eq, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_fin_const,
      h00, h11, h01, h10]
    exact ⟨j, i, -k, -l, by ring, by ring, by ring, by ring⟩

theorem level2_entries (g : level2) : ∃ i j k l : ℤ, (g : SL(2, ℤ)) 0 0 = 4 * i + 1 ∧
    (g : SL(2, ℤ)) 1 1 = 4 * j + 1 ∧ (g : SL(2, ℤ)) 0 1 = 2 * k ∧ (g : SL(2, ℤ)) 1 0 = 2 * l :=
  g.2

theorem level2_det (g : level2) :
    (g : SL(2, ℤ)) 0 0 * (g : SL(2, ℤ)) 1 1 - (g : SL(2, ℤ)) 0 1 * (g : SL(2, ℤ)) 1 0 = 1 := by
  have := (g : SL(2, ℤ)).2
  rwa [Matrix.det_fin_two] at this

theorem level2_ext {g h : level2} (H : ∀ i j, (g : SL(2, ℤ)) i j = (h : SL(2, ℤ)) i j) :
    g = h :=
  Subtype.ext (Matrix.SpecialLinearGroup.ext _ _ H)

theorem level2_eq_one {g : level2} (hb : (g : SL(2, ℤ)) 0 1 = 0) (hc : (g : SL(2, ℤ)) 1 0 = 0) :
    g = 1 := by
  obtain ⟨i, j, -, -, h00, h11, -, -⟩ := level2_entries g
  have hd := level2_det g
  rw [hb, hc, mul_zero, sub_zero] at hd
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' hd with ⟨ha, hd'⟩ | ⟨ha, -⟩
  · refine level2_ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [ha, hd', hb, hc]
  · omega

theorem one_le_sq_of_odd {a : ℤ} (k : ℤ) (h : a = 2 * k + 1) : (1 : ℝ) ≤ (a : ℝ) ^ 2 := by
  have : (1 : ℤ) ≤ a ^ 2 := by
    rcases le_or_gt k (-1) with hk | hk
    · nlinarith
    · nlinarith
  exact_mod_cast this


def symSqMatrix (M : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let a : ℝ := M 0 0; let b : ℝ := M 0 1; let c : ℝ := M 1 0; let d : ℝ := M 1 1
  !![(a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) / 2, (a ^ 2 - b ^ 2 + c ^ 2 - d ^ 2) / 2, a * b + c * d;
    (a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2) / 2, (a ^ 2 - b ^ 2 - c ^ 2 + d ^ 2) / 2, a * b - c * d;
    a * c + b * d, a * c - b * d, a * d + b * c]

theorem symSqMatrix_mul (M N : Matrix (Fin 2) (Fin 2) ℤ) :
    symSqMatrix (M * N) = symSqMatrix M * symSqMatrix N := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [symSqMatrix, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three] <;> ring

theorem symSqMatrix_one : symSqMatrix 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [symSqMatrix] <;> norm_num

theorem det_symSqMatrix (M : SL(2, ℤ)) : (symSqMatrix M).det = 1 := by
  have h := M.2
  rw [Matrix.det_fin_two] at h
  have h' : ((M 0 0 : ℝ) * M 1 1 - M 0 1 * M 1 0) = 1 := by exact_mod_cast h
  simp only [symSqMatrix, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_fin_const]
  set e := (M 0 0 : ℝ) * M 1 1 - M 0 1 * M 1 0
  linear_combination (e ^ 2 + e + 1) * h'

def symSqHom : level2 →* Matrix.SpecialLinearGroup (Fin 3) ℝ where
  toFun g := ⟨symSqMatrix (g : SL(2, ℤ)), det_symSqMatrix _⟩
  map_one' := Subtype.ext (by simpa using symSqMatrix_one)
  map_mul' g h := Subtype.ext (by
    change symSqMatrix ((g : SL(2, ℤ)) * (h : SL(2, ℤ)) : SL(2, ℤ)) = _
    rw [Matrix.SpecialLinearGroup.coe_mul, symSqMatrix_mul]; rfl)

theorem symSq_apply (g : level2) (ξ : Fin 3 → ℝ) :
    (Matrix.SpecialLinearGroup.toLin'.comp symSqHom) g ξ =
      let a : ℝ := (g : SL(2, ℤ)) 0 0; let b : ℝ := (g : SL(2, ℤ)) 0 1
      let c : ℝ := (g : SL(2, ℤ)) 1 0; let d : ℝ := (g : SL(2, ℤ)) 1 1
      ![(a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) / 2 * ξ 0 + (a ^ 2 - b ^ 2 + c ^ 2 - d ^ 2) / 2 * ξ 1 +
          (a * b + c * d) * ξ 2,
        (a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2) / 2 * ξ 0 + (a ^ 2 - b ^ 2 - c ^ 2 + d ^ 2) / 2 * ξ 1 +
          (a * b - c * d) * ξ 2,
        (a * c + b * d) * ξ 0 + (a * c - b * d) * ξ 1 + (a * d + b * c) * ξ 2] := by
  rw [MonoidHom.comp_apply, Matrix.SpecialLinearGroup.toLin'_apply, Matrix.toLin'_apply]
  change symSqMatrix (g : SL(2, ℤ)) *ᵥ ξ = _
  ext i
  fin_cases i <;> simp [symSqMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

def sv (a b c d : ℝ) (ξ : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![(a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) / 2 * ξ 0 + (a ^ 2 - b ^ 2 + c ^ 2 - d ^ 2) / 2 * ξ 1 +
      (a * b + c * d) * ξ 2,
    (a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2) / 2 * ξ 0 + (a ^ 2 - b ^ 2 - c ^ 2 + d ^ 2) / 2 * ξ 1 +
      (a * b - c * d) * ξ 2,
    (a * c + b * d) * ξ 0 + (a * c - b * d) * ξ 1 + (a * d + b * c) * ξ 2]

@[simp] theorem sv_zero (a b c d : ℝ) (ξ : Fin 3 → ℝ) : sv a b c d ξ 0 =
    (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) / 2 * ξ 0 + (a ^ 2 - b ^ 2 + c ^ 2 - d ^ 2) / 2 * ξ 1 +
      (a * b + c * d) * ξ 2 := rfl

@[simp] theorem sv_one (a b c d : ℝ) (ξ : Fin 3 → ℝ) : sv a b c d ξ 1 =
    (a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2) / 2 * ξ 0 + (a ^ 2 - b ^ 2 - c ^ 2 + d ^ 2) / 2 * ξ 1 +
      (a * b - c * d) * ξ 2 := rfl

@[simp] theorem sv_two (a b c d : ℝ) (ξ : Fin 3 → ℝ) : sv a b c d ξ 2 =
    (a * c + b * d) * ξ 0 + (a * c - b * d) * ξ 1 + (a * d + b * c) * ξ 2 := rfl

abbrev ent (g : level2) (i j : Fin 2) : ℝ := ((g : SL(2, ℤ)) i j : ℝ)

theorem ent_det (g : level2) : ent g 0 0 * ent g 1 1 - ent g 0 1 * ent g 1 0 = 1 := by
  exact_mod_cast level2_det g

theorem symSq_apply' (g : level2) (ξ : Fin 3 → ℝ) :
    (Matrix.SpecialLinearGroup.toLin'.comp symSqHom) g ξ =
      sv (ent g 0 0) (ent g 0 1) (ent g 1 0) (ent g 1 1) ξ := by
  rw [symSq_apply]; rfl

theorem lt_of_mem {ξ : Fin 3 → ℝ} (hξ : ξ ∈ SpaceForm.quadricSheet (-1 : SignType) 2) :
    ξ 1 < ξ 0 ∧ -ξ 0 < ξ 1 := by
  have h1 := sub_pos_of_mem hξ
  rw [mem_quadricSheet_iff, mostlyMinusPairing_apply] at hξ
  refine ⟨by linarith, ?_⟩
  nlinarith [sq_nonneg (ξ 2)]

theorem pairing_sv (g : level2) (x y : Fin 3 → ℝ) :
    mostlyMinusPairing (sv (ent g 0 0) (ent g 0 1) (ent g 1 0) (ent g 1 1) x)
      (sv (ent g 0 0) (ent g 0 1) (ent g 1 0) (ent g 1 1) y) = mostlyMinusPairing x y := by
  have h := ent_det g
  simp only [mostlyMinusPairing_apply, sv_zero, sv_one, sv_two]
  set e := ent g 0 0 * ent g 1 1 - ent g 0 1 * ent g 1 0
  linear_combination (e + 1) * (x 0 * y 0 - x 1 * y 1 - x 2 * y 2) * h

theorem sv_mem (g : level2) {ξ : Fin 3 → ℝ} (hξ : ξ ∈ SpaceForm.quadricSheet (-1 : SignType) 2) :
    sv (ent g 0 0) (ent g 0 1) (ent g 1 0) (ent g 1 1) ξ ∈
      SpaceForm.quadricSheet (-1 : SignType) 2 := by
  have hp := lt_of_mem hξ
  have hdet := ent_det g
  rw [mem_quadricSheet_iff] at hξ ⊢
  refine ⟨by rw [pairing_sv]; exact hξ.1, ?_⟩
  have h1 := hξ.1
  rw [mostlyMinusPairing_apply] at h1
  simp only [sv_zero]
  set a := ent g 0 0; set b := ent g 0 1; set c := ent g 1 0; set d := ent g 1 1
  set p := ξ 0 + ξ 1; set r := ξ 2
  have hbd : 0 < b ^ 2 + d ^ 2 := by
    by_contra hle
    have hb : b = 0 := by nlinarith [sq_nonneg b, sq_nonneg d]
    have hd : d = 0 := by nlinarith [sq_nonneg b, sq_nonneg d]
    rw [hb, hd] at hdet; linarith
  have key : p * (2 * ((a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) / 2 * ξ 0 +
      (a ^ 2 - b ^ 2 + c ^ 2 - d ^ 2) / 2 * ξ 1 + (a * b + c * d) * ξ 2)) =
      (p * a + r * b) ^ 2 + (p * c + r * d) ^ 2 + (b ^ 2 + d ^ 2) := by
    simp only [p, r]; linear_combination (b ^ 2 + d ^ 2) * h1
  have hp0 : 0 < p := by simp only [p]; linarith
  by_contra hle; push_neg at hle
  nlinarith [sq_nonneg (p * a + r * b), sq_nonneg (p * c + r * d)]

theorem row_bounds (a b p q r P : ℝ) (hpq : p * q - r ^ 2 = 1)
    (hP : P = a ^ 2 * p + 2 * a * b * r + b ^ 2 * q) : a ^ 2 ≤ q * P ∧ b ^ 2 ≤ p * P := by
  have e1 : q * P - a ^ 2 = (r * a + q * b) ^ 2 := by rw [hP]; linear_combination a ^ 2 * hpq
  have e2 : p * P - b ^ 2 = (p * a + r * b) ^ 2 := by rw [hP]; linear_combination b ^ 2 * hpq
  exact ⟨by nlinarith [sq_nonneg (r * a + q * b)], by nlinarith [sq_nonneg (p * a + r * b)]⟩

theorem mul_le_sq {x y M : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hx' : x ≤ 2 * M) (hy' : y ≤ 2 * M) :
    x * y ≤ (2 * M) ^ 2 := by
  rw [sq]; exact mul_le_mul hx' hy' hy (hx.trans hx')

theorem abs_ent_le (g : level2) {ξ : Fin 3 → ℝ} (hξ : ξ ∈ SpaceForm.quadricSheet (-1 : SignType) 2)
    {M : ℝ} (h1 : ξ 0 ≤ M) (h2 : sv (ent g 0 0) (ent g 0 1) (ent g 1 0) (ent g 1 1) ξ 0 ≤ M)
    (i j : Fin 2) : |ent g i j| ≤ 2 * M := by
  have hη := sv_mem g hξ
  have hp := lt_of_mem hξ
  have hq := lt_of_mem hη
  have hξ' := hξ
  rw [mem_quadricSheet_iff, mostlyMinusPairing_apply] at hξ'
  have hpq : (ξ 0 + ξ 1) * (ξ 0 - ξ 1) - ξ 2 ^ 2 = 1 := by linear_combination hξ'.1
  have hP : sv (ent g 0 0) (ent g 0 1) (ent g 1 0) (ent g 1 1) ξ 0 +
      sv (ent g 0 0) (ent g 0 1) (ent g 1 0) (ent g 1 1) ξ 1 = ent g 0 0 ^ 2 * (ξ 0 + ξ 1) +
      2 * ent g 0 0 * ent g 0 1 * ξ 2 + ent g 0 1 ^ 2 * (ξ 0 - ξ 1) := by
    simp only [sv_zero, sv_one]; ring
  have hQ : sv (ent g 0 0) (ent g 0 1) (ent g 1 0) (ent g 1 1) ξ 0 -
      sv (ent g 0 0) (ent g 0 1) (ent g 1 0) (ent g 1 1) ξ 1 = ent g 1 0 ^ 2 * (ξ 0 + ξ 1) +
      2 * ent g 1 0 * ent g 1 1 * ξ 2 + ent g 1 1 ^ 2 * (ξ 0 - ξ 1) := by
    simp only [sv_zero, sv_one]; ring
  generalize sv (ent g 0 0) (ent g 0 1) (ent g 1 0) (ent g 1 1) ξ = η at hη hq h2 hP hQ
  obtain ⟨ha, hb⟩ := row_bounds _ _ _ _ _ _ hpq hP
  obtain ⟨hc, hd⟩ := row_bounds _ _ _ _ _ _ hpq hQ
  have hM : 0 ≤ 2 * M := by linarith [hp.1, hp.2]
  have b1 := mul_le_sq (x := ξ 0 - ξ 1) (y := η 0 + η 1) (M := M) (by linarith [hp.1])
    (by linarith [hq.2]) (by linarith [hp.2]) (by linarith [hq.1])
  have b2 := mul_le_sq (x := ξ 0 + ξ 1) (y := η 0 + η 1) (M := M) (by linarith [hp.2])
    (by linarith [hq.2]) (by linarith [hp.1]) (by linarith [hq.1])
  have b3 := mul_le_sq (x := ξ 0 - ξ 1) (y := η 0 - η 1) (M := M) (by linarith [hp.1])
    (by linarith [hq.1]) (by linarith [hp.2]) (by linarith [hq.2])
  have b4 := mul_le_sq (x := ξ 0 + ξ 1) (y := η 0 - η 1) (M := M) (by linarith [hp.2])
    (by linarith [hq.1]) (by linarith [hp.1]) (by linarith [hq.2])
  fin_cases i <;> fin_cases j
  · exact abs_le_of_sq_le_sq (ha.trans b1) hM
  · exact abs_le_of_sq_le_sq (hb.trans b2) hM
  · exact abs_le_of_sq_le_sq (hc.trans b3) hM
  · exact abs_le_of_sq_le_sq (hd.trans b4) hM

theorem finite_of_bound (N : ℝ) : {g : level2 | ∀ i j, |ent g i j| ≤ N}.Finite := by
  have hfin : (Set.pi Set.univ fun _ : Fin 2 => Set.pi Set.univ fun _ : Fin 2 =>
      Set.Icc (-⌈N⌉) ⌈N⌉ : Set (Fin 2 → Fin 2 → ℤ)).Finite :=
    Set.Finite.pi fun _ => Set.Finite.pi fun _ => Set.finite_Icc _ _
  refine (hfin.preimage (f := fun g : level2 =>
    ((g : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) ?_).subset ?_
  · intro g _ h _ e; exact Subtype.ext (Subtype.ext e)
  · intro g hg
    refine Set.mem_univ_pi.mpr fun i => Set.mem_univ_pi.mpr fun j => ?_
    have h : -N ≤ ((g : SL(2, ℤ)) i j : ℝ) ∧ ((g : SL(2, ℤ)) i j : ℝ) ≤ N := abs_le.mp (hg i j)
    have hN := Int.le_ceil N
    have h1 : (-(⌈N⌉ : ℝ)) ≤ ((g : SL(2, ℤ)) i j : ℝ) := by linarith [h.1]
    have h2 : ((g : SL(2, ℤ)) i j : ℝ) ≤ (⌈N⌉ : ℝ) := by linarith [h.2]
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

theorem fix_core (a b c d x0 x1 x2 : ℝ) (hdet : a * d - b * c = 1)
    (hx : x0 * x0 - x1 * x1 - x2 * x2 = 1) (hp0 : 0 < x0 + x1)
    (E0 : (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) / 2 * x0 + (a ^ 2 - b ^ 2 + c ^ 2 - d ^ 2) / 2 * x1 +
      (a * b + c * d) * x2 = x0)
    (E1 : (a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2) / 2 * x0 + (a ^ 2 - b ^ 2 - c ^ 2 + d ^ 2) / 2 * x1 +
      (a * b - c * d) * x2 = x1)
    (E2 : (a * c + b * d) * x0 + (a * c - b * d) * x1 + (a * d + b * c) * x2 = x2) :
    (a + d) ^ 2 ≤ 4 ∧ ((a + d) ^ 2 = 4 → b = 0 ∧ c = 0) := by
  set p := x0 + x1; set q := x0 - x1; set r := x2
  have hpq : p * q - r ^ 2 = 1 := by simp only [p, q, r]; linear_combination hx
  have F2 : p * c + q * b = 0 := by
    simp only [p, q, r]
    linear_combination (-c) * E0 + (-c) * E1 + a * E2 - (a * x2 + b * (x0 - x1)) * hdet
  have F1 : p * (a - d) + 2 * b * r = 0 := by
    simp only [p, r]
    linear_combination d * E0 + d * E1 - b * E2 - (a * (x0 + x1) + b * x2) * hdet
  have key : p ^ 2 * (a + d) ^ 2 - 4 * p ^ 2 + 4 * b ^ 2 = 0 := by
    linear_combination (p * (a - d) - 2 * b * r) * F1 + 4 * p ^ 2 * hdet + 4 * p * b * F2 -
      4 * b ^ 2 * hpq
  refine ⟨?_, fun h4 => ?_⟩
  · by_contra hlt
    push Not at hlt
    nlinarith [sq_nonneg b, mul_pos hp0 hp0]
  · have hb0 : b = 0 := by rw [h4] at key; nlinarith [sq_nonneg b]
    refine ⟨hb0, ?_⟩
    rw [hb0, mul_zero, add_zero] at F2
    exact (mul_eq_zero.mp F2).resolve_left hp0.ne'

def sphereAction : FuchsianAction level2 where
  toHom := Matrix.SpecialLinearGroup.toLin'.comp symSqHom
  det_eq_one g := by
    rw [MonoidHom.comp_apply, Matrix.SpecialLinearGroup.toLin'_to_linearMap, LinearMap.det_toLin']
    exact (symSqHom g).2
  pairing_apply g x y := by rw [symSq_apply', symSq_apply']; exact pairing_sv g x y
  apply_mem g ξ hξ := by rw [symSq_apply']; exact sv_mem g hξ
  eq_one_of_apply_eq g ξ hξ h := by
    rw [symSq_apply'] at h
    have hp := lt_of_mem hξ
    rw [mem_quadricSheet_iff, mostlyMinusPairing_apply] at hξ
    have E0 := congrFun h 0
    have E1 := congrFun h 1
    have E2 := congrFun h 2
    simp only [sv_zero, sv_one, sv_two] at E0 E1 E2
    obtain ⟨ht, heq⟩ := fix_core _ _ _ _ _ _ _ (ent_det g) hξ.1 (by linarith) E0 E1 E2
    obtain ⟨i, j, k, l, h00, h11, h01, h10⟩ := level2_entries g
    have htz : ((g : SL(2, ℤ)) 0 0 + (g : SL(2, ℤ)) 1 1) ^ 2 ≤ 4 := by
      have : (((g : SL(2, ℤ)) 0 0 + (g : SL(2, ℤ)) 1 1 : ℤ) : ℝ) ^ 2 ≤ 4 := by
        push_cast; exact ht
      exact_mod_cast this
    rw [h00, h11] at htz
    have hs1 : -1 ≤ i + j := by nlinarith
    have hs2 : i + j ≤ 0 := by nlinarith
    have htz' : ((g : SL(2, ℤ)) 0 0 + (g : SL(2, ℤ)) 1 1) ^ 2 = 4 := by
      rw [h00, h11]
      rcases (by omega : i + j = -1 ∨ i + j = 0) with hs | hs
      · rw [show 4 * i + 1 + (4 * j + 1) = -2 by omega]; norm_num
      · rw [show 4 * i + 1 + (4 * j + 1) = 2 by omega]; norm_num
    have ht4 : (ent g 0 0 + ent g 1 1) ^ 2 = 4 := by
      have : (((g : SL(2, ℤ)) 0 0 + (g : SL(2, ℤ)) 1 1 : ℤ) : ℝ) ^ 2 = 4 := by
        exact_mod_cast htz'
      push_cast at this; exact this
    obtain ⟨hb0, hc0⟩ := heq ht4
    exact level2_eq_one (Int.cast_eq_zero.mp hb0) (Int.cast_eq_zero.mp hc0)
  finite_setOf K hK hc := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · simp
    obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn (f := fun ξ : Fin 3 → ℝ => ξ 0)
      (by fun_prop)
    refine (finite_of_bound (2 * C)).subset ?_
    rintro g ⟨_, ⟨ξ, hξK, rfl⟩, hK'⟩
    have h1 := hC ξ hξK
    have h2 := hC _ hK'
    simp only [Real.norm_eq_abs] at h1 h2
    rw [symSq_apply'] at h2
    exact abs_ent_le g (hK hξK) (abs_le.mp h1).2 (abs_le.mp h2).2

theorem sphereAction_apply (g : level2) (ξ : Fin 3 → ℝ) :
    sphereAction.toHom g ξ = sv (ent g 0 0) (ent g 0 1) (ent g 1 0) (ent g 1 1) ξ :=
  symSq_apply' g ξ


def thetaGraph : TrivalentRibbonGraph where
  Vertex := Fin 2
  pair p := (p.1 + 1, -p.2)
  pair_involutive p := by
    rcases p with ⟨v, i⟩; fin_cases v <;> fin_cases i <;> rfl

def corner : Fin 2 → Fin 3 → Fin 3 → ℝ :=
  ![![![1, 1, 0], ![1, -1, 0], ![2, 0, 2]], ![![1, -1, 0], ![1, 1, 0], ![2, 0, -2]]]

def mk (i j k l : ℤ) (h : (4 * i + 1) * (4 * j + 1) - 2 * k * (2 * l) = 1) : level2 :=
  ⟨⟨!![4 * i + 1, 2 * k; 2 * l, 4 * j + 1], by rw [Matrix.det_fin_two_of]; exact h⟩,
    ⟨i, j, k, l, rfl, rfl, rfl, rfl⟩⟩

theorem apply_mk (i j k l : ℤ) (h) (ξ : Fin 3 → ℝ) : sphereAction.toHom (mk i j k l h) ξ =
    sv ((4 * i + 1 : ℤ) : ℝ) ((2 * k : ℤ) : ℝ) ((2 * l : ℤ) : ℝ) ((4 * j + 1 : ℤ) : ℝ) ξ :=
  sphereAction_apply _ _

theorem mk_ne_one_of_k {i j k l : ℤ} {h} (hk : k ≠ 0) : mk i j k l h ≠ 1 := by
  intro e
  have h1 : ((mk i j k l h : level2) : SL(2, ℤ)) 0 1 = 2 * k := rfl
  rw [e] at h1
  simp at h1
  omega

theorem mk_ne_one_of_l {i j k l : ℤ} {h} (hl : l ≠ 0) : mk i j k l h ≠ 1 := by
  intro e
  have h1 : ((mk i j k l h : level2) : SL(2, ℤ)) 1 0 = 2 * l := rfl
  rw [e] at h1
  simp at h1
  omega

def uP : level2 := mk 0 0 1 0 (by norm_num)
def uM : level2 := mk 0 0 (-1) 0 (by norm_num)
def lP : level2 := mk 0 0 0 1 (by norm_num)
def lM : level2 := mk 0 0 0 (-1) (by norm_num)
def wA : level2 := mk 0 (-1) (-1) 1 (by norm_num)
def wB : level2 := mk 0 (-1) 1 (-1) (by norm_num)

theorem corner_mem (v : Fin 2) (k : Fin 3) : corner v k ∈ sphereAction.cuspVectors := by
  fin_cases v <;> fin_cases k
  · refine ⟨⟨by simp [corner], by simp [corner]⟩, uP, mk_ne_one_of_k (by norm_num), ?_⟩
    ext m; fin_cases m <;> simp [corner, uP, apply_mk] <;> norm_num
  · refine ⟨⟨by simp [corner], by simp [corner]⟩, lP, mk_ne_one_of_l (by norm_num), ?_⟩
    ext m; fin_cases m <;> simp [corner, lP, apply_mk] <;> norm_num
  · refine ⟨⟨by simp [corner], by simp [corner]⟩, wA, mk_ne_one_of_k (by norm_num), ?_⟩
    ext m; fin_cases m <;> simp [corner, wA, apply_mk] <;> norm_num
  · refine ⟨⟨by simp [corner], by simp [corner]⟩, lP, mk_ne_one_of_l (by norm_num), ?_⟩
    ext m; fin_cases m <;> simp [corner, lP, apply_mk] <;> norm_num
  · refine ⟨⟨by simp [corner], by simp [corner]⟩, uP, mk_ne_one_of_k (by norm_num), ?_⟩
    ext m; fin_cases m <;> simp [corner, uP, apply_mk] <;> norm_num
  · refine ⟨⟨by simp [corner], by simp [corner]⟩, wB, mk_ne_one_of_k (by norm_num), ?_⟩
    ext m; fin_cases m <;> simp [corner, wB, apply_mk] <;> norm_num

theorem exists_reduced {ξ : Fin 3 → ℝ} (hξ : ξ ∈ SpaceForm.quadricSheet (-1 : SignType) 2) :
    ∃ g : level2, |sphereAction.toHom g ξ 2| ≤
        sphereAction.toHom g ξ 0 - sphereAction.toHom g ξ 1 ∧
      |sphereAction.toHom g ξ 2| ≤ sphereAction.toHom g ξ 0 + sphereAction.toHom g ξ 1 := by
  set S := {g : level2 | sphereAction.toHom g ξ 0 ≤ ξ 0}
  have hS : S.Finite := (finite_of_bound (2 * ξ 0)).subset fun g hg =>
    abs_ent_le g hξ le_rfl (by rw [← sphereAction_apply]; exact hg)
  have h1S : (1 : level2) ∈ S := by
    show sphereAction.toHom 1 ξ 0 ≤ ξ 0
    rw [map_one]; exact le_rfl
  obtain ⟨g, hgS, hmin⟩ := Set.exists_min_image S (fun g => sphereAction.toHom g ξ 0) hS ⟨1, h1S⟩
  have key : ∀ h : level2,
      sphereAction.toHom g ξ 0 ≤ sphereAction.toHom h (sphereAction.toHom g ξ) 0 := by
    intro h
    have e : sphereAction.toHom (h * g) ξ = sphereAction.toHom h (sphereAction.toHom g ξ) := by
      rw [map_mul]; rfl
    rw [← e]
    by_cases hh : h * g ∈ S
    · exact hmin _ hh
    · have hh' : ξ 0 < sphereAction.toHom (h * g) ξ 0 := not_le.mp hh
      exact (lt_of_le_of_lt hgS hh').le
  refine ⟨g, ?_⟩
  have k1 := key uP
  have k2 := key uM
  have k3 := key lP
  have k4 := key lM
  generalize sphereAction.toHom g ξ = η at k1 k2 k3 k4 ⊢
  simp only [uP, uM, lP, lM, apply_mk, sv_zero] at k1 k2 k3 k4
  push_cast at k1 k2 k3 k4
  norm_num at k1 k2 k3 k4
  constructor <;> rw [abs_le] <;> constructor <;> linarith

theorem trace_lt (v : Fin 2) (c : Fin 3 → ℝ) (hc : ∀ k, 0 < c k) (g : level2) (hg : g ≠ 1) :
    (∑ k, c k • corner v k) 0 < sphereAction.toHom g (∑ k, c k • corner v k) 0 := by
  obtain ⟨i, j, k, l, h00, h11, h01, h10⟩ := level2_entries g
  have ha : 1 ≤ ent g 0 0 ^ 2 := one_le_sq_of_odd (2 * i) (by rw [h00]; ring)
  have hd : 1 ≤ ent g 1 1 ^ 2 := one_le_sq_of_odd (2 * j) (by rw [h11]; ring)
  have hab : 1 ≤ (ent g 0 0 + ent g 0 1) ^ 2 := by
    have := one_le_sq_of_odd (a := (g : SL(2, ℤ)) 0 0 + (g : SL(2, ℤ)) 0 1) (2 * i + k)
      (by rw [h00, h01]; ring)
    push_cast at this; exact this
  have hcd : 1 ≤ (ent g 1 0 + ent g 1 1) ^ 2 := by
    have := one_le_sq_of_odd (a := (g : SL(2, ℤ)) 1 0 + (g : SL(2, ℤ)) 1 1) (l + 2 * j)
      (by rw [h10, h11]; ring)
    push_cast at this; exact this
  have hba : 1 ≤ (ent g 0 1 - ent g 0 0) ^ 2 := by
    have := one_le_sq_of_odd (a := (g : SL(2, ℤ)) 0 1 - (g : SL(2, ℤ)) 0 0) (k - 2 * i - 1)
      (by rw [h00, h01]; ring)
    push_cast at this; exact this
  have hdc : 1 ≤ (ent g 1 1 - ent g 1 0) ^ 2 := by
    have := one_le_sq_of_odd (a := (g : SL(2, ℤ)) 1 1 - (g : SL(2, ℤ)) 1 0) (2 * j - l)
      (by rw [h10, h11]; ring)
    push_cast at this; exact this
  have hb2 := sq_nonneg (ent g 0 1)
  have hc2 := sq_nonneg (ent g 1 0)
  rw [sphereAction_apply]
  by_contra hle
  push Not at hle
  apply hg
  have hX : ent g 0 0 ^ 2 - 1 + ent g 1 0 ^ 2 ≤ 0 ∧ ent g 0 1 ^ 2 + ent g 1 1 ^ 2 - 1 ≤ 0 := by
    fin_cases v
    · simp only [corner, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three,
        sv_zero, sv_one, sv_two] at hle
      simp at hle
      constructor
      · by_contra H; push Not at H
        nlinarith [mul_pos (hc 0) H, mul_nonneg (hc 1).le (by linarith :
          0 ≤ ent g 0 1 ^ 2 + ent g 1 1 ^ 2 - 1), mul_nonneg (hc 2).le (by linarith :
          0 ≤ (ent g 0 0 + ent g 0 1) ^ 2 + (ent g 1 0 + ent g 1 1) ^ 2 - 2)]
      · by_contra H; push Not at H
        nlinarith [mul_pos (hc 1) H, mul_nonneg (hc 0).le (by linarith :
          0 ≤ ent g 0 0 ^ 2 - 1 + ent g 1 0 ^ 2), mul_nonneg (hc 2).le (by linarith :
          0 ≤ (ent g 0 0 + ent g 0 1) ^ 2 + (ent g 1 0 + ent g 1 1) ^ 2 - 2)]
    · simp only [corner, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three,
        sv_zero, sv_one, sv_two] at hle
      simp at hle
      constructor
      · by_contra H; push Not at H
        nlinarith [mul_pos (hc 1) H, mul_nonneg (hc 0).le (by linarith :
          0 ≤ ent g 0 1 ^ 2 + ent g 1 1 ^ 2 - 1), mul_nonneg (hc 2).le (by linarith :
          0 ≤ (ent g 0 1 - ent g 0 0) ^ 2 + (ent g 1 1 - ent g 1 0) ^ 2 - 2)]
      · by_contra H; push Not at H
        nlinarith [mul_pos (hc 0) H, mul_nonneg (hc 1).le (by linarith :
          0 ≤ ent g 0 0 ^ 2 - 1 + ent g 1 0 ^ 2), mul_nonneg (hc 2).le (by linarith :
          0 ≤ (ent g 0 1 - ent g 0 0) ^ 2 + (ent g 1 1 - ent g 1 0) ^ 2 - 2)]
  have hb0 : ent g 0 1 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
    (le_antisymm (by linarith [hX.2]) hb2)
  have hc0 : ent g 1 0 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
    (le_antisymm (by linarith [hX.1]) hc2)
  exact level2_eq_one (Int.cast_eq_zero.mp hb0) (Int.cast_eq_zero.mp hc0)

theorem cover_aux (η : Fin 3 → ℝ) (h1 : |η 2| ≤ η 0 - η 1) (h2 : |η 2| ≤ η 0 + η 1) :
    ∃ (v : Fin 2) (c : Fin 3 → ℝ), (∀ k, 0 ≤ c k) ∧ η = ∑ k, c k • corner v k := by
  rcases le_total 0 (η 2) with h | h
  · rw [abs_of_nonneg h] at h1 h2
    refine ⟨0, ![(η 0 + η 1 - η 2) / 2, (η 0 - η 1 - η 2) / 2, η 2 / 2], ?_, ?_⟩
    · intro k; fin_cases k <;> simp <;> linarith
    · ext m; fin_cases m <;> simp [corner, Fin.sum_univ_three] <;> ring
  · rw [abs_of_nonpos h] at h1 h2
    refine ⟨1, ![(η 0 - η 1 + η 2) / 2, (η 0 + η 1 + η 2) / 2, -η 2 / 2], ?_, ?_⟩
    · intro k; fin_cases k <;> simp <;> linarith
    · ext m; fin_cases m <;> simp [corner, Fin.sum_univ_three] <;> ring

theorem fin3_neg_two_add_one : (-2 + 1 : Fin 3) = 2 := rfl

def fareyLift : sphereAction.IdealTriangulationLift thetaGraph where
  corner := corner
  corner_mem := corner_mem
  pairing_pos v k := by
    fin_cases v <;> fin_cases k <;> simp [corner] <;> norm_num
  pair_ne p := by
    rcases p with ⟨v, i⟩
    fin_cases v <;> fin_cases i <;> simp [thetaGraph]
  exists_glue p _ := by
    rcases p with ⟨v, i⟩
    fin_cases v <;> fin_cases i
    · refine ⟨1, 1, 1, one_pos, one_pos, ?_, ?_⟩ <;> rw [map_one] <;>
        ext m <;> fin_cases m <;> simp [thetaGraph, corner]
    · refine ⟨lM, 1, 1, one_pos, one_pos, ?_, ?_⟩ <;>
        ext m <;> fin_cases m <;> simp [thetaGraph, corner, lM, apply_mk] <;> norm_num
    · refine ⟨uM, 1, 1, one_pos, one_pos, ?_, ?_⟩ <;>
        ext m <;> fin_cases m <;>
        simp [thetaGraph, corner, uM, apply_mk, fin3_neg_two_add_one] <;> norm_num
    · refine ⟨1, 1, 1, one_pos, one_pos, ?_, ?_⟩ <;> rw [map_one] <;>
        ext m <;> fin_cases m <;> simp [thetaGraph, corner]
    · refine ⟨uP, 1, 1, one_pos, one_pos, ?_, ?_⟩ <;>
        ext m <;> fin_cases m <;> simp [thetaGraph, corner, uP, apply_mk] <;> norm_num
    · refine ⟨lP, 1, 1, one_pos, one_pos, ?_, ?_⟩ <;>
        ext m <;> fin_cases m <;>
        simp [thetaGraph, corner, lP, apply_mk, fin3_neg_two_add_one] <;> norm_num
  cover ξ hξ := by
    obtain ⟨g, h1, h2⟩ := exists_reduced hξ
    obtain ⟨v, c, hc, e⟩ := cover_aux _ h1 h2
    exact ⟨v, g, c, hc, e⟩
  eq_of_interior v w g c c' hc hc' h := by
    by_cases hg : g = 1
    · subst hg
      have h' : (∑ k, c k • corner v k) = ∑ k, c' k • corner w k := by rw [map_one] at h; exact h
      refine ⟨?_, rfl⟩
      have h2 := congrFun h' 2
      have := hc 2
      have := hc' 2
      fin_cases v <;> fin_cases w <;>
        first | rfl | (exfalso; simp [corner, Fin.sum_univ_three] at h2; linarith)
    · exfalso
      have h1 := trace_lt v c hc g hg
      have h2 := trace_lt w c' hc' g⁻¹ (inv_ne_one.mpr hg)
      have hinv : sphereAction.toHom g⁻¹ (∑ k, c' k • corner w k) = ∑ k, c k • corner v k := by
        rw [← h]
        show (sphereAction.toHom g⁻¹ * sphereAction.toHom g) _ = _
        rw [← map_mul, inv_mul_cancel, map_one]; rfl
      rw [h] at h1
      rw [hinv] at h2
      linarith


def sq (p q : ℝ) : Fin 3 → ℝ := ![p ^ 2 + q ^ 2, p ^ 2 - q ^ 2, 2 * p * q]

theorem sv_sq (a b c d p q : ℝ) : sv a b c d (sq p q) = sq (a * p + b * q) (c * p + d * q) := by
  ext m; fin_cases m <;> simp [sq] <;> ring

theorem exists_primitive (w0 w1 : ℤ) (hw : w0 ≠ 0 ∨ w1 ≠ 0) :
    ∃ u0 u1 k : ℤ, 0 < k ∧ IsCoprime u0 u1 ∧ w0 = k * u0 ∧ w1 = k * u1 := by
  have hg : 0 < Int.gcd w0 w1 := Int.gcd_pos_iff.mpr hw
  exact ⟨w0 / Int.gcd w0 w1, w1 / Int.gcd w0 w1, Int.gcd w0 w1, by exact_mod_cast hg,
    Int.isCoprime_iff_gcd_eq_one.mpr (Int.gcd_div_gcd_div_gcd hg),
    (Int.mul_ediv_cancel' (Int.gcd_dvd_left _ _)).symm,
    (Int.mul_ediv_cancel' (Int.gcd_dvd_right _ _)).symm⟩

theorem one_le_sq_of_ne {z : ℤ} (hz : z ≠ 0) : (1 : ℝ) ≤ (z : ℝ) ^ 2 := by
  have : (1 : ℤ) ≤ z ^ 2 := by nlinarith [Int.one_le_abs hz, sq_abs z]
  exact_mod_cast this

theorem eq_one_of_sq_eq_smul {u0 u1 v0 v1 : ℤ} (hu : IsCoprime u0 u1) (hv : IsCoprime v0 v1)
    {s : ℝ} (h : sq v0 v1 = s • sq u0 u1) : s = 1 := by
  have A := congrFun h 0
  have B := congrFun h 1
  have C := congrFun h 2
  simp only [sq, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at A B C
  obtain ⟨m, n, hmn⟩ := hu
  obtain ⟨m', n', hmn'⟩ := hv
  have hmnR : (m : ℝ) * u0 + n * u1 = 1 := by exact_mod_cast hmn
  have hmnR' : (m' : ℝ) * v0 + n' * v1 = 1 := by exact_mod_cast hmn'
  have hK : (((m * v0 + n * v1 : ℤ)) : ℝ) ^ 2 = s := by
    push_cast
    linear_combination (m ^ 2 / 2 : ℝ) * (A + B) + (n ^ 2 / 2 : ℝ) * (A - B) + (m * n : ℝ) * C +
      s * ((m : ℝ) * u0 + n * u1 + 1) * hmnR
  have hK' : s * (((m' * u0 + n' * u1 : ℤ)) : ℝ) ^ 2 = 1 := by
    push_cast
    linear_combination (-(m' : ℝ) ^ 2 / 2) * (A + B) + (-(n' : ℝ) ^ 2 / 2) * (A - B) -
      (m' * n' : ℝ) * C + ((m' : ℝ) * v0 + n' * v1 + 1) * hmnR'
  have h1 : m * v0 + n * v1 ≠ 0 := by
    intro h0; rw [h0] at hK; push_cast at hK; rw [← hK] at hK'; simp at hK'
  have h2 : m' * u0 + n' * u1 ≠ 0 := by
    intro h0; rw [h0] at hK'; simp at hK'
  have e1 := one_le_sq_of_ne h1
  have e2 := one_le_sq_of_ne h2
  rw [hK] at e1
  nlinarith

theorem cusp_ray {x : Fin 3 → ℝ} (hx : x ∈ sphereAction.cuspVectors) :
    ∃ lam : ℝ, 0 < lam ∧ ∃ w0 w1 : ℤ, (w0 ≠ 0 ∨ w1 ≠ 0) ∧ x = lam • sq w0 w1 := by
  obtain ⟨⟨hnull, hpos⟩, g, hg, hfix⟩ := hx
  rw [sphereAction_apply] at hfix
  have E0 := congrFun hfix 0
  have E1 := congrFun hfix 1
  have E2 := congrFun hfix 2
  simp only [sv_zero, sv_one, sv_two] at E0 E1 E2
  rw [mostlyMinusPairing_apply] at hnull
  have hdet := ent_det g
  obtain ⟨i, j, k, l, h00, h11, h01, h10⟩ := level2_entries g
  have F2 : (x 0 + x 1) * ent g 1 0 + (x 0 - x 1) * ent g 0 1 = 0 := by
    linear_combination (-ent g 1 0) * E0 + (-ent g 1 0) * E1 + ent g 0 0 * E2 -
      (ent g 0 0 * x 2 + ent g 0 1 * (x 0 - x 1)) * hdet
  have F1 : (x 0 + x 1) * (ent g 0 0 - ent g 1 1) + 2 * ent g 0 1 * x 2 = 0 := by
    linear_combination ent g 1 1 * E0 + ent g 1 1 * E1 - ent g 0 1 * E2 -
      (ent g 0 0 * (x 0 + x 1) + ent g 0 1 * x 2) * hdet
  have hpq : (x 0 + x 1) * (x 0 - x 1) = x 2 ^ 2 := by linear_combination hnull
  have hp : 0 ≤ x 0 + x 1 := by
    by_contra hneg; push Not at hneg
    nlinarith [sq_nonneg (x 2)]
  rcases hp.lt_or_eq with hp | hp
  · have hb : ent g 0 1 ≠ 0 := by
      intro hb
      rw [hb, mul_zero, add_zero] at F2
      have hc : ent g 1 0 = 0 := (mul_eq_zero.mp F2).resolve_left hp.ne'
      exact hg (level2_eq_one (Int.cast_eq_zero.mp hb) (Int.cast_eq_zero.mp hc))
    have hβ : ((2 * (j - i) : ℤ) : ℝ) = (ent g 1 1 - ent g 0 0) / 2 := by
      simp only [ent, h00, h11]; push_cast; ring
    set B := ent g 0 1
    set β : ℝ := ((2 * (j - i) : ℤ) : ℝ)
    have hr : B * x 2 = (x 0 + x 1) * β := by rw [hβ]; linear_combination F1 / 2
    have hq0 : (x 0 + x 1) * (B ^ 2 * (x 0 - x 1) - (x 0 + x 1) * β ^ 2) = 0 := by
      linear_combination B ^ 2 * hpq + (B * x 2 + (x 0 + x 1) * β) * hr
    have hq : B ^ 2 * (x 0 - x 1) = (x 0 + x 1) * β ^ 2 := by
      have := (mul_eq_zero.mp hq0).resolve_left hp.ne'; linarith
    have hB2 : 0 < 2 * B ^ 2 := by positivity
    refine ⟨(x 0 + x 1) / (2 * B ^ 2), by positivity, (g : SL(2, ℤ)) 0 1, 2 * (j - i),
      Or.inl (fun h => hb (by simp only [B, ent, h, Int.cast_zero])), ?_⟩
    have e0 : x 0 = (x 0 + x 1) / (2 * B ^ 2) * (B ^ 2 + β ^ 2) := by
      rw [div_mul_eq_mul_div, eq_div_iff hB2.ne']; linear_combination hq
    have e1 : x 1 = (x 0 + x 1) / (2 * B ^ 2) * (B ^ 2 - β ^ 2) := by
      rw [div_mul_eq_mul_div, eq_div_iff hB2.ne']; linear_combination (-1 : ℝ) * hq
    have e2 : x 2 = (x 0 + x 1) / (2 * B ^ 2) * (2 * B * β) := by
      rw [div_mul_eq_mul_div, eq_div_iff hB2.ne']; linear_combination 2 * B * hr
    ext m; fin_cases m
    · exact e0
    · exact e1
    · exact e2
  · have hr : x 2 = 0 := by
      have : x 2 ^ 2 = 0 := by rw [← hpq, ← hp, zero_mul]
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    refine ⟨x 0, hpos, 0, 1, Or.inr one_ne_zero, ?_⟩
    ext m; fin_cases m <;> simp [sq, hr] <;> linarith

theorem sq_mem_cuspVectors {u0 u1 : ℤ} (h : IsCoprime u0 u1) :
    sq u0 u1 ∈ sphereAction.cuspVectors := by
  have hne : u0 ≠ 0 ∨ u1 ≠ 0 := by
    by_contra h'; push Not at h'
    rw [h'.1, h'.2] at h; exact not_isCoprime_zero_zero h
  have hpos : (0 : ℝ) < (u0 : ℝ) ^ 2 + (u1 : ℝ) ^ 2 := by
    rcases hne with h0 | h1
    · have := one_le_sq_of_ne h0; positivity
    · have := one_le_sq_of_ne h1; positivity
  refine ⟨⟨by simp [sq, mostlyMinusPairing_apply]; ring, by simpa [sq] using hpos⟩,
    mk (-(u0 * u1)) (u0 * u1) (2 * u0 ^ 2) (-(2 * u1 ^ 2)) (by ring), ?_, ?_⟩
  · rcases hne with h0 | h1
    · exact mk_ne_one_of_k (by positivity)
    · exact mk_ne_one_of_l (by simpa using h1)
  · rw [apply_mk, sv_sq]
    congr 1 <;> push_cast <;> ring

def sphereDecoration : sphereAction.Decoration where
  vectors := {x | ∃ u0 u1 : ℤ, IsCoprime u0 u1 ∧ x = sq u0 u1}
  subset_cuspVectors := by
    rintro _ ⟨u0, u1, h, rfl⟩; exact sq_mem_cuspVectors h
  existsUnique_smul_mem x hx := by
    obtain ⟨lam, hlam, w0, w1, hw, rfl⟩ := cusp_ray hx
    obtain ⟨u0, u1, k, hk, hcop, rfl, rfl⟩ := exists_primitive w0 w1 hw
    have hkR : (0 : ℝ) < k := by exact_mod_cast hk
    have hsq : sq ((k * u0 : ℤ) : ℝ) ((k * u1 : ℤ) : ℝ) = ((k : ℝ) ^ 2) • sq u0 u1 := by
      ext m; fin_cases m <;> simp [sq] <;> ring
    refine ⟨1 / (lam * k ^ 2), ⟨by positivity, u0, u1, hcop, ?_⟩, ?_⟩
    · rw [hsq, smul_smul, smul_smul]
      rw [show 1 / (lam * (k : ℝ) ^ 2) * lam * (k : ℝ) ^ 2 = 1 by field_simp, one_smul]
    · rintro t ⟨ht, v0, v1, hv, he⟩
      rw [hsq, smul_smul, smul_smul] at he
      have := eq_one_of_sq_eq_smul hcop hv he.symm
      field_simp
      linarith
  apply_mem g := by
    rintro _ ⟨u0, u1, ⟨m, n, hmn⟩, rfl⟩
    refine ⟨(g : SL(2, ℤ)) 0 0 * u0 + (g : SL(2, ℤ)) 0 1 * u1,
      (g : SL(2, ℤ)) 1 0 * u0 + (g : SL(2, ℤ)) 1 1 * u1,
      ⟨m * (g : SL(2, ℤ)) 1 1 - n * (g : SL(2, ℤ)) 1 0,
        n * (g : SL(2, ℤ)) 0 0 - m * (g : SL(2, ℤ)) 0 1, ?_⟩, ?_⟩
    · linear_combination (m * u0 + n * u1) * level2_det g + hmn
    · rw [sphereAction_apply, sv_sq]; push_cast; rfl

end QT.Witnesses.Skein.Teichmuller.Penner
