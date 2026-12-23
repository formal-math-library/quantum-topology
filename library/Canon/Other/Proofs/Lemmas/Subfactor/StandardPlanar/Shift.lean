import Canon.Other.Proofs.Lemmas.Subfactor.ExtremalTower
import Canon.Other.Proofs.Lemmas.Subfactor.TowerReflection

/-!
# The shift by two on the relative commutants of a tower

For `x` in `N′ ∩ M_{j-1}` there is exactly one `y` commuting with `M` such that
`y e₁ ⋯ e_{j+1} = e₁ ⋯ e_{j+1} x`, namely the average over a basis of the cut-down element. The
map `x ↦ y` is a unital ⋆-homomorphism into `M₁′ ∩ M_{j+1}`, commutes with the inclusions and
sends `e_i` to `e_{i+2}`; it carries the commutant of `P_i` into that of `P_{i+2}`, and preserves
the trace when the subfactor is extremal. It is two strands added on the left.

## Main definitions

* `Canon.Subfactor.JonesTower.shift`: the shift by two.

## Main results

* `Canon.Subfactor.JonesTower.shift_eq`
* `Canon.Subfactor.JonesTower.shift_mem`
* `Canon.Subfactor.JonesTower.shift_projIn`
* `Canon.Subfactor.JonesTower.tr_shift`
-/

noncomputable section

universe u

namespace Canon.Subfactor.JonesTower

open FiniteVonNeumannAlgebra Averaging

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M] [IIOneFactor M]
  {N : Subfactor M} (T : N.JonesTower)

section commutants

variable {n K : ℕ}

/-- The commutant of an algebra is contained in that of an earlier one. -/
theorem mem_higherRelativeCommutant_of_le {m : ℕ} (h : m ≤ n) (h' : n ≤ K) {z : T.obj K}
    (hz : z ∈ T.higherRelativeCommutant h') : z ∈ T.higherRelativeCommutant (h.trans h') := by
  rw [mem_higherRelativeCommutant_iff] at hz ⊢
  intro a
  rw [← T.inclLE_trans h h']
  exact hz _

/-- A later Jones projection cuts faithfully down what commutes with an algebra below it. -/
theorem eq_zero_of_mul_projIn (h : n + 2 ≤ K) {z : T.obj K}
    (hz : z ∈ T.higherRelativeCommutant (show n + 1 ≤ K by omega)) (h0 : z * T.projIn h = 0) :
    z = 0 := by
  obtain ⟨m, b, hb⟩ := T.exists_fin_basis n
  rw [← mul_one z, ← map_one (T.inclLE h), ← hb, map_sum, Finset.mul_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hc := (T.mem_higherRelativeCommutant_iff _ z).1 hz (b i)
  rw [← T.inclLE_trans (Nat.le_succ (n + 1)) h, T.inclLE_succ le_rfl, T.inclLE_self,
    StarAlgHom.comp_id, StarAlgHom.comp_apply] at hc
  rw [map_mul, map_mul, ← mul_assoc, ← mul_assoc, ← hc, mul_assoc _ z]
  exact by rw [show z * T.inclLE h (T.proj n) = 0 from h0, mul_zero, zero_mul]

/-- The mirror image of `eq_zero_of_mul_projIn`. -/
theorem eq_zero_of_projIn_mul (h : n + 2 ≤ K) {z : T.obj K}
    (hz : z ∈ T.higherRelativeCommutant (show n + 1 ≤ K by omega)) (h0 : T.projIn h * z = 0) :
    z = 0 := by
  refine star_eq_zero.1 (T.eq_zero_of_mul_projIn h (star_mem hz) ?_)
  have h1 := congrArg star h0
  rwa [star_mul, projIn, ← map_star, (T.isBasicConstruction n).proj_star, star_zero] at h1

/-- An algebra and the next Jones projection have the commutant of the next algebra. -/
theorem mem_higherRelativeCommutant_add_two (h : n + 2 ≤ K) {z : T.obj K}
    (hz : z ∈ T.higherRelativeCommutant (show n + 1 ≤ K by omega))
    (he : T.projIn h * z = z * T.projIn h) : z ∈ T.higherRelativeCommutant h := by
  refine (T.mem_higherRelativeCommutant_iff _ z).2 fun a => ?_
  obtain ⟨m, b, hb⟩ := T.exists_fin_basis n
  choose c hc using fun i => (T.isBasicConstruction n).exists_mul_proj_eq_of_hasFiniteIndex
    (T.hasFiniteIndex_sub n) (a * T.incl (n + 1) (b i))
  have ha : a = ∑ i, T.incl (n + 1) (c i) * T.proj n * T.incl (n + 1) (star (b i)) := by
    conv_lhs => rw [← mul_one a, ← hb, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [← mul_assoc, ← mul_assoc, hc]
  have hcomm : ∀ x, Commute (T.inclLE h (T.incl (n + 1) x)) z := fun x => by
    have hx := (T.mem_higherRelativeCommutant_iff _ z).1 hz x
    rwa [← T.inclLE_trans (Nat.le_succ (n + 1)) h, T.inclLE_succ le_rfl, T.inclLE_self,
      StarAlgHom.comp_id] at hx
  rw [ha, map_sum, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [map_mul, map_mul]
    exact ((hcomm _).mul_left (show Commute (T.inclLE h (T.proj n)) z from he)).mul_left (hcomm _)

/-- A Jones projection commutes with the algebras up to two before it, in every later algebra. -/
theorem projIn_mem_higherRelativeCommutant {m i : ℕ} (hm : m ≤ i) (h : i + 2 ≤ K) :
    T.projIn h ∈ T.higherRelativeCommutant (show m ≤ K by omega) :=
  (T.mem_higherRelativeCommutant_iff _ _).2 fun a => by
    rw [← T.inclLE_trans (show m ≤ i + 2 by omega) h, StarAlgHom.comp_apply, projIn,
      ← map_mul, ← map_mul, (T.mem_higherRelativeCommutant_iff _ _).1
        (T.proj_mem_higherRelativeCommutant hm) a]

end commutants

/-- The Jones projection `e_{i+1}` as an element of `N′ ∩ M_{j-1}`. -/
def evenProj {i j : ℕ} (h : i + 2 ≤ j) : T.evenRow j :=
  ⟨T.projIn h, T.projIn_mem_higherRelativeCommutant (Nat.zero_le i) h⟩

/-- The inclusion of `P_j` in `P_{j+2}`. -/
def inclTwo (j : ℕ) : T.obj j →⋆ₐ[ℂ] T.obj (j + 2) :=
  (T.incl (j + 1)).comp (T.incl j)

theorem inclTwo_apply {j : ℕ} (x : T.obj j) : T.inclTwo j x = T.incl (j + 1) (T.incl j x) :=
  rfl

theorem inclTwo_mem {j : ℕ} (x : T.evenRow j) :
    T.inclTwo j x ∈ T.higherRelativeCommutant (Nat.zero_le (j + 2)) :=
  T.incl_mem_higherRelativeCommutant _ (T.incl_mem_higherRelativeCommutant _ x.2)

/-- An element of `N′ ∩ M_{j-1}` has a shift, which commutes with the first projection. -/
theorem exists_shift (j : ℕ) (x : T.evenRow j) :
    ∃ y ∈ T.higherRelativeCommutant (show 2 ≤ j + 2 by omega),
      y * T.projWord j = T.projWord j * T.inclTwo j x ∧
      star y * T.projWord j = T.projWord j * T.inclTwo j (star (x : T.obj j)) := by
  set W := T.projWord j
  set c : ℂ := ((N.index.toReal⁻¹ : ℝ) : ℂ) ^ j with hc
  have hc0 : c ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.2 T.inv_index_pos.ne')
  have h02 : 0 + 2 ≤ j + 2 := by omega
  obtain ⟨m, b, hsum⟩ := T.exists_fin_basis 0
  set e := T.projIn h02
  have hWe : e * W = W := T.projIn_mul_projWord j
  have hes : star e = e := by
    rw [show e = T.inclLE h02 (T.proj 0) from rfl, ← map_star,
      (T.isBasicConstruction 0).proj_star]
  have hsWe : star W * e = star W := by
    conv_rhs => rw [← hWe, star_mul, hes]
  set avg := fun v : T.evenRow j => c⁻¹ • average (T.inclLE (show 1 ≤ j + 2 by omega)) b
    (W * T.inclTwo j v * star W)
  have key : ∀ v : T.evenRow j,
      avg v ∈ T.higherRelativeCommutant (show 1 ≤ j + 2 by omega) ∧
      avg v * e = c⁻¹ • (W * T.inclTwo j v * star W) ∧ avg v * W = W * T.inclTwo j v ∧
      avg (star v) = star (avg v) := by
    intro v
    set Y := W * T.inclTwo j v * star W with hY
    have hWmem : W ∈ T.higherRelativeCommutant (Nat.zero_le (j + 2)) :=
      (T.mem_higherRelativeCommutant_iff _ W).2 (T.commute_projWord j)
    have hYe : Y * e = Y := by rw [hY, mul_assoc _ (star W), hsWe]
    have hYmem : Y ∈ T.higherRelativeCommutant (Nat.zero_le (j + 2)) :=
      mul_mem (mul_mem hWmem (T.inclTwo_mem v)) (star_mem hWmem)
    have hcut : avg v * e = c⁻¹ • Y := by
      simp only [avg, smul_mul_assoc]
      congr 1
      refine average_mul_proj (T.exists_projIn_mul_inclLE_mul h02)
        (T.inclLE_mul_projIn_injective h02) (T.sum_inclLE_basis h02 hsum) hYe ?_
      rintro _ ⟨a, rfl⟩
      rw [T.inclLE_incl_zero]
      exact (T.mem_higherRelativeCommutant_iff _ _).1 hYmem a
    refine ⟨StarSubalgebra.smul_mem _ (T.average_mem h02 hsum hYe hYmem) _, hcut, ?_, ?_⟩
    · calc avg v * W = avg v * e * W := by rw [mul_assoc, hWe]
        _ = c⁻¹ • (W * (T.inclTwo j v * (star W * W))) := by
          rw [hcut, smul_mul_assoc, hY, mul_assoc, mul_assoc]
        _ = c⁻¹ • c • (W * (T.proj j * T.inclTwo j v)) := by
          rw [T.star_projWord_mul j, mul_smul_comm, mul_smul_comm, inclTwo_apply,
            T.proj_mul_incl_incl]
        _ = _ := by
          rw [smul_smul, inv_mul_cancel₀ hc0, one_smul, ← mul_assoc, T.projWord_mul_proj]
    · simp only [avg, star_smul, star_average]
      congr 1
      · simp [hc]
      · rw [star_mul, star_mul, star_star, StarMemClass.coe_star, map_star, mul_assoc]
  obtain ⟨hmem, hcut, hW, hstar⟩ := key x
  obtain ⟨-, hcut', hW', -⟩ := key (star x)
  refine ⟨avg x, T.mem_higherRelativeCommutant_add_two h02 hmem ?_, hW, hstar ▸ hW'⟩
  show e * avg x = avg x * e
  rw [hstar] at hcut'
  have h := congrArg star hcut'
  rw [star_mul, star_star, hes] at h
  rw [h, hcut, star_smul, star_mul, star_mul, star_star, StarMemClass.coe_star, map_star,
    star_star, mul_assoc]
  simp [hc]

/-- The shift of an element commuting with `M` is determined by its product with the word. -/
theorem eq_of_mul_projWord {j : ℕ} {y y' : T.obj (j + 2)}
    (hy : y ∈ T.higherRelativeCommutant (show 1 ≤ j + 2 by omega))
    (hy' : y' ∈ T.higherRelativeCommutant (show 1 ≤ j + 2 by omega))
    (h : y * T.projWord j = y' * T.projWord j) : y = y' := by
  refine sub_eq_zero.1 (T.eq_zero_of_mul_projIn (n := 0) (by omega) (sub_mem hy hy') ?_)
  have h1 := congrArg (· * star (T.projWord j)) h
  simp only [mul_assoc, T.projWord_mul_star, mul_smul_comm] at h1
  rw [sub_mul, sub_eq_zero]
  exact smul_right_injective _ (pow_ne_zero _ (Complex.ofReal_ne_zero.2 T.inv_index_pos.ne')) h1

/-- The shift by two of an element, as a function. -/
def shiftFun (j : ℕ) (x : T.evenRow j) : T.evenRow (j + 2) :=
  ⟨(T.exists_shift j x).choose,
    T.mem_higherRelativeCommutant_of_le (Nat.zero_le 2) _ (T.exists_shift j x).choose_spec.1⟩

theorem shiftFun_mem (j : ℕ) (x : T.evenRow j) :
    (T.shiftFun j x : T.obj (j + 2)) ∈ T.higherRelativeCommutant (show 1 ≤ j + 2 by omega) :=
  T.mem_higherRelativeCommutant_of_le (Nat.le_succ 1) _ (T.exists_shift j x).choose_spec.1

theorem shiftFun_mul_projWord (j : ℕ) (x : T.evenRow j) :
    (T.shiftFun j x : T.obj (j + 2)) * T.projWord j = T.projWord j * T.inclTwo j x :=
  (T.exists_shift j x).choose_spec.2.1

theorem shiftFun_eq {j : ℕ} {x : T.evenRow j} {y : T.evenRow (j + 2)}
    (hy : (y : T.obj (j + 2)) ∈ T.higherRelativeCommutant (show 1 ≤ j + 2 by omega))
    (h : (y : T.obj (j + 2)) * T.projWord j = T.projWord j * T.inclTwo j x) :
    T.shiftFun j x = y :=
  Subtype.ext (T.eq_of_mul_projWord (T.shiftFun_mem j x) hy
    ((T.shiftFun_mul_projWord j x).trans h.symm))

/-- The shift by two, `N′ ∩ M_{j-1} → N′ ∩ M_{j+1}`. -/
def shift (j : ℕ) : T.evenRow j →⋆ₐ[ℂ] T.evenRow (j + 2) where
  toFun := T.shiftFun j
  map_one' := T.shiftFun_eq (one_mem _) (by
    rw [OneMemClass.coe_one, OneMemClass.coe_one, one_mul, map_one, mul_one])
  map_mul' x x' := T.shiftFun_eq (mul_mem (T.shiftFun_mem j x) (T.shiftFun_mem j x')) (by
    rw [MulMemClass.coe_mul, MulMemClass.coe_mul, mul_assoc, shiftFun_mul_projWord, ← mul_assoc,
      shiftFun_mul_projWord, mul_assoc, map_mul])
  map_zero' := T.shiftFun_eq (zero_mem _) (by
    rw [ZeroMemClass.coe_zero, ZeroMemClass.coe_zero, zero_mul, map_zero, mul_zero])
  map_add' x x' := T.shiftFun_eq (add_mem (T.shiftFun_mem j x) (T.shiftFun_mem j x')) (by
    rw [AddMemClass.coe_add, AddMemClass.coe_add, add_mul, shiftFun_mul_projWord,
      shiftFun_mul_projWord, map_add, mul_add])
  commutes' c := T.shiftFun_eq
    ((T.higherRelativeCommutant (show 1 ≤ j + 2 by omega)).algebraMap_mem c)
    (by simp [Algebra.algebraMap_eq_smul_one])
  map_star' x := T.shiftFun_eq (star_mem (T.shiftFun_mem j x)) (T.exists_shift j x).choose_spec.2.2

variable {T} {j : ℕ}

theorem shift_mem_two (x : T.evenRow j) :
    (T.shift j x : T.obj (j + 2)) ∈ T.higherRelativeCommutant (show 2 ≤ j + 2 by omega) :=
  (T.exists_shift j x).choose_spec.1

theorem shift_mul_projWord (x : T.evenRow j) :
    (T.shift j x : T.obj (j + 2)) * T.projWord j = T.projWord j * T.inclTwo j x :=
  T.shiftFun_mul_projWord j x

/-- The shift is the only element that commutes with `M` and slides along the word. -/
theorem shift_eq {x : T.evenRow j} {y : T.evenRow (j + 2)}
    (hy : (y : T.obj (j + 2)) ∈ T.higherRelativeCommutant (show 1 ≤ j + 2 by omega))
    (h : (y : T.obj (j + 2)) * T.projWord j = T.projWord j * T.inclTwo j x) :
    T.shift j x = y :=
  T.shiftFun_eq hy h

/-- The shift commutes with the inclusions. -/
theorem shift_commutantIncl (x : T.evenRow j) :
    T.shift (j + 1) (T.commutantIncl (Nat.zero_le j) x) =
      T.commutantIncl (Nat.zero_le (j + 2)) (T.shift j x) := by
  refine shift_eq (T.incl_mem_higherRelativeCommutant _ (T.shiftFun_mem j x)) ?_
  show T.incl (j + 2) (T.shift j x : T.obj (j + 2)) * T.projWord (j + 1) =
    T.projWord (j + 1) * T.incl (j + 2) (T.incl (j + 1) (T.incl j x))
  have hC := T.proj_mul_incl_incl (j + 1) (T.incl j x)
  calc T.incl (j + 2) (T.shift j x : T.obj (j + 2)) * T.projWord (j + 1)
      = T.incl (j + 2) (T.projWord j) *
          (T.incl (j + 2) (T.incl (j + 1) (T.incl j x)) * T.proj (j + 1)) := by
        rw [projWord, ← mul_assoc, ← map_mul, shift_mul_projWord, inclTwo_apply, map_mul,
          mul_assoc]
    _ = _ := by rw [← hC, projWord, mul_assoc]

/-- The shift moves the last Jones projection by two. -/
theorem shift_commutantProj (i : ℕ) :
    T.shift (i + 2) (T.commutantProj (Nat.zero_le i)) = T.commutantProj (Nat.zero_le (i + 2)) := by
  refine shift_eq (T.proj_mem_higherRelativeCommutant (show 1 ≤ i + 2 by omega)) ?_
  set C := T.proj (i + 2)
  set A := T.inclTwo (i + 2) (T.proj i)
  set B := T.incl (i + 3) (T.proj (i + 1))
  set v := T.inclTwo (i + 2) (T.projWord i)
  set r : ℂ := ((N.index.toReal⁻¹ : ℝ) : ℂ)
  show C * T.projWord (i + 2) = T.projWord (i + 2) * A
  have hW : T.projWord (i + 2) = v * B * C := by
    rw [projWord, projWord, map_mul]
    rfl
  have hCv : C * v = v * C := T.proj_mul_incl_incl (i + 2) _
  have hCA : C * A = A * C := T.proj_mul_incl_incl (i + 2) _
  have hCBC : C * B * C = r • C := T.proj_succ_mul_proj_mul_proj_succ (i + 1)
  have hvA : v * A = v := by rw [← map_mul, T.projWord_mul_proj]
  have hABA : A * B * A = r • A := by
    have h := congrArg (T.incl (i + 3)) (T.proj_mul_proj_succ_mul_proj i)
    simpa only [map_mul, map_smul, A, B, r, inclTwo_apply] using h
  calc C * T.projWord (i + 2) = v * (C * B * C) := by
        rw [hW, ← mul_assoc, ← mul_assoc, hCv]; simp only [mul_assoc]
    _ = r • (v * C) := by rw [hCBC, mul_smul_comm]
    _ = v * (A * B * A) * C := by rw [hABA, mul_smul_comm, smul_mul_assoc, hvA]
    _ = v * A * B * (A * C) := by simp only [mul_assoc]
    _ = _ := by rw [hvA, hW, ← hCA]; simp only [mul_assoc]

/-- The shift moves every Jones projection by two. -/
theorem shift_projIn {i : ℕ} (h : i + 2 ≤ j) :
    (T.shift j (T.evenProj h) : T.obj (j + 2)) =
      T.projIn (show i + 2 + 2 ≤ j + 2 by omega) := by
  induction j, h using Nat.le_induction with
  | base =>
    refine (congrArg (fun z => ((T.shift (i + 2) z : T.evenRow (i + 2 + 2)) : T.obj (i + 4)))
      (Subtype.ext (T.projIn_self i) : _ = T.commutantProj (Nat.zero_le i))).trans ?_
    rw [shift_commutantProj]
    exact (T.projIn_self (i + 2)).symm
  | succ j hj ih =>
    refine (congrArg (fun z => ((T.shift (j + 1) z : T.evenRow (j + 1 + 2)) : T.obj (j + 3)))
      (Subtype.ext (T.incl_projIn hj).symm :
        _ = T.commutantIncl (Nat.zero_le j) (T.evenProj hj))).trans ?_
    rw [shift_commutantIncl]
    exact (congrArg (T.incl (j + 2)) ih).trans (T.incl_projIn _)

/-- The word from the second projection on. -/
theorem exists_projWord_tail : ∀ d : ℕ,
    ∃ V ∈ T.higherRelativeCommutant (show 1 ≤ d + 3 by omega),
      T.projWord (d + 1) = T.projIn (show 0 + 2 ≤ d + 3 by omega) * V ∧
      T.projIn (show 1 + 2 ≤ d + 3 by omega) * V = V
  | 0 => ⟨T.proj 1, T.proj_mem_higherRelativeCommutant le_rfl, by
      rw [projWord, projWord, ← T.incl_projIn le_rfl, T.projIn_self],
      by rw [T.projIn_self, (T.isBasicConstruction 1).proj_mul_self]⟩
  | d + 1 => by
    obtain ⟨V, hV, hW, he⟩ := exists_projWord_tail d
    refine ⟨T.incl (d + 3) V * T.proj (d + 2), mul_mem (T.incl_mem_higherRelativeCommutant _ hV)
      (T.proj_mem_higherRelativeCommutant (show 1 ≤ d + 2 by omega)), ?_, ?_⟩
    · rw [projWord, hW, map_mul, T.incl_projIn, mul_assoc]
    · rw [← mul_assoc, ← T.incl_projIn (show 1 + 2 ≤ d + 3 by omega), ← map_mul, he]

/-- The shift of an element commuting with `M` commutes with `M₂`. -/
theorem shift_mem_three (hj : 1 ≤ j) {x : T.evenRow j}
    (hx : (x : T.obj j) ∈ T.higherRelativeCommutant hj) :
    (T.shift j x : T.obj (j + 2)) ∈ T.higherRelativeCommutant (show 3 ≤ j + 2 by omega) := by
  obtain ⟨d, rfl⟩ : ∃ d, j = d + 1 := ⟨j - 1, by omega⟩
  set y : T.obj (d + 3) := (T.shift (d + 1) x).1
  set u := T.inclTwo (d + 1) (x : T.obj (d + 1))
  set r : ℂ := ((N.index.toReal⁻¹ : ℝ) : ℂ)
  obtain ⟨V, hV, hW, hfV⟩ := T.exists_projWord_tail d
  set e := T.projIn (show 0 + 2 ≤ d + 3 by omega)
  set f := T.projIn (show 1 + 2 ≤ d + 3 by omega)
  have hy2 : y ∈ T.higherRelativeCommutant (show 2 ≤ d + 3 by omega) := shift_mem_two x
  have hy1 := T.mem_higherRelativeCommutant_of_le (Nat.le_succ 1) _ hy2
  have hf : f ∈ T.higherRelativeCommutant (show 1 ≤ d + 3 by omega) :=
    T.projIn_mem_higherRelativeCommutant le_rfl _
  have hye : e * y = y * e := (T.mem_higherRelativeCommutant_iff _ y).1 hy2 (T.proj 0)
  have hu : u ∈ T.higherRelativeCommutant (show 1 ≤ d + 3 by omega) :=
    T.incl_mem_higherRelativeCommutant _ (T.incl_mem_higherRelativeCommutant _ hx)
  have hyV : y * V = V * u := by
    refine sub_eq_zero.1 (T.eq_zero_of_projIn_mul (n := 0) (by omega)
      (sub_mem (mul_mem hy1 hV) (mul_mem hV hu)) ?_)
    show e * (y * V - V * u) = 0
    rw [mul_sub, ← mul_assoc, hye, mul_assoc, ← mul_assoc e V, ← hW, shift_mul_projWord,
      sub_self]
  refine T.mem_higherRelativeCommutant_add_two (n := 1) (show 1 + 2 ≤ d + 3 by omega) hy2 ?_
  refine sub_eq_zero.1 (T.eq_zero_of_mul_projIn (n := 0) (by omega)
    (sub_mem (mul_mem hf hy1) (mul_mem hy1 hf)) ?_)
  show (f * y - y * f) * e = 0
  have hfef : f * e * f = r • f := by
    have h := congrArg (T.inclLE (show 3 ≤ d + 3 by omega))
      (T.proj_succ_mul_proj_mul_proj_succ 0)
    rw [map_mul, map_mul, map_smul] at h
    rw [show e = T.inclLE (show 3 ≤ d + 3 by omega) (T.incl 2 (T.proj 0)) by
      rw [← T.projIn_self 0, T.incl_projIn, projIn, ← StarAlgHom.comp_apply, T.inclLE_trans]
      rfl]
    exact h
  have hfW : f * T.projWord (d + 1) = r • V := by
    calc f * T.projWord (d + 1) = f * e * (f * V) := by rw [hfV, hW, mul_assoc]
      _ = _ := by rw [← mul_assoc, hfef, smul_mul_assoc, hfV]
  have hc : r ^ (d + 1) • e = T.projWord (d + 1) * star (T.projWord (d + 1)) :=
    (T.projWord_mul_star (d + 1)).symm
  refine smul_right_injective _ (pow_ne_zero (d + 1) (show r ≠ 0 from
    Complex.ofReal_ne_zero.2 T.inv_index_pos.ne')) ?_
  dsimp only
  rw [smul_zero, ← mul_smul_comm, hc, sub_mul, sub_eq_zero]
  calc f * y * (T.projWord (d + 1) * star (T.projWord (d + 1)))
      = f * (T.projWord (d + 1) * u) * star (T.projWord (d + 1)) := by
        rw [← shift_mul_projWord]; simp only [mul_assoc]; rfl
    _ = r • (y * V * star (T.projWord (d + 1))) := by
        rw [← mul_assoc, hfW, smul_mul_assoc, smul_mul_assoc, hyV]
    _ = _ := by
        rw [← smul_mul_assoc, ← mul_smul_comm, ← hfW]; simp only [mul_assoc]

/-- The shift carries the commutant of `P_i` into that of `P_{i+2}`. -/
theorem shift_mem : ∀ {i : ℕ} (hi : i ≤ j) {x : T.evenRow j},
    (x : T.obj j) ∈ T.higherRelativeCommutant hi →
    (T.shift j x : T.obj (j + 2)) ∈ T.higherRelativeCommutant (show i + 2 ≤ j + 2 by omega)
  | 0, _, x, _ => shift_mem_two x
  | 1, hi, _, hx => shift_mem_three hi hx
  | i + 2, hi, x, hx => by
    refine T.mem_higherRelativeCommutant_add_two _
      (shift_mem (i := i + 1) (by omega) (T.mem_higherRelativeCommutant_of_le (by omega) hi hx)) ?_
    rw [← shift_projIn hi, ← MulMemClass.coe_mul, ← MulMemClass.coe_mul, ← map_mul,
      ← map_mul]
    exact congrArg (fun z => ((T.shift j z : T.evenRow (j + 2)) : T.obj (j + 2)))
      (Subtype.ext ((T.mem_higherRelativeCommutant_iff _ _).1 hx (T.proj i)))

/-- The shift keeps the trace of an extremal subfactor. -/
theorem tr_shift (hE : N.IsExtremal) (x : T.evenRow j) :
    tr (T.shift j x : T.obj (j + 2)) = tr (x : T.obj j) := by
  set W := T.projWord j
  set y : T.obj (j + 2) := (T.shift j x).1
  set r : ℂ := ((N.index.toReal⁻¹ : ℝ) : ℂ)
  have hr : r ≠ 0 := Complex.ofReal_ne_zero.2 T.inv_index_pos.ne'
  have h02 : 0 + 2 ≤ j + 2 := by omega
  have hy : y ∈ T.higherRelativeCommutant (show 1 ≤ j + 2 by omega) := T.shiftFun_mem j x
  have h1 := T.tr_mul_proj_mul_of_isExtremal hE h02 (1 : T.obj 0) hy
  rw [map_one, map_one, one_mul, tr_one, one_mul] at h1
  have h2 : r ^ j * tr (T.projIn h02 * y) = r ^ j * (r * tr (x : T.obj j)) := by
    rw [← smul_eq_mul, ← map_smul, ← smul_mul_assoc, ← T.projWord_mul_star j, tr_mul_comm,
      ← mul_assoc, shift_mul_projWord, mul_assoc, tr_mul_comm, mul_assoc, T.star_projWord_mul,
      mul_smul_comm, map_smul, inclTwo_apply, T.tr_incl_mul_proj, T.tr_incl, smul_eq_mul]
  exact mul_left_cancel₀ hr (h1.symm.trans (mul_left_cancel₀ (pow_ne_zero j hr) h2))

/-- The shift is injective for an extremal subfactor. -/
theorem shift_injective (hE : N.IsExtremal) : Function.Injective (T.shift j) := fun a b h => by
  refine sub_eq_zero.1 (Subtype.ext (eq_zero_of_trace_star_mul_self_re_le_zero (le_of_eq ?_)))
  show (tr ((star (a - b) * (a - b) : T.evenRow j) : T.obj j)).re = 0
  rw [← tr_shift hE, map_mul, map_sub, h, sub_self, mul_zero, ZeroMemClass.coe_zero, map_zero]
  rfl

end Canon.Subfactor.JonesTower

end
