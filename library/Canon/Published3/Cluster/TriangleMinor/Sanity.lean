/-
Tests for the vertex and edge functions of three affine flags.
-/
import Canon.Lemmas.FockGoncharov.FlagMinor
import Canon.Lemmas.FockGoncharov.FlagSymmetry
import Canon.Published3.Cluster.TriangleMinor

/-!
# Tests for `Published3.triangleMinor`

* Values at a vertex inside the triangle and at one on a side.
* The functions depend only on the affine flags, not on their frames.
* The twisted cyclic shift.
* Three flags are generic when none of the functions vanishes.
-/

namespace Published3.TriangleMinorSanity

open Cluster FockGoncharov HigherTeichmuller Matrix Equiv
open scoped MatrixGroups

variable {K : Type*} [Field K] {m : ℕ}

/-- For `m = 3` the function at the centre is the determinant of the first vectors. -/
theorem centre (x : Fin 3 → Fin 3 → Fin 3 → K) :
    triangleMinor x ⟨1, 1, 1, by decide⟩ = (Matrix.of ![x 0 0, x 1 0, x 2 0]).det := by
  rw [triangleMinor, wedgeMinor, dif_pos (by decide)]
  congr 1; ext j c; fin_cases j <;> rfl

/-- For `m = 3`, at the vertex with the weights `2`, `0` and `1` of the corners `0`, `1` and `2`, it
is the determinant of the first two vectors of the first flag and the first one of the last. -/
theorem side (x : Fin 3 → Fin 3 → Fin 3 → K) :
    triangleMinor x ⟨2, 1, 0, by decide⟩ = (Matrix.of ![x 0 0, x 0 1, x 2 0]).det := by
  rw [triangleMinor, wedgeMinor, dif_pos (by decide)]
  congr 1; ext j c; fin_cases j <;> rfl

/-- Another frame of each affine flag, changed by a unipotent matrix, gives the same values. -/
theorem affine (g u : Fin 3 → GL (Fin m) K) (hu : ∀ i, u i ∈ borelUpper m K)
    (hu1 : ∀ i r, u i r r = 1) (p : TriangleVertex m) :
    triangleMinor (colFrames fun i => g i * u i) p = triangleMinor (colFrames g) p := by
  rw [triangleMinor, wedgeMinor_mul_borel g u hu]
  simp [diagProd, hu1, triangleMinor]

/-- Multiples of the frames multiply a minor by the powers of the factors. -/
theorem wedgeMinor_smul {k : ℕ} (s : Fin k → K) (x : Fin k → Fin m → Fin m → K) (a : Fin k → ℕ) :
    wedgeMinor (fun i => s i • x i) a = (∏ i, s i ^ a i) * wedgeMinor x a := by
  unfold wedgeMinor
  split_ifs with h
  · have h1 : ∏ j : Fin m, s (finSigmaFinEquiv.symm (Fin.cast h.symm j)).1 = ∏ i, s i ^ a i := by
      rw [← Equiv.prod_comp (finSigmaFinEquiv.trans (finCongr h)), Fintype.prod_sigma]
      simp
    rw [← h1, ← Matrix.det_mul_column]
    rfl
  · simp

/-- The twisted cyclic shift: `Δ_{a,b,c}(X, Y, Z) = Δ_{c,a,b}((-1) ^ (m - 1) Z, X, Y)`. -/
theorem shift (x : Fin 3 → Fin m → Fin m → K) (p : TriangleVertex m) :
    triangleMinor ![(-1 : K) ^ (m - 1) • x 2, x 0, x 1] p.fromCAB = triangleMinor x p := by
  have h := wedgeMinor_shift ![(-1 : K) ^ (m - 1) • x 2, x 0, x 1] (faceWeight p.fromCAB)
  have h1 : (fun p => ![(-1 : K) ^ (m - 1) • x 2, x 0, x 1] (p + 1)) =
      fun i => ![1, 1, (-1 : K) ^ (m - 1)] i • x i := by
    funext i; fin_cases i <;> simp
  have h2 : (fun i => faceWeight p.fromCAB (i + 1)) = faceWeight p := by
    funext i; fin_cases i <;> rfl
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by have := p.x_lt; omega⟩
  rw [h1, h2, wedgeMinor_smul, map_pow, sign_finRotate] at h
  simp only [Nat.add_sub_cancel] at h ⊢
  have h3 : (∏ i, ![1, 1, (-1 : K) ^ n] i ^ faceWeight p i) = ((-1) ^ n) ^ p.y := by
    simp [Fin.prod_univ_three, faceWeight]
  rw [h3] at h
  have h4 : ((((-1 : ℤˣ) ^ n) ^ faceWeight p.fromCAB 0 : ℤˣ) : ℤ) = ((-1) ^ n) ^ p.y := by
    push_cast
    rfl
  rw [h4] at h
  push_cast at h
  exact (mul_left_cancel₀ (pow_ne_zero _ (pow_ne_zero _ (by simp))) h).symm

/-- Three flags are in generic position when the function of their frames vanishes at no vertex. -/
theorem isGenericTriple_iff (F : Fin 3 → Flag K m) :
    IsGenericTriple F ↔ ∀ p, triangleMinor (fun i => flagFrame (F i)) p ≠ 0 := by
  refine ⟨fun h p => h _ ?_, fun h a ha => ?_⟩
  · have := p.sum_eq
    simp only [faceWeight, Fin.sum_univ_three, cons_val]
    omega
  by_cases hlt : ∀ i, a i < m
  · have e : a = faceWeight ⟨a 0, a 2, a 1, by
        rw [Fin.sum_univ_three] at ha; exact ⟨by omega, hlt _, hlt _, hlt _⟩⟩ := by
      funext i; fin_cases i <;> rfl
    rw [e]
    exact h _
  · push Not at hlt
    obtain ⟨i, hi⟩ := hlt
    have h0 (j : Fin 3) (hj : j ≠ i) : a j = 0 := by
      have := Finset.add_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        (Finset.mem_univ j) hj.symm
      omega
    have hF : (Matrix.of (flagFrame (F i))).det ≠ 0 := by
      change (((F i).out : Matrix (Fin m) (Fin m) K)ᵀ).det ≠ 0
      rw [det_transpose]
      exact ((Matrix.isUnit_iff_isUnit_det _).1 (F i).out.isUnit).ne_zero
    rw [wedgeMinor, dif_pos ha]
    convert! hF using 2
    ext j c
    obtain ⟨⟨l, r⟩, rfl⟩ := (finSigmaFinEquiv.trans (finCongr ha)).surjective j
    obtain rfl : l = i := by
      by_contra hl
      exact absurd r.2 (by simp [h0 l hl])
    have hr : ((finSigmaFinEquiv.trans (finCongr ha)) ⟨l, r⟩ : ℕ) = r := by
      simp only [Equiv.trans_apply, finCongr_apply, Fin.val_cast, finSigmaFinEquiv_apply,
        Nat.add_eq_right]
      refine Finset.sum_eq_zero fun t _ => h0 _ fun e => ?_
      have h5 := congrArg Fin.val e
      have h6 : (t : ℕ) < l := t.2
      simp only [Fin.val_castLE] at h5
      omega
    have hs : finSigmaFinEquiv.symm (Fin.cast ha.symm
        ((finSigmaFinEquiv.trans (finCongr ha)) ⟨l, r⟩)) = ⟨l, r⟩ :=
      (finSigmaFinEquiv.trans (finCongr ha)).symm_apply_apply _
    simp only [of_apply]
    rw! [hs]
    exact congrArg (fun t => flagFrame (F l) t c) (Fin.ext hr.symm)

end Published3.TriangleMinorSanity
