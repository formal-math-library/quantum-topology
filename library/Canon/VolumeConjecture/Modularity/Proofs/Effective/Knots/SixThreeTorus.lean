/-
The real value of the sum of `6₃` in sheared coordinates.
-/
import Canon.VolumeConjecture.Modularity.Proofs.Effective.PlaneLevels
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SixThree.Data

/-!
# The torus of the sum of `6₃` in the coordinates `(a, b, c - b)`

The inner region of `6₃` is bounded by a wall `c - b = const`, which no box in the coordinates
`(a, b, c)` follows, and near it the real value changes too fast for a level on the boxes across.
The real value has period one, so it is that of the data sheared by `(a, b, c) ↦ (a, b, c - b)` on
the unit cube, where the wall is a side of boxes.

## Main definitions

* `VolumeConjecture.ModularityAux.PlaneProgram.levelsTest`: the test of two levels on one cover.
* `VolumeConjecture.ModularityAux.SixThree.shearData`: the symbols in the sheared coordinates.

## Main results

* `VolumeConjecture.ModularityAux.PlaneCertificate.realValue_le_of_levelsTest`: the two levels.
* `VolumeConjecture.ModularityAux.SixThree.realValue_le_of_shear`: a level off a sheared set of
  boxes is one off the boxes.
-/

noncomputable section

open Set VolumeConjecture.Expansion Canon
open scoped Real

namespace VolumeConjecture.ModularityAux

/-- A box off the inner boxes has the outer level if it is inside the edge, else the edge level:
the test asks one bound of each box. -/
noncomputable def PlaneProgram.levelsTest (Q : PlaneProgram) (coords args : GridBox)
    (level edgeLevel : ℕ) (b : GridBox) : Bool :=
  bif Q.inside coords args b then Q.below true false b (Nat.mul level 65536)
  else Q.below true false b (Nat.mul edgeLevel 65536)

/-- **Two levels on the torus from one cover.** -/
theorem PlaneCertificate.realValue_le_of_levelsTest {n : ℕ} {D : DilogData n}
    {C : PlaneCertificate n} {Q : PlaneProgram} (hC : C.valid D = true) (hQ : C.program D = Q)
    {coords args edge edgeArgs : GridBox} (hargs : args.length = D.numTerms)
    (hedge : edgeArgs.length = D.numTerms) {level edgeLevel : ℕ} (hle : edgeLevel ≤ level)
    (h : GridBox.covers
      (fun b => Q.inside coords args b || Q.levelsTest edge edgeArgs level edgeLevel b) 64
      (List.replicate n (0, 256)) = true)
    {x : Fin n → ℝ} (hx : x ∈ Icc (0 : Fin n → ℝ) 1) (hx' : x ∉ boxSet D coords args) :
    D.realValue x ≤ level / 2 ^ 30 ∧
      (x ∉ boxSet D edge edgeArgs → D.realValue x ≤ edgeLevel / 2 ^ 30) := by
  obtain ⟨-, -, -, -, hfit, -⟩ := valid_spec hC
  subst hQ
  obtain ⟨b, hb, hn, hw, hbx⟩ := GridBox.exists_of_covers 64 _ h (List.length_replicate ..)
    (fun I hI => by rw [List.eq_of_mem_replicate hI]) fun i => by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate, i.isLt, if_true,
        Option.getD_some, Nat.cast_zero]
      have h0 := hx.1 i
      have h1 := hx.2 i
      simp only [Pi.zero_apply, Pi.one_apply] at h0 h1
      constructor <;> push_cast <;> linarith
  have hval : ∀ {L : ℕ}, (C.program D).below true false b (Nat.mul L 65536) = true →
      D.realValue x ≤ L / 2 ^ 30 := fun hL => by
    have := PlaneProgram.realValue_le_of_below hfit hbx hn hw hL
    rw [le_div_iff₀ (by positivity)]
    simp only [Nat.mul_eq, Nat.cast_mul, Nat.cast_ofNat] at this
    norm_num at this ⊢
    linarith
  rw [Bool.or_eq_true] at hb
  rcases hb with hb | hb
  · exact absurd (PlaneProgram.mem_boxSet_of_inside hfit hn hw (lo_le_of_mem hw hn hbx) hargs hb
      hbx) hx'
  rw [PlaneProgram.levelsTest] at hb
  rcases he : (C.program D).inside edge edgeArgs b with _ | _ <;> rw [he] at hb
  · exact ⟨(hval hb).trans (by gcongr), fun _ => hval hb⟩
  · exact ⟨hval hb, fun h' => absurd (PlaneProgram.mem_boxSet_of_inside hfit hn hw
      (lo_le_of_mem hw hn hbx) hedge he hbx) h'⟩

namespace SixThree

open Expansion.SixThree (sumData)

/-- The symbols in the coordinates `(a, b, q)` with `q = c - b`; the real value needs no phase. -/
def shearData : DilogData 3 where
  numTerms := 6
  term :=
    ![⟨1, ![-1, 0, 0], 1, -1⟩, ⟨2, ![0, -1, 0], 1, -1⟩, ⟨-1, ![1, 0, 0], 0, 0⟩,
      ⟨-1, ![0, 1, 1], 0, 0⟩, ⟨-1, ![0, 0, 1], 0, 0⟩, ⟨0, ![-1, -1, -1], 1, -1⟩]
  quad _ _ := 0
  linN _ := 0
  lin _ := 0

/-- **A level in the sheared coordinates.**  The range of `b + q` is that of `c`, away from the
ends of the unit interval. -/
theorem realValue_le_of_shear {I₀ I₁ I₂ A₀ A₁ A₂ A₃ A₄ A₅ : ℕ × ℕ} (h₀ : 1 ≤ A₃.1)
    (h₁ : A₃.2 ≤ 255) (hlo : I₂.1 ≤ A₃.1) (hhi : A₃.2 ≤ I₂.2) {L : ℝ}
    (h : ∀ y ∈ Icc (0 : Fin 3 → ℝ) 1,
      y ∉ boxSet shearData [I₀, I₁, (0, 256)] [A₀, A₁, A₂, A₃, A₄, A₅] →
        shearData.realValue y ≤ L)
    {x : Fin 3 → ℝ} (hx : x ∈ Icc (0 : Fin 3 → ℝ) 1)
    (hx' : x ∉ boxSet sumData [I₀, I₁, I₂] [A₀, A₁, A₂, A₃, A₄, A₅]) :
    sumData.realValue x ≤ L := by
  set k : ℤ := ⌊x 2 - x 1⌋ with hk
  set y : Fin 3 → ℝ := ![x 0, x 1, x 2 - x 1 - k] with hy
  have hper : ∀ (t : ℝ) (m : ℤ), lobachevsky (π * (t + m)) = lobachevsky (π * t) := fun t m => by
    rw [show π * (t + m) = π * t + m * π by ring]
    exact (show Function.Periodic lobachevsky π from lobachevsky_add_pi).int_mul m _
  have hy1 : y ∈ Icc (0 : Fin 3 → ℝ) 1 := by
    have f0 := Int.floor_le (x 2 - x 1)
    have f1 := Int.lt_floor_add_one (x 2 - x 1)
    rw [← hk] at f0 f1
    refine ⟨fun i => ?_, fun i => ?_⟩ <;> fin_cases i
    · simpa [hy] using hx.1 0
    · simpa [hy] using hx.1 1
    · simp [hy]; linarith
    · simpa [hy] using hx.2 0
    · simpa [hy] using hx.2 1
    · simp [hy]; linarith
  have hval : shearData.realValue y = sumData.realValue x := by
    have e3 : lobachevsky (π * (y 1 + y 2)) = lobachevsky (π * x 2) := by
      rw [← hper (y 1 + y 2) k]
      congr 1
      simp [hy]
      ring
    have e4 : lobachevsky (π * y 2) = lobachevsky (π * (-x 1 + x 2)) := by
      rw [← hper (y 2) k]
      congr 1
      simp [hy]
      ring
    simp only [DilogData.realValue]
    erw [Fin.sum_univ_six, Fin.sum_univ_six]
    simp [shearData, sumData, DilogTerm.realArg, Fin.sum_univ_three, e3, e4]
    simp [hy]
  rw [← hval]
  refine h y hy1 fun hmem => hx' ?_
  obtain ⟨hI, hA⟩ := hmem
  have g3 := hA (3 : Fin 6)
  have a0 := hA (0 : Fin 6)
  have a1 := hA (1 : Fin 6)
  have a2 := hA (2 : Fin 6)
  have a4 := hA (4 : Fin 6)
  have a5 := hA (5 : Fin 6)
  have b0 := hI 0
  have b1 := hI 1
  simp [shearData, DilogTerm.realArg, Fin.sum_univ_three, hy] at g3 a0 a1 a2 a4 a5 b0 b1
  have c0 := hx.1 2
  have c1 := hx.2 2
  simp only [Pi.zero_apply, Pi.one_apply] at c0 c1
  have l0 : (1 : ℝ) ≤ A₃.1 := by exact_mod_cast h₀
  have l1 : (A₃.2 : ℝ) ≤ 255 := by exact_mod_cast h₁
  have k0 : k = 0 := by
    have p : ((k : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
    have q : ((-1 : ℤ) : ℝ) < ((k : ℤ) : ℝ) := by push_cast; linarith
    have := Int.cast_lt.1 p
    have := Int.cast_lt.1 q
    omega
  have l2 : (I₂.1 : ℝ) ≤ A₃.1 := by exact_mod_cast hlo
  have l3 : (A₃.2 : ℝ) ≤ I₂.2 := by exact_mod_cast hhi
  rw [k0] at g3 a4 a5
  push_cast at g3 a4 a5
  refine ⟨fun i => ?_, fun j => ?_⟩
  · fin_cases i <;> simp <;> constructor <;> linarith
  · fin_cases j <;> simp [sumData, DilogTerm.realArg, Fin.sum_univ_three] <;> constructor <;>
      linarith

end SixThree

end VolumeConjecture.ModularityAux

end
