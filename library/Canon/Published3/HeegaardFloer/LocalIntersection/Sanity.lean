/-
Tests for the local intersection number of the two tori of a Heegaard diagram.
-/
import Canon.Lemmas.FloerAnalysis.Grid.TorusDiagram
import Canon.Lemmas.FloerAnalysis.Grid.TorusStates
import Canon.Published3.HeegaardFloer.GenusOneDiagrams
import Canon.Published3.HeegaardFloer.LocalIntersection

/-!
# Tests for the local intersection number

* It is `1` or `-1`, and is the sign of the determinant of the frame of the velocities of the two
  tori.
* At a state of a grid diagram it is the sign of the permutation.
* It is `1` at every generator of the standard diagram of a lens space; the three generators of
  the diagram of the three-sphere with three crossings have the numbers `1`, `-1`, `1`.
-/

namespace Published3.LocalIntersectionSanity

open scoped Real
open Set HeegaardFloer FloerAnalysis

/-- The points of a generator match the lower circles with the upper ones. -/
theorem exists_matching {D : PointedDiagram} (x : D.Generator) :
    ∃ (σ : Equiv.Perm (Fin D.d)) (s t : Fin D.d → Circle),
      (∀ i, D.lower i (s i) = D.upper (σ i) (t i)) ∧
        SymmetricProductSpace.mk (fun i => D.lower i (s i)) = x.1 := by
  obtain ⟨⟨p, hp, hpx⟩, q, hq, hqx⟩ := x.2
  choose s hs using hp
  choose t ht using hq
  obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff q p).1 (hqx.trans hpx.symm)
  refine ⟨σ, s, t ∘ σ, fun i => ?_, by rw [funext hs, hpx]⟩
  rw [hs, hσ, Function.comp_apply, Function.comp_apply, ht]

/-- The sign of a crossing of two circles of a diagram is `1` or `-1`. -/
theorem crossingSign_eq {D : PointedDiagram} {i j : Fin D.d} {s t : Circle}
    (h : D.lower i s = D.upper j t) :
    crossingSign (D.lower i) (D.upper j) s t = 1 ∨
      crossingSign (D.lower i) (D.upper j) s t = -1 := by
  rcases (D.transverse i j s t h).lt_or_gt with h | h
  · exact Or.inr (by rw [crossingSign, sign_neg h]; rfl)
  · exact Or.inl (by rw [crossingSign, sign_pos h]; rfl)

/-- The local intersection number is `1` or `-1`. -/
theorem localIntersectionNumber_eq_one_or (D : PointedDiagram) (x : D.Generator) :
    localIntersectionNumber D x = 1 ∨ localIntersectionNumber D x = -1 := by
  obtain ⟨σ, s, t, h, hx⟩ := exists_matching x
  rw [← Int.isUnit_iff, localIntersectionNumber_eq h hx]
  exact (Units.isUnit _).mul (IsUnit.prod_univ_iff.2 fun i =>
    Int.isUnit_iff.2 (crossingSign_eq (h i)))

/-! ### The frame of the two tori -/

/-- The coordinates of the vectors `a i` at the `i`-th point and `b j` at the point that `σ` sends
to `j`: the real parts at all points, then the imaginary parts. -/
def frame {d : ℕ} (σ : Equiv.Perm (Fin d)) (a b : Fin d → ℂ) :
    Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ := fun r c =>
  ![if r.2 = c.2 then ![(a r.2).re, (a r.2).im] c.1 else 0,
    if r.2 = σ c.2 then ![(b r.2).re, (b r.2).im] c.1 else 0] r.1

/-- The determinant of the frame. -/
theorem det_frame {d : ℕ} (σ : Equiv.Perm (Fin d)) (a b : Fin d → ℂ) :
    (frame σ a b).det = (Equiv.Perm.sign σ : ℤ) * ∏ i, ((starRingEnd ℂ) (a i) * b (σ i)).im := by
  have key : frame σ a b = (Matrix.blockDiagonal fun k : Fin d =>
      !![(a k).re, (a k).im; (b (σ k)).re, (b (σ k)).im]).submatrix
        (Equiv.prodCongrRight ![1, σ.symm]) id := by
    ext ⟨r, i⟩ ⟨c, k⟩
    fin_cases r
    · by_cases h : i = k
      · subst h
        fin_cases c <;> simp [frame]
      · simp [frame, h, Matrix.blockDiagonal_apply]
    · by_cases h : i = σ k
      · subst h
        fin_cases c <;> simp [frame]
      · have h' : σ.symm i ≠ k := fun h' => h (by rw [← h', Equiv.apply_symm_apply])
        simp [frame, h, h', Matrix.blockDiagonal_apply]
  rw [key, Matrix.det_permute, Equiv.Perm.sign_prodCongrRight, Matrix.det_blockDiagonal]
  simp [Matrix.det_fin_two, sub_eq_add_neg]

/-- **The local intersection number of the two tori**: it is the sign of the determinant of the
frame of the velocities of `T_α`, then of `T_β`. -/
theorem localIntersectionNumber_eq_sign_det {D : PointedDiagram} {x : D.Generator}
    {σ : Equiv.Perm (Fin D.d)} {s t : Fin D.d → Circle}
    (h : ∀ i, D.lower i (s i) = D.upper (σ i) (t i))
    (hx : SymmetricProductSpace.mk (fun i => D.lower i (s i)) = x.1) :
    localIntersectionNumber D x = SignType.sign (frame σ (fun i => velocity (D.lower i) (s i))
      fun j => velocity (D.upper j) (t (σ.symm j))).det := by
  rw [localIntersectionNumber_eq h hx, det_frame, sign_mul, SignType.coe_mul]
  congr 1
  · rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  · simp only [Equiv.symm_apply_apply]
    exact (map_prod ((SignType.castHom (α := ℤ)).comp (signHom (α := ℝ))) _ _).symm

/-! ### Examples -/

/-- At a state of a grid diagram the number is the sign of the permutation. -/
theorem localIntersectionNumber_gridDiagram {n : ℕ} (G : _root_.Grid.Diagram n) (hn : n ≠ 0)
    (x : _root_.Grid.State n) :
    localIntersectionNumber (Grid.torusDiagram G hn) (Grid.gridGenerators n x) =
      Equiv.Perm.sign x := by
  refine (localIntersectionNumber_eq (D := Grid.torusDiagram G hn) (σ := x.symm)
    (s := fun j => Grid.gridAngle n (x.symm j : Fin n)) (t := fun j => Grid.gridAngle n (j : Fin n))
    (fun j => rfl) ?_).trans ?_
  · rw [Grid.coe_gridGenerators]
    refine ((SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨x.symm, funext fun j => ?_⟩).symm
    simp [Grid.stateTuple, Grid.torusDiagram, Grid.horizontal, Grid.gridPoint]
  · rw [Finset.prod_eq_one fun j _ => ?_, mul_one]
    · exact congrArg (fun u : ℤˣ => (u : ℤ)) (Equiv.Perm.sign_symm x)
    · have h1 (i j : Fin n) (s t : Circle) :
          crossingSign (Grid.horizontal n i) (Grid.vertical n j) s t = 1 := by
        simp [crossingSign, Grid.velocity_horizontal, Grid.velocity_vertical]
      exact h1 j (x.symm j) _ _

/-- Every generator of the standard diagram of a lens space has the number `1`. -/
theorem localIntersectionNumber_lensDiagram {p : ℕ} {q : ℤ} (hp : p ≠ 0)
    (hq : IsCoprime (p : ℤ) q) (x : (lensDiagram p q hp hq).Generator) :
    localIntersectionNumber _ x = 1 := by
  obtain ⟨σ, s, t, h, hx⟩ := exists_matching x
  rw [localIntersectionNumber_eq h hx]
  have h1 (i j : Fin (lensDiagram p q hp hq).d) (s t : Circle) :
      crossingSign ((lensDiagram p q hp hq).lower i) ((lensDiagram p q hp hq).upper j) s t = 1 := by
    have hl : velocity ((lensDiagram p q hp hq).lower i) s = 1 :=
      TorusCircles.velocity_meridianCurve 1 i s
    have hu : velocity ((lensDiagram p q hp hq).upper j) t = ((-q : ℤ) : ℂ) + (p : ℤ) * Complex.I :=
      TorusCurve.velocity_straight _ _ t
    rw [crossingSign, hl, hu, sign_pos]
    · rfl
    · simpa using Nat.pos_of_ne_zero hp
  rw [Finset.prod_eq_one fun i _ => h1 i (σ i) _ _, mul_one]
  exact congrArg (fun σ : Equiv.Perm (Fin 1) => ((Equiv.Perm.sign σ : ℤˣ) : ℤ))
    (Subsingleton.elim (α := Equiv.Perm (Fin 1)) σ 1)

/-- The signs of the three crossings of the diagram of the three-sphere with three crossings: `-1`
at `(0, 0)`, and `1` at `(π/2, π/2)` and `(-π/2, -π/2)`. -/
theorem localIntersectionNumber_threeCrossingDiagram (x : threeCrossingDiagram.Generator) (r : ℝ)
    (hr : r = 0 ∨ r = π / 2 ∨ r = -(π / 2))
    (hx : SymmetricProductSpace.mk (fun _ => AngleTorus.mk (Circle.exp r) (Circle.exp r)) = x.1) :
    localIntersectionNumber _ x = if r = 0 then -1 else 1 := by
  have hw : Circle.exp (π / 2 * ((Circle.exp r : Circle) : ℂ).im) = Circle.exp r := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    rcases hr with rfl | rfl | rfl <;> simp
  refine (localIntersectionNumber_eq (D := threeCrossingDiagram) (σ := 1)
    (s := fun _ => Circle.exp r) (t := fun _ => Circle.exp r) (fun i => ?_) ?_).trans ?_
  · exact Prod.ext hw.symm hw
  · rw [← hx]
    exact congrArg SymmetricProductSpace.mk (funext fun _ => Prod.ext rfl hw)
  · refine (congrArg₂ (· * ·) (congrArg (fun σ : ℤˣ => (σ : ℤ)) Equiv.Perm.sign_one)
      (Fin.prod_univ_one _)).trans ((one_mul _).trans ?_)
    change ((SignType.sign ((starRingEnd ℂ) (velocity (fun u : Circle => AngleTorus.mk u
      (Circle.exp (π / 2 * (u : ℂ).im))) (Circle.exp r)) * velocity (fun u : Circle =>
        AngleTorus.mk (Circle.exp (π / 2 * (u : ℂ).im)) u) (Circle.exp r)).im : SignType) : ℤ) = _
    have him (a : ℝ) : ((starRingEnd ℂ) (1 + a * Complex.I) * (a + Complex.I)).im = 1 - a * a := by
      simp [sub_eq_add_neg]
    rw [TorusCurve.velocity_wave, TorusCurve.velocity_wave_snd, him]
    have h3 := Real.pi_gt_three
    rcases hr with rfl | rfl | rfl
    · rw [if_pos rfl, sign_neg]
      · rfl
      · rw [Real.cos_zero]
        nlinarith
    · rw [if_neg (by positivity), sign_pos]
      · rfl
      · simp
    · rw [if_neg (by linarith), sign_pos]
      · rfl
      · simp

end Published3.LocalIntersectionSanity
