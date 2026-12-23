import Canon.Jacobi.GaussianIntegral
import Canon.Jacobi.WheelDiagram
import Canon.Lemmas.Jacobi.VertexFree
import Canon.Published2.JacobiDiagram.HomogeneousPart
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.DirectSum.Decomposition

/-!
# Tests for the homogeneous parts of a combination of Jacobi diagrams

The part of degree `d` runs through the combinations of diagrams of degree `d`, the parts of an
element are its only homogeneous summands of the given degrees, almost all of them vanish and they
add up to the element.  They are the components for any decomposition, in Mathlib's sense, of the
space of diagrams by the degree.  The product of coloured open diagrams adds the degrees.  For a
strut `s`, which is not zero, the parts of `1 + s + s²` of the degrees one and two are `s` and `s²`.
The part of degree two of the sum of a strut and of the wheel with two spokes is the wheel.
-/

namespace Published2.JacobiDiagram.HomogeneousPartSanity

open Jacobi TangleSpace

variable {k : Type*} [CommRing k] {S : Type} {κ : S → SiteKind}

/-- The part of degree `d` of an element that is homogeneous of degree `d` is the element. -/
theorem homogeneousPart_eq_self {d : ℕ} {x : TangleSpace k κ} (hx : x ∈ degreePart k κ d) :
    homogeneousPart k κ d x = x :=
  degreeComponent_of_mem k κ hx

/-- An element that is homogeneous of degree `e` has no part of another degree. -/
theorem homogeneousPart_eq_zero {d e : ℕ} (h : e ≠ d) {x : TangleSpace k κ}
    (hx : x ∈ degreePart k κ e) : homogeneousPart k κ d x = 0 :=
  degreeComponent_of_mem_of_ne k κ h hx

/-- The values are the combinations of diagrams of degree `d`. -/
theorem range_homogeneousPart (k : Type) [CommRing k] {S : Type} (κ : S → SiteKind) (d : ℕ) :
    LinearMap.range (homogeneousPart k κ d) = degreePart k κ d := by
  refine le_antisymm ?_ fun x hx => ⟨x, homogeneousPart_eq_self hx⟩
  rintro _ ⟨x, rfl⟩
  exact degreeComponent_mem k κ d x

/-- The part of degree `d` of a sum of homogeneous elements of different degrees is the summand of
degree `d`. -/
theorem homogeneousPart_sum (s : Finset ℕ) (y : ℕ → TangleSpace k κ)
    (hy : ∀ i ∈ s, y i ∈ degreePart k κ i) {d : ℕ} (hd : d ∈ s) :
    homogeneousPart k κ d (∑ i ∈ s, y i) = y d := by
  rw [map_sum, Finset.sum_eq_single_of_mem d hd fun i hi h => homogeneousPart_eq_zero h (hy i hi),
    homogeneousPart_eq_self (hy d hd)]

/-- An element has only finitely many parts that are not zero. -/
theorem finite_support (x : TangleSpace k κ) :
    (Function.support fun d => homogeneousPart k κ d x).Finite := by
  induction x using TangleSpace.induction_on with
  | h0 => simp
  | hof D =>
    refine (Set.finite_singleton D.degree).subset fun d hd => ?_
    by_contra h
    exact hd (homogeneousPart_eq_zero (fun h' => h h'.symm) (of_mem_degreePart k κ D))
  | hadd x y hx hy =>
    refine (hx.union hy).subset ?_
    simpa only [map_add] using Function.support_add (fun d => homogeneousPart k κ d x)
      fun d => homogeneousPart k κ d y
  | hsmul r x hx =>
    refine hx.subset fun d hd h => hd ?_
    simp only [map_smul] at h ⊢
    rw [h, smul_zero]

/-- The parts of an element add up to the element. -/
theorem finsum_homogeneousPart (x : TangleSpace k κ) : ∑ᶠ d, homogeneousPart k κ d x = x := by
  induction x using TangleSpace.induction_on with
  | h0 => simp
  | hof D =>
    rw [finsum_eq_single _ D.degree fun d h =>
      homogeneousPart_eq_zero h.symm (of_mem_degreePart k κ D)]
    exact homogeneousPart_eq_self (of_mem_degreePart k κ D)
  | hadd x y hx hy =>
    simp only [map_add]
    rw [finsum_add_distrib (finite_support x) (finite_support y), hx, hy]
  | hsmul r x hx =>
    simp only [map_smul]
    rw [← smul_finsum' r (finite_support x), hx]

/-- The parts are the components for Mathlib's decompositions of the space by the degree. -/
theorem homogeneousPart_eq_decompose [DirectSum.Decomposition (degreePart k κ)] (d : ℕ)
    (x : TangleSpace k κ) :
    homogeneousPart k κ d x = DirectSum.decompose (degreePart k κ) x d := by
  classical
  have hmem : ∀ i, (DirectSum.decompose (degreePart k κ) x i : TangleSpace k κ) ∈
      degreePart k κ i := fun i => SetLike.coe_mem _
  conv_lhs => rw [← DirectSum.sum_support_decompose (degreePart k κ) x, map_sum]
  rw [Finset.sum_eq_single d (fun i _ h => homogeneousPart_eq_zero h (hmem i)) fun h => ?_,
    homogeneousPart_eq_self (hmem d)]
  rw [DFinsupp.notMem_support_iff.mp h, ZeroMemClass.coe_zero, map_zero]

/-- The part of degree `n` of a product of coloured open diagrams is the sum of the products of
the parts whose degrees add up to `n`. -/
theorem homogeneousPart_mul {p : ℕ} (n : ℕ) (a b : TangleSpace k (colourKinds p)) :
    homogeneousPart k (colourKinds p) n (a * b) =
      ∑ ij ∈ Finset.antidiagonal n, homogeneousPart k (colourKinds p) ij.1 a *
        homogeneousPart k (colourKinds p) ij.2 b := by
  induction a using TangleSpace.induction_on with
  | h0 => simp
  | hadd x y hx hy => simp only [add_mul, map_add, hx, hy, Finset.sum_add_distrib]
  | hsmul r x hx => simp only [smul_mul_assoc, map_smul, hx, Finset.smul_sum]
  | hof D =>
    induction b using TangleSpace.induction_on with
    | h0 => simp
    | hadd x y hx hy => simp only [mul_add, map_add, hx, hy, Finset.sum_add_distrib]
    | hsmul r x hx => simp only [mul_smul_comm, map_smul, hx, Finset.smul_sum]
    | hof E =>
      have hD := of_mem_degreePart k (colourKinds p) D
      have hE := of_mem_degreePart k (colourKinds p) E
      have hDE := SetLike.mul_mem_graded hD hE
      by_cases h : D.degree + E.degree = n
      · rw [Finset.sum_eq_single_of_mem (D.degree, E.degree) (Finset.mem_antidiagonal.mpr h),
          homogeneousPart_eq_self hD, homogeneousPart_eq_self hE, homogeneousPart_eq_self (h ▸ hDE)]
        rintro ⟨i, j⟩ _ hij
        by_cases hi : D.degree = i
        · rw [homogeneousPart_eq_zero (fun hj => hij (by rw [hi, hj])) hE, mul_zero]
        · rw [homogeneousPart_eq_zero hi hD, zero_mul]
      · rw [homogeneousPart_eq_zero h hDE, Finset.sum_eq_zero]
        rintro ⟨i, j⟩ hij
        by_cases hi : D.degree = i
        · rw [homogeneousPart_eq_zero (fun hj => h (by
            rw [hi, hj]; exact Finset.mem_antidiagonal.mp hij)) hE, mul_zero]
        · rw [homogeneousPart_eq_zero hi hD, zero_mul]

/-- The value on the class of a diagram. -/
theorem homogeneousPart_of (d : ℕ) (D : TangleDiagram S) :
    homogeneousPart k κ d (of k κ D) = if D.degree = d then of k κ D else 0 :=
  degreeComponent_of k κ d D

/-- The term of degree two of the sum of a strut and of the wheel with two spokes, for diagrams
without colours, is the wheel. -/
theorem homogeneousPart_two_strut_add_wheel :
    homogeneousPart ℚ (fun _ : Unit => SiteKind.asterisk) 2
      (of ℚ _ SmallDiagram.strut + wheel ℚ 2) = wheel ℚ 2 := by
  rw [map_add, homogeneousPart_of, if_neg (by decide), zero_add]
  exact homogeneousPart_eq_self (wheel_mem_degreePart ℚ 2)

/-! ### A strut with ends of two colours -/

/-- For the strut `s` with ends of the colours `x` and `y`, the part of degree one of `1 + s + s²`
is `s`. -/
theorem homogeneousPart_one_strut {p : ℕ} (x y : Colour p) :
    homogeneousPart k (colourKinds p) 1
      (1 + colouredStrut k x y + colouredStrut k x y * colouredStrut k x y) =
        colouredStrut k x y := by
  have h1 := colouredStrut_mem_degreePart k x y
  have h0 := SetLike.one_mem_graded (degreePart k (colourKinds p))
  have h2 := SetLike.mul_mem_graded h1 h1
  rw [map_add, map_add, homogeneousPart_eq_self h1, homogeneousPart_eq_zero zero_ne_one h0,
    homogeneousPart_eq_zero (by decide) h2, zero_add, add_zero]

/-- The part of degree two of `1 + s + s²` is `s²`. -/
theorem homogeneousPart_two_strut {p : ℕ} (x y : Colour p) :
    homogeneousPart k (colourKinds p) 2
      (1 + colouredStrut k x y + colouredStrut k x y * colouredStrut k x y) =
        colouredStrut k x y * colouredStrut k x y := by
  have h1 := colouredStrut_mem_degreePart k x y
  have h0 := SetLike.one_mem_graded (degreePart k (colourKinds p))
  have h2 := SetLike.mul_mem_graded h1 h1
  rw [map_add, map_add, homogeneousPart_eq_zero (by decide) h1,
    homogeneousPart_eq_zero (by decide) h0, zero_add, zero_add]
  exact homogeneousPart_eq_self h2

/-- A strut is not zero. -/
theorem colouredStrut_ne_zero [Nontrivial k] {p : ℕ} (x y : Colour p) : colouredStrut k x y ≠ 0 :=
  of_ne_zero_of_card_eq_zero k _ _ rfl

end Published2.JacobiDiagram.HomogeneousPartSanity
