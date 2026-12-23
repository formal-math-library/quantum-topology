import Canon.PlanarAlgebra.AnnularTL.Witnesses.Eigenvector

/-!
# Vectors of positive lowest weight with three colours

A colouring of a circle in which neighbouring points have different colours is killed by every
diagram with a curve returning to the inner circle. For three colours the difference of `0102`
and `0201` is such a vector at `[2]`, and the rotation by two points changes its sign: it spans a
representation at loop value three of lowest weight two. In the same way three colourings of six
points give vectors at `[3]` on which the rotation is any cube root of unity.
-/

namespace AnnularTL.Witnesses

open Sum

/-- Neighbouring points, also across the period, have different colours. -/
def IsProper {n d : ℕ} (f : Fin n → Fin d) : Prop :=
  ∀ u : Point n, f u.2 ≠ f (u.shift 1).2

/-- A proper colouring is killed by every diagram in which some curve returns to the inner
circle. -/
theorem spinMatrix_eq_zero_of_isProper {n p d : ℕ} (D : Diagram n p) (h : D.throughCount ≠ n)
    {f : Fin n → Fin d} (hf : IsProper f) (g : Fin p → Fin d) : spinMatrix d D g f = 0 := by
  obtain ⟨u, hu⟩ := D.exists_arc_eq_shift_one_of_throughCount_ne h
  refine if_neg fun hk => hf u ?_
  have h1 := Winding.arc_lift D u.1 (Sum.inl u.2)
  rw [show (Winding.lift u.1 (Sum.inl u.2) : Boundary n p) = Sum.inl u from rfl, hu] at h1
  have h2 : (Winding.wind D (Sum.inl u.2)).1 = Sum.inl (u.shift 1).2 := by
    have h3 := congrArg Winding.split h1
    rw [Winding.split_lift] at h3
    exact (congrArg Prod.fst h3).symm
  have h4 := hk (Sum.inl u.2)
  rw [h2] at h4
  exact h4.symm

/-- The colouring `0102` of four points. -/
def colA : Fin 4 → Fin 3 := ![0, 1, 0, 2]

/-- The colouring `0201` of four points, `0102` moved by two points. -/
def colB : Fin 4 → Fin 3 := ![0, 2, 0, 1]

/-- Colourings of four points whose cyclic neighbours differ are proper. -/
theorem isProper_four {f : Fin 4 → Fin 3} (h : ∀ i : Fin 4, f i ≠ f (i + 1)) : IsProper f := by
  rintro ⟨q, i⟩ e
  refine h i (e.trans (congrArg f ?_))
  apply Fin.ext
  fin_cases i <;> simp [Point.shift, Point.pos] <;> omega

/-- The three-coloured spin representation of the shaded category. -/
noncomputable def spinThree : ShadedRep.{0} ((3 : ℕ) : ℝ) :=
  spinRep ShadedObj.size _ 3

/-- The vector `0102 - 0201` at `[2]`. -/
noncomputable def signVector : spinThree.space (.marked 2) :=
  EuclideanSpace.single colA (1 : ℂ) - EuclideanSpace.single colB (1 : ℂ)

/-- The components of the image of a difference of two colourings under a matrix. -/
theorem toEuclideanLin_single_sub {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (M : Matrix κ ι ℂ) (a b : ι) (g : κ) :
    (Matrix.toEuclideanLin M
      (EuclideanSpace.single a (1 : ℂ) - EuclideanSpace.single b (1 : ℂ))).ofLp g =
      M g a - M g b := by
  simp [Matrix.toEuclideanLin_apply, Matrix.mulVec_sub]

/-- The components of an image of the vector. -/
theorem map_signVector_apply {y : ShadedObj} (D : ShadedDiagram (.marked 2) y)
    (g : Fin y.size → Fin 3) :
    (spinThree.map D signVector).ofLp g =
      spinMatrix 3 D.1 g colA - spinMatrix 3 D.1 g colB :=
  toEuclideanLin_single_sub (spinMatrix 3 D.1) colA colB g

/-- The vector is not zero. -/
theorem signVector_ne_zero : signVector ≠ 0 := by
  intro h
  have h' := congrArg (fun v : EuclideanSpace ℂ (Fin 4 → Fin 3) => v colA) h
  simp [signVector, show colA ≠ colB from by decide] at h'
  exact one_ne_zero h'

/-- Diagrams with a curve returning to the inner circle kill the vector. -/
theorem map_signVector_eq_zero {y : ShadedObj} (D : ShadedDiagram (.marked 2) y)
    (h : D.1.throughCount ≠ 4) : spinThree.map D signVector = 0 := by
  refine PiLp.ext fun g => ?_
  rw [map_signVector_apply, spinMatrix_eq_zero_of_isProper D.1 h (isProper_four (by decide)),
    spinMatrix_eq_zero_of_isProper D.1 h (isProper_four (by decide)), sub_zero]
  rfl

/-- The rotation by two points changes the sign of the vector. -/
theorem map_rho_signVector : spinThree.map (ShadedDiagram.rho 2) signVector = -signVector := by
  have key : ∀ f g : Fin 4 → Fin 3,
      Keeps (Winding.wind (Diagram.rotation 4 2)) (Sum.elim f g) ↔ g = fun i => f (i + 2) := by
    intro f g
    constructor
    · intro h
      funext i
      have := h (Sum.inr i)
      fin_cases i <;> exact this.symm
    · rintro rfl (i | i) <;> fin_cases i <;> rfl
  have hA : (fun i => colA (i + 2)) = colB := by decide
  have hB : (fun i => colB (i + 2)) = colA := by decide
  have hg : ∀ g : Fin 4 → Fin 3,
      spinMatrix 3 (Diagram.rotation 4 2) g colA - spinMatrix 3 (Diagram.rotation 4 2) g colB =
        (-(EuclideanSpace.single colA (1 : ℂ) - EuclideanSpace.single colB (1 : ℂ)) :
          EuclideanSpace ℂ (Fin 4 → Fin 3)).ofLp g := by
    intro g
    classical
    simp only [spinMatrix, key, hA, hB, show (Diagram.rotation 4 2).loops = 0 from rfl, pow_zero]
    simp [Pi.single_apply]
  exact PiLp.ext fun g => (map_signVector_apply _ g).trans (hg g)

/-- The representation at loop value three spanned above the vector. -/
noncomputable def signTwoRep : ShadedRep.{0} ((3 : ℕ) : ℝ) :=
  eigenRep spinThree 2 (-1)

/-- The vector lies in the representation. -/
theorem signVector_mem : signVector ∈ carried spinThree (eigenPart spinThree 2 (-1)) (.marked 2) :=
  mem_carried_eigenPart (fun D h => map_signVector_eq_zero D h)
    (map_rho_signVector.trans (neg_one_smul ℂ signVector).symm)

/-- The representation has lowest weight two. -/
theorem hasLowestWeight_signTwoRep : signTwoRep.HasLowestWeight 2 :=
  hasLowestWeight_eigenRep signVector_mem signVector_ne_zero

/-- The rotation acts on the lowest weight vectors as `-1`. -/
theorem map_rho_signTwoRep (v : signTwoRep.space (.marked 2)) :
    signTwoRep.map (ShadedDiagram.rho 2) v = (-1 : ℂ) • v :=
  map_rho_eigenRep v

/-- The components of the image of a combination of three colourings under a matrix. -/
theorem toEuclideanLin_single_add {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (M : Matrix κ ι ℂ) (a b c : ι) (r t : ℂ) (g : κ) :
    (Matrix.toEuclideanLin M (EuclideanSpace.single a (1 : ℂ) + r • EuclideanSpace.single b 1 +
      t • EuclideanSpace.single c 1)).ofLp g = M g a + r * M g b + t * M g c := by
  simp [Matrix.toEuclideanLin_apply, Matrix.mulVec_add, Matrix.mulVec_smul]

/-- The colourings `010212`, `120102` and `021201` of six points, each moved by two points to
give the next. -/
def cubicColour : Fin 3 → Fin 6 → Fin 3 :=
  ![![0, 1, 0, 2, 1, 2], ![1, 2, 0, 1, 0, 2], ![0, 2, 1, 2, 0, 1]]

/-- Colourings of six points whose cyclic neighbours differ are proper. -/
theorem isProper_six {f : Fin 6 → Fin 3} (h : ∀ i : Fin 6, f i ≠ f (i + 1)) : IsProper f := by
  rintro ⟨q, i⟩ e
  refine h i (e.trans (congrArg f ?_))
  apply Fin.ext
  fin_cases i <;> simp [Point.shift, Point.pos] <;> omega

/-- The sum of the three colourings with the coefficients `1`, `ω²`, `ω` at `[3]`. -/
noncomputable def cubicVector (ω : ℂ) : spinThree.space (.marked 3) :=
  (EuclideanSpace.single (cubicColour 0) (1 : ℂ) + ω ^ 2 • EuclideanSpace.single (cubicColour 1) 1 +
    ω • EuclideanSpace.single (cubicColour 2) 1 : EuclideanSpace ℂ (Fin 6 → Fin 3))

/-- The components of an image of the vector. -/
theorem map_cubicVector_apply (ω : ℂ) {y : ShadedObj} (D : ShadedDiagram (.marked 3) y)
    (g : Fin y.size → Fin 3) :
    (spinThree.map D (cubicVector ω)).ofLp g = spinMatrix 3 D.1 g (cubicColour 0) +
      ω ^ 2 * spinMatrix 3 D.1 g (cubicColour 1) + ω * spinMatrix 3 D.1 g (cubicColour 2) := by
  exact toEuclideanLin_single_add (spinMatrix 3 D.1) _ _ _ _ _ g

/-- The rotation by two points multiplies the vector by `ω` when `ω ^ 3 = 1`. -/
theorem map_rho_cubicVector {ω : ℂ} (hω : ω ^ 3 = 1) :
    spinThree.map (ShadedDiagram.rho 3) (cubicVector ω) = ω • cubicVector ω := by
  have key : ∀ f g : Fin 6 → Fin 3,
      Keeps (Winding.wind (Diagram.rotation 6 2)) (Sum.elim f g) ↔ g = fun i => f (i + 4) := by
    intro f g
    constructor
    · intro h
      funext i
      have := h (Sum.inr i)
      fin_cases i <;> exact this.symm
    · rintro rfl (i | i) <;> fin_cases i <;> rfl
  have h0 : (fun i => cubicColour 0 (i + 4)) = cubicColour 1 := by decide
  have h1 : (fun i => cubicColour 1 (i + 4)) = cubicColour 2 := by decide
  have h2 : (fun i => cubicColour 2 (i + 4)) = cubicColour 0 := by decide
  have hg : ∀ g : Fin 6 → Fin 3,
      spinMatrix 3 (Diagram.rotation 6 2) g (cubicColour 0) +
          ω ^ 2 * spinMatrix 3 (Diagram.rotation 6 2) g (cubicColour 1) +
          ω * spinMatrix 3 (Diagram.rotation 6 2) g (cubicColour 2) =
        (ω • (EuclideanSpace.single (cubicColour 0) (1 : ℂ) +
          ω ^ 2 • EuclideanSpace.single (cubicColour 1) (1 : ℂ) +
            ω • EuclideanSpace.single (cubicColour 2) (1 : ℂ)) :
          EuclideanSpace ℂ (Fin 6 → Fin 3)).ofLp g := by
    intro g
    classical
    simp only [spinMatrix, key, h0, h1, h2, show (Diagram.rotation 6 2).loops = 0 from rfl,
      pow_zero]
    simp [Pi.single_apply]
    have d01 : cubicColour 0 ≠ cubicColour 1 := by decide
    have d02 : cubicColour 0 ≠ cubicColour 2 := by decide
    have d12 : cubicColour 1 ≠ cubicColour 2 := by decide
    split_ifs <;> first
      | (exfalso; simp_all; done)
      | linear_combination (-1 : ℂ) * hω
      | ring
  exact PiLp.ext fun g => (map_cubicVector_apply ω _ g).trans (hg g)

/-- The vector is not zero. -/
theorem cubicVector_ne_zero (ω : ℂ) : cubicVector ω ≠ 0 := by
  intro h
  have h' := congrArg (fun v : EuclideanSpace ℂ (Fin 6 → Fin 3) => v (cubicColour 0)) h
  simp [cubicVector, show cubicColour 0 ≠ cubicColour 1 from by decide,
    show cubicColour 0 ≠ cubicColour 2 from by decide] at h'
  exact one_ne_zero h'

/-- The vector lies in the part of the representation above it. -/
theorem cubicVector_mem {ω : ℂ} (hω : ω ^ 3 = 1) :
    cubicVector ω ∈ carried spinThree (eigenPart spinThree 3 ω) (.marked 3) := by
  refine mem_carried_eigenPart (fun D h => PiLp.ext fun g => ?_) (map_rho_cubicVector hω)
  have hp : ∀ j, IsProper (cubicColour j) := fun j => isProper_six (by fin_cases j <;> decide)
  rw [map_cubicVector_apply, spinMatrix_eq_zero_of_isProper D.1 h (hp 0),
    spinMatrix_eq_zero_of_isProper D.1 h (hp 1), spinMatrix_eq_zero_of_isProper D.1 h (hp 2),
    mul_zero, mul_zero, add_zero, add_zero]
  rfl

end AnnularTL.Witnesses
