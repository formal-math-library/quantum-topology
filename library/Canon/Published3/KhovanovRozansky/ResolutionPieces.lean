/-
The factorizations of resolved crossings, their tensor products and the splitting of a circle.
-/
import Canon.KhovanovRozansky.ClosedGraph
import Canon.Lemmas.MatrixFactorization.BasisIso

/-!
# The pieces of the factorization of a resolution

Khovanov and Rozansky attach to a resolution of a link diagram a tensor product of factorizations:
one for every crossing, itself the tensor product of two Koszul factorizations of rank one, and one
factorization with zero differential for every circle without marks.

## Main definitions

* `Published3.KhovanovRozansky.crossingFactorization`: the factorization of a resolved crossing.
* `Published3.KhovanovRozansky.tensorProduct`: the tensor product of a list of factorizations.
* `Published3.KhovanovRozansky.resolutionFactorization`: the factorization of a resolution.
* `Published3.KhovanovRozansky.circleSplitting`: the factorization of a circle as a direct sum of
  factorizations of rank one.
-/

open CategoryTheory MatrixFactorization

namespace Published3.KhovanovRozansky

open _root_.KhovanovRozansky

section Pairs

variable {A : Type*} [CommRing A]

/-- The two pairs `(a, b)` of polynomials of a resolved crossing. The strands leave the crossing at
the marks `x₁`, `x₂` and arrive at `x₃`, `x₄`. If `wide` is true, the crossing is replaced by a wide
edge, and the pairs are `(u₁, x₁ + x₂ - x₃ - x₄)` and `(u₂, x₁ x₂ - x₃ x₄)`. Otherwise it is
replaced by two arcs, from `x₄` to `x₁` and from `x₃` to `x₂`, and the pairs are `(π₁₄, x₁ - x₄)`
and `(π₂₃, x₂ - x₃)`. -/
noncomputable def crossingPairs (n : ℕ) (wide : Bool) (x₁ x₂ x₃ x₄ : A) : Fin 2 → A × A :=
  bif wide then
    ![(wideEdgeU₁ n x₁ x₂ x₃ x₄, x₁ + x₂ - x₃ - x₄), (wideEdgeU₂ n x₁ x₂ x₃ x₄, x₁ * x₂ - x₃ * x₄)]
  else ![(arcPoly n x₁ x₄, x₁ - x₄), (arcPoly n x₂ x₃, x₂ - x₃)]

/-- The products of the two pairs add up to the potential of the crossing. -/
theorem crossingPairs_potential (n : ℕ) (wide : Bool) (x₁ x₂ x₃ x₄ : A) :
    (crossingPairs n wide x₁ x₂ x₃ x₄ 0).1 * (crossingPairs n wide x₁ x₂ x₃ x₄ 0).2 +
        (crossingPairs n wide x₁ x₂ x₃ x₄ 1).1 * (crossingPairs n wide x₁ x₂ x₃ x₄ 1).2 =
      x₁ ^ (n + 1) + x₂ ^ (n + 1) - x₃ ^ (n + 1) - x₄ ^ (n + 1) := by
  cases wide
  · simp only [crossingPairs, cond_false, Matrix.cons_val_zero, Matrix.cons_val_one,
      arcPoly_mul_sub]
    ring
  · simpa [crossingPairs] using wideEdge_potential n x₁ x₂ x₃ x₄

end Pairs

variable {ι : Type}

/-- The degrees of the first entries of the two pairs of a resolved crossing. -/
def crossingDegree (n : ℕ) (wide : Bool) : Fin 2 → ℤ :=
  bif wide then ![2 * n, 2 * n - 2] else ![2 * n, 2 * n]

/-- The entries of the pairs of a resolved crossing are homogeneous. -/
theorem hasDegree_crossingPairs (n : ℕ) (wide : Bool) (i₁ i₂ i₃ i₄ : ι) (j : Fin 2) :
    HasDegree (crossingPairs n wide (MvPolynomial.X i₁ : MvPolynomial ι ℚ) (MvPolynomial.X i₂)
        (MvPolynomial.X i₃) (MvPolynomial.X i₄) j).1 (crossingDegree n wide j) ∧
      HasDegree (crossingPairs n wide (MvPolynomial.X i₁ : MvPolynomial ι ℚ) (MvPolynomial.X i₂)
        (MvPolynomial.X i₃) (MvPolynomial.X i₄) j).2 (2 * (n + 1) - crossingDegree n wide j) := by
  have hx : ∀ i : ι, HasDegree (MvPolynomial.X i : MvPolynomial ι ℚ) 2 := HasDegree.X
  cases wide <;> fin_cases j
  · exact ⟨hasDegree_arcPoly n (hx i₁) (hx i₄),
      ((hx i₁).sub (hx i₄)).congr (by simp [crossingDegree]; ring)⟩
  · exact ⟨hasDegree_arcPoly n (hx i₂) (hx i₃),
      ((hx i₂).sub (hx i₃)).congr (by simp [crossingDegree]; ring)⟩
  · exact ⟨hasDegree_wideEdgeU₁ n i₁ i₂ i₃ i₄,
      ((((hx i₁).add (hx i₂)).sub (hx i₃)).sub (hx i₄)).congr (by simp [crossingDegree]; ring)⟩
  · exact ⟨hasDegree_wideEdgeU₂ n i₁ i₂ i₃ i₄,
      (((hx i₁).mul (hx i₂)).sub ((hx i₃).mul (hx i₄))).congr (by simp [crossingDegree]; ring)⟩

/-- The graded factorization of a resolved crossing. The strands leave the crossing at the marks
`i₁`, `i₂` and arrive at `i₃`, `i₄`. If `wide` is true, the crossing is replaced by a wide edge, and
this is its factorization `{(u₁, u₂), (x₁ + x₂ - x₃ - x₄, x₁ x₂ - x₃ x₄)}{-1}`, the tensor product
of two Koszul factorizations of rank one with the grading shifted down by `1`. Otherwise the
crossing is replaced by two arcs, from `i₄` to `i₁` and from `i₃` to `i₂`, and this is the tensor
product of their factorizations `L^1_4` and `L^2_3`.

See more: khovanov-rozansky-matrix-factorizations-i p.49
See more: khovanov-rozansky-matrix-factorizations-i p.50 -/
noncomputable def crossingFactorization (n : ℕ) (wide : Bool) (i₁ i₂ i₃ i₄ : ι) :
    GradedFactorization ι n (crossingPotential n i₁ i₂ i₃ i₄) :=
  let p := crossingPairs n wide (MvPolynomial.X i₁ : MvPolynomial ι ℚ) (MvPolynomial.X i₂)
    (MvPolynomial.X i₃) (MvPolynomial.X i₄)
  let K (j : Fin 2) : GradedFactorization ι n ((p j).1 * (p j).2) :=
    koszul n (p j).1 (p j).2 (crossingDegree n wide j)
      (hasDegree_crossingPairs n wide i₁ i₂ i₃ i₄ j).1
      (hasDegree_crossingPairs n wide i₁ i₂ i₃ i₄ j).2
  let C := ((K 0).tensor (K 1)).ofEq (crossingPairs_potential n wide _ _ _ _)
  bif wide then C.gradingShift (-1) else C

/-- The tensor product `M₁ ⊗ (M₂ ⊗ (⋯ ⊗ M_k))` of a list of graded factorizations over one
polynomial ring, a factorization of the sum of their potentials. The tensor product of the empty
list is the polynomial ring in even degree, a factorization of `0`.

See more: standard notion (Khovanov and Rozansky, Matrix factorizations and link homology, section 6) -/
noncomputable def tensorProduct (n : ℕ)
    (l : List (Σ w : MvPolynomial ι ℚ, GradedFactorization ι n w)) :
    GradedFactorization ι n (l.map Sigma.fst).sum :=
  tensorList n l

/-- The factorization `C(Γ)` of a marked graph `Γ`, for example of a resolution of a link diagram:
the tensor product of the factorizations of its resolved crossings, of the factorizations `L^i_j` of
its other arcs `(i, j)`, oriented from the mark `j` to the mark `i`, and of the factorization `A⟨1⟩`
of each of its `m` loops without marks. The strands leave the crossing `c` at the marks `x c 0`,
`x c 1` and arrive at `x c 2`, `x c 3`; it is replaced by a wide edge if `wide c` is true and by two
arcs otherwise.

See more: khovanov-rozansky-matrix-factorizations-i p.50
Convention: the scalars of every piece are extended to the polynomial ring in the variables of all the marks, over which the tensor product is formed; the pieces are listed without the condition that they fit together to a planar graph. -/
noncomputable def resolutionFactorization (n : ℕ) {k : ℕ} (wide : Fin k → Bool)
    (x : Fin k → Fin 4 → ι) (arcs : List (ι × ι)) (m : ℕ) :
    GradedFactorization ι n (∑ c, crossingPotential n (x c 0) (x c 1) (x c 2) (x c 3) +
      (arcs.map fun a => MvPolynomial.X a.1 ^ (n + 1) - MvPolynomial.X a.2 ^ (n + 1)).sum) :=
  (tensorProduct n (List.ofFn (fun c =>
      ⟨_, crossingFactorization n (wide c) (x c 0) (x c 1) (x c 2) (x c 3)⟩) ++
    arcs.map (fun a => ⟨_, arcFactorizationB n a.1 a.2⟩) ++
    List.replicate m ⟨0, loopFactor ι n⟩)).ofEq (by simp [List.sum_ofFn, Function.comp_def])

/-- The summand of the factorization of a circle without marks that is spanned by `Xⁱ`: the
polynomial ring, in parity `1` and degree `2 i + 1 - n`, with zero differential. -/
noncomputable def circleSummand (ι : Type) (n : ℕ) (i : Fin n) : GradedFactorization ι n 0 :=
  GradedFactorization.zeroDifferential ι n Unit (fun _ => 1) fun _ => 2 * (i : ℤ) + 1 - n

/-- The decomposition of the factorization `A⟨1⟩` of a circle without marks, `A = ℚ[X]/(Xⁿ)`, into
`n` summands of rank one: the isomorphism onto the direct sum of the factorizations spanned by
`1, X, …, Xⁿ⁻¹`, which takes `Xⁱ` to the generator of the summand `i`. For `n = 2` the summands are
spanned by `1`, in degree `-1`, and by `X`, in degree `1`.

See more: khovanov-rozansky-matrix-factorizations-i p.46
Convention: the source has the basis `1, X, …, Xⁿ⁻¹` and its degrees; the scalars are extended from `ℚ` to the polynomial ring in the variables of `ι`, which may be empty. -/
noncomputable def circleSplitting (ι : Type) (n : ℕ) :
    loopFactor ι n ≅ GradedFactorization.directSum (circleSummand ι n) :=
  GradedFactorization.isoOfBasisEquiv
    ((loopFactor ι n).basis.constr ℕ fun i => DFinsupp.single i (Finsupp.single () 1))
    (Equiv.sigmaUnique (Fin n) fun _ => Unit).symm
    (fun i => ((loopFactor ι n).basis.constr_basis ℕ _ i).trans
      ((GradedFactorization.directSum_basis_apply (circleSummand ι n) i ()).trans
        (congrArg _ (congrFun Finsupp.coe_basisSingleOne ()))).symm)
    (fun _ => rfl) (fun _ => rfl) fun x => by
      refine (map_zero _).trans (Eq.symm ?_)
      exact DFinsupp.ext fun i => DFinsupp.mapRange_apply _ (fun _ => map_zero _) _ i

end Published3.KhovanovRozansky
