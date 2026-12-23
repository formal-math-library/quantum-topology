import Canon.Braid.LabelledClosure
import Canon.Soergel.LinkHomology
import Canon.Soergel.ReducedHomology
import Canon.Soergel.ReducedPoincare
import Canon.Soergel.YifiedHomology

/-!
# Statements on y-ified Khovanov–Rozansky homology and the symmetry of reduced homology

The tautological operators of Gorsky, Hogancamp and Mellit, hard Lefschetz and the symmetry of
reduced HOMFLY-PT homology of knots, and the invariance of y-ified homology. A link is presented
by a braid word `β` whose closure it is, for links with several components with a slot `f c` on
each component `c`; the permutation of the braid is `w`, and `ξ i` links the left action of `x i`
with the right action of `x (w⁻¹ i)`.
-/

open scoped Manifold TensorProduct

noncomputable section

namespace Soergel

/-- **Tautological operators on triply graded homology (Gorsky–Hogancamp–Mellit).** Over `ℚ`: on
the y-ified Rouquier complex of a braid word the operators
`F l = ∑ i, h_{l-1}(x i, x' (w⁻¹ i)) ∂/∂y i + u l`, `1 ≤ l`, commute with the differential, with
the variables `x` and with each other, satisfy `[F l, y i] = h_{l-1}(x i, x' (w⁻¹ i))` and raise
the internal degree by `2 l` and lower the homological degree by `2`. For a knot the permutation
of the braid is one cycle, all `x i` act on the y-ified homology as one operator and all `y i` as
one; there `[F l, x] = 0`,
`[F l, y] = l x ^ (l - 1)` and `[F l, F m] = 0`; on `HY / x HY` one has `[F l, y] = 0` for
`2 ≤ l`, so that these descend to `HY / (x, y)`, the reduced homology of the source, which is
the homology at the base point over all variables; there they commute and keep their degrees, and
`F 1` does not descend. The homology with `x`, `y` and all `F l`, and the reduced homology with
the descended operators, are knot invariants up to isomorphism and an overall shift of the
degrees.

Catalogue: qt-thm-w-commuting-tautological-operators-on-triply-grade
Convention: the source's reduced homology, `HY = reduced ⊗ ℚ[x, y]` on p.6, keeps `θ`, as `HY` has every Hochschild degree: it is `BasepointHomology` over all variables, two-dimensional for the unknot; `ReducedHomology` is its part without `θ`.
First proved or stated (we believe): Gorsky, Hogancamp, Mellit (2021), Tautological classes and symmetry in Khovanov-Rozansky homology. -/
theorem tautological_operators :
    (∀ (n : ℕ) (β : List (Fin (n - 1) × Bool)) (l : ℕ), 1 ≤ l →
      let T := rouquierAction ℚ n β
      let M := rouquierEH ℚ n β
      let w := Braid.BraidGroup.toPerm n (Braid.BraidGroup.mk n (FreeGroup.mk β))
      let F := T.tautological l
      let xl : Fin n → Module.End ℚ (MvPolynomial (Fin n) ℚ ⊗[ℚ] M.carrier) := fun i =>
        LinearMap.lTensor (MvPolynomial (Fin n) ℚ) (M.xl i)
      let xr : Fin n → Module.End ℚ (MvPolynomial (Fin n) ℚ ⊗[ℚ] M.carrier) := fun i =>
        LinearMap.lTensor (MvPolynomial (Fin n) ℚ) (M.xr i)
      let y : Fin n → Module.End ℚ (MvPolynomial (Fin n) ℚ ⊗[ℚ] M.carrier) := fun i =>
        LinearMap.rTensor M.carrier
          (LinearMap.mulLeft ℚ (MvPolynomial.X i : MvPolynomial (Fin n) ℚ))
      let h : Fin n → Module.End ℚ (MvPolynomial (Fin n) ℚ ⊗[ℚ] M.carrier) := fun i =>
        LinearMap.lTensor (MvPolynomial (Fin n) ℚ)
          (hTwo l (M.xl i : Module.End ℚ M.carrier) (M.xr (w⁻¹ i)))
      F ∘ₗ T.yification.D = T.yification.D ∘ₗ F ∧
      F = (∑ i : Fin n, LinearMap.rTensor M.carrier (MvPolynomial.pderiv i).toLinearMap ∘ₗ h i) +
        LinearMap.lTensor (MvPolynomial (Fin n) ℚ) (T.u l) ∧
      (∀ i, F ∘ₗ xl i = xl i ∘ₗ F ∧ F ∘ₗ xr i = xr i ∘ₗ F ∧ F ∘ₗ y i - y i ∘ₗ F = h i) ∧
      (∀ m : ℕ, 1 ≤ m → F ∘ₗ T.tautological m = T.tautological m ∘ₗ F) ∧
      ∀ a b : ℤ, ∀ t ∈ extensionPiece (ι := Fin n) M.piece a b,
        F t ∈ extensionPiece M.piece (a + 2 * l) (b - 2)) ∧
    ∀ (n : ℕ) (β : List (Fin (n - 1) × Bool))
      (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1),
      Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk β)) L →
      ∀ r : Fin n, ∃ hσ : ∀ i, (Braid.BraidGroup.toPerm n
        (Braid.BraidGroup.mk n (FreeGroup.mk β)))⁻¹.SameCycle r i,
      let T := rouquierAction ℚ n β
      let M := rouquierEH ℚ n β
      let x := T.xAct r
      let y := T.yAct (Quotient.mk _ r)
      let F := T.tautologicalHomology (fun _ => r) fun c => Quotient.inductionOn c fun i =>
          Quotient.sound (hσ i)
      let I := LinearMap.range x
      let J := LinearMap.range x ⊔ LinearMap.range y
      (∀ i, T.xAct i = x ∧ T.yAct (Quotient.mk _ i) = y) ∧
      (∀ l : ℕ, 1 ≤ l →
        F l ∘ₗ x = x ∘ₗ F l ∧ F l ∘ₗ y - y ∘ₗ F l = (l : ℚ) • x ^ (l - 1) ∧
        (∀ m : ℕ, 1 ≤ m → F l ∘ₗ F m = F m ∘ₗ F l) ∧
        (∀ z ∈ I, F l z ∈ I) ∧
        ∀ a j b : ℤ, ∀ z ∈ T.homologyPiece a j b, F l z ∈ T.homologyPiece (a + 2 * l) j (b - 2)) ∧
      (∀ l : ℕ, 2 ≤ l → (∀ z, F l (y z) - y (F l z) ∈ I) ∧ ∀ z ∈ J, F l z ∈ J) ∧
      (∃ z ∈ J, F 1 z ∉ J) ∧
      (∃ e : (T.YifiedHomology ⧸ J) ≃ₗ[ℚ] M.BasepointHomology Finset.univ r,
        (∀ a j b : ℤ, ((T.homologyPiece a j b).map J.mkQ).map e.toLinearMap =
          M.basepointPiece Finset.univ r a j b) ∧
        ∀ (l : ℕ) (hl : 2 ≤ l) (z : T.YifiedHomology), e (J.mkQ (F l z)) =
          T.basepointClass r (Finset.erase_subset _ _) hσ l hl (e (J.mkQ z))) ∧
      (∀ (l : ℕ) (hl : 2 ≤ l),
        let G := T.basepointClass r (Finset.erase_subset _ _) hσ l hl
        (∀ (m : ℕ) (hm : 2 ≤ m),
          G ∘ₗ T.basepointClass r (Finset.erase_subset _ _) hσ m hm =
            T.basepointClass r (Finset.erase_subset _ _) hσ m hm ∘ₗ G) ∧
        ∀ a j b : ℤ, ∀ z ∈ M.basepointPiece Finset.univ r a j b,
          G z ∈ M.basepointPiece Finset.univ r (a + 2 * l) j (b - 2)) ∧
      ∀ (n' : ℕ) (β' : List (Fin (n' - 1) × Bool)),
        Braid.IsClosure (Braid.BraidGroup.mk n' (FreeGroup.mk β')) L →
        ∀ r' : Fin n', ∃ hσ' : ∀ i, (Braid.BraidGroup.toPerm n'
          (Braid.BraidGroup.mk n' (FreeGroup.mk β')))⁻¹.SameCycle r' i,
        let T' := rouquierAction ℚ n' β'
        (∃ (Δa Δj Δb : ℤ) (e : T.YifiedHomology ≃ₗ[ℚ] T'.YifiedHomology),
          (∀ z, e (x z) = T'.xAct r' (e z) ∧ e (y z) = T'.yAct (Quotient.mk _ r') (e z) ∧
            ∀ l : ℕ, 1 ≤ l → e (F l z) =
                T'.tautologicalHomology (fun _ => r')
                    (fun c => Quotient.inductionOn c fun i => Quotient.sound (hσ' i)) l (e z)) ∧
          ∀ a j b : ℤ, (T.homologyPiece a j b).map e.toLinearMap =
            T'.homologyPiece (a + Δa) (j + Δj) (b + Δb)) ∧
        ∃ (Δa Δj Δb : ℤ) (e : M.BasepointHomology Finset.univ r ≃ₗ[ℚ]
            (rouquierEH ℚ n' β').BasepointHomology Finset.univ r'),
          (∀ (l : ℕ) (hl : 2 ≤ l) z, e (T.basepointClass r (Finset.erase_subset _ _) hσ l hl z) =
            T'.basepointClass r' (Finset.erase_subset _ _) hσ' l hl (e z)) ∧
          ∀ a j b : ℤ, (M.basepointPiece Finset.univ r a j b).map e.toLinearMap =
            (rouquierEH ℚ n' β').basepointPiece Finset.univ r' (a + Δa) (j + Δj) (b + Δb) := sorry

/-- **Hard Lefschetz for `F 2` on reduced HOMFLY-PT homology of knots (Gorsky–Hogancamp–Mellit).**
Over a field of characteristic zero, let `P a q t` be the part `Soergel.reducedPiece` of `a`-degree
`a`, quantum degree `q` and homological degree `t`. For integers `a`, `i` and `j` let `H^{a,i,j}` be
the sum of the parts of `a`-degree `2 a`, which is Hochschild degree `a` up to a shift, of quantum
degree `2 (i - j)` and of homological degree `a - 2 j` or `a - 2 j + 1`; the first has exponents
`(i, j)` in the variables `Q²` and `T²Q⁻²`. The homology is finite-dimensional and the direct sum of
the `P a q t`, and also of the `H^{a,i,j}`. The permutation of the braid is one cycle, so `F 2` is
defined; it maps `P a q t` into `P a (q + 4) (t + 2)` and `H^{a,i,j}` into `H^{a,i+1,j-1}`, and does
not depend on the braid. For `i ≤ j` its power `j - i` is an isomorphism from `H^{a,i,j}` to
`H^{a,j,i}`, and for `0 ≤ m` its power `m` is one from `P a (-2 m) t` to `P a (2 m) (t + 2 m)`.

Catalogue: qt-thm-w-hard-lefschetz-for-the-tautological-operator-f-2
Convention: `H^{a,i,j}` at integers joins the exponents `(i, j)` and `(i - 1/2, j - 1/2)`: in one `a`-degree a knot can have both parities (figure eight), so integral exponents alone do not decompose the homology; both forms are stated.
First proved or stated (we believe): Gorsky, Hogancamp, Mellit (2021), Tautological classes and symmetry in Khovanov-Rozansky homology. -/
theorem hard_lefschetz_reduced :
    ∀ (k : Type) [Field k] [CharZero k] (n : ℕ) (β : List (Fin (n - 1) × Bool))
      (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1),
      Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk β)) L →
      ∀ r : Fin n, ∃ hσ : ∀ i, (Braid.BraidGroup.toPerm n
        (Braid.BraidGroup.mk n (FreeGroup.mk β)))⁻¹.SameCycle r i,
      let F := (rouquierAction k n β).basepointClass r (Finset.Subset.refl _) hσ 2 le_rfl
      let P := reducedPiece k n β r
      let H : ℤ → ℤ → ℤ → Submodule k (ReducedHomology k n β r) := fun a i j =>
        P (2 * a) (2 * (i - j)) (a - 2 * j) ⊔ P (2 * a) (2 * (i - j)) (a - 2 * j + 1)
      Module.Finite k (ReducedHomology k n β r) ∧
      DirectSum.IsInternal (fun d : ℤ × ℤ × ℤ => P d.1 d.2.1 d.2.2) ∧
      DirectSum.IsInternal (fun d : ℤ × ℤ × ℤ => H d.1 d.2.1 d.2.2) ∧
      (∀ a q t : ℤ, ∀ z ∈ P a q t, F z ∈ P a (q + 4) (t + 2)) ∧
      (∀ a i j : ℤ, ∀ z ∈ H a i j, F z ∈ H a (i + 1) (j - 1)) ∧
      (∀ a i j : ℤ, i ≤ j → Set.BijOn ⇑(F ^ (j - i).toNat) (H a i j) (H a j i)) ∧
      (∀ (a t : ℤ) (m : ℕ), Set.BijOn ⇑(F ^ m) (P a (-2 * m) t) (P a (2 * m) (t + 2 * m))) ∧
      ∀ (n' : ℕ) (β' : List (Fin (n' - 1) × Bool)),
        Braid.IsClosure (Braid.BraidGroup.mk n' (FreeGroup.mk β')) L →
        ∀ r' : Fin n', ∃ hσ' : ∀ i, (Braid.BraidGroup.toPerm n'
          (Braid.BraidGroup.mk n' (FreeGroup.mk β')))⁻¹.SameCycle r' i,
        ∃ e : ReducedHomology k n β r ≃ₗ[k] ReducedHomology k n' β' r',
          (∀ z, e (F z) = (rouquierAction k n' β').basepointClass r'
            (Finset.Subset.refl _) hσ' 2 le_rfl (e z)) ∧
          ∀ a q t : ℤ, (P a q t).map e.toLinearMap = reducedPiece k n' β' r' a q t := sorry

/-- **The quantum–homological symmetry of reduced HOMFLY-PT homology of knots.** Over `ℚ`, with
`a`-, quantum and homological degree normalised as by Dunfield, Gukov and Rasmussen, the reduced
homology is finite-dimensional and a knot invariant, is `ℚ` in degree `(0, 0, 0)` for the unknot
and has Poincaré polynomial `a² q⁻² + a² q² t² + a⁴ t³` for the right-handed trefoil, and the
part of degree `(a, q, t)` is isomorphic to that of degree `(a, -q, t - q)`; equivalently the
Poincaré polynomial `reducedPoincareSeries` is unchanged by `q ↦ q⁻¹ t⁻¹`, so the coefficient of
`q^m` is that of `q^(-m)` times `t^m`, and in the degrees `(i, j)` with
`q = 2 (i - j)`, `t = 2 i - ε` it is symmetric in `i` and `j`.

Catalogue: qt-thm-w-quantum-homological-qt-symmetry-of-reduced-homfl
First proved or stated (we believe): Oblomkov, Rozansky (2020), Soergel bimodules and matrix factorizations; Oblomkov, Rozansky (2019), Dualizable link homology (symmetry used in the proof); Gorsky, Hogancamp, Mellit (2021), Tautological classes and symmetry in Khovanov-Rozansky homology (more direct algebraic proof). -/
theorem reduced_homology_qt_symmetry :
    (∀ (n : ℕ) (β : List (Fin (n - 1) × Bool))
      (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1),
      Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk β)) L → ∀ r : Fin n,
      let P := reducedPiece ℚ n β r
      Module.Finite ℚ (ReducedHomology ℚ n β r) ∧
      DirectSum.IsInternal (fun d : ℤ × ℤ × ℤ => P d.1 d.2.1 d.2.2) ∧
      (∀ a q t : ℤ, Nonempty (↥(P a q t) ≃ₗ[ℚ] ↥(P a (-q) (t - q)))) ∧
      (∀ m : ℤ, (reducedPoincareSeries ℚ n β r).coeff m =
        (reducedPoincareSeries ℚ n β r).coeff (-m) * LaurentPolynomial.T m) ∧
      (∀ a i j ε : ℤ, Module.finrank ℚ ↥(P a (2 * (i - j)) (2 * i - ε)) =
        Module.finrank ℚ ↥(P a (2 * (j - i)) (2 * j - ε))) ∧
      ∀ (n' : ℕ) (β' : List (Fin (n' - 1) × Bool)),
        Braid.IsClosure (Braid.BraidGroup.mk n' (FreeGroup.mk β')) L → ∀ r' : Fin n',
        ∃ e : ReducedHomology ℚ n β r ≃ₗ[ℚ] ReducedHomology ℚ n' β' r',
          ∀ a q t : ℤ, (P a q t).map e.toLinearMap = reducedPiece ℚ n' β' r' a q t) ∧
    (∀ a q t : ℤ, Module.finrank ℚ ↥(reducedPiece ℚ 1 [] 0 a q t) =
      if (a, q, t) = (0, 0, 0) then 1 else 0) ∧
    (∀ a q t : ℤ, Module.finrank ℚ ↥(reducedPiece ℚ 2 (List.replicate 3 (0, true)) 0 a q t) =
      if (a, q, t) = (2, -2, 0) ∨ (a, q, t) = (2, 2, 2) ∨ (a, q, t) = (4, 0, 3) then 1 else 0) ∧
    reducedPoincareSeries ℚ 2 (List.replicate 3 (0, true)) 0 =
      HahnSeries.single (-2) (LaurentPolynomial.C (LaurentPolynomial.T 2)) +
        HahnSeries.single 2
          (LaurentPolynomial.C (LaurentPolynomial.T 2) * LaurentPolynomial.T 2) +
        HahnSeries.single 0
          (LaurentPolynomial.C (LaurentPolynomial.T 4) * LaurentPolynomial.T 3) :=
  sorry

/-- **y-ified Khovanov–Rozansky homology is a link invariant (Gorsky–Hogancamp).** Over `ℤ`, and
so over every commutative ring `k`, with
`x`, `θ`, `y` of tridegree `q = (2, 0, 0)`, `a = (-2, 1, 0)`, `t = (-2, 0, 2)`: the strict
y-ification of the Rouquier complex has curvature `∑ i, (x (w i) - x' i) y (w i)`, reduces to
the Rouquier complex modulo `y` and is the only y-ification up to homotopy equivalence; after
`y i = y (w i)` the
Hochschild complex has a differential of square zero, and its homology is a triply graded module
over `k[x, y, θ]` with one generator of each kind for every component. It depends only on the
link, up to isomorphism of such modules and an overall shift; and the y-ified Hochschild complex
modulo all `y c` is the Hochschild complex of the Rouquier complex, with the same `x` and `θ`. The
homology of that complex is the triply graded homology of the link, which as a module over
`k[x, θ]` depends only on the link, up to the same shift.

Catalogue: qt-thm-w-gorskyhogancamp-y-ified-khovanovrozansky-homolog
Convention: `θ` has degree `a = A Q⁻²`, so `(-2, 1, 0)`, by (2.1) and (2.4) of the source; the triple `(2, -1, 0)` that p.4 equates with `a` is, in our formal reading, its negative, and in that reading no `θ` of that degree acts on Hochschild cohomology.
First proved or stated (we believe): Gorsky, Hogancamp (2017), Hilbert schemes and y-ification of Khovanov-Rozansky homology; Khovanov (2005), Triply-graded link homology and Hochschild homology of Soergel bimodules [invariance of triply graded homology]. -/
theorem yified_homology_invariant :
    ∀ (k : Type) [CommRing k] (m n : ℕ) (β : List (Fin (n - 1) × Bool)) (f : Fin m → Fin n)
      (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m),
      Braid.IsLabelledClosure β f L →
      let T := rouquierAction k n β
      let M := rouquierEH k n β
      let w := Braid.BraidGroup.toPerm n (Braid.BraidGroup.mk n (FreeGroup.mk β))
      let D := T.yifiedDifferential
      (T.yification.D ∘ₗ T.yification.D = ∑ i : Fin n,
          LinearMap.rTensor M.carrier
              (LinearMap.mulLeft k (MvPolynomial.X (w i) : MvPolynomial (Fin n) k)) ∘ₗ
            LinearMap.lTensor (MvPolynomial (Fin n) k) (M.xl (w i) - M.xr i) ∧
        (∀ v : M.carrier, ∀ p : MvPolynomial (Fin n) k,
          (TensorProduct.lid k M.carrier) (LinearMap.rTensor M.carrier
              (MvPolynomial.aeval fun _ : Fin n => (0 : k)).toLinearMap
              (T.yification.D (p ⊗ₜ[k] v))) =
            MvPolynomial.aeval (fun _ : Fin n => (0 : k)) p • M.d v) ∧
        ∀ Y : Yification M w⁻¹, T.yification.HomotopyEquivalent Y) ∧
      D ∘ₗ D = 0 ∧
      (∀ i c, w⁻¹.SameCycle (f c) i → T.xAct i = T.xAct (f c) ∧
        T.thetaAct i = T.thetaAct (f c) ∧
        T.yAct (Quotient.mk _ i) = T.yAct (Quotient.mk _ (f c))) ∧
      (DirectSum.IsInternal (fun d : ℤ × ℤ × ℤ => T.homologyPiece d.1 d.2.1 d.2.2) ∧
        ∀ i i' c c', Commute (T.xAct i) (T.xAct i') ∧ Commute (T.xAct i) (T.yAct c) ∧
          Commute (T.xAct i) (T.thetaAct i') ∧ Commute (T.yAct c) (T.yAct c') ∧
          Commute (T.yAct c) (T.thetaAct i) ∧
          T.thetaAct i * T.thetaAct i' = -(T.thetaAct i' * T.thetaAct i) ∧
          T.thetaAct i * T.thetaAct i = 0 ∧
          ∀ a j b : ℤ, ∀ z ∈ T.homologyPiece a j b,
            T.xAct i z ∈ T.homologyPiece (a + 2) j b ∧
            T.yAct c z ∈ T.homologyPiece (a - 2) j (b + 2) ∧
            T.thetaAct i z ∈ T.homologyPiece (a - 2) (j + 1) b) ∧
      (∀ (n' : ℕ) (β' : List (Fin (n' - 1) × Bool)) (f' : Fin m → Fin n'),
        Braid.IsLabelledClosure β' f' L →
        let T' := rouquierAction k n' β'
        let M' := rouquierEH k n' β'
        let Z := LinearMap.ker (M.hochschildDifferential Finset.univ)
        let Z' := LinearMap.ker (M'.hochschildDifferential Finset.univ)
        let B := (LinearMap.range (M.hochschildDifferential Finset.univ)).submoduleOf Z
        let B' := (LinearMap.range (M'.hochschildDifferential Finset.univ)).submoduleOf Z'
        ∃ (Δa Δj Δb : ℤ) (e : T.YifiedHomology ≃ₗ[k] T'.YifiedHomology)
          (e₀ : (↥Z ⧸ B) ≃ₗ[k] (↥Z' ⧸ B')),
          (∀ c z, e (T.xAct (f c) z) = T'.xAct (f' c) (e z) ∧
            e (T.yAct (Quotient.mk _ (f c)) z) = T'.yAct (Quotient.mk _ (f' c)) (e z) ∧
            e (T.thetaAct (f c) z) = T'.thetaAct (f' c) (e z)) ∧
          (∀ c (z : ↥Z) (z' : ↥Z'), e₀ (B.mkQ z) = B'.mkQ z' → ∃ (u v : ↥Z) (u' v' : ↥Z'),
            (u.1 = TwistedAction.hochschildX M Finset.univ (f c) z.1 ∧
              u'.1 = TwistedAction.hochschildX M' Finset.univ (f' c) z'.1 ∧
              e₀ (B.mkQ u) = B'.mkQ u') ∧
            v.1 = M.hochschildWedge Finset.univ (f c) z.1 ∧
              v'.1 = M'.hochschildWedge Finset.univ (f' c) z'.1 ∧ e₀ (B.mkQ v) = B'.mkQ v') ∧
          ∀ a j b : ℤ, (T.homologyPiece a j b).map e.toLinearMap =
              T'.homologyPiece (a + Δa) (j + Δj) (b + Δb) ∧
            Nonempty (HHH M a j b ≃ₗ[k] HHH M' (a + Δa) (j + Δj) (b + Δb)) ∧
            (((M.hochschildPiece Finset.univ a j b).submoduleOf Z).map B.mkQ).map e₀.toLinearMap =
              ((M'.hochschildPiece Finset.univ (a + Δa) (j + Δj) (b + Δb)).submoduleOf Z').map
                B'.mkQ) ∧
      (∀ a j b : ℤ, ∀ z ∈ T.yifiedComplexPiece a j b, D z ∈ T.yifiedComplexPiece a j (b + 1)) ∧
      (let d := M.hochschildDifferential Finset.univ
        let P := M.hochschildPiece Finset.univ
        (∃ π : T.YifiedComplex →ₗ[k] M.HochschildTotal Finset.univ,
          Function.Surjective π ∧ π ∘ₗ D = d ∘ₗ π ∧
          LinearMap.ker π = (⨆ c, LinearMap.range
            ((LinearMap.rTensor (M.HochschildTotal Finset.univ)
              (LinearMap.mulLeft k (MvPolynomial.X c :
                MvPolynomial (Quotient (Equiv.Perm.SameCycle.setoid w⁻¹)) k))) :
                Module.End k T.YifiedComplex)) ∧
          (∀ i, π ∘ₗ LinearMap.lTensor _ (TwistedAction.hochschildX M Finset.univ i) =
              TwistedAction.hochschildX M Finset.univ i ∘ₗ π ∧
            π ∘ₗ LinearMap.lTensor _ (M.hochschildWedge Finset.univ i) =
              M.hochschildWedge Finset.univ i ∘ₗ π) ∧
          ∀ a j b : ℤ, (T.yifiedComplexPiece a j b).map π = P a j b) ∧
        ∀ a j b : ℤ, Nonempty (M.hochschildCohomology a j b ≃ₗ[k] ↥(P a j b)) ∧
          Nonempty (HHH M a j b ≃ₗ[k] (↥(LinearMap.ker d ⊓ P a j b) ⧸
            ((P a j (b - 1)).map d).submoduleOf (LinearMap.ker d ⊓ P a j b)))) ∧
      IsLinkHomology k L (fun a j b => HHH M a j b) := sorry

end Soergel
