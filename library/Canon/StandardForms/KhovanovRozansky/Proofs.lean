/-
Invariance of the Khovanov–Rozansky complex for any two diagrams of a tangle: proof.
-/
import Canon.StandardForms.KhovanovRozansky.Statements
import Canon.Lemmas.StandardForms.KhovanovRozansky.ParityObstruction
import Canon.Lemmas.StandardForms.KhovanovRozansky.Shifted

/-!
# Proof of the invariance of the complex for any numbers of crossings

Each move of type I shifts the parity once, so the complexes of two diagrams with `c` and `c'`
crossings differ by `⟨c + c'⟩`, which depends on the parity of `c + c'` alone.
-/

open CategoryTheory MatrixFactorization

namespace StandardForms.KhovanovRozansky

open _root_.KhovanovRozansky

/-- The shift `⟨1⟩` of the class of a complex of factorizations is the class of the complex with
each term shifted. -/
theorem nonempty_parityShift_obj_hmfComplex_iso {ι : Type} {n : ℕ} {w : MvPolynomial ι ℚ}
    (X : CochainComplex (GradedFactorization ι n w) ℤ) :
    Nonempty ((parityShift ι n w).obj
        ((_root_.HomotopyCategory.quotient _ _).obj (hmfComplex X)) ≅
      (_root_.HomotopyCategory.quotient _ _).obj (hmfComplex (shiftIter 1 X))) :=
  ⟨((hmfAllShift ι n w).mapHomotopyCategoryFactors (ComplexShape.up ℤ)).app (hmfComplex X) ≪≫
    (_root_.HomotopyCategory.quotient _ _).mapIso
      (HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _)
        (fun _ _ _ => (Category.id_comp _).trans (Category.comp_id _).symm))⟩

/-- The complexes of two diagrams of one tangle are isomorphic for equal parities of the numbers
of crossings, and isomorphic up to the shift `⟨1⟩` otherwise. -/
theorem exists_iso_of_parity {k l a b : ℕ} (n : ℕ) (L : TangleB k l)
    (D D' : TangleB.PD a b) (o : D.Orientation) (o' : D'.Orientation)
    (m : Marking D) (m' : Marking D')
    (hD : ∃ T : TangleB k l, L.FixedEndIsotopic T ∧ D.Presents o T)
    (hD' : ∃ T : TangleB k l, L.FixedEndIsotopic T ∧ D'.Presents o' T) :
    ∃ h : ∀ p : Fin a ⊕ Fin b,
        o'.out (Sum.inr p : (Fin D'.numCrossings × ZMod 4) ⊕ (Fin a ⊕ Fin b)) =
          o.out (Sum.inr p : (Fin D.numCrossings × ZMod 4) ⊕ (Fin a ⊕ Fin b)),
      potential n D' o' = potential n D o ∧
      let ε : Fin a ⊕ Fin b → Bool :=
        fun p => o.out (Sum.inr p : (Fin D.numCrossings × ZMod 4) ⊕ (Fin a ⊕ Fin b))
      let K := _root_.HomotopyCategory.quotient (hmfAll (Fin a ⊕ Fin b) n (potential n D o))
        (ComplexShape.up ℤ)
      let C := K.obj (complex n D o m ε fun _ => rfl)
      let C' := K.obj (complex n D' o' m' ε h)
      (Even (D.numCrossings + D'.numCrossings) → Nonempty (C ≅ C')) ∧
        (Odd (D.numCrossings + D'.numCrossings) →
          Nonempty (C ≅ (parityShift (Fin a ⊕ Fin b) n (potential n D o)).obj C')) := by
  have h := out_inr_eq_of_presents L o o' hD hD'
  have e := complexEquiv_strict_shiftIter n L o o' m m' hD hD'
    (fun p => o.out (Sum.inr p)) (fun _ => rfl) h
  refine ⟨h, congrArg (boundaryPotential n) (funext h), fun heven => ?_, fun hodd => ?_⟩
  · exact e.trans (complexEquiv_shiftIter_of_even _ (k := 0) (by simpa using heven))
  · obtain ⟨φ⟩ := e.trans (complexEquiv_shiftIter_of_even _ (k := 1) hodd.add_one)
    obtain ⟨ψ⟩ := nonempty_parityShift_obj_hmfComplex_iso
      (complex.strict n D' o' m' (fun p => o.out (Sum.inr p)) h)
    exact ⟨φ ≪≫ ψ.symm⟩

/-- **Invariance of the Khovanov–Rozansky complex, standard form**, proved.

Route: the source reduces Theorem 2 to one Reidemeister move and checks the moves in its
Section 8, with Proposition 35 for the marks. This is followed through the lemmas of the earlier
proof: marks by `KhovanovRozansky.DartMoves.marks`; two diagrams of isotopic tangles are joined
by code moves by `TangleB.PD.Presents.eqvGen_isCodeMove` (Reidemeister's theorem, which the
source takes for granted); the moves by `KhovanovRozansky.DartMoves.of_local` from
`KhovanovRozansky.wiringBigonParallel`, `KhovanovRozansky.wiringBigonAntiparallel` and
`KhovanovRozansky.wiringBraidMixed`; the chain by
`KhovanovRozansky.DartMoves.complexEquiv_of_eqvGen`. Departure: a move of type I changes the
`ℤ/2`-grading by `⟨1⟩`, which the source's proof absorbs silently; this gives
`StandardForms.KhovanovRozansky.complexEquiv_strict_shiftIter`, and two shifts cancel by
`KhovanovRozansky.complexEquiv_shiftIter_of_even`. That the shift cannot be left out (clause 2)
is `StandardForms.KhovanovRozansky.exists_presents_complex_not_iso`. -/
theorem nonempty_complex_iso_of_presents_any_proved (n : ℕ) :
    (∀ (k l a b : ℕ) (L : TangleB k l) (D D' : TangleB.PD a b) (o : D.Orientation)
        (o' : D'.Orientation) (m : Marking D) (m' : Marking D'),
      (∃ T : TangleB k l, L.FixedEndIsotopic T ∧ D.Presents o T) →
      (∃ T : TangleB k l, L.FixedEndIsotopic T ∧ D'.Presents o' T) →
      ∃ h : ∀ p : Fin a ⊕ Fin b,
          o'.out (Sum.inr p : (Fin D'.numCrossings × ZMod 4) ⊕ (Fin a ⊕ Fin b)) =
            o.out (Sum.inr p : (Fin D.numCrossings × ZMod 4) ⊕ (Fin a ⊕ Fin b)),
        potential n D' o' = potential n D o ∧
        let ε : Fin a ⊕ Fin b → Bool :=
          fun p => o.out (Sum.inr p : (Fin D.numCrossings × ZMod 4) ⊕ (Fin a ⊕ Fin b))
        let K := _root_.HomotopyCategory.quotient (hmfAll (Fin a ⊕ Fin b) n (potential n D o))
          (ComplexShape.up ℤ)
        let C := K.obj (complex n D o m ε fun _ => rfl)
        let C' := K.obj (complex n D' o' m' ε h)
        (Even (D.numCrossings + D'.numCrossings) → Nonempty (C ≅ C')) ∧
          (Odd (D.numCrossings + D'.numCrossings) →
            Nonempty (C ≅ (parityShift (Fin a ⊕ Fin b) n (potential n D o)).obj C'))) ∧
    (0 < n → ∃ (k l a b : ℕ) (L : TangleB k l) (D D' : TangleB.PD a b) (o : D.Orientation)
        (o' : D'.Orientation) (m : Marking D) (m' : Marking D'),
      (∃ T : TangleB k l, L.FixedEndIsotopic T ∧ D.Presents o T) ∧
      (∃ T : TangleB k l, L.FixedEndIsotopic T ∧ D'.Presents o' T) ∧
      Odd (D.numCrossings + D'.numCrossings) ∧
      ∃ h : ∀ p : Fin a ⊕ Fin b,
          o'.out (Sum.inr p : (Fin D'.numCrossings × ZMod 4) ⊕ (Fin a ⊕ Fin b)) =
            o.out (Sum.inr p : (Fin D.numCrossings × ZMod 4) ⊕ (Fin a ⊕ Fin b)),
        let ε : Fin a ⊕ Fin b → Bool :=
          fun p => o.out (Sum.inr p : (Fin D.numCrossings × ZMod 4) ⊕ (Fin a ⊕ Fin b))
        let K := _root_.HomotopyCategory.quotient (hmfAll (Fin a ⊕ Fin b) n (potential n D o))
          (ComplexShape.up ℤ)
        IsEmpty (K.obj (complex n D o m ε fun _ => rfl) ≅ K.obj (complex n D' o' m' ε h))) := by
  have main := fun (k l a b : ℕ) (L : TangleB k l) (D D' : TangleB.PD a b) (o : D.Orientation)
      (o' : D'.Orientation) (m : Marking D) (m' : Marking D')
      (hD : ∃ T : TangleB k l, L.FixedEndIsotopic T ∧ D.Presents o T)
      (hD' : ∃ T : TangleB k l, L.FixedEndIsotopic T ∧ D'.Presents o' T) =>
    exists_iso_of_parity n L D D' o o' m m' hD hD'
  refine ⟨main, fun hn => ?_⟩
  obtain ⟨L, D, D', o, o', m, m', ε, hε, hε', hD, hD', hno⟩ := exists_presents_complex_not_iso n hn
  obtain rfl : (fun p => o.out (Sum.inr p)) = ε := funext hε
  refine ⟨0, 1, 0, 0, L, D, D', o, o', m, m', hD, hD', ?_, hε', hno⟩
  rcases Nat.even_or_odd (D.numCrossings + D'.numCrossings) with he | ho
  · obtain ⟨_, -, hE, -⟩ := main 0 1 0 0 L D D' o o' m m' hD hD'
    exact (hno.false (hE he).some).elim
  · exact ho

end StandardForms.KhovanovRozansky
