import Canon.Topology.Knot.FiniteType.ChordDiagram.Bialgebra

noncomputable section

namespace ChordDiagramBialgebraAgreement2

open LinearChordDiagram

/-- The counit on the class of a linear diagram: `ε(D) = 1` if `D` has no chord, `0` otherwise.
Module: `Canon.Topology.Knot.FiniteType.ChordDiagram.Bialgebra`.
Catalogue: qt-def-unit-and-counit-of-the-chord-diagram-bialgebra. -/
theorem counit_mk (R : Type*) [CommRing R] (D : LinearChordDiagram) :
    ChordDiagramAlgebra.counit R (ChordDiagramAlgebra.mk R D) = if D.degree = 0 then 1 else 0 := by
  rw [ChordDiagramAlgebra.counit, ChordDiagramAlgebra.mk, RingQuot.liftAlgHom_mkAlgHom_apply,
    LinearChordDiagram.liftMul_of]

/-- A linear diagram of order `0` is the empty diagram.
Module: `Canon.Topology.Knot.FiniteType.ChordDiagram.Bialgebra`.
Catalogue: qt-def-unit-and-counit-of-the-chord-diagram-bialgebra. -/
theorem eq_empty_of_degree_eq_zero {D : LinearChordDiagram} (h : D.degree = 0) :
    D = LinearChordDiagram.empty := by
  refine LinearChordDiagram.ext h (funext fun i => ?_)
  exact (D.pair_eq_self i).2 (by rw [h]; exact Nat.zero_le _)

/-- `D` has order `0` exactly when it is the empty diagram.
Module: `Canon.Topology.Knot.FiniteType.ChordDiagram.Bialgebra`.
Catalogue: qt-def-unit-and-counit-of-the-chord-diagram-bialgebra. -/
theorem degree_eq_zero_iff (D : LinearChordDiagram) :
    D.degree = 0 ↔ D = LinearChordDiagram.empty :=
  ⟨eq_empty_of_degree_eq_zero, fun h => h ▸ rfl⟩

/-- `ε ∘ ι = id`: the counit is a left inverse of the unit `ι = Algebra.ofId`.
Module: `Canon.Topology.Knot.FiniteType.ChordDiagram.Bialgebra`.
Catalogue: qt-def-unit-and-counit-of-the-chord-diagram-bialgebra. -/
theorem counit_comp_ofId (R : Type*) [CommRing R] :
    (ChordDiagramAlgebra.counit R).comp (Algebra.ofId R (ChordDiagramAlgebra R)) =
      AlgHom.id R R :=
  AlgHom.ext fun r => (ChordDiagramAlgebra.counit R).commutes r

/-- The value of a linear form on `A^fr_n` at a chord diagram of order `n`, `0` off order `n`.
Module: `Canon.Topology.Knot.FiniteType.ChordDiagram.Bialgebra`.
Catalogue: qt-not-spaces-of-weight-systems-of-order-n. -/
def dualToFun (R : Type*) [CommRing R] (n : ℕ)
    (φ : Module.Dual R (ChordDiagram.FramedModule R n)) : ChordDiagram → R := fun C =>
  if h : C.degree = n then φ (Submodule.Quotient.mk (Finsupp.single ⟨C, h⟩ 1)) else 0

/-- The function of a linear form on `A^fr_n` satisfies every four-term relation
`D₂ - D₁ + D₄ - D₃ = 0`: among the diagrams of order `n` the relation is the image of a
four-term relator, and off order `n` all four values are zero.
Module: `Canon.Topology.Knot.FiniteType.ChordDiagram.Bialgebra`.
Catalogue: qt-not-spaces-of-weight-systems-of-order-n. -/
theorem dualToFun_fourTerm (R : Type*) [CommRing R] (n : ℕ)
    (φ : Module.Dual R (ChordDiagram.FramedModule R n)) {D₁ D₂ D₃ D₄ : LinearChordDiagram}
    (h4 : IsFourTerm D₁ D₂ D₃ D₄) :
    dualToFun R n φ (.mk D₂) - dualToFun R n φ (.mk D₁) + dualToFun R n φ (.mk D₄) -
      dualToFun R n φ (.mk D₃) = 0 := by
  obtain ⟨h1, h2, h3, -⟩ := id h4
  have e1 : (ChordDiagram.mk D₁).degree = D₁.degree := rfl
  have e2 : (ChordDiagram.mk D₂).degree = D₁.degree := h1
  have e3 : (ChordDiagram.mk D₃).degree = D₁.degree := h2
  have e4 : (ChordDiagram.mk D₄).degree = D₁.degree := h3
  by_cases h0 : D₁.degree = n
  · have hx : (Finsupp.single ⟨ChordDiagram.mk D₂, e2.trans h0⟩ 1 -
        Finsupp.single ⟨ChordDiagram.mk D₁, e1.trans h0⟩ 1 +
        Finsupp.single ⟨ChordDiagram.mk D₄, e4.trans h0⟩ 1 -
        Finsupp.single ⟨ChordDiagram.mk D₃, e3.trans h0⟩ (1 : R)) ∈
        ChordDiagram.fourTermRelators R n :=
      Submodule.subset_span ⟨![D₁, D₂, D₃, D₄], fun i => by
        fin_cases i
        exacts [e1.trans h0, e2.trans h0, e3.trans h0, e4.trans h0], h4, rfl⟩
    have := congrArg φ ((Submodule.Quotient.mk_eq_zero _).2 hx)
    rw [map_zero, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_add,
      Submodule.Quotient.mk_sub, map_sub, map_add, map_sub] at this
    simp only [dualToFun]
    rw [dif_pos (e2.trans h0), dif_pos (e1.trans h0), dif_pos (e4.trans h0),
      dif_pos (e3.trans h0)]
    exact this
  · simp only [dualToFun]
    rw [dif_neg (fun e => h0 (e2.symm.trans e)), dif_neg (fun e => h0 (e1.symm.trans e)),
      dif_neg (fun e => h0 (e4.symm.trans e)), dif_neg (fun e => h0 (e3.symm.trans e))]
    abel

/-- `W^fr_n = Hom(A^fr_n, R)`: a function `w` on the chord diagrams that satisfies the four-term
relations among the diagrams of order `n` is given on these diagrams by exactly one linear form
on `A^fr_n`. With `dualToFun_fourTerm`, the linear forms on `A^fr_n` are the framed weight
systems of order `n`.
Module: `Canon.Topology.Knot.FiniteType.ChordDiagram.Bialgebra`.
Catalogue: qt-not-spaces-of-weight-systems-of-order-n. -/
theorem existsUnique_dual_of_fourTerm (R : Type*) [CommRing R] (n : ℕ) (w : ChordDiagram → R)
    (hw : ∀ D₁ D₂ D₃ D₄ : LinearChordDiagram, D₁.degree = n → IsFourTerm D₁ D₂ D₃ D₄ →
      w (.mk D₂) - w (.mk D₁) + w (.mk D₄) - w (.mk D₃) = 0) :
    ∃! φ : Module.Dual R (ChordDiagram.FramedModule R n),
      ∀ C : {C : ChordDiagram // C.degree = n},
        φ (Submodule.Quotient.mk (Finsupp.single C 1)) = w C.1 := by
  have hle : ChordDiagram.fourTermRelators R n ≤
      LinearMap.ker (Finsupp.linearCombination R fun C : {C : ChordDiagram // C.degree = n} =>
        w C.1) := by
    rw [ChordDiagram.fourTermRelators, Submodule.span_le]
    rintro _ ⟨D, hD, h4, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_add,
      Finsupp.linearCombination_single, one_smul]
    exact hw _ _ _ _ (hD 0) h4
  refine ⟨(ChordDiagram.fourTermRelators R n).liftQ _ hle, fun C => ?_, fun ψ hψ => ?_⟩
  · rw [Submodule.liftQ_apply, Finsupp.linearCombination_single, one_smul]
  · refine Submodule.linearMap_qext _ (Finsupp.lhom_ext fun C r => ?_)
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply,
      Submodule.liftQ_apply, Finsupp.linearCombination_single]
    rw [show Finsupp.single C r = r • Finsupp.single C (1 : R) by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one], Submodule.Quotient.mk_smul, map_smul, hψ C]

end ChordDiagramBialgebraAgreement2
