import Canon.Topology.Knot.FiniteType.ChordDiagram.Long
import Canon.Topology.Knot.FiniteType.Vassiliev.PrintQuotient

noncomputable section

namespace ChordDiagramGrading

open PrintQuotient

variable (R : Type*) [CommRing R]

/-- A circular 4T relator of order `n`, as the module writes it, lies in the span of all 4T
elements among chord diagrams. -/
theorem relator_mem_circFourTerm {D₁ D₂ D₃ D₄ : LinearChordDiagram}
    (h : LinearChordDiagram.IsFourTerm D₁ D₂ D₃ D₄) :
    (Finsupp.single (ChordDiagram.mk D₂) 1 - Finsupp.single (ChordDiagram.mk D₁) 1 +
      Finsupp.single (ChordDiagram.mk D₄) 1 - Finsupp.single (ChordDiagram.mk D₃) 1 :
        ChordDiagram →₀ R) ∈ circFourTerm R := by
  have e : (Finsupp.single (ChordDiagram.mk D₂) 1 - Finsupp.single (ChordDiagram.mk D₁) 1 +
      Finsupp.single (ChordDiagram.mk D₄) 1 - Finsupp.single (ChordDiagram.mk D₃) 1 :
        ChordDiagram →₀ R) =
      Finsupp.single (ChordDiagram.mk D₂) 1 + Finsupp.single (ChordDiagram.mk D₄) 1 -
        Finsupp.single (ChordDiagram.mk D₁) 1 - Finsupp.single (ChordDiagram.mk D₃) 1 := by
    abel
  rw [e]
  exact Submodule.subset_span ⟨D₁, D₂, D₃, D₄, h, rfl⟩

/-- The additive group of `⨁ₙ A^fr_n`, summand by summand. (The summands carry the quotient's
own additive monoid, which instance search does not match with that of the quotient's group.) -/
local instance : AddCommGroup (DirectSum ℕ (ChordDiagram.FramedModule R)) :=
  @DirectSum.instAddCommGroup ℕ (ChordDiagram.FramedModule R) fun _ => inferInstance

/-- The class of a chord diagram in the summand of its own order. -/
def ofDiagram (C : ChordDiagram) : DirectSum ℕ (ChordDiagram.FramedModule R) :=
  DirectSum.lof R ℕ (ChordDiagram.FramedModule R) C.degree
    (Submodule.Quotient.mk (.single ⟨C, rfl⟩ 1))

/-- The class of a chord diagram may be read in any summand whose index is provably its order. -/
theorem ofDiagram_eq {n : ℕ} (C : ChordDiagram) (h : C.degree = n) :
    ofDiagram R C = DirectSum.lof R ℕ (ChordDiagram.FramedModule R) n
      (Submodule.Quotient.mk (.single ⟨C, h⟩ 1)) := by
  subst h
  rfl

/-- The map from the order-`n` summand to the printed quotient, a diagram to its class. -/
def toPrinted (n : ℕ) :
    ChordDiagram.FramedModule R n →ₗ[R] (ChordDiagram →₀ R) ⧸ circFourTerm R :=
  (ChordDiagram.fourTermRelators R n).liftQ
    ((circFourTerm R).mkQ ∘ₗ Finsupp.lmapDomain R R Subtype.val) <|
    Submodule.span_le.2 fun _ ⟨D, h, h4, hx⟩ => by
      subst hx
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      simp only [map_sub, map_add, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
      exact relator_mem_circFourTerm R h4

/-- On generators, `toPrinted` sends the class of a diagram to the class of the same diagram. -/
theorem toPrinted_mk {n : ℕ} (C : {C : ChordDiagram // C.degree = n}) (r : R) :
    toPrinted R n (Submodule.Quotient.mk (.single C r)) =
      Submodule.Quotient.mk (.single C.1 r) := by
  change Submodule.Quotient.mk (Finsupp.mapDomain Subtype.val (Finsupp.single C r)) = _
  rw [Finsupp.mapDomain_single]

/-- The map from the printed quotient to the direct sum, a diagram to its class in its order. -/
def fromPrinted :
    ((ChordDiagram →₀ R) ⧸ circFourTerm R) →ₗ[R] DirectSum ℕ (ChordDiagram.FramedModule R) :=
  (circFourTerm R).liftQ (Finsupp.linearCombination R (ofDiagram R)) <|
    Submodule.span_le.2 fun _ ⟨D₁, D₂, D₃, D₄, h4, hx⟩ => by
      subst hx
      obtain ⟨h2, h3, h4', -⟩ := id h4
      have hx : (Finsupp.single ⟨ChordDiagram.mk D₂, h2⟩ 1 -
          Finsupp.single ⟨ChordDiagram.mk D₁, rfl⟩ 1 +
          Finsupp.single ⟨ChordDiagram.mk D₄, h4'⟩ 1 -
          Finsupp.single ⟨ChordDiagram.mk D₃, h3⟩ 1 :
            {C : ChordDiagram // C.degree = D₁.degree} →₀ R) ∈
          ChordDiagram.fourTermRelators R D₁.degree :=
        Submodule.subset_span ⟨![D₁, D₂, D₃, D₄], fun i => by
          fin_cases i <;> simp [h2, h3, h4'], h4, rfl⟩
      have key : (DirectSum.lof R ℕ (ChordDiagram.FramedModule R) D₁.degree ∘ₗ
          (ChordDiagram.fourTermRelators R _).mkQ)
          (Finsupp.single ⟨ChordDiagram.mk D₂, h2⟩ 1 -
            Finsupp.single ⟨ChordDiagram.mk D₁, rfl⟩ 1 +
            Finsupp.single ⟨ChordDiagram.mk D₄, h4'⟩ 1 -
            Finsupp.single ⟨ChordDiagram.mk D₃, h3⟩ 1) = 0 := by
        rw [LinearMap.comp_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).2 hx,
          map_zero]
      simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_add,
        Finsupp.linearCombination_single, one_smul]
      rw [ofDiagram_eq R (ChordDiagram.mk D₁) (rfl : D₁.degree = D₁.degree),
        ofDiagram_eq R (ChordDiagram.mk D₂) h2, ofDiagram_eq R (ChordDiagram.mk D₃) h3,
        ofDiagram_eq R (ChordDiagram.mk D₄) h4']
      simp only [map_sub, map_add, LinearMap.comp_apply, Submodule.mkQ_apply] at key
      rw [← key]
      abel

/-- On generators, `fromPrinted` sends the class of a diagram to its class in its own order. -/
theorem fromPrinted_mk (C : ChordDiagram) :
    fromPrinted R (Submodule.Quotient.mk (.single C 1)) = ofDiagram R C := by
  change Finsupp.linearCombination R (ofDiagram R) (Finsupp.single C 1) = _
  rw [Finsupp.linearCombination_single]
  exact one_smul R _

/-- `⨁ₙ A^fr_n` agrees with the printed quotient: all chord diagrams modulo the span of all 4T
elements, a diagram going to its class. -/
def gradedEquivPrinted :
    DirectSum ℕ (ChordDiagram.FramedModule R) ≃ₗ[R] (ChordDiagram →₀ R) ⧸ circFourTerm R :=
  LinearEquiv.ofLinearMap (DirectSum.toModule R ℕ _ (toPrinted R)) (fromPrinted R)
    (Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun C => LinearMap.ext_ring (by
      change DirectSum.toModule R ℕ _ (toPrinted R)
        (fromPrinted R (Submodule.Quotient.mk (.single C 1))) = Submodule.Quotient.mk (.single C 1)
      rw [fromPrinted_mk, ofDiagram, DirectSum.toModule_lof, toPrinted_mk])))
    (DirectSum.linearMap_ext R fun n => Submodule.linearMap_qext _
      (Finsupp.lhom_ext' fun C => LinearMap.ext_ring (by
        change fromPrinted R (DirectSum.toModule R ℕ _ (toPrinted R)
            (DirectSum.lof R ℕ (ChordDiagram.FramedModule R) n
              (Submodule.Quotient.mk (.single C 1)))) =
          DirectSum.lof R ℕ (ChordDiagram.FramedModule R) n (Submodule.Quotient.mk (.single C 1))
        rw [DirectSum.toModule_lof, toPrinted_mk, fromPrinted_mk, ofDiagram_eq R C.1 C.2])))

/-- On the class of a diagram of order `n`, `gradedEquivPrinted` gives the class of that diagram. -/
theorem gradedEquivPrinted_lof {n : ℕ} (C : {C : ChordDiagram // C.degree = n}) (r : R) :
    gradedEquivPrinted R
        (DirectSum.lof R ℕ (ChordDiagram.FramedModule R) n
          (Submodule.Quotient.mk (.single C r))) =
      Submodule.Quotient.mk (.single C.1 r) := by
  change DirectSum.toModule R ℕ _ (toPrinted R)
    (DirectSum.lof R ℕ (ChordDiagram.FramedModule R) n (Submodule.Quotient.mk (.single C r))) = _
  rw [DirectSum.toModule_lof, toPrinted_mk]

end ChordDiagramGrading
