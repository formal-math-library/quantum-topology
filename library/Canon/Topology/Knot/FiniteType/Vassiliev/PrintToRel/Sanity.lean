import Canon.Topology.Knot.FiniteType.Vassiliev.PrintToRel

namespace ChordDiagramAlgebra

/-- `printToRel` on the class of a chord diagram. -/
theorem printToRel_mk_single (R : Type*) [CommRing R] (D : LinearChordDiagram) :
    printToRel R (Submodule.Quotient.mk (Finsupp.single (ChordDiagram.mk D) 1)) =
      RingQuot.mkAlgHom R (LinearChordDiagram.circleRel R)
          (MonoidAlgebra.of R LinearChordDiagram D) := by
  rw [printToRel, Submodule.liftQ_apply, Finsupp.linearCombination_single, one_smul]
  rfl

/-- `printToRelDeg` on the class of a chord diagram. -/
theorem printToRelDeg_mk_single (R : Type*) [CommRing R] (n : ℕ) (D : LinearChordDiagram)
    (hD : (ChordDiagram.mk D).degree = n) :
    printToRelDeg R n (Submodule.Quotient.mk (Finsupp.single ⟨ChordDiagram.mk D, hD⟩ 1)) =
      RingQuot.mkAlgHom R (LinearChordDiagram.circleRel R)
          (MonoidAlgebra.of R LinearChordDiagram D) :=
  (Finsupp.linearCombination_single R 1 _).trans (one_smul R _)

/-- The class of any linear diagram in `A(○)` over `ℚ` is nonzero (the character sending
every diagram to `1`). -/
theorem mk_ne_zero_rat (D : LinearChordDiagram) :
    RingQuot.mkAlgHom ℚ (LinearChordDiagram.circleRel ℚ)
        (MonoidAlgebra.of ℚ LinearChordDiagram D) ≠ 0 := by
  intro h
  have := congrArg (RingQuot.liftAlgHom ℚ ⟨LinearChordDiagram.liftMul ℚ
    (fun _ : LinearChordDiagram => (1 : ℚ)) rfl (fun _ _ => (one_mul _).symm),
    fun {x y} hr => hr.map_eq _ (fun _ _ _ _ _ => by simp only [LinearChordDiagram.liftMul_of])
      fun _ _ _ => by simp only [LinearChordDiagram.liftMul_of]⟩) h
  rw [RingQuot.liftAlgHom_mkAlgHom_apply, LinearChordDiagram.liftMul_of, map_zero] at this
  exact one_ne_zero this

/-- The printed class of a diagram of degree one goes to a nonzero element of `A(○)` over `ℚ`.
Catalogue: qt-def-algebra-of-chord-diagrams-modulo-the-4t-relation. -/
theorem exists_printToRel_ne_zero :
    ∃ D : LinearChordDiagram, D.degree = 1 ∧
      printToRel ℚ (Submodule.Quotient.mk (Finsupp.single (ChordDiagram.mk D) 1)) ≠ 0 := by
  refine ⟨⟨1, fun i => if i = 0 then 1 else if i = 1 then 0 else i, fun i => ?_, fun i => ?_⟩,
    rfl, ?_⟩
  · split_ifs <;> first | omega | contradiction
  · split_ifs <;> omega
  · rw [printToRel, Submodule.liftQ_apply, Finsupp.linearCombination_single, one_smul]
    exact ChordDiagramAlgebra.mk_ne_zero_rat _

/-- In degree one, `printToRelDeg` sends the class of a diagram to a nonzero element over `ℚ`.
Catalogue: qt-def-algebra-of-chord-diagrams-modulo-the-4t-relation. -/
theorem exists_printToRelDeg_ne_zero :
    ∃ (D : LinearChordDiagram) (hD : (ChordDiagram.mk D).degree = 1),
      printToRelDeg ℚ 1 (Submodule.Quotient.mk (Finsupp.single ⟨ChordDiagram.mk D, hD⟩ 1)) ≠ 0 := by
  refine ⟨⟨1, fun i => if i = 0 then 1 else if i = 1 then 0 else i, fun i => ?_, fun i => ?_⟩,
    rfl, ?_⟩
  · split_ifs <;> first | omega | contradiction
  · split_ifs <;> omega
  · exact ((Finsupp.linearCombination_single ℚ 1 _).trans (one_smul ℚ _)).trans_ne
      (ChordDiagramAlgebra.mk_ne_zero_rat _)

/-- `printToRel` is onto: the classes of the diagrams span `A(○)`.
Catalogue: qt-def-algebra-of-chord-diagrams-modulo-the-4t-relation. -/
theorem printToRel_surjective (R : Type*) [CommRing R] : Function.Surjective (printToRel R) := by
  rw [← LinearMap.range_eq_top, eq_top_iff]
  set U := Submodule.span R {x : ChordDiagramAlgebra R | ∃ D : LinearChordDiagram,
      x = RingQuot.mkAlgHom R (LinearChordDiagram.circleRel R)
          (MonoidAlgebra.of R LinearChordDiagram D)}
  have hU : U ≤ LinearMap.range (printToRel R) := Submodule.span_le.2 fun _ ⟨D, hD⟩ =>
    ⟨_, (ChordDiagramAlgebra.printToRel_mk_single R D).trans hD.symm⟩
  refine le_trans ?_ hU
  have hmul : U * U ≤ U := by
    rw [Submodule.span_mul_span]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨D, rfl⟩, _, ⟨E, rfl⟩, rfl⟩
    refine Submodule.subset_span ⟨D.concat E, ?_⟩
    change _ * _ = _
    rw [← map_mul, LinearChordDiagram.of_concat]
  suffices h : ∀ x, x ∈ U from fun x _ => h x
  intro x
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective R (LinearChordDiagram.circleRel R) x
  induction y using MonoidAlgebra.induction_on with
  | of D => exact Submodule.subset_span ⟨D, rfl⟩
  | add a b ha hb => rw [map_add]; exact U.add_mem ha hb
  | smul r a ha => rw [map_smul]; exact U.smul_mem r ha

end ChordDiagramAlgebra
