/-
Tests for the right adjoint of a 1-morphism of the 2-category of Khovanov and Lauda.
-/
import Canon.Lemmas.Bicategory.ShiftedAdjunction
import Canon.Published3.KacMoody.RightAdjoint

/-!
# Tests for right adjoints in the 2-category of Khovanov and Lauda

* The right adjoint of `E_i 1_λ{t}` is `F_i{-c_{+i,λ} - t}`, that of `F_i 1_λ{t}` is
  `E_i{-c_{-i,λ} - t}` (`rightAdjoint_single`).
* In the graded 2-category of Khovanov and Lauda it is the right adjoint (`nonempty_adjunction`),
  and with another shift the left adjoint (`exists_adjunction`).
-/

namespace Published3.RightAdjointTest

open CategoryTheory Bicategory KacMoody PresentedBicategory QuantumGroup

universe u v w

variable {I : Type u} {X : Type v} [AddCommGroup X] (k : Type w) [CommRing k] (C : CartanDatum I)
  (α : I → X) (h : I → X →+ ℤ) (hα : ∀ i j, h i (α j) = C.cartan i j)

/-- The right adjoint of `E_i 1_λ{t}` is `F_i 1_{λ + α_i}{-c - t}` with `c = d_i (1 + ⟨h_i, λ⟩)`,
and that of `F_i 1_λ{t}` is `E_i 1_{λ - α_i}{-c - t}` with `c = d_i (1 - ⟨h_i, λ⟩)`. -/
theorem rightAdjoint_single (ε : ℤˣ) (i : I) (lam mu : X) (hs : wordAct (act α) [(ε, i)] lam = mu)
    (t : ℤ) :
    let g := rightAdjoint (Shifted.Hom.mk (a := ⟨PresentedBicategory.mk lam⟩)
      (b := ⟨(PresentedBicategory.mk mu : KhovanovLaudaTwoCategory.Diagrams k C α h)⟩)
      (homMk [(ε, i)] hs) t)
    g.hom.1 = [(-ε, i)] ∧ g.shift = -(C.d i * (1 + ε * h i lam)) - t :=
  ⟨rfl, congrArg (· - t) (zero_sub _)⟩

/-- A combination of diagrams that a relation makes equal to an identity. -/
theorem sub_one_mem_ideal {k : Type w} [CommRing k] {C : CartanDatum I} {α : I → X}
    {h : I → X →+ ℤ} {lam : X} {x : List (Letter I)}
    {ρ : PreCell k (Letter I) (Gen I X (LeftGen I X))}
    (hρ : ρ - 1 ∈ khovanovLaudaRel k α h C lam x x)
    (hm : ρ ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam x x) :
    ρ - 1 ∈ ideal k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
      (khovanovLaudaRel k α h C) lam x x :=
  mem_ideal_of_mem hρ (sub_mem hm (one_mem_cells _ _))

include hα

/-- `F_i` is right adjoint to `E_i`. -/
noncomputable def adjunctionE (i : I) (lam : X) : Adjunction
    (Presented.E i lam : (PresentedBicategory.mk lam : KhovanovLaudaTwoCategory.Diagrams k C α h) ⟶
      PresentedBicategory.mk (lam + α i)) (Presented.F i lam) where
  unit := Presented.unit i lam
  counit := Presented.counit i lam
  left_triangle := by
    simp only [leftZigzag, bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom,
      whiskerRightIso_hom, Iso.refl_hom, id_whiskerRight, Category.comp_id]
    simp only [Presented.unit_eq_cell, Presented.counit_eq_cell, associator_hom_eq_cell,
      leftUnitor_hom_eq_cell, rightUnitor_inv_eq_cell, whiskerLeft_cell, cell_whiskerRight,
      cell_comp_cell, cell_eq_cell_iff]
    have hm := sub_one_mem_ideal (k := k) (And.intro hα (Or.inl ⟨i, rfl, rfl, rfl⟩))
      (mul_mem_cells (gen_unit_mem_cells lam [(1, i)] i [])
        (gen_counit_mem_cells lam [] i [(1, i)]))
    simpa [gen, wordAct, Presented.E] using hm
  right_triangle := by
    simp only [rightZigzag, bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom,
      whiskerRightIso_hom, Iso.refl_hom, id_whiskerRight, Category.id_comp, Iso.symm_hom]
    simp only [Presented.unit_eq_cell, Presented.counit_eq_cell, associator_inv_eq_cell,
      leftUnitor_inv_eq_cell, rightUnitor_hom_eq_cell, whiskerLeft_cell, cell_whiskerRight,
      cell_comp_cell, cell_eq_cell_iff]
    have hm := sub_one_mem_ideal (k := k) (And.intro hα (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩)))
      (mul_mem_cells (gen_unit_mem_cells (lam + α i) [] i [(-1, i)])
        (gen_counit_mem_cells (lam + α i) [(-1, i)] i []))
    simpa [gen, wordAct, Presented.F] using hm

/-- `E_i` is right adjoint to `F_i`. -/
noncomputable def adjunctionF (i : I) (lam : X) : Adjunction
    (Presented.F i lam : (PresentedBicategory.mk (lam + α i) :
      KhovanovLaudaTwoCategory.Diagrams k C α h) ⟶ PresentedBicategory.mk lam)
    (Presented.E i lam) where
  unit := Presented.lunit i lam
  counit := Presented.lcounit i lam
  left_triangle := by
    simp only [leftZigzag, bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom,
      whiskerRightIso_hom, Iso.refl_hom, id_whiskerRight, Category.comp_id]
    simp only [Presented.lunit_eq_cell, Presented.lcounit_eq_cell, associator_hom_eq_cell,
      leftUnitor_hom_eq_cell, rightUnitor_inv_eq_cell, whiskerLeft_cell, cell_whiskerRight,
      cell_comp_cell, cell_eq_cell_iff]
    have hm := sub_one_mem_ideal (k := k)
      (And.intro hα (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩)))))
      (mul_mem_cells (gen_lunit_mem_cells (lam + α i) [(-1, i)] i [])
        (gen_lcounit_mem_cells (lam + α i) [] i [(-1, i)]))
    simpa [gen, wordAct, Presented.F] using hm
  right_triangle := by
    simp only [rightZigzag, bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom,
      whiskerRightIso_hom, Iso.refl_hom, id_whiskerRight, Category.id_comp, Iso.symm_hom]
    simp only [Presented.lunit_eq_cell, Presented.lcounit_eq_cell, associator_inv_eq_cell,
      leftUnitor_inv_eq_cell, rightUnitor_hom_eq_cell, whiskerLeft_cell, cell_whiskerRight,
      cell_comp_cell, cell_eq_cell_iff]
    have hm := sub_one_mem_ideal (k := k)
      (And.intro hα (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩))))
      (mul_mem_cells (gen_lunit_mem_cells lam [] i [(1, i)])
        (gen_lcounit_mem_cells lam [(1, i)] i []))
    simpa [gen, wordAct, Presented.E] using hm

/-- A single term with a shift has the right adjoint `rightAdjoint`. -/
theorem nonempty_adjunction_single (l : ℤˣ × I) (lam mu : X) (hs : wordAct (act α) [l] lam = mu)
    (t : ℤ) : letI := KhovanovLaudaTwoCategory.diagramGrading k C α h hα
    let f := Shifted.shift (homMk [l] hs : (PresentedBicategory.mk lam :
      KhovanovLaudaTwoCategory.Diagrams k C α h) ⟶ PresentedBicategory.mk mu) t
    Nonempty (Adjunction f (rightAdjoint f)) := by
  let _ := KhovanovLaudaTwoCategory.diagramGrading k C α h hα
  obtain ⟨ε, i⟩ := l
  rcases Int.units_eq_one_or ε with rfl | rfl
  · have e1 : lam + α i = mu := by simpa [act, wordAct] using hs
    subst e1
    refine ⟨Shifted.adjunction (adjunctionE k C α h hα i lam) (n := C.d i * (1 + h i lam)) ?_ ?_ ?_⟩
    · rw [show (adjunctionE k C α h hα i lam).unit = _ from Presented.unit_eq_cell i lam]
      exact KhovanovLaudaTwoCategory.cell_mem_deg k C α h hα rfl _ (gen_unit_mem_cells lam [] i [])
        (ι_mem_homogeneousPart ([], Gen.unit i _, []))
    · rw [show (adjunctionE k C α h hα i lam).counit = _ from Presented.counit_eq_cell i lam]
      refine KhovanovLaudaTwoCategory.cell_mem_deg k C α h hα _ rfl
        (gen_counit_mem_cells (lam + α i) [] i [])
        (mem_homogeneousPart_of_eq
          (ι_mem_homogeneousPart ([], Gen.counit i _, [])) ?_)
      change (C.d i : ℤ) * (1 - h i (lam + α i)) = _
      rw [map_add, hα, C.cartan_diag]
      ring
    · change t + (0 - (C.d i : ℤ) * (1 + ((1 : ℤˣ) : ℤ) * h i lam) - t) = _
      simp
  · have e1 : mu + α i = lam := by
      rw [← hs]
      simp [act, wordAct]
    subst e1
    refine ⟨Shifted.adjunction (adjunctionF k C α h hα i mu)
      (n := C.d i * (1 - h i (mu + α i))) ?_ ?_ ?_⟩
    · rw [show (adjunctionF k C α h hα i mu).unit = _ from Presented.lunit_eq_cell i mu]
      exact KhovanovLaudaTwoCategory.cell_mem_deg k C α h hα rfl _
        (gen_lunit_mem_cells (mu + α i) [] i [])
        (ι_mem_homogeneousPart ([], Gen.lunit i _, []))
    · rw [show (adjunctionF k C α h hα i mu).counit = _ from Presented.lcounit_eq_cell i mu]
      refine KhovanovLaudaTwoCategory.cell_mem_deg k C α h hα _ rfl
        (gen_lcounit_mem_cells mu [] i [])
        (mem_homogeneousPart_of_eq
          (ι_mem_homogeneousPart ([], Gen.lcounit i _, [])) ?_)
      change (C.d i : ℤ) * (1 + h i mu) = _
      rw [map_add, hα, C.cartan_diag]
      ring
    · change t + (0 - (C.d i : ℤ) * (1 + ((-1 : ℤˣ) : ℤ) * h i (mu + α i)) - t) = _
      simp only [Units.val_neg, Units.val_one]
      ring

/-- **The right adjoint.** In the graded 2-category of Khovanov and Lauda each 1-morphism
`E_s 1_λ{t}` has the right adjoint `rightAdjoint`. -/
theorem nonempty_adjunction : letI := KhovanovLaudaTwoCategory.diagramGrading k C α h hα
    ∀ {lam mu : Shifted (KhovanovLaudaTwoCategory.Diagrams k C α h)} (f : lam ⟶ mu),
      Nonempty (Bicategory.Adjunction f (rightAdjoint f)) := by
  let _ := KhovanovLaudaTwoCategory.diagramGrading k C α h hα
  have key (s : List (ℤˣ × I)) : ∀ (lam mu : X) (hs : wordAct (act α) s lam = mu) (t : ℤ),
      let f := Shifted.shift (homMk s hs : (PresentedBicategory.mk lam :
        KhovanovLaudaTwoCategory.Diagrams k C α h) ⟶ PresentedBicategory.mk mu) t
      Nonempty (Bicategory.Adjunction f (rightAdjoint f)) := by
    induction s with
    | nil =>
      intro lam mu hs t
      obtain rfl : lam = mu := hs
      exact ⟨Shifted.adjunction (Adjunction.id _) (n := 0) (Grading.rightUnitor_inv_mem _)
        (Grading.mem_of_eq neg_zero.symm (Grading.rightUnitor_hom_mem _))
        ((add_sub_cancel t 0).trans neg_zero.symm)⟩
    | cons l s ih =>
      intro lam mu hs t
      obtain ⟨adj⟩ := ih lam _ rfl t
      obtain ⟨adj'⟩ := nonempty_adjunction_single k C α h hα l (wordAct (act α) s lam) mu hs 0
      refine ⟨?_⟩
      convert adj.comp adj' using 1
      · exact Shifted.Hom.ext (Subtype.ext rfl) (add_zero t).symm
      · refine Shifted.Hom.ext (Subtype.ext ?_) ?_
        · change adjointSequence (l :: s) = adjointSequence s ++ adjointSequence [l]
          simp [adjointSequence]
        · have (a c : ℤ) : a - c - t = 0 - c - 0 + (a - t) := by ring
          exact this _ _
  rintro ⟨⟨lam⟩⟩ ⟨⟨mu⟩⟩ ⟨⟨s, hs⟩, t⟩
  exact key s lam mu hs t

/-- The left adjoint has the same signed sequence and another shift. -/
theorem exists_adjunction : letI := KhovanovLaudaTwoCategory.diagramGrading k C α h hα
    ∀ {lam mu : Shifted (KhovanovLaudaTwoCategory.Diagrams k C α h)} (f : lam ⟶ mu),
      ∃ n, Nonempty (Bicategory.Adjunction (Shifted.Hom.mk (rightAdjoint f).hom n : mu ⟶ lam)
        f) := by
  let _ := KhovanovLaudaTwoCategory.diagramGrading k C α h hα
  intro lam mu f
  let g : mu ⟶ lam := Shifted.Hom.mk (rightAdjoint f).hom
    (adjointShift α C h (rightAdjoint f).hom.1 mu.as.as - f.shift)
  have hg : rightAdjoint g = f :=
    Shifted.Hom.ext (Subtype.ext (show adjointSequence (adjointSequence f.hom.1) = f.hom.1 by
      simp [adjointSequence, List.map_reverse, Function.comp_def])) (sub_sub_cancel _ _)
  exact ⟨_, hg ▸ nonempty_adjunction k C α h hα g⟩

end Published3.RightAdjointTest
