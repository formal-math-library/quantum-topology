/-
Tests for the homomorphism that removes the marked points of a surface.
-/
import Canon.Published3.Surface.PunctureMap
import Canon.Lemmas.Surface.MappingClassExamples

/-!
# Tests for `Published3.Surface.punctureMap`

The class of a diffeomorphism `f` goes to the class of every diffeomorphism of the punctured surface
that agrees with `f` there.  Without marked points nothing is removed, and the homomorphism is an
isomorphism.  On the torus with the marked point `(1, 1)` the linear diffeomorphisms of different
matrices of `SL(2, ℤ)` still have different classes after the marked point has been removed.
-/

noncomputable section

namespace Published3.Surface.PunctureMapTest

open Set
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {P : Set S}

/-- The class of `f` goes to the class of every diffeomorphism of the punctured surface that agrees
with `f` outside the marked points. -/
theorem mk_eq (f : Surface.diffeoGroup o P)
    (g : Surface.diffeoGroup (o.restrictOpens (QuantumRep.punctured P))
      (∅ : Set (QuantumRep.punctured P)))
    (h : ∀ x : QuantumRep.punctured P,
      (((g : QuantumRep.punctured P ≃ₜ QuantumRep.punctured P) x : QuantumRep.punctured P) : S) =
        (f : S ≃ₜ S) x) :
    punctureMap o P (QuotientGroup.mk f) = QuotientGroup.mk g :=
  congrArg QuotientGroup.mk <| Subtype.ext <| Homeomorph.ext fun x => Subtype.ext (h x).symm

section Empty

/-- Every point survives when no point is removed. -/
theorem mem_punctured_empty (x : S) : x ∈ QuantumRep.punctured (∅ : Set S) := by
  rw [QuantumRep.mem_punctured, closure_empty]
  exact notMem_empty x

/-- The surface with no point removed is the surface. -/
def unpunctured : QuantumRep.punctured (∅ : Set S) ≃ₜ S where
  toFun x := x
  invFun x := ⟨x, mem_punctured_empty x⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val
  continuous_invFun := continuous_id.subtype_mk _

omit [IsManifold I ∞ S] in
/-- The identification of the surface with the surface from which no point is removed is smooth. -/
theorem contMDiff_unpunctured_symm : ContMDiff I I ∞ (unpunctured (S := S)).symm := by
  rw [← ContMDiff.subtypeVal_comp_iff]
  exact contMDiff_id

/-- The surface with no point removed has the same diffeomorphisms as the surface. -/
theorem exists_punctureDiffeo_eq
    (g : Surface.diffeoGroup (o.restrictOpens (QuantumRep.punctured (∅ : Set S)))
      (∅ : Set (QuantumRep.punctured (∅ : Set S)))) :
    ∃ f : Surface.diffeoGroup o (∅ : Set S), punctureDiffeo o ∅ f = g ∧
      ∀ x, (f : S ≃ₜ S) x = g.1 (unpunctured.symm x) := by
  set f : S ≃ₜ S := (unpunctured.symm.trans g.1).trans unpunctured
  have hfP : f '' (∅ : Set S) = ∅ := image_empty _
  have h1 : ContMDiff I I ∞ f :=
    contMDiff_subtype_val.comp (g.2.1.1.1.comp contMDiff_unpunctured_symm)
  have h2 : ContMDiff I I ∞ f.symm :=
    contMDiff_subtype_val.comp (g.2.1.1.2.1.comp contMDiff_unpunctured_symm)
  refine ⟨⟨f, ⟨⟨h1, h2, ?_⟩, fun x hx => ?_⟩, hfP⟩, rfl, fun _ => rfl⟩
  · have h3 := g.2.1.1.2.2
    rw [Manifold.Orientation.preserves_iff] at h3 ⊢
    intro x
    obtain ⟨A, hA, hAo⟩ := h3 (unpunctured.symm x)
    exact ⟨A, fun v => (hA v).trans <| DFunLike.congr_fun
      (QuantumRep.mfderiv_puncturedHomeo f hfP h1 (unpunctured.symm x)) v, hAo⟩
  · exact congrArg Subtype.val (g.2.1.2 (unpunctured.symm x)
      (ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val.2 hx))

/-- **No marked points.**  When there is nothing to remove the homomorphism is an isomorphism. -/
theorem bijective_of_empty (o : Manifold.Orientation I S) :
    Function.Bijective (punctureMap o (∅ : Set S)) := by
  constructor
  · refine (injective_iff_map_eq_one (punctureMap o (∅ : Set S))).2 fun φ hφ => ?_
    obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
    obtain ⟨F, hF, hs, h0, h1⟩ := (QuotientGroup.eq_one_iff _).1 hφ
    choose G hG hGF using fun t => exists_punctureDiffeo_eq ⟨F t, hF t⟩
    refine (QuotientGroup.eq_one_iff _).2 ⟨fun t => G t, fun t => (G t).2, ?_, ?_, ?_⟩
    · have h : (fun p : ℝ × S => (G p.1 : S ≃ₜ S) p.2) =
          fun p : ℝ × S => (F p.1 (unpunctured.symm p.2) : S) := funext fun p => hGF p.1 p.2
      rw [h]
      exact contMDiff_subtype_val.comp
        (hs.comp (contMDiff_fst.prodMk (contMDiff_unpunctured_symm.comp contMDiff_snd)))
    · refine Homeomorph.ext fun x => ?_
      rw [hGF 0 x]
      exact congrArg Subtype.val (DFunLike.congr_fun h0 (unpunctured.symm x))
    · refine Homeomorph.ext fun x => ?_
      rw [hGF 1 x]
      exact congrArg Subtype.val (DFunLike.congr_fun h1 (unpunctured.symm x))
  · intro ψ
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective ψ
    obtain ⟨f, hf, -⟩ := exists_punctureDiffeo_eq g
    exact ⟨QuotientGroup.mk f, congrArg QuotientGroup.mk hf⟩

end Empty

section Torus

variable (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle))

/-- The linear diffeomorphism of the torus of a matrix of `SL(2, ℤ)` fixes the point `(1, 1)`. -/
theorem linear_mem (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    (Torus.slDiffeo o A : Circle × Circle ≃ₜ Circle × Circle) ∈ Surface.diffeoGroup o {1} := by
  refine ⟨(Torus.slDiffeo o A).2.1, ?_⟩
  change _ '' _ = _
  rw [image_singleton, Torus.slDiffeo_apply]
  simp

/-- **The torus with one marked point.**  The linear diffeomorphisms of different matrices of
`SL(2, ℤ)` are not isotopic on the torus without the point `(1, 1)`. -/
theorem injective_torus : Function.Injective fun A : Matrix.SpecialLinearGroup (Fin 2) ℤ =>
    punctureMap o {1} (QuotientGroup.mk ⟨Torus.slDiffeo o A, linear_mem o A⟩) := by
  intro A B hAB
  obtain ⟨F, -, hs, h0, h1⟩ := Surface.Mod.mk_eq_mk_iff.1 hAB
  -- both matrices act in the same way on the classes of the loops off the removed point
  have key : ∀ γ : C(Circle, Circle × Circle), (∀ z, γ z ≠ 1) →
      A.1.mulVec (Torus.loopClass γ) = B.1.mulVec (Torus.loopClass γ) := by
    intro γ hγ
    have hm : ∀ z, γ z ∈ QuantumRep.punctured ({1} : Set (Circle × Circle)) := fun z => by
      rw [QuantumRep.mem_punctured, closure_singleton]
      exact hγ z
    rw [← Torus.loopClass_monomialMap_comp, ← Torus.loopClass_monomialMap_comp]
    refine Torus.loopClass_eq_of_homotopic ⟨⟨⟨fun p => (F p.1 ⟨γ p.2, hm p.2⟩ : Circle × Circle),
      ?_⟩, fun z => ?_, fun z => ?_⟩⟩
    · exact continuous_subtype_val.comp (hs.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk
          ((γ.continuous.comp continuous_snd).subtype_mk fun p => hm p.2)))
    · exact congrArg Subtype.val (DFunLike.congr_fun h0 ⟨γ z, hm z⟩)
    · exact congrArg Subtype.val (DFunLike.congr_fun h1 ⟨γ z, hm z⟩)
  have hne : (-1 : Circle) ≠ 1 := fun h => by
    have h1 := congrArg (fun z : Circle => (z : ℂ)) h
    norm_num at h1
  let γ₁ : C(Circle, Circle × Circle) := ⟨fun z => (z, -1), by fun_prop⟩
  let γ₂ : C(Circle, Circle × Circle) := ⟨fun z => (-1, z), by fun_prop⟩
  have e₁ : Torus.loopClass γ₁ = ![1, 0] := by
    change ![Circle.degree (ContinuousMap.id Circle),
      Circle.degree (ContinuousMap.const Circle (-1))] = _
    rw [Circle.degree_id, Circle.degree_const]
  have e₂ : Torus.loopClass γ₂ = ![0, 1] := by
    change ![Circle.degree (ContinuousMap.const Circle (-1)),
      Circle.degree (ContinuousMap.id Circle)] = _
    rw [Circle.degree_id, Circle.degree_const]
  have h1 := key γ₁ fun z h => hne (congrArg Prod.snd h)
  have h2 := key γ₂ fun z h => hne (congrArg Prod.fst h)
  rw [e₁] at h1
  rw [e₂] at h2
  ext i j
  fin_cases j
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h1 i
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h2 i

end Torus

end Published3.Surface.PunctureMapTest

end
