/-
The sphere without points in the theory of a modular category.
-/
import Canon.DGGPR.Proofs.Spanning.FingerSpanning
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.BallBasis

/-!
# The sphere without points

A strand coloured by the unit object can be inserted beside every strand, so the sphere without
points is spanned by the image of a cap over a sphere with two points coloured by the unit, whose
space is a line.  A ball closed by a roof spans it.

## Main results

* `BordismPresentation.ModularFunctor.HasInvariantValue.finrank_faceSphere_unit_le`.
* `BordismPresentation.ModularFunctor.HasInvariantValue.bijective_ballMap_roof`.
-/

open scoped ContDiff
open Set Function AlgebraicTopology BordismB RibbonGraphB CategoryTheory MonoidalCategory
open DGGPR DGGPR.Spanning TensorCat
open Canon.SpinTQFT

noncomputable section

namespace BordismPresentation.ModularFunctor

variable {C : Type 1} [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} [Fintype (TensorCat.SimpleClass C)]

omit [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
  [Fintype (TensorCat.SimpleClass C)] in
/-- The endomorphisms of the unit form a line. -/
theorem finrank_end_unit [IsFusion ℂ C] : Module.finrank ℂ (𝟙_ C ⟶ 𝟙_ C) = 1 :=
  have := IsFusion.simple_unit ℂ C
  finrank_eq_one (𝟙 (𝟙_ C)) (id_nonzero _) fun w =>
    exists_smul_id_eq (IsFusion.unit_end (k := ℂ) (C := C)) w

/-- The sphere without points has at most one dimension. -/
theorem HasInvariantValue.finrank_faceSphere_unit_le (h : IsModular ℂ θ) {I : InvariantData θ}
    {D : ℂ} {T : GraphTheory C} (hD : D ^ 2 = premodularDim ℂ θ)
    (hT : HasInvariantValue I D T) :
    Module.finrank ℂ (T.functor.obj
      ⟨faceSphere (Boundary.empty : Boundary C)⟩) ≤ 1 := by
  have := h.1.1
  have h1 : Simple (𝟙_ C) := IsFusion.simple_unit ℂ C
  obtain ⟨Z, hZ, hval⟩ := hT
  set S := faceSphere (Boundary.empty : Boundary C)
  obtain ⟨σ, -, hσ⟩ := Finger.exists_site S (x := facePoint 0)
    (by rintro ⟨_, ⟨⟨a, ha⟩, rfl⟩, -⟩; exact ha.elim) (𝟙_ C)
  set cap : (⟨σ.surface⟩ : Cob (cobordismLaws C)) ⟶ ⟨S⟩ :=
    Cob.homMk (S := ⟨σ.surface⟩) (T := ⟨S⟩) σ.cap σ.isAdmissible_cap
  have hins := exists_vector_eq_hasStrandAt (L := cobordismLaws C) θ hZ.congr (G := 𝟙_ C)
    (fun A _ => ⟨(ρ_ A).inv, (ρ_ A).hom, (ρ_ A).inv_hom_id⟩)
    (hZ.eq_of_eval_eq isFiniteTensorCategory_of_isFusion h1 h.1.2
      (isDistinguishedInvertible_unit h) I.isMul I.isCounit I.isIntegral.2 I.isTrace)
  -- every filling factors through the cap
  have hsurj : LinearMap.range (T.functor.map cap).hom.hom = ⊤ := by
    rw [eq_top_iff, ← T.span, Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    obtain ⟨W, hW, rfl⟩ := Cob.exists_homMk x
    obtain ⟨W', hW', a, ha, hs⟩ := hins ⟨S⟩ W hW σ.spot.pt
    obtain ⟨W₁, X, hW₁, hX, hXW⟩ := Finger.exists_factor W' hW' σ (by rw [hσ]; exact hs)
    have hfac : Cob.homMk (S := 𝟙_ (Cob (cobordismLaws C))) W₁ hW₁ ≫ cap =
        Cob.homMk (S := 𝟙_ (Cob (cobordismLaws C))) (T := ⟨S⟩) W' hW' :=
      (Cob.homMk_comp hW₁ σ.isAdmissible_cap (hX.isAdmissible hW₁ σ.isAdmissible_cap) hX).trans
        (Cob.homMk_congr _ _ hXW)
    refine ⟨a • T.vector (Cob.homMk (S := 𝟙_ (Cob (cobordismLaws C))) W₁ hW₁), ?_⟩
    show T.functor.map cap (a • T.vector _) = T.vector _
    refine ((map_smul _ _ _).trans (congrArg (a • ·) ((T.map_vector _ _).trans
      (congrArg T.vector hfac)))).trans ?_
    refine sub_eq_zero.1 (T.separates _ _ fun g => ?_)
    rw [map_sub, map_smul, T.map_vector, T.map_vector, T.vector_closed, T.vector_closed,
      smul_smul, ← sub_smul]
    refine smul_eq_zero_of_left ?_ _
    have e := congrArg (Space.evaluate g) ha
    rw [map_smul, Space.evaluate_vector, Space.evaluate_vector, smul_eq_mul] at e
    rw [hval, e, sub_self]
  -- the sphere with the two points
  have hcol : σ.spot.colour = 𝟙_ C := hσ
  let row : List (C × Bool) := [(𝟙_ C, true), (𝟙_ C, false)]
  let p : Fin row.length → MarkedPoint C σ.surface.surface := ![σ.mark false, σ.mark true]
  have hne : σ.mark false ≠ σ.mark true := fun e =>
    absurd (congrArg MarkedPoint.positive e) (by simp [Finger.Site.mark])
  have hp : Injective p := fun a b e => by
    fin_cases a <;> fin_cases b <;> simp_all [p]
  have hmarks : σ.surface.marks = range p := by
    ext q
    refine σ.mem_marks_surface.trans ?_
    constructor
    · rintro (⟨top, rfl⟩ | hq)
      · cases top
        · exact ⟨(0 : Fin 2), rfl⟩
        · exact ⟨(1 : Fin 2), rfl⟩
      · obtain ⟨⟨a, ha⟩, rfl⟩ := hq
        exact ha.elim
    · rintro ⟨j, rfl⟩
      fin_cases j
      · exact Or.inl ⟨false, rfl⟩
      · exact Or.inl ⟨true, rfl⟩
  have : ConnectedSpace σ.surface.surface.carrier := CGP.connectedSpace_sphere
  have : Subsingleton (singularCohomologyB ℝ σ.surface.surface.carrier ℝ 1) :=
    subsingleton_singularCohomology_one_sphere ℝ ℝ le_rfl
  have hR : Module.finrank ℂ (T.functor.obj ⟨σ.surface⟩) ≤ 1 := by
    refine (HasInvariantValue.finrank_sphere_le h hD ⟨Z, hZ, hval⟩ σ.surface row (by simp [row]) p
      hp hmarks fun j => ?_).trans_eq ?_
    · fin_cases j <;> simp [row, p, Finger.Site.mark, hcol]
    · let d : HasRightDual (𝟙_ C) := RightRigidCategory.rightDual (𝟙_ C)
      have e₀ : rowObj row = 𝟙_ C ⊗ d.rightDual := rfl
      have e : rowObj row ≅ 𝟙_ C :=
        eqToIso e₀ ≪≫ λ_ d.rightDual ≪≫ rightDualIso d.exact exactPairingUnit
      rw [(Linear.homCongr ℂ (Iso.refl (𝟙_ C)) e).finrank_eq]
      exact finrank_end_unit
  have := LinearMap.finrank_range_le (T.functor.map cap).hom.hom
  rw [hsurj, finrank_top] at this
  exact this.trans hR

/-- **The ball under a closing roof spans** the sphere without points. -/
theorem HasInvariantValue.bijective_ballMap_roof (h : IsModular ℂ θ) {I : InvariantData θ}
    {D : ℂ} {T : GraphTheory C} (hD : D ^ 2 = premodularDim ℂ θ) (hT : HasInvariantValue I D T)
    (hθ : RespectsEval θ T) (hproj : AllProjective C) (M : CGP.UnitBall.Model)
    {Y : FreeMonoidalCategory (C × Bool)} (hY : RibbonDiagramB.ends Y ≠ [])
    (k : RibbonDiagramB C Y FreeMonoidalCategory.unit) [IsIso (RibbonDiagramB.eval θ k)] :
    Bijective (ballMap hproj hY M k hθ) := by
  have := h.1.1
  have : FiniteDimensional ℂ (𝟙_ C ⟶ RibbonDiagramB.obj Y) := IsLocallyFinite.finite_hom _ _
  have hinj := hT.injective_ballMap_roof h hD hθ hproj M hY k
  refine ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 hinj⟩
  refine le_antisymm (LinearMap.finrank_le_finrank_of_injective hinj) ?_
  refine (hT.finrank_faceSphere_unit_le h hD).trans_eq ?_
  rw [(Linear.homCongr ℂ (Iso.refl (𝟙_ C)) (asIso (RibbonDiagramB.eval θ k))).finrank_eq]
  exact finrank_end_unit.symm

end BordismPresentation.ModularFunctor

end
