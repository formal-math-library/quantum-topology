/-
The vectors of balls on placed spheres read in the chosen models.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.Contraction
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Union.Vectors

/-!
# Balls on placed spheres

The ball with an expression, on a sphere placed at any placement and read in the chosen model, is
the vector of the value of the expression.  Without points the drawing may be any closed one at
some heights.

## Main results

* `BordismPresentation.ModularFunctor.isAdmissible_of_comp`.
* `BordismPresentation.ModularFunctor.sphereVec_eq_vector`.
* `BordismPresentation.ModularFunctor.HasInvariantValue.sphereVec_eq_vector_closed`.
-/

open scoped Manifold ContDiff
open Set Function BordismB BordismB.ParametrizedSurface RibbonGraphB CategoryTheory
  MonoidalCategory
open DGGPR DGGPR.Spanning TensorCat

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : ParametrizedSurface}

/-- Without points all placements give one identification with the chosen model. -/
theorem ofIso_placeIso_comp_cylinderMor (π π' : Placement 0) (P : StandardSphere S 0)
    (B : Boundary C) (lab : S.index → C)
    (hB : B.pts = range fun k : Fin 0 => ((((1 / 2 : ℝ), π.pos k + 1 / 2), ((1 : ℝ), (0 : ℝ)),
      lab (P.order k), true) : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool))
    (hB' : B.pts = range fun k : Fin 0 => ((((1 / 2 : ℝ), π'.pos k + 1 / 2), ((1 : ℝ), (0 : ℝ)),
      lab (P.order k), true) : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool)) :
    Cob.ofIso (S := ⟨faceSphere B⟩) (T := ⟨(π.model P).decorate lab⟩) (π.placeIso P B lab hB) ≫
        cylinderMor (π.model P) (model S) (Morphism.id S) lab =
      Cob.ofIso (L := cobordismLaws C) (S := ⟨faceSphere B⟩) (T := ⟨(π'.model P).decorate lab⟩)
          (π'.placeIso P B lab hB') ≫
        cylinderMor (π'.model P) (model S) (Morphism.id S) lab := by
  have e : cylinderMor (π.model P) (π'.model P) (Morphism.id S) lab =
      Cob.ofIso (L := cobordismLaws C) (S := ⟨(π.model P).decorate lab⟩) (T := ⟨faceSphere B⟩)
          (π.placeIso P B lab hB).symm ≫
        Cob.ofIso (S := ⟨faceSphere B⟩) (T := ⟨(π'.model P).decorate lab⟩)
          (π'.placeIso P B lab hB') := by
    refine (Category.comp_id _).symm.trans ((whisker_eq _ ?_).trans
      ((Category.assoc _ _ _).symm.trans (eq_whisker (modelIso_comp_ofIso (π.model P) (π'.model P)
        lab (π.placeIso P B lab hB).symm (π'.placeIso P B lab hB').symm fun z => ?_) _)))
    · rw [Cob.ofIso_comp_ofIso, SurfaceIso.symm_trans, Cob.ofIso_refl]
    · obtain ⟨y, rfl⟩ := P.model.surjective z
      show π.homeo P (P.model y) = π'.homeo P (P.model y)
      induction y using OnePoint.rec with
      | infty => rw [π.homeo_model_infty, π'.homeo_model_infty]
      | coe w => simp [Placement.profile]
  refine (whisker_eq _ (cylinderMor_comp_id (π.model P) (π'.model P) (model S) (Morphism.id S)
    lab).symm).trans ((Category.assoc _ _ _).symm.trans (eq_whisker ?_ _))
  refine (whisker_eq _ e).trans ((Category.assoc _ _ _).symm.trans
    ((eq_whisker ?_ _).trans (Category.id_comp _)))
  exact (Cob.ofIso_comp_ofIso _ _).trans ((congrArg _ (SurfaceIso.trans_symm _)).trans
    (Cob.ofIso_refl _))

/-- A drawing which is, at some heights, that of two expressions one after the other gives an
admissible ball, if the row between them has an entry. -/
theorem isAdmissible_of_comp (hproj : AllProjective C) {Y Y' : FreeMonoidalCategory (C × Bool)}
    (hY : RibbonDiagramB.ends Y ≠ []) (M : CGP.UnitBall.Model) {B : Boundary C}
    (F : RibbonDiagramB C FreeMonoidalCategory.unit Y) (k : RibbonDiagramB C Y Y') {h₀ d : ℝ}
    (hh : 0 ≤ h₀) (hd : 0 < d) (hd₁ : h₀ + d ≤ 1)
    (D : Diagram (Boundary.empty : Boundary C) B)
    (hD : D.figure = (F.comp k).figure.map (heightMap fun z => h₀ + d * z)) :
    (drawnBall M D).IsAdmissible := by
  obtain ⟨E, hE⟩ := RibbonDiagramB.isDrawn F
  obtain ⟨a, ha⟩ := exists_mem_boundary hY
  obtain ⟨b, -, hs⟩ := E.boundary_covered true a ha
  set f := heightMap fun z => h₀ + d * z
  set z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C :=
    (E.strand b.1 (level b.2), (1 * outward (E.graph.dir b.1)) • deriv (E.strand b.1) (level b.2),
      (1 : ℝ) • E.framing b.1 (level b.2) +
        (0 : ℝ) • deriv (E.strand b.1) (level b.2), E.colouring.ribbon b.1)
  have hz : z ∈ F.figure.1 := by
    rw [← hE]
    exact ⟨b.1, level b.2, level_mem_Icc b.2, 1, one_pos, 1, one_pos, 0, rfl⟩
  refine isAdmissible_drawnBall M D ⟨(f (squeeze false z.1),
    fderiv ℝ f (squeeze false z.1) (fderiv ℝ (squeeze false) z.1 z.2.1),
    fderiv ℝ f (squeeze false z.1) (fderiv ℝ (squeeze false) z.1 z.2.2.1), z.2.2.2), ?_,
    ?_, hproj _⟩
  · rw [hD]
    exact ⟨_, Or.inl ⟨z, hz, rfl⟩, rfl⟩
  · obtain ⟨a₁, a₂⟩ := (RibbonDiagramB.boundary Y).mem_openSquare a ha
    have e : f (squeeze false z.1) = (a.1.1, a.1.2, h₀ + d * (1 / 2)) := by
      rw [show z.1 = (a.1.1, a.1.2, level true) from hs]
      simp [f, heightMap, squeeze, level]
    show f (squeeze false z.1) ∈ openCube
    rw [e]
    exact ⟨⟨a₁, a₂⟩, show (0 : ℝ) < h₀ + d * (1 / 2) by nlinarith,
      show h₀ + d * (1 / 2) < 1 by nlinarith⟩

end General

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {Th : GraphTheory C}
  {S : ParametrizedSurface} {n : ℕ} {π : Placement n} {Y : FreeMonoidalCategory (C × Bool)}

/-- **The ball with an expression on a placed sphere**, read in the chosen model, is the vector of
its value. -/
theorem sphereVec_eq_vector (M : CGP.UnitBall.Model) (hθ : RespectsEval θ Th)
    (hproj : AllProjective C) (P : StandardSphere S n) (lab : S.index → C) {L : List C}
    (hL : L = List.ofFn fun k => lab (P.order k))
    (hY : IsPlacedRow π (fun k => lab (P.order k)) Y) (hn : n ≠ 0) (s : Y ⟶ wordRow L)
    (F : RibbonDiagramB C FreeMonoidalCategory.unit Y) {u : 𝟙_ C ⟶ tensorWord L}
    (hF : RibbonDiagramB.eval θ F ≫ RibbonDiagramB.rowMap s ≫ eqToHom (obj_wordRow L) = u)
    (D : Diagram (Boundary.empty : Boundary C) (RibbonDiagramB.boundary Y))
    (hD : D.figure = (ballExpr F (RibbonDiagramB.id Y)).figure)
    (hA : (drawnBall M D).IsAdmissible) :
    sphereVec M hθ hproj P lab (u ≫ eqToHom (congrArg tensorWord hL)) =
      Th.vector ((Cob.homMk (S := 𝟙_ (Cob (cobordismLaws C))) (drawnBall M D) hA ≫
          Cob.ofIso (S := ⟨faceSphere (RibbonDiagramB.boundary Y)⟩)
            (T := ⟨(π.model P).decorate lab⟩) (π.placeIso P _ lab hY.boundary_pts)) ≫
        cylinderMor (π.model P) (model S) (Morphism.id S) lab) := by
  subst hL
  rw [eqToHom_refl, Category.comp_id]
  have hv : rowVec M hθ hproj π P lab (hY.ends_ne_nil hn) hY.boundary_pts
      (RibbonDiagramB.eval θ F) =
      Th.vector (Cob.homMk (S := 𝟙_ (Cob (cobordismLaws C))) (drawnBall M D) hA ≫
        Cob.ofIso (S := ⟨faceSphere (RibbonDiagramB.boundary Y)⟩)
          (T := ⟨(π.model P).decorate lab⟩) (π.placeIso P _ lab hY.boundary_pts)) :=
    (congrArg (Th.functor.map _)
      (vector_drawnBall hproj (hY.ends_ne_nil hn) M _ hθ F D hD hA).symm).trans
      (Th.map_vector _ _)
  refine Eq.trans ?_ ((congrArg (Th.functor.map _) hv).trans (Th.map_vector _ _))
  refine (sphereVec_apply M hθ hproj P lab hn _).trans ?_
  have hu : u ≫ eqToHom (obj_wordRow (List.ofFn fun k => lab (P.order k))).symm =
      RibbonDiagramB.eval θ F ≫ RibbonDiagramB.rowMap s := by
    have key : ∀ {W X Z R : C} (f : W ⟶ X) (g : X ⟶ Z) (e : Z = R) (w : W ⟶ R),
        f ≫ g ≫ eqToHom e = w → w ≫ eqToHom e.symm = f ≫ g := by
      rintro W X Z _ f g rfl w rfl
      simp
    exact key _ _ _ _ hF
  have hw : wordVec P lab M hθ hproj hn u =
      Th.functor.map (cylinderMor (π.model P) (wordModel P) (Morphism.id S) lab)
        (rowVec M hθ hproj π P lab (hY.ends_ne_nil hn) hY.boundary_pts
          (RibbonDiagramB.eval θ F)) :=
    (congrArg _ hu).trans (map_cylinderMor_slide M hθ hproj P lab hY
      (isPlacedRow_wordRow (rfl : (List.ofFn fun k => lab (P.order k)) = _)) hn s _).symm
  refine (congrArg (Th.functor.map _) hw).trans ?_
  exact (map_map_apply Th (cylinderMor (π.model P) (wordModel P) (Morphism.id S) lab)
    (cylinderMor (wordModel P) (model S) (Morphism.id S) lab) _).trans
      (congrArg (fun φ => Th.functor.map φ _) (cylinderMor_comp_id (π.model P) (wordModel P)
        (model S) (Morphism.id S) lab))

end BordismPresentation.ModularFunctor

namespace BordismPresentation.ModularFunctor

variable {C : Type 1} [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} [Fintype (TensorCat.SimpleClass C)] {I : InvariantData θ} {r : ℂ}
  {Th : GraphTheory C} {S : ParametrizedSurface} {Y : FreeMonoidalCategory (C × Bool)}

/-- **The ball with a closed drawing**, on a placed sphere without points read in the chosen
model, is the vector of its value. -/
theorem HasInvariantValue.sphereVec_eq_vector_closed (h : IsModular ℂ θ)
    (hr : r ^ 2 = premodularDim ℂ θ) (hT : HasInvariantValue I r Th) (M : CGP.UnitBall.Model)
    (hθ : RespectsEval θ Th) (π : Placement 0) (P : StandardSphere S 0) (lab : S.index → C)
    {B : Boundary C} (hBu : B = RibbonDiagramB.boundary FreeMonoidalCategory.unit)
    (hB : B.pts = range fun k : Fin 0 => ((((1 / 2 : ℝ), π.pos k + 1 / 2), ((1 : ℝ), (0 : ℝ)),
      lab (P.order k), true) : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool))
    (hY : RibbonDiagramB.ends Y ≠ []) (F : RibbonDiagramB C FreeMonoidalCategory.unit Y)
    (k : RibbonDiagramB C Y FreeMonoidalCategory.unit) {h₀ d : ℝ} (hh : 0 ≤ h₀) (hd : 0 < d)
    (hd₁ : h₀ + d ≤ 1) (D : Diagram (Boundary.empty : Boundary C) B)
    (hD : D.figure = (F.comp k).figure.map (heightMap fun z => h₀ + d * z))
    (hA : (drawnBall M D).IsAdmissible) {L : List C} (hL0 : L = [])
    (hL : L = List.ofFn fun j => lab (P.order j)) {u : 𝟙_ C ⟶ tensorWord L}
    (hu : RibbonDiagramB.eval θ F ≫ RibbonDiagramB.eval θ k =
      u ≫ eqToHom (congrArg tensorWord hL0)) :
    sphereVec M hθ (allProjective h) P lab (u ≫ eqToHom (congrArg tensorWord hL)) =
      Th.vector ((Cob.homMk (S := 𝟙_ (Cob (cobordismLaws C))) (drawnBall M D) hA ≫
          Cob.ofIso (S := ⟨faceSphere B⟩) (T := ⟨(π.model P).decorate lab⟩)
            (π.placeIso P _ lab hB)) ≫
        cylinderMor (π.model P) (model S) (Morphism.id S) lab) := by
  subst hBu hL0
  have hB₀ : (RibbonDiagramB.boundary (wordRow ([] : List C))).pts =
      range fun j : Fin 0 => ((((1 / 2 : ℝ), (wordPlacement 0).pos j + 1 / 2), ((1 : ℝ), (0 : ℝ)),
        lab (P.order j), true) : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) :=
    hB.trans (congrArg range (funext fun j => j.elim0))
  have hx : wordBall M hθ (allProjective h) [] u =
      Th.vector (Cob.homMk (S := 𝟙_ (Cob (cobordismLaws C))) (drawnBall M D) hA) := by
    refine (hT.vector_drawnBall_eq_wordBall_nil h hr M hθ D hA u fun Db hDb => ?_).symm
    refine (hT.value_drawnBall_comp_drawnCap_closed h M hY F k hh hd hd₁ D Db hD hDb hA).trans
      (congrArg (r⁻¹ * ·) ?_)
    refine (I.isTrace.2.2.1 ⟨RibbonDiagramB.obj Y, allProjective h _⟩
      ⟨𝟙_ C, allProjective h _⟩ (RibbonDiagramB.eval θ k) (RibbonDiagramB.eval θ F)).trans ?_
    exact congrArg (I.modTrace ⟨𝟙_ C, allProjective h _⟩) (hu.trans (Category.comp_id u))
  refine Eq.trans ?_ (congrArg Th.vector (((Category.assoc _ _ _).trans (whisker_eq _
    (ofIso_placeIso_comp_cylinderMor π (wordPlacement 0) P _ lab hB hB₀))).trans
      (Category.assoc _ _ _).symm)).symm
  refine Eq.trans ?_ (Th.map_vector _ _)
  refine congrArg (Th.functor.map _) (Eq.trans ?_ (Th.map_vector _ _))
  exact (placedVec_congr M hθ _ P lab hL hB₀ _ u).symm.trans (congrArg (Th.functor.map _) hx)

end BordismPresentation.ModularFunctor

end
