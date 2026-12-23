/-
Values at the point of pinned points of powers by the point.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PowerEval
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PowerPoints

/-!
# Values of families at the point

Evaluated at the point, the pinned point of a family over the point is the pinned point with the
values of the family as components.

## Main definitions and results

* `BraidedDualizability.FFT.valuePoint`, `mapPoint_powerEval_pinnedPowerPoint`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.Bridge

noncomputable section

namespace BraidedDualizability.FFT

/-- The vertex of the point. -/
abbrev pointVertexZero : (Δ[0] : SSet.{u}) _⦋0⦌ :=
  SSet.stdSimplex.obj₀Equiv.symm 0

/-- Evaluation at the point. -/
abbrev evalPoint (Z : SSet.{u}) : (ihom (Δ[0] : SSet.{u})).obj Z ⟶ Z :=
  (evalAt pointVertexZero).app Z

/-- A map followed by evaluation at the point. -/
theorem comp_evalPoint {K Z : SSet.{u}} (φ : K ⟶ (ihom (Δ[0] : SSet.{u})).obj Z) :
    φ ≫ evalPoint Z = lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫
      MonoidalClosed.uncurry φ := by
  change φ ≫ lift (SSet.const pointVertexZero) (𝟙 _) ≫ (ihom.ev Δ[0]).app Z = _
  rw [← Category.assoc, MonoidalClosed.uncurry_eq, ← Category.assoc]
  refine congrArg (· ≫ _) ?_
  exact hom_ext _ _ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp)

/-- The value of a family of points at the point. -/
theorem curry_fst_evalPoint {Z : SSet.{u}} (z : Δ[0] ⟶ Z) :
    MonoidalClosed.curry (fst (Δ[0] : SSet.{u}) Δ[0] ≫ z) ≫ evalPoint Z = z := by
  rw [comp_evalPoint, MonoidalClosed.uncurry_curry, lift_fst_assoc,
    SSet.stdSimplex.isTerminalObj₀.hom_ext (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _),
    Category.id_comp]

/-- The value of a path of families at the point is the path. -/
theorem ofHom_swapPath_evalPoint {Z : SSet.{u}} (γ : Δ[0] ⟶ pathSpace Z) :
    pathSpace.ofHom (swapPath γ ≫ evalPoint Z) = γ := by
  rw [comp_evalPoint, swapPath, MonoidalClosed.uncurry_curry, pathSpace.ofHom]
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_curry, ← Category.assoc, ← Category.assoc]
  refine (congrArg (· ≫ MonoidalClosed.uncurry γ) ?_).trans (Category.id_comp _)
  exact hom_ext _ _ (by simp) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

variable {Y : SimplicialObject (SimplicialObject SSet.{u})} {a : ℕ}
    (z : (Δ[0] : SSet.{u}) ⟶ (Y _⦋a⦌) _⦋0⦌)
  (q : Fin (a + 1) → ((Δ[0] : SSet.{u}) ⟶ (Y _⦋0⦌) _⦋0⦌))
  (γ : Fin (a + 1) → ((Δ[0] : SSet.{u}) ⟶ pathSpace ((Y _⦋0⦌) _⦋0⦌)))

/-- The paths of a point family at its point. -/
abbrev valuePaths : Δ[0] ⟶ pathSpace ((vertexPower.obj (op ⦋a⦌)).obj ((Y _⦋0⦌) _⦋0⦌)) :=
  pathSpace.ofHom (vertexPower.lift _ fun v => swapPath (γ v) ≫ evalPoint _)

/-- The marks of a point family at its point. -/
abbrev valueMarks : Δ[0] ⟶ (vertexPower.obj (op ⦋a⦌)).obj (discrete.obj (levelPoint Y 0)) :=
  vertexPower.lift _ fun v => SSet.const (show levelPoint Y 0 from SSet.yonedaEquiv (q v))

variable (h₀ : ∀ v, z ≫ vertexMap Y v = γ v ≫ pathSpace.ev _ 0)
  (h₁ : ∀ v, q v = γ v ≫ pathSpace.ev _ 1)

/-- The ends of the paths. -/
theorem valuePaths_ev (t : Fin 2) :
    valuePaths γ ≫ pathSpace.ev _ t = vertexPower.lift _ fun v => γ v ≫ pathSpace.ev _ t := by
  refine vertexPower.hom_ext fun v ↦ ?_
  rw [vertexPower.lift_π, pathSpace.ofHom_ev, Category.assoc, vertexPower.lift_π,
    ← Category.assoc, swapPath_end, curry_fst_evalPoint]

include h₀ in
theorem valuePoint_zero :
    z ≫ ((vertexLeg Y).app (op ⦋a⦌)).app (op ⦋0⦌) = valuePaths γ ≫ pathSpace.ev _ 0 := by
  refine Eq.trans (vertexPower.hom_ext fun v ↦ ?_) (valuePaths_ev γ 0).symm
  refine Eq.trans ?_ (vertexPower.lift_π _ _).symm
  rw [← h₀]
  exact (Category.assoc _ _ _).trans (congrArg (z ≫ ·) (vertexPower.lift_π _ _))

include h₁ in
theorem valuePoint_one :
    valueMarks q ≫ ((markLeg Y).app (op ⦋a⦌)).app (op ⦋0⦌) = valuePaths γ ≫ pathSpace.ev _ 1 := by
  refine Eq.trans (vertexPower.hom_ext fun v ↦ ?_) (valuePaths_ev γ 1).symm
  refine Eq.trans ?_ (vertexPower.lift_π _ _).symm
  rw [← h₁]
  refine Eq.trans ((Category.assoc _ _ _).trans
    (congrArg (valueMarks q ≫ ·) (vertexPower.map_π _ _))) ?_
  refine ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (vertexPower.lift_π _ _))).trans ?_
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp]
  exact (congrArg _ (SSet.yonedaEquiv_const _)).trans (pointsMap_app_zero _ _)

/-- The pinned point of a point family at its point. -/
def valuePoint : levelPoint (pinned Y) a :=
  SSet.yonedaEquiv (hoPullback.mk (f := ((vertexLeg Y).app (op ⦋a⦌)).app (op ⦋0⦌))
    (g := ((markLeg Y).app (op ⦋a⦌)).app (op ⦋0⦌)) z (valueMarks q) (valuePaths γ)
    (valuePoint_zero z γ h₀) (valuePoint_one q γ h₁))

/-- **The point of a family at a point, evaluated.** -/
theorem mapPoint_powerEval_pinnedPowerPoint :
    mapPoint (pinnedMap (powerEval Y pointVertexZero)) (pinnedPowerPoint z q γ h₀ h₁) =
      valuePoint z q γ h₀ h₁ := by
  refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)
  refine mk_comp_map
    (hf := congrArg (fun t => (t.app (op ⦋a⦌)).app (op ⦋0⦌))
        (vertexLeg_naturality (powerEval Y pointVertexZero)))
    (hg := congrArg (fun t => (t.app (op ⦋a⦌)).app (op ⦋0⦌))
      (markLeg_naturality (powerEval Y pointVertexZero))) _ _ _ ?_ ?_ ?_
  · exact curry_fst_evalPoint z
  · refine vertexPower.hom_ext fun v ↦ ?_
    refine Eq.trans ?_ (vertexPower.lift_π _ _).symm
    refine Eq.trans ((Category.assoc _ _ _).trans
      (congrArg (familyMarks q ≫ ·) (vertexPower.map_π _ _))) ?_
    refine ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (vertexPower.lift_π _ _))).trans ?_
    apply SSet.yonedaEquiv.injective
    refine (SSet.yonedaEquiv_comp _ _).trans ((congrArg _ (SSet.yonedaEquiv_const _)).trans
      (Eq.trans ?_ (SSet.yonedaEquiv_const _).symm))
    exact (SSet.yonedaEquiv_comp _ _).symm.trans
      (congrArg SSet.yonedaEquiv (curry_fst_evalPoint (q v)))
  · refine (pathSpace.ofHom_map _ _).trans (congrArg pathSpace.ofHom ?_)
    refine vertexPower.hom_ext fun v ↦ ?_
    refine Eq.trans ?_ (vertexPower.lift_π _ _).symm
    refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (vertexPower.map_π _ _))).trans ?_
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (vertexPower.lift_π _ _))

end BraidedDualizability.FFT

end
