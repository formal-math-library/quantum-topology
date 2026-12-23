/-
The value of the closed cobordism of the S-move between two balls.
-/
import Canon.Lemmas.Bordism.Reverse
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Hopf.Closed
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Hopf.CohalfFigure
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Hopf.ColumnMap
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Hopf.Composite

/-!
# A ball, a handle, the quarter turn, a reversed handle and a cap

The composite is glued along the torus from two halves, and both are seen in solid tori of the
3-sphere with their graphs in the charts of the slabs and of the columns.  So its value is the
value of any diagram of the picture, divided by `D`.

## Main results

* `BordismPresentation.ModularFunctor.HasInvariantValue.value_handles_of_picture`.
-/

open scoped Manifold ContDiff
open BordismB BordismB.ParametrizedSurface CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning
open RibbonGraphB Metric Set TensorCat

noncomputable section

namespace BordismPresentation.ModularFunctor

variable {C : Type 1} [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} [Fintype (TensorCat.SimpleClass C)] {I : InvariantData θ} {D : ℂ}
  {Th : GraphTheory C}
  {S T : ParametrizedSurface} {P : StandardSphere S 3}
  {G : Gluing S (P.order 1) (P.order 2) T} {ι : T.surface.carrier ≃ₜ Manifold.FlatTorus 2}
  {f : Morphism T T} {Y Y' : SmoothModel T} {lS lS' : S.index → C} {l : T.index → C}
  {V A A' U U' : C} {M : CGP.UnitBall.Model} {B B' : Boundary C}
  {Da : Diagram (Boundary.empty : Boundary C) B} {Db : Diagram B' (Boundary.empty : Boundary C)}
  {E : RibbonDiagramB C (.of (A', true)) (.of (A, false))}
  {F : RibbonDiagramB C (.of (U, false)) (.of (U', true))}

omit [MonoidalLinear ℂ C] in
/-- **The value of a ball, a handle, the quarter turn, a reversed handle and a cap** is that of
any diagram of the picture of the two linked solid tori, divided by `D`. -/
theorem HasInvariantValue.value_handles_of_picture [Subsingleton T.index] (h : IsModular ℂ θ)
    (hT : HasInvariantValue I D Th) (hc : IsTorusChart P G ι) (hf : IsQuarter ι f) (j : T.index)
    (hl : l j = V) (hV : lS (P.order 0) = V) (hA : lS (P.order 1) = A)
    (hA' : lS (P.order 2) = A') (hV' : lS' (P.order 0) = V) (hU : lS' (P.order 1) = U)
    (hU' : lS' (P.order 2) = U')
    (hB : B.pts = range fun k : Fin 3 =>
      ((((1 / 2 : ℝ), (wordPlacement 3).pos k + 1 / 2), ((1 : ℝ), (0 : ℝ)), lS (P.order k), true) :
        (ℝ × ℝ) × (ℝ × ℝ) × C × Bool))
    (hB' : B'.pts = range fun k : Fin 3 =>
      ((((1 / 2 : ℝ), (wordPlacement 3).pos k + 1 / 2), ((1 : ℝ), (0 : ℝ)), lS' (P.order k),
        true) : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool))
    (hDa : ((drawnBall M Da).relabelOut
      ((wordPlacement 3).placeIso P B lS hB)).IsAdmissible)
    (hDb : ((drawnCap M Db).relabelIn
      ((wordPlacement 3).placeIso P B' lS' hB').symm).IsAdmissible)
    {W : DecoratedCobordism ((wordModel P).decorate lS) (Y.decorate fun i => l (f.perm i))}
    (hW : IsHandle (swapGluing G) (wordModel P) Y E W)
    {W' : DecoratedCobordism (Y'.decorate l) ((wordModel P).decorate lS')}
    (hW' : IsCohandle (swapGluing G) (wordModel P) Y' F W')
    {χ : ℝ × ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hχ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ χ coneSlab) (hinj : InjOn χ coneSlab)
    (hpos : ∀ p ∈ coneSlab, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ)
      spaceOrientation).PreservesAt (Manifold.sphereOrientation 3) χ p)
    {H : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    (hH : Figure.image (𝓡 3) χ H.figure = hopfFigure holeMotion turnedMotion Da Db V E F)
    (hcentred : (Boundary.empty : Boundary C).IsCentred) {z : ℂ}
    (hz : H.presentedVal h.1.2 hcentred hcentred = z • 𝟙 _) :
    Th.value (Cob.homMk (S := 𝟙_ (Cob (cobordismLaws C)))
        (T := ⟨(wordModel P).decorate lS⟩) _ hDa ≫
      Cob.homMk (S := (⟨(wordModel P).decorate lS⟩ : Cob (cobordismLaws C)))
        (T := ⟨Y.decorate fun i => l (f.perm i)⟩) W hW.isAdmissible ≫
      cylinderMor Y Y' f l ≫
      Cob.homMk (S := (⟨Y'.decorate l⟩ : Cob (cobordismLaws C)))
        (T := ⟨(wordModel P).decorate lS'⟩) W' hW'.isAdmissible ≫
      Cob.homMk (S := (⟨(wordModel P).decorate lS'⟩ : Cob (cobordismLaws C)))
        (T := 𝟙_ (Cob (cobordismLaws C))) _ hDb) = D⁻¹ * z := by
  obtain ⟨hw, k, ⟨hk₀, hk₁⟩, hk₂⟩ := hf
  have := subsingleton_cohomology_of_standardSphere P (wordModel P)
  obtain ⟨d, hd, N₁, N₂, K, hK, j₁, j₂, hN₁, hN₂, hg, hweight, hfig, hcomp⟩ :=
    exists_gluing_of_handles f (h := ⟨k, hk₀⟩) hk₁ hDa rfl hDb rfl hW hW'
  refine (congrArg Th.value hcomp).trans ?_
  obtain ⟨-, -, -, -, q, hq, hWfig⟩ := hW
  obtain ⟨-, -, -, -, q', hq', hWfig'⟩ := hW'
  obtain ⟨jb, jh, hg₁, hsupp₁, hfst₁, hsnd₁, -⟩ := hN₁
  obtain ⟨jh', jc, hg₂, hsupp₂, hfst₂, hsnd₂, -⟩ := hN₂
  have hg₁' : BordismB.IsGluing M.W W.toBordismB N₁.toBordismB jb jh := hg₁
  have hg₂' : BordismB.IsGluing M.W (BordismB.reverse W'.toBordismB)
      (BordismB.reverse N₂.toBordismB) jc jh' := by
    have hg₀ : BordismB.IsGluing W'.toBordismB M.W.reverse N₂.toBordismB jh' jc := hg₂
    obtain ⟨h1, h2, h3, h4, h5⟩ := hg₀.reverse
    exact ⟨h1, h2, h3, fun w hw => ⟨(h4 w hw).1, Eq.mp (congrArg
      (fun o : Manifold.Orientation (𝓡∂ (2 + 1)) M.W.carrier =>
        o.PreservesAt (BordismB.reverse N₂.toBordismB).orientation jc w)
      (Manifold.Orientation.neg_neg M.W.orientation)) (h4 w hw).2⟩, h5⟩
  obtain ⟨Ψ, h₁⟩ := exists_isHalfPicture isSupportedFamily_holeMotion hq hg₁' fun Ψ hΨ p hp =>
    eventually_solidMap_arcChart isSupportedFamily_holeMotion hq hg₁' hΨ hp
  obtain ⟨Ψ', h₂⟩ := exists_isHalfPicture isSupportedFamily_turnedMotion hq' hg₂' fun Ψ hΨ p hp =>
    eventually_solidMap_arcChart isSupportedFamily_turnedMotion hq' hg₂' hΨ hp
  exact hT.value_of_halves h (g := ⟨k, hk₀⟩) (hd := hd) hc hk₂ j
    ((congrArg l (Subsingleton.elim _ _)).trans hl) hK (hweight.trans hw) hg hfig h₁ h₂ hB hB'
    (figure_ball_handle Da hB hq hWfig hV hA hA' hg₁ hsupp₁ hfst₁ hsnd₁)
    (figure_cohandle_cap Db hB' hq' hWfig' hV' hU hU' hg₂ hsupp₂ hfst₂ hsnd₂)
    hχ hinj hpos hH hcentred hz

end BordismPresentation.ModularFunctor

end
