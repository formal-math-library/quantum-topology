/-
Invertible arrows of complete Segal spaces as paths of points.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Cells
import Canon.Lemmas.HigherCat.HoPullbackComplete
import Canon.Lemmas.HigherCat.UnderlyingSegalTwoComplete
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.CellBijection
import Canon.PrTensor.FramedFieldTheory.Proofs.RigidTens.EdgeDecomposition

/-!
# Invertible cells are paths of edges

An arrow of the constant simplicial space on a Kan complex is the arrow of a path, so in a
complete Segal space every invertible arrow is the arrow of a path of its ends. For a
bisimplicial space with complete rows the rows of the pinned space are complete, so an
invertible cell between edges with fixed marks is a path of pinned edges. This is the universe
polymorphic form of the case of diagrams in `CobordismLow/DimensionTwo`.

## Main results

* `BraidedDualizability.FFT.exists_path_of_isIso`
* `BraidedDualizability.FFT.exists_path_of_cellIso`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart

namespace BraidedDualizability.FFT

variable {K : SSet.{u}} [SSet.KanComplex K]

omit [SSet.KanComplex K] in
/-- The arrow of a constant path is the identity. -/
theorem pathArrow_const (c : K _⦋0⦌) :
    pathArrow (SSet.const c : Δ[1] ⟶ K) = HoArrow.id c := by
  have e : ∀ i, pathEnd (SSet.const c : Δ[1] ⟶ K) i = c := fun i =>
    (congrArg SSet.yonedaEquiv (SSet.comp_const _ _)).trans (SSet.yonedaEquiv_const _)
  have key : ∀ (x y : K _⦋0⦌) (_ : x = c) (_ : y = c) (h₀ : intervalVertex 0 ≫
        (SSet.const x : Δ[1] ⟶ K) = SSet.const x)
      (h₁ : intervalVertex 1 ≫ (SSet.const x : Δ[1] ⟶ K) = SSet.const x)
      (k₀ : intervalVertex 0 ≫ (SSet.const c : Δ[1] ⟶ K) = SSet.const x)
      (k₁ : intervalVertex 1 ≫ (SSet.const c : Δ[1] ⟶ K) = SSet.const y),
      (⟨x, y, SSet.π₀.mk (SSet.yonedaEquiv (mapSpace.pathPoint (constSimplicialSpace K) x
        (SSet.const x) (SSet.const c) h₀ h₁ k₀ k₁))⟩ : HoArrow (constSimplicialSpace K)) =
          HoArrow.id c := by
    rintro x y rfl rfl h₀ h₁ k₀ k₁
    exact mk_pathPoint_eq_id _ _ _ h₀ h₁
  exact key _ _ (e 0) (e 1) _ _ _ _

/-- The arrow of a point of the space of paths is that of the path. -/
theorem pathSpaceArrow_ofHom (S : Δ[1] ⟶ K) :
    pathSpaceArrow (SSet.yonedaEquiv (pathSpace.ofHom S)) = pathArrow S := by
  let Γ : Δ[1] ⟶ pathSpace K := MonoidalClosed.curry (intervalMin ≫ S)
  let Q := SSet.yonedaEquiv (pathSpace.ofHom S)
  have hΓ₁ : intervalVertex 1 ≫ Γ = pathSpace.ofHom S :=
    pathSpace.vertex_one_comp_curry_intervalMin S
  have hΓev : ∀ i, Γ ≫ pathSpace.ev K i =
      lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ intervalMin ≫ S :=
    fun i => curry_comp_ev _ i
  have hev₀ : (pathSpace.ev K 0).app (op ⦋0⦌) Q = pathEnd S 0 :=
    (SSet.yonedaEquiv_comp _ _).symm.trans
      (congrArg SSet.yonedaEquiv (pathSpace.ofHom_ev S 0))
  have h₀ : Γ ≫ pathSpace.ev K 0 = SSet.const (pathEnd S 0) := by
    rw [hΓev, reassoc_of% lift_const_zero_id_intervalMin,
      ← SSet.comp_const (SSet.stdSimplex.isTerminalObj₀.from Δ[1]) (pathEnd S 0),
      ← eq_const_yonedaEquiv, ← Category.assoc, SSet.comp_const]
  have h₁ : Γ ≫ pathSpace.ev K 1 = S := by
    rw [hΓev, reassoc_of% lift_const_one_id_intervalMin]
  have hsrc : pathEnd Γ 0 = (pathSpace.const K).app (op ⦋0⦌) (pathEnd S 0) :=
    (congrArg SSet.yonedaEquiv (pathSpace.vertex_zero_comp_curry_intervalMin S)).trans
      (SSet.yonedaEquiv_comp _ _)
  have e : pathArrow Γ = (existsUnique_arrow_from_const Q).exists.choose := by
    refine (existsUnique_arrow_from_const Q).unique ⟨?_, ?_, ?_⟩
      (existsUnique_arrow_from_const Q).exists.choose_spec
    · rw [hev₀]
      exact hsrc
    · exact congrArg SSet.yonedaEquiv hΓ₁
    · rw [pathArrow_map, h₀, pathArrow_const, hev₀]
  rw [pathSpaceArrow, ← e, pathArrow_map, h₁]

/-- An arrow of a constant simplicial space is the arrow of a path with its ends. -/
theorem exists_path_pathArrow_eq (t : HoArrow (constSimplicialSpace K)) :
    ∃ R : Δ[1] ⟶ K, intervalVertex 0 ≫ R = SSet.const t.src ∧
      intervalVertex 1 ≫ R = SSet.const t.tgt ∧ pathArrow R = t := by
  obtain ⟨Q, hQ⟩ := exists_pathSpaceArrow_eq t
  let R : Δ[1] ⟶ K := lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _) ≫
    MonoidalClosed.uncurry (SSet.yonedaEquiv.symm Q)
  have hofHom : pathSpace.ofHom R = SSet.yonedaEquiv.symm Q := by
    refine MonoidalClosed.uncurry_injective ((MonoidalClosed.uncurry_curry _).trans ?_)
    rw [← Category.assoc]
    refine (congrArg (· ≫ _) ?_).trans (Category.id_comp _)
    exact hom_ext _ _ (by simp) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  have hR : pathArrow R = t := by
    rw [← pathSpaceArrow_ofHom R, hofHom, Equiv.apply_symm_apply, hQ]
  refine ⟨R, ?_, ?_, hR⟩
  · exact (eq_const_yonedaEquiv _).trans (congrArg (fun a => SSet.const a.src) hR)
  · exact (eq_const_yonedaEquiv _).trans (congrArg (fun a => SSet.const a.tgt) hR)

/-- **An invertible arrow of a complete Segal space is a path.** -/
theorem exists_path_of_isIso {Z : SimplicialObject SSet.{u}} {hZ : IsSegalSpace Z}
    (hc : IsCompleteSegalSpace Z) {p q : HoPoint hZ} (f : p ⟶ q) [IsIso f] :
    ∃ R : Δ[1] ⟶ Z _⦋0⦌, intervalVertex 0 ≫ R = SSet.const p.point ∧
      intervalVertex 1 ≫ R = SSet.const q.point ∧
      HoPoint.arrow f = (pathArrow R).map (constMap Z) := by
  have := hZ.1 0
  obtain ⟨g, hs, ht, hg⟩ := isPath_of_isIso hc f
  obtain ⟨R, h₀, h₁, hR⟩ := exists_path_pathArrow_eq g
  exact ⟨R, hs ▸ h₀, ht ▸ h₁, hR ▸ hg.symm⟩

variable {Y : SimplicialObject (SimplicialObject SSet.{u})}

/-- The rows of the pinned space are complete when those of the space are. -/
theorem isCompleteSegalSpace_pinned_obj (hY : ∀ a, IsCompleteSegalSpace (Y.obj a))
    (a : SimplexCategoryᵒᵖ) : IsCompleteSegalSpace ((pinned Y).obj a) :=
  isCompleteSegalSpace_hoPullbackFunctor _ _ (hY a)
    (isCompleteSegalSpace_comp_vertexPower_obj (hY _) a)
    (isCompleteSegalSpace_comp_vertexPower_obj
      ((isCompleteSegalSpace_const_iff _).2 (discrete_kanComplex (levelPoint Y 0))) a)

/-- **An invertible cell between pinned edges is a path of pinned edges.** -/
theorem exists_path_of_cellIso {hY : ∀ a, IsSegalSpace (Y.obj a)}
    {hc : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)}
    (hcomp : ∀ a, IsCompleteSegalSpace (Y.obj a))
    {x y : MarkedBicat (isMarked_pinned hY hc)}
    {g g' : MarkedArr (isMarked_pinned hY hc) x y} (θ : g.point ≅ g'.point) :
    ∃ R : Δ[1] ⟶ ((pinned Y) _⦋1⦌) _⦋0⦌, intervalVertex 0 ≫ R = SSet.const g.edge ∧
      intervalVertex 1 ≫ R = SSet.const g'.edge ∧
      HoPoint.arrow θ.hom = (pathArrow R).map (constMap ((pinned Y) _⦋1⦌)) := by
  have : IsIso θ.hom := θ.isIso_hom
  exact exists_path_of_isIso (isCompleteSegalSpace_pinned_obj hcomp (op ⦋1⦌)) θ.hom

end BraidedDualizability.FFT
