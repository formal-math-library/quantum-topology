import Canon.Lemmas.HigherCat.InvertibleArrow
import Canon.TangleGeneral.Glued.Proofs.PathConfigurations

/-!
# When lifts with paths over one point are connected

Configurations with paths of values over one value form the homotopy fibre of the values.  It is
connected as soon as every edge between two values is, up to a triangle with one degenerate side,
the edge of values of an edge of configurations with paths between the constant ones.

## Main results

* `TangleGeneral.Glued.exists_edge_over`: **two lifts over a value are joined over it.**
* `TangleGeneral.Glued.exists_edge_of_trivial`: edges between constant paths over edges.
* `TangleGeneral.Glued.π₀_mk_eq_of_snd`: lifts of one point have one component.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra
open CartesianMonoidalCategory (lift fst snd)
open SSet.modelCategoryQuillen
open SSet (stdSimplex)
open HigherCat (pathSpace intervalVertex intervalMin)

noncomputable section

namespace TangleGeneral.Glued

/-- Two faces of a triangle lift to a triangle along a fibration. -/
private theorem exists_lift_faces {W T : SSet.{0}} (F : W ⟶ T) [Fibration F] (i j l : Fin 3)
    (hj : j ≠ i) (hl : l ≠ i) (hjl : j < l) (g₁ g₂ : Δ[1] ⟶ W) (b : Δ[2] ⟶ T)
    (hc : stdSimplex.δ (l.pred (Fin.ne_zero_of_lt hjl)) ≫ g₁ =
      stdSimplex.δ (j.castPred (Fin.ne_last_of_lt hjl)) ≫ g₂)
    (h₁ : g₁ ≫ F = stdSimplex.δ j ≫ b) (h₂ : g₂ ≫ F = stdSimplex.δ l ≫ b) :
    ∃ φ : Δ[2] ⟶ W, stdSimplex.δ j ≫ φ = g₁ ∧ stdSimplex.δ l ≫ φ = g₂ ∧ φ ≫ F = b := by
  let f : ∀ (x : Fin 3) (_ : x ≠ i), Δ[1] ⟶ W := fun x _ ↦ if x = j then g₁ else g₂
  have hd : ∀ x : Fin 3, x ≠ i → x = j ∨ x = l := fun x hx ↦ by omega
  have hf : SSet.horn.IsCompatible f := by
    rw [SSet.horn.isCompatible_iff]
    intro a c ha hc' hac
    obtain rfl | rfl := hd a ha <;> obtain rfl | rfl := hd c hc'
    · exact absurd hac (lt_irrefl _)
    · simpa [f, hjl.ne'] using hc
    · exact absurd hac (not_lt.2 hjl.le)
    · exact absurd hac (lt_irrefl _)
  obtain ⟨φ, hφ, hφ'⟩ := hf.exists_lift F b fun x hx ↦ by
    obtain rfl | rfl := hd x hx
    · simpa [f] using h₁
    · simpa [f, hjl.ne'] using h₂
  exact ⟨φ, by simpa [f] using hφ j hj, by simpa [f, hjl.ne'] using hφ l hl, hφ'⟩

variable {Y T : SSet.{0}} [SSet.KanComplex Y] [SSet.KanComplex T] (f : Y ⟶ T)

/-- The lift with a constant path at a point. -/
private abbrev constLift (x : Y _⦋0⦌) : (withPaths f) _⦋0⦌ :=
  (withConstPaths f).app (op ⦋0⦌) x

omit [SSet.KanComplex Y] [SSet.KanComplex T] in
/-- Its value. -/
private theorem constLift_value (x : Y _⦋0⦌) :
    (pathEndValue f).app (op ⦋0⦌) (constLift f x) = f.app (op ⦋0⦌) x := by
  rw [← NatTrans.comp_app_apply, withConstPaths_pathEndValue]

omit [SSet.KanComplex Y] [SSet.KanComplex T] in
/-- A lift is joined to the one with a constant path over its path. -/
private theorem exists_shrunk (y : (withPaths f) _⦋0⦌) :
    ∃ η : Δ[1] ⟶ withPaths f,
      stdSimplex.δ 1 ≫ η = SSet.const (constLift f ((withPathsFst f).app (op ⦋0⦌) y)) ∧
        stdSimplex.δ 0 ≫ η = SSet.const y := by
  let g : (Δ[0] : SSet.{0}) ⟶ withPaths f := SSet.const y
  let ρ : Δ[1] ⟶ T :=
    lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) ≫ MonoidalClosed.uncurry (g ≫ pullback.snd _ _)
  have hof : pathSpace.ofHom ρ = g ≫ pullback.snd _ _ := by
    refine MonoidalClosed.uncurry_injective ?_
    simp only [pathSpace.ofHom, MonoidalClosed.uncurry_curry, ρ, ← Category.assoc]
    refine (congrArg (· ≫ _) ?_).trans (Category.id_comp _)
    ext : 1
    · simp
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hstart : intervalVertex 0 ≫ ρ =
      SSet.const (f.app (op ⦋0⦌) ((withPathsFst f).app (op ⦋0⦌) y)) := by
    rw [← pathSpace.ofHom_ev, hof, Category.assoc, ← pullback.condition, ← Category.assoc,
      SSet.const_comp, SSet.const_comp]
  let η : Δ[1] ⟶ withPaths f := pullback.lift
    (SSet.const ((withPathsFst f).app (op ⦋0⦌) y))
    (MonoidalClosed.curry (intervalMin ≫ ρ)) (by
      rw [SSet.const_comp, pathSpace.comp_ev, MonoidalClosed.uncurry_curry, pathSpace.incl,
        reassoc_of% HigherCat.lift_const_zero_id_intervalMin,
        ← SSet.comp_const (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{0}))
          (stdSimplex.obj₀Equiv.symm 0), Category.assoc, hstart, SSet.comp_const])
  refine ⟨η, ?_, ?_⟩
  · rw [stdSimplex.δ_one_eq_const]
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, SSet.comp_const, SSet.const_comp,
        ← NatTrans.comp_app_apply, withConstPaths_fst]
      rfl
    · rw [Category.assoc, pullback.lift_snd]
      refine (HigherCat.pathSpace.vertex_zero_comp_curry_intervalMin ρ).trans ?_
      rw [hstart, SSet.const_comp, SSet.const_comp, ← NatTrans.comp_app_apply (withConstPaths f),
        withConstPaths, pullback.lift_snd, NatTrans.comp_app_apply]
  · rw [stdSimplex.δ_zero_eq_const]
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, SSet.comp_const, SSet.const_comp]
    · rw [Category.assoc, pullback.lift_snd]
      refine (HigherCat.pathSpace.vertex_one_comp_curry_intervalMin ρ).trans ?_
      rw [hof]

/-- **Two lifts over a value are joined over it**, when every edge of values is, up to a triangle
with a degenerate side, that of an edge between lifts with constant paths. -/
theorem exists_edge_over
    (h : ∀ (x x' : Y _⦋0⦌) (e : Δ[1] ⟶ T),
      stdSimplex.δ 1 ≫ e = SSet.const (f.app (op ⦋0⦌) x) →
      stdSimplex.δ 0 ≫ e = SSet.const (f.app (op ⦋0⦌) x') →
      ∃ (ξ : Δ[1] ⟶ withPaths f) (τ : Δ[2] ⟶ T),
        stdSimplex.δ 1 ≫ ξ = SSet.const ((withConstPaths f).app (op ⦋0⦌) x) ∧
        stdSimplex.δ 0 ≫ ξ = SSet.const ((withConstPaths f).app (op ⦋0⦌) x') ∧
        stdSimplex.δ 2 ≫ τ = ξ ≫ pathEndValue f ∧ stdSimplex.δ 1 ≫ τ = e ∧
        stdSimplex.δ 0 ≫ τ = SSet.const (f.app (op ⦋0⦌) x'))
    (y y' : (withPaths f) _⦋0⦌)
    (hy : (pathEndValue f).app (op ⦋0⦌) y = (pathEndValue f).app (op ⦋0⦌) y') :
    ∃ ζ : Δ[1] ⟶ withPaths f, stdSimplex.δ 1 ≫ ζ = SSet.const y ∧
      stdSimplex.δ 0 ≫ ζ = SSet.const y' ∧
      ζ ≫ pathEndValue f = SSet.const ((pathEndValue f).app (op ⦋0⦌) y) := by
  let F := pathEndValue f
  have : Fibration F := fibration_pathEndValue f
  have hA : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.{0}.δ (1 : Fin 3) =
      stdSimplex.δ 1 ≫ stdSimplex.δ 2 := by decide
  have hB : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.{0}.δ (2 : Fin 3) =
      stdSimplex.δ 1 ≫ stdSimplex.δ 0 := by decide
  have hD : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.{0}.δ (1 : Fin 3) =
      stdSimplex.δ 0 ≫ stdSimplex.δ 0 := by decide
  obtain ⟨η, hη₁, hη₀⟩ := exists_shrunk f y
  obtain ⟨η', hη₁', hη₀'⟩ := exists_shrunk f y'
  set x := (withPathsFst f).app (op ⦋0⦌) y
  set x' := (withPathsFst f).app (op ⦋0⦌) y'
  -- the edge between the values at the constant paths
  obtain ⟨σ, hσ₀, hσ₁, -⟩ := exists_lift_faces (terminal.from T) 2 0 1
    (by decide) (by decide) (by decide) (η' ≫ F) (η ≫ F) (terminal.from _)
    (by
      change stdSimplex.δ 0 ≫ η' ≫ F = stdSimplex.δ 0 ≫ η ≫ F
      rw [reassoc_of% hη₀', reassoc_of% hη₀, SSet.const_comp, SSet.const_comp, hy])
    (terminal.hom_ext _ _) (terminal.hom_ext _ _)
  obtain ⟨ξ, τ, hξ₁, hξ₀, hτ₂, hτ₁, hτ₀⟩ := h x x' (stdSimplex.δ 2 ≫ σ) (by
      have e := (reassoc_of% hA) σ
      rw [← constLift_value f x, ← SSet.const_comp, ← hη₁, Category.assoc]
      exact e.symm.trans (congrArg (stdSimplex.δ 1 ≫ ·) hσ₁)) (by
      have e := (reassoc_of% hB) σ
      rw [← constLift_value f x', ← SSet.const_comp, ← hη₁', Category.assoc]
      exact e.trans (congrArg (stdSimplex.δ 1 ≫ ·) hσ₀))
  -- the same edge between the lifts
  obtain ⟨φ, hφ₀, hφ₂, hφ⟩ := exists_lift_faces F 1 0 2 (by decide) (by decide) (by decide)
    (SSet.const (constLift f x')) ξ τ (by
      change stdSimplex.δ 1 ≫ _ = stdSimplex.δ 0 ≫ ξ
      rw [SSet.comp_const, hξ₀])
    (by rw [hτ₀, SSet.const_comp, constLift_value]) hτ₂.symm
  -- the path of one lift continued to the other
  obtain ⟨θ, hθ₀, hθ₂, hθ⟩ := exists_lift_faces F 1 0 2 (by decide) (by decide) (by decide)
    η' (stdSimplex.δ 1 ≫ φ) σ (by
      change stdSimplex.δ 1 ≫ η' = stdSimplex.δ 0 ≫ stdSimplex.δ 1 ≫ φ
      rw [reassoc_of% hD, hφ₀, SSet.comp_const, hη₁'])
    hσ₀.symm (by rw [Category.assoc, hφ, hτ₁])
  -- the edge between the ends
  let s : Δ[2] ⟶ T := stdSimplex.σ 1 ≫ η ≫ F
  have hs₂ : stdSimplex.δ 2 ≫ s = η ≫ F := by
    rw [← Category.assoc,
      show stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.{0}.σ (1 : Fin 2) = 𝟙 Δ[1] by decide,
      Category.id_comp]
  have hs₁ : stdSimplex.δ 1 ≫ s = η ≫ F := by
    rw [← Category.assoc,
      show stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.{0}.σ (1 : Fin 2) = 𝟙 Δ[1] by decide,
      Category.id_comp]
  have hs₀ : stdSimplex.δ 0 ≫ s = SSet.const (F.app (op ⦋0⦌) y) := by
    have e : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.{0}.σ (1 : Fin 2) =
        stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ 0 := by decide
    rw [← Category.assoc, e, Category.assoc, reassoc_of% hη₀, SSet.const_comp, SSet.comp_const]
  obtain ⟨ψ, hψ₁, hψ₂, hψ⟩ := exists_lift_faces F 0 1 2 (by decide) (by decide) (by decide)
    (stdSimplex.δ 1 ≫ θ) η s (by
      change stdSimplex.δ 1 ≫ stdSimplex.δ 1 ≫ θ = stdSimplex.δ 1 ≫ η
      rw [reassoc_of% hA, hθ₂, reassoc_of% hA, hφ₂, hξ₁, hη₁])
    (by rw [Category.assoc, hθ, hσ₁, hs₁]) hs₂.symm
  refine ⟨stdSimplex.δ 0 ≫ ψ, ?_, ?_, ?_⟩
  · rw [← reassoc_of% hB, hψ₂, hη₀]
  · rw [← reassoc_of% hD, hψ₁, reassoc_of% hD, hθ₀, hη₀']
  · rw [Category.assoc, hψ, hs₀]

omit [SSet.KanComplex Y] [SSet.KanComplex T] in
/-- **Lifts of one point have one component** when those over each value are joined over it. -/
theorem π₀_mk_eq_of_snd {X : SSet.{0}} (q : X ⟶ T)
    (hf : ∀ y y' : (withPaths f) _⦋0⦌,
      (pathEndValue f).app (op ⦋0⦌) y = (pathEndValue f).app (op ⦋0⦌) y' →
      ∃ ζ : Δ[1] ⟶ withPaths f, stdSimplex.δ 1 ≫ ζ = SSet.const y ∧
        stdSimplex.δ 0 ≫ ζ = SSet.const y' ∧
        ζ ≫ pathEndValue f = SSet.const ((pathEndValue f).app (op ⦋0⦌) y))
    (a b : (pullback (pathEndValue f) q : SSet.{0}) _⦋0⦌)
    (hab : (pullback.snd (pathEndValue f) q).app (op ⦋0⦌) a =
      (pullback.snd (pathEndValue f) q).app (op ⦋0⦌) b) :
    SSet.π₀.mk a = SSet.π₀.mk b := by
  have hval : ∀ c, (pathEndValue f).app (op ⦋0⦌) ((pullback.fst (pathEndValue f) q).app _ c) =
      q.app (op ⦋0⦌) ((pullback.snd (pathEndValue f) q).app _ c) := fun c ↦ by
    rw [← NatTrans.comp_app_apply, pullback.condition, NatTrans.comp_app_apply]
  obtain ⟨ζ, h₁, h₀, hζ⟩ := hf ((pullback.fst (pathEndValue f) q).app (op ⦋0⦌) a)
    ((pullback.fst (pathEndValue f) q).app (op ⦋0⦌) b) (by rw [hval, hval, hab])
  let E : Δ[1] ⟶ pullback (pathEndValue f) q :=
    pullback.lift ζ (SSet.const ((pullback.snd (pathEndValue f) q).app (op ⦋0⦌) a))
      (by rw [hζ, SSet.const_comp, hval])
  refine SSet.π₀.sound (SSet.Edge.mk (SSet.yonedaEquiv E) ?_ ?_)
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← SSet.yonedaEquiv_const a]
    refine congrArg _ (pullback.hom_ext ?_ ?_)
    · rw [Category.assoc, pullback.lift_fst, h₁, SSet.const_comp]
    · rw [Category.assoc, pullback.lift_snd, SSet.comp_const, SSet.const_comp]
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← SSet.yonedaEquiv_const b]
    refine congrArg _ (pullback.hom_ext ?_ ?_)
    · rw [Category.assoc, pullback.lift_fst, h₀, SSet.const_comp]
    · rw [Category.assoc, pullback.lift_snd, SSet.comp_const, SSet.const_comp, hab]

omit [SSet.KanComplex T] in
/-- Edges between lifts with constant paths over edges, when the values are a composite with a
weak equivalence: the edge is taken at its image. -/
theorem exists_edge_of_trivial {Y' : SSet.{0}} [SSet.KanComplex Y'] (m : Y ⟶ Y')
    (hm : Canon.IsWeakEquivalence m) (g : Y' ⟶ T) {f : Y ⟶ T} (hf : f = m ≫ g) (x x' : Y _⦋0⦌)
    (d : Δ[1] ⟶ Y')
    (h₁ : stdSimplex.δ 1 ≫ d = SSet.const (m.app (op ⦋0⦌) x))
    (h₀ : stdSimplex.δ 0 ≫ d = SSet.const (m.app (op ⦋0⦌) x')) :
    ∃ ξ : Δ[1] ⟶ withPaths f,
      stdSimplex.δ 1 ≫ ξ = SSet.const ((withConstPaths f).app (op ⦋0⦌) x) ∧
      stdSimplex.δ 0 ≫ ξ = SSet.const ((withConstPaths f).app (op ⦋0⦌) x') ∧
      ξ ≫ pathEndValue f = d ≫ g := by
  subst hf
  have := fibration_pathEndValue m
  have hw : Canon.IsWeakEquivalence (pathEndValue m) := by
    refine (Canon.IsWeakEquivalence.comp_iff_right
      ((Canon.IsWeakEquivalence.comp_iff_left (Canon.IsWeakEquivalence.of_rlp
        (rlp_withPaths_fst m))).1
          ((withConstPaths_fst m).symm ▸ Canon.IsWeakEquivalence.id _))).1 ?_
    rwa [withConstPaths_pathEndValue]
  have hr := rlp_monomorphisms_of_isWeakEquivalence
    ((HigherCat.Bridge.isWeakEquivalence_iff _).1 hw)
  have := hr ∂Δ[1].ι (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq (HigherCat.boundaryOneDesc (constLift m x) (constLift m x')) ∂Δ[1].ι
      (pathEndValue m) d := ⟨by
    refine SSet.boundary.hom_ext fun i ↦ ?_
    obtain rfl | rfl : i = 0 ∨ i = 1 := by revert i; decide
    · rw [SSet.boundary.ι_ι_assoc, reassoc_of% HigherCat.boundary_ι_zero_comp_boundaryOneDesc,
        SSet.const_comp, constLift_value]
      exact h₀.symm
    · rw [SSet.boundary.ι_ι_assoc, reassoc_of% HigherCat.boundary_ι_one_comp_boundaryOneDesc,
        SSet.const_comp, constLift_value]
      exact h₁.symm⟩
  have e₁ : stdSimplex.δ 1 ≫ sq.lift = SSet.const (constLift m x) := by
    rw [← SSet.boundary.ι_ι, Category.assoc, sq.fac_left,
      HigherCat.boundary_ι_one_comp_boundaryOneDesc]
  have e₀ : stdSimplex.δ 0 ≫ sq.lift = SSet.const (constLift m x') := by
    rw [← SSet.boundary.ι_ι, Category.assoc, sq.fac_left,
      HigherCat.boundary_ι_zero_comp_boundaryOneDesc]
  let P : withPaths m ⟶ withPaths (m ≫ g) :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ (ihom Δ[1]).map g) (by
      rw [Category.assoc, pathSpace.map_ev, pullback.condition_assoc])
  have hP : P ≫ pathEndValue (m ≫ g) = pathEndValue m ≫ g := by
    rw [pullback.lift_snd_assoc, Category.assoc, pathSpace.map_ev, Category.assoc]
  have hc : withConstPaths m ≫ P = withConstPaths (m ≫ g) := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, withConstPaths, pullback.lift_fst, withConstPaths,
        pullback.lift_fst]
    · rw [Category.assoc, pullback.lift_snd, withConstPaths, pullback.lift_snd_assoc,
        withConstPaths, pullback.lift_snd, Category.assoc, Category.assoc, pathSpace.const_map]
  refine ⟨sq.lift ≫ P, ?_, ?_, by rw [Category.assoc, hP, sq.fac_right_assoc]⟩
  · rw [reassoc_of% e₁, SSet.const_comp, ← hc, NatTrans.comp_app_apply]
  · rw [reassoc_of% e₀, SSet.const_comp, ← hc, NatTrans.comp_app_apply]

end TangleGeneral.Glued

end
