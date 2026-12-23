/-
Homotopy fibres along squares of Kan complexes.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Induction.HomSquare
import Canon.Lemmas.HigherCat.HoPullbackFibrationFst
import Canon.Lemmas.HigherCat.LoopingBasedPart

/-!
# Homotopy fibres and components

A square whose comparison to the homotopy fibre product is an equivalence compares homotopy
fibres by equivalences, so spaces of arrows are compared along a strict pullback of the pairs of
ends. Over a base with constant paths a component of a homotopy fibre is the component of its
point.

## Main results

* `BraidedDualizability.FramedPart.isWeakEquivalence_fibre_of_isWeakEquivalence_lift`.
* `BraidedDualizability.FramedPart.bijective_mapπ₀_mapSpace_of_isPullback`.
* `BraidedDualizability.FramedPart.injective_mapπ₀_hoPullback_fst`.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat Limits MonoidalCategory
  CartesianMonoidalCategory HomotopicalAlgebra SSet.modelCategoryQuillen

noncomputable section

namespace BraidedDualizability.FramedPart

/-- A square with a comparison to the homotopy fibre product that is an equivalence compares
homotopy fibres by equivalences. -/
theorem isWeakEquivalence_fibre_of_isWeakEquivalence_lift {A B W P : SSet.{u}} {D : W ⟶ P}
    {a : W ⟶ A} {ψ : P ⟶ B} {d : A ⟶ B} [SSet.KanComplex A] [SSet.KanComplex B]
    [SSet.KanComplex W] [SSet.KanComplex P] {hw : a ≫ d = D ≫ ψ}
    (hL : IsWeakEquivalence (hoPullback.lift hw)) (y : Δ[0] ⟶ P) (z : Δ[0] ⟶ B)
    (hf : D ≫ ψ = a ≫ d) (hg : y ≫ ψ = 𝟙 _ ≫ z) :
    IsWeakEquivalence
      (hoPullback.map (f := D) (g := y) (f' := d) (g' := z) a (𝟙 _) ψ hf hg) := by
  rw [Category.id_comp] at hg
  subst hg
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  let χ := hoPullback.map (f := D) (g := 𝟙 P) (f' := d) (g' := ψ) a (𝟙 _) ψ hf (by simp)
  have hχ : IsWeakEquivalence χ := by
    refine IsWeakEquivalence.of_comp_left (isWeakEquivalence_hoPullback_lift_id _) ?_
    rw [hoPullback.lift_map]
    convert hL using 1
    exact hoPullback.lift_congr _ (Category.id_comp _) (Category.comp_id _)
  have := kanComplex_hoPullback D (𝟙 P)
  have := kanComplex_hoPullback d ψ
  have h₁ := Bridge.isHomotopyPullback_hoPullback_map_snd D (𝟙 P) y
  have h₂ := Bridge.isHomotopyPullback_hoPullback_map_snd d ψ y
  have hM := isWeakEquivalence_hoPullback_map_of_isWeakEquivalence hχ
    (isWeakEquivalence_id (Δ[0] : SSet.{u})) (isWeakEquivalence_id P)
    (f := hoPullback.snd D (𝟙 P)) (g := y) (f' := hoPullback.snd d ψ) (g' := y)
    (by simp [χ]) (by simp)
  have hu : IsWeakEquivalence (hoPullback.map (f := D) (g := y ≫ 𝟙 P) (f' := D) (g' := y)
      (𝟙 W) (𝟙 _) (𝟙 P) (by simp) (by simp)) :=
    isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (isWeakEquivalence_id _)
      (isWeakEquivalence_id _) (isWeakEquivalence_id _) _ _
  refine IsWeakEquivalence.of_comp_left hu (IsWeakEquivalence.of_comp_right
    h₂.isWeakEquivalence_lift ?_)
  refine (congrArg IsWeakEquivalence ?_).mp (h₁.isWeakEquivalence_lift.comp hM)
  rw [hoPullback.map_comp, hoPullback.lift_map, hoPullback.comp_lift]
  refine hoPullback.lift_congr _ ?_ ?_
  · rw [hoPullback.map_comp, hoPullback.map_comp]
    exact hoPullback.map_congr _ _ (by simp) (by simp) (by simp)
  · simp

variable {W Z : SimplicialObject SSet.{u}}

/-- The pairs of the labels of the ends of edges. -/
abbrev endLabels {S : SSet.{u}} (ℓ : W _⦋0⦌ ⟶ S) : W _⦋1⦌ ⟶ S ⊗ S :=
  lift (W.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op ≫ ℓ)
    (W.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op ≫ ℓ)

/-- Maps of homotopy fibre products over the identity of one side commute. -/
theorem map_id_comp_map {A A' C B B' D E : SSet.{u}} {f : A ⟶ B} {f₁ : A ⟶ D} {f' : A' ⟶ B'}
    {f₂ : A' ⟶ E} {y : C ⟶ B} {y₁ : C ⟶ D} {y' : C ⟶ B'} {y₂ : C ⟶ E} {α : A ⟶ A'}
    (γ₁ : B ⟶ D) (γ : D ⟶ E) (δ : B ⟶ B') (δ₁ : B' ⟶ E) (e : γ₁ ≫ γ = δ ≫ δ₁)
    (h₁ : f ≫ γ₁ = 𝟙 A ≫ f₁) (k₁ : y ≫ γ₁ = 𝟙 C ≫ y₁) (h₂ : f₁ ≫ γ = α ≫ f₂)
    (k₂ : y₁ ≫ γ = 𝟙 C ≫ y₂) (h₃ : f ≫ δ = α ≫ f') (k₃ : y ≫ δ = 𝟙 C ≫ y')
    (h₄ : f' ≫ δ₁ = 𝟙 A' ≫ f₂) (k₄ : y' ≫ δ₁ = 𝟙 C ≫ y₂) :
    hoPullback.map (𝟙 A) (𝟙 C) γ₁ h₁ k₁ ≫ hoPullback.map α (𝟙 C) γ h₂ k₂ =
      hoPullback.map α (𝟙 C) δ h₃ k₃ ≫ hoPullback.map (𝟙 A') (𝟙 C) δ₁ h₄ k₄ :=
  hoPullback.hom_ext (by simp) (by simp) (by simp [← Functor.map_comp, e])

/-- **A map whose edges are the strict pullback of the edges along pairs of labels of the ends,
with labels equivalent to the objects on both sides, is bijective on components of arrows.** -/
theorem bijective_mapπ₀_mapSpace_of_isPullback (hW : IsSegalSpace W) (hZ : IsSegalSpace Z)
    (φ : W ⟶ Z) {S Q : SSet.{u}} [SSet.KanComplex S] [SSet.KanComplex Q] {ℓ : W _⦋0⦌ ⟶ S}
    {ν : Z _⦋0⦌ ⟶ Q} {g : S ⟶ Q} (hℓ : IsWeakEquivalence ℓ) (hν : IsWeakEquivalence ν)
    (hg : φ.app (op ⦋0⦌) ≫ ν = ℓ ≫ g) [Fibration (endLabels ν)]
    (sq : IsPullback (φ.app (op ⦋1⦌)) (endLabels ℓ) (endLabels ν) (g ⊗ₘ g))
    (x y : (W _⦋0⦌) _⦋0⦌) :
    Function.Bijective (SSet.mapπ₀ (mapSpace.map φ x y)) := by
  have := hW.1 0
  have := hW.1 1
  have := hZ.1 0
  have := hZ.1 1
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  have := kanComplex_tensor (W _⦋0⦌) (W _⦋0⦌)
  have := kanComplex_tensor (Z _⦋0⦌) (Z _⦋0⦌)
  have := kanComplex_tensor S S
  have := kanComplex_tensor Q Q
  let pW : (Δ[0] : SSet.{u}) ⟶ S ⊗ S := lift (SSet.const x ≫ ℓ) (SSet.const y ≫ ℓ)
  let pZ : (Δ[0] : SSet.{u}) ⟶ Q ⊗ Q :=
    lift (SSet.const ((φ.app (op ⦋0⦌)).app (op ⦋0⦌) x) ≫ ν)
      (SSet.const ((φ.app (op ⦋0⦌)).app (op ⦋0⦌) y) ≫ ν)
  have hα : IsWeakEquivalence (hoPullback.map
      (f := lift (W.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (W.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)) (g := lift (SSet.const x) (SSet.const y))
      (f' := endLabels ℓ) (g' := pW) (𝟙 _) (𝟙 _) (ℓ ⊗ₘ ℓ) (by simp [endLabels])
      (by simp [pW])) :=
    isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (isWeakEquivalence_id _)
      (isWeakEquivalence_id _) (isWeakEquivalence_tensorHom_of_kanComplex hℓ hℓ) _ _
  have hβ : IsWeakEquivalence (hoPullback.map
      (f := lift (Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op))
      (g := lift (SSet.const ((φ.app (op ⦋0⦌)).app (op ⦋0⦌) x))
        (SSet.const ((φ.app (op ⦋0⦌)).app (op ⦋0⦌) y)))
      (f' := endLabels ν) (g' := pZ) (𝟙 _) (𝟙 _) (ν ⊗ₘ ν) (by simp [endLabels])
      (by simp [pZ])) :=
    isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (isWeakEquivalence_id _)
      (isWeakEquivalence_id _) (isWeakEquivalence_tensorHom_of_kanComplex hν hν) _ _
  have hc := isWeakEquivalence_fibre_of_isWeakEquivalence_lift
    (isWeakEquivalence_hoPullback_lift_of_fibration_fst sq) pW pZ sq.w.symm (by
      simp only [pW, pZ, lift_map, Category.id_comp, Category.assoc, ← hg]
      simp only [← Category.assoc, SSet.const_comp])
  refine (IsWeakEquivalence.of_comp_right hβ ?_).bijective_mapπ₀
  refine (congrArg IsWeakEquivalence ?_).mp (hα.comp hc)
  exact map_id_comp_map _ _ _ _ (by simp [hg]) _ _ _ _ _ _ _ _

/-- Over a base with constant paths, a component of a homotopy fibre is the component of its
point. -/
theorem injective_mapπ₀_hoPullback_fst {A B : SSet.{u}} [SSet.KanComplex A]
    (hB : HasConstantPaths B) (f : A ⟶ B) (g : Δ[0] ⟶ B) :
    Function.Injective (SSet.mapπ₀ (hoPullback.fst f g)) := by
  intro c c' e
  obtain ⟨p, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨p', rfl⟩ := SSet.π₀.mk_surjective c'
  obtain ⟨x, wx, hx⟩ := hoPullback.exists_eq_lift_of_hasConstantPaths hB f g
      (SSet.yonedaEquiv.symm p)
  obtain ⟨x', wx', hx'⟩ :=
    hoPullback.exists_eq_lift_of_hasConstantPaths hB f g (SSet.yonedaEquiv.symm p')
  rw [Equiv.symm_apply_eq] at hx hx'
  subst hx hx'
  have hfst : ∀ (y : A _⦋0⦌) (w : SSet.const y ≫ f = 𝟙 Δ[0] ≫ g),
      (hoPullback.fst f g).app (op ⦋0⦌) (SSet.yonedaEquiv (hoPullback.lift w)) = y := fun y w =>
    ((SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv
      (hoPullback.lift_fst _))).trans (SSet.yonedaEquiv_const y)
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, hfst, hfst] at e
  obtain ⟨w⟩ := nonempty_edge_of_π₀_mk_eq _ e
  let t : (Δ[1] : SSet.{u}) ⟶ Δ[0] := SSet.stdSimplex.isTerminalObj₀.from _
  let E : (Δ[1] : SSet.{u}) ⟶ A := SSet.yonedaEquiv.symm w.edge
  have hE₀ : intervalVertex 0 ≫ E = SSet.const x := intervalVertex_zero_comp_edge w
  have hE₁ : intervalVertex 1 ≫ E = SSet.const x' := intervalVertex_one_comp_edge w
  have hE : E ≫ f = t ≫ g := by
    have h := hB.eq_snd_comp (fst (Δ[1] : SSet.{u}) Δ[0] ≫ E ≫ f)
      (SSet.stdSimplex.obj₀Equiv.symm 0)
    rw [lift_fst_assoc] at h
    have h' := congrArg (lift (𝟙 (Δ[1] : SSet.{u})) t ≫ ·) h
    simp only [lift_fst_assoc, lift_snd_assoc, Category.id_comp] at h'
    rw [h', ← Category.assoc (SSet.const _) E f, hE₀, wx, Category.id_comp]
  have hv : ∀ (i : Fin 2) (y : A _⦋0⦌) (wy : SSet.const y ≫ f = 𝟙 Δ[0] ≫ g),
      intervalVertex i ≫ E = SSet.const y →
        pathSpace.ofHom (hoPullback.lift hE) ≫ pathSpace.ev _ i =
          SSet.const (SSet.yonedaEquiv (hoPullback.lift wy)) := fun i y wy hy => by
    refine (pathSpace.ofHom_ev _ i).trans ((hoPullback.comp_lift _ _).trans ?_)
    have key : ∀ {b : Δ[0] ⟶ (Δ[0] : SSet.{u})} (a : Δ[0] ⟶ A) (w : a ≫ f = b ≫ g),
        a = SSet.const y → hoPullback.lift w = hoPullback.lift wy := fun a w ha => by
      exact hoPullback.lift_congr _ ha (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    exact (key _ _ hy).trans (eq_const_yonedaEquiv _)
  obtain ⟨ε⟩ := (pathSpace.exists_hom_iff_nonempty_edge _ _).1 ⟨_, hv 0 x wx hE₀, hv 1 x' wx' hE₁⟩
  exact SSet.π₀.sound ε

end BraidedDualizability.FramedPart

end
