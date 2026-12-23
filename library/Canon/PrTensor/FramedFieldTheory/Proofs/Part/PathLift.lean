/-
Lifts of families of paths along coverings.
-/
import Canon.Lemmas.HigherCat.PathSpace
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.Covering

/-!
# Lifts of paths along coverings

Let a family of paths in the base of a covering end at the image of a family of simplices of the
covering. Every path lifts uniquely with the given end, so its start lifts. Along an edge of
parameters the lifted starts are the ends of one edge over the edge of starts, and lifted starts
are natural.

## Main definitions and results

* `BraidedDualizability.FramedPart.liftStart`, `app_liftStart`: the lifted start.
* `BraidedDualizability.FramedPart.exists_edge_liftStart`: along an edge of parameters.
* `BraidedDualizability.FramedPart.liftStart_natural`: naturality.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace BraidedDualizability.FramedPart

variable {T Z M : SSet.{u}}

/-- The value of a family of paths on a simplex of the prism. -/
def prismSimplex (P : T ⟶ pathSpace Z) {d : ℕ} (a : ⦋d⦌ ⟶ ⦋1⦌) (x : T _⦋d⦌) : Z _⦋d⦌ :=
  SSet.yonedaEquiv (lift (SSet.stdSimplex.map a) (SSet.yonedaEquiv.symm x) ≫
    MonoidalClosed.uncurry P)

/-- Faces of simplices of the prism. -/
theorem δ_prismSimplex (P : T ⟶ pathSpace Z) {d : ℕ} (a : ⦋d + 1⦌ ⟶ ⦋1⦌) (x : T _⦋d + 1⦌)
    (i : Fin (d + 2)) :
    Z.δ i (prismSimplex P a x) = prismSimplex P (SimplexCategory.δ i ≫ a) (T.δ i x) := by
  rw [prismSimplex, prismSimplex, ← SSet.stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc,
    comp_lift, ← SSet.stdSimplex.δ_comp_yonedaEquiv_symm]
  exact congrArg (fun b => SSet.yonedaEquiv (lift b _ ≫ _))
    (SSet.stdSimplex.map_comp (SimplexCategory.δ i) a).symm

/-- At a constant time the prism is the end of the paths. -/
theorem prismSimplex_const (P : T ⟶ pathSpace Z) {d : ℕ} (t : Fin 2) (x : T _⦋d⦌) :
    prismSimplex P (SimplexCategory.const ⦋d⦌ ⦋1⦌ t) x =
      (P ≫ pathSpace.ev Z t).app (op ⦋d⦌) x := by
  have h : (SSet.stdSimplex.map (SimplexCategory.const ⦋d⦌ ⦋1⦌ t) :
      (Δ[d] : SSet.{u}) ⟶ Δ[1]) = SSet.const (SSet.stdSimplex.obj₀Equiv.symm t) :=
    SSet.yonedaEquiv.injective rfl
  rw [prismSimplex, h, pathSpace.comp_ev, pathSpace.incl]
  refine Eq.trans ?_ ((SSet.yonedaEquiv_comp (SSet.yonedaEquiv.symm x) _).trans
    (congrArg _ (Equiv.apply_symm_apply SSet.yonedaEquiv x)))
  refine congrArg SSet.yonedaEquiv (Eq.trans ?_ (Category.assoc _ _ _))
  rw [comp_lift, SSet.comp_const, Category.comp_id]

/-- Maps of the base act on the prism. -/
theorem map_prismSimplex {Z' : SSet.{u}} (P : T ⟶ pathSpace Z) (f : Z ⟶ Z') {d : ℕ}
    (a : ⦋d⦌ ⟶ ⦋1⦌) (x : T _⦋d⦌) :
    f.app (op ⦋d⦌) (prismSimplex P a x) = prismSimplex (P ≫ (ihom Δ[1]).map f) a x := by
  rw [prismSimplex, prismSimplex, ← SSet.yonedaEquiv_comp, Category.assoc,
    MonoidalClosed.uncurry_natural_right]

/-- Maps of the parameters act on the prism. -/
theorem prismSimplex_map {T' : SSet.{u}} (t : T' ⟶ T) (P : T ⟶ pathSpace Z) {d : ℕ}
    (a : ⦋d⦌ ⟶ ⦋1⦌) (x : T' _⦋d⦌) :
    prismSimplex P a (t.app (op ⦋d⦌) x) = prismSimplex (t ≫ P) a x := by
  rw [prismSimplex, prismSimplex, MonoidalClosed.uncurry_natural_left, ← Category.assoc (lift _ _),
    lift_whiskerLeft]
  refine congrArg (fun b => SSet.yonedaEquiv (lift (SSet.stdSimplex.map a) b ≫ _)) ?_
  exact SSet.yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans ((congrArg _
    (Equiv.apply_symm_apply SSet.yonedaEquiv x).symm).trans (SSet.yonedaEquiv_comp _ _).symm))

/-- Faces of faces along equal composites. -/
theorem δ_δ_congr {a c : Fin 2} {b d : Fin 3}
    (e : SimplexCategory.δ a ≫ SimplexCategory.δ b = SimplexCategory.δ c ≫ SimplexCategory.δ d)
    (S : M _⦋2⦌) : M.δ a (M.δ b S) = M.δ c (M.δ d S) :=
  (Functor.map_comp_apply M (SimplexCategory.δ b).op (SimplexCategory.δ a).op S).symm.trans
    ((congrArg (fun t => M.map (Quiver.Hom.op t) S) e).trans
      (Functor.map_comp_apply M (SimplexCategory.δ d).op (SimplexCategory.δ c).op S))

variable {π : M ⟶ Z} (hπ : IsCovering π) {P : T ⟶ pathSpace Z} {g : T ⟶ M}
  (h : P ≫ pathSpace.ev Z 1 = g ≫ π)

include hπ h in
/-- A path lifts uniquely with the given end. -/
theorem exists_lifted_path (x : T _⦋0⦌) :
    ∃! s : M _⦋1⦌, π.app (op ⦋1⦌) s = prismSimplex P (𝟙 ⦋1⦌) (T.σ 0 x) ∧
      M.δ 0 s = g.app (op ⦋0⦌) x := by
  refine hπ (SimplexCategory.δ (0 : Fin 2)).op _ _ ?_
  refine Eq.trans ?_ (δ_prismSimplex P (𝟙 ⦋1⦌) (T.σ 0 x) 0).symm
  rw [Category.comp_id, show SimplexCategory.δ (0 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 by
    decide, prismSimplex_const, h, NatTrans.comp_app_apply]
  exact congrArg (fun y => π.app _ (g.app _ y)) (SSet.δ_comp_σ_self_apply 0 x).symm

/-- The start of the lifted path. -/
def liftStart (x : T _⦋0⦌) : M _⦋0⦌ :=
  M.δ 1 (exists_lifted_path hπ h x).choose

/-- The lifted start lies over the start. -/
theorem app_liftStart (x : T _⦋0⦌) :
    π.app (op ⦋0⦌) (liftStart hπ h x) = (P ≫ pathSpace.ev Z 0).app (op ⦋0⦌) x := by
  refine (SSet.δ_naturality_apply π 1 _).trans ?_
  rw [(exists_lifted_path hπ h x).choose_spec.1.1, δ_prismSimplex, Category.comp_id,
    show SimplexCategory.δ (1 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 by decide,
    prismSimplex_const]
  exact congrArg _ (SSet.δ_comp_σ_succ_apply 0 x)

/-- An edge over the path with the given end starts at the lifted start. -/
theorem liftStart_eq {x : T _⦋0⦌} {s : M _⦋1⦌}
    (h₁ : π.app (op ⦋1⦌) s = prismSimplex P (𝟙 ⦋1⦌) (T.σ 0 x))
    (h₀ : M.δ 0 s = g.app (op ⦋0⦌) x) : liftStart hπ h x = M.δ 1 s :=
  congrArg _ ((exists_lifted_path hπ h x).choose_spec.2 s ⟨h₁, h₀⟩).symm

/-- **Along an edge of parameters the lifted starts are the ends of an edge over the starts.** -/
theorem exists_edge_liftStart (E : T _⦋1⦌) :
    ∃ s : M _⦋1⦌, π.app (op ⦋1⦌) s = (P ≫ pathSpace.ev Z 0).app (op ⦋1⦌) E ∧
      M.δ 1 s = liftStart hπ h (T.δ 1 E) ∧ M.δ 0 s = liftStart hπ h (T.δ 0 E) := by
  let s' := (exists_lifted_path hπ h (T.δ 0 E)).choose
  obtain ⟨h₁', h₀'⟩ := (exists_lifted_path hπ h (T.δ 0 E)).choose_spec.1
  let Q₁ := prismSimplex P (SimplexCategory.σ (0 : Fin 2)) (T.σ 1 E)
  let Q₂ := prismSimplex P (SimplexCategory.σ (1 : Fin 2)) (T.σ 0 E)
  have hQ₁ : π.app (op ⦋1⦌) s' = Z.δ 0 Q₁ := by
    rw [h₁', δ_prismSimplex, show SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) =
      𝟙 _ by decide]
    exact congrArg _ (SSet.δ_comp_σ_of_le_apply (i := 0) (j := 0) le_rfl E).symm
  obtain ⟨S₁, ⟨hS₁, hS₁'⟩, -⟩ := hπ (SimplexCategory.δ (0 : Fin 3)).op Q₁ s' hQ₁
  have hQ₂ : π.app (op ⦋1⦌) (g.app (op ⦋1⦌) E) = Z.δ 0 Q₂ := by
    rw [δ_prismSimplex, show SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) =
      SimplexCategory.const ⦋1⦌ ⦋1⦌ 1 by decide, prismSimplex_const, h, NatTrans.comp_app_apply]
    exact congrArg (fun y => π.app _ (g.app _ y)) (SSet.δ_comp_σ_self_apply 0 E).symm
  obtain ⟨S₂, ⟨hS₂, hS₂'⟩, -⟩ := hπ (SimplexCategory.δ (0 : Fin 3)).op Q₂ _ hQ₂
  -- the two triangles share their diagonal
  have hd : M.δ 1 S₁ = M.δ 1 S₂ := by
    refine hπ.eq_of_map (SimplexCategory.δ (0 : Fin 2)).op ?_ ?_
    · rw [SSet.δ_naturality_apply, SSet.δ_naturality_apply, hS₁, hS₂]
      refine (δ_prismSimplex P _ _ 1).trans (Eq.trans ?_ (δ_prismSimplex P _ _ 1).symm)
      rw [show SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 _ by decide,
        show SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 _ by decide]
      exact congrArg _ ((SSet.δ_comp_σ_self_apply 1 E).trans (SSet.δ_comp_σ_succ_apply 0 E).symm)
    · change M.δ 0 (M.δ 1 S₁) = M.δ 0 (M.δ 1 S₂)
      rw [δ_δ_congr (a := 0) (b := 1) (c := 0) (d := 0) (by decide),
        δ_δ_congr (a := 0) (b := 1) (c := 0) (d := 0) (by decide)]
      exact (congrArg (M.δ 0) hS₁').trans (Eq.trans (h₀'.trans
        (SSet.δ_naturality_apply g 0 E)) (congrArg (M.δ 0) hS₂').symm)
  refine ⟨M.δ 2 S₁, ?_, ?_, ?_⟩
  · rw [SSet.δ_naturality_apply, hS₁, δ_prismSimplex,
      show SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) =
        SimplexCategory.const ⦋1⦌ ⦋1⦌ 0 by decide, prismSimplex_const]
    exact congrArg _ (SSet.δ_comp_σ_succ_apply 1 E)
  · have hv : liftStart hπ h (T.δ 1 E) = M.δ 1 (M.δ 2 S₂) := by
      refine liftStart_eq hπ h ?_ ?_
      · rw [SSet.δ_naturality_apply, hS₂, δ_prismSimplex,
          show SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 _ by decide]
        exact congrArg _ (SSet.δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) E)
      · rw [δ_δ_congr (a := 0) (b := 2) (c := 1) (d := 0) (by decide)]
        exact (congrArg (M.δ 1) hS₂').trans (SSet.δ_naturality_apply g 1 E).symm
    rw [hv]
    exact (δ_δ_congr (a := 1) (b := 2) (c := 1) (d := 1) (by decide) S₁).trans
      ((congrArg (M.δ 1) hd).trans
        (δ_δ_congr (a := 1) (b := 2) (c := 1) (d := 1) (by decide) S₂).symm)
  · rw [δ_δ_congr (a := 0) (b := 2) (c := 1) (d := 0) (by decide)]
    exact congrArg (M.δ 1) hS₁'

/-- **Lifted starts are natural.** -/
theorem liftStart_natural {T' Z' M' : SSet.{u}} {π' : M' ⟶ Z'} (hπ' : IsCovering π')
    {P' : T' ⟶ pathSpace Z'} {g' : T' ⟶ M'} (h' : P' ≫ pathSpace.ev Z' 1 = g' ≫ π')
    (t : T ⟶ T') (f : Z ⟶ Z') (μ : M ⟶ M') (w : μ ≫ π' = π ≫ f)
    (wP : t ≫ P' = P ≫ (ihom Δ[1]).map f) (wg : t ≫ g' = g ≫ μ) (x : T _⦋0⦌) :
    liftStart hπ' h' (t.app (op ⦋0⦌) x) = μ.app (op ⦋0⦌) (liftStart hπ h x) := by
  obtain ⟨h₁, h₀⟩ := (exists_lifted_path hπ h x).choose_spec.1
  refine (liftStart_eq hπ' h' (s := μ.app _ (exists_lifted_path hπ h x).choose) ?_ ?_).trans
    (SSet.δ_naturality_apply μ 1 _).symm
  · rw [← NatTrans.comp_app_apply, w, NatTrans.comp_app_apply, h₁, map_prismSimplex, ← wP,
      ← prismSimplex_map, SSet.σ_naturality_apply]
  · rw [← SSet.δ_naturality_apply, h₀, ← NatTrans.comp_app_apply, ← wg, NatTrans.comp_app_apply]

end BraidedDualizability.FramedPart

end
