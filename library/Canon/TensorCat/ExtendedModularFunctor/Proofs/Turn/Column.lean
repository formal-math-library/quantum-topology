/-
The turned coupon in the column over the cube.
-/
import Canon.DGGPR.Proofs.Local.CubeFamily
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Turn.Turned

/-!
# The turned coupon in the column

A diffeomorphism supported in the open cube which carries a coupon turned round onto a turned
coupon carries the figure of the coupon in the column, turned round, onto that of the turned
coupon: the lines below and above the cube change places.

## Main results

* `BordismPresentation.ModularFunctor.columnFigure_turned`.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB RibbonDiagramB
open DGGPR.Spanning (columnSlab columnFigure shift)
open scoped ContDiff Manifold Topology

universe v u

noncomputable section

namespace BordismPresentation.ModularFunctor

variable {C : Type u} [Category.{v} C]

/-- A translated line over one point is a ribbon. -/
private theorem map_shift_point (a : C × Bool) (e : ℝ) :
    (RibbonDiagramB.point a).cylinder.map (shift e) =
      planeRibbon centreLine (Icc e (1 + e)) (outward a.2) a.1 := by
  rw [cylinder_point_eq_planeRibbon, map_planeRibbon (d := centreLine) (ψ := fun s => s + e)
    (τ := 1) (J := Icc e (1 + e)) (by unfold shift; fun_prop) differentiable_centreLine
    differentiable_centreLine (by fun_prop) one_pos (mul_one _) (fun s _ => by simp)
    (fun s _ => rfl) (fun s _ => Eventually.of_forall fun x => rfl) ?_, mul_one]
  simp

/-- A vertical ribbon turned round. -/
private theorem map_turnRound_line {u w : ℝ} (h : u < w) (σ : ℝ) (X : C) :
    (planeRibbon centreLine (Icc u w) σ X).map turnRound =
      planeRibbon centreLine (Icc (1 - w) (1 - u)) (-σ) X := by
  rw [map_planeRibbon (d := centreLine) (ψ := fun s => 1 - s) (τ := -1)
    (J := Icc (1 - w) (1 - u)) (contDiff_turnRound.differentiable (by simp))
    differentiable_centreLine differentiable_centreLine (by fun_prop) h (by norm_num)
    (fun s _ => by simp) (fun s _ => by simp [turnRound, centreLine]; norm_num)
    (fun s _ => Eventually.of_forall fun x => rfl) (by simp), mul_neg_one]

/-- The image of the points over a set of a figure. -/
private theorem map_restrict (T : Figure C) {f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {S : Set (ℝ × ℝ × ℝ)}
    (hS : ∀ x, f x ∈ S ↔ x ∈ S) :
    Figure.map f ({z ∈ T.1 | z.1 ∈ S}, T.2) = ({z ∈ (T.map f).1 | z.1 ∈ S}, (T.map f).2) := by
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) rfl
  · rintro ⟨y, ⟨hy, hy'⟩, rfl⟩
    exact ⟨⟨y, hy, rfl⟩, (hS _).2 hy'⟩
  · rintro ⟨⟨y, hy, rfl⟩, hz⟩
    exact ⟨y, ⟨hy, (hS _).1 hz⟩, rfl⟩

variable [MonoidalCategory C] [RightRigidCategory C]

/-- The column figure between two rows of one point, as the points over the slab of a union. -/
private theorem columnFigure_eq {a b : C × Bool}
    (E : RibbonDiagramB C (FreeMonoidalCategory.of a) (.of b)) :
    columnFigure E = ({z ∈ ((RibbonDiagramB.point a).cylinder.map (shift (-1)) ⊔ E.figure ⊔
        (RibbonDiagramB.point b).cylinder.map (shift 1)).1 | z.1 ∈ columnSlab},
      ((RibbonDiagramB.point a).cylinder.map (shift (-1)) ⊔ E.figure ⊔
        (RibbonDiagramB.point b).cylinder.map (shift 1)).2) := by
  refine Prod.ext rfl ?_
  simp only [map_shift_point]
  show E.figure.2 = ∅ ∪ E.figure.2 ∪ ∅
  rw [empty_union, union_empty]

/-- **The turned coupon in the column.** -/
theorem columnFigure_turned {q p : C} (g : p ⟶ qᘁ)
    (R : RibbonDiagramB C ((FreeMonoidalCategory.of (q, true)).tensor (.of (q, false))) .unit)
    (Φ : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ))
    {K : Set (ℝ × ℝ × ℝ)} (hK : IsCompact K) (hKo : K ⊆ openCube) (hfix : ∀ x ∉ K, Φ x = x)
    (h : (turnedExpr g R).figure =
      ((RibbonDiagramB.coupon (.of (p, true)) (.of (q, false)) g).figure.map turnRound).map Φ) :
    ((columnFigure (RibbonDiagramB.coupon (.of (p, true)) (.of (q, false)) g)).map turnRound).map
        Φ = columnFigure (turnedExpr g R) := by
  have dR : Differentiable ℝ turnRound := contDiff_turnRound.differentiable (by simp)
  have dΦ : Differentiable ℝ Φ := Φ.contMDiff.contDiff.differentiable (by simp)
  have hline : ∀ (a : C) (σ u w : ℝ), (w ≤ 0 ∨ 1 ≤ u) →
      (planeRibbon centreLine (Icc u w) σ a).map Φ = planeRibbon centreLine (Icc u w) σ a := by
    intro a σ u w huw
    refine Figure.map_eq_self (fun z hz => ?_) fun z hz => hz.elim
    obtain ⟨s, hs, x, -, y, -, e, rfl⟩ := hz
    have hn : centreLine s ∉ K := fun hc => by
      obtain ⟨-, ht⟩ := hKo hc
      simp only [centreLine, mem_Ioo] at ht
      rcases huw with h' | h' <;> linarith [hs.1, hs.2, ht.1, ht.2]
    have e' : (Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) =ᶠ[𝓝 (centreLine s)] _root_.id :=
      eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds hn) hfix
    exact ⟨hfix _ hn, by rw [e'.fderiv_eq, fderiv_id]⟩
  have hslab : ∀ x, Φ (turnRound x) ∈ columnSlab ↔ x ∈ columnSlab := by
    intro x
    have h1 : turnRound x ∈ columnSlab ↔ x ∈ columnSlab := by
      simp only [columnSlab, turnRound, unitSquare, mem_ofPred_eq, mem_prod, mem_Icc, mem_Ioo]
      constructor <;> rintro ⟨⟨⟨a, b⟩, c, d⟩, e, f⟩ <;>
        exact ⟨⟨⟨a, b⟩, by linarith, by linarith⟩, by linarith, by linarith⟩
    rw [← h1]
    have hsub : openCube ⊆ columnSlab := fun z hz =>
      ⟨⟨Ioo_subset_Icc_self hz.1.1, Ioo_subset_Icc_self hz.1.2⟩, by linarith [hz.2.1],
        by linarith [hz.2.2]⟩
    by_cases hy : turnRound x ∈ K
    · refine iff_of_true (hsub ?_) (hsub (hKo hy))
      by_contra hc
      have e : Φ (turnRound x) = turnRound x := Φ.injective (hfix _ fun hk => hc (hKo hk))
      exact hc (by rw [e]; exact hKo hy)
    · rw [hfix _ hy]
  let E := RibbonDiagramB.coupon (.of (p, true)) (.of (q, false)) g
  have key : (((RibbonDiagramB.point (p, true)).cylinder.map (shift (-1)) ⊔ E.figure ⊔
      (RibbonDiagramB.point (q, false)).cylinder.map (shift 1)).map turnRound).map Φ =
      (RibbonDiagramB.point (q, true)).cylinder.map (shift (-1)) ⊔ (turnedExpr g R).figure ⊔
        (RibbonDiagramB.point (p, false)).cylinder.map (shift 1) := by
    rw [map_shift_point, map_shift_point, map_shift_point, map_shift_point, h]
    rw [Figure.map_sup, Figure.map_sup, Figure.map_sup, Figure.map_sup,
      map_turnRound_line (show (-1 : ℝ) < 1 + -1 by norm_num),
      map_turnRound_line (show (1 : ℝ) < 1 + 1 by norm_num),
      hline _ _ _ _ (Or.inr (by norm_num)), hline _ _ _ _ (Or.inl (by norm_num))]
    refine ((show ∀ a b c : Figure C, a ⊔ b ⊔ c = c ⊔ b ⊔ a from fun a b c => by ac_rfl)
      _ _ _).trans (congrArg₂ (· ⊔ ·) (congrArg (· ⊔ _) ?_) ?_) <;>
      norm_num [RibbonGraphB.outward]
  rw [Figure.map_map dR dΦ] at key ⊢
  rw [columnFigure_eq, columnFigure_eq]
  exact (map_restrict (f := Φ ∘ turnRound) _ hslab).trans
    (congrArg (fun T : Figure C => ({z ∈ T.1 | z.1 ∈ columnSlab}, T.2)) key)

end BordismPresentation.ModularFunctor

end
