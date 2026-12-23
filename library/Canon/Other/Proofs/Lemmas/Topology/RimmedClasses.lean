import Canon.Other.Proofs.Lemmas.Topology.LocalCocycle
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Homotopy.Product

/-!
# Path classes in two pieces glued along a rim

Let two closed pieces cover a space and meet in a rim with an open collar, one piece being the
upper and the other the lower half of the collar. A property of classes of paths that passes to
composites and reversals and holds for the paths in either piece holds for every class: near the
rim a path is homotopic to a vertical segment, a path in the rim and a vertical segment.

## Main results

* `Canon.pathClass_induction_of_rim`
-/

noncomputable section

open Set Topology
open scoped unitInterval
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient (mk)

namespace Canon

variable {B R : Type*} [TopologicalSpace B] [TopologicalSpace R]

/-- A path in the cylinder is homotopic to a vertical segment to the middle, its shadow there and a
vertical segment. -/
theorem quotient_prod_real_eq {p q : R} {s t : ℝ} (β : Path (p, s) (q, t)) :
    mk β = (Path.Homotopic.prod (Quotient.refl p) (mk (Path.segment s 0))).trans
      ((Path.Homotopic.prod (mk (β.map continuous_fst)) (Quotient.refl 0)).trans
        (Path.Homotopic.prod (Quotient.refl q) (mk (Path.segment 0 t)))) := by
  rw [Path.Homotopic.comp_prod_eq_prod_comp, Path.Homotopic.comp_prod_eq_prod_comp]
  have : ContractibleSpace ℝ := RealTopologicalVectorSpace.contractibleSpace
  conv_lhs => rw [← Path.Homotopic.prod_projLeft_projRight (mk β)]
  refine congrArg₂ Path.Homotopic.prod ?_ (Subsingleton.elim _ _)
  simp only [Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.refl_trans]
  rfl

/-- A property of path classes that passes to composites and holds for the paths in either of two
pieces glued along a collared rim holds for every class. -/
theorem pathClass_induction_of_rim {A₁ A₂ : Set B} (hA₁ : IsClosed A₁) (hA₂ : IsClosed A₂)
    (hcov : A₁ ∪ A₂ = univ) {c : R × ℝ → B} (hc : IsOpenEmbedding c)
    (hc₁ : ∀ q, 0 ≤ q.2 → c q ∈ A₁) (hc₂ : ∀ q, q.2 ≤ 0 → c q ∈ A₂)
    (hmeet : A₁ ∩ A₂ ⊆ range c) {P : ∀ {a b : B}, Quotient a b → Prop}
    (trans : ∀ {a b d : B} (p : Quotient a b) (q : Quotient b d), P p → P q → P (p.trans q))
    (h₁ : ∀ {a b : B} (p : Path a b), range p ⊆ A₁ → P (mk p))
    (h₂ : ∀ {a b : B} (p : Path a b), range p ⊆ A₂ → P (mk p))
    {a b : B} (p : Quotient a b) : P p := by
  classical
  have hor : ∀ z, z ∈ A₁ ∨ z ∈ A₂ := fun z => (Set.ext_iff.1 hcov z).2 (mem_univ z)
  let U : B → Set B := fun z => if z ∈ range c then range c else if z ∈ A₁ then A₂ᶜ else A₁ᶜ
  refine pathClass_induction_of_small (U := U) (fun z => ?_) (fun z => ?_)
    (P := fun {a b} q => P q) (fun z a b γ hγ => ?_) trans p
  · simp only [U]
    split_ifs
    exacts [hc.isOpen_range, hA₂.isOpen_compl, hA₁.isOpen_compl]
  · simp only [U]
    split_ifs with h h'
    · exact h
    · exact fun h'' => h (hmeet ⟨h', h''⟩)
    · exact h'
  simp only [U] at hγ
  split_ifs at hγ with h h'
  rotate_left
  · exact h₁ γ fun y hy => (hor y).resolve_right (hγ hy)
  · exact h₂ γ fun y hy => (hor y).resolve_left (hγ hy)
  -- near the rim
  let e : R × ℝ ≃ₜ range c := hc.isEmbedding.toHomeomorph
  obtain ⟨⟨x, s⟩, rfl⟩ : a ∈ range c := hγ ⟨0, γ.source⟩
  obtain ⟨⟨y, t⟩, rfl⟩ : b ∈ range c := hγ ⟨1, γ.target⟩
  let β : Path (x, s) (y, t) :=
    { toFun := fun u => e.symm ⟨γ u, hγ ⟨u, rfl⟩⟩
      continuous_toFun := e.symm.continuous.comp (γ.continuous.subtype_mk _)
      source' := e.symm_apply_eq.2 (Subtype.ext γ.source)
      target' := e.symm_apply_eq.2 (Subtype.ext γ.target) }
  let cc : C(R × ℝ, B) := ⟨c, hc.continuous⟩
  have hγβ : mk γ = (mk β).map cc := congrArg mk (Path.ext (funext fun u =>
    (congrArg Subtype.val (e.apply_symm_apply ⟨γ u, hγ ⟨u, rfl⟩⟩)).symm))
  have hmap : ∀ {u v w : R × ℝ} (p : Quotient u v) (q : Quotient v w),
      (p.trans q).map cc = (p.map cc).trans (q.map cc) := fun p q =>
    (FundamentalGroupoid.map cc).map_comp p q
  -- a segment is in one piece
  have hseg : ∀ (z : R) (u v : ℝ), 0 ≤ u ∧ 0 ≤ v ∨ u ≤ 0 ∧ v ≤ 0 →
      P ((Path.Homotopic.prod (Quotient.refl z) (mk (Path.segment u v))).map cc) := by
    intro z u v huv
    rw [← Path.Homotopic.Quotient.mk_refl, Path.Homotopic.prod_lift,
      ← Path.Homotopic.Quotient.mk_map]
    have hr : ∀ w, (Path.segment u v) w ∈ uIcc u v := fun w => by
      rw [← segment_eq_uIcc, ← Path.range_segment]
      exact mem_range_self w
    rcases huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact h₁ _ (range_subset_iff.2 fun w => hc₁ _ ((le_min hu hv).trans (hr w).1))
    · exact h₂ _ (range_subset_iff.2 fun w => hc₂ _ ((hr w).2.trans (max_le hu hv)))
  rw [hγβ, quotient_prod_real_eq β, hmap, hmap]
  refine trans _ _ (hseg x s 0 ((le_total 0 s).imp (⟨·, le_rfl⟩) (⟨·, le_rfl⟩)))
    (trans _ _ ?_ (hseg y 0 t ((le_total 0 t).imp (⟨le_rfl, ·⟩) (⟨le_rfl, ·⟩))))
  rw [← Path.Homotopic.Quotient.mk_refl, Path.Homotopic.prod_lift,
    ← Path.Homotopic.Quotient.mk_map]
  exact h₁ _ (range_subset_iff.2 fun w => hc₁ _ le_rfl)

end Canon

end
