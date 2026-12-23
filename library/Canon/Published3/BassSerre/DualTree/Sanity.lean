/-
Tests for the dual tree of a hypersurface.
-/
import Canon.Lemmas.Links3.BassSerre.DualTree
import Canon.Lemmas.Links3.BassSerre.PiecesOfLine
import Canon.Lemmas.Port.Manifold.PeripheralRigid.SurfaceTree
import Canon.Published3.BassSerre.DualTree
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Tests for the dual tree of a hypersurface

* For a compact set with a collar in a space with a universal covering the graph is a tree
  (`isTree`).
* The fundamental group acts on it (`adj_smul_iff`), and the stabiliser of a vertex is the image of
  the fundamental group of a component of the complement (`smul_eq_iff`).
* Examples: a point of the circle (`isTree_circle`) and a point of the real line (`adj_line`).
* Non-example: two components of the line without two points that are not neighbours
  (`not_adj_line`).
-/

namespace Published3.BassSerre.DualTreeSanity

open Set Topology
open scoped Manifold

variable {X : Type*} [TopologicalSpace X] {x₀ : X}

/-- For a compact set with a collar, in a connected space with a universal covering, the graph is a
tree. -/
theorem isTree [T2Space X] [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    (hX : ∀ x : X, ∃ N ∈ 𝓝 x, ∀ (a : X) (l : Path a a), range l ⊆ N → l.Homotopic (Path.refl a))
    (C : Port.TwoSidedCut X) : (dualTree x₀ C.surface).IsTree :=
  isTree_dualTree C hX

/-- The fundamental group acts on the graph. -/
theorem adj_smul_iff (S : Set X) (g : FundamentalGroup X x₀) (u v : Port.Piece x₀ Sᶜ) :
    (dualTree x₀ S).Adj (g • u) (g • v) ↔ (dualTree x₀ S).Adj u v := by
  have key : ∀ (g : FundamentalGroup X x₀) (u v : Port.Piece x₀ Sᶜ),
      (dualTree x₀ S).Adj u v → (dualTree x₀ S).Adj (g • u) (g • v) := by
    intro g u v h
    rw [dualTree, SimpleGraph.fromRel_adj] at h ⊢
    refine ⟨fun e => h.1 (smul_left_cancel g e), h.2.imp ?_ ?_⟩ <;>
    · rintro ⟨a, b, ha, hb, p, γ, hγ, rfl, rfl⟩
      exact ⟨a, b, ha, hb, _, γ, hγ, rfl, by
        rw [Port.Piece.smul_of, Path.Homotopic.Quotient.trans_assoc]⟩
  exact ⟨fun h => by simpa using key g⁻¹ _ _ h, key g u v⟩

/-- The stabiliser of a vertex is the image of the fundamental group of the component of the
complement in which its paths end. -/
theorem smul_eq_iff (S : Set X) (g : FundamentalGroup X x₀) {x : X} (hx : x ∈ Sᶜ)
    (γ : Path x₀ x) : g • Port.Piece.of hx (.mk γ) = Port.Piece.of hx (.mk γ) ↔
      g ∈ Port.CharacterVariety.pi1Image Sᶜ ⟨x, hx⟩ γ :=
  Port.Piece.smul_mk_eq_iff g hx γ

/-! ### The circle -/

/-- A point of the circle, with its neighbourhood as a collar. -/
noncomputable def circlePoint : Port.TwoSidedCut Circle where
  surface := {1}
  collar z := Circle.exp (Real.arctan z.2)
  isCompact := isCompact_singleton
  isOpenEmbedding := by
    refine .of_continuous_injective_isOpenMap (by fun_prop) ?_ ?_
    · rintro ⟨z, t⟩ ⟨w, u⟩ h
      refine Prod.ext (Subsingleton.elim z w) (Real.arctan_injective ?_)
      have hπ := Real.pi_pos
      rw [← Circle.arg_exp (x := Real.arctan t) (by linarith [Real.neg_pi_div_two_lt_arctan t])
          (by linarith [Real.arctan_lt_pi_div_two t]),
        ← Circle.arg_exp (x := Real.arctan u) (by linarith [Real.neg_pi_div_two_lt_arctan u])
          (by linarith [Real.arctan_lt_pi_div_two u])]
      exact congrArg (fun z : Circle => (z : ℂ).arg) h
    · have h1 : IsOpenMap Real.arctan :=
        isOpen_Ioo.isOpenMap_subtype_val.comp Real.tanOrderIso.symm.toHomeomorph.isOpenMap
      have h2 : IsOpenMap (Prod.snd : ({1} : Set Circle) × ℝ → ℝ) := isOpenMap_snd
      exact isLocalHomeomorph_circleExp.isOpenMap.comp (h1.comp h2)
  collar_zero := by
    rintro ⟨_, rfl⟩
    simp

/-- Example.  The dual tree of a point of the circle is a tree with more than one vertex, although
the circle without the point is connected. -/
theorem isTree_circle (x₀ : Circle) :
    (dualTree x₀ {1}).IsTree ∧ ∃ u v, (dualTree x₀ {1}).Adj u v := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 1)) Circle
  have hloc := Port.exists_nhds_loops_nullhomotopic_of_model (𝓡 1) (M := Circle)
  obtain ⟨p⟩ : Nonempty (Path x₀ 1) := PathConnectedSpace.joined x₀ 1
  exact ⟨isTree hloc circlePoint, _, _,
    dualTree_surface circlePoint ▸ circlePoint.adj_ends hloc (.of rfl (.mk p))⟩

/-! ### The real line -/

/-- Example.  The real line without the point `0` has two components, and they are joined by an
edge. -/
theorem adj_line (p : Path.Homotopic.Quotient (2 : ℝ) (-1))
    (q : Path.Homotopic.Quotient (2 : ℝ) 1) :
    (dualTree (2 : ℝ) {0}).Adj (.of (by simp) p) (.of (by simp) q) := by
  rw [dualTree, SimpleGraph.fromRel_adj]
  refine ⟨of_ne_of_lt (c := 0) _ _ (by simp) (by simp) p q, .inl ⟨-1, 1, _, _, p,
    Path.segment (-1) 1, ?_, rfl, congrArg _ (Subsingleton.elim _ _)⟩⟩
  have key (t : unitInterval) : Path.segment (-1 : ℝ) 1 t ∈ ({0} : Set ℝ) ↔ (t : ℝ) = 1 / 2 := by
    rw [mem_singleton_iff, Path.segment_apply, AffineMap.lineMap_apply_module']
    constructor <;> intro h <;> [skip; rw [h]] <;> simp at * <;> linarith
  exact ⟨⟨1 / 2, by norm_num, by norm_num⟩, (key _).2 rfl, fun t ht => Subtype.ext ((key t).1 ht)⟩

/-- Non-example.  A path from `-1` to `2` meets the points `0` and `1` both, so the components of
the real line without these points in which `-1` and `2` lie are not neighbours. -/
theorem not_adj_line (p : Path.Homotopic.Quotient (2 : ℝ) (-1))
    (q : Path.Homotopic.Quotient (2 : ℝ) 2) :
    ¬ (dualTree (2 : ℝ) {0, 1}).Adj (.of (by norm_num) p) (.of (by norm_num) q) := by
  have side {a b c : ℝ} {ha : a ∈ ({0, 1} : Set ℝ)ᶜ} {hb : b ∈ ({0, 1} : Set ℝ)ᶜ} {p' q'}
      (h : Port.Piece.of (x₀ := 2) ha p' = Port.Piece.of hb q') (hc : c ∈ ({0, 1} : Set ℝ)) :
      c ∉ uIcc a b := fun h' => of_ne_of_lt ha hb (not_not.2 hc) h' _ _ h
  have key {a b : ℝ} (γ : Path a b) (h0 : 0 ∈ uIcc a b) (h1 : 1 ∈ uIcc a b) :
      ¬ ∃! t, γ t ∈ ({0, 1} : Set ℝ) := by
    obtain ⟨s, hs⟩ := exists_eq_of_mem_Icc γ h0
    obtain ⟨t, ht⟩ := exists_eq_of_mem_Icc γ h1
    intro h
    have := h.unique (y₁ := s) (y₂ := t) (by simp [hs]) (by simp [ht])
    exact zero_ne_one (hs.symm.trans ((congrArg γ this).trans ht))
  rw [dualTree, SimpleGraph.fromRel_adj]
  rintro ⟨-, ⟨a, b, ha, hb, p', γ, hγ, h1, h2⟩ | ⟨a, b, ha, hb, p', γ, hγ, h1, h2⟩⟩
  · have ha' := side (c := 0) h1 (by simp)
    have hb' := side (c := 1) h2 (by simp)
    refine key γ ?_ ?_ hγ <;> rw [mem_uIcc] at * <;> by_contra h <;> grind
  · have ha' := side (c := 1) h1 (by simp)
    have hb' := side (c := 0) h2 (by simp)
    refine key γ ?_ ?_ hγ <;> rw [mem_uIcc] at * <;> by_contra h <;> grind

end Published3.BassSerre.DualTreeSanity
