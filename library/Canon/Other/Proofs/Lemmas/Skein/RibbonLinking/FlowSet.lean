import Canon.Other.Proofs.Lemmas.Knot.Chain.Motion
import Canon.Other.Proofs.Lemmas.Skein.RibbonLinking.SelfLinking
import Canon.Other.Proofs.Skein.ModelBox

/-!
# The points of the flow

The flow of a graph lies on its cores and on the segments in its coupons. The segments in the
coupons of a picture form a chain of their own.

## Main definitions

* `Canon.Skein.RibbonLinking.flowSet`, `Canon.Skein.RibbonLinking.outerSet`.
* `Canon.Skein.RibbonLinking.outerSpokes`: the chain of the segments in the coupons of a picture.
-/

noncomputable section

open Set Filter Function
open scoped Manifold Topology

namespace Canon.Skein.RibbonLinking

open ChainLinking RibbonTangle

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- The points of the curves of the flow of a graph. -/
def flowSet (T : Tangle κ Coupon) : Set V :=
  ⋃ i : FlowPiece T, (ownPlacement T).curve i '' Icc 0 1

/-- The points of the flow off the interior of the image of the cube. -/
def outerSet (φ : V → V) (T : Tangle κ Coupon) : Set V := flowSet T \ φ '' modelBox

/-- The segments from the middle of a coupon to its places, with the degrees that flow out. -/
def spokeChain (deg : κ → ℤ) (x : (Icc (0 : ℝ × ℝ) 1 → V) × CouponLabel κ Coupon) : Chain :=
  family (fun p => outWeight deg x.2 p) fun p s =>
    x.1 ⟨spoke (x.2.portPoint p) (flat s), spoke_mem _ (portPoint_mem _ _) (flat_mem_Icc s)⟩

/-- The segments in the coupons of a picture. -/
def outerSpokes (deg : κ → ℤ) (K : RibbonPicture κ Coupon (𝓡 3) V) : Chain :=
  ∑ᶠ x ∈ K.coupons, spokeChain deg x

lemma curve_mem_flowSet (T : Tangle κ Coupon) (e : T.Strand) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    T.curve e t ∈ flowSet T :=
  mem_iUnion.2 ⟨.inl e, t, ht, rfl⟩

lemma isCompact_flowSet (T : Tangle κ Coupon) : IsCompact (flowSet T) :=
  isCompact_iUnion fun i => by
    refine isCompact_Icc.image_of_continuousOn ?_
    rcases i with e | x
    · exact (ownPlacement_isEmbedded.smooth_core e).continuousOn
    · exact (ownPlacement_isEmbedded.smooth_square x.1).continuousOn.comp
        (by unfold spoke; fun_prop) fun s hs => spoke_mem _ (portPoint_mem _ _) hs

/-- The flow chain of a graph lies on the points of its flow. -/
lemma points_flowChain_subset (T : Tangle κ Coupon) (deg : κ → ℤ) :
    points ((ownPlacement T).flowChain deg) ⊆ flowSet T :=
  (points_family_subset _ _).trans <| iUnion_subset fun i => by
    rintro _ ⟨s, rfl⟩
    exact mem_iUnion.2 ⟨i, flat s, flat_mem_Icc s, rfl⟩

/-- The curves of the flow, resting at their ends, are continuously differentiable. -/
lemma contDiff_curve_flat (T : Tangle κ Coupon) (i : FlowPiece T) :
    ContDiff ℝ 1 fun s => (ownPlacement T).curve i (flat s) := by
  refine contDiffOn_univ.1 ?_
  rcases i with e | x
  · exact (ownPlacement_isEmbedded.smooth_core e).comp contDiff_flat.contDiffOn
      fun s _ => flat_mem_Icc s
  · exact (ownPlacement_isEmbedded.smooth_square x.1).comp
      (contDiff_const.add (contDiff_flat.smul contDiff_const)).contDiffOn
      fun s _ => spoke_mem _ (portPoint_mem _ _) (flat_mem_Icc s)

/-- The flow chain of a graph consists of smooth curves. -/
lemma isSmooth_flowChain (T : Tangle κ Coupon) (deg : κ → ℤ) :
    IsSmooth ((ownPlacement T).flowChain deg) := by
  refine isSmooth_family fun i => ⟨contDiff_curve_flat T i, ?_⟩
  rintro _ ⟨s, rfl⟩
  rcases le_total s 0 with h0 | h0
  · refine ⟨0, by simp, ?_⟩
    simp only [flat_of_le (h0.trans (by norm_num : (0 : ℝ) ≤ 1 / 3)),
      flat_of_le (by norm_num : (0 : ℝ) ≤ 1 / 3)]
  rcases le_total s 1 with h1 | h1
  · exact ⟨s, ⟨h0, h1⟩, rfl⟩
  · refine ⟨1, by simp, ?_⟩
    simp only [flat_of_ge ((by norm_num : (2 / 3 : ℝ) ≤ 1).trans h1),
      flat_of_ge (by norm_num : (2 / 3 : ℝ) ≤ 1)]

/-- A small push to the positive sides moves the points of the flow off them. -/
lemma eventually_disjoint_push {T : Tangle κ Coupon} (hT : T.numEnds = 0) {Ψ : ℝ → V → V}
    (hΨ : (ownPlacement T).IsPushOff Ψ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), Disjoint (Ψ ε '' flowSet T) (flowSet T) := by
  obtain ⟨ε₀, hε₀, hne⟩ := ((constFamily (T := T)).pushFamily hT (fun _ => Ψ)
    (hΨ.contDiff.comp contDiff_snd) (fun _ => hΨ.zero) fun _ _ => hΨ.positive).exists_pos_ne
  filter_upwards [Ioc_mem_nhdsGT hε₀] with ε hε
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨x, hx, rfl⟩ hy
  obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.1 hx
  obtain ⟨j, t, ht, e⟩ := mem_iUnion.1 hy
  exact hne 0 (left_mem_Icc.2 zero_le_one) ε hε i j s hs t ht e.symm

end Canon.Skein.RibbonLinking
