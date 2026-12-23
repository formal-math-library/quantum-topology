import Canon.Other.Proofs.Lemmas.Topology.EdgeLoop
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.PathConnected

/-!
# The classes of the spans of a parametrised loop

For a continuous function of a real parameter, the part between two parameters at which it is in
a simply connected set `R` gives a loop at a point of `R`, gone to and come back from inside `R`.
These loops multiply as the spans join up, so a loop is the product of the edge loops at the
places at which it leaves `R`.

## Main results

* `Canon.spanClass_mul`
* `Canon.spanClass_eq_one`
-/

noncomputable section

open Set
open scoped unitInterval
open Path.Homotopic.Quotient (mk)

namespace Canon

variable {X : Type*} [TopologicalSpace X] {R : Set X} {x₀ : X} (f : C(ℝ, X))

/-- The path along `f` between two parameters. -/
def spanPath (a b : ℝ) : Path (f a) (f b) := (Path.segment a b).map f.continuous

variable (hR : IsSimplyConnected R) (hx₀ : x₀ ∈ R)

/-- The loop of the span between two parameters at which `f` is in `R`. -/
def spanClass {a b : ℝ} (ha : f a ∈ R) (hb : f b ∈ R) : FundamentalGroup X x₀ :=
  FundamentalGroup.fromPath (mk (((hR.isPathConnected.joinedIn x₀ hx₀ _ ha).somePath.trans
    (spanPath f a b)).trans (hR.isPathConnected.joinedIn _ hb x₀ hx₀).somePath))

variable {f} {a b c : ℝ} (ha : f a ∈ R) (hb : f b ∈ R) (hc : f c ∈ R)

/-- A span that is in `N` gives an edge loop. -/
lemma isEdgeLoop_spanClass {N : Set X} (hN : ∀ u ∈ uIcc a b, f u ∈ N) :
    IsEdgeLoop R N (f a) (f b) (spanClass f hR hx₀ ha hb) :=
  ⟨_, _, _, range_subset_iff.2 (JoinedIn.somePath_mem _), range_subset_iff.2 fun s =>
      hN _ (segment_eq_uIcc a b ▸ (range_subset_iff.1 (Path.range_segment a b).subset s)),
    range_subset_iff.2 (JoinedIn.somePath_mem _), rfl⟩

/-- Spans that follow one another multiply. -/
lemma spanClass_mul :
    spanClass f hR hx₀ hb hc * spanClass f hR hx₀ ha hb = spanClass f hR hx₀ ha hc := by
  have hback : mk (hR.isPathConnected.joinedIn _ hb x₀ hx₀).somePath =
      (mk (hR.isPathConnected.joinedIn x₀ hx₀ _ hb).somePath).symm := by
    rw [← Path.Homotopic.Quotient.mk_symm]
    exact Path.Homotopic.Quotient.eq.2 (hR.path_homotopic
      (range_subset_iff.2 (JoinedIn.somePath_mem _))
      (by rw [Path.symm_range]; exact range_subset_iff.2 (JoinedIn.somePath_mem _)))
  have hseg : (mk (spanPath f a b)).trans (mk (spanPath f b c)) = mk (spanPath f a c) := by
    rw [← Path.Homotopic.Quotient.mk_trans, spanPath, spanPath, spanPath, ← Path.map_trans]
    exact Path.Homotopic.Quotient.eq.2
      ((SimplyConnectedSpace.paths_homotopic ((Path.segment a b).trans (Path.segment b c))
        (Path.segment a c)).map f)
  simp only [spanClass, FundamentalGroup.mul_def, Path.Homotopic.Quotient.mk_trans, hback,
    Path.Homotopic.Quotient.trans_assoc]
  simp only [← Path.Homotopic.Quotient.trans_assoc]
  simp [Path.Homotopic.Quotient.trans_assoc, ← hseg]

/-- A span that stays in `R` is trivial. -/
lemma spanClass_eq_one (h : ∀ u ∈ uIcc a b, f u ∈ R) : spanClass f hR hx₀ ha hb = 1 :=
  (isEdgeLoop_spanClass hR hx₀ ha hb h).eq_one hR hR (by
    rw [inter_self]
    exact hR.isPathConnected.joinedIn _ ha _ hb)

/-- The class of a loop over one period at its base point is the span over that period. -/
lemma fromPath_eq_spanClass (hb' : f b = f a) (hxa : f a = x₀) (γ : Path x₀ x₀)
    (hγ : ∀ s : I, γ s = f (AffineMap.lineMap a b (s : ℝ))) :
    FundamentalGroup.fromPath (mk γ) = spanClass f hR hx₀ ha hb := by
  subst hxa
  unfold spanClass
  refine congrArg FundamentalGroup.fromPath ?_
  have e : (spanPath f a b).cast rfl hb'.symm = γ := by
    ext s
    rw [hγ]
    rfl
  have e' : ∀ {y : X} (h : y = f a) (p : Path (f a) y) (q : Path y (f a)) (hq : range q ⊆ R),
      mk (p.trans q) = mk (p.cast rfl h.symm) := by
    rintro y rfl p q hq
    rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.eq.2
      (hR.path_homotopic hq (q := Path.refl _) (by simpa using hx₀)),
      Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl]
    rfl
  rw [← e, ← e' hb' _ (hR.isPathConnected.joinedIn _ hb _ hx₀).somePath
    (range_subset_iff.2 (JoinedIn.somePath_mem _))]
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.eq.2
      (hR.path_homotopic (range_subset_iff.2 (hR.isPathConnected.joinedIn _ hx₀ _ ha).somePath_mem)
        (q := Path.refl _) (by simpa using hx₀)),
    Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.refl_trans]

end Canon
