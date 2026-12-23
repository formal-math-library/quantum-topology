/-
States of weights exact over a base are joined by the steps.
-/
import Canon.SpineCalculus.HMoves.Proofs.Carried.Chain
import Canon.SpineCalculus.HMoves.Proofs.Carried.ExactLink
import Canon.SpineCalculus.HMoves.Proofs.StateStarring

/-!
# The relation of weights given by their states

Weights are related when they have states with the given link alike and all these states are
joined by the steps. If isotopies are steps and edges of states can be starred by steps, this
relation is closed under the steps of weights exact over a base in which the link is a union of
edges.

## Main definitions

* `SpineCalculus.StatesRelated r L`: the relation of weights.

## Main results

* `SpineCalculus.isStepClosed_statesRelated`
-/

noncomputable section

open Set Manifold3 QuantumHyperbolic TuraevViro Relation SpineCalculus.EdgeStar
open scoped unitInterval

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M]

/-- Both weights or neither have a state with the link `L`, and all of them are joined by `r`. -/
def StatesRelated (r : LinkedTriangulation M → LinkedTriangulation M → Prop) (L : Set M)
    (x y : Σ U : Type, Weights M U) : Prop :=
  ((∃ X : LinkedTriangulation M, X.carrier = L ∧ X.IsStateOf x.2) ↔
    ∃ Y : LinkedTriangulation M, Y.carrier = L ∧ Y.IsStateOf y.2) ∧
  ∀ X Y : LinkedTriangulation M, X.carrier = L → X.IsStateOf x.2 → Y.carrier = L →
    Y.IsStateOf y.2 → EqvGen r X Y

variable {r : LinkedTriangulation M → LinkedTriangulation M → Prop} {L : Set M}

/-- If isotopies are steps, the relation is an equivalence. -/
theorem equivalence_statesRelated (hiso : ∀ X Y : LinkedTriangulation M, X.IsIsotopicTo Y → r X Y) :
    Equivalence (StatesRelated r L) where
  refl _ := ⟨Iff.rfl, fun _ _ hX hX' hY hY' =>
    .rel _ _ (hiso _ _ (hX'.isIsotopicTo hY' (hX.trans hY.symm)))⟩
  symm h := ⟨h.1.symm, fun X Y hX hX' hY hY' => (h.2 Y X hY hY' hX hX').symm _ _⟩
  trans h h' := ⟨h.1.trans h'.1, fun X Z hX hX' hZ hZ' => by
    obtain ⟨Y, hY, hY'⟩ := h.1.1 ⟨X, hX, hX'⟩
    exact (h.2 X Y hX hX' hY hY').trans _ _ _ (h'.2 Y Z hY hY' hZ hZ')⟩

variable [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {V : Type} [DecidableEq V] {B : Weights M V}

/-- **The states follow the steps of weights.** Over a base in which the link is a union of edges
the relation of weights by their states is closed under the steps. -/
theorem isStepClosed_statesRelated (hL : IsTameLink L) (hne : L.Nonempty)
    {HB : Finset (Finset V)} (hB : IsLinkEdges B HB L)
    (hiso : ∀ X Y : LinkedTriangulation M, X.IsIsotopicTo Y → r X Y)
    (hstar : ∀ (X : LinkedTriangulation M) (φ : X.tri.Tet × Equiv.Perm (Fin 4))
      (y : stdSimplex ℝ (Fin 4)), y.1 2 = 0 → y.1 3 = 0 → 0 < y.1 0 → 0 < y.1 1 →
      3 ≤ ringLength φ →
      InjOn (fun i => cornerPoint X.quasiRegular (flagAt φ i).1 ((flagAt φ i).2 2))
        (Iio (ringLength φ)) →
      ∃ Y, EqvGen r X Y ∧ X.IsStarring (flagPoint X.quasiRegular φ y) Y) :
    IsStepClosed B (StatesRelated r L) := by
  classical
  have hgood : ∀ {U : Type} {W : Weights M U} {car : U → Finset V}, W.faces.Finite →
      IsExactOver W B car → ∃ X : LinkedTriangulation M, X.carrier = L ∧ X.IsStateOf W :=
    fun {U W car} hfin hW =>
      let ⟨_, hH⟩ := exists_isLinkEdges_of_isExactOver hL hB hfin hW
      exists_isStateOf hfin hH hne
  refine ⟨equivalence_statesRelated hiso, ?_, ?_, ?_⟩
  · intro U W W' car hfin hW hW' hf H hc h0 h1 hH
    refine ⟨iff_of_true (hgood hfin hW) (hgood (hf ▸ hfin) hW'), fun X Y hX hX' hY hY' => ?_⟩
    have hHL : H 1 '' L = L := by
      conv_lhs => rw [← hB.iUnion_eq, image_iUnion₂]
      conv_rhs => rw [← hB.iUnion_eq]
      exact iUnion₂_congr fun e he => hH 1 e (hB.mem_faces e he)
    exact .rel _ _ (hiso _ _ ⟨H, hc, h0, hX'.nonempty_carrying hY' (H 1) h1 (by rw [hX, hY, hHL])⟩)
  · intro U U' _ W car hfin hW f g hgf
    refine ⟨⟨fun ⟨X, hX, hX'⟩ => ⟨X, hX, hX'.relabel f g hgf⟩,
      fun ⟨Y, hY, hY'⟩ => ⟨Y, hY, hY'.of_relabel f g hgf⟩⟩, fun X Y hX hX' hY hY' => ?_⟩
    exact .rel _ _ (hiso _ _ (hX'.isIsotopicTo (hY'.of_relabel f g hgf) (hX.trans hY.symm)))
  · intro U _ W car hfin hW a w c haw hca hcw he hc hcar
    have hfin' : (W.stellar haw hca hcw he hc).faces.Finite := by
      refine ((insert c (hfin.toFinset.biUnion id)).powerset.finite_toSet).subset fun s hs => ?_
      rw [Finset.mem_coe, Finset.mem_powerset]
      intro u hu
      by_cases huc : u = c
      · exact huc ▸ Finset.mem_insert_self _ _
      refine Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ?_)
      rcases hs with hs | hs
      · exact ⟨s, hfin.mem_toFinset.2 hs.1, hu⟩
      · exact ⟨_, hfin.mem_toFinset.2 hs.2.2,
          Finset.mem_union_left _ (Finset.mem_erase.2 ⟨huc, hu⟩)⟩
    refine ⟨iff_of_true (hgood hfin hW)
      (hgood hfin' ((isExactOver_stellar_iff haw hca hcw he hc hcar).2 hW)),
      fun X Y hX hX' hY hY' => ?_⟩
    obtain ⟨Z, hXZ, hZ, hZ'⟩ := hX'.exists_stellar hstar haw hca hcw he hc
    exact hXZ.trans _ _ _ (.rel _ _ (hiso _ _ (hZ'.isIsotopicTo hY' (hZ.trans (hX.trans hY.symm)))))

end SpineCalculus

end
