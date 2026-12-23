import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.GatedOn
import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.GatedSegment

/-!
# Levels of strands in gates

A tangle whose strands run in gates over an interval of levels of a band takes one value at the
admissible levels inside.
-/

noncomputable section

open Set Filter Bundle Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {ι : Type*} [Finite ι] [DecidableEq ι] {b : ι → LevelBand F} {V : Type*}
  {hb : Pairwise (Disjoint on fun e => (b e).range)} {v : StatedTangle F → V}
  (hP : IsStepInvariant b v)
include hP

/-- At a level the value of the unchanged data of a site is that of its tangle. -/
lemma GraphSite.value_data {e : ι} {N : ℕ} (S : GraphSite b e N) {y : ℝ} (hy : y ∈ Icc S.a S.c)
    (h : S.data.IsAdmissibleLevel y) {α : StatedTangle F}
    (hα : ∃ (a : Fin S.numLoops ≃ Fin α.numLoops) (a' : Fin S.numArcs ≃ Fin α.numArcs),
      IsRenumbering a a' (fun _ => false) S.strands α.strands ∧
        ∀ i u, α.state (a' i, u) = S.state (i, u)) :
    S.value hb v y S.data = levelValue hb v (S.levels y) α := by
  obtain ⟨a, a', hren, hst⟩ := hα
  rw [S.value_eq hb v y S.allows_data]
  refine levelValue_eq_of_step hP (StatedTangle.isAdmissibleStep_of_isRenumbering (a := a)
    (a' := a') (t := fun _ => false) ?_
    (fun i u => (congrArg (fun u => α.state (a' i, u)) (Bool.false_xor u)).trans (hst i u))
    (S.isAdmissible hb S.allows_data hy h))
  intro k s hs
  have hk := hren k s hs
  have he : reshapeStrands (b e) S.a S.c S.data S.data S.strands k s = S.strands k s := by
    by_cases hm : (S.strands k s).proj.1 ∈ (b e).strip S.a S.c
    · obtain ⟨j, hj, he, -⟩ := S.isGraphOn.coords_reshape S.isProper (G' := S.data) hs hm
      show reshape (b e) S.a S.c S.data S.data (S.strands k s) = _
      rw [he, ← hj]
      exact (b e).point_coords ((b e).strip_subset_range _ _ hm)
    · exact reshape_of_notMem hm
  exact hk.trans ((congrFun (congrFun (S.strands_tangle S.allows_data) _) _).trans he).symm

variable (hS : IsSliceInvariant b v)
include hS

/-- **Gated levels**: two admissible levels inside a gated interval give one value. -/
theorem levelValue_eq_of_isGatedOn {e : ι} {α : StatedTangle F} {a c : ℝ} {N : ℕ}
    {gate : Fin N → Set ℂ} (hg : IsGatedOn (b e) a c gate α.strands) {y y' : ℝ} (hyy : y < y')
    (hy : a < y) (hy' : y' < c) (h : IsAdmissible b (update (fun _ => 0) e y) α.strands)
    (h' : IsAdmissible b (update (fun _ => 0) e y') α.strands) :
    levelValue hb v (update (fun _ => 0) e y) α = levelValue hb v (update (fun _ => 0) e y') α := by
  obtain ⟨a₁, ha₁, ha₁y⟩ := exists_between hy
  obtain ⟨a₂, ha₂, ha₂y⟩ := exists_between ha₁y
  obtain ⟨c₁, hc₁y, hc₁⟩ := exists_between hy'
  obtain ⟨c₂, hc₂y, hc₂⟩ := exists_between hc₁y
  obtain ⟨N', G, o, ho, hG, hgraph, hmem⟩ :=
    hg.exists_graph α.isTangle_strands ha₁ (ha₁y.trans (hyy.trans hc₁y)) hc₁
  have hW : ∀ j, ContDiff ℝ ∞ fun x => residual 1 (deriv (G.place j) x) (G.vector j x) :=
      fun j => by
    simp only [residual, div_one]
    exact (hG.contDiff_vector j).snd.sub ((hG.contDiff_vector j).fst.smul
      (contDiff_infty_iff_deriv.1 (hG.contDiff_place j)).2)
  choose L hL hexp using fun j => exists_contDiff_log (hW j) (ha₁y.trans (hyy.trans hc₁y)).le
    fun x hx => hG.residual_ne j x hx
  have hother : ∀ i ≠ e, IsAdmissibleAt (b i) 0 α.strands := fun i hi => by
    simpa [update_of_ne hi] using h i
  let T : GatedSite b e N' :=
    { numLoops := α.numLoops
      numArcs := α.numArcs
      strands := α.strands
      isTangle := α.isTangle_strands
      state := α.state
      a := a₁
      a' := a₂
      c' := c₂
      c := c₁
      lt_lower := ha₂
      lt_upper := hc₂
      data := G
      isProper := hG
      isGraphOn := hgraph
      others := hother
      gate := gate ∘ o
      convex_gate := fun j => hg.convex_gate _
      disjoint_gate := fun i j hij => hg.disjoint_gate (ho.ne hij)
      gate_height := fun j => hg.height_mem _
      place_mem := fun j x hx => hmem j x ⟨ha₂.le.trans hx.1, hx.2.trans hc₂.le⟩
      lift := L
      contDiff_lift := hL
      exp_lift := hexp }
  have hadm : ∀ z, z ∈ Icc a₁ c₁ → IsAdmissible b (update (fun _ => 0) e z) α.strands →
      G.IsAdmissibleLevel z := fun z hz hzadm =>
    hgraph.isAdmissibleLevel hG α.isTangle_strands hz (by simpa using hzadm e)
  have hyI : y ∈ Icc a₁ c₁ := ⟨ha₁y.le, (hyy.trans hc₁y).le⟩
  have hy'I : y' ∈ Icc a₁ c₁ := ⟨(ha₁y.trans hyy).le, hc₁y.le⟩
  have hsame : ∃ (a : Fin T.numLoops ≃ Fin α.numLoops) (a' : Fin T.numArcs ≃ Fin α.numArcs),
      IsRenumbering a a' (fun _ => false) T.strands α.strands ∧
        ∀ i u, α.state (a' i, u) = T.state (i, u) :=
    ⟨Equiv.refl _, Equiv.refl _, IsRenumbering.of_eqOn fun _ _ _ => rfl, fun _ _ => rfl⟩
  exact ((T.value_data hP hyI (hadm y hyI h) hsame).symm.trans
    (T.value_eq_of_gates hP hS hyy ha₂y hc₂y (hadm y hyI h) (hadm y' hy'I h'))).trans
      (T.value_data hP hy'I (hadm y' hy'I h') hsame)

end Canon.Skein
