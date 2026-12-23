import Canon.Other.Proofs.Lemmas.Manifold.Cylinder
import Canon.Other.Proofs.Lemmas.Manifold.HalfLine
import Mathlib.Analysis.Convex.Segment
import Mathlib.Topology.Homotopy.Basic

/-!
# Pushing a collar along its lines

A map that moves the points of a collar along its lines, and only below some height, is homotopic
to the identity.
-/

noncomputable section

open Set Filter Topology
open scoped unitInterval

namespace Canon

open Canon.Manifold

/-- A map on an open subspace that agrees with a map of the whole space off a compact set extends
by it continuously. -/
theorem continuous_extend_of_eq_off_compact {A B C : Type*} [TopologicalSpace A]
    [TopologicalSpace B] [T2Space B] [TopologicalSpace C] {e : A → B} (he : IsOpenEmbedding e)
    {g : A → C} (hg : Continuous g) {F : B → C} (hF : Continuous F) {K : Set A}
    (hK : IsCompact K) (h : ∀ a ∉ K, g a = F (e a)) : Continuous (Function.extend e g F) := by
  refine continuous_iff_continuousAt.2 fun b ↦ ?_
  by_cases hb : b ∈ range e
  · obtain ⟨a, rfl⟩ := hb
    rw [← he.continuousAt_iff]
    exact hg.continuousAt.congr (Eventually.of_forall fun a ↦
      (he.injective.extend_apply g F a).symm)
  · refine hF.continuousAt.congr ?_
    have hm : (e '' K)ᶜ ∈ 𝓝 b := (hK.image he.continuous).isClosed.isOpen_compl.mem_nhds
      fun ⟨a, _, ha⟩ ↦ hb ⟨a, ha⟩
    filter_upwards [hm] with b' hb'
    by_cases h' : ∃ a, e a = b'
    · obtain ⟨a, rfl⟩ := h'
      rw [he.injective.extend_apply, h a fun ha ↦ hb' ⟨a, ha, rfl⟩]
    · rw [Function.extend_apply' _ _ _ h']

/-- A map that slides the lines of a collar along themselves by a map fixing the heights from `a`
on, and fixes all else, is homotopic to the identity. -/
theorem homotopic_id_of_collarPush {A W : Type} [TopologicalSpace A] [CompactSpace A]
    [TopologicalSpace W] [T2Space W] {e : A × EuclideanHalfSpace 1 → W} (he : IsOpenEmbedding e)
    {f : ℝ → ℝ} (hf : Continuous f) {a : ℝ} (hfa : ∀ s, a ≤ s → f s = s) (g : C(W, W))
    (hg : ∀ x r, g (e (x, r)) = e (x, halfLineMk (f (halfLineCoord r))))
    (hout : ∀ w ∉ range e, g w = w) : g.Homotopic (ContinuousMap.id W) := by
  let h : I × A × EuclideanHalfSpace 1 → W := fun q ↦ e (q.2.1, halfLineMk
    ((1 - (q.1 : ℝ)) * f (halfLineCoord q.2.2) + (q.1 : ℝ) * halfLineCoord q.2.2))
  have hh : Continuous h := he.continuous.comp ((continuous_fst.comp continuous_snd).prodMk
    (continuous_halfLineMk.comp (((continuous_const.sub (continuous_subtype_val.comp
      continuous_fst)).mul (hf.comp (continuous_halfLineCoord.comp
      (continuous_snd.comp continuous_snd)))).add ((continuous_subtype_val.comp continuous_fst).mul
        (continuous_halfLineCoord.comp (continuous_snd.comp continuous_snd))))))
  have hK : IsCompact ((univ : Set I) ×ˢ ((univ : Set A) ×ˢ (halfLineMk '' Icc 0 a))) :=
    isCompact_univ.prod (isCompact_univ.prod (isCompact_Icc.image continuous_halfLineMk))
  have hE : IsOpenEmbedding (Prod.map (id : I → I) e) := IsOpenEmbedding.id.prodMap he
  have hH : Continuous (Function.extend (Prod.map (id : I → I) e) h Prod.snd) := by
    refine continuous_extend_of_eq_off_compact hE hh continuous_snd hK ?_
    rintro ⟨t, x, r⟩ hq
    have hr : a ≤ halfLineCoord r := by
      by_contra! hlt
      exact hq ⟨trivial, trivial, halfLineCoord r, ⟨halfLineCoord_nonneg _, hlt.le⟩,
        halfLineMk_coord _⟩
    show e (x, halfLineMk ((1 - (t : ℝ)) * f (halfLineCoord r) + (t : ℝ) * halfLineCoord r)) =
      e (x, r)
    rw [hfa _ hr, show (1 - (t : ℝ)) * halfLineCoord r + (t : ℝ) * halfLineCoord r =
      halfLineCoord r by ring, halfLineMk_coord]
  refine ⟨{ toFun := Function.extend (Prod.map (id : I → I) e) h Prod.snd
            continuous_toFun := hH
            map_zero_left := fun w ↦ ?_
            map_one_left := fun w ↦ ?_ }⟩ <;>
    by_cases hw : w ∈ range e
  · obtain ⟨⟨x, r⟩, rfl⟩ := hw
    exact (hE.injective.extend_apply h Prod.snd ((0 : I), x, r)).trans
      ((by simp [h] : h ((0 : I), x, r) = e (x, halfLineMk (f (halfLineCoord r)))).trans
        (hg x r).symm)
  · exact (Function.extend_apply' _ _ _ fun ⟨q, hq⟩ ↦ hw ⟨q.2, congrArg Prod.snd hq⟩).trans
      (hout w hw).symm
  · obtain ⟨⟨x, r⟩, rfl⟩ := hw
    exact (hE.injective.extend_apply h Prod.snd ((1 : I), x, r)).trans
      (by simp [h, halfLineMk_coord])
  · exact Function.extend_apply' _ _ _ fun ⟨q, hq⟩ ↦ hw ⟨q.2, congrArg Prod.snd hq⟩

end Canon

end
