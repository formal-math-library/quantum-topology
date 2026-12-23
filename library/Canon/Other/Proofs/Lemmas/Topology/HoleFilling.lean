import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Loops in a holed disc whose holes can be filled

A map of a round disc with round holes, sending the circle of each hole into the image of a
normed space under an embedding, extends over the disc: each hole is coned from the origin of
that space. So the images of loops of the holed disc are null-homotopic.

## Main results

* `Canon.HoleFilling.exists_filling`
* `Canon.HoleFilling.homotopic_refl`
-/

noncomputable section

open Set Metric Filter Topology

namespace Canon.HoleFilling

variable {V W X ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [TopologicalSpace X] [Finite ι] [ProperSpace V]
  {q : ι → V} {R : ℝ} {g : V → X} {f : ι → C(W, X)}

/-- The cone in a normed space over a map of a sphere. -/
def cone (q : V) (R : ℝ) (w : V → W) (z : V) : W :=
  (‖z - q‖ / R) • w (q + (R / ‖z - q‖) • (z - q))

/-- The cone over a continuous map of a sphere is continuous. -/
theorem continuous_cone {q : V} (hR : 0 < R) {w : V → W} (hw : ContinuousOn w (sphere q R)) :
    Continuous (cone q R w) := by
  obtain ⟨M, hM⟩ := (isCompact_sphere q R).exists_bound_of_continuousOn hw
  have hmem : ∀ z, z ≠ q → q + (R / ‖z - q‖) • (z - q) ∈ sphere q R := fun z hz => by
    have h : 0 < ‖z - q‖ := norm_pos_iff.2 (sub_ne_zero.2 hz)
    simp [norm_smul, abs_of_pos hR, h.ne']
  refine continuous_iff_continuousAt.2 fun z => ?_
  rcases eq_or_ne z q with rfl | hz
  · have hzero : cone z R w z = 0 := by simp [cone]
    rw [ContinuousAt, hzero]
    refine squeeze_zero_norm (fun y => ?_) (a := fun y => ‖y - z‖ / R * max M 0) ?_
    · rcases eq_or_ne y z with rfl | hy
      · simp [cone]
      · rw [cone, norm_smul, Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left ((hM _ (hmem y hy)).trans (le_max_left _ _)) (by positivity)
    · have h : Continuous fun y : V => ‖y - z‖ / R * max M 0 := by fun_prop
      simpa using h.tendsto z
  · have hne : {y : V | y ≠ q} ∈ 𝓝 z := isOpen_ne.mem_nhds hz
    refine ContinuousAt.smul (by fun_prop) ?_
    refine ContinuousWithinAt.continuousAt (s := {y : V | y ≠ q}) ?_ hne
    refine (hw _ (hmem z hz)).comp (g := w) (f := fun y => q + (R / ‖y - q‖) • (y - q)) ?_
      fun y hy => hmem y hy
    refine (continuousAt_const.add (ContinuousAt.smul (continuousAt_const.div (by fun_prop) ?_)
      (by fun_prop))).continuousWithinAt
    simpa [sub_eq_zero] using hz

/-- A map of the holed disc extends over the disc. -/
theorem exists_filling (hR : 0 < R) {c : V} {S : ℝ}
    (hd : Pairwise fun i j => Disjoint (closedBall (q i) R) (closedBall (q j) R))
    (hg : ContinuousOn g (closedBall c S \ ⋃ i, ball (q i) R))
    (hsub : ∀ i, closedBall (q i) R ⊆ closedBall c S) (hf : ∀ i, IsEmbedding (f i))
    (hcirc : ∀ i, g '' sphere (q i) R ⊆ range (f i)) :
    ∃ G : V → X, ContinuousOn G (closedBall c S) ∧
      EqOn G g (closedBall c S \ ⋃ i, ball (q i) R) := by
  classical
  have hex : ∀ i, ∀ z : sphere (q i) R, ∃ w, f i w = g z := fun i z =>
    hcirc i (mem_image_of_mem g z.2)
  choose w hw using hex
  let w' : ι → V → W := fun i z => if h : z ∈ sphere (q i) R then w i ⟨z, h⟩ else 0
  have hwc : ∀ i, ContinuousOn (w' i) (sphere (q i) R) := fun i => by
    rw [continuousOn_iff_continuous_domRestrict, (hf i).continuous_iff]
    have heq : f i ∘ (sphere (q i) R).domRestrict (w' i) = (sphere (q i) R).domRestrict g := by
      funext z
      show f i (w' i z.1) = g z.1
      simp only [w', dif_pos z.2]
      exact hw i z
    rw [heq]
    refine continuousOn_iff_continuous_domRestrict.1 (hg.mono fun z hz => ⟨hsub i
      (sphere_subset_closedBall hz), fun hu => ?_⟩)
    obtain ⟨j, hj⟩ := mem_iUnion.1 hu
    rcases eq_or_ne j i with rfl | hji
    · exact (ne_of_lt (mem_ball.1 hj)) (mem_sphere.1 hz)
    · exact disjoint_left.1 (hd hji) (ball_subset_closedBall hj) (sphere_subset_closedBall hz)
  let K : Option ι → Set V
    | none => closedBall c S \ ⋃ i, ball (q i) R
    | some i => closedBall (q i) R
  let G : V → X := fun z =>
    if h : ∃ i, z ∈ closedBall (q i) R then f h.choose (cone (q h.choose) R (w' h.choose) z)
    else g z
  have hGball : ∀ i, ∀ z ∈ closedBall (q i) R, G z = f i (cone (q i) R (w' i) z) := by
    intro i z hz
    have h : ∃ i, z ∈ closedBall (q i) R := ⟨i, hz⟩
    obtain rfl : h.choose = i := by
      by_contra hne
      exact disjoint_left.1 (hd hne) h.choose_spec hz
    simp only [G, dif_pos h]
  have hGout : EqOn G g (K none) := by
    intro z hz
    by_cases h : ∃ i, z ∈ closedBall (q i) R
    · obtain ⟨i, hi⟩ := h
      have hs : z ∈ sphere (q i) R := by
        rw [← ball_union_sphere] at hi
        exact hi.resolve_left fun hb => hz.2 (mem_iUnion.2 ⟨i, hb⟩)
      rw [hGball i z (sphere_subset_closedBall hs)]
      have hn : ‖z - q i‖ = R := mem_sphere_iff_norm.1 hs
      have hc : cone (q i) R (w' i) z = w i ⟨z, hs⟩ := by
        simp [cone, hn, hR.ne', w', hs]
      rw [hc]
      exact hw i ⟨z, hs⟩
    · simp only [G, dif_neg h]
  refine ⟨G, ?_, hGout⟩
  have hK : ∀ o, IsClosed (K o) := by
    rintro (_ | i)
    · exact isClosed_closedBall.sdiff (isOpen_iUnion fun i => isOpen_ball)
    · exact isClosed_closedBall
  refine ((locallyFinite_of_finite K).continuousOn_iUnion hK ?_).mono ?_
  · rintro (_ | i)
    · exact hg.congr hGout
    · exact ((f i).continuous.comp (continuous_cone hR (hwc i))).continuousOn.congr (hGball i)
  · intro z hz
    by_cases h : z ∈ ⋃ i, ball (q i) R
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact mem_iUnion.2 ⟨some i, ball_subset_closedBall hi⟩
    · exact mem_iUnion.2 ⟨none, hz, h⟩

/-- The images of loops of a holed disc whose holes can be filled are null-homotopic. -/
theorem homotopic_refl (hR : 0 < R) {c : V} {S : ℝ}
    (hd : Pairwise fun i j => Disjoint (closedBall (q i) R) (closedBall (q j) R))
    (hg : ContinuousOn g (closedBall c S \ ⋃ i, ball (q i) R))
    (hsub : ∀ i, closedBall (q i) R ⊆ closedBall c S) (hf : ∀ i, IsEmbedding (f i))
    (hcirc : ∀ i, g '' sphere (q i) R ⊆ range (f i))
    {x : X} {ℓ : Path x x} {l : C(unitInterval, V)} (hl0 : l 0 = l 1)
    (hl : ∀ t, l t ∈ closedBall c S \ ⋃ i, ball (q i) R ∧ g (l t) = ℓ t) :
    ℓ.Homotopic (Path.refl x) := by
  obtain ⟨G, hG, hGg⟩ := exists_filling hR hd hg hsub hf hcirc
  let a : closedBall c S := ⟨l 0, (hl 0).1.1⟩
  have : ContractibleSpace (closedBall c S) :=
    (convex_closedBall c S).contractibleSpace ⟨_, (hl 0).1.1⟩
  let L : Path a a :=
    { toFun := fun t => ⟨l t, (hl t).1.1⟩
      source' := rfl
      target' := Subtype.ext hl0.symm }
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic L (Path.refl a)
  have hx : G (a : V) = x := (hGg (hl 0).1).trans ((hl 0).2.trans ℓ.source)
  exact ⟨{ toFun := fun w => G (H w : V)
           continuous_toFun := hG.comp_continuous (continuous_subtype_val.comp H.continuous)
             fun w => (H w).2
           map_zero_left := fun t => by
             rw [H.apply_zero]
             exact (hGg (hl t).1).trans (hl t).2
           map_one_left := fun t => by
             rw [H.apply_one]
             exact hx
           prop' := fun s t ht => by
             show G (H (s, t) : V) = ℓ t
             rcases ht with rfl | rfl
             · rw [H.source, ℓ.source]
               exact hx
             · rw [H.target, ℓ.target]
               exact hx }⟩

end Canon.HoleFilling
