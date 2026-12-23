import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.GraphSlice

/-!
# Data given by places and angles

Data whose vectors are the vertical one turned by real angles are framed transversally whatever the
places. Data may be patched by others on an interval of levels where the two agree near the ends.
-/

noncomputable section

open Set Filter Bundle Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

namespace GraphData

variable {N : ℕ}

/-- The upright vector turned by the angle `θ`. -/
def turnedUp (θ : ℝ) : ℝ × ℂ := (0, Complex.exp ((θ : ℂ) * Complex.I) * Complex.I)

/-- The data with places `P` and vectors turned by the angles `θ`. -/
def ofAngle (P : Fin N → ℝ → ℂ) (θ : Fin N → ℝ → ℝ) : GraphData N :=
  ⟨P, fun j x => turnedUp (θ j x)⟩

/-- The part across a strand of a turned upright vector is not zero. -/
lemma residual_turnedUp (p : ℂ) (θ : ℝ) : residual 1 p (turnedUp θ) ≠ 0 := by
  simp [residual, turnedUp, Complex.exp_ne_zero]

/-- Whole turns leave the upright vector. -/
lemma turnedUp_two_pi (k : ℤ) : turnedUp (2 * Real.pi * k) = (0, Complex.I) := by
  have : ((2 * Real.pi * k : ℝ) : ℂ) * Complex.I = (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [turnedUp, this, Complex.exp_int_mul_two_pi_mul_I, one_mul]

/-- No turn leaves the upright vector. -/
lemma turnedUp_zero : turnedUp 0 = (0, Complex.I) := by simp [turnedUp]

/-- The turned vector depends smoothly on the angle. -/
lemma contDiff_turnedUp : ContDiff ℝ ∞ turnedUp :=
  contDiff_const.prodMk ((Complex.contDiff_exp.comp
    (Complex.ofRealCLM.contDiff.mul contDiff_const)).mul contDiff_const)

/-- The data agree outside an interval, also in a larger one. -/
lemma AgreeOutside.mono {G H : GraphData N} {a c a' c' : ℝ} (h : G.AgreeOutside H a c)
    (ha : a' ≤ a) (hc : c ≤ c') : G.AgreeOutside H a' c' :=
  fun j x hx => h j x fun hm => hx ⟨ha.trans hm.1, hm.2.trans hc⟩

open scoped Classical in
/-- The data `K` on the levels in `Icc u v` and `H` elsewhere. -/
def patch (H K : GraphData N) (u v : ℝ) : GraphData N :=
  ⟨fun j x => if x ∈ Icc u v then K.place j x else H.place j x,
    fun j x => if x ∈ Icc u v then K.vector j x else H.vector j x⟩

/-- On the interval the patched data are the patch. -/
lemma patch_of_mem (H K : GraphData N) {u v x : ℝ} (hx : x ∈ Icc u v) (j : Fin N) :
    (H.patch K u v).place j x = K.place j x ∧ (H.patch K u v).vector j x = K.vector j x :=
  ⟨if_pos hx, if_pos hx⟩

/-- Off the interval the patched data are the old ones. -/
lemma patch_of_notMem (H K : GraphData N) {u v x : ℝ} (hx : x ∉ Icc u v) (j : Fin N) :
    (H.patch K u v).place j x = H.place j x ∧ (H.patch K u v).vector j x = H.vector j x :=
  ⟨if_neg hx, if_neg hx⟩

/-- A function patched on an interval by one that agrees with it near the ends is smooth. -/
lemma contDiff_patch {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : ℝ → E}
    {u v u' v' : ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hu : u < u') (hv : v' < v)
    (h : ∀ x ∈ Icc u v, x ∉ Icc u' v' → g x = f x) [∀ x, Decidable (x ∈ Icc u v)] :
    ContDiff ℝ ∞ fun x => if x ∈ Icc u v then g x else f x := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  by_cases hx : x ∈ Ioo u v
  · exact hg.contDiffAt.congr_of_eventuallyEq ((isOpen_Ioo.eventually_mem hx).mono
      fun z hz => if_pos (Ioo_subset_Icc_self hz))
  · refine hf.contDiffAt.congr_of_eventuallyEq ?_
    have : x ∈ (Icc u' v')ᶜ := fun hm => hx ⟨hu.trans_le hm.1, hm.2.trans_lt hv⟩
    filter_upwards [isClosed_Icc.isOpen_compl.eventually_mem this] with z hz
    split_ifs with h'
    · exact h z h' hz
    · rfl

/-- A family patched on an interval by one that agrees with it near the ends is jointly smooth. -/
lemma contDiff_patch_family {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    {g : ℝ × ℝ → E} {u v u' v' : ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hu : u < u')
    (hv : v' < v) (h : ∀ l x, x ∈ Icc u v → x ∉ Icc u' v' → g (l, x) = f x)
    [∀ x, Decidable (x ∈ Icc u v)] :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => if q.2 ∈ Icc u v then g q else f q.2 := by
  refine contDiff_iff_contDiffAt.2 fun ⟨l, x⟩ => ?_
  by_cases hx : x ∈ Ioo u v
  · exact hg.contDiffAt.congr_of_eventuallyEq ((continuous_snd.tendsto (l, x)).eventually
      (isOpen_Ioo.eventually_mem hx) |>.mono fun q hq => if_pos (Ioo_subset_Icc_self hq))
  · refine (hf.comp contDiff_snd).contDiffAt.congr_of_eventuallyEq ?_
    have : x ∈ (Icc u' v')ᶜ := fun hm => hx ⟨hu.trans_le hm.1, hm.2.trans_lt hv⟩
    filter_upwards [(continuous_snd.tendsto (l, x)).eventually
      (isClosed_Icc.isOpen_compl.eventually_mem this)] with q hq
    split_ifs with h'
    · exact h q.1 q.2 h' hq
    · rfl

end GraphData

namespace GraphSite

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {ι : Type*} {b : ι → LevelBand F} {e : ι} {N : ℕ}
  {S : GraphSite b e N}

/-- Allowed data patched by turned upright data near which they agree are allowed. -/
theorem Allows.patch_ofAngle {H : GraphData N} (hH : S.Allows H) {P : Fin N → ℝ → ℂ}
    {θ : Fin N → ℝ → ℝ} {u v u' v' : ℝ} (hu : u < u') (hv : v' < v) (ha : S.a' ≤ u)
    (hc : v ≤ S.c') (hP : ∀ j, ContDiff ℝ ∞ (P j)) (hθ : ∀ j, ContDiff ℝ ∞ (θ j))
    (heq : ∀ j, ∀ x ∈ Icc u v, x ∉ Icc u' v' →
      (GraphData.ofAngle P θ).coordsAt j x = H.coordsAt j x)
    (hinj : ∀ x ∈ Icc u v, Injective fun j => P j x)
    (him : ∀ x ∈ Icc u v, ∀ j, (P j x).im ∈ Ioo (0 : ℝ) 1) :
    S.Allows (H.patch (GraphData.ofAngle P θ) u v) := by
  refine ⟨⟨fun j => ?_, fun j => ?_, fun x hx => ?_, fun j x hx => ?_, fun j x hx => ?_⟩,
    fun j x hx => ?_⟩
  · exact GraphData.contDiff_patch (hH.proper.contDiff_place j) (hP j) hu hv
      fun x hx hx' => congrArg (fun q => q.1.2) (heq j x hx hx')
  · exact GraphData.contDiff_patch (hH.proper.contDiff_vector j)
      (GraphData.contDiff_turnedUp.comp (hθ j)) hu hv
      fun x hx hx' => congrArg Prod.snd (heq j x hx hx')
  · by_cases h : x ∈ Icc u v
    · simpa [GraphData.patch_of_mem _ _ h, GraphData.ofAngle] using hinj x h
    · simpa [GraphData.patch_of_notMem _ _ h] using hH.proper.injective x hx
  · by_cases h : x ∈ Icc u v
    · simpa [GraphData.patch_of_mem _ _ h, GraphData.ofAngle] using him x h j
    · simpa [GraphData.patch_of_notMem _ _ h] using hH.proper.height_mem j x hx
  · by_cases h : x ∈ Icc u v
    · rw [(GraphData.patch_of_mem _ _ h j).2]
      exact GraphData.residual_turnedUp _ _
    · have hd : deriv ((H.patch (GraphData.ofAngle P θ) u v).place j) x =
          deriv (H.place j) x := Filter.EventuallyEq.deriv_eq <|
        (isClosed_Icc.isOpen_compl.eventually_mem h).mono fun z hz =>
          (GraphData.patch_of_notMem _ _ hz j).1
      rw [hd, (GraphData.patch_of_notMem _ _ h j).2]
      exact hH.proper.residual_ne j x hx
  · have h : x ∉ Icc u v := fun h => hx ⟨ha.trans h.1, h.2.trans hc⟩
    simpa [GraphData.coordsAt, GraphData.patch_of_notMem _ _ h] using hH.agree j x hx

variable [Finite ι] [DecidableEq ι] {V : Type*}
  (hb : Pairwise (Disjoint on fun e => (b e).range)) {v : StatedTangle F → V}
  (hP : IsStepInvariant b v)
include hb hP

/-- Two patches of turned upright data have one value at a level where the linear homotopy of
their places and angles keeps the heights different and the angles whole turns. -/
theorem value_patch_eq {y : ℝ} {H : GraphData N} {P P' : Fin N → ℝ → ℂ}
    {θ θ' : Fin N → ℝ → ℝ} {u v₁ u' v' : ℝ} (hH : S.Allows H) (hu : u < u') (hv : v' < v₁)
    (ha : S.a' ≤ u) (hc : v₁ ≤ S.c') (hy : y ∈ Icc u v₁)
    (hP₁ : ∀ j, ContDiff ℝ ∞ (P j)) (hθ₁ : ∀ j, ContDiff ℝ ∞ (θ j))
    (hP₂ : ∀ j, ContDiff ℝ ∞ (P' j)) (hθ₂ : ∀ j, ContDiff ℝ ∞ (θ' j))
    (heq : ∀ j, ∀ x ∈ Icc u v₁, x ∉ Icc u' v' → ((x, P j x), GraphData.turnedUp (θ j x)) =
      H.coordsAt j x ∧ P' j x = P j x ∧ θ' j x = θ j x)
    (hinj : ∀ l ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc u v₁,
      Injective fun j => (1 - l) • P j x + l • P' j x)
    (him : ∀ x ∈ Icc u v₁, ∀ j, (P j x).im ∈ Ioo (0 : ℝ) 1 ∧ (P' j x).im ∈ Ioo (0 : ℝ) 1)
    (hheights : ∀ l ∈ Icc (0 : ℝ) 1, Injective fun j => ((1 - l) • P j y + l • P' j y).im)
    (hangle : ∀ j, θ' j y = θ j y ∧ ∃ k : ℤ, θ j y = 2 * Real.pi * k) :
    S.value hb v y (H.patch (GraphData.ofAngle P θ) u v₁) =
      S.value hb v y (H.patch (GraphData.ofAngle P' θ') u v₁) := by
  classical
  set Pl : Fin N → ℝ × ℝ → ℂ := fun j q => (1 - q.1) • P j q.2 + q.1 • P' j q.2
  set θl : Fin N → ℝ × ℝ → ℝ := fun j q => (1 - q.1) * θ j q.2 + q.1 * θ' j q.2
  set K : ℝ → GraphData N := fun l =>
    H.patch (GraphData.ofAngle (fun j x => Pl j (l, x)) fun j x => θl j (l, x)) u v₁
  have heql : ∀ l j, ∀ x ∈ Icc u v₁, x ∉ Icc u' v' →
      (GraphData.ofAngle (fun j x => Pl j (l, x)) fun j x => θl j (l, x)).coordsAt j x =
        H.coordsAt j x := fun l j x hx hx' => by
    obtain ⟨h₁, h₂, h₃⟩ := heq j x hx hx'
    simp only [Pl, θl, GraphData.ofAngle, GraphData.coordsAt, h₂, h₃] at h₁ ⊢
    rw [← add_smul, ← add_mul]
    simpa using h₁
  have hPl : ∀ j, ContDiff ℝ ∞ (Pl j) := fun j =>
    ((contDiff_const.sub contDiff_fst).smul ((hP₁ j).comp contDiff_snd)).add
      (contDiff_fst.smul ((hP₂ j).comp contDiff_snd))
  have hθl : ∀ j, ContDiff ℝ ∞ (θl j) := fun j =>
    ((contDiff_const.sub contDiff_fst).mul ((hθ₁ j).comp contDiff_snd)).add
      (contDiff_fst.mul ((hθ₂ j).comp contDiff_snd))
  have hallow : ∀ l ∈ Icc (0 : ℝ) 1, S.Allows (K l) := fun l hl =>
    hH.patch_ofAngle hu hv ha hc
      (fun j => (hPl j).comp (contDiff_const.prodMk contDiff_id))
      (fun j => (hθl j).comp (contDiff_const.prodMk contDiff_id)) (heql l) (hinj l hl)
      fun x hx j => by
        have := (convex_Ioo (0 : ℝ) 1) (him x hx j).1 (him x hx j).2
          (by linarith [hl.2] : 0 ≤ 1 - l) hl.1 (by ring)
        simpa [Pl] using this
  have h0 : K 0 = H.patch (GraphData.ofAngle P θ) u v₁ := by simp [K, Pl, θl]
  have h1 : K 1 = H.patch (GraphData.ofAngle P' θ') u v₁ := by simp [K, Pl, θl]
  rw [← h0, ← h1]
  refine S.value_eq_of_family hb hP
    ⟨by linarith [S.lt_lower, hy.1], by linarith [S.lt_upper, hy.2]⟩ (fun j => ?_) (fun j => ?_)
    (fun l hl => (hallow l hl).proper) (fun l => ?_) (fun l hl => ⟨fun j => ?_, ?_⟩)
  · exact GraphData.contDiff_patch_family (hH.proper.contDiff_place j) (hPl j) hu hv
      fun l x hx hx' => congrArg (fun q => q.1.2) (heql l j x hx hx')
  · exact GraphData.contDiff_patch_family (hH.proper.contDiff_vector j)
      (GraphData.contDiff_turnedUp.comp (hθl j)) hu hv
      fun l x hx hx' => congrArg Prod.snd (heql l j x hx hx')
  · intro j x hx
    have h : x ∉ Icc u v₁ := fun h => hx ⟨ha.trans h.1, h.2.trans hc⟩
    simpa [K, GraphData.coordsAt, GraphData.patch_of_notMem _ _ h] using hH.agree j x hx
  · obtain ⟨h₁, k, hk⟩ := hangle j
    rw [(GraphData.patch_of_mem _ _ hy j).2]
    show (GraphData.turnedUp _).1 = 0 ∧ _
    simp only [θl, GraphData.ofAngle, h₁, hk]
    rw [← add_mul, show (1 - l + l : ℝ) = 1 by ring, one_mul, GraphData.turnedUp_two_pi]
    simp
  · intro i j e
    refine hheights l hl ?_
    simpa [K, GraphData.patch_of_mem _ _ hy, GraphData.ofAngle, Pl] using e

end GraphSite

end Canon.Skein
