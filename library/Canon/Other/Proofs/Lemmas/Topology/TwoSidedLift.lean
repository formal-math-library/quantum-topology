import Canon.Other.Proofs.Lemmas.Topology.UniversalCover
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.TietzeExtension

/-!
# Two-sided sets in simply connected coverings

Let `C` be a compact set with an open product neighbourhood in a space `X`, and `p : E → X` a
covering with simply connected total space. Every wall, that is every component of `p ⁻¹' C`,
has a side function on `E`, a lift of a map to the circle, so it separates `E` into two sides.
Hence a closed chain of pieces has two consecutive junctions on one wall. If every wall is an
absolute retract then paths in one half of `X` that are homotopic in `X` are homotopic in that
half.

## Main results

* `Canon.TwoSidedLift.exists_sideFun`
* `Canon.TwoSidedLift.exists_return`
* `Canon.TwoSidedLift.homotopic_of_homotopic`
* `Canon.TwoSidedLift.exists_wallChart`: the walls over an incompressible annulus are strips.
-/

noncomputable section

open Set Filter Topology
open scoped unitInterval

namespace Canon.TwoSidedLift

universe v

variable {X : Type*} {E : Type v} {C : Set X} {c : C × Ioo (-1 : ℝ) 1 → X} {p : E → X}

/-- In a periodic sequence of junctions between pieces, where each wall changes side exactly at
its own junctions and sees all junctions on another wall on one side, two consecutive junctions
lie on one wall. -/
theorem exists_return_of_flips {ι : Type*} {n : ℕ} (hn : 0 < n) (w : ℕ → ι)
    (side : ι → ℕ → Prop) (hw : ∀ i, w (i + n) = w i)
    (hflip : ∀ S i, ((side S i ↔ side S (i + 1)) ↔ w (i + 1) ≠ S))
    (hsame : ∀ S i j, w i = w j → w i ≠ S → (side S i ↔ side S j)) :
    ∃ i, w i = w (i + 1) := by
  classical
  have hex : ∃ d, 0 < d ∧ ∃ i, w i = w (i + d) := ⟨n, hn, 0, (hw 0).symm⟩
  obtain ⟨hd, i, hi⟩ := Nat.find_spec hex
  set d := Nat.find hex
  rcases (Nat.succ_le_of_lt hd).eq_or_lt with h1 | h1
  · exact ⟨i, by rw [hi, ← h1]⟩
  · exfalso
    have hne : w i ≠ w (i + 1) := fun h => Nat.find_min hex h1 ⟨one_pos, i, h⟩
    have hconst : ∀ m, 1 ≤ m → m ≤ d →
        (side (w (i + 1)) (i + 1) ↔ side (w (i + 1)) (i + m)) := by
      intro m hm1 hmd
      induction m, hm1 using Nat.le_induction with
      | base => rfl
      | succ m hm1 ih =>
        refine (ih (by omega)).trans ((hflip _ (i + m)).2 fun h => ?_)
        rcases Nat.lt_or_ge (m + 1) d with hlt | hge
        · exact Nat.find_min hex (m := m) (by omega) ⟨by omega, i + 1,
            by rw [show i + 1 + m = i + m + 1 by ring]; exact h.symm⟩
        · exact hne (by rw [hi, show i + d = i + m + 1 by omega]; exact h)
    have h0 : ¬ (side (w (i + 1)) i ↔ side (w (i + 1)) (i + 1)) := fun h =>
      (hflip _ i).1 h rfl
    exact h0 ((hsame _ i (i + d) hi hne).trans (hconst d (by omega) le_rfl).symm)

/-- The height of a point in a product neighbourhood, and `1` off it. -/
def height (c : C × Ioo (-1 : ℝ) 1 → X) (z : X) : ℝ :=
  open scoped Classical in
  if h : z ∈ range c then ((h.choose).2 : ℝ) else 1

/-- The height of `c q` is the second coordinate of `q`. -/
theorem height_apply (hc : Function.Injective c) (q : C × Ioo (-1 : ℝ) 1) :
    height c (c q) = q.2 := by
  rw [height, dif_pos (mem_range_self q)]
  congr
  exact hc (mem_range_self q).choose_spec

/-- The middle level lies in the product neighbourhood. -/
theorem subset_range (hc0 : ∀ x : C, c (x, ⟨0, by simp⟩) = x) : C ⊆ range c :=
  fun x hx => ⟨_, hc0 ⟨x, hx⟩⟩

variable [TopologicalSpace X] [TopologicalSpace E]

/-- The height is continuous on the product neighbourhood. -/
theorem continuousAt_height (hc : IsOpenEmbedding c) {z : X} (hz : z ∈ range c) :
    ContinuousAt (height c) z := by
  obtain ⟨q, rfl⟩ := hz
  rw [hc.continuousAt_iff.symm]
  exact (continuous_subtype_val.comp continuous_snd).continuousAt.congr
    (Eventually.of_forall fun q' => (height_apply hc.injective q').symm)

/-- A point of the neighbourhood is in the middle level exactly at height `0`. -/
theorem height_eq_zero_iff (hc : IsOpenEmbedding c) (hc0 : ∀ x : C, c (x, ⟨0, by simp⟩) = x)
    {z : X} (hz : z ∈ range c) : height c z = 0 ↔ z ∈ C := by
  obtain ⟨q, rfl⟩ := hz
  rw [height_apply hc.injective]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [show q = (q.1, ⟨0, by simp⟩) from Prod.ext rfl (Subtype.ext h), hc0]
    exact q.1.2
  · have := congrArg (fun q' : C × Ioo (-1 : ℝ) 1 => (q'.2 : ℝ))
      (hc.injective (hc0 ⟨c q, h⟩))
    simpa using this.symm

/-- The components of a closed set are closed. -/
theorem isClosed_connectedComponentIn_of_isClosed {F : Set E} (hF : IsClosed F) (x : E) :
    IsClosed (connectedComponentIn F x) := by
  by_cases hx : x ∈ F
  · rw [connectedComponentIn_eq_image hx]
    exact hF.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent
  · rw [connectedComponentIn_eq_empty hx]
    exact isClosed_empty

/-- A continuous function without zeros on a preconnected set has one sign there. -/
theorem pos_iff_of_isPreconnected {f : E → ℝ} (hf : Continuous f) {P : Set E}
    (hP : IsPreconnected P) (h0 : ∀ z ∈ P, f z ≠ 0) {a b : E} (ha : a ∈ P) (hb : b ∈ P) :
    0 < f a ↔ 0 < f b := by
  have key : ∀ a ∈ P, ∀ b ∈ P, 0 < f a → 0 < f b := by
    intro a ha b hb h
    by_contra hn
    obtain ⟨z, hz, hz'⟩ := hP.intermediate_value hb ha hf.continuousOn
      ⟨not_lt.1 hn, h.le⟩
    exact h0 z hz hz'
  exact ⟨key a ha b hb, key b hb a ha⟩

variable [T2Space X] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
  (hC : IsCompact C) (hc : IsOpenEmbedding c) (hc0 : ∀ x : C, c (x, ⟨0, by simp⟩) = x)
  (hp : IsCoveringMap p)

include hC hc hc0 hp in
/-- Every wall has a side function: it vanishes exactly on the wall and near the wall has the
sign of the height. -/
theorem exists_sideFun {x : E} (hx : p x ∈ C) :
    ∃ f : C(E, ℝ), (∀ y, f y = 0 ↔ y ∈ connectedComponentIn (p ⁻¹' C) x) ∧
      ∀ y ∈ connectedComponentIn (p ⁻¹' C) x,
        ∀ᶠ z in 𝓝 y, SignType.sign (f z) = SignType.sign (height c (p z)) := by
  classical
  let φ : X → ℝ := fun z => Real.pi * max (-1) (min 1 (2 * height c z))
  set N := range c
  have hNo : IsOpen N := hc.isOpen_range
  set K := c '' (univ ×ˢ ((↑) ⁻¹' Icc (-(1 / 2) : ℝ) (1 / 2) : Set (Ioo (-1 : ℝ) 1)))
  have hK : IsClosed K := by
    have : CompactSpace C := isCompact_iff_compactSpace.1 hC
    refine ((isCompact_univ.prod ?_).image hc.continuous).isClosed
    rw [IsInducing.subtypeVal.isCompact_iff, Subtype.image_preimage_coe,
      inter_eq_right.2 (fun (t : ℝ) ht => show t ∈ Ioo (-1 : ℝ) 1 from
        ⟨by linarith [ht.1], by linarith [ht.2]⟩)]
    exact isCompact_Icc
  have hφK : ∀ z ∈ N, z ∉ K → Circle.exp (φ z + Real.pi) = 1 := by
    rintro _ ⟨q, rfl⟩ hq
    have hq2 : ¬ ((q.2 : ℝ) ∈ Icc (-(1 / 2) : ℝ) (1 / 2)) := fun h =>
      hq ⟨q, ⟨mem_univ _, h⟩, rfl⟩
    simp only [φ, height_apply hc.injective]
    rw [mem_Icc, not_and_or, not_le, not_le] at hq2
    rcases hq2 with h | h
    · rw [min_eq_right (by linarith), max_eq_left (by linarith)]
      simp
    · rw [min_eq_left (by linarith), max_eq_right (by linarith), mul_one, ← two_mul]
      exact Circle.exp_two_pi
  have hKN : K ⊆ N := image_subset_range _ _
  have hφc : ∀ z ∈ N, ContinuousAt φ z := fun z hz =>
    continuousAt_const.mul (continuousAt_const.max (continuousAt_const.min
      (continuousAt_const.mul (continuousAt_height hc hz))))
  have hCN : p x ∈ N := subset_range hc0 hx
  set W := connectedComponentIn (p ⁻¹' N) x
  have hWo : IsOpen W := (hNo.preimage hp.continuous).connectedComponentIn
  let θ : E → Circle := fun z => if z ∈ W then Circle.exp (φ (p z) + Real.pi) else 1
  have hθ : Continuous θ := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    by_cases hzW : z ∈ W
    · refine (Circle.exp.continuous.continuousAt.comp
        (f := fun y => φ (p y) + Real.pi)
        (((hφc (p z) (connectedComponentIn_subset _ _ hzW :)).comp hp.continuous.continuousAt).add
          continuousAt_const)).congr ?_
      filter_upwards [hWo.mem_nhds hzW] with z' hz'
      simp [θ, hz']
    · refine (continuousAt_const (y := (1 : Circle))).congr ?_
      by_cases hzN : p z ∈ N
      · have hne : connectedComponentIn (p ⁻¹' N) z ∈ 𝓝 z :=
          (hNo.preimage hp.continuous).connectedComponentIn.mem_nhds
            (mem_connectedComponentIn hzN)
        filter_upwards [hne] with z' hz'
        have : z' ∉ W := fun h => hzW (by
          rw [show W = connectedComponentIn (p ⁻¹' N) z from
            (connectedComponentIn_eq h).trans (connectedComponentIn_eq hz').symm]
          exact mem_connectedComponentIn hzN)
        simp [θ, this]
      · filter_upwards [(hK.preimage hp.continuous).isOpen_compl.mem_nhds
          (fun h => hzN (hKN h))] with z' hz'
        simp only [θ]
        split_ifs with h
        · exact (hφK _ (connectedComponentIn_subset _ _ h :) hz').symm
        · rfl
  have hxW : x ∈ W := mem_connectedComponentIn hCN
  have hφx : φ (p x) = 0 := by simp [φ, (height_eq_zero_iff hc hc0 hCN).2 hx]
  obtain ⟨H, ⟨hH0, hH⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (⟨θ, hθ⟩ : C(E, Circle)) x Real.pi (by simp [θ, hxW, hφx])
  have hHθ : ∀ z, Circle.exp (H z) = θ z := fun z => congrFun hH z
  have hwall : connectedComponentIn (p ⁻¹' C) x ⊆ W :=
    connectedComponentIn_mono x (preimage_mono (subset_range hc0))
  -- on the wall the lift is constant
  have hH2 : ∀ z ∈ connectedComponentIn (p ⁻¹' C) x, H z = Real.pi := by
    intro z hz
    refine (isPreconnected_connectedComponentIn (F := p ⁻¹' C) (x := x)).constant_of_mapsTo
      (T := Circle.exp ⁻¹' {Circle.exp Real.pi})
      ((isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.1 Circle.isCoveringMap_exp.isLocalHomeomorph
        |>.mono (subset_univ _)).isDiscrete_of_image
        (((subsingleton_singleton (a := Circle.exp Real.pi)).anti
          (image_preimage_subset _ _)).isDiscrete))
      H.continuous.continuousOn (fun y hy => ?_) hz (mem_connectedComponentIn hx) |>.trans hH0
    have hy' : p y ∈ C := connectedComponentIn_subset (p ⁻¹' C) x hy
    simp [hHθ, θ, hwall hy, φ, (height_eq_zero_iff hc hc0 (subset_range hc0 hy')).2 hy']
  -- a point of `W` over `C` lies on the wall
  have hWC : ∀ y ∈ W, p y ∈ C → y ∈ connectedComponentIn (p ⁻¹' C) x := by
    intro y hy hyC
    obtain ⟨γ, hγ⟩ : JoinedIn (p ⁻¹' N) x y :=
      ((hWo.isConnected_iff_isPathConnected.1
        (isConnected_connectedComponentIn_iff.2 hCN)).joinedIn x hxW y hy).mono
        (connectedComponentIn_subset _ _)
    let q : I → C × Ioo (-1 : ℝ) 1 := fun t => (hγ t : p (γ t) ∈ N).choose
    have hq : ∀ t, c (q t) = p (γ t) := fun t => (hγ t : p (γ t) ∈ N).choose_spec
    have hqc : Continuous q := hc.isInducing.continuous_iff.2 (by
      simpa [Function.comp_def, hq] using hp.continuous.comp γ.continuous)
    let G : C(I × I, X) :=
      ⟨fun z => c ((q z.2).1, ⟨(1 - (z.1 : ℝ)) * (q z.2).2, by
          obtain ⟨h1, h2⟩ := (q z.2).2.2
          obtain ⟨t1, t2⟩ := z.1.2
          constructor <;> nlinarith⟩), hc.continuous.comp (by fun_prop)⟩
    have hG0 : ∀ t, G (0, t) = p (γ t) := fun t => by
      show c _ = _
      rw [← hq t]
      congr 1
      exact Prod.ext rfl (Subtype.ext (by simp))
    let L := hp.liftHomotopy G γ hG0
    have hL : ∀ z, p (L z) = G z := congrFun (hp.liftHomotopy_lifts G γ hG0)
    have hend : ∀ (t : I) (e : E), p e ∈ C → γ t = e → L (1, t) = e := by
      intro t e he hte
      have hu : ((q t).2 : ℝ) = 0 := by
        have h0 : height c (p (γ t)) = 0 :=
          (height_eq_zero_iff hc hc0 (hγ t)).2 (hte ▸ he)
        rwa [← hq t, height_apply hc.injective] at h0
      have hconst : ∀ s, G (s, t) = p e := fun s => by
        show c _ = _
        rw [← hte, ← hq t]
        congr 1
        exact Prod.ext rfl (Subtype.ext (by simp [hu]))
      have := hp.const_of_comp (g := fun s => L (s, t)) (L.continuous.comp (by fun_prop))
        (fun s s' => by simp [hL, hconst]) 1 0
      exact this.trans ((hp.liftHomotopy_zero G γ hG0 t).trans hte)
    refine (isPreconnected_range (L.continuous.comp (Continuous.prodMk_right 1))
      ).subset_connectedComponentIn ⟨0, hend 0 x hx γ.source⟩ ?_ ⟨1, hend 1 y hyC γ.target⟩
    rintro _ ⟨t, rfl⟩
    show p (L (1, t)) ∈ C
    rw [hL]
    show c _ ∈ C
    have : ((q t).1, (⟨0, by simp⟩ : Ioo (-1 : ℝ) 1)) =
        ((q t).1, ⟨(1 - ((1 : I) : ℝ)) * (q t).2, by simp⟩) :=
      Prod.ext rfl (Subtype.ext (by simp))
    rw [← this, hc0]
    exact (q t).1.2
  refine ⟨⟨fun z => H z - Real.pi, H.continuous.sub continuous_const⟩, fun y => ?_,
    fun y hy => ?_⟩
  · refine ⟨fun hy => ?_, fun hy => by simp [hH2 y hy]⟩
    have hθy : θ y = Circle.exp Real.pi := by
      rw [← hHθ, sub_eq_zero.1 (show H y - Real.pi = 0 from hy)]
    have hW : y ∈ W := by
      by_contra h
      simp only [θ, h, if_false] at hθy
      have := Complex.exp_pi_mul_I
      rw [← Circle.coe_exp, ← hθy] at this
      norm_num at this
    refine hWC y hW ?_
    simp only [θ, hW, if_true] at hθy
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hθy
    have hb : |φ (p y)| ≤ Real.pi := by
      rw [abs_mul, abs_of_pos Real.pi_pos]
      refine mul_le_of_le_one_right Real.pi_pos.le (abs_le.2 ⟨le_max_left _ _, ?_⟩)
      exact max_le (by norm_num) (min_le_left _ _)
    have hm0 : m = 0 := by
      have h2 : |(m : ℝ)| < 1 := by
        by_contra h
        have : Real.pi * 2 ≤ |(m : ℝ) * (2 * Real.pi)| := by
          rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
          nlinarith [Real.pi_pos, not_lt.1 h]
        rw [show (m : ℝ) * (2 * Real.pi) = φ (p y) by linarith] at this
        linarith [Real.pi_pos]
      exact_mod_cast Int.abs_lt_one_iff.1 (by exact_mod_cast h2)
    have hφy : φ (p y) = 0 := by simp [hm0] at hm; linarith
    rw [← height_eq_zero_iff hc hc0 (connectedComponentIn_subset _ _ hW :)]
    simp only [φ, mul_eq_zero, Real.pi_ne_zero, false_or] at hφy
    rcases le_total (min 1 (2 * height c (p y))) (-1) with h | h
    · rw [max_eq_left h] at hφy; norm_num at hφy
    · rw [max_eq_right h] at hφy
      rcases le_total 1 (2 * height c (p y)) with h' | h'
      · rw [min_eq_left h'] at hφy; norm_num at hφy
      · rw [min_eq_right h'] at hφy; linarith
  · have hyC : p y ∈ C := connectedComponentIn_subset (p ⁻¹' C) x hy
    have hyN := subset_range hc0 hyC
    have hφy : φ (p y) = 0 := by simp [φ, (height_eq_zero_iff hc hc0 hyN).2 hyC]
    have hlim : Tendsto (fun z => H z - Real.pi - φ (p z)) (𝓝 y) (𝓝 0) := by
      have : ContinuousAt (fun z => H z - Real.pi - φ (p z)) y :=
        ((H.continuous.continuousAt (x := y)).sub continuousAt_const).sub
          (ContinuousAt.comp (g := φ) (hφc _ hyN) hp.continuous.continuousAt)
      simpa [ContinuousAt, hH2 y hy, hφy] using this
    filter_upwards [hlim.eventually (Metric.ball_mem_nhds 0 Real.two_pi_pos),
      hWo.mem_nhds (hwall hy)] with z hz hzW
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1
      (show Circle.exp (H z) = Circle.exp (φ (p z) + Real.pi) by simp [hHθ, θ, hzW])
    have hm0 : m = 0 := by
      have h2 : |(m : ℝ)| < 1 := by
        have hz' : |(m : ℝ) * (2 * Real.pi)| < 2 * Real.pi := by
          rw [show (m : ℝ) * (2 * Real.pi) = H z - Real.pi - φ (p z) by linarith]
          simpa [Real.dist_eq] using hz
        rw [abs_mul, abs_of_pos Real.two_pi_pos] at hz'
        by_contra h
        nlinarith [Real.pi_pos, not_lt.1 h]
      exact_mod_cast Int.abs_lt_one_iff.1 (by exact_mod_cast h2)
    show SignType.sign (H z - Real.pi) = _
    rw [show H z - Real.pi = φ (p z) by simp [hm0] at hm; linarith]
    rcases lt_trichotomy (height c (p z)) 0 with h | h | h
    · rw [sign_neg h, sign_neg]
      exact mul_neg_of_pos_of_neg Real.pi_pos (max_lt (by norm_num)
        ((min_le_right _ _).trans_lt (by linarith)))
    · simp [φ, h]
    · rw [sign_pos h, sign_pos]
      exact mul_pos Real.pi_pos (lt_max_of_lt_right (lt_min one_pos (by linarith)))

variable (c p) in
/-- The side functions: for each wall a function as in `exists_sideFun`. -/
def IsSide (x : E) (f : C(E, ℝ)) : Prop :=
  (∀ y, f y = 0 ↔ y ∈ connectedComponentIn (p ⁻¹' C) x) ∧
    ∀ y ∈ connectedComponentIn (p ⁻¹' C) x,
      ∀ᶠ z in 𝓝 y, SignType.sign (f z) = SignType.sign (height c (p z))

omit [T2Space X] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] in
include hc hc0 hp in
/-- A preconnected set on one side of the collar that meets a wall is on that side of it. -/
theorem IsSide.nonneg {x : E} {f : C(E, ℝ)} (hf : IsSide c p x f) {ε : ℝ} {P : Set E}
    (hP : IsPreconnected P) (hs : ∀ z ∈ P, p z ∈ range c → 0 ≤ ε * height c (p z)) {y : E}
    (hyP : y ∈ P) (hy : y ∈ connectedComponentIn (p ⁻¹' C) x) {z : E} (hz : z ∈ P) :
    0 ≤ ε * f z := by
  have hcl : IsClosed {z | 0 ≤ ε * f z} := isClosed_le continuous_const (by fun_prop)
  by_contra hzn
  let O := interior ({z | 0 ≤ ε * f z} ∪ Pᶜ)
  have hin : ∀ w ∈ P, 0 ≤ ε * f w → w ∈ O := by
    intro w hw hwf
    rw [mem_interior_iff_mem_nhds]
    rcases eq_or_ne (f w) 0 with h0 | h0
    · have hwN : p w ∈ range c :=
        subset_range hc0 (connectedComponentIn_subset (p ⁻¹' C) x ((hf.1 w).1 h0))
      filter_upwards [hf.2 w ((hf.1 w).1 h0),
        hp.continuous.continuousAt.preimage_mem_nhds (hc.isOpen_range.mem_nhds hwN)]
        with v hv hvN
      by_cases hvP : v ∈ P
      · left
        have hh := hs v hvP hvN
        rcases lt_trichotomy (f v) 0 with hneg | heq | hpos
        · rw [sign_neg hneg] at hv
          have := sign_eq_neg_one_iff.1 hv.symm
          exact mul_nonneg_of_nonpos_of_nonpos (by nlinarith) hneg.le
        · simp [heq]
        · rw [sign_pos hpos] at hv
          have := sign_eq_one_iff.1 hv.symm
          exact mul_nonneg (by nlinarith) hpos.le
      · exact Or.inr hvP
    · rcases hwf.eq_or_lt with he | hlt
      · have hs0 : ε = 0 := by
          rcases mul_eq_zero.1 he.symm with h | h
          · exact h
          · exact absurd h h0
        exact univ_mem' fun v => Or.inl (by simp [hs0])
      · exact mem_of_superset ((isOpen_lt continuous_const (by fun_prop :
          Continuous fun v => ε * f v)).mem_nhds hlt) fun v hv => Or.inl
            (le_of_lt (show 0 < ε * f v from hv) :)
  obtain ⟨w, hwP, hwO, hwn⟩ := hP O {z | 0 ≤ ε * f z}ᶜ isOpen_interior hcl.isOpen_compl
    (fun w hw => (em _).imp (hin w hw) id) ⟨y, hyP, hin y hyP (by simp [(hf.1 y).2 hy])⟩
    ⟨z, hz, hzn⟩
  exact (interior_subset hwO).elim hwn (fun h => h hwP)

include hC hc hc0 hp in
/-- In a closed chain of preconnected pieces lying alternately on the two sides of the collar,
with junctions over `C`, two consecutive junctions are on one wall. -/
theorem exists_return {n : ℕ} (hn : 0 < n) (x : ℕ → E) (P : ℕ → Set E) (ε : ℕ → ℝ)
    (hper : ∀ i, x (i + n) = x i) (hx : ∀ i, p (x i) ∈ C) (hxP : ∀ i, x i ∈ P i)
    (hxP' : ∀ i, x (i + 1) ∈ P i) (hP : ∀ i, IsPreconnected (P i))
    (hs1 : ∀ i, ε i = 1 ∨ ε i = -1) (halt : ∀ i, ε (i + 1) = -ε i)
    (hside : ∀ i, ∀ z ∈ P i, p z ∈ range c → 0 ≤ ε i * height c (p z)) :
    ∃ i, x (i + 1) ∈ connectedComponentIn (p ⁻¹' C) (x i) := by
  classical
  let w : ℕ → Set E := fun i => connectedComponentIn (p ⁻¹' C) (x i)
  have hf : ∀ S : Set E, ∃ f : C(E, ℝ), ∀ y, p y ∈ C → S = connectedComponentIn (p ⁻¹' C) y →
      IsSide c p y f := by
    intro S
    by_cases h : ∃ y, p y ∈ C ∧ S = connectedComponentIn (p ⁻¹' C) y
    · obtain ⟨y, hy, rfl⟩ := h
      obtain ⟨f, h1, h2⟩ := exists_sideFun hC hc hc0 hp hy
      exact ⟨f, fun y' _ he => ⟨fun z => he ▸ h1 z, he ▸ h2⟩⟩
    · exact ⟨0, fun y hy he => absurd ⟨y, hy, he⟩ h⟩
  choose f hf using hf
  let side : Set E → ℕ → Prop := fun S i =>
    if (P i ∩ S).Nonempty then ε i = 1 else 0 < f S (x i)
  -- the side of a piece is read off at each of its junctions off the wall
  have key : ∀ S, (∃ y, p y ∈ C ∧ S = connectedComponentIn (p ⁻¹' C) y) → ∀ i z, z ∈ P i →
      z ∉ S → (side S i ↔ 0 < f S z) := by
    rintro _ ⟨y, hy, rfl⟩ i z hz hzS
    have hs := hf _ y hy rfl
    by_cases hm : (P i ∩ connectedComponentIn (p ⁻¹' C) y).Nonempty
    · simp only [side, hm, if_true]
      obtain ⟨v, hv, hvS⟩ := hm
      have hnn := hs.nonneg hc hc0 hp (hP i) (hside i) hv hvS hz
      have hne : f _ z ≠ 0 := fun h => hzS ((hs.1 z).1 h)
      rcases hs1 i with h | h <;> simp only [h] at hnn ⊢
      · exact iff_of_true trivial (lt_of_le_of_ne (by linarith) hne.symm)
      · exact iff_of_false (by norm_num) (by linarith)
    · simp only [side, hm, if_false]
      exact pos_iff_of_isPreconnected (map_continuous _) (hP i)
        (fun v hv h => hm ⟨v, hv, (hs.1 v).1 h⟩) (hxP i) hz
  let Wall := {S : Set E // ∃ y, p y ∈ C ∧ S = connectedComponentIn (p ⁻¹' C) y}
  obtain ⟨i, hi⟩ := exists_return_of_flips (ι := Wall) hn
    (fun i => ⟨w i, x i, hx i, rfl⟩) (fun S i => side S.1 i)
    (fun i => Subtype.ext (by simp only [w, hper]))
    (fun S i => by
      have hS : (⟨w (i + 1), x (i + 1), hx (i + 1), rfl⟩ : Wall) = S ↔
          x (i + 1) ∈ S.1 := by
        rw [Subtype.ext_iff]
        obtain ⟨_, y, hy, rfl⟩ := S
        exact ⟨fun h => h ▸ mem_connectedComponentIn (hx (i + 1)),
          fun h => (connectedComponentIn_eq h).symm⟩
      rw [ne_eq, hS]
      by_cases h : x (i + 1) ∈ S.1
      · simp only [h, not_true, iff_false, side,
          if_pos (show (P i ∩ S.1).Nonempty from ⟨_, hxP' i, h⟩),
          if_pos (show (P (i + 1) ∩ S.1).Nonempty from ⟨_, hxP (i + 1), h⟩), halt i]
        rcases hs1 i with h' | h' <;> norm_num [h']
      · simp only [h, not_false_eq_true, iff_true]
        rw [key _ S.2 i _ (hxP' i) h, key _ S.2 (i + 1) _ (hxP (i + 1)) h])
    (fun S i j hij hiS => by
      have hij' : w i = w j := congrArg Subtype.val hij
      obtain ⟨_, y, hy, rfl⟩ := S
      have hoff : ∀ z ∈ w i, z ∉ connectedComponentIn (p ⁻¹' C) y := fun z hz h =>
        hiS (Subtype.ext ((connectedComponentIn_eq hz).trans (connectedComponentIn_eq h).symm))
      have hi' : x i ∈ w i := mem_connectedComponentIn (hx i)
      have hj' : x j ∈ w i := hij'.symm ▸ mem_connectedComponentIn (hx j)
      rw [key _ ⟨y, hy, rfl⟩ i _ (hxP i) (hoff _ hi'), key _ ⟨y, hy, rfl⟩ j _ (hxP j) (hoff _ hj')]
      exact pos_iff_of_isPreconnected (map_continuous _)
        (isPreconnected_connectedComponentIn)
        (fun v hv h => hoff v hv (((hf _ y hy rfl).1 v).1 h)) hi' hj')
  exact ⟨i, by
    show x (i + 1) ∈ w i
    rw [show w i = w (i + 1) from congrArg Subtype.val hi]
    exact mem_connectedComponentIn (hx (i + 1))⟩

include hC hc hc0 hp in
/-- If the walls are absolute retracts then paths in the closed half `M₁` that are homotopic in
the whole space are homotopic in `M₁`. -/
theorem homotopic_of_homotopic [T2Space E] {Y : Type*} [TopologicalSpace Y]
    [TietzeExtension.{v} Y] {M₁ : Set X} (hM : IsClosed M₁) (hfr : frontier M₁ ⊆ C)
    (hside : ∀ z ∈ range c, z ∈ M₁ ↔ height c z ≤ 0)
    (hwall : ∀ x, p x ∈ C → ∃ (g : C(connectedComponentIn (p ⁻¹' C) x, Y))
      (h : C(Y, E)), (∀ y, h y ∈ connectedComponentIn (p ⁻¹' C) x) ∧ ∀ z, h (g z) = z)
    (hsurj : Function.Surjective p) {a b : M₁} (γ δ : Path a b)
    (h : (γ.map continuous_subtype_val).Homotopic (δ.map continuous_subtype_val)) :
    γ.Homotopic δ := by
  classical
  obtain ⟨e₀, he₀⟩ := hsurj a
  -- lift the homotopy
  obtain ⟨F⟩ := h
  let H : C(I × I, X) := F.toHomotopy.toContinuousMap
  obtain ⟨Γ, hΓ, hΓ0⟩ := hp.exists_path_lifts
    ((⟨Subtype.val, continuous_subtype_val⟩ : C(M₁, X)).comp γ.toContinuousMap) e₀
    (by simp [he₀])
  have hH0 : ∀ t, H (0, t) = p (Γ t) := fun t =>
    (F.apply_zero t).trans (congrFun hΓ t).symm
  let G := hp.liftHomotopy H Γ hH0
  have hG : ∀ z, p (G z) = H z := congrFun (hp.liftHomotopy_lifts H Γ hH0)
  have hG0 : ∀ t, G (0, t) = Γ t := hp.liftHomotopy_zero H Γ hH0
  set P := connectedComponentIn (p ⁻¹' M₁) e₀
  have hPsub : P ⊆ p ⁻¹' M₁ := connectedComponentIn_subset _ _
  have he₀P : e₀ ∈ P :=
    mem_connectedComponentIn (show p e₀ ∈ M₁ by rw [he₀]; exact a.2)
  have hPcl : IsClosed P := isClosed_connectedComponentIn_of_isClosed (hM.preimage hp.continuous) _
  have hCM : C ⊆ M₁ := fun z hz =>
    (hside z (subset_range hc0 hz)).2 ((height_eq_zero_iff hc hc0 (subset_range hc0 hz)).2 hz).le
  have hPc : ∀ {z}, z ∈ P → ∀ {S : Set E}, IsPreconnected S → z ∈ S → S ⊆ p ⁻¹' M₁ → S ⊆ P :=
    fun {z} hz {S} hS hzS hSM => by
      rw [show P = connectedComponentIn (p ⁻¹' M₁) z from connectedComponentIn_eq hz]
      exact hS.subset_connectedComponentIn hzS hSM
  have hwallP : ∀ x ∈ P, p x ∈ C → connectedComponentIn (p ⁻¹' C) x ⊆ P := fun x hx hxC =>
    hPc hx isPreconnected_connectedComponentIn (mem_connectedComponentIn hxC)
      ((connectedComponentIn_subset _ _).trans (preimage_mono hCM))
  have hf : ∀ x, p x ∈ C → ∃ f : C(E, ℝ), IsSide c p x f := fun x hx =>
    exists_sideFun hC hc hc0 hp hx
  choose! f hf using hf
  -- off the walls `P` is open
  have hint : ∀ z ∈ P, p z ∉ C → P ∈ 𝓝 z := by
    intro z hz hzC
    have hzM : p z ∈ interior M₁ := by
      by_contra hn
      exact hzC (hfr ⟨subset_closure (hPsub hz), hn⟩)
    refine mem_of_superset ((isOpen_interior.preimage hp.continuous).connectedComponentIn.mem_nhds
      (mem_connectedComponentIn (show z ∈ p ⁻¹' interior M₁ from hzM))) ?_
    exact hPc hz isPreconnected_connectedComponentIn (mem_connectedComponentIn hzM)
      ((connectedComponentIn_subset _ _).trans (preimage_mono interior_subset))
  -- near a wall `P` is the nonpositive side
  have hnear : ∀ z ∈ P, p z ∈ C → ∀ᶠ y in 𝓝 z, f z y ≤ 0 → y ∈ P := by
    intro z hz hzC
    obtain ⟨φ, hzφ, hφ⟩ := hp.isLocalHomeomorph z
    have hzS : z ∈ connectedComponentIn (p ⁻¹' C) z := mem_connectedComponentIn hzC
    obtain ⟨O, hO, hOo, hzO⟩ := eventually_nhds_iff.1 ((hf z hzC).2 z hzS)
    let q₀ : C × Ioo (-1 : ℝ) 1 := (⟨p z, hzC⟩, ⟨0, by simp⟩)
    have hq₀ : c q₀ = p z := hc0 _
    have hpz : p z = φ z := congrFun hφ z
    have hVimg : IsOpen (φ '' (φ.source ∩ O)) :=
      φ.isOpen_image_of_subset_source (φ.open_source.inter hOo) inter_subset_left
    obtain ⟨U, hU, T, hT, hUT⟩ : ∃ U ∈ 𝓝 q₀.1, ∃ T ∈ 𝓝 q₀.2,
        U ×ˢ T ⊆ c ⁻¹' (φ '' (φ.source ∩ O)) := mem_nhds_prod_iff.1
      (hc.continuous.continuousAt.preimage_mem_nhds (by
        rw [hq₀]; exact hVimg.mem_nhds ⟨z, ⟨hzφ, hzO⟩, hpz.symm⟩))
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hT
    have hmem : p ⁻¹' (c '' (U ×ˢ Metric.ball q₀.2 δ)) ∈ 𝓝 z :=
      hp.continuous.continuousAt.preimage_mem_nhds (by
        rw [← hq₀]
        exact hc.isOpenMap.image_mem_nhds (prod_mem_nhds hU (Metric.ball_mem_nhds _ hδ)))
    filter_upwards [hmem, φ.open_source.mem_nhds hzφ, hOo.mem_nhds hzO]
      with y hy hyφ hyO hfy
    obtain ⟨q, ⟨hqU, hqδ⟩, hqy⟩ := hy
    have hqle : (q.2 : ℝ) ≤ 0 := by
      have hs := hO y hyO
      rw [← hqy, height_apply hc.injective] at hs
      rcases hfy.eq_or_lt with h0 | h0
      · rw [show f z y = 0 from h0, sign_zero] at hs
        exact (sign_eq_zero_iff.1 hs.symm).le
      · rw [sign_neg h0] at hs
        exact (sign_eq_neg_one_iff.1 hs.symm).le
    let r : I → C × Ioo (-1 : ℝ) 1 := fun t => (q.1, ⟨(t : ℝ) * q.2, by
      obtain ⟨h1, h2⟩ := q.2.2
      obtain ⟨t1, t2⟩ := t.2
      constructor <;> nlinarith⟩)
    have hrδ : ∀ t, r t ∈ U ×ˢ Metric.ball q₀.2 δ := fun t => ⟨hqU, by
      simp only [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, q₀, r] at hqδ ⊢
      rw [sub_zero] at hqδ ⊢
      rw [abs_mul, abs_of_nonneg t.2.1]
      nlinarith [abs_nonneg (q.2 : ℝ), t.2.2]⟩
    have hrT : ∀ t, c (r t) ∈ φ '' (φ.source ∩ O) := fun t =>
      hUT ⟨(hrδ t).1, hball (hrδ t).2⟩
    have hrt : ∀ t, c (r t) ∈ φ.target := fun t => by
      obtain ⟨v, hv, hve⟩ := hrT t
      exact hve ▸ φ.map_source hv.1
    let L : I → E := fun t => φ.symm (c (r t))
    have hLc : Continuous L :=
      φ.continuousOn_symm.comp_continuous (hc.continuous.comp (by fun_prop)) hrt
    have hpL : ∀ t, p (L t) = c (r t) := fun t =>
      (congrFun hφ _).trans (φ.right_inv (hrt t))
    have hL1 : L 1 = y := by
      have : r 1 = q := Prod.ext rfl (Subtype.ext (by simp [r]))
      simp only [L, this, hqy, congrFun hφ y]
      exact φ.left_inv hyφ
    have hr0 : r 0 = (q.1, ⟨0, by simp⟩) := Prod.ext rfl (Subtype.ext (by simp [r]))
    have hL0C : p (L 0) ∈ C := by rw [hpL, hr0, hc0]; exact q.1.2
    have hL0 : L 0 ∈ connectedComponentIn (p ⁻¹' C) z := by
      refine ((hf z hzC).1 _).1 ?_
      have hLO : L 0 ∈ O := by
        obtain ⟨v, hv, hve⟩ := hrT 0
        simp only [L, ← hve, φ.left_inv hv.1]
        exact hv.2
      have hs := hO _ hLO
      rw [hpL, height_apply hc.injective, hr0, sign_zero] at hs
      exact sign_eq_zero_iff.1 hs
    refine hPc (hwallP z hz hzC hL0) (isPreconnected_range hLc) ⟨0, rfl⟩ ?_ ⟨1, hL1⟩
    rintro _ ⟨t, rfl⟩
    show p (L t) ∈ M₁
    rw [hpL, hside _ (mem_range_self _), height_apply hc.injective]
    exact mul_nonpos_of_nonneg_of_nonpos t.2.1 hqle
  have hPside : ∀ x ∈ P, p x ∈ C → ∀ y ∈ P, f x y ≤ 0 := fun x hx hxC y hy => by
    have := (hf x hxC).nonneg hc hc0 hp (ε := -1) isPreconnected_connectedComponentIn
      (fun w hw hwN => by have := (hside _ hwN).1 (hPsub hw); linarith)
      hx (mem_connectedComponentIn hxC) hy
    linarith
  -- beyond `P` lies exactly one wall
  have hex : ∀ k, k ∉ P → ∃ x ∈ P, p x ∈ C ∧ 0 < f x k := by
    intro k hk
    let γk := PathConnectedSpace.somePath e₀ k
    obtain ⟨t₀, ht₀, hlast⟩ : ∃ t₀, γk t₀ ∈ P ∧ ∀ t, γk t ∈ P → t ≤ t₀ := by
      obtain ⟨t₀, ht₀, hmax⟩ := (hPcl.preimage γk.continuous).isCompact.exists_isMaxOn
        ⟨0, by simpa using he₀P⟩ continuousOn_id
      exact ⟨t₀, ht₀, fun t ht => hmax ht⟩
    have ht1 : t₀ < 1 := lt_of_le_of_ne le_top fun h => hk (by simpa [h] using ht₀)
    have hfreq : ∀ O ∈ 𝓝 (γk t₀), ∃ t, t₀ < t ∧ γk t ∈ O := by
      intro O hO
      have hpre := γk.continuous.continuousAt.preimage_mem_nhds hO
      have : (𝓝[>] t₀).NeBot := nhdsGT_neBot_of_exists_gt ⟨1, ht1⟩
      obtain ⟨t, ht⟩ := Filter.nonempty_of_mem
        (inter_mem (self_mem_nhdsWithin (s := Ioi t₀)) (mem_nhdsWithin_of_mem_nhds hpre))
      exact ⟨t, ht.1, ht.2⟩
    have hC0 : p (γk t₀) ∈ C := by
      by_contra hn
      obtain ⟨t, ht, htP⟩ := hfreq _ (hint _ ht₀ hn)
      exact ht.not_ge (hlast t htP)
    refine ⟨γk t₀, ht₀, hC0, ?_⟩
    obtain ⟨t, ht, htf⟩ := hfreq _ (hnear _ ht₀ hC0)
    have hpos : 0 < f (γk t₀) (γk t) :=
      not_le.1 fun h => ht.not_ge (hlast t (htf h))
    have := (pos_iff_of_isPreconnected (map_continuous (f (γk t₀)))
      ((isPreconnected_Ioi (a := t₀)).image _ γk.continuous.continuousOn) (by
        rintro _ ⟨s, hs, rfl⟩ h0
        exact (mem_Ioi.1 hs).not_ge
          (hlast s (hwallP _ ht₀ hC0 (((hf _ hC0).1 _).1 h0))))
      (mem_image_of_mem _ (mem_Ioi.2 ht)) (mem_image_of_mem _ (mem_Ioi.2 ht1))).1 hpos
    simpa using this
  have huniq : ∀ k x x', x ∈ P → p x ∈ C → 0 < f x k → x' ∈ P → p x' ∈ C → 0 < f x' k →
      connectedComponentIn (p ⁻¹' C) x = connectedComponentIn (p ⁻¹' C) x' := by
    intro k x x' hx hxC hxk hx' hxC' hxk'
    let γk := PathConnectedSpace.somePath k e₀
    obtain ⟨t₁, ht₁, hfirst⟩ : ∃ t₁, γk t₁ ∈ P ∧ ∀ t, γk t ∈ P → t₁ ≤ t := by
      obtain ⟨t₁, ht₁, hmin⟩ := (hPcl.preimage γk.continuous).isCompact.exists_isMinOn
        ⟨1, by simpa using he₀P⟩ continuousOn_id
      exact ⟨t₁, ht₁, fun t ht => hmin ht⟩
    have key : ∀ y, y ∈ P → p y ∈ C → 0 < f y k →
        γk t₁ ∈ connectedComponentIn (p ⁻¹' C) y := by
      intro y hy hyC hyk
      refine ((hf y hyC).1 _).1 (le_antisymm (hPside y hy hyC _ ht₁) ?_)
      by_contra hn
      obtain ⟨s, hs, hs0⟩ := (isPreconnected_Icc (a := (0 : I)) (b := t₁)).intermediate_value
        (right_mem_Icc.2 zero_le) (left_mem_Icc.2 zero_le)
        ((map_continuous (f y)).comp γk.continuous).continuousOn
        (show (0 : ℝ) ∈ Icc (f y (γk t₁)) (f y (γk 0)) from
          ⟨(not_le.1 hn).le, by simpa using hyk.le⟩)
      have hsP := hfirst s (hwallP y hy hyC (((hf y hyC).1 _).1 hs0))
      rw [le_antisymm hs.2 hsP] at hs0
      exact hn hs0.ge
    rw [connectedComponentIn_eq (key x hx hxC hxk),
      connectedComponentIn_eq (key x' hx' hxC' hxk')]
  -- the retraction of the compact image of the homotopy
  set K := range G
  have : CompactSpace K := isCompact_iff_compactSpace.1 (isCompact_range G.continuous)
  have hgS : ∀ S : Set E, ∃ g : C(K, E), ∀ x, p x ∈ C → S = connectedComponentIn (p ⁻¹' C) x →
      (∀ k, g k ∈ S) ∧ ∀ k : K, (k : E) ∈ S → g k = k := by
    intro S
    by_cases h : ∃ x, p x ∈ C ∧ S = connectedComponentIn (p ⁻¹' C) x
    · obtain ⟨x, hx, rfl⟩ := h
      obtain ⟨g, j, hj, hgj⟩ := hwall x hx
      have hScl : IsClosed (Subtype.val ⁻¹' connectedComponentIn (p ⁻¹' C) x : Set K) :=
        (isClosed_connectedComponentIn_of_isClosed (hC.isClosed.preimage hp.continuous) x).preimage
          continuous_subtype_val
      obtain ⟨u, hu⟩ := ContinuousMap.exists_restrict_eq hScl
        ⟨fun k => g ⟨k.1.1, k.2⟩, by fun_prop⟩
      refine ⟨j.comp u, fun x' _ _ => ⟨fun k => hj _, fun k hk => ?_⟩⟩
      show j (u k) = k
      rw [show u k = g ⟨k, hk⟩ from congrArg (fun u' => u' ⟨k, hk⟩) hu]
      exact hgj ⟨k, hk⟩
    · exact ⟨.const K e₀, fun x hx he => absurd ⟨x, hx, he⟩ h⟩
  choose g hg using hgS
  let R : K → E := fun k => if hk : (k : E) ∈ P then k else
    g (connectedComponentIn (p ⁻¹' C) (hex k hk).choose) k
  have hR : ∀ k : K, ∀ x ∈ P, p x ∈ C → 0 < f x k →
      R k = g (connectedComponentIn (p ⁻¹' C) x) k := by
    intro k x hx hxC hxk
    have hk : (k : E) ∉ P := fun h => hxk.not_ge (hPside x hx hxC _ h)
    obtain ⟨h1, h2, h3⟩ := (hex k hk).choose_spec
    simp only [R, dif_neg hk]
    rw [huniq k _ x h1 h2 h3 hx hxC hxk]
  have hRc : Continuous R := by
    refine continuous_iff_continuousAt.2 fun k => ?_
    by_cases hk : (k : E) ∈ P
    · by_cases hkC : p k ∈ C
      · have hkR : R k = k := by simp [R, hk]
        obtain ⟨hgS1, hgS2⟩ := hg _ k hkC rfl
        rw [ContinuousAt, hkR]
        refine tendsto_nhds.2 fun O hO hkO => ?_
        have h1 : ∀ᶠ y : K in 𝓝 k, (y : E) ∈ O :=
          continuous_subtype_val.continuousAt.preimage_mem_nhds (hO.mem_nhds hkO)
        have h2 : ∀ᶠ y : K in 𝓝 k, g (connectedComponentIn (p ⁻¹' C) k) y ∈ O :=
          (map_continuous _).continuousAt.preimage_mem_nhds
            (hO.mem_nhds (by rw [hgS2 k (mem_connectedComponentIn hkC)]; exact hkO))
        filter_upwards [continuous_subtype_val.continuousAt.eventually (hnear _ hk hkC), h1, h2]
          with y hy hy1 hy2
        rcases le_or_gt (f k y) 0 with hle | hlt
        · simpa [R, hy hle] using hy1
        · simpa [mem_preimage, hR y _ hk hkC hlt] using hy2
      · refine (continuous_subtype_val.continuousAt (x := k)).congr ?_
        filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds (hint _ hk hkC)]
          with y hy
        simp only [R, dif_pos (show (y : E) ∈ P from hy)]
    · obtain ⟨x, hx, hxC, hxk⟩ := hex k hk
      refine (map_continuous (g (connectedComponentIn (p ⁻¹' C) x))).continuousAt.congr ?_
      filter_upwards [((map_continuous (f x)).comp continuous_subtype_val).continuousAt.eventually
        (eventually_gt_nhds hxk)] with y hy
      exact (hR y x hx hxC hy).symm
  have hRM : ∀ k, p (R k) ∈ M₁ := by
    intro k
    by_cases hk : (k : E) ∈ P
    · simpa [R, hk] using hPsub hk
    · obtain ⟨x, hx, hxC, hxk⟩ := hex k hk
      rw [hR k x hx hxC hxk]
      exact hPsub (hwallP x hx hxC ((hg _ x hxC rfl).1 k))
  have hΓP : ∀ t, Γ t ∈ P := fun t => by
    refine (isPreconnected_range Γ.continuous).subset_connectedComponentIn ⟨0, hΓ0⟩ ?_ ⟨t, rfl⟩
    rintro _ ⟨s, rfl⟩
    show p (Γ s) ∈ M₁
    rw [show p (Γ s) = (γ s : X) from congrFun hΓ s]
    exact (γ s).2
  have hside0 : ∀ (s : I) (t : I), t ∈ ({0, 1} : Set I) → G (s, t) = Γ t := by
    intro s t ht
    refine (hp.const_of_comp (g := fun s => G (s, t)) (G.continuous.comp (by fun_prop))
      (fun s s' => ?_) s 0).trans (hG0 t)
    rw [hG, hG]
    exact (F.prop' s t ht).trans (F.prop' s' t ht).symm
  have htopP : ∀ t, G (1, t) ∈ P := fun t => by
    refine (isPreconnected_range (G.continuous.comp (Continuous.prodMk_right 1))
      ).subset_connectedComponentIn
      ⟨0, (hside0 1 0 (Or.inl rfl)).trans hΓ0⟩ ?_ ⟨t, rfl⟩
    rintro _ ⟨s, rfl⟩
    show p (G (1, s)) ∈ M₁
    rw [hG, show H (1, s) = (δ s : X) from F.apply_one s]
    exact (δ s).2
  let J : C(I × I, M₁) := ⟨fun z => ⟨p (R ⟨G z, mem_range_self z⟩), hRM _⟩,
    ((hp.continuous.comp hRc).comp (G.continuous.subtype_mk mem_range_self)).subtype_mk _⟩
  have hJP : ∀ z, G z ∈ P → (J z : X) = p (G z) := fun z hz => by simp [J, R, hz]
  exact ⟨{
    toContinuousMap := J
    map_zero_left := fun t => Subtype.ext <| by
      show (J (0, t) : X) = γ t
      rw [hJP _ (by rw [hG0]; exact hΓP t), hG0]
      exact congrFun hΓ t
    map_one_left := fun t => Subtype.ext <| by
      show (J (1, t) : X) = δ t
      rw [hJP _ (htopP t), hG]
      exact F.apply_one t
    prop' := fun s t ht => Subtype.ext <| by
      show (J (s, t) : X) = γ t
      rw [hJP _ (by rw [hside0 s t ht]; exact hΓP t), hside0 s t ht]
      exact congrFun hΓ t }⟩

/-- Over an annulus no multiple of whose core is null-homotopic every wall is a strip
`ℝ × [0, 1]`. -/
theorem exists_wallChart {Z W : Type*} [TopologicalSpace Z] [TopologicalSpace W] {D : Set Z}
    {q : W → Z} (hq : IsCoveringMap q) [SimplyConnectedSpace W] (h : Circle × I ≃ₜ D)
    (htors : ∀ (u : ℝ) (t : I) (k : ℤ)
      (γ : Path (h (Circle.exp u, t) : Z) (h (Circle.exp u, t) : Z)),
      (∀ s : I, γ s = h (Circle.exp (u + (s : ℝ) * (k * (2 * Real.pi))), t)) →
      γ.Homotopic (Path.refl _) → k = 0)
    {x : W} (hx : q x ∈ D) :
    ∃ (g : C(connectedComponentIn (q ⁻¹' D) x, ℝ × I)) (j : C(ℝ × I, W)),
      (∀ y, j y ∈ connectedComponentIn (q ⁻¹' D) x) ∧ ∀ z, j (g z) = z := by
  classical
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have : LocallyPathConnectedSpace I := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  have hq' : IsCoveringMap (D.restrictPreimage q) :=
    ((isCoveringMap_iff_isCoveringMapOn_univ.1 hq).mono (subset_univ D)
      ).isCoveringMap_restrictPreimage
  let e : C(ℝ × I, D) :=
    (h : C(Circle × I, D)).comp ⟨fun z => (Circle.exp z.1, z.2), by fun_prop⟩
  have he : IsLocalHomeomorph e := by
    refine h.isLocalHomeomorph.comp (isLocalHomeomorph_iff_isOpenEmbedding_restrict.2 fun z => ?_)
    obtain ⟨U, hU, hUe⟩ := isLocalHomeomorph_iff_isOpenEmbedding_restrict.1
      Circle.isCoveringMap_exp.isLocalHomeomorph z.1
    refine ⟨U ×ˢ univ, prod_mem_nhds hU univ_mem, ?_⟩
    exact (hUe.prodMap IsOpenEmbedding.id).comp ((Homeomorph.Set.prod U univ).trans
      ((Homeomorph.refl U).prodCongr (Homeomorph.Set.univ I))).isOpenEmbedding
  obtain ⟨a₀, ha₀⟩ : ∃ a, e a = ⟨q x, hx⟩ := by
    obtain ⟨⟨z, t⟩, hz⟩ := h.surjective ⟨q x, hx⟩
    refine ⟨((z : ℂ).arg, t), ?_⟩
    show h (Circle.exp _, t) = _
    rw [Circle.exp_arg, hz]
  obtain ⟨ℓ, ⟨hℓ0, hℓ⟩, -⟩ :=
    hq'.existsUnique_continuousMap_lifts e a₀ ⟨x, hx⟩ ha₀.symm
  have hℓ' : ∀ z, q (ℓ z).1 = e z := fun z => congrArg Subtype.val (congrFun hℓ z)
  -- translations of the strip
  let T : ℤ → C(ℝ × I, ℝ × I) := fun k =>
    ⟨fun z => (z.1 + k * (2 * Real.pi), z.2), by fun_prop⟩
  have heT : ∀ k z, e (T k z) = e z := fun k z => by
    show h (Circle.exp (z.1 + k * (2 * Real.pi)), z.2) = h (Circle.exp z.1, z.2)
    rw [Circle.exp_eq_exp.2 ⟨k, rfl⟩]
  have hsame : ∀ {a b}, e a = e b → ∃ k, a = T k b := fun {a b} hab => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (h.injective (Subtype.ext (congrArg Subtype.val hab)))
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h1
    exact ⟨k, Prod.ext hk h2⟩
  have hℓi : Function.Injective ℓ := by
    intro a b hab
    obtain ⟨k, rfl⟩ := hsame (Subtype.ext
      ((hℓ' a).symm.trans ((congrArg (q ∘ Subtype.val) hab).trans (hℓ' b))))
    suffices hk : k = 0 by exact Prod.ext (by simp [T, hk]) rfl
    let L : C(I, W) :=
      ⟨fun s => (ℓ (b.1 + (s : ℝ) * (k * (2 * Real.pi)), b.2)).1, by fun_prop⟩
    have hb1 : L 1 = (ℓ b).1 := by
      show (ℓ (b.1 + (1 : ℝ) * _, b.2)).1 = _
      rw [one_mul]
      exact congrArg Subtype.val hab
    have hb0 : L 0 = (ℓ b).1 := by simp [L]
    let P : Path (ℓ b).1 (ℓ b).1 := ⟨L, hb0, hb1⟩
    refine htors b.1 b.2 k ((P.map hq.continuous).cast (hℓ' b).symm (hℓ' b).symm)
      (fun s => hℓ' _) ?_
    obtain ⟨F⟩ := (SimplyConnectedSpace.paths_homotopic P (Path.refl _)).map
      (⟨q, hq.continuous⟩ : C(W, Z))
    exact ⟨(F.pathCast (hℓ' b).symm (hℓ' b).symm).cast rfl (Path.ext (funext fun _ => hℓ' b))⟩
  have hℓo : IsOpenEmbedding ℓ :=
    (IsLocalHomeomorph.of_comp (g := D.restrictPreimage q) (by rw [hℓ]; exact he)
      hq'.isLocalHomeomorph ℓ.continuous).isOpenEmbedding_of_injective hℓi
  have hclosed : IsClosed (range ℓ) := by
    refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun y hy => ?_)
    obtain ⟨b, hb⟩ : ∃ b, e b = D.restrictPreimage q y := by
      obtain ⟨⟨z, t⟩, hz⟩ := h.surjective (D.restrictPreimage q y)
      refine ⟨((z : ℂ).arg, t), ?_⟩
      show h (Circle.exp _, t) = _
      rw [Circle.exp_arg, hz]
    obtain ⟨ℓy, ⟨hy0, hℓy⟩, -⟩ := hq'.existsUnique_continuousMap_lifts e b y hb.symm
    have hopen : IsOpen (range ℓy) := (IsLocalHomeomorph.of_comp (g := D.restrictPreimage q)
      (by rw [hℓy]; exact he) hq'.isLocalHomeomorph ℓy.continuous).isOpenMap.isOpen_range
    refine mem_of_superset (hopen.mem_nhds ⟨b, hy0⟩) ?_
    rintro _ ⟨c', rfl⟩ ⟨a', ha'⟩
    have hec : e a' = e c' := by
      rw [← congrFun hℓ a', ← congrFun hℓy c']
      exact congrArg _ ha'
    obtain ⟨k, rfl⟩ := hsame hec
    refine hy ⟨T k b, ?_⟩
    have := hq'.eq_of_comp_eq (g₁ := fun z => ℓ (T k z)) (g₂ := ℓy) (by fun_prop)
      ℓy.continuous (funext fun z => ((congrFun hℓ (T k z)).trans (heT k z)).trans
        (congrFun hℓy z).symm) c' ha'
    exact (congrFun this b).trans hy0
  have hrange : connectedComponentIn (q ⁻¹' D) x = Subtype.val '' range ℓ := by
    rw [connectedComponentIn_eq_image (show x ∈ q ⁻¹' D from hx)]
    refine congrArg _ (subset_antisymm
      ((IsClopen.connectedComponent_subset ⟨hclosed, hℓo.isOpen_range⟩) ⟨a₀, hℓ0⟩) ?_)
    exact (isPreconnected_range ℓ.continuous).subset_connectedComponent ⟨a₀, hℓ0⟩
  have hmem : ∀ y ∈ connectedComponentIn (q ⁻¹' D) x, ∀ (hy : q y ∈ D),
      (⟨y, hy⟩ : q ⁻¹' D) ∈ range ℓ := fun y hy _ => by
    rw [hrange] at hy
    obtain ⟨v, hv, rfl⟩ := hy
    exact hv
  refine ⟨(⟨hℓo.isEmbedding.toHomeomorph.symm, Homeomorph.continuous _⟩ :
      C(range ℓ, ℝ × I)).comp
      ⟨fun y => ⟨⟨y, connectedComponentIn_subset (q ⁻¹' D) x y.2⟩, hmem _ y.2 _⟩, by fun_prop⟩,
    (⟨Subtype.val, continuous_subtype_val⟩ : C(q ⁻¹' D, W)).comp ℓ, fun y => ?_, fun y => ?_⟩
  · rw [hrange]
    exact ⟨ℓ y, mem_range_self y, rfl⟩
  · exact congrArg (fun v : range ℓ => (v.1 : W))
      (hℓo.isEmbedding.toHomeomorph.apply_symm_apply _)

end Canon.TwoSidedLift

end
