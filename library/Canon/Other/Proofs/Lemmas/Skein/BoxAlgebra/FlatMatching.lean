import Canon.Other.Proofs.Lemmas.Skein.BoxAlgebra.FlatPairing
import Canon.Other.Proofs.Lemmas.Skein.BoxAlgebra.SubWindow
import Canon.Other.Proofs.Lemmas.Topology.InterlacedChords

/-!
# The planar matching of a flat link in a square

A link with regular shadow that is flat over a window, straight along a row outside the square and
within the width of the square, has in the square a flat tangle of a planar matching: its pieces
in the disc round the square pair the points of the row, and as they are disjoint the pairs do not
separate one another.

## Main results

* `Canon.Skein.BoxAlgebra.IsFlatOver.exists_realises`
-/

noncomputable section

open Set Filter Function Bundle Topology
open scoped Manifold ContDiff Real

namespace Canon.Skein.BoxAlgebra

open LineKink (Space framed)
open Encircling

variable {N : ℕ} {x : Fin N → ℝ}

/-- The angle of a rim end of the row on the circle of radius two. -/
def rimAngle (x : Fin N → ℝ) : Fin N ⊕ Fin N → ℝ :=
  Sum.elim (fun i => -(π / 2) + Real.arcsin (x i / 2)) fun i => π / 2 - Real.arcsin (x i / 2)

/-- A point of the plane as a complex number, the circle of radius two becoming the unit one. -/
def halfComplex (w : ℝ × ℝ) : ℂ := ⟨w.1 / 2, w.2 / 2⟩

lemma continuous_halfComplex : Continuous halfComplex := by
  have : halfComplex = fun w => Complex.equivRealProdCLM.symm ((1 / 2 : ℝ) • w) := by
    funext w
    simp [halfComplex, Complex.ext_iff]
    constructor <;> ring
  rw [this]
  fun_prop

lemma normSq_halfComplex (w : ℝ × ℝ) :
    Complex.normSq (halfComplex w) = (w.1 ^ 2 + w.2 ^ 2) / 4 := by
  simp [halfComplex, Complex.normSq_mk]
  ring

lemma halfComplex_rimEnd (hx : ∀ i, |x i| < 1) (z : Fin N ⊕ Fin N) :
    halfComplex (rimEnd x x z) = Complex.exp (rimAngle x z * Complex.I) := by
  have key : ∀ i, Real.sin (Real.arcsin (x i / 2)) = x i / 2 ∧
      Real.cos (Real.arcsin (x i / 2)) = rimLevel (x i) / 2 := fun i => by
    obtain ⟨h1, h2⟩ := abs_lt.1 (hx i)
    refine ⟨Real.sin_arcsin (by linarith) (by linarith), ?_⟩
    rw [Real.cos_arcsin, rimLevel, show 1 - (x i / 2) ^ 2 = (4 - x i ^ 2) / 2 ^ 2 by ring,
      Real.sqrt_div' _ (by positivity), Real.sqrt_sq (by norm_num)]
  rcases z with i | i <;> apply Complex.ext <;>
    simp only [halfComplex, rimEnd, rimAngle, Sum.elim_inl, Sum.elim_inr,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  · simp [Real.cos_add, (key i).1]
  · simp [Real.sin_add, (key i).2, neg_div]
  · simp [Real.cos_sub, (key i).1]
  · simp [Real.sin_sub, (key i).2]

lemma rimAngle_mem (hx : ∀ i, |x i| < 1) (z : Fin N ⊕ Fin N) : rimAngle x z ∈ Ioo (-π) π := by
  have h : ∀ i, -(π / 2) < Real.arcsin (x i / 2) ∧ Real.arcsin (x i / 2) < π / 2 := fun i => by
    obtain ⟨h1, h2⟩ := abs_lt.1 (hx i)
    exact ⟨Real.neg_pi_div_two_lt_arcsin.2 (by linarith),
      Real.arcsin_lt_pi_div_two.2 (by linarith)⟩
  rcases z with i | i <;> obtain ⟨h1, h2⟩ := h i <;> simp only [rimAngle, Sum.elim_inl,
    Sum.elim_inr] <;> constructor <;> linarith [Real.pi_pos]

/-- The angles follow the order of the boundary of the strip. -/
lemma rimAngle_lt (hx : ∀ i, |x i| < 1) (hm : StrictMono x) {a b : Fin N ⊕ Fin N}
    (h : PlanarMatching.boundaryPosition a < PlanarMatching.boundaryPosition b) :
    rimAngle x a < rimAngle x b := by
  have hI : ∀ i, x i / 2 ∈ Icc (-1 : ℝ) 1 := fun i => by
    obtain ⟨h1, h2⟩ := abs_lt.1 (hx i)
    constructor <;> linarith
  have hs : ∀ i j, i < j → Real.arcsin (x i / 2) < Real.arcsin (x j / 2) := fun i j hij =>
    Real.strictMonoOn_arcsin (hI i) (hI j) (by linarith [hm hij])
  rcases a with i | i <;> rcases b with j | j <;>
    simp only [PlanarMatching.boundaryPosition_inl, PlanarMatching.boundaryPosition_inr] at h <;>
    simp only [rimAngle, Sum.elim_inl, Sum.elim_inr]
  · linarith [hs i j h]
  · have h' : ∀ k, -(π / 2) < Real.arcsin (x k / 2) ∧ Real.arcsin (x k / 2) < π / 2 := fun k => by
      obtain ⟨h1, h2⟩ := abs_lt.1 (hx k)
      exact ⟨Real.neg_pi_div_two_lt_arcsin.2 (by linarith),
        Real.arcsin_lt_pi_div_two.2 (by linarith)⟩
    linarith [h' i, h' j]
  · omega
  · linarith [hs j i (show (j : ℕ) < i by omega)]

/-- The point of the strip below or above a point of the plane, or the point itself. -/
def clampStrip (w : ℝ × ℝ) : ℝ × ℝ := (w.1, max (-1) (min 1 w.2))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H' M] [IsManifold J ∞ M]
  {o : ManifoldOrientation J M} {p : M → F}
  {W W' : FibreWindow I o p} {L : FramedLink J M} {S : Set (ℝ × ℝ)}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space F] [T2Space M] in
/-- Over the window the points of a flat link are the flat points over the set. -/
lemma IsFlatOver.image_over_eq (h : IsFlatOver W L S) :
    L.image ∩ p ⁻¹' range W.base = (fun w => W.space (flatPt w)) '' S := by
  ext y
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, hr⟩
    obtain ⟨q, hq, rfl⟩ := h.over.subset ⟨hz, hr⟩
    obtain ⟨w, hw, rfl⟩ := mem_planarLift_iff.1 hq
    exact ⟨w, hw, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨mem_image_of_mem TotalSpace.proj (h.over.symm.subset
      (mem_image_of_mem (framed J W.space) (mem_planarLift_iff.2 ⟨w, hw, rfl⟩))).1,
      _, (W.proj_space _).symm⟩

omit [IsManifold I ∞ F] [T2Space F] [T2Space M] [FiniteDimensional ℝ E] in
/-- A flat link straight along a row outside the square meets the circle of radius two
transversally. -/
lemma IsFlatOver.isTransverseToRim (h : IsFlatOver W L S) (hreg : L.IsRegularShadow I p)
    (hrange : range W'.base = range W.base) (hspace : ∀ q, W'.space q = W.space ((2 : ℝ) • q))
    (hS : ∀ z : ℝ × ℝ, 1 ≤ |z.2| → (z ∈ S ↔ ∃ i, z.1 = x i)) (hS1 : ∀ z ∈ S, |z.1| < 1) :
    W'.IsTransverseToRim L := by
  intro i t ht
  obtain ⟨-, q, hq, e⟩ := id ht
  have hr : p (L.curve i t) ∈ range W.base :=
    e ▸ hspace q ▸ ⟨_, (W.proj_space _).symm⟩
  set g := W.coord L i
  have hflat : ∀ u, p (L.curve i u) ∈ range W.base → Canon.planeProj (g u) ∈ S := fun u hu => by
    obtain ⟨w, hw, e'⟩ := h.image_over_eq.subset
      ⟨FramedLink.mem_image_iff.2 ⟨i, u, rfl⟩, hu⟩
    rwa [show g u = flatPt w from W.isPositiveEmbedding.1.injective
      ((W.space_coord L hu).trans e'.symm), planeProj_flatPt]
  have hgt : g t = (2 : ℝ) • q :=
    W.isPositiveEmbedding.1.injective ((W.space_coord L hr).trans (e.symm.trans (hspace q)))
  have hsum : g t 0 ^ 2 + g t 1 ^ 2 = 4 := by
    rw [hgt]
    simp only [mem_ofPred_eq, axisDistSq] at hq
    simp only [PiLp.smul_apply, smul_eq_mul]
    linarith
  have hlev : 1 < |g t 1| := by
    by_contra! hle
    obtain ⟨a1, a2⟩ := abs_lt.1 (hS1 _ (hflat t hr))
    obtain ⟨b1, b2⟩ := abs_le.1 hle
    simp only [Canon.planeProj] at a1 a2
    nlinarith
  have hgc : ContDiffAt ℝ ∞ g t := W.contDiffAt_coord L hr
  have hev : ∀ᶠ u in 𝓝 t, p (L.curve i u) ∈ range W.base ∧ g u 0 = g t 0 := by
    have hb : ∀ᶠ u in 𝓝 t, p (L.curve i u) ∈ range W.base :=
      ((L.continuous_curve i).continuousAt.eventually_mem
        (W.isPositiveEmbedding.1.isOpen_range.mem_nhds ⟨_, W.space_coord L hr⟩)).mono fun u hu => by
          rwa [W.range_space] at hu
    have hc0 : ContinuousAt (fun u => g u 0) t :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.continuousAt.comp hgc.continuousAt
    have hc1 : ContinuousAt (fun u => |g u 1|) t :=
      (continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous).continuousAt.comp
        hgc.continuousAt
    filter_upwards [hb, hc1.eventually (lt_mem_nhds hlev),
      hc0.eventually_mem (((finite_range x).sdiff).isClosed.isOpen_compl.mem_nhds
        (show g t 0 ∉ range x \ {g t 0} from fun h => h.2 rfl))] with u hu h1 h0
    refine ⟨hu, ?_⟩
    obtain ⟨j, hj⟩ := (hS _ (show 1 ≤ |(Canon.planeProj (g u)).2| from h1.le)).1 (hflat u hu)
    by_contra hne
    exact h0 ⟨⟨j, hj.symm⟩, hne⟩
  have hd1 : HasDerivAt (fun u => g u 1) (deriv (fun u => g u 1) t) t :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.contDiffAt.comp t hgc).differentiableAt
      (by simp)).hasDerivAt
  have hne : deriv (fun u => g u 1) t ≠ 0 := fun h0 => by
    refine hreg.immersed i t ?_
    rw [W.shadowVelocity_eq L (hev.mono fun u hu => hu.1)]
    have hpl : deriv (fun u => Canon.planeProj (g u)) t = 0 := by
      have he : (fun u => Canon.planeProj (g u)) =ᶠ[𝓝 t] fun u => ((g t 0, g u 1) : ℝ × ℝ) :=
        hev.mono fun u hu => Prod.ext hu.2 rfl
      rw [he.deriv_eq, ((hasDerivAt_const t (g t 0)).prodMk hd1).deriv, h0]
      rfl
    exact (congrArg _ hpl).trans (map_zero (mfderiv 𝓘(ℝ, ℝ × ℝ) I W.base _))
  have heq : (fun u => axisDistSq (W'.coord L i u)) =ᶠ[𝓝 t]
      fun u => (g t 0 ^ 2 + g u 1 ^ 2) / 4 := hev.mono fun u ⟨hu, hu0⟩ => by
    have hc : W'.coord L i u = (1 / 2 : ℝ) • g u := W'.isPositiveEmbedding.1.injective (by
      rw [W'.space_coord L (hrange ▸ hu), hspace, smul_smul]
      norm_num
      exact (W.space_coord L hu).symm)
    simp only [hc, axisDistSq, PiLp.smul_apply, smul_eq_mul, hu0]
    ring
  have hd2 : HasDerivAt (fun u => (g t 0 ^ 2 + g u 1 ^ 2) / 4) _ t :=
    ((hd1.pow 2).const_add (g t 0 ^ 2)).div_const 4
  rw [heq.deriv_eq, hd2.deriv]
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, ne_eq, div_eq_zero_iff, mul_eq_zero,
    OfNat.ofNat_ne_zero, false_or, or_false]
  exact not_or.2 ⟨fun e => by rw [e] at hlev; norm_num at hlev, hne⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- **The matching of a flat link in a square.** A link flat over the window that is straight along
the row outside the square and runs within its width realises a planar matching. -/
theorem IsFlatOver.exists_realises (hp : Continuous p) (h : IsFlatOver W L S)
    (hreg : L.IsRegularShadow I p) (hx : ∀ i, |x i| < 1) (hm : StrictMono x)
    (hS : ∀ z : ℝ × ℝ, 1 ≤ |z.2| → (z ∈ S ↔ ∃ i, z.1 = x i)) (hS1 : ∀ z ∈ S, |z.1| < 1) :
    ∃ D c, Realises W (outsideBox W L) x D c L := by
  obtain ⟨W', hrange, hspace, htube⟩ := exists_coarse W
  have hT := h.isTransverseToRim hreg hrange hspace hS hS1
  set Φ : ℝ × ℝ → M := fun w => W.space (flatPt w)
  have hemb := W.isPositiveEmbedding.1
  set q : M → ℝ × ℝ := fun y => Canon.planeProj (invFun W.space y)
  have hqΦ : ∀ w, q (Φ w) = w := fun w => by
    simp only [q, Φ, leftInverse_invFun hemb.injective (flatPt w), planeProj_flatPt]
  have hqc : ContinuousOn q (range W.space) := by
    have hpl : Continuous Canon.planeProj := by unfold Canon.planeProj; fun_prop
    refine hpl.comp_continuousOn ?_
    exact hemb.isInducing.continuousOn_iff.2
      (continuousOn_id.congr fun y hy => invFun_eq (show ∃ a, W.space a = y from hy))
  -- the link over the disc of radius two
  have hdist : ∀ w, axisDistSq (flatPt w) = w.1 ^ 2 + w.2 ^ 2 := fun w => rfl
  have htube' : ∀ w, Φ w ∈ W'.tube 1 ↔ w.1 ^ 2 + w.2 ^ 2 ≤ 4 := fun w => by
    rw [htube, hdist]; norm_num
  have hopen : ∀ w, Φ w ∈ W'.openTube 1 ↔ w.1 ^ 2 + w.2 ^ 2 < 4 := fun w => by
    have e4 : ∀ v : Space, axisDistSq ((2 : ℝ) • v) = 4 * axisDistSq v := fun v => by
      simp [axisDistSq]; ring
    constructor
    · rintro ⟨v, hv, e⟩
      have := congrArg axisDistSq (hemb.injective ((hspace v).symm.trans e))
      rw [e4, hdist] at this
      rw [← this]
      simp only [mem_ofPred_eq] at hv
      linarith
    · intro hw
      refine ⟨(1 / 2 : ℝ) • flatPt w, ?_, by rw [hspace, smul_smul]; norm_num [Φ]⟩
      have := e4 ((1 / 2 : ℝ) • flatPt w)
      rw [smul_smul] at this
      norm_num [hdist] at this
      show axisDistSq ((1 / 2 : ℝ) • flatPt w) < 1 ^ 2
      linarith
  set A := L.image ∩ W'.tube 1
  have hA : ∀ y, y ∈ A ↔ ∃ w ∈ S, w.1 ^ 2 + w.2 ^ 2 ≤ 4 ∧ Φ w = y := fun y => by
    constructor
    · rintro ⟨hy, ht⟩
      obtain ⟨w, hw, rfl⟩ :=
        h.image_over_eq.subset ⟨hy, hrange ▸ W'.proj_mem_range_of_mem_tube ht⟩
      exact ⟨w, hw, (htube' w).1 ht, rfl⟩
    · rintro ⟨w, hw, hle, rfl⟩
      exact ⟨(h.image_over_eq.symm.subset ⟨w, hw, rfl⟩).1, (htube' w).2 hle⟩
  have hAr : A ⊆ range W.space := fun y hy => by
    obtain ⟨w, -, -, rfl⟩ := (hA y).1 hy; exact mem_range_self _
  -- a point of the tails is joined to the rim along its line
  set rp := rimPoint W x x
  have hend : ∀ z, (rimEnd x x z).1 ^ 2 + (rimEnd x x z).2 ^ 2 = 4 := by
    rintro (i | i) <;> simp [rimEnd, sq_rimLevel (hx i)]
  have hsegS : ∀ z, rimSeg x x z ⊆ {w ∈ S | w.1 ^ 2 + w.2 ^ 2 ≤ 4} := by
    intro z w hw
    have h1 := (one_le_abs_of_mem_rimSeg hw).1
    rcases z with i | i
    · obtain ⟨⟨h2, h3⟩, h4⟩ := mem_rimSeg_inl.1 hw
      refine ⟨(hS w h1).2 ⟨i, h4⟩, ?_⟩
      rw [h4]
      nlinarith [sq_rimLevel (hx i)]
    · obtain ⟨⟨h2, h3⟩, h4⟩ := mem_rimSeg_inr.1 hw
      refine ⟨(hS w h1).2 ⟨i, h4⟩, ?_⟩
      rw [h4]
      nlinarith [sq_rimLevel (hx i)]
  have htail : ∀ w ∈ S, w.1 ^ 2 + w.2 ^ 2 ≤ 4 → 1 ≤ |w.2| →
      ∃ a, w ∈ rimSeg x x a ∧ clampStrip w = stripEnd x x (-1) 1 a := by
    intro w hw hle h1
    obtain ⟨i, hi⟩ := (hS w h1).1 hw
    have hb : |w.2| ≤ rimLevel (x i) := by
      rw [rimLevel]; exact Real.abs_le_sqrt (by rw [hi] at hle; linarith)
    rcases le_abs.1 h1 with e | e
    · exact ⟨.inr i, mem_rimSeg_inr.2 ⟨⟨e, (abs_le.1 hb).2⟩, hi⟩,
        Prod.ext hi (by simp [clampStrip, e, stripEnd])⟩
    · refine ⟨.inl i, mem_rimSeg_inl.2 ⟨⟨(abs_le.1 hb).1, by linarith⟩, hi⟩, Prod.ext hi ?_⟩
      simp only [clampStrip, stripEnd, Sum.elim_inl]
      rw [min_eq_right (by linarith), max_eq_left (by linarith)]
  have hsegA : ∀ z, Φ '' rimSeg x x z ⊆ A := by
    rintro z _ ⟨w, hw, rfl⟩
    exact (hA _).2 ⟨w, (hsegS z hw).1, (hsegS z hw).2, rfl⟩
  have hΦc : Continuous Φ := hemb.continuous.comp continuous_flatPt
  have hsegP : ∀ z, IsPreconnected (Φ '' rimSeg x x z) := fun z =>
    ((rimSeg_spec hx hx z).2.2.2.image Φ hΦc.continuousOn).isPreconnected
  have hjoin : ∀ a w, w ∈ rimSeg x x a → connectedComponentIn A (Φ w) =
      connectedComponentIn A (rp a) := fun a w hw =>
    connectedComponentIn_eq ((hsegP a).subset_connectedComponentIn (mem_image_of_mem _ hw)
      (hsegA a) (mem_image_of_mem _ (rimSeg_spec hx hx a).1))
  have hrim : W'.rim L = range rp := by
    rw [W'.rim_eq]
    ext y
    constructor
    · rintro ⟨hy, hno⟩
      obtain ⟨w, hw, hle, rfl⟩ := (hA y).1 hy
      rw [hopen, not_lt] at hno
      have hb : 1 ≤ |w.2| := by
        by_contra hlt
        obtain ⟨a1, a2⟩ := abs_lt.1 (hS1 w hw)
        obtain ⟨b1, b2⟩ := abs_lt.1 (not_le.1 hlt)
        nlinarith
      obtain ⟨i, hi⟩ := (hS w hb).1 hw
      have hsq : w.2 ^ 2 = rimLevel (x i) ^ 2 := by
        rw [hi] at hle hno; linarith [sq_rimLevel (hx i)]
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with e | e
      exacts [⟨.inr i, congrArg Φ (Prod.ext hi.symm e.symm)⟩,
        ⟨.inl i, congrArg Φ (Prod.ext hi.symm e.symm)⟩]
    · rintro ⟨z, rfl⟩
      exact ⟨hsegA z (mem_image_of_mem _ (rimSeg_spec hx hx z).1),
        fun ho => ((hopen (rimEnd x x z)).1 ho).ne (hend z)⟩
  have hrpi : Injective rp := fun a b e => by
    have e' : rimEnd x x a = rimEnd x x b := by
      rw [← hqΦ (rimEnd x x a), ← hqΦ (rimEnd x x b)]
      exact congrArg q e
    exact eq_of_mem_rimSeg hm.injective hm.injective (rimSeg_spec hx hx a).1
        (e' ▸ (rimSeg_spec hx hx b).1)
  have hspec := fun z => W'.rimPartner_spec hp hT (hrim.symm.subset (mem_range_self z) : rp z ∈ _)
  choose P hP using fun z => (hrim.subset (hspec z).1 : W'.rimPartner L (rp z) ∈ range rp)
  have hPP : Involutive P := fun z => hrpi <| by
    rw [hP, hP]
    exact W'.rimPartner_rimPartner hp hT (hrim.symm.subset (mem_range_self z))
  have hPne : ∀ z, P z ≠ z := fun z e => (hspec z).2.1 (by rw [← hP, e])
  set comp := fun z => connectedComponentIn A (rp z)
  have hmemA : ∀ z, rp z ∈ A := fun z => hsegA z (mem_image_of_mem _ (rimSeg_spec hx hx z).1)
  have hclass : ∀ z w, (comp z ∩ comp w).Nonempty → w = z ∨ w = P z := by
    rintro z w ⟨y, hy, hy'⟩
    have hj : W'.IsJoined L (rp z) (rp w) := by
      show rp w ∈ comp z
      rw [show comp z = comp w from
        (connectedComponentIn_eq hy).trans (connectedComponentIn_eq hy').symm]
      exact mem_connectedComponentIn (hmemA w)
    rcases ((hspec z).2.2 _ (hrim.symm.subset (mem_range_self w))).1 hj with e | e
    exacts [.inl (hrpi e), .inr (hrpi (e.trans (hP z).symm))]
  have hcompP : ∀ z, comp (P z) = comp z := fun z => by
    refine (connectedComponentIn_eq ?_).symm
    have := ((hspec z).2.2 _ (hspec z).1).2 (.inr rfl)
    rwa [← hP] at this
  have hcomp : ∀ z, IsCompact (comp z) ∧ IsConnected (comp z) := fun z => by
    obtain ⟨i, t₀, σ, u₁, -, hu₁, -, -, -, -, e⟩ :=
      W'.exists_rimArc hp hT (hrim.symm.subset (mem_range_self z))
    have hc : Continuous fun u => L.curve i (t₀ + σ * u) :=
      (L.continuous_curve i).comp (by fun_prop)
    rw [show comp z = _ from e]
    exact ⟨isCompact_Icc.image hc, (isConnected_Icc hu₁.le).image _ hc.continuousOn⟩
  -- the matching
  have hnc : PlanarMatching.Noncrossing P := by
    rintro a b ⟨hab, hbc, hcd⟩
    have chord : ∀ z, ∃ u : ℝ → ℂ, ContinuousOn u (Icc 0 1) ∧
        (∀ s ∈ Ioo (0 : ℝ) 1, ‖u s‖ < 1) ∧ u 0 = Complex.exp (rimAngle x z * Complex.I) ∧
        u 1 = Complex.exp (rimAngle x (P z) * Complex.I) ∧
        ∀ s ∈ Ioo (0 : ℝ) 1, ∃ y ∈ comp z, halfComplex (q y) = u s := by
      intro z
      obtain ⟨i, t₀, σ, u₁, hσ, hu₁, hu₁', hy, hrim₁, hin, e⟩ :=
        W'.exists_rimArc hp hT (hrim.symm.subset (mem_range_self z))
      have hmaps : ∀ s ∈ Icc (0 : ℝ) 1, L.curve i (t₀ + σ * (s * u₁)) ∈ comp z := fun s hs => by
        rw [show comp z = _ from e]
        exact mem_image_of_mem (fun u => L.curve i (t₀ + σ * u))
          ⟨mul_nonneg hs.1 hu₁.le, mul_le_of_le_one_left hu₁.le hs.2⟩
      have hqin : ∀ y ∈ comp z, ∃ w ∈ S, Φ w = y ∧ q y = w := fun y hy => by
        obtain ⟨w, hw, -, rfl⟩ := (hA y).1 (connectedComponentIn_subset _ _ hy)
        exact ⟨w, hw, rfl, hqΦ w⟩
      refine ⟨fun s => halfComplex (q (L.curve i (t₀ + σ * (s * u₁)))),
        continuous_halfComplex.comp_continuousOn (hqc.comp
          (((L.continuous_curve i).comp (by fun_prop)).continuousOn) fun s hs =>
            hAr (connectedComponentIn_subset _ _ (hmaps s hs))), fun s hs => ?_, ?_, ?_,
        fun s hs => ⟨_, hmaps s ⟨hs.1.le, hs.2.le⟩, rfl⟩⟩
      · obtain ⟨w, -, hw, hqw⟩ := hqin _ (hmaps s ⟨hs.1.le, hs.2.le⟩)
        have ho := hin (s * u₁) ⟨mul_pos hs.1 hu₁, mul_lt_of_lt_one_left hu₁ hs.2⟩
        rw [← hw, hopen] at ho
        refine (sq_lt_one_iff₀ (norm_nonneg _)).1 ?_
        simp only [hqw]
        rw [← Complex.normSq_eq_norm_sq, normSq_halfComplex]
        linarith
      · simp only [zero_mul, mul_zero, add_zero, hy]
        show halfComplex (q (Φ (rimEnd x x z))) = _
        rw [hqΦ, halfComplex_rimEnd hx]
      · simp only [one_mul]
        obtain ⟨w, hw⟩ := hrim.subset hrim₁
        have hc : rp w ∈ comp z := hw ▸ (one_mul u₁ ▸ hmaps 1 ⟨zero_le_one, le_rfl⟩)
        have hwz : w ≠ z := fun e' => by
          obtain ⟨-, k, hk⟩ :=
            L.isFramedLinkBand.injective i i _ _ (hy.trans ((congrArg rp e').symm.trans hw))
          have hk' : |k| < 1 := by
            rify
            rw [abs_lt]
            rcases hσ with rfl | rfl <;> constructor <;> linarith
          rw [Int.abs_lt_one_iff] at hk'
          subst hk'
          rcases hσ with rfl | rfl <;> simp at hk <;> linarith
        obtain rfl := (hclass z w ⟨_, hc, mem_connectedComponentIn (hmemA w)⟩).resolve_left hwz
        rw [← hw]
        show halfComplex (q (Φ (rimEnd x x (P z)))) = _
        rw [hqΦ, halfComplex_rimEnd hx]
    obtain ⟨u, hu, hu', hu₀, hu₁, hus⟩ := chord a
    obtain ⟨v, hv, hv', hv₀, hv₁, hvs⟩ := chord b
    obtain ⟨⟨s, t⟩, hs, ht, est⟩ := ChordParity.meetings_nonempty_of_interlaced hu hv hu' hv'
      (rimAngle_lt hx hm hab) (rimAngle_lt hx hm hbc) (rimAngle_lt hx hm hcd)
      (by linarith [(rimAngle_mem hx a).1, (rimAngle_mem hx (P b)).2]) hu₀ hu₁ hv₀ hv₁
    obtain ⟨y, hy, ey⟩ := hus s hs
    obtain ⟨y', hy', ey'⟩ := hvs t ht
    obtain ⟨w, -, -, rfl⟩ := (hA y).1 (connectedComponentIn_subset _ _ hy)
    obtain ⟨w', -, -, rfl⟩ := (hA y').1 (connectedComponentIn_subset _ _ hy')
    have hh : halfComplex w = halfComplex w' := by rw [← hqΦ w, ← hqΦ w', ey, ey']; exact est
    simp only [halfComplex, Complex.mk.injEq] at hh
    obtain rfl : w = w' := Prod.ext (by linarith [hh.1]) (by linarith [hh.2])
    rcases hclass a b ⟨_, hy, hy'⟩ with rfl | rfl
    · exact lt_irrefl _ hab
    · exact lt_irrefl _ hbc
  let D : PlanarMatching N N := ⟨P, hPP, hPne, hnc⟩
  -- the circles
  have hcirc : ∀ i : {i // range (L.curve i) ⊆ W'.openTube 1}, range (L.curve i.1) ⊆ A :=
    fun i y hy => ⟨(range_subset_iff.2 fun t => L.proj_band_mem_image i.1 t) hy,
      W'.openTube_subset_tube 1 (i.2 hy)⟩
  set O : {i // range (L.curve i) ⊆ W'.openTube 1} → Set (ℝ × ℝ) :=
    fun i => q '' range (L.curve i.1)
  have hOin : ∀ i, ∀ w ∈ O i, w ∈ S ∧ Φ w ∈ range (L.curve i.1) ∧ |w.2| < 1 := by
    rintro i _ ⟨y, hy, rfl⟩
    obtain ⟨w, hw, hle, rfl⟩ := (hA y).1 (hcirc i hy)
    rw [hqΦ]
    refine ⟨hw, hy, not_le.1 fun h1 => ?_⟩
    obtain ⟨a, ha, -⟩ := htail w hw hle h1
    have := i.2 (subset_range_curve_of_isPreconnected (hsegP a)
      ((hsegA a).trans inter_subset_left) (mem_image_of_mem _ ha) hy
      (mem_image_of_mem _ (rimSeg_spec hx hx a).1))
    exact ((hopen _).1 this).ne (hend a)
  set K : Fin N ⊕ Fin N → Set (ℝ × ℝ) := fun z => clampStrip '' (q '' comp z)
  have hKin : ∀ z, ∀ w ∈ K z, w ∈ S ∧ Φ w ∈ comp z ∧ |w.2| ≤ 1 ∧
      (|w.2| = 1 → w = stripEnd x x (-1) 1 z ∨ w = stripEnd x x (-1) 1 (P z)) := by
    rintro z _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    obtain ⟨w, hw, hle, rfl⟩ := (hA y).1 (connectedComponentIn_subset _ _ hy)
    rw [hqΦ]
    by_cases h1 : 1 ≤ |w.2|
    · obtain ⟨a, ha, ea⟩ := htail w hw hle h1
      have hs := (rimSeg_spec hx hx a).2.1
      have hc : comp a = comp z := by
        rw [show comp a = connectedComponentIn A (Φ w) from (hjoin a w ha).symm]
        exact (connectedComponentIn_eq hy).symm
      have ha' := hclass z a ⟨_, hc ▸ mem_connectedComponentIn (hmemA a),
        mem_connectedComponentIn (hmemA a)⟩
      rw [ea]
      refine ⟨(hsegS a hs).1, ?_, ?_, fun _ => ha'.imp (congrArg _) (congrArg _)⟩
      · rw [← hc, show comp a = connectedComponentIn A (Φ _) from (hjoin a _ hs).symm]
        exact mem_connectedComponentIn (hsegA a (mem_image_of_mem _ hs))
      · rcases a with i | i <;> simp [stripEnd]
    · obtain ⟨b1, b2⟩ := abs_lt.1 (not_le.1 h1)
      rw [show clampStrip w = w by
        simp only [clampStrip]; rw [min_eq_right b2.le, max_eq_right b1.le]]
      exact ⟨hw, hy, (not_le.1 h1).le, fun e => absurd e.ge h1⟩
  let e := Finite.equivFin {i // range (L.curve i) ⊆ W'.openTube 1}
  refine ⟨D, Nat.card {i // range (L.curve i) ⊆ W'.openTube 1}, h.realises
    (T := (⋃ z, K z) ∪ ⋃ j, O (e.symm j))
    ⟨⟨K, _, rfl, fun z => ?_, fun j => ?_, fun z w h₁ h₂ => ?_, fun z j => ?_, fun j k hjk => ?_⟩⟩
    ?_ ?_ rfl⟩
  · refine ⟨((hcomp z).1.image_of_continuousOn (hqc.mono
      ((connectedComponentIn_subset _ _).trans hAr))).image (by unfold clampStrip; fun_prop),
      ((hcomp z).2.image q (hqc.mono ((connectedComponentIn_subset _ _).trans hAr))).image _
        (by unfold clampStrip; fun_prop), ?_, congrArg (fun U => clampStrip '' (q '' U)) (hcompP z),
      fun w hw => ⟨abs_le.1 (hKin z w hw).2.2.1, fun h2 => (hKin z w hw).2.2.2 ?_⟩⟩
    · refine ⟨rimEnd x x z, ⟨rp z, mem_connectedComponentIn (hmemA z), hqΦ _⟩, ?_⟩
      rcases z with i | i <;> have hl := one_lt_rimLevel (hx i) <;>
        refine Prod.ext rfl ?_ <;> simp only [clampStrip, rimEnd, stripEnd, Sum.elim_inl,
          Sum.elim_inr]
      · rw [min_eq_right (by linarith), max_eq_left (by linarith)]
      · rw [min_eq_left hl.le, max_eq_right (by norm_num)]
    · rcases h2 with e | e <;> simp [e]
  · refine ⟨((L.periodic_curve _).compact_of_continuous one_ne_zero
      (L.continuous_curve _)).image_of_continuousOn (hqc.mono ((hcirc _).trans hAr)),
      (isConnected_range (L.continuous_curve _)).image q (hqc.mono ((hcirc _).trans hAr)),
      fun w hw => abs_lt.1 (hOin _ w hw).2.2⟩
  · refine disjoint_left.2 fun u hu hu' => ?_
    exact (hclass z w ⟨_, (hKin z u hu).2.1, (hKin w u hu').2.1⟩).elim h₁ h₂
  · refine disjoint_left.2 fun u hu hu' => ?_
    set i := e.symm j
    have := i.2 (subset_range_curve_of_isPreconnected (hcomp z).2.isPreconnected
      ((connectedComponentIn_subset _ _).trans inter_subset_left) (hKin z u hu).2.1
      (hOin i u hu').2.1 (mem_connectedComponentIn (hmemA z)))
    exact ((hopen (rimEnd x x z)).1 this).ne (hend z)
  · refine disjoint_left.2 fun u hu hu' => ?_
    have hne : (e.symm j).1 ≠
        (e.symm k).1 := fun e' =>
      hjk (e.symm.injective (Subtype.ext e'))
    exact (L.disjoint_range_curve hne).notMem_of_mem_left (hOin _ u hu).2.1 (hOin _ u hu').2.1
  · rintro w (hw | hw)
    · obtain ⟨z, hz⟩ := mem_iUnion.1 hw; exact hS1 w (hKin z w hz).1
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hw; exact hS1 w (hOin _ w hj).1
  · rintro w ⟨hw1, hw2⟩
    refine ⟨fun hw => ?_, fun hw => ?_⟩
    · obtain ⟨a1, a2⟩ := abs_lt.1 hw1
      obtain ⟨b1, b2⟩ := abs_lt.1 hw2
      have hy : Φ w ∈ A := (hA _).2 ⟨w, hw, by nlinarith, rfl⟩
      obtain ⟨i, t, hit⟩ := FramedLink.mem_image_iff.1 hy.1
      by_cases hin : range (L.curve i) ⊆ W'.openTube 1
      · refine .inr (mem_iUnion.2 ⟨e ⟨i, hin⟩, ?_⟩)
        simpa using ⟨_, ⟨t, hit⟩, hqΦ w⟩
      · obtain ⟨y, ⟨s, rfl⟩, hs⟩ := not_subset.1 hin
        set U := {u : ℝ | t ≤ u ∧ L.curve i u ∉ W'.openTube 1}
        have hUc : IsClosed U := isClosed_Ici.inter
          ((W'.isOpen_openTube 1).isClosed_compl.preimage (L.continuous_curve i))
        have hUne : U.Nonempty := ⟨s + ⌈t - s⌉, by linarith [Int.le_ceil (t - s)],
          by rw [show L.curve i (s + ⌈t - s⌉) = L.curve i s by
            simpa using (L.periodic_curve i).int_mul ⌈t - s⌉ s]; exact hs⟩
        obtain ⟨htu, hu⟩ := hUc.csInf_mem hUne ⟨t, fun u hu => hu.1⟩
        set u := sInf U
        have hsub : L.curve i '' Icc t u ⊆ A := by
          have hcl : IsClosed (L.curve i ⁻¹' W'.tube 1) :=
            (W'.isClosed_tube hp 1).preimage (L.continuous_curve i)
          rintro _ ⟨v, hv, rfl⟩
          refine ⟨L.proj_band_mem_image i v, ?_⟩
          rcases eq_or_lt_of_le hv.1 with rfl | h0
          · exact hit ▸ hy.2
          refine hcl.closure_subset_iff.2 (fun v' hv' => ?_) (show v ∈ closure (Ico t u) by
            rw [closure_Ico (h0.trans_le hv.2).ne]; exact hv)
          exact W'.openTube_subset_tube 1 (by_contra fun hn =>
            (csInf_le ⟨t, fun u hu => hu.1⟩ (show v' ∈ U from ⟨hv'.1, hn⟩)).not_gt hv'.2)
        obtain ⟨z, hz⟩ : L.curve i u ∈ range rp := hrim ▸ (W'.rim_eq L).symm.subset
          ⟨hsub (mem_image_of_mem _ ⟨htu, le_rfl⟩), hu⟩
        have hwz : Φ w ∈ comp z := ((isPreconnected_Icc.image _
          (L.continuous_curve i).continuousOn).subset_connectedComponentIn
            (hz ▸ mem_image_of_mem _ ⟨htu, le_rfl⟩) hsub) (hit ▸ mem_image_of_mem _ ⟨le_rfl, htu⟩)
        refine .inl (mem_iUnion.2 ⟨z, w, ⟨_, hwz, hqΦ w⟩, ?_⟩)
        simp only [clampStrip]
        rw [min_eq_right b2.le, max_eq_right b1.le]
    · rcases hw with hw | hw
      · obtain ⟨z, hz⟩ := mem_iUnion.1 hw; exact (hKin z w hz).1
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hw; exact (hOin _ w hj).1

end Canon.Skein.BoxAlgebra
