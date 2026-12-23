import Canon.Other.Proofs.Lemmas.Skein.BoxAlgebra.LiftWindow
import Canon.Other.Proofs.Lemmas.Skein.BoxAlgebra.LoopThreading
import Canon.Other.Proofs.Lemmas.Skein.BoxAlgebra.NarrowRealisation
import Canon.Other.Proofs.Lemmas.Skein.BoxAlgebra.RowValue
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.ProductWindow
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.ColourCut
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.DiscTriangular

/-!
# Too many crossings with a curve

When `A ^ 4` has order `r`, a flat diagram that crosses a curve at least `r - 1` times is, in the
state space, a combination of flat diagrams with fewer crossings with that curve, the same
crossings with the others and the same signs. In a window of the band over `r - 1` of the strands
the colour `r - 1` on a loop round them is zero and acts as a nonzero multiple of the strands up to
matchings that turn back, and these slide to diagrams with two crossings fewer.

## Main results

* `Canon.exists_isStraightAt_of_realises_ne_id`
* `Canon.FramedLink.IsTransverseFlat.collarVector_mem_crossingSpan_of_le`
* `Canon.collarVector_mem_crossingSpan_of_le_crossingNumbers`
-/

noncomputable section

open Set Function Bundle Module
open scoped Manifold ContDiff Topology

namespace Canon

open Skein (liftPoint thickeningOrientation modelBox vertical)
open Skein.LineKink (framed)
open Skein.Encircling (planarLift rowLines loopEigen)
open Skein.BoxAlgebra (flatPt IsFlatRow IsFlatOver Realises outsideBox framed_flatPt_eq_liftPoint
  isFlatOver_of_support_eq support_eq_of_outsideBox_eq)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {o : ManifoldOrientation I F} {L L₀ : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)}
  {W : FibreWindow I (thickeningOrientation o) (Prod.fst : F × openUnitInterval → F)}
  {φ : ℝ × ℝ → F} {S S₀ : Set F} {T : Set (ℝ × ℝ)}

/-! ### Windows in a band -/

/-- The levels of a band under a window. -/
def bandLevel (u : ℝ) : ℝ := Real.arctan u / 2

lemma contDiff_bandLevel : ContDiff ℝ ∞ bandLevel := Real.contDiff_arctan.div_const 2

lemma deriv_bandLevel_pos (u : ℝ) : 0 < deriv bandLevel u := by
  have h : HasDerivAt bandLevel (1 / (1 + u ^ 2) / 2) u := (Real.hasDerivAt_arctan u).div_const 2
  rw [h.deriv]
  positivity


lemma abs_bandLevel_lt (u : ℝ) : |bandLevel u| < 1 := by
  obtain ⟨h1, h2⟩ := Real.arctan_mem_Ioo u
  rw [bandLevel, abs_lt]
  constructor <;> linarith [Real.pi_lt_four]

variable {e : ℝ × ℝ → F}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ F] in
/-- Two points of a band at positions near zero differ only if the positions do. -/
lemma IsAnnularBand.eq_of_apply_eq (he : IsAnnularBand I e) {p q : ℝ × ℝ} (h : e p = e q)
    (hp : |p.1| < 1 / 2) (hq : |q.1| < 1 / 2) : p = q := by
  obtain ⟨h2, m, h1⟩ := he.injective_mod p q h
  have hm : |(m : ℝ)| < 1 := by
    rw [show (m : ℝ) = q.1 - p.1 by linarith]
    linarith [abs_sub q.1 p.1]
  obtain rfl : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hm)
  rw [Int.cast_zero, add_zero] at h1
  exact Prod.ext h1.symm h2

/-- A positive band carries a window over an interval of positions and all the levels. -/
theorem IsAnnularBand.exists_window (he : IsAnnularBand I e) (hE : finrank ℝ E = 2)
    (hpos : PreservesOrientationAt (standardOrientation 3) (thickeningOrientation o)
      (productChart e) 0)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hf' : ∀ t, 0 < deriv f t) (hfr : ∀ t, |f t| < 1 / 2) :
    ∃ W : FibreWindow I (thickeningOrientation o) (Prod.fst : F × openUnitInterval → F),
      W.base = e ∘ Prod.map f bandLevel ∧ W.space = productChart (e ∘ Prod.map f bandLevel) := by
  have hd : ∀ z v, fderiv ℝ (Prod.map f bandLevel) z v =
      (deriv f z.1 * v.1, deriv bandLevel z.2 * v.2) := by
    intro z v
    rw [(((hf.differentiable (by simp)).differentiableAt.hasFDerivAt).prodMap z
      ((contDiff_bandLevel.differentiable (by simp)).differentiableAt.hasFDerivAt)).fderiv]
    simp [Prod.map, fderiv_eq_smul_deriv, mul_comm]
  refine exists_fibreWindow_productChart he.contMDiff (fun z => (he.bijective_mfderiv z).1) hE o
    hpos (hf.prodMap contDiff_bandLevel) (fun p q h => ?_) (fun z a b h => ?_) ?_
  · have h' := he.eq_of_apply_eq (p := Prod.map f bandLevel p) (q := Prod.map f bandLevel q) h
      (hfr _) (hfr _)
    exact (strictMono_of_deriv_pos hf').injective.prodMap
      (strictMono_of_deriv_pos deriv_bandLevel_pos).injective h'
  · simp only [hd, Prod.ext_iff, mul_eq_mul_left_iff, (hf' z.1).ne', (deriv_bandLevel_pos z.2).ne',
      or_false] at h
    exact Prod.ext h.1 h.2
  · simp [hd, hf' 0, deriv_bandLevel_pos 0]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ F] in
/-- The mirror image of a band is a band. -/
lemma IsAnnularBand.comp_planeMirror (he : IsAnnularBand I e) :
    IsAnnularBand I (e ∘ planeMirror) := by
  refine ⟨he.contMDiff.comp planeMirror.contDiff.contMDiff, fun t s => ?_, fun p q h => ?_,
    fun q => ?_⟩
  · simp only [comp_apply, planeMirror_apply, neg_add]
    rw [← he.apply_add_int (-t) s (-1)]
    push_cast
    rfl
  · obtain ⟨h2, k, h1⟩ := he.injective_mod _ _ h
    simp only [planeMirror_apply] at h1 h2
    exact ⟨h2, -k, by push_cast; linarith⟩
  · rw [mfderiv_comp q (he.contMDiff.mdifferentiableAt (by simp))
      (planeMirror.contDiff.contMDiff.mdifferentiableAt (n := ∞) (by simp)), mfderiv_eq_fderiv,
      planeMirror.fderiv]
    exact (he.bijective_mfderiv _).comp planeMirror.bijective

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- Straight strands seen in the mirror image of a band. -/
lemma FramedLink.IsStraightAt.mirror {n : ℕ} {x : Fin n → ℝ} (h : L.IsStraightAt e x) :
    L.IsStraightAt (e ∘ planeMirror) fun j => -x j := fun t s hs => by
  rw [comp_apply, planeMirror_apply, h (-t) s hs]
  exact exists_congr fun j => ⟨fun ⟨k, hk⟩ => ⟨-k, by push_cast; linarith⟩,
    fun ⟨k, hk⟩ => ⟨-k, by push_cast; linarith⟩⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- Straight strands counted otherwise. -/
lemma FramedLink.IsStraightAt.reindex {n : ℕ} {x : Fin n → ℝ} (h : L.IsStraightAt e x)
    (σ : Fin n ≃ Fin n) : L.IsStraightAt e fun j => x (σ j) := fun t s hs =>
  (h t s hs).trans (σ.surjective.exists)

variable [T2Space F] {genera : List ℕ}
  {c : F × openUnitInterval → standardHandlebodyUnion genera}
  (hc : IsBoundaryCollar (thickeningOrientation o) (standardHandlebodyOrientation genera) c)

include hc in
/-- **Turning back in a band.** A link that realises a matching other than the identity at the row
of some of the straight strands of a band is, after a slide in the band, straight there with two
strands fewer. -/
theorem exists_isStraightAt_of_realises_ne_id (he : IsAnnularBand I e) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hfr : ∀ t, |f t| < 1 / 4)
    (hWb : W.base = e ∘ Prod.map f bandLevel)
    (hWs : W.space = productChart (e ∘ Prod.map f bandLevel))
    (hsup : L₀.support = (fun x => liftPoint I x middleHeight 1) '' L₀.shadow)
    {n : ℕ} {x : Fin n → ℝ} (hx : Injective x) (hx1 : ∀ j, |x j| < 1 / 4)
    (hst : L₀.IsStraightAt e x) {m : ℕ} {x' : Fin m → ℝ} (hf0 : StrictMono f)
    (hsel : ∀ i, ∃ j, f (x' i) = x j) (hin : ∀ j, x j ∈ range f → ∃ i, f (x' i) = x j)
    (hrow : IsFlatRow W (outsideBox W L₀) x') {D : PlanarMatching m m}
    (hD : D ≠ PlanarMatching.id m) :
    ∃ (d : ℕ) (L' K' : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)) (k : ℕ) (y : Fin k → ℝ),
      Realises W (outsideBox W L₀) x' D d L' ∧ L'.IsIsotopic K' ∧ K'.IsFlat ∧ k + 2 = n ∧
        Injective y ∧ (∀ j, |y j| < 1 / 2) ∧ K'.IsStraightAt e y ∧
        (∀ z ∉ range e, z ∈ K'.shadow ↔ z ∈ L₀.shadow) ∧ collarSigns c K' = collarSigns c L₀ := by
  classical
  set φ := e ∘ Prod.map f bandLevel with hφdef
  have hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ φ :=
    he.contMDiff.comp (hf.prodMap contDiff_bandLevel).contMDiff
  have hp := (isIntervalBundleWithZeroSection_prod I F).isLineFibred
  obtain ⟨d, L', S, l, w, m', y', hm, hy'i, -, hw, hlw, hreal, hS, hlev⟩ :=
    hrow.exists_realises_narrow hp hD
  obtain ⟨_, -, -, -, hout⟩ := hreal.exists_isFlatOver hp hrow
  obtain ⟨hflat, hsh, -⟩ := FramedLink.isFlat_of_support_eq one_pos
    (hWb ▸ support_eq_of_outsideBox_eq (framed_flatPt_eq_liftPoint (hWb.symm ▸ hWs :)) hsup hS hout)
  -- the strands outside the window
  choose ι hι using hsel
  have hιi : Injective ι := fun a b h =>
    hrow.strictMono.injective (hf0.injective ((hι a).trans (h ▸ (hι b).symm)))
  set out := (Finset.univ.image ι)ᶜ
  have houtmem : ∀ j, j ∈ out ↔ x j ∉ range f := fun j => by
    simp only [out, Finset.mem_compl, Finset.mem_image, Finset.mem_univ, true_and, not_iff_not]
    exact ⟨fun ⟨i, hi⟩ => ⟨x' i, by rw [hι, hi]⟩, fun hj =>
      let ⟨i, hi⟩ := hin j hj; ⟨i, hx ((hι i).symm.trans hi)⟩⟩
  set eo := out.equivFin.symm
  set y : Fin (m' + out.card) → ℝ := Fin.append (f ∘ y') fun j => x (eo j)
  have hk : m' + out.card + 2 = n := by
    have h1 : out.card = n - m := by
      simp [out, Finset.card_compl, Finset.card_image_of_injective _ hιi]
    have h2 : m ≤ n := by simpa using Fintype.card_le_of_injective ι hιi
    omega
  have hyi : Injective y := by
    intro a b
    refine Fin.addCases (fun a => ?_) (fun a => ?_) a <;>
      refine Fin.addCases (fun b => ?_) (fun b => ?_) b <;>
      simp only [y, Fin.append_left, Fin.append_right, comp_apply] <;> intro h
    · rw [hy'i (hf0.injective h)]
    · exact absurd ⟨_, h⟩ ((houtmem _).1 (eo b).2)
    · exact absurd ⟨_, h.symm⟩ ((houtmem _).1 (eo a).2)
    · rw [eo.injective (Subtype.ext (hx h))]
  have hyb : ∀ j, |y j| < 1 / 2 := fun j => by
    refine Fin.addCases (fun a => ?_) (fun a => ?_) j <;>
      simp only [y, Fin.append_left, Fin.append_right, comp_apply]
    · exact (hfr _).trans (by norm_num)
    · exact (hx1 _).trans (by norm_num)
  -- the straight level
  have hg : StrictMono bandLevel := strictMono_of_deriv_pos deriv_bandLevel_pos
  set a := bandLevel (l - w)
  set b := bandLevel (l + w)
  have hab : a < b := hg (by linarith)
  have hmod : ∀ {t : ℝ} {s : ℝ} {z : ℝ × ℝ}, φ z = e (t, s) →
      s = bandLevel z.2 ∧ ∃ k : ℤ, t = f z.1 + k := fun {t s z} h => by
    obtain ⟨h2, h1⟩ := he.injective_mod _ _ h
    exact ⟨h2.symm, h1⟩
  have hlevel : ∀ t s, |s - (a + b) / 2| < (b - a) / 2 →
      (e (t, s) ∈ L'.shadow ↔ ∃ j, ∃ k : ℤ, t = y j + k) := by
    intro t s hs
    obtain ⟨hs1, hs2⟩ := abs_lt.1 hs
    obtain ⟨u, hu, rfl⟩ := intermediate_value_Ioo (show l - w ≤ l + w by linarith)
      contDiff_bandLevel.continuous.continuousOn
      (show s ∈ Ioo (bandLevel (l - w)) (bandLevel (l + w)) from ⟨by linarith, by linarith⟩)
    have hu' : |u - l| < w := abs_lt.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hband : ∀ (v : ℝ) (k : ℤ), e (f v + k, bandLevel u) = φ (v, u) := fun v k => by
      rw [he.apply_add_int]; rfl
    rw [hsh]
    constructor
    · rintro (⟨hsh₀, hr⟩ | ⟨z, hz, hzeq⟩)
      · obtain ⟨j, k, rfl⟩ := (hst t _ (abs_bandLevel_lt u).le).1 hsh₀
        have hj : x j ∉ range f := by
          rintro ⟨v, hv⟩
          exact hr ⟨(v, u), by rw [← hband v k, hv]⟩
        obtain ⟨a', ha'⟩ := eo.surjective ⟨j, (houtmem j).2 hj⟩
        exact ⟨Fin.natAdd m' a', k, by simp [y, ha']⟩
      · obtain ⟨h2, k, h1⟩ := hmod hzeq
        have hzu : z.2 = u := hg.injective h2.symm
        obtain ⟨j, hj⟩ := (hlev z (by rwa [hzu])).1 hz
        exact ⟨Fin.castAdd out.card j, k, by simp [y, h1, hj]⟩
    · rintro ⟨j, k, rfl⟩
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
        simp only [y, Fin.append_left, Fin.append_right, comp_apply]
      · exact .inr ⟨(y' j, u), (hlev (y' j, u) hu').2 ⟨j, rfl⟩, (hband _ k).symm⟩
      · refine .inl ⟨(hst _ _ (abs_bandLevel_lt u).le).2 ⟨_, k, rfl⟩, ?_⟩
        rintro ⟨z, hz⟩
        rw [he.apply_add_int] at hz
        have h' := he.eq_of_apply_eq (p := Prod.map f bandLevel z) (q := (x (eo j), _)) hz
          ((hfr _).trans (by norm_num)) ((hx1 _).trans (by norm_num))
        exact (houtmem _).1 (eo j).2 ⟨z.1, congrArg Prod.fst h'⟩
  obtain ⟨K', hiso, hK', hKst, hKout⟩ := hflat.exists_isStraightAt_of_level he
    (l := (a + b) / 2) (w := (b - a) / 2) (by linarith)
    (by
      have ha := abs_lt.1 (abs_bandLevel_lt (l - w))
      have hb := abs_lt.1 (abs_bandLevel_lt (l + w))
      rcases le_total 0 ((a + b) / 2) with h | h
      · rw [abs_of_nonneg h]; linarith
      · rw [abs_of_nonpos h]; linarith) hlevel
  refine ⟨d, L', K', _, y, hreal, hiso, hK', hk, hyi, hyb, hKst, fun z hz => ?_, ?_⟩
  · rw [hKout z hz, hsh]
    have hr : z ∉ range φ := fun h => hz (range_comp_subset_range _ _ h)
    exact ⟨fun h => h.elim (·.1) fun h => absurd (image_subset_range _ _ h) hr,
      fun h => .inl ⟨h, hr⟩⟩
  · rw [← collarSigns_eq_of_isIsotopic hc hiso]
    funext q
    refine FramedLink.windingSign_eq_of_sdiff_eq W.isPositiveEmbedding
      (mdifferentiable_collarAngle hc.contMDiff q) ?_
    have himg : ∀ N : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval),
        N.image \ W.space '' modelBox = TotalSpace.proj '' outsideBox W N := fun N => by
      ext p
      exact ⟨fun ⟨⟨z, hz, e⟩, hp⟩ => ⟨z, ⟨hz, e ▸ hp⟩, e⟩,
        fun ⟨z, ⟨hz, hb⟩, e⟩ => ⟨⟨z, hz, e⟩, e ▸ hb⟩⟩
    rw [himg, himg, hout]

variable {K : Type*} [Field K] {A : Kˣ} {r : ℕ}

include hc in
/-- A skein of the collar with the colour `r - 1` on a component is zero in the state space. -/
lemma collarVector_threadEach_eq_zero (hr : 2 ≤ r) (hA : orderOf (A ^ 4) = r) (hrK : (r : K) ≠ 0)
    (G : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval))
    (Q : Fin G.numComponents → Polynomial K) (i : Fin G.numComponents)
    (hQ : Q i = Polynomial.Chebyshev.S K ((r : ℤ) - 1)) :
    collarVector hc K A (SkeinModule.threadEach (thickeningOrientation o) A G Q) = 0 := by
  rw [collarVector, LinearMap.comp_apply,
    ← SkeinModule.threadEach_map G Q hc.contMDiff hc.injective hc.isOrientationPreserving]
  exact BHMVPlanar.mkQ_threadEach_eq_zero hr hA hrK
    (G.map hc.contMDiff hc.injective hc.isOrientationPreserving.injective_mfderiv) Q i hQ

/-- In a positive band `r - 1` or more straight strands reduce to two fewer. -/
theorem collarVector_mem_of_isStraightAt (hE : finrank ℝ E = 2) (hr : 3 ≤ r)
    (hA : orderOf (A ^ 4) = r) (hrK : (r : K) ≠ 0) (he : IsAnnularBand I e)
    (hpos : PreservesOrientationAt (standardOrientation 3) (thickeningOrientation o)
      (productChart e) 0)
    (hL : L.IsFlat) {n : ℕ} {x : Fin n → ℝ} (hx : StrictMono x) (hx1 : ∀ j, |x j| < 1 / 4)
    (hst : L.IsStraightAt e x) (hn : r - 1 ≤ n) {V : Submodule K (bhmvStateSpace K A genera)}
    (hV : ∀ (K' : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)) (k : ℕ) (y : Fin k → ℝ),
      K'.IsFlat → k + 2 = n → Injective y → (∀ j, |y j| < 1 / 2) → K'.IsStraightAt e y →
      (∀ z ∉ range e, z ∈ K'.shadow ↔ z ∈ L.shadow) → collarSigns c K' = collarSigns c L →
      collarVector hc K A (SkeinModule.mk _ K A K') ∈ V) :
    collarVector hc K A (SkeinModule.mk _ K A L) ∈ V := by
  classical
  have : SecondCountableTopology (F × openUnitInterval) :=
    hc.isOpenEmbedding.isInducing.secondCountableTopology
  have hps := isIntervalBundleWithZeroSection_prod I F
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  simp only [add_tsub_cancel_right] at hn
  -- an interval about the first `m` strands
  obtain ⟨b, hb, hb', hbm⟩ : ∃ b, -(1 / 4) < b ∧ b ≤ 1 / 4 ∧ ∀ j, x j < b ↔ (j : ℕ) < m := by
    rcases hn.eq_or_lt with rfl | hlt
    · exact ⟨1 / 4, by norm_num, le_rfl, fun j =>
        iff_of_true (abs_lt.1 (hx1 j)).2 j.2⟩
    · set j₀ : Fin n := ⟨m - 1, by omega⟩
      set j₁ : Fin n := ⟨m, hlt⟩
      have h01 : x j₀ < x j₁ := hx (by simp [j₀, j₁, Fin.lt_def]; omega)
      have h0 := abs_lt.1 (hx1 j₀)
      have h1 := abs_lt.1 (hx1 j₁)
      refine ⟨(x j₀ + x j₁) / 2, by linarith, by linarith, fun j => ⟨fun h => ?_, fun h => ?_⟩⟩
      · by_contra hj
        linarith [hx.monotone (show j₁ ≤ j from not_lt.1 hj)]
      · linarith [hx.monotone (show j ≤ j₀ from Fin.le_def.2 (by simp [j₀]; omega))]
  obtain ⟨f, x', hf, hf', hfr, hx's, hfx⟩ := Skein.BoxAlgebra.exists_squeeze hb
    (by norm_num : (0 : ℝ) < 1 / 16) (fun i : Fin m => x (Fin.castLE hn i)) fun i =>
      ⟨(abs_lt.1 (hx1 _)).1, (hbm _).2 i.2⟩
  have hfmono := strictMono_of_deriv_pos hf'
  have hfr' : ∀ t, |f t| < 1 / 4 := fun t => abs_lt.2 ⟨(hfr t).1, (hfr t).2.trans_le hb'⟩
  have hx'm : StrictMono x' := fun i j h => hfmono.lt_iff_lt.1 (by
    rw [hfx, hfx]; exact hx (Fin.strictMono_castLE hn h))
  obtain ⟨W, hWb, hWs⟩ := he.exists_window hE hpos hf hf'
    fun t => (hfr' t).trans (by norm_num)
  have hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (e ∘ Prod.map f bandLevel) :=
    he.contMDiff.comp (hf.prodMap contDiff_bandLevel).contMDiff
  obtain ⟨L₀, hiso, hsup⟩ := hL.exists_isIsotopic_support_eq middleHeight one_pos
  obtain ⟨hflat₀, hsh₀, -⟩ := FramedLink.isFlat_of_support_eq one_pos hsup
  rw [← hsh₀] at hsup
  have hst₀ : L₀.IsStraightAt e x := fun t s hs => hsh₀ ▸ hst t s hs
  have hsel : ∀ j, x j ∈ range f → ∃ i, f (x' i) = x j := fun j ⟨t, ht⟩ =>
    ⟨⟨j, (hbm j).1 (ht ▸ (hfr t).2)⟩, hfx _⟩
  have hrow₀ : IsFlatOver W L₀ (rowLines x') := by
    convert hWb ▸
      isFlatOver_of_support_eq (framed_flatPt_eq_liftPoint (hWb.symm ▸ hWs :)) hsup using 1
    symm
    ext z
    rw [mem_preimage]
    refine (hst₀ (f z.1) _ (abs_bandLevel_lt z.2).le).trans ⟨?_, ?_⟩
    · rintro ⟨j, k, hk⟩
      have h := he.eq_of_apply_eq (p := (f z.1, 0)) (q := (x j, 0))
        (by rw [hk, he.apply_add_int]) ((hfr' _).trans (by norm_num))
        ((hx1 j).trans (by norm_num))
      obtain ⟨i, hi⟩ := hsel j ⟨z.1, congrArg Prod.fst h⟩
      exact ⟨i, hfmono.injective (by rw [hi]; exact congrArg Prod.fst h)⟩
    · rintro ⟨i, hi⟩
      exact ⟨Fin.castLE hn i, 0, by rw [hi, hfx]; simp⟩
  have hrow := hrow₀.isFlatRow hflat₀.isRegularShadow
    (fun i => (hx's i).trans (by norm_num)) hx'm
  -- the algebra of the row
  set δ : K := -(A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2 with hδA
  have hδ : δ ≠ 0 := fun h0 => by
    have h4 : (A : K) ^ 4 = -1 := by
      rw [hδA, Units.val_inv_eq_inv_val] at h0
      field_simp at h0
      linear_combination -h0
    have h8 : (A ^ 4) ^ 2 = 1 := Units.ext (by push_cast; rw [h4]; ring)
    have := hA ▸ Nat.le_of_dvd two_pos (orderOf_dvd_of_pow_eq_one h8)
    omega
  obtain ⟨val, hval⟩ := hrow.exists_isRowValue (A := A) (δ := δ) hE hps hδA hδ
  obtain ⟨ℓ, hℓ, hthread⟩ := Skein.BoxAlgebra.exists_loopThreading (δ := δ)
    (o := thickeningOrientation o) A hps.isLineFibred hx'm hx's
  obtain ⟨G, i, Q, hQ, hG⟩ := hthread W _ hrow val hval
    (Polynomial.Chebyshev.S K (((m + 1 : ℕ) : ℤ) - 1))
  set z := Polynomial.aeval ℓ (Polynomial.Chebyshev.S K (((m + 1 : ℕ) : ℤ) - 1))
  have hzero : collarVector hc K A (val z) = 0 :=
    hG ▸ collarVector_threadEach_eq_zero hc (by omega) hA hrK G Q i hQ
  have hid : TL.idCoeff z ≠ 0 := by
    let Ψ : TemperleyLieb δ m →ₐ[K] K :=
      AlgHom.ofLinearMap TL.idCoeff TL.idCoeff_one TL.idCoeff_mul
    rw [show TL.idCoeff z = Ψ z from rfl, ← Polynomial.aeval_algHom_apply,
      show Ψ ℓ = loopEigen A m from hℓ, Polynomial.coe_aeval_eq_eval]
    exact BHMVPlanar.eval_S_loopEigen_ne_zero (by omega) hA hrK
  set q := collarVector hc K A
  have hlow : ∀ D : PlanarMatching m m, D ≠ PlanarMatching.id m →
      q (val (TL.diagram δ D)) ∈ V := fun D hD => by
    obtain ⟨d, L', K', k, y, hreal, hiso', hK', hk, hy, hy2, hKst, hKout, hKsign⟩ :=
      exists_isStraightAt_of_realises_ne_id hc he hf hfr' hWb hWs hsup hx.injective hx1 hst₀
        hfmono (fun i => ⟨_, hfx i⟩) hsel hrow hD
    have h := hV K' k y hK' hk hy hy2 hKst (fun z hz => by rw [hKout z hz, hsh₀])
      (hKsign.trans (collarSigns_eq_of_isIsotopic hc hiso).symm)
    rw [← SkeinModule.mk_eq_mk_of_isIsotopic hiso', hval D d L' hreal, map_smul] at h
    exact (Submodule.smul_mem_iff _ (pow_ne_zero d hδ)).1 h
  have h₁ : SkeinModule.mk _ K A L = val (TL.diagram δ (PlanarMatching.id m)) := by
    rw [SkeinModule.mk_eq_mk_of_isIsotopic hiso,
      hval _ 0 L₀ (hrow₀.realises (Skein.BoxAlgebra.isPlanarTangle_segments hx'm.injective
        (by norm_num : (-1 : ℝ) < 1)) (fun z hz => ?_) (fun z hz => ?_) rfl), pow_zero, one_smul]
    · obtain ⟨-, i, hi⟩ := Skein.BoxAlgebra.mem_segments.1 hz
      exact hi ▸ (hx's i).trans (by norm_num)
    · rw [Skein.BoxAlgebra.mem_segments]
      exact ⟨fun h => ⟨abs_le.1 hz.2.le, h⟩, fun h => h.2⟩
  rw [h₁]
  have hsum := congrArg (q ∘ₗ val) ((TL.basis δ m m).sum_repr z)
  rw [map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (PlanarMatching.id m)),
    LinearMap.comp_apply q val z, hzero, add_eq_zero_iff_eq_neg] at hsum
  simp only [map_smul, LinearMap.comp_apply, TL.basis_apply] at hsum
  refine (Submodule.smul_mem_iff V hid).1 ?_
  rw [show TL.idCoeff z = (TL.basis δ m m).repr z (PlanarMatching.id m) from rfl, hsum]
  exact neg_mem (sum_mem fun D hD => V.smul_mem _ (hlow D (Finset.ne_of_mem_erase hD)))

variable {P : SimpleDiagram I F} {β : Fin P.numComponents → ℝ × ℝ → F}

/-- **Too many crossings.** When `A ^ 4` has order `r`, a transversal flat diagram crossing a
curve at least `r - 1` times is a combination of those with fewer crossings with it, the same with
the others and the same signs. -/
theorem FramedLink.IsTransverseFlat.collarVector_mem_crossingSpan_of_le (hE : finrank ℝ E = 2)
    (hr : 3 ≤ r) (hA : orderOf (A ^ 4) = r) (hrK : (r : K) ≠ 0)
    (hb : ∀ j, IsAnnularBand I (β j)) (hcore : ∀ j t, β j (t, 0) = P.component j t)
    (hdis : Pairwise (Disjoint on fun j => range (β j))) (hL : L.IsTransverseFlat P)
    {i : Fin P.numComponents} (hi : r - 1 ≤ crossingNumbers P L i) :
    collarVector hc K A (SkeinModule.mk _ K A L) ∈
      crossingSpan hc K A P (collarSigns c L) fun m => m i < crossingNumbers P L i ∧
        ∀ j ≠ i, m j = crossingNumbers P L j := by
  set n := crossingNumbers P L
  set x : ∀ j, Fin (n j) → ℝ := fun j l => (l : ℝ) / (8 * (n j + 1))
  have hx : ∀ j, StrictMono (x j) := fun j p q h =>
    div_lt_div_of_pos_right (Nat.cast_lt.2 h) (by positivity)
  have hx1 : ∀ j l, |x j l| < 1 / 4 := fun j l => by
    rw [abs_of_nonneg (by positivity), div_lt_iff₀ (by positivity)]
    have : (l : ℝ) < n j := Nat.cast_lt.2 l.2
    linarith
  obtain ⟨L', hiso, hL', hn, hst⟩ := hL.exists_isStraightAt hb hcore hdis x hx hx1
  rw [SkeinModule.mk_eq_mk_of_isIsotopic hiso, collarSigns_eq_of_isIsotopic hc hiso]
  have hV : ∀ (K' : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)) (k : ℕ) (y : Fin k → ℝ),
      K'.IsFlat → k + 2 = n i → Injective y → (∀ j, |y j| < 1 / 2) → K'.IsStraightAt (β i) y →
      (∀ z ∉ range (β i), z ∈ K'.shadow ↔ z ∈ L'.shadow) →
      collarSigns c K' = collarSigns c L' →
      collarVector hc K A (SkeinModule.mk _ K A K') ∈
        crossingSpan hc K A P (collarSigns c L') fun m => m i < n i ∧ ∀ j ≠ i, m j = n j := by
    intro K' k y hK' hk hy hy2 hKst hout hsign
    have hsame : ∀ j ≠ i, K'.IsStraightAt (β j) (x j) := fun j hj t s hs => by
      rw [hout _ (disjoint_left.1 (hdis hj) ⟨(t, s), rfl⟩)]
      exact hst j t s hs
    refine collarVector_mk_mem_crossingSpan hc ⟨hK', fun j => ?_⟩ hsign ⟨?_, fun j hj => ?_⟩
    · by_cases hj : j = i
      · subst hj; exact hK'.isShadowTransverse_of_isStraightAt (hb j) (hcore j) hKst
      · exact hK'.isShadowTransverse_of_isStraightAt (hb j) (hcore j) (hsame j hj)
    · show (K'.shadow ∩ _).ncard < n i
      rw [hKst.ncard_inter (hb i) (hcore i) hy2 hy]
      omega
    · exact (hsame j hj).ncard_inter (hb j) (hcore j) (fun l => (hx1 j l).trans (by norm_num))
        (hx j).injective
  rcases preservesOrientationAt_productChart_or (hb i).contMDiff
      (fun z => ((hb i).bijective_mfderiv z).1) hE o with hpos | hpos
  · exact collarVector_mem_of_isStraightAt hc hE hr hA hrK (hb i) hpos hL'.1 (hx i) (hx1 i) (hst i)
      hi hV
  · set e := β i ∘ planeMirror
    have he : IsAnnularBand I e := (hb i).comp_planeMirror
    have hrange : range e = range (β i) := planeMirror.surjective.range_comp _
    refine collarVector_mem_of_isStraightAt hc hE hr hA hrK he hpos hL'.1
      (x := fun l => -x i l.rev) (fun p q h => neg_lt_neg (hx i (Fin.rev_lt_rev.2 h)))
      (fun l => by rw [abs_neg]; exact hx1 i _) ((hst i).mirror.reindex Fin.revPerm) hi ?_
    intro K' k y hK' hk hy hy2 hKst hout hsign
    refine hV K' k (fun l => -y l) hK' hk (neg_injective.comp hy)
      (fun l => by rw [abs_neg]; exact hy2 l) ?_ (hrange ▸ hout) hsign
    have h := hKst.mirror
    rwa [show e ∘ planeMirror = β i from funext fun z => by simp [e]] at h

/-- The fourth power of a primitive root of odd order has the same order. -/
lemma orderOf_pow_four_of_isPrimitiveRoot {M : Type*} [CommMonoid M] {u : Mˣ} {N : ℕ} (hN : Odd N)
    (hu : IsPrimitiveRoot (u : M) N) : orderOf (u ^ 4) = N := by
  have h := (IsPrimitiveRoot.coe_units_iff.1 hu).eq_orderOf
  rw [Nat.Coprime.orderOf_pow (by
    rw [← h]; exact Nat.Coprime.pow_right 2 (Nat.coprime_two_right.2 hN)), ← h]

/-- At a primitive root of odd order `N` a transversal flat diagram of even class with `N - 1` or
more crossings with a curve is a combination of diagrams with fewer crossings. -/
theorem collarVector_mem_crossingSpan_of_le_crossingNumbers (hE : finrank ℝ E = 2) {N : ℕ}
    (hN : Odd N) (hN3 : 3 ≤ N) (hA : IsPrimitiveRoot (A : K) N)
    (hb : ∀ j, IsAnnularBand I (β j)) (hcore : ∀ j t, β j (t, 0) = P.component j t)
    (hdis : Pairwise (Disjoint on fun j => range (β j))) (i : Fin P.numComponents)
    (hL : L.IsTransverseFlat P) (hσ : collarSigns c L = 1) (hi : N - 1 ≤ crossingNumbers P L i) :
    collarVector hc K A (SkeinModule.mk _ K A L) ∈
      crossingSpan hc K A P 1 (· < crossingNumbers P L) := by
  have hord : orderOf (A ^ 4) = N := orderOf_pow_four_of_isPrimitiveRoot hN hA
  have hNK : (N : K) ≠ 0 := by
    have : NeZero N := ⟨by omega⟩
    exact (hA.neZero').out
  have h := hL.collarVector_mem_crossingSpan_of_le hc hE hN3 hord hNK hb hcore hdis hi
  rw [hσ] at h
  refine crossingSpan_mono hc (fun m hm => Pi.lt_def.2 ⟨fun j => ?_, i, hm.1⟩) h
  by_cases hj : j = i
  · exact hj ▸ hm.1.le
  · exact (hm.2 j hj).le

end Canon

end
