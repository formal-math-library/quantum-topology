import Canon.Other.Proofs.Lemmas.Manifold.Disc.Morse
import Canon.Other.Proofs.Lemmas.TQFT.Surface.CutLevel
import Canon.Other.Proofs.Lemmas.TQFT.Surface.PieceGlue

/-!
# Cutting a surface bordism along levels of a Morse function

Between two cut levels of a standard Morse function lies a slab, which is a bordism on which the
rescaled function is standard again. Neighbouring slabs compose to the slab they fill, and the
slab between the two ends is the bordism itself.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Canon.TQFT

open Canon.Manifold

variable {X Y A B C : ClosedOrientedManifold 1} {W : Bordism X Y} {f : W.carrier → ℝ}
  {a b c : ℝ}

/-- A piece of `W` is the slab between two cut levels: it is the set of points with value between
them, its zero sections are the two levels, and its collars have the germs of the two charts. -/
structure IsSlab (P : W.Piece A B) (l₀ : CutLevel W f A a) (l₁ : CutLevel W f B b) : Prop where
  carrier_eq : P.carrier = f ⁻¹' Icc a b
  level_left : f ⁻¹' {a} = P.inMap '' {p | p.2 = 0}
  level_right : f ⁻¹' {b} = P.outMap '' {p | p.2 = 0}
  inMap_eq : ∀ x, P.inMap =ᶠ[𝓝 (x, 0)] fun p ↦ l₀.chart (p.1, a + halfLineCoord p.2)
  outMap_eq : ∀ y, P.outMap =ᶠ[𝓝 (y, 0)] fun p ↦ l₁.chart (p.1, b - halfLineCoord p.2)

/-- An open embedding into a subset corestricts to any smaller subset containing its range. -/
theorem isOpenEmbedding_mk_of_subset {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {S T : Set β} {g : α → β} (hST : S ⊆ T) (hg : ∀ p, g p ∈ S)
    (h : IsOpenEmbedding fun p ↦ (⟨g p, hST (hg p)⟩ : T)) :
    IsOpenEmbedding fun p ↦ (⟨g p, hg p⟩ : S) := by
  refine ⟨(IsEmbedding.of_comp_iff (g := Set.inclusion hST)
    (IsEmbedding.inclusion hST)).1 h.isEmbedding, ?_⟩
  convert h.isOpen_range.preimage (continuous_inclusion hST) using 1
  ext w
  exact ⟨fun ⟨p, hp⟩ ↦ ⟨p, congrArg (Set.inclusion hST) hp⟩,
    fun ⟨p, hp⟩ ↦ ⟨p, Set.inclusion_injective hST hp⟩⟩

/-- The piece bounded by a climbing and a descending collar. -/
def piece (hf : IsAdaptedMorseFunction (collarModel 1) f W.inBoundary W.outBoundary)
    {m : ℝ} (lo : LowerEnd W f A a m) (hi : UpperEnd W f B b m) (h0 : 0 ≤ a) (ham : a < m)
    (hmb : m < b) (h1 : b ≤ 1) : W.Piece A B where
  carrier := f ⁻¹' Icc a b
  inMap := lo.map
  outMap := hi.map
  isCompact_carrier := (isClosed_Icc.preimage hf.isMorse.1.continuous).isCompact
  inMap_mem p := ⟨(lo.map_mem p).1, ((lo.map_mem p).2.trans hmb).le⟩
  outMap_mem p := ⟨(ham.trans (hi.map_mem p).1).le, (hi.map_mem p).2⟩
  isOpenEmbedding_inMap := isOpenEmbedding_mk_of_subset (preimage_mono Icc_subset_Ici_self)
    (fun p ↦ ⟨(lo.map_mem p).1, ((lo.map_mem p).2.trans hmb).le⟩) lo.isOpenEmbedding_map
  isOpenEmbedding_outMap := isOpenEmbedding_mk_of_subset (preimage_mono Icc_subset_Iic_self)
    (fun p ↦ ⟨(ham.trans (hi.map_mem p).1).le, (hi.map_mem p).2⟩) hi.isOpenEmbedding_map
  contMDiff_inMap := lo.contMDiff_map
  contMDiff_outMap := hi.contMDiff_map
  isLocalDiffeomorphAt_inMap := lo.isLocalDiffeomorphAt_map
  isLocalDiffeomorphAt_outMap := hi.isLocalDiffeomorphAt_map
  isOrientationPreserving_inMap := lo.isOrientationPreserving_map
  isOrientationReversing_outMap := hi.isOrientationReversing_map
  disjoint_maps := by
    rw [disjoint_left]
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    exact ((lo.map_mem p).2.trans (hi.map_mem q).1).ne (congrArg f hq).symm
  isOpen_inner := by
    show IsOpen (f ⁻¹' Icc a b \ (lo.map '' {p | p.2 = 0} ∪ hi.map '' {p | p.2 = 0}))
    convert (isOpen_Ioo (a := a) (b := b)).preimage hf.isMorse.1.continuous using 1
    ext w
    refine ⟨fun ⟨hw, hz⟩ ↦ ⟨hw.1.lt_of_ne fun h ↦ hz (.inl (lo.level_subset h.symm)),
      hw.2.lt_of_ne fun h ↦ hz (.inr (hi.level_subset h))⟩, fun hw ↦ ⟨⟨hw.1.le, hw.2.le⟩, ?_⟩⟩
    rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    exacts [hw.1.ne' ((lo.map_eq_iff p).2 hp), hw.2.ne ((hi.map_eq_iff p).2 hp)]
  isInteriorPoint w hw := by
    refine (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).2 fun h ↦ ?_
    rcases (hf.boundary_eq.le h : w ∈ W.inBoundary ∪ W.outBoundary) with h | h
    · have h' : f w = 0 := hf.preimage_zero.ge h
      have : f w = a := le_antisymm (h' ▸ h0) hw.1.1
      exact hw.2 (.inl (lo.level_subset this))
    · have h' : f w = 1 := hf.preimage_one.ge h
      have : f w = b := le_antisymm hw.1.2 (h' ▸ h1)
      exact hw.2 (.inr (hi.level_subset this))

/-- Between two cut levels there is a slab. -/
theorem exists_isSlab (hf : IsAdaptedMorseFunction (collarModel 1) f W.inBoundary W.outBoundary)
    (l₀ : CutLevel W f A a) (l₁ : CutLevel W f B b) (hab : a < b) :
    ∃ P : W.Piece A B, IsSlab P l₀ l₁ := by
  obtain ⟨lo, hlo⟩ := l₀.exists_lowerEnd (hab.trans_le l₁.mem_Icc.2) ((a + b) / 2) (by linarith)
  obtain ⟨hi, hhi⟩ := l₁.exists_upperEnd (l₀.mem_Icc.1.trans_lt hab) ((a + b) / 2) (by linarith)
  refine ⟨piece hf lo hi l₀.mem_Icc.1 (by linarith) (by linarith) l₁.mem_Icc.2,
    ⟨rfl, ?_, ?_, hlo, hhi⟩⟩
  · exact Subset.antisymm lo.level_subset (image_subset_iff.2 fun p hp ↦ (lo.map_eq_iff p).2 hp)
  · exact Subset.antisymm hi.level_subset (image_subset_iff.2 fun p hp ↦ (hi.map_eq_iff p).2 hp)

namespace IsSlab

variable {P : W.Piece A B} {l₀ : CutLevel W f A a} {l₁ : CutLevel W f B b}

/-- The values on a slab. -/
theorem val_mem_Icc (h : IsSlab P l₀ l₁) (q : P.Space) : f (P.val q) ∈ Icc a b :=
  h.carrier_eq.le (P.val_mem q)

/-- The inner points of a slab are those with value strictly between the levels. -/
theorem mem_inner_iff (h : IsSlab P l₀ l₁) {w : W.carrier} :
    w ∈ P.inner ↔ f w ∈ Ioo a b := by
  show w ∈ P.carrier \ (P.inMap '' {p | p.2 = 0} ∪ P.outMap '' {p | p.2 = 0}) ↔ _
  rw [← h.level_left, ← h.level_right, h.carrier_eq]
  constructor
  · rintro ⟨hw, hn⟩
    exact ⟨hw.1.lt_of_ne fun e ↦ hn (.inl e.symm), hw.2.lt_of_ne fun e ↦ hn (.inr e)⟩
  · intro hw
    refine ⟨⟨hw.1.le, hw.2.le⟩, ?_⟩
    rintro (e | e)
    exacts [hw.1.ne' e, hw.2.ne e]

/-- A slab is homeomorphic to the set of points with values between the levels. -/
def homeomorph (h : IsSlab P l₀ l₁) : P.toBordism.carrier ≃ₜ f ⁻¹' Icc a b :=
  P.homeomorphCarrier.trans (Homeomorph.setCongr h.carrier_eq)

/-- Neighbouring slabs compose to the slab they fill. -/
theorem isEquivalent_comp {Q : W.Piece B C} {R : W.Piece A C} {l₂ : CutLevel W f C c}
    (hP : IsSlab P l₀ l₁) (hQ : IsSlab Q l₁ l₂) (hR : IsSlab R l₀ l₂) (hab : a < b)
    (hbc : b < c) : Bordism.IsEquivalent (P.toBordism.comp Q.toBordism) R.toBordism := by
  have hzero : ∀ y, P.outMap (y, 0) = Q.inMap (y, 0) := fun y ↦ by
    rw [(hP.outMap_eq y).self_of_nhds, (hQ.inMap_eq y).self_of_nhds]
    simp
  refine CollaredPiece.isEquivalent_comp ?_ ?_ hzero (fun y ↦ ?_)
    (fun x ↦ (hP.inMap_eq x).trans (hR.inMap_eq x).symm)
    fun z ↦ (hQ.outMap_eq z).trans (hR.outMap_eq z).symm
  · rw [hR.carrier_eq, hP.carrier_eq, hQ.carrier_eq, ← preimage_union,
      Icc_union_Icc_eq_Icc hab.le hbc.le]
  · intro w hw
    rw [hP.carrier_eq, hQ.carrier_eq] at hw
    exact hP.level_right.le (le_antisymm hw.1.2 hw.2.1 : f w = b)
  · have hb : b ∈ Ioo (0 : ℝ) 1 :=
      ⟨l₀.mem_Icc.1.trans_lt hab, hbc.trans_le l₂.mem_Icc.2⟩
    have hg : IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ)) (collarModel 1) ∞
        (fun p : B.carrier × ℝ ↦ l₁.chart (p.1, b + p.2)) (y, 0) :=
      (((Diffeomorph.refl (𝓡 1) B.carrier ∞).isLocalDiffeomorph y).prodMap
        (isLocalDiffeomorphAt_line (g := fun r : ℝ ↦ b + r) (contDiff_const.add contDiff_id)
          (fun r ↦ by simp) 0)).comp (K := collarModel 1) (P := W.carrier)
        (by simpa using l₁.isLocalDiffeomorphAt_chart hb y)
    refine hg.congr_of_eventuallyEq ?_
    have hm : ∀ s : ℝ → ℝ, Continuous s → s 0 = 0 →
        Tendsto (fun p : B.carrier × ℝ ↦ (p.1, halfLineMk (s p.2))) (𝓝 (y, 0)) (𝓝 (y, 0)) :=
      fun s hs h0 ↦ by
        have h := (continuous_fst.prodMk (continuous_halfLineMk.comp
          (hs.comp continuous_snd))).tendsto ((y, 0) : B.carrier × ℝ)
        simpa [h0, halfLineMk_of_nonpos] using h
    filter_upwards [(hm _ continuous_neg neg_zero).eventually (hP.outMap_eq y),
      (hm _ continuous_id rfl).eventually (hQ.inMap_eq y)] with p hp hq
    unfold SmoothPiece.seamMap
    split_ifs with hs
    · rw [hp, halfLineCoord_mk, max_eq_left (neg_nonneg.2 hs), sub_neg_eq_add]
    · rw [show halfLineMk p.2 = halfLineMk (id p.2) from rfl, hq, halfLineCoord_mk]
      simp [le_of_lt (not_le.1 hs)]

/-- The slab between the two ends is the bordism. -/
theorem isEquivalent_self {hf : IsStandardMorse W f} {P : W.Piece X Y}
    (h : IsSlab P (CutLevel.bottom hf) (CutLevel.top hf)) :
    Bordism.IsEquivalent P.toBordism W := by
  refine P.isEquivalent_of_univ (h.carrier_eq.trans (eq_univ_of_forall hf.adapted.mem_Icc))
    (fun x ↦ (h.inMap_eq x).trans (Eventually.of_forall fun p ↦ ?_))
    fun y ↦ (h.outMap_eq y).trans (Eventually.of_forall fun p ↦ ?_)
  · show W.inCollar (p.1, halfLineMk (0 + halfLineCoord p.2)) = _
    simp
  · show W.outCollar (p.1, halfLineMk (1 - (1 - halfLineCoord p.2))) = _
    simp

end IsSlab

/-! ### The rescaled function -/

/-- The change of value that turns `[a, b]` into `[0, 1]`: a translation below `a + ε`, another
above `a + 2ε`. -/
def slabScale (a b ε s : ℝ) : ℝ :=
  s - a + (1 - (b - a)) * Real.smoothTransition ((s - a - ε) / ε)

theorem slabScale_of_le {ε s : ℝ} (hε : 0 < ε) (hs : s ≤ a + ε) : slabScale a b ε s = s - a := by
  rw [slabScale, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le), mul_zero, add_zero]

theorem slabScale_of_ge {ε s : ℝ} (hε : 0 < ε) (hs : a + 2 * ε ≤ s) :
    slabScale a b ε s = s - b + 1 := by
  rw [slabScale, Real.smoothTransition.one_of_one_le ((one_le_div hε).2 (by linarith))]
  ring

theorem contDiff_slabScale (a b ε : ℝ) : ContDiff ℝ ∞ (slabScale a b ε) :=
  (contDiff_id.sub contDiff_const).add
    (contDiff_const.mul (Real.smoothTransition.contDiff.comp (by fun_prop)))

theorem deriv_slabScale_pos {ε : ℝ} (hε : 0 < ε) (hab : b - a ≤ 1) (s : ℝ) :
    0 < deriv (slabScale a b ε) s := by
  have hT : HasDerivAt Real.smoothTransition
      (deriv Real.smoothTransition ((s - a - ε) / ε)) ((s - a - ε) / ε) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num) _).hasDerivAt
  have hmain : HasDerivAt (slabScale a b ε)
      (1 + (1 - (b - a)) * (deriv Real.smoothTransition ((s - a - ε) / ε) * (1 / ε))) s :=
    ((hasDerivAt_id s).sub_const a).add
      ((hT.comp s ((((hasDerivAt_id s).sub_const a).sub_const ε).div_const ε)).const_mul
        (1 - (b - a)))
  rw [hmain.deriv]
  have : 0 ≤ deriv Real.smoothTransition ((s - a - ε) / ε) :=
    Real.smoothTransition.monotone.deriv_nonneg
  have h1 : 0 ≤ 1 - (b - a) := by linarith
  positivity

theorem strictMono_slabScale {ε : ℝ} (hε : 0 < ε) (hab : b - a ≤ 1) :
    StrictMono (slabScale a b ε) :=
  strictMono_of_deriv_pos (deriv_slabScale_pos hε hab)

/-- A constant added to a function does not change non-degenerate critical points. -/
theorem isNondegenerateCriticalPoint_congr_add {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] {f g : M → ℝ} {z : M} {r : ℝ} (h : g =ᶠ[𝓝 z] fun w ↦ f w + r)
    (hz : IsNondegenerateCriticalPoint I f z) : IsNondegenerateCriticalPoint I g z := by
  obtain ⟨hi, hd, ⟨hfd, hf0⟩, hn⟩ := hz
  have hg2 : ContMDiffAt I 𝓘(ℝ, ℝ) 2 g z :=
    (((contDiff_id (𝕜 := ℝ) (E := ℝ) (n := 2)).add contDiff_const).contMDiff.contMDiffAt.comp z
      hd).congr_of_eventuallyEq h
  have hev : g ∘ (extChartAt I z).symm =ᶠ[𝓝 (extChartAt I z z)]
      fun p ↦ (f ∘ (extChartAt I z).symm) p + r := by
    have hc := (continuousAt_extChartAt_symm (I := I) z).tendsto
    rw [extChartAt_to_inv] at hc
    exact h.comp_tendsto hc
  refine ⟨hi, hg2, ?_, fun u hu ↦ hn u fun v ↦ ?_⟩
  · rw [isCriticalPoint_iff_fderiv_eq_zero hi (hg2.mdifferentiableAt (by simp)), hev.fderiv_eq,
      fderiv_add_const]
    exact (isCriticalPoint_iff_fderiv_eq_zero hi hfd).1 ⟨hfd, hf0⟩
  · refine Eq.trans ?_ (hu v)
    have he : fderiv ℝ (fun p ↦ (f ∘ (extChartAt I z).symm) p + r) =
        fderiv ℝ (f ∘ (extChartAt I z).symm) := funext fun p ↦ fderiv_add_const r
    rw [chartHessian, chartHessian, hev.fderiv.fderiv_eq, he]

/-- Following a function by a map of the line with positive derivative keeps its critical
points. -/
theorem isCriticalPoint_comp_line_iff {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} {g : ℝ → ℝ} {z : M} (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f z)
    (hg : DifferentiableAt ℝ g (f z)) (hd : deriv g (f z) ≠ 0) :
    IsCriticalPoint I (g ∘ f) z ↔ IsCriticalPoint I f z := by
  have hc := mfderiv_comp z hg.mdifferentiableAt hf
  refine ⟨fun h ↦ ⟨hf, ?_⟩, fun h ↦ ⟨hg.mdifferentiableAt.comp z hf, ?_⟩⟩
  · refine ContinuousLinearMap.ext fun v ↦ ?_
    have hv := (DFunLike.congr_fun hc v).symm.trans (DFunLike.congr_fun h.2 v)
    rw [mfderiv_eq_fderiv] at hv
    change fderiv ℝ g (f z) (mfderiv I 𝓘(ℝ, ℝ) f z v) = (0 : ℝ) at hv
    have key : ∀ x : ℝ, fderiv ℝ g (f z) x = 0 → x = 0 := fun x hx ↦ by
      rw [fderiv_eq_smul_deriv, smul_eq_mul] at hx
      exact (mul_eq_zero.1 hx).resolve_right hd
    exact key _ hv
  · rw [hc, h.2, ContinuousLinearMap.comp_zero]

/-- The critical points of the rescaled function on a piece are those of `f` there. -/
theorem isCriticalPoint_slabScale_iff {ε : ℝ} (hf : IsStandardMorse W f) (P : W.Piece A B)
    (hε : 0 < ε) (hab : b - a ≤ 1) {q : P.toBordism.carrier} :
    IsCriticalPoint (collarModel 1) (slabScale a b ε ∘ f ∘ P.val) q ↔
      IsCriticalPoint (collarModel 1) f (P.val q) :=
  (isCriticalPoint_comp_line_iff (f := f ∘ P.val)
    ((hf.adapted.isMorse.1.comp P.contMDiff_val).mdifferentiableAt (by simp))
    ((contDiff_slabScale a b ε).differentiable (by simp) _)
        (deriv_slabScale_pos hε hab _).ne').trans
    (P.isCriticalPoint_comp_val_iff hf.adapted.isMorse.1)

namespace IsSlab

variable {P : W.Piece A B} {l₀ : CutLevel W f A a} {l₁ : CutLevel W f B b} {ε : ℝ}

/-- The rescaled function on a slab is standard, if all critical values in the slab are interior
and lie above the part where the scale bends. -/
theorem isStandardMorse (hf : IsStandardMorse W f) (h : IsSlab P l₀ l₁) (hε : 0 < ε)
    (hεb : a + 2 * ε < b)
    (hcrit : ∀ z, IsCriticalPoint (collarModel 1) f z → f z ∈ Icc a b →
      a + 2 * ε < f z ∧ f z < b) :
    IsStandardMorse P.toBordism (slabScale a b ε ∘ f ∘ P.val) := by
  have hab : b - a ≤ 1 := by linarith [l₀.mem_Icc.1, l₁.mem_Icc.2]
  have hga : slabScale a b ε a = 0 := by rw [slabScale_of_le hε (by linarith), sub_self]
  have hgb : slabScale a b ε b = 1 := by rw [slabScale_of_ge hε hεb.le]; ring
  have hmono := strictMono_slabScale (a := a) (b := b) hε hab
  have hcq : ∀ {q : P.toBordism.carrier},
      IsCriticalPoint (collarModel 1) (slabScale a b ε ∘ f ∘ P.val) q →
      IsCriticalPoint (collarModel 1) f (P.val q) ∧ a + 2 * ε < f (P.val q) ∧ f (P.val q) < b :=
    fun {q} hq ↦
      ⟨(isCriticalPoint_slabScale_iff hf P hε hab).1 hq,
        hcrit _ ((isCriticalPoint_slabScale_iff hf P hε hab).1 hq) (h.val_mem_Icc q)⟩
  have hshift : ∀ {q : P.toBordism.carrier}, a + 2 * ε < f (P.val q) →
      slabScale a b ε ∘ f ∘ P.val =ᶠ[𝓝 q] fun w ↦ (f ∘ P.val) w + (1 - b) := fun {q} hq ↦ by
    filter_upwards [(hf.adapted.isMorse.1.continuous.comp P.continuous_val).continuousAt
      |>.preimage_mem_nhds (Ioi_mem_nhds hq)] with w (hw : a + 2 * ε < f (P.val w))
    show slabScale a b ε (f (P.val w)) = f (P.val w) + (1 - b)
    rw [slabScale_of_ge hε hw.le]
    ring
  have hinner : ∀ {q : P.toBordism.carrier}, a + 2 * ε < f (P.val q) → f (P.val q) < b →
      P.val q ∈ P.inner := fun hl hu ↦ h.mem_inner_iff.2 ⟨by linarith, hu⟩
  refine ⟨?_, fun x ↦ ?_, fun y ↦ ?_, fun {q} hq ↦ ?_⟩
  · refine ⟨⟨(contDiff_slabScale a b ε).contMDiff.comp
      (hf.adapted.isMorse.1.comp P.contMDiff_val), fun q hq ↦ ?_⟩,
      fun q ↦ ⟨hga ▸ hmono.monotone (h.val_mem_Icc q).1,
        hgb ▸ hmono.monotone (h.val_mem_Icc q).2⟩, ?_, ?_, P.boundary_eq.trans ?_, ?_, ?_, ?_⟩
    · obtain ⟨hz, hl, hu⟩ := hcq hq
      exact isNondegenerateCriticalPoint_congr_add (hshift hl)
        ((hf.adapted.isMorse.2 _ hz).comp_isLocalDiffeomorphAt
          (P.isLocalDiffeomorphAt_val (hinner hl hu)))
    · ext q
      show slabScale a b ε (f (P.val q)) = 0 ↔ _
      rw [← hga, hmono.injective.eq_iff,
        P.val_mem_inBoundary_iff]
      refine (Set.ext_iff.1 h.level_left (P.val q)).trans ⟨fun ⟨⟨x, t⟩, ht, hx⟩ ↦ ⟨x, ?_⟩,
        fun ⟨x, hx⟩ ↦ ⟨(x, 0), rfl, hx⟩⟩
      cases ht
      exact hx
    · ext q
      show slabScale a b ε (f (P.val q)) = 1 ↔ _
      rw [← hgb, hmono.injective.eq_iff,
        P.val_mem_outBoundary_iff]
      refine (Set.ext_iff.1 h.level_right (P.val q)).trans ⟨fun ⟨⟨x, t⟩, ht, hx⟩ ↦ ⟨x, ?_⟩,
        fun ⟨x, hx⟩ ↦ ⟨(x, 0), rfl, hx⟩⟩
      cases ht
      exact hx
    · congr 1 <;> ext q <;> constructor <;>
        first
          | (rintro ⟨⟨x, t⟩, ht, rfl⟩; cases ht; exact ⟨x, rfl⟩)
          | (rintro ⟨x, rfl⟩; exact ⟨(x, 0), rfl, rfl⟩)
    · exact (hf.adapted.finite_criticalPoints.preimage P.val_injective.injOn).subset
        fun q hq ↦ (hcq hq).1
    · exact fun q hq q' hq' e ↦ P.val_injective
        (hf.adapted.injOn_criticalPoints (hcq hq).1 (hcq hq').1 (hmono.injective e))
    · exact fun {q} hq ↦
        ⟨hga ▸ hmono (show a < f (P.val q) by linarith [(hcq hq).2.1]), hgb ▸ hmono (hcq hq).2.2⟩
  · have hl : a < 1 := by linarith [l₁.mem_Icc.2]
    have ht : Tendsto (fun p : A.Collar ↦ (p.1, a + halfLineCoord p.2)) (𝓝 (x, 0))
        (𝓝[(univ : Set A.carrier) ×ˢ Icc (0 : ℝ) 1] (x, a)) := by
      have hc : Continuous fun p : A.Collar ↦ ((p.1, a + halfLineCoord p.2) : A.carrier × ℝ) :=
        continuous_fst.prodMk (continuous_const.add (continuous_halfLineCoord.comp continuous_snd))
      refine tendsto_nhdsWithin_iff.2 ⟨by simpa using hc.tendsto (x, 0), ?_⟩
      have h1 : ∀ᶠ p : A.Collar in 𝓝 (x, 0), a + halfLineCoord p.2 < 1 :=
        (hc.snd.tendsto (x, 0)).eventually (Iio_mem_nhds (by simpa using hl))
      filter_upwards [h1] with p hp
      exact ⟨mem_univ _, add_nonneg l₀.mem_Icc.1 (halfLineCoord_nonneg _), hp.le⟩
    filter_upwards [h.inMap_eq x, ht.eventually (l₀.apply_chart x),
      (continuous_halfLineCoord.comp continuous_snd).continuousAt.preimage_mem_nhds
        (Iio_mem_nhds (show halfLineCoord ((x, 0) : A.Collar).2 < ε by simpa using hε))]
      with p hp hp' hp''
    show slabScale a b ε (f (P.inMap p)) = _
    rw [hp, show f (l₀.chart (p.1, a + halfLineCoord p.2)) = a + halfLineCoord p.2 from hp',
      slabScale_of_le hε (by linarith [show halfLineCoord p.2 < ε from hp''])]
    ring
  · have hl : 0 < b := by linarith [l₀.mem_Icc.1]
    have ht : Tendsto (fun p : B.Collar ↦ (p.1, b - halfLineCoord p.2)) (𝓝 (y, 0))
        (𝓝[(univ : Set B.carrier) ×ˢ Icc (0 : ℝ) 1] (y, b)) := by
      have hc : Continuous fun p : B.Collar ↦ ((p.1, b - halfLineCoord p.2) : B.carrier × ℝ) :=
        continuous_fst.prodMk (continuous_const.sub (continuous_halfLineCoord.comp continuous_snd))
      refine tendsto_nhdsWithin_iff.2 ⟨by simpa using hc.tendsto (y, 0), ?_⟩
      have h1 : ∀ᶠ p : B.Collar in 𝓝 (y, 0), 0 < b - halfLineCoord p.2 :=
        (hc.snd.tendsto (y, 0)).eventually (Ioi_mem_nhds (by simpa using hl))
      filter_upwards [h1] with p hp
      exact ⟨mem_univ _, hp.le, by linarith [l₁.mem_Icc.2, halfLineCoord_nonneg p.2]⟩
    filter_upwards [h.outMap_eq y, ht.eventually (l₁.apply_chart y),
      (continuous_halfLineCoord.comp continuous_snd).continuousAt.preimage_mem_nhds
        (Iio_mem_nhds (show halfLineCoord ((y, 0) : B.Collar).2 < b - (a + 2 * ε) by
          simpa using hεb))] with p hp hp' hp''
    show slabScale a b ε (f (P.outMap p)) = _
    rw [hp, show f (l₁.chart (p.1, b - halfLineCoord p.2)) = b - halfLineCoord p.2 from hp',
      slabScale_of_ge hε (by linarith [show halfLineCoord p.2 < b - (a + 2 * ε) from hp''])]
    ring
  · obtain ⟨hz, hl, hu⟩ := hcq hq
    obtain ⟨r, φ, σ, τ, hr, hσ, hτ, hφ0, hinj, hloc, hor, hquad⟩ := hf.quadratic hz
    have hopen : IsOpen ((P.inner : Set W.carrier) ∩ f ⁻¹' Ioi (a + 2 * ε)) :=
      P.inner.isOpen.inter (isOpen_Ioi.preimage hf.adapted.isMorse.1.continuous)
    obtain ⟨r', hr', hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem
      ((hloc ⟨(0, 0), Metric.mem_ball_self hr⟩).contMDiffAt.continuousAt.preimage_mem_nhds
        (hopen.mem_nhds (hφ0 ▸ ⟨hinner hl hu, hl⟩))) (Metric.ball_mem_nhds (0, 0) hr))
    classical
    let ψ : ℝ × ℝ → P.toBordism.carrier := fun s ↦
      if hs : φ s ∈ P.carrier then ⟨φ s, hs⟩ else q
    have hψ : ∀ s ∈ Metric.ball (0 : ℝ × ℝ) r', P.val (ψ s) = φ s := fun s hs ↦ by
      have hs' : φ s ∈ P.carrier := ((hball hs).1.1).1
      exact congrArg P.val (dif_pos hs')
    have hψd : ∀ s ∈ Metric.ball (0 : ℝ × ℝ) r',
        IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (collarModel 1) ∞ ψ s := fun s hs ↦ by
      have he : P.val ∘ ψ =ᶠ[𝓝 s] φ := eventually_of_mem (Metric.isOpen_ball.mem_nhds hs) hψ
      have hi : P.val (ψ s) ∈ P.inner := (hψ s hs).symm ▸ (hball hs).1.1
      have hd := hloc ⟨s, (hball hs).2⟩
      exact (P.isLocalDiffeomorphAt_val hi).of_comp
        (IsInducing.subtypeVal.continuousAt_iff.2
          (hd.contMDiffAt.continuousAt.congr he.symm)) (hd.congr_of_eventuallyEq he)
    refine ⟨r', ψ, σ, τ, hr', hσ, hτ,
      P.val_injective ((hψ _ (Metric.mem_ball_self hr')).trans hφ0),
      fun s hs s' hs' e ↦ hinj (hball hs).2 (hball hs').2
        ((hψ s hs).symm.trans ((congrArg P.val e).trans (hψ s' hs'))),
      fun s ↦ hψd s.1 s.2, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
    · have hd := hloc ⟨s, (hball hs).2⟩
      exact PreservesOrientationAt.of_comp_left (o := planeOrientation) (o' := P.orientation)
        (g := P.val) (P.isOrientationPreserving_val _)
        (PreservesOrientationAt.congr (hor s (hball hs).2)
          (eventually_of_mem (Metric.isOpen_ball.mem_nhds hs) hψ))
        ((P.contMDiff_val _).mdifferentiableAt (by simp))
        ((hψd s hs).mdifferentiableAt (by simp))
    · show slabScale a b ε (f (P.val (ψ s))) = slabScale a b ε (f (P.val q)) + _ + _
      have h2 : a + 2 * ε < f (φ s) := (hball hs).1.2
      rw [hψ s hs, slabScale_of_ge hε hl.le, slabScale_of_ge hε h2.le,
        hquad s (hball hs).2]
      ring

end IsSlab

/-- Below all critical values in an interval there is room to bend the scale. -/
theorem exists_slabScale_width (hf : IsAdaptedMorseFunction (collarModel 1) f W.inBoundary
    W.outBoundary) (hab : a < b) (ha : ∀ z, IsCriticalPoint (collarModel 1) f z → f z ≠ a) :
    ∃ ε, 0 < ε ∧ a + 2 * ε < b ∧
      ∀ z, IsCriticalPoint (collarModel 1) f z → f z ∈ Icc a b → a + 2 * ε < f z := by
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1
    ((((hf.finite_criticalPoints.image f).isClosed.isOpen_compl).eventually_mem
      fun ⟨z, hz, e⟩ ↦ ha z hz e).and (Iio_mem_nhds hab))
  refine ⟨δ / 4, by positivity, (hb (y := a + 2 * (δ / 4)) ?_).2, fun z hz hm ↦ ?_⟩
  · rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
    linarith
  by_contra hcon
  exact (hb (y := f z) (by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hm.1)]
    linarith [not_lt.1 hcon])).1 ⟨z, hz, rfl⟩

end Canon.TQFT
