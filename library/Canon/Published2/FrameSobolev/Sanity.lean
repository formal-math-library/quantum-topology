import Canon.Lemmas.Manifold.TorusSobolevFourier
import Canon.Lemmas.Manifold.WeakDerivModel
import Canon.Published2.FrameSobolev

/-!
# Tests of the Sobolev spaces on a manifold with a frame

* Smooth functions: the element of `L²₁` consists of the function and of its derivatives, on `ℝ³` of
  the partial derivatives, and determines the function.
* Multiplication: the product rule holds; on smooth functions the operator multiplies functions; it
  respects products and `1`.
* Local classes: on a compact manifold they are the classes `L²ₖ`, and for `k = 0` they consist of
  the functions that are square integrable on compact sets.
* Examples: smooth functions belong to every local class, such as the constant `1` on `ℝ³`, which is
  not square integrable; on the circle there is for each `k` a function that belongs to the local
  class of order `m` just for `m ≤ k`.
-/

namespace Published2.FrameSobolev.Sanity

open MeasureTheory Set
open scoped ContDiff Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] {ι : Type*} [Fintype ι]
  {e : ι → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ} {V : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {f g : M → V} {a b : M → ℝ}

section OfSmooth

variable [SigmaCompactSpace M]

/-- The element of `L²₁` given by a smooth function consists of the function and of its derivatives
along the frame. -/
theorem coeFn_ofSmooth (hf : ContMDiff I 𝓘(ℝ, V) ∞ f) (hc : HasCompactSupport f) :
    ∀ᵐ x ∂Manifold.frameVolume e,
      (ofSmooth he f hf hc).1 x = (f x, fun i => Manifold.frameDeriv e i f x) := by
  unfold ofSmooth
  generalize_proofs
  exact MemLp.coeFn_toLp ‹_›

/-- Different smooth functions give different elements of `L²₁`. -/
theorem ofSmooth_inj (hf : ContMDiff I 𝓘(ℝ, V) ∞ f) (hc : HasCompactSupport f)
    (hg : ContMDiff I 𝓘(ℝ, V) ∞ g) (hc' : HasCompactSupport g) :
    ofSmooth he f hf hc = ofSmooth he g hg hc' ↔ f = g := by
  refine ⟨fun h => ?_, fun h => by subst h; rfl⟩
  have := Manifold.isOpenPosMeasure_frameVolume he
  refine (hf.continuous.ae_eq_iff_eq (Manifold.frameVolume e) hg.continuous).1 ?_
  filter_upwards [coeFn_ofSmooth (he := he) hf hc, coeFn_ofSmooth (he := he) hg hc'] with x h1 h2
  rw [h, h2] at h1
  exact (congrArg Prod.fst h1).symm

/-- On `ℝ³` with the coordinate frame the derivatives are the partial derivatives. -/
theorem coeFn_ofSmooth_stdFrame {f : (Fin 3 → ℝ) → V} (hf : ContMDiff 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, V) ∞ f)
    (hc : HasCompactSupport f) :
    ∀ᵐ x, (ofSmooth Manifold.isLocalFrameOn_stdFrame f hf hc).1 x =
      (f x, fun i => fderiv ℝ f x (Pi.single i 1)) := by
  have h := coeFn_ofSmooth (he := Manifold.isLocalFrameOn_stdFrame) hf hc
  simpa only [Manifold.frameVolume_stdFrame, Manifold.frameDeriv_stdFrame_apply] using h

end OfSmooth

section MulLeft

/-- The product of `a` with a function of class `L²₁` has the derivatives given by the product
rule. -/
theorem coeFn_mulLeft (ha : ContMDiff I 𝓘(ℝ) ∞ a)
    (h : ∃ C, ∀ x, |a x| ≤ C ∧ ∀ i, |Manifold.frameDeriv e i a x| ≤ C)
    (J : Manifold.frameSobolevJets V he) :
    ∀ᵐ x ∂Manifold.frameVolume e, (mulLeft he a ha h J).1 x =
      (a x • (J.1 x).1, fun i => a x • (J.1 x).2 i + Manifold.frameDeriv e i a x • (J.1 x).1) := by
  simp only [mulLeft, LinearMap.mkContinuousOfExistsBound_apply, LinearMap.coe_mk, AddHom.coe_mk]
  generalize_proofs
  exact MemLp.coeFn_toLp ‹_›

/-- On smooth functions the operator is the multiplication of functions. -/
theorem mulLeft_ofSmooth [SigmaCompactSpace M] (ha : ContMDiff I 𝓘(ℝ) ∞ a)
    (h : ∃ C, ∀ x, |a x| ≤ C ∧ ∀ i, |Manifold.frameDeriv e i a x| ≤ C)
    (hf : ContMDiff I 𝓘(ℝ, V) ∞ f) (hc : HasCompactSupport f) :
    mulLeft he a ha h (ofSmooth he f hf hc) =
      ofSmooth he (fun x => a x • f x) (ha.smul hf) hc.smul_left := by
  refine Subtype.ext (Lp.ext ?_)
  filter_upwards [coeFn_mulLeft ha h (ofSmooth he f hf hc), coeFn_ofSmooth (he := he) hf hc,
    coeFn_ofSmooth (he := he) (f := fun x => a x • f x) (ha.smul hf) hc.smul_left] with x h1 h2 h3
  rw [h1, h2, h3]
  refine Prod.ext rfl (funext fun i => (Manifold.frameDeriv_fun_smul e i
    (ha.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))).symm)

/-- Multiplication by `1` is the identity. -/
theorem mulLeft_one
    (h : ∃ C, ∀ x, |(1 : ℝ)| ≤ C ∧ ∀ i, |Manifold.frameDeriv e i (fun _ => 1) x| ≤ C) :
    mulLeft (V := V) he (fun _ => 1) contMDiff_const h = .id ℝ _ := by
  refine ContinuousLinearMap.ext fun J => Subtype.ext (Lp.ext ?_)
  filter_upwards [coeFn_mulLeft (he := he) (a := fun _ => 1) contMDiff_const h J] with x hx
  have h0 (i : ι) : Manifold.frameDeriv e i (fun _ => (1 : ℝ)) x = 0 := by
    rw [Manifold.frameDeriv, mfderiv_const]
    rfl
  simp [hx, h0]

/-- Multiplication by a product is the composition. -/
theorem mulLeft_mul (ha : ContMDiff I 𝓘(ℝ) ∞ a)
    (h : ∃ C, ∀ x, |a x| ≤ C ∧ ∀ i, |Manifold.frameDeriv e i a x| ≤ C)
    (hb : ContMDiff I 𝓘(ℝ) ∞ b)
    (h' : ∃ C, ∀ x, |b x| ≤ C ∧ ∀ i, |Manifold.frameDeriv e i b x| ≤ C)
    (h'' : ∃ C, ∀ x, |a x * b x| ≤ C ∧ ∀ i, |Manifold.frameDeriv e i (fun x => a x * b x) x| ≤ C) :
    mulLeft (V := V) he (fun x => a x * b x) (ha.mul hb) h'' =
      (mulLeft he a ha h).comp (mulLeft he b hb h') := by
  refine ContinuousLinearMap.ext fun J => Subtype.ext (Lp.ext ?_)
  filter_upwards [coeFn_mulLeft (he := he) (a := fun x => a x * b x) (ha.mul hb) h'' J,
    coeFn_mulLeft hb h' J, coeFn_mulLeft ha h (mulLeft he b hb h' J)] with x h1 h2 h3
  rw [h1, ContinuousLinearMap.comp_apply, h3, h2]
  refine Prod.ext (mul_smul _ _ _) (funext fun i => ?_)
  simp only [Manifold.frameDeriv_mul_of_contMDiff ha hb, add_smul, mul_smul, smul_add, add_assoc]

end MulLeft

section MemLoc

variable {k : ℕ}

omit [BoundarylessManifold I M] [T2Space M] [CompleteSpace V] in
private theorem memLp_smul {μ : Measure M} {φ : M → ℝ} (hφ : Continuous φ)
    (hc : HasCompactSupport φ) (hf : MemLp f 2 μ) : MemLp (fun x => φ x • f x) 2 μ := by
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hφ
  refine hf.of_le_mul (c := C) (hφ.aestronglyMeasurable.smul hf.1) (ae_of_all _ fun x => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

/-- The product of a function of class `L²ₖ` with a smooth function of compact support is of class
`L²ₖ`. -/
theorem memLoc_of_memFrameL2Sobolev (hf : Manifold.MemFrameL2Sobolev he k f) : MemLoc he k f := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume he
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  intro φ hφ hc
  induction k generalizing φ f with
  | zero => exact memLp_smul hφ.continuous hc hf
  | succ k ih =>
    obtain ⟨g, hg⟩ := hf.2
    have h1 (i : ι) := Manifold.contMDiff_frameDeriv
      (Manifold.contMDiff_totalSpace_of_isLocalFrameOn he i) hφ
    exact ⟨memLp_smul hφ.continuous hc hf.1,
      fun i x => φ x • g i x + Manifold.frameDeriv e i φ x • f x, fun i =>
        ⟨(hg i).1.smul_left hφ (h1 i).continuous (hf.1.locallyIntegrable one_le_two),
          (ih (hg i).2 φ hφ hc).add
            (ih hf.of_succ _ (h1 i) (Manifold.hasCompactSupport_frameDeriv e i hc))⟩⟩

/-- On a compact manifold the local classes are the classes `L²ₖ`. -/
theorem memLoc_iff_memFrameL2Sobolev [CompactSpace M] :
    MemLoc he k f ↔ Manifold.MemFrameL2Sobolev he k f :=
  ⟨fun h => by simpa using h (fun _ => 1) contMDiff_const (.of_compactSpace _),
    memLoc_of_memFrameL2Sobolev⟩

/-- The functions of class `L²₀` on compact sets are the functions that are square integrable on
every compact set. -/
theorem memLoc_zero_iff [SigmaCompactSpace M] :
    MemLoc he 0 f ↔ ∀ K, IsCompact K → MemLp f 2 ((Manifold.frameVolume e).restrict K) := by
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  constructor
  · intro h K hK
    obtain ⟨L, hL, hKL⟩ := exists_compact_superset hK
    obtain ⟨φ, h1, h0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := ⊤) I
      hK.isClosed hKL
    refine ((h φ φ.contMDiff (.intro hL fun x hx => h0 x hx)).restrict K).ae_eq ?_
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    simp [h1.self_of_nhdsSet x hx]
  · intro h φ hφ hc
    have h1 := memLp_smul hφ.continuous hc (h _ hc)
    refine ((memLp_indicator_iff_restrict hc.measurableSet).2 h1).ae_eq (ae_of_all _ fun x => ?_)
    refine indicator_apply_eq_self.2 fun hx => ?_
    simp [image_eq_zero_of_notMem_tsupport hx]

/-- Smooth functions are locally of class `L²ₖ` for every `k`. -/
theorem memLoc_of_contMDiff [SigmaCompactSpace M] (hf : ContMDiff I 𝓘(ℝ, V) ∞ f) :
    MemLoc he k f := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume he
  intro φ hφ hc
  have h0 {f : M → V} (hf : ContMDiff I 𝓘(ℝ, V) ∞ f) (hc : HasCompactSupport f) :
      Manifold.MemFrameL2Sobolev he k f := by
    induction k generalizing f with
    | zero => exact hf.continuous.memLp_of_hasCompactSupport hc
    | succ k ih =>
      exact ⟨hf.continuous.memLp_of_hasCompactSupport hc, fun i => Manifold.frameDeriv e i f,
        fun i => ⟨Manifold.isWeakFrameDeriv_frameDeriv he i (hf.of_le (by simp)),
          ih (Manifold.contMDiff_frameDeriv
            (Manifold.contMDiff_totalSpace_of_isLocalFrameOn he i) hf)
            (Manifold.hasCompactSupport_frameDeriv e i hc)⟩⟩
  exact h0 (hφ.smul hf) hc.smul_right

/-- The constant `1` on `ℝ³` is locally of class `L²ₖ`, but it is not of class `L²ₖ`. -/
theorem memLoc_one_and_not_memFrameL2Sobolev_one :
    MemLoc Manifold.isLocalFrameOn_stdFrame k (fun _ => (1 : ℝ)) ∧
      ¬ Manifold.MemFrameL2Sobolev Manifold.isLocalFrameOn_stdFrame k fun _ => (1 : ℝ) := by
  refine ⟨memLoc_of_contMDiff contMDiff_const, fun h => ?_⟩
  have h1 := h.memLp
  rw [Manifold.frameVolume_stdFrame, memLp_const_iff (by norm_num) (by norm_num)] at h1
  simp at h1

/-- The local classes on the circle are all different. -/
theorem exists_memLoc_iff_le : ∃ f : Manifold.FlatTorus 1 → ℂ, ∀ m,
    MemLoc Manifold.FlatTorus.isLocalFrameOn_torusFrame m f ↔ m ≤ k := by
  obtain ⟨f, hf⟩ := Manifold.FlatTorus.exists_memFrameL2Sobolev_torusFrame_iff_le k
  exact ⟨f, fun m => memLoc_iff_memFrameL2Sobolev.trans (hf m)⟩

end MemLoc

end Published2.FrameSobolev.Sanity
