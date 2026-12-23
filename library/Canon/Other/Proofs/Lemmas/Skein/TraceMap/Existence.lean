import Canon.Other.Proofs.Lemmas.Skein.TraceMap.LocalModels
import Canon.Other.Proofs.Skein.SkeinModule.Lift
import Canon.Other.Proofs.Skein.TraceMap
import Canon.Other.Proofs.CharacterVariety.Representation
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# The trace maps on skein modules at `A = -1`

For a representation of the fundamental group in `SL(2, R)` the product of the negated traces of
the components respects isotopy, the crossing relation and the circle relation at `A = -1`. This
gives the maps from the skein module to the character ring, to the coordinate ring of the
character variety and, for a thickened manifold, to the trace functions.
-/

noncomputable section

open Set
open scoped Manifold ContDiff MatrixGroups

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [PathConnectedSpace M] {x₀ : M}
  {R : Type*} [CommRing R] (ρ : FundamentalGroup M x₀ →* SL(2, R))
  {o : ManifoldOrientation I M}

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Isotopic links have equal values. -/
theorem linkValue_of_isotopyStep {G V : Type*} [Group G] [CommMonoid V]
    {σ : FundamentalGroup M x₀ →* G} {τ : G → V} (hτ : IsLoopInvariant τ) {L L' : FramedLink I M}
    (h : FramedLink.IsotopyStep L L') : linkValue σ τ L = linkValue σ τ L' := by
  obtain ⟨e, r, Φ, hΦ, hband, h0, h1⟩ := h
  refine Fintype.prod_equiv e _ _ fun i => ?_
  let F : C(ℝ × ℝ, M) := ⟨fun p => (Φ i p).proj,
    (FiberBundle.continuous_proj E _).comp (hΦ i).continuous⟩
  let u : C(ℝ, ℝ) := ⟨fun t => if r i then -t else t, by cases r i <;> simp <;> fun_prop⟩
  rw [hτ.loopValue_eq_of_homotopy (ρ := σ) F
    (fun s t => congrArg Bundle.TotalSpace.proj ((hband s).periodic i t))
    (c := curveMap L i) (c' := (curveMap L' (e i)).comp u)
    (fun t => congrArg Bundle.TotalSpace.proj (h0 i t).symm)
    fun t => congrArg Bundle.TotalSpace.proj (h1 i t).symm]
  exact hτ.loopValue_comp (isCircuit_curveMap L' (e i)).periodic u
    (by cases hr : r i <;> simp [u, hr])

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Isotopic links have equal traces. -/
theorem linkTrace_of_isotopyStep {L L' : FramedLink I M} (h : FramedLink.IsotopyStep L L') :
    linkTrace ρ L = linkTrace ρ L' :=
  linkValue_of_isotopyStep (σ := ρ) isLoopInvariant_neg_slTrace h

lemma isPreconnected_unknotModel : IsPreconnected unknotModel := by
  rw [show unknotModel = range fun θ : ℝ => modelPoint (Real.cos θ / 2) (Real.sin θ / 2) 0 from ?_]
  · exact isPreconnected_range (by fun_prop)
  ext p
  constructor
  · rintro ⟨h, h2⟩
    let z : ℂ := ⟨2 * p 0, 2 * p 1⟩
    have hz : ‖z‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_mk, show 2 * p 0 * (2 * p 0) + 2 * p 1 * (2 * p 1) = 1 by
        linarith, Real.sqrt_one]
    have hz0 : z ≠ 0 := norm_ne_zero_iff.1 (by rw [hz]; exact one_ne_zero)
    exact ⟨z.arg, (eq_modelPoint_iff (p := p).2
      ⟨by rw [Complex.cos_arg hz0, hz]; simp [z],
        by rw [Complex.sin_arg, hz]; simp [z], h2⟩).symm⟩
  · rintro ⟨θ, rfl⟩
    refine ⟨?_, rfl⟩
    show (Real.cos θ / 2) ^ 2 + (Real.sin θ / 2) ^ 2 = 1 / 4
    linarith [Real.sin_sq_add_cos_sq θ]

lemma unknotModel_subset_modelBox : unknotModel ⊆ modelBox := by
  rintro p ⟨h, h2⟩
  rw [show p = modelPoint (p 0) (p 1) (p 2) from eq_modelPoint_iff.2 ⟨rfl, rfl, rfl⟩,
    modelPoint_mem_modelBox, h2]
  exact ⟨abs_lt.2 ⟨by nlinarith, by nlinarith⟩, abs_lt.2 ⟨by nlinarith, by nlinarith⟩, by simp⟩

/-- A trivial circle multiplies the trace by `-2`. -/
theorem linkTrace_trivialCircle {L L' : FramedLink I M} (h : IsTrivialCircleExtension o L L') :
    linkTrace ρ L' = -2 * linkTrace ρ L := by
  classical
  obtain ⟨φ, hφ, hL'⟩ := h
  have himg : L'.image = L.image ∪ φ '' unknotModel := by
    rw [image_of_agreesWith hL', inter_eq_left.2 unknotModel_subset_modelBox]
    rfl
  have hdisj : Disjoint L.image (φ '' unknotModel) :=
    hL'.1.mono_right (image_mono unknotModel_subset_modelBox)
  have hne : (φ '' unknotModel).Nonempty :=
    ⟨_, modelPoint (1 / 2) 0 0, ⟨by norm_num, by simp⟩, rfl⟩
  obtain ⟨j, hj⟩ := exists_component L' hne
    (isPreconnected_unknotModel.image _ hφ.1.continuous.continuousOn)
    (himg ▸ subset_union_right)
  have hclosed : IsClosed (φ '' unknotModel) := by
    have : IsCompact unknotModel := by
      refine Metric.isCompact_of_isClosed_isBounded ?_
        ((Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 3))) (r := 1)).subset ?_)
      · exact (isClosed_eq (by fun_prop) continuous_const).and
          (isClosed_eq (by fun_prop) continuous_const)
      · rintro p ⟨h, h2⟩
        rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_three]
        simp only [Real.norm_eq_abs, sq_abs]
        rw [Real.sqrt_le_one]
        nlinarith
    exact (this.image hφ.1.continuous).isClosed
  -- the new component covers exactly the circle
  have hjsub : range (L'.curve j) ⊆ φ '' unknotModel := by
    intro x hx
    by_contra hxU
    have hsub : range (L'.curve j) ⊆ L.image ∪ φ '' unknotModel := by
      rw [← himg, L'.image_eq_iUnion]; exact subset_iUnion (fun k => range (L'.curve k)) j
    obtain ⟨y, -, hy, hy'⟩ := isPreconnected_closed_iff.1
      (isConnected_range (L'.continuous_curve j)).isPreconnected _ _ (isClosed_image L) hclosed hsub
      ⟨x, hx, (hsub hx).resolve_right hxU⟩ (hne.mono fun y hy => ⟨hj hy, hy⟩)
    exact hdisj.notMem_of_mem_left hy hy'
  have hfilter : ∀ k, ¬range (L'.curve k) ⊆ L.image ↔ k = j := by
    refine fun k => ⟨fun hk => ?_, ?_⟩
    · by_contra hkj
      refine hk fun x hx => ?_
      have hxL' : x ∈ L'.image := by rw [L'.image_eq_iUnion]; exact mem_iUnion.2 ⟨k, hx⟩
      exact (himg ▸ hxL').resolve_right fun hxU =>
        (L'.disjoint_range_curve hkj).notMem_of_mem_left hx (hj hxU)
    · rintro rfl hsub
      exact hdisj.notMem_of_mem_left (hsub (mem_range_self 0)) (hjsub (mem_range_self 0))
  have htrace : loopTrace ρ (curveMap L' j) = 2 := by
    choose w hw hwe using fun t => hjsub (mem_range_self t)
    have hwc : Continuous w := hφ.1.isEmbedding.continuous_iff.2
      (by rw [show φ ∘ w = L'.curve j from funext hwe]; exact L'.continuous_curve j)
    have hw1 : w 1 = w 0 := hφ.1.injective (by
      rw [hwe, hwe]; simpa using L'.periodic_curve j 0)
    rw [loopTrace, transport_eq_of_eqOn ⟨φ, hφ.1.continuous⟩ (curveMap L' j) ⟨w, hwc⟩
      fun t _ => (hwe t).symm, ContinuousMap.coe_mk, hw1, transport_self]
    simp [slTrace]
  have hall : linkTrace ρ L = partTrace ρ L.image L := by
    rw [linkTrace, partTrace, Finset.filter_true_of_mem fun k _ => ?_]
    rw [L.image_eq_iUnion]; exact subset_iUnion (fun k => range (L.curve k)) k
  rw [hall, ← partTrace_eq (L := L') (by rw [himg]; exact subset_union_left) subset_rfl, linkTrace,
    ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k => range (L'.curve k) ⊆ L.image),
    show Finset.univ.filter (fun k => ¬range (L'.curve k) ⊆ L.image) = {j} by ext k; simp [hfilter],
    Finset.prod_singleton, htrace, partTrace, mul_comm]

variable (o)

/-- The linear map to the ring of a representation that sends a link to the product over its
components of the negated traces. -/
def traceForm {S : Type*} [CommRing S] [Algebra S R] : SkeinModule o S (-1) →ₗ[S] R :=
  SkeinModule.lift (linkTrace ρ) (fun _ _ h => linkTrace_of_isotopyStep ρ h)
    (fun L LA LB h => by
      simp only [Units.val_neg, Units.val_one, inv_neg, inv_one, neg_smul, one_smul]
      linear_combination linkTrace_kauffmanTriple ρ h)
    (fun L L' h => by
      rw [linkTrace_trivialCircle ρ h]
      simp [Algebra.smul_def, one_add_one_eq_two, map_ofNat])

theorem traceForm_mk {S : Type*} [CommRing S] [Algebra S R] (L : FramedLink I M) :
    traceForm ρ o (SkeinModule.mk o S (-1) L) = linkTrace ρ L :=
  SkeinModule.lift_mk ..

variable {ρ o}

omit [FiniteDimensional ℝ E] [T2Space M] in
lemma exists_loopRepresents_curve (L : FramedLink I M) (x : M) :
    ∃ g : Fin L.numComponents → FundamentalGroup M x, ∀ i, LoopRepresents (L.curve i) (g i) := by
  choose g hg using fun i =>
    exists_loopRepresents (curveMap L i) (isCircuit_curveMap L i).periodic x
  exact ⟨g, hg⟩

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- The trace of a link from group elements that its components represent. -/
theorem linkTrace_eq_prod (L : FramedLink I M) (g : Fin L.numComponents → FundamentalGroup M x₀)
    (hg : ∀ i, LoopRepresents (L.curve i) (g i)) :
    linkTrace ρ L = ∏ i, -slTrace (ρ (g i)) :=
  Finset.prod_congr rfl fun i _ => by rw [trace_eq_loopTrace (ρ := ρ) (c := curveMap L i) (hg i)]

omit [IsManifold I ∞ M] [T2Space M] in
/-- The trace of an image curve is the trace for the pulled back representation. -/
theorem loopTrace_map {N : Type*} [TopologicalSpace N] [PathConnectedSpace N] {y₀ : N}
    (σ : FundamentalGroup N y₀ →* SL(2, R)) (f : C(M, N)) (hf : f x₀ = y₀) {c : C(ℝ, M)}
    (hc : Function.Periodic c 1) :
    loopTrace (σ.comp (FundamentalGroup.mapOfEq f hf)) c = loopTrace σ (f.comp c) := by
  subst hf
  obtain ⟨g, hg⟩ := exists_loopRepresents c hc x₀
  obtain ⟨ℓ, p, hℓ, rfl⟩ := id hg
  have h' : LoopRepresents (f.comp c) (FundamentalGroup.mapOfEq f (rfl : f x₀ = f x₀)
      (FundamentalGroup.fromPath (.mk ((p.trans ℓ).trans p.symm)))) := by
    refine ⟨ℓ.map f.continuous, p.map f.continuous, fun t => congrArg f (hℓ t), ?_⟩
    rw [FundamentalGroup.mapOfEq_apply]
    show Path.Homotopic.Quotient.mk ((((p.trans ℓ).trans p.symm).map f.continuous).cast _ _) = _
    rw [Path.map_trans, Path.map_trans]
    rfl
  have e := trace_eq_loopTrace (ρ := σ) h'
  exact (trace_eq_loopTrace
    (ρ := σ.comp (FundamentalGroup.mapOfEq f (rfl : f x₀ = f x₀))) hg).symm.trans e

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- The trace of a link for a pulled back representation is that of the image curves. -/
theorem linkTrace_comp {N : Type*} [TopologicalSpace N] [PathConnectedSpace N] {y₀ : N}
    (σ : FundamentalGroup N y₀ →* SL(2, R)) (f : C(M, N)) (hf : f x₀ = y₀)
    (L : FramedLink I M) :
    linkTrace (σ.comp (FundamentalGroup.mapOfEq f hf)) L =
      ∏ i, -loopTrace σ (f.comp (curveMap L i)) :=
  Finset.prod_congr rfl fun i _ =>
    congrArg Neg.neg (loopTrace_map σ f hf (isCircuit_curveMap L i).periodic)

section Consequences

open CharacterVariety

variable (o x₀)

/-- The map from the skein module at `A = -1` to the universal character ring. -/
theorem exists_characterRingMap :
    ∃ ψ : SkeinModule o ℂ (-1) →ₗ[ℂ] characterRing (FundamentalGroup M x₀),
      ∀ (L : FramedLink I M) (g : Fin L.numComponents → FundamentalGroup M x₀),
        (∀ i, LoopRepresents (L.curve i) (g i)) →
          ψ (SkeinModule.mk o ℂ (-1) L) =
            (-1) ^ L.numComponents * ∏ i, traceElement (FundamentalGroup M x₀) (g i) := by
  have key : ∀ (L : FramedLink I M) (g : Fin L.numComponents → FundamentalGroup M x₀),
      (∀ i, LoopRepresents (L.curve i) (g i)) →
        traceForm (universalRepresentation (FundamentalGroup M x₀)) o (SkeinModule.mk o ℂ (-1) L) =
          ((-1) ^ L.numComponents * ∏ i, traceElement (FundamentalGroup M x₀) (g i) :
            characterRing (FundamentalGroup M x₀)).1 := fun L g hg => by
    rw [traceForm_mk, linkTrace_eq_prod L g hg]
    refine (Finset.prod_congr rfl fun i _ =>
      neg_eq_neg_one_mul
        (slTrace ((universalRepresentation (FundamentalGroup M x₀)) (g i)))).trans ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    push_cast
    rfl
  refine ⟨LinearMap.codRestrict (Subalgebra.toSubmodule (characterRing _))
    (traceForm (universalRepresentation _) o) fun u => ?_, fun L g hg => Subtype.ext (key L g hg)⟩
  induction u using SkeinModule.induction_on with
  | h0 => simp
  | hadd u v hu hv => rw [map_add]; exact add_mem hu hv
  | hmk c L =>
    obtain ⟨g, hg⟩ := exists_loopRepresents_curve L x₀
    rw [map_smul, key L g hg]
    exact (characterRing _).smul_mem (SetLike.coe_mem _) c

/-- The map from the skein module at `A = -1` to the coordinate ring of the character variety. -/
theorem exists_coordinateRingMap :
    ∃ Φ : SkeinModule o ℂ (-1) →ₗ[ℂ] coordinateRing (FundamentalGroup M x₀),
      ∀ (L : FramedLink I M) (g : Fin L.numComponents → FundamentalGroup M x₀),
        (∀ i, LoopRepresents (L.curve i) (g i)) → ∀ χ,
          (Φ (SkeinModule.mk o ℂ (-1) L)).1 χ =
            ∏ i, -traceFunction (FundamentalGroup M x₀) (g i) χ := by
  let v : characterVariety (FundamentalGroup M x₀) → FundamentalGroup M x₀ →* SL(2, ℂ) :=
    fun χ => χ.2.choose
  let f : SkeinModule o ℂ (-1) →ₗ[ℂ] characterVariety (FundamentalGroup M x₀) → ℂ :=
    LinearMap.pi fun χ => traceForm (v χ) o
  have key : ∀ (L : FramedLink I M) (g : Fin L.numComponents → FundamentalGroup M x₀),
      (∀ i, LoopRepresents (L.curve i) (g i)) →
        f (SkeinModule.mk o ℂ (-1) L) = ∏ i, -traceFunction (FundamentalGroup M x₀) (g i) := by
    intro L g hg
    funext χ
    rw [LinearMap.pi_apply, traceForm_mk, linkTrace_eq_prod L g hg, Finset.prod_apply]
    exact Finset.prod_congr rfl fun i _ => congrArg Neg.neg (congrFun χ.2.choose_spec (g i))
  refine ⟨LinearMap.codRestrict (Subalgebra.toSubmodule (coordinateRing _)) f fun u => ?_,
    fun L g hg χ => (congrFun (key L g hg) χ).trans (Finset.prod_apply _ _ _)⟩
  induction u using SkeinModule.induction_on with
  | h0 => simp
  | hadd u v hu hv => rw [map_add]; exact add_mem hu hv
  | hmk c L =>
    obtain ⟨g, hg⟩ := exists_loopRepresents_curve L x₀
    rw [map_smul, key L g hg]
    exact (coordinateRing _).smul_mem
      (prod_mem fun i _ => neg_mem (Algebra.subset_adjoin ⟨g i, rfl⟩)) c

end Consequences

end Canon.Skein

namespace Canon

open CharacterVariety Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [PathConnectedSpace M]

/-- The trace map exists on every path-connected oriented manifold, read through any continuous
map to a path-connected space, in every group of matrices. -/
theorem exists_isTraceMap (o : ManifoldOrientation I M) {X : Type*} [TopologicalSpace X]
    [PathConnectedSpace X] (f : C(M, X)) (x₀ : M) (G : Subgroup SL(2, ℂ)) :
    ∃ ψ : SkeinModule o ℂ (-1) →ₗ[ℂ] traceFunctionAlgebra (FundamentalGroup X (f x₀)) G,
      IsTraceMap f (f x₀) ψ := by
  let push : FundamentalGroup M x₀ →* FundamentalGroup X (f x₀) :=
    FundamentalGroup.mapOfEq f rfl
  let φ : SkeinModule o ℂ (-1) →ₗ[ℂ] (FundamentalGroup X (f x₀) →* G) → ℂ :=
    LinearMap.pi fun ρ => traceForm ((G.subtype.comp ρ).comp push) o
  have key : ∀ (L : FramedLink I M) (g : Fin L.numComponents → FundamentalGroup X (f x₀)),
      (∀ i, LoopRepresents (fun t => f (L.curve i t)) (g i)) → ∀ ρ,
        φ (SkeinModule.mk o ℂ (-1) L) ρ = ∏ i, -character (G.subtype.comp ρ) (g i) := by
    intro L g hg ρ
    rw [LinearMap.pi_apply, traceForm_mk, linkTrace_comp]
    exact Finset.prod_congr rfl fun i _ =>
      congrArg Neg.neg (trace_eq_loopTrace (c := f.comp (curveMap L i)) (hg i)).symm
  refine ⟨LinearMap.codRestrict (Subalgebra.toSubmodule (traceFunctionAlgebra _ G)) φ fun u => ?_,
    key⟩
  induction u using SkeinModule.induction_on with
  | h0 => simp
  | hadd u v hu hv => rw [map_add]; exact add_mem hu hv
  | hmk c L =>
    have hg : ∀ i, ∃ g : FundamentalGroup X (f x₀), LoopRepresents (fun t => f (L.curve i t)) g :=
      fun i => exists_loopRepresents (f.comp (curveMap L i))
        ((isCircuit_curveMap L i).periodic.comp f) (f x₀)
    choose g hg using hg
    have e : φ (SkeinModule.mk o ℂ (-1) L) = ∏ i, -fun ρ => character (G.subtype.comp ρ) (g i) :=
      funext fun ρ => (key L g hg ρ).trans
        (by simp [Finset.prod_apply])
    rw [map_smul, e]
    exact (traceFunctionAlgebra _ G).smul_mem
      (prod_mem fun i _ => neg_mem (Algebra.subset_adjoin ⟨g i, rfl⟩)) c

/-- The trace map exists on every thickened manifold, with the group elements read in the manifold
itself. -/
theorem exists_isTraceMap_thickening {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
    [IsManifold I ∞ F] [T2Space F] [PathConnectedSpace F]
    (o : ManifoldOrientation (I.prod 𝓘(ℝ)) (F × openUnitInterval)) (x : F)
    (G : Subgroup SL(2, ℂ)) :
    ∃ ψ : SkeinModule o ℂ (-1) →ₗ[ℂ] traceFunctionAlgebra (FundamentalGroup F x) G,
      IsTraceMap ContinuousMap.fst x ψ := by
  have : PathConnectedSpace openUnitInterval := isPathConnected_iff_pathConnectedSpace.1
    ((convex_Ioo (0 : ℝ) 1).isPathConnected ⟨1 / 2, by norm_num⟩)
  exact exists_isTraceMap o ContinuousMap.fst (x, ⟨1 / 2, by norm_num⟩) G

end Canon
