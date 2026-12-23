import Canon.Lemmas.Links.Geometry.EmbeddingIsotopy
import Canon.Published2.FramedConfiguration.Stabilize
import Canon.Published3.ConfigurationSpace.StrandLoop.Sanity
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Tests of the stabilization maps

* When the order of the points and the framings are forgotten, the stabilization map becomes the map
  `c ↦ e(c) ∪ {p}` from the subsets with `n` elements to those with `n + 1` elements.
* To add a point and to forget it again is homotopic to the identity.
* Euclidean space is pushed into its open unit ball, which makes room for every point outside.
* On the line, the exponential function makes room for the point `0`.
* A closed manifold has no room for a new point, and the reflection of the line is not isotopic to
  the identity.
-/

namespace Published2.FramedConfiguration.StabilizeSanity

open Function Published.Geometry Set
open Published3 (configurationPoints)
open scoped ContDiff Manifold

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace E M] {e : M → M}

/-- An embedding that is isotopic to the identity is a smooth embedding. -/
theorem isSmoothEmbedding_of_isPush (he : IsPush 𝓘(ℝ, E) e) :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e := by
  obtain ⟨σ, hσ, -, h1⟩ := he
  exact funext h1 ▸ hσ.isSmoothEmbedding 1

variable [IsManifold 𝓘(ℝ, E) ∞ M] {n : ℕ} {p : TangentBundle 𝓘(ℝ, E) M}
  (he : IsPush 𝓘(ℝ, E) e) (hp : p.proj ∉ range e) (hv : p.snd ≠ 0)

/-- The old points are pushed by `e`, and their vectors by its derivative. -/
theorem stabilize_castSucc (x : space 𝓘(ℝ, E) M (Fin n)) (i : Fin n) :
    (stabilize he hp hv x).1 i.castSucc = tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) e (x.1 i) :=
  Fin.snoc_castSucc (α := fun _ => TangentBundle 𝓘(ℝ, E) M) p
    (fun i => tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) e (x.1 i)) i

/-- The new point is the last one. -/
theorem stabilize_last (x : space 𝓘(ℝ, E) M (Fin n)) :
    (stabilize he hp hv x).1 (Fin.last n) = p :=
  Fin.snoc_last (α := fun _ => TangentBundle 𝓘(ℝ, E) M) p
    (fun i => tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) e (x.1 i))

/-! ### Without order and framings -/

/-- The unordered configuration of the points of a framed configuration. -/
def points (x : space 𝓘(ℝ, E) M (Fin n)) : UnorderedConfigurationSpace (Fin n) M :=
  .mk ⟨fun i => (x.1 i).proj, x.2.1⟩

/-- The set of the points of a configuration to which `p` has been added. -/
theorem configurationPoints_stabilize (x : space 𝓘(ℝ, E) M (Fin n)) :
    configurationPoints (points (stabilize he hp hv x)) =
      insert p.proj (e '' configurationPoints (points x)) := by
  have h := Fin.range_snoc (fun i => tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) e (x.1 i)) p
  refine ((range_comp Bundle.TotalSpace.proj _).trans
    (congrArg (image Bundle.TotalSpace.proj) h)).trans ?_
  rw [image_insert_eq, ← range_comp]
  exact congrArg (insert p.proj) (range_comp e fun i => (x.1 i).proj)

/-- **McDuff's map.**  There is exactly one continuous map from the unordered configurations of `n`
points to those of `n + 1` points that sends the set `c` of points to `e(c) ∪ {p}`, and the
stabilization map lies over it. -/
theorem existsUnique_unordered :
    ∃! f : C(UnorderedConfigurationSpace (Fin n) M, UnorderedConfigurationSpace (Fin (n + 1)) M),
      (∀ c, configurationPoints (f c) = insert p.proj (e '' configurationPoints c)) ∧
        ∀ x, f (points x) = points (stabilize he hp hv x) := by
  have hsm := isSmoothEmbedding_of_isPush he
  let g : TopCat.configurationSpace (Fin n) M → TopCat.configurationSpace (Fin (n + 1)) M :=
    fun w => ⟨Fin.snoc (α := fun _ => M) (e ∘ w.1) p.proj, Fin.snoc_injective_iff.2
      ⟨hsm.isEmbedding.injective.comp w.2, fun ⟨i, hi⟩ => hp ⟨_, hi⟩⟩⟩
  have hg : Continuous g := by
    refine UnorderedConfigurationSpace.continuous_tuple fun k => ?_
    induction k using Fin.lastCases with
    | last => simpa [g] using continuous_const
    | cast k =>
      simpa [g, comp_def] using hsm.isEmbedding.continuous.comp
        (UnorderedConfigurationSpace.continuous_entry k)
  have hr (w) : configurationPoints (.mk (g w)) = insert p.proj (e '' range w.1) :=
    (Fin.range_snoc _ _).trans (by rw [range_comp])
  have hτ (τ : Equiv.Perm (Fin n)) (w) :
      UnorderedConfigurationSpace.mk (g (UnorderedConfigurationSpace.permute τ w)) = .mk (g w) := by
    refine Published3.StrandLoopSanity.configurationPoints_injective ?_
    rw [hr, hr]
    exact congrArg (fun s => insert p.proj (e '' s)) (τ.surjective.range_comp w.1)
  refine ⟨⟨UnorderedConfigurationSpace.descend (fun w => .mk (g w)) hτ,
    UnorderedConfigurationSpace.continuous_descend hτ
      (UnorderedConfigurationSpace.continuous_mk.comp hg)⟩, ⟨fun c => ?_, fun x => ?_⟩,
    fun f hf => ContinuousMap.ext fun c => ?_⟩
  · obtain ⟨w, rfl⟩ := UnorderedConfigurationSpace.mk_surjective c
    exact hr w
  · exact Published3.StrandLoopSanity.configurationPoints_injective
      ((hr _).trans (configurationPoints_stabilize he hp hv x).symm)
  · obtain ⟨w, rfl⟩ := UnorderedConfigurationSpace.mk_surjective c
    exact Published3.StrandLoopSanity.configurationPoints_injective ((hf.1 _).trans (hr w).symm)

/-! ### Forgetting the new point -/

/-- Tangent vectors move continuously along an isotopy. -/
theorem continuous_tangentMap_isotopy {σ : M × unitInterval → M}
    (hσ : IsEmbeddingIsotopy 𝓘(ℝ, E) 𝓘(ℝ, E) σ) :
    Continuous fun q : TangentBundle 𝓘(ℝ, E) M × unitInterval =>
      tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) (fun x => σ (x, q.2)) q.1 := by
  have h : (fun q : TangentBundle 𝓘(ℝ, E) M × unitInterval =>
      tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) (fun x => σ (x, q.2)) q.1) =
      fun q => tangentMap (𝓘(ℝ, E).prod (𝓡∂ 1)) 𝓘(ℝ, E) σ
        ((equivTangentBundleProd 𝓘(ℝ, E) M (𝓡∂ 1) unitInterval).symm
          (q.1, Bundle.zeroSection (EuclideanSpace ℝ (Fin 1)) (TangentSpace (𝓡∂ 1)) q.2)) := by
    funext q
    have hc := tangentMap_comp_at (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E).prod (𝓡∂ 1)) (I'' := 𝓘(ℝ, E))
      (f := fun x : M => (x, q.2)) (g := σ) q.1 (hσ.contMDiff.mdifferentiableAt (by simp))
      ((contMDiff_id.prodMk contMDiff_const).mdifferentiableAt (n := 1) one_ne_zero)
    rw [tangentMap_prod_left] at hc
    exact hc
  rw [h]
  exact (hσ.contMDiff.continuous_tangentMap (by simp)).comp
    ((contMDiff_equivTangentBundleProd_symm (n := 0)).continuous.comp (continuous_fst.prodMk
      ((Bundle.contMDiff_zeroSection (IB := 𝓡∂ 1) (n := 0) ℝ _).continuous.comp continuous_snd)))

/-- To add a point and to forget it again is homotopic to the identity. -/
theorem homotopic_forget_stabilize :
    ∃ F : C(space 𝓘(ℝ, E) M (Fin (n + 1)), space 𝓘(ℝ, E) M (Fin n)),
      (∀ x i, (F x).1 i = x.1 i.castSucc) ∧
        (F.comp (stabilize he hp hv)).Homotopic (ContinuousMap.id _) := by
  let F : C(space 𝓘(ℝ, E) M (Fin (n + 1)), space 𝓘(ℝ, E) M (Fin n)) :=
    { toFun := fun x => ⟨fun i => x.1 i.castSucc, x.2.1.comp (Fin.castSucc_injective n),
        fun i => x.2.2 i.castSucc⟩
      continuous_toFun := Continuous.subtype_mk (continuous_pi fun i =>
        (continuous_apply (A := fun _ : Fin (n + 1) => TangentBundle 𝓘(ℝ, E) M)
          (Fin.castSucc i)).comp continuous_subtype_val) _ }
  refine ⟨F, fun _ _ => rfl, ?_⟩
  obtain ⟨σ, hσ, h0, h1⟩ := id he
  have hinj (t : unitInterval) (x : M) :=
    (hσ.isSmoothEmbedding t).isImmersion.injective_mfderiv (by simp) x
  refine ContinuousMap.Homotopic.symm ⟨⟨⟨fun q => ⟨fun i =>
    tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) (fun y => σ (y, q.1)) (q.2.1 i),
      (hσ.isSmoothEmbedding q.1).isEmbedding.injective.comp q.2.2.1, fun i h =>
        q.2.2.2 i (hinj q.1 _ (h.trans (map_zero _).symm))⟩, ?_⟩, fun x => ?_, fun x => ?_⟩⟩
  · refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    exact (continuous_tangentMap_isotopy hσ).comp (f := fun q : unitInterval ×
      space 𝓘(ℝ, E) M (Fin n) => (q.2.1 i, q.1)) (((continuous_apply i).comp
      (continuous_subtype_val.comp continuous_snd)).prodMk continuous_fst)
  · refine Subtype.ext (funext fun i => ?_)
    change tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) (fun y => σ (y, 0)) (x.1 i) = x.1 i
    rw [funext h0]
    exact congrFun tangentMap_id (x.1 i)
  · refine Subtype.ext (funext fun i => ?_)
    change tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) (fun y => σ (y, 1)) (x.1 i) = _
    rw [funext h1]
    exact (stabilize_castSucc he hp hv x i).symm

/-! ### Closed manifolds -/

/-- Non-example: on a closed manifold there is no room for a new point, since every embedding of it
in itself that is isotopic to the identity is onto. -/
theorem surjective_of_isPush [FiniteDimensional ℝ E] [CompactSpace M] [T2Space M]
    (he : IsPush 𝓘(ℝ, E) e) : Surjective e := by
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace E M
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  intro x
  have hsm := isSmoothEmbedding_of_isPush he
  obtain ⟨σ, hσ, h0, h1⟩ := he
  have hopen : IsOpenMap e := Manifold.isOpenMap_of_bijective_mfderiv
    (hsm.contMDiff.of_le (by simp)) fun y => ⟨hsm.isImmersion.injective_mfderiv (by simp) y,
      Published.Links.EmbeddingIsotopy.surjective_of_injective (E := E) _
        (hsm.isImmersion.injective_mfderiv (by simp) y)⟩
  have hC : IsClopen (e '' connectedComponent x) :=
    ⟨(isClosed_connectedComponent.isCompact.image hsm.isEmbedding.continuous).isClosed,
      hopen _ isOpen_connectedComponent⟩
  have hx : e x ∈ connectedComponent x := by
    have hc : Continuous fun t => σ (x, t) := hσ.contMDiff.continuous.comp (by fun_prop)
    exact (isPreconnected_range hc).subset_connectedComponent ⟨0, h0 x⟩ ⟨1, h1 x⟩
  obtain ⟨y, -, hy⟩ := hC.connectedComponent_subset ⟨x, mem_connectedComponent, rfl⟩
    (connectedComponent_eq hx ▸ mem_connectedComponent)
  exact ⟨y, hy⟩

end General

/-! ### Examples -/

section Examples

/-- A smooth family of injective maps with injective derivatives that starts at the identity of a
finite-dimensional space leads to an embedding that is isotopic to the identity. -/
theorem isPush_of_injective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {σ : ℝ → E → E} (hσ : ContDiff ℝ ∞ fun q : ℝ × E => σ q.1 q.2)
    (h0 : ∀ x, σ 0 x = x) (hi : ∀ t ∈ Icc (0 : ℝ) 1, Injective (σ t))
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, Injective (fderiv ℝ (σ t) x)) : IsPush 𝓘(ℝ, E) (σ 1) := by
  refine ⟨fun q => σ q.2 q.1, (Published.Links.EmbeddingIsotopy.iff_injective _).2
    ⟨?_, fun t => ⟨hi t t.2, fun x => mfderiv_eq_fderiv (𝕜 := ℝ) (f := σ t) ▸ hd t t.2 x⟩⟩,
      h0, fun x => rfl⟩
  have h' : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ fun p : ℝ × E => σ p.1 p.2 := by
    have := hσ.contMDiff
    rwa [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at this
  exact h'.comp ((contMDiff_subtypeVal_Icc.comp contMDiff_snd).prodMk contMDiff_fst)

/-- Example: Euclidean space is pushed into its open unit ball. -/
theorem isPush_ball {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : IsPush 𝓘(ℝ, E) fun x : E => (√(1 + ‖x‖ ^ 2))⁻¹ • x := by
  let σ (t : ℝ) (x : E) : E := (√(1 + t ^ 2 * ‖x‖ ^ 2))⁻¹ • x
  let τ (t : ℝ) (y : E) : E := (√(1 - t ^ 2 * ‖y‖ ^ 2))⁻¹ • y
  have h (t : ℝ) (x : E) : 0 < 1 + t ^ 2 * ‖x‖ ^ 2 := by positivity
  have h' (t : ℝ) (x : E) : 1 - t ^ 2 * ‖σ t x‖ ^ 2 = (1 + t ^ 2 * ‖x‖ ^ 2)⁻¹ := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow,
      Real.sq_sqrt (h t x).le]
    field_simp [(h t x).ne']
    ring
  have hσ : ContDiff ℝ ∞ fun q : ℝ × E => σ q.1 q.2 :=
    (((contDiff_const.add ((contDiff_fst.pow 2).mul (contDiff_snd.norm_sq ℝ))).sqrt
      fun q => (h q.1 q.2).ne').inv fun q => (Real.sqrt_pos.2 (h q.1 q.2)).ne').smul contDiff_snd
  have hτ (t : ℝ) (x : E) : DifferentiableAt ℝ (τ t) (σ t x) := by
    have hx := (h' t x).symm ▸ inv_pos.2 (h t x)
    exact (((((differentiable_id.norm_sq ℝ).const_mul (t ^ 2)).const_sub 1 _).sqrt hx.ne').inv
      (Real.sqrt_pos.2 hx).ne').smul differentiableAt_id
  have hl (t : ℝ) (x : E) : τ t (σ t x) = x := by
    change (√(1 - t ^ 2 * ‖σ t x‖ ^ 2))⁻¹ • σ t x = x
    rw [h', Real.sqrt_inv, inv_inv, smul_inv_smul₀ (Real.sqrt_pos.2 (h t x)).ne']
  have key : IsPush 𝓘(ℝ, E) (σ 1) := isPush_of_injective hσ (fun x => by simp [σ])
    (fun t _ => LeftInverse.injective (hl t)) fun t _ x => by
      have hd : DifferentiableAt ℝ (σ t) x :=
        (hσ.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) x
      have hc : fderiv ℝ (τ t) (σ t x) ∘L fderiv ℝ (σ t) x = .id ℝ E := by
        rw [← fderiv_comp x (hτ t x) hd, show τ t ∘ σ t = id from funext (hl t), fderiv_id]
      exact LeftInverse.injective fun v => congrArg (fun L : E →L[ℝ] E => L v) hc
  simpa [σ] using key

/-- So there is room for every point outside the open unit ball. -/
theorem notMem_range_ball {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {p : E}
    (hp : 1 ≤ ‖p‖) : p ∉ range fun x : E => (√(1 + ‖x‖ ^ 2))⁻¹ • x := by
  rintro ⟨x, rfl⟩
  refine hp.not_gt ?_
  have h : ‖x‖ < √(1 + ‖x‖ ^ 2) := Real.lt_sqrt_of_sq_lt (by linarith)
  rw [norm_smul, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    inv_mul_lt_iff₀ (by positivity)]
  simpa using h

/-- Example: on the line, the exponential function is isotopic to the identity. -/
theorem isPush_exp : IsPush 𝓘(ℝ, ℝ) Real.exp := by
  have hd (t x : ℝ) : HasDerivAt (fun x => (1 - t) * x + t * Real.exp x)
      ((1 - t) * 1 + t * Real.exp x) x :=
    ((hasDerivAt_id x).const_mul (1 - t)).add ((Real.hasDerivAt_exp x).const_mul t)
  have hpos {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (x : ℝ) : 0 < (1 - t) * 1 + t * Real.exp x := by
    rcases ht.1.eq_or_lt with h | h
    · simp [← h]
    · have := mul_pos h (Real.exp_pos x)
      linarith [ht.2]
  have key : IsPush 𝓘(ℝ, ℝ) fun x : ℝ => (1 - 1) * x + 1 * Real.exp x :=
    isPush_of_injective (σ := fun t x => (1 - t) * x + t * Real.exp x) (by fun_prop) (by simp)
      (fun t ht => (strictMono_of_deriv_pos fun x => (hd t x).deriv ▸ hpos ht x).injective)
      fun t ht x v w h => by
        rw [(hd t x).hasFDerivAt.fderiv] at h
        exact mul_right_cancel₀ (hpos ht x).ne' h
  simpa using key

/-- The points `0` and `1` of the line, each with the vector `1`. -/
def pair : space 𝓘(ℝ, ℝ) ℝ (Fin 2) :=
  ⟨![⟨0, (1 : ℝ)⟩, ⟨1, (1 : ℝ)⟩], fun i j h => by
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by simp), fun i => by
      fin_cases i <;> exact one_ne_zero (α := ℝ)⟩

/-- Example: on the line, the exponential function takes the points `0` and `1` to `1` and `e`, with
the vectors `1` and `e`, and makes room for the point `0`. -/
theorem stabilize_exp : (stabilize (p := ⟨0, (1 : ℝ)⟩) isPush_exp
    (fun ⟨x, hx⟩ => Real.exp_ne_zero x hx) (one_ne_zero (α := ℝ)) pair).1 =
      ![⟨1, (1 : ℝ)⟩, ⟨Real.exp 1, (Real.exp 1 : ℝ)⟩, ⟨0, (1 : ℝ)⟩] := by
  have h (t : ℝ) : tangentMap 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) Real.exp ⟨t, (1 : ℝ)⟩ =
      ⟨Real.exp t, (Real.exp t : ℝ)⟩ := by
    have e : fderiv ℝ Real.exp t 1 = Real.exp t := by simp
    exact congrArg (Bundle.TotalSpace.mk _) ((congrArg (fun L : ℝ →L[ℝ] ℝ => L 1)
      mfderiv_eq_fderiv).trans e)
  funext i
  fin_cases i
  · exact (h 0).trans (by rw [Real.exp_zero]; rfl)
  · exact h 1
  · rfl

/-- Non-example: the reflection of the line is a smooth embedding, but it is not isotopic to the
identity. -/
theorem not_isPush_neg : ¬ IsPush 𝓘(ℝ, ℝ) fun x : ℝ => -x := by
  rintro ⟨σ, hσ, h0, h1⟩
  have hc : Continuous fun t => σ (1, t) - σ (0, t) := by
    have := hσ.contMDiff.continuous
    fun_prop
  obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge hc (c := 0)
    ⟨1, by rw [h1, h1]; norm_num⟩ ⟨0, by rw [h0, h0]; norm_num⟩
  exact one_ne_zero ((hσ.isSmoothEmbedding t).isEmbedding.injective (sub_eq_zero.1 ht))

end Examples

end Published2.FramedConfiguration.StabilizeSanity
