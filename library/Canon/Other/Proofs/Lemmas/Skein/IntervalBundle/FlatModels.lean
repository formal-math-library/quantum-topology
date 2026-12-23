import Canon.Other.Proofs.Lemmas.Skein.CurveVelocity
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.ColumnShrink
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.CrossingChart

/-!
# The shadows of the local models over a window

If over a window a link consists of a local model and its straight arms, then its shadow there is
read off the model: a model in one horizontal plane has an embedded shadow, and the crossing has
one transversal double point over the centre.
-/

noncomputable section

open Set Filter Bundle Function Topology Module
open scoped Manifold ContDiff

namespace Canon.Skein

/-- The two branches of the crossing lie in disjoint closed sets. -/
lemma isClosed_branches :
    IsClosed {q : EuclideanSpace ℝ (Fin 3) | q 1 = 0 ∧ q 2 = bend (q 0 ^ 2)} ∧
      IsClosed {q : EuclideanSpace ℝ (Fin 3) | q 0 = 0 ∧ q 2 = 0} ∧
      Disjoint {q : EuclideanSpace ℝ (Fin 3) | q 1 = 0 ∧ q 2 = bend (q 0 ^ 2)}
        {q | q 0 = 0 ∧ q 2 = 0} := by
  have hc : ∀ i : Fin 3, Continuous fun q : EuclideanSpace ℝ (Fin 3) => q i := fun i =>
    PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  refine ⟨(isClosed_eq (hc 1) continuous_const).inter
      (isClosed_eq (hc 2) (continuous_bend.comp ((hc 0).pow 2))),
    (isClosed_eq (hc 0) continuous_const).inter (isClosed_eq (hc 2) continuous_const), ?_⟩
  rw [Set.disjoint_left]
  rintro q ⟨-, h⟩ ⟨h0, h2⟩
  rw [h2, h0] at h
  exact (bend_pos (s := (0 : ℝ) ^ 2) (by norm_num)).ne h

/-- A curve in the two branches stays near each time in one of them. -/
lemma eventually_branch {x : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hx : ContinuousAt x t)
    (h : ∀ᶠ u in 𝓝 t, x u ∈ crossingModel) :
    (∀ᶠ u in 𝓝 t, x u 1 = 0 ∧ x u 2 = bend (x u 0 ^ 2)) ∨
      ∀ᶠ u in 𝓝 t, x u 0 = 0 ∧ x u 2 = 0 := by
  obtain ⟨h1, h2, hd⟩ := isClosed_branches
  rcases h.self_of_nhds with ht | ht
  · refine .inl ?_
    filter_upwards [h, hx.eventually_mem (h2.isOpen_compl.mem_nhds (disjoint_left.1 hd ht))]
      with u hu hu' using hu.resolve_right hu'
  · refine .inr ?_
    filter_upwards [h, hx.eventually_mem (h1.isOpen_compl.mem_nhds (disjoint_right.1 hd ht))]
      with u hu hu' using hu.resolve_left hu'

end Canon.Skein

namespace Canon.FibreWindow

open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
  {o : ManifoldOrientation J M} {p : M → F} {K : Set (TangentBundle J M)}
  {S T : Set (EuclideanSpace ℝ (Fin 3))} {L : FramedLink J M}

/-- Over the window a link with straight arms lies in its model. -/
lemma exists_space_eq_mem (W : FibreWindow I o p) (hS : IsArmedModel S T)
    (h : AgreesWith W.space K S L)
    (hK : ∀ q, W.space q ∈ TotalSpace.proj '' K ↔ q ∈ T ∧ q ∉ modelBox)
    {y : M} (hy : y ∈ L.image) (hy' : p y ∈ range W.base) :
    ∃ q ∈ S, W.space q = y := by
  obtain ⟨q, hq, -⟩ := W.exists_space_eq hy'
  refine ⟨q, ?_, hq⟩
  rw [FramedLink.image, h.2, image_union] at hy
  rcases hy with hy | ⟨_, ⟨u, hu, rfl⟩, hu'⟩
  · obtain ⟨hqT, hqb⟩ := (hK q).1 (hq ▸ hy)
    refine (hS.outer q ?_).2 hqT
    linarith [le_of_not_gt fun h => hqb ((hS.arms_box q hqT).2 h)]
  · obtain rfl : u = q := W.isPositiveEmbedding.1.injective (hu'.trans hq.symm)
    exact hu.1

/-- Near a time over the window a curve has coordinates, whose horizontal velocity gives that of
the shadow. -/
lemma exists_coord_velocity (W : FibreWindow I o p) (L : FramedLink J M)
    {i : Fin L.numComponents} {t : ℝ} (h : p (L.curve i t) ∈ range W.base) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 3), (∀ᶠ u in 𝓝 t, W.space (x u) = L.curve i u) ∧
      ContDiffAt ℝ ∞ x t ∧ deriv x t ≠ 0 ∧
      L.shadowVelocity I p i t =
        mfderiv 𝓘(ℝ, ℝ × ℝ) I W.base (planeProj (x t)) (planeProj (deriv x t)) := by
  have hev : ∀ᶠ u in 𝓝 t, W.space (W.coord L i u) = L.curve i u :=
    ((L.contMDiff_curve i).continuous.continuousAt.eventually_mem
      (W.isPositiveEmbedding.1.isOpen_range.mem_nhds (W.range_space.symm.subset h))).mono
        fun u hu => W.space_coord L (W.range_space.subset hu)
  have hx := W.contDiffAt_coord L h
  have hd := (hx.differentiableAt (by simp)).hasDerivAt
  refine ⟨_, hev, hx, fun h0 => ?_, ?_⟩
  · refine L.curveVelocity_ne_zero i t ?_
    have he : (fun u => L.curve i u) =ᶠ[𝓝 t] W.space ∘ W.coord L i := hev.mono fun u hu => hu.symm
    show mfderiv 𝓘(ℝ) J (fun u => L.curve i u) t (1 : ℝ) = 0
    rw [he.mfderiv_eq, mfderiv_comp t (W.isPositiveEmbedding.2.1.mdifferentiableAt (by simp))
      (hx.differentiableAt (by simp)).mdifferentiableAt]
    show mfderiv (𝓡 3) J W.space (W.coord L i t) (curveVelocity (𝓡 3) (W.coord L i) t) = 0
    rw [show curveVelocity (𝓡 3) (W.coord L i) t = (0 : EuclideanSpace ℝ (Fin 3)) from
      (Canon.curveVelocity_eq_deriv _ t).trans h0]
    exact map_zero _
  · have hc : ∀ k : Fin 3,
        HasDerivAt (fun u => W.coord L i u k) (deriv (W.coord L i) t k) t := fun k =>
      (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt t hd
    rw [W.shadowVelocity_eq L (hev.mono fun u hu => W.range_space.subset ⟨_, hu⟩)]
    exact congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ) I W.base _) ((hc 0).prodMk (hc 1)).deriv

/-- A curve in a graph over the plane has a moving shadow. -/
lemma shadowVelocity_ne_zero_of_graph (W : FibreWindow I o p) {i : Fin L.numComponents} {t : ℝ}
    (h : p (L.curve i t) ∈ range W.base) {g : ℝ × ℝ → ℝ} (hg : Differentiable ℝ g)
    (hgr : ∀ᶠ u in 𝓝 t, L.curve i u ∈ W.space '' {q | q 2 = g (planeProj q)}) :
    L.shadowVelocity I p i t ≠ 0 := by
  obtain ⟨x, hev, hx, hne, hv⟩ := W.exists_coord_velocity L h
  have hx' : HasDerivAt x (deriv x t) t := (hx.differentiableAt (by simp)).hasDerivAt
  have hz : (fun u => x u 2) =ᶠ[𝓝 t] fun u => g (planeProj (x u)) := by
    filter_upwards [hev, hgr] with u hu ⟨q, hq, hq'⟩
    obtain rfl : q = x u := W.isPositiveEmbedding.1.injective (hq'.trans hu.symm)
    exact hq
  rw [hv]
  intro h0
  have hp0 : planeProj (deriv x t) = 0 :=
    (W.isSurfaceWindow.2.2 (planeProj (x t))).2 (h0.trans (map_zero _).symm)
  obtain ⟨e0, e1⟩ := Prod.ext_iff.1 hp0
  have hc : ∀ k : Fin 3, HasDerivAt (fun u => x u k) (deriv x t k) t := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt t hx'
  have hd : HasDerivAt (fun u => planeProj (x u)) (planeProj (deriv x t)) t :=
    (hc 0).prodMk (hc 1)
  have h2 : deriv x t 2 = 0 := by
    rw [← (hc 2).deriv, hz.deriv_eq]
    refine ((hg _).hasFDerivAt.comp_hasDerivAt t hd).deriv.trans ?_
    rw [hp0, map_zero]
  exact hne (PiLp.ext fun k => by fin_cases k; exacts [e0, e1, h2])

variable [IsManifold I ∞ F] [T2Space M]

omit [IsManifold I ∞ F] [T2Space M] in
/-- Over its window a flat model with straight arms has an immersed shadow without double
points. -/
theorem flat_over_window (W : FibreWindow I o p) (hS : IsArmedModel S T)
    (hflat : ∀ q ∈ S, q 2 = 0) (h : AgreesWith W.space K S L)
    (hK : ∀ q, W.space q ∈ TotalSpace.proj '' K ↔ q ∈ T ∧ q ∉ modelBox) :
    (∀ i t, p (L.curve i t) ∈ range W.base → L.shadowVelocity I p i t ≠ 0) ∧
      ∀ y ∈ L.image, ∀ z ∈ L.image, p y = p z → p y ∈ range W.base → y = z := by
  refine ⟨fun i t hr => ?_, fun y hy z hz e hr => ?_⟩
  · refine W.shadowVelocity_ne_zero_of_graph hr (g := fun _ => 0) (differentiable_const _) ?_
    obtain ⟨x, hev, -⟩ := W.exists_coord_velocity L hr
    filter_upwards [hev] with u hu
    obtain ⟨q, hq, hq'⟩ := W.exists_space_eq_mem hS h hK
      (FramedLink.mem_image_iff.2 ⟨i, u, rfl⟩) ⟨_, by rw [← hu, W.proj_space]⟩
    exact ⟨q, hflat q hq, hq'⟩
  · obtain ⟨q, hq, rfl⟩ := W.exists_space_eq_mem hS h hK hy hr
    obtain ⟨u, hu, rfl⟩ := W.exists_space_eq_mem hS h hK hz (e ▸ hr)
    obtain ⟨e0, e1⟩ := Prod.ext_iff.1 (W.planeProj_eq (e.trans (W.proj_space u)))
    refine congrArg W.space (PiLp.ext fun k => ?_)
    fin_cases k
    exacts [e0, e1, (hflat q hq).trans (hflat u hu).symm]

omit [IsManifold I ∞ F] in
/-- A link in one horizontal plane over a window, and otherwise on a link with regular shadow, has
a regular shadow. -/
theorem isRegularShadow_of_flat (W : FibreWindow I o p) (hp : ContMDiff J I ∞ p)
    (hS : IsArmedModel S T) (hflat : ∀ q ∈ S, q 2 = 0) {L₀ : FramedLink J M}
    {S₀ : Set (EuclideanSpace ℝ (Fin 3))} (h₀ : AgreesWith W.space K S₀ L₀)
    (h₀reg : L₀.IsRegularShadow I p) (h : AgreesWith W.space K S L)
    (hK : ∀ q, W.space q ∈ TotalSpace.proj '' K ↔ q ∈ T ∧ q ∉ modelBox) :
    L.IsRegularShadow I p := by
  have hin : ∀ y ∈ L.image, y ∈ L₀.image ∨ p y ∈ range W.base := fun y hy => by
    rw [FramedLink.image, h.2, image_union] at hy
    rcases hy with hy | ⟨_, ⟨u, -, rfl⟩, rfl⟩
    · exact .inl (by rw [FramedLink.image, h₀.2, image_union]; exact .inl hy)
    · exact .inr ⟨_, (W.proj_space u).symm⟩
  obtain ⟨himm, hover⟩ := W.flat_over_window hS hflat h hK
  have hmem : ∀ i t, L.curve i t ∈ L.image := fun i t => FramedLink.mem_image_iff.2 ⟨i, t, rfl⟩
  -- off the window the link runs in the other one
  have hloc : ∀ i t, p (L.curve i t) ∉ range W.base →
      ∀ᶠ u in 𝓝 t, L.curve i u ∈ L₀.image := by
    intro i t hout
    have hC : IsClosed (W.space '' Metric.closedBall 0 2) :=
      ((isCompact_closedBall _ _).image W.isPositiveEmbedding.1.continuous).isClosed
    filter_upwards [(L.contMDiff_curve i).continuous.continuousAt.eventually_mem
      (hC.isOpen_compl.mem_nhds fun ⟨q, _, hq⟩ => hout ⟨_, hq ▸ (W.proj_space q).symm⟩)] with u hu
    have hy := hmem i u
    rw [FramedLink.image, h.2, image_union] at hy
    rcases hy with hy | ⟨_, ⟨q, hq, rfl⟩, hq'⟩
    · rw [FramedLink.image, h₀.2, image_union]; exact .inl hy
    · refine absurd ⟨q, ?_, hq'⟩ hu
      have hb : ∀ k, q k ^ 2 < 1 := fun k => (sq_lt_one_iff_abs_lt_one _).2 (hq.2 k)
      rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_iff, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
      exact ⟨by norm_num, by linarith [hb 0, hb 1, hb 2]⟩
  refine ⟨fun i t => ?_, fun i t => ?_, fun i j s t e hne => ?_, fun y hy z hz w hw eyz eyw => ?_⟩
  · rcases hin _ (hmem i t) with h' | ⟨z, hz⟩
    · obtain ⟨j, s, hs⟩ := FramedLink.mem_image_iff.1 h'
      exact hs ▸ h₀reg.isInteriorPoint j s
    · exact hz ▸ (W.isSurfaceWindow.2.2 z).1
  · by_cases hr : p (L.curve i t) ∈ range W.base
    · exact himm i t hr
    · obtain ⟨j, s, -, c, hc, hv⟩ := FramedLink.exists_shadowVelocity_smul (I := I) hp (hloc i t hr)
      rw [hv]
      exact smul_ne_zero hc (h₀reg.immersed j s)
  · by_cases hr : p (L.curve i s) ∈ range W.base
    · exact absurd (hover _ (hmem i s) _ (hmem j t) e hr) hne
    · obtain ⟨a, s', hs', c, hc, hv⟩ :=
        FramedLink.exists_shadowVelocity_smul (I := I) hp (hloc i s hr)
      obtain ⟨b, t', ht', d, hd, hv'⟩ :=
        FramedLink.exists_shadowVelocity_smul (I := I) hp (hloc j t (e ▸ hr))
      rw [hv, hv']
      have hli := h₀reg.transverse a b s' t' (by rw [hs', ht']; exact e)
          (by rw [hs', ht']; exact hne)
      refine LinearIndependent.pair_iff.2 fun u v huv => ?_
      rw [smul_smul, smul_smul] at huv
      obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 hli _ _ huv
      exact ⟨(mul_eq_zero.1 h1).resolve_right hc, (mul_eq_zero.1 h2).resolve_right hd⟩
  · by_cases hr : p y ∈ range W.base
    · exact .inl (hover y hy z hz eyz hr)
    · refine h₀reg.noTriple y ((hin y hy).resolve_right hr) z
        ((hin z hz).resolve_right (eyz ▸ hr)) w ((hin w hw).resolve_right (eyw ▸ hr)) eyz eyw

omit [IsManifold I ∞ F] [T2Space M] in
/-- Over its window a crossing with straight arms has an immersed shadow with one double point,
which is transversal and over the centre. -/
theorem crossing_over_window (W : FibreWindow I o p) (hS : IsArmedModel crossingModel T)
    (h : AgreesWith W.space K crossingModel L)
    (hK : ∀ q, W.space q ∈ TotalSpace.proj '' K ↔ q ∈ T ∧ q ∉ modelBox) :
    (∀ i t, p (L.curve i t) ∈ range W.base → L.shadowVelocity I p i t ≠ 0) ∧
    (∀ i j s t, p (L.curve i s) ∈ range W.base → p (L.curve i s) = p (L.curve j t) →
      L.curve i s ≠ L.curve j t → p (L.curve i s) = W.base 0 ∧
        LinearIndependent ℝ (M := E) ![L.shadowVelocity I p i s, L.shadowVelocity I p j t]) ∧
    ∀ y ∈ L.image, ∀ z ∈ L.image, ∀ w ∈ L.image, p y ∈ range W.base →
      p y = p z → p y = p w → y = z ∨ y = w ∨ z = w := by
  have hmem : ∀ i t, L.curve i t ∈ L.image := fun i t => FramedLink.mem_image_iff.2 ⟨i, t, rfl⟩
  have hin : ∀ i t, p (L.curve i t) ∈ range W.base → ∀ x : ℝ → EuclideanSpace ℝ (Fin 3),
      (∀ᶠ u in 𝓝 t, W.space (x u) = L.curve i u) → ∀ᶠ u in 𝓝 t, x u ∈ crossingModel := by
    intro i t _ x hev
    filter_upwards [hev] with u hu
    obtain ⟨q, hq, hq'⟩ := W.exists_space_eq_mem hS h hK (hmem i u)
      ⟨_, by rw [← hu, W.proj_space]⟩
    rwa [W.isPositiveEmbedding.1.injective (hu.trans hq'.symm)]
  have himm : ∀ i t, p (L.curve i t) ∈ range W.base → L.shadowVelocity I p i t ≠ 0 := by
    intro i t hr
    obtain ⟨x, hev, hx, -, -⟩ := W.exists_coord_velocity L hr
    rcases eventually_branch hx.continuousAt (hin i t hr x hev) with hb | hb
    · refine W.shadowVelocity_ne_zero_of_graph hr (g := fun z => bend (z.1 ^ 2))
        (((contDiff_bend.comp (contDiff_fst.pow 2)).differentiable (by simp))) ?_
      filter_upwards [hev, hb] with u hu hbu using ⟨_, hbu.2, hu⟩
    · refine W.shadowVelocity_ne_zero_of_graph hr (g := fun _ => 0) (differentiable_const _) ?_
      filter_upwards [hev, hb] with u hu hbu using ⟨_, hbu.2, hu⟩
  refine ⟨himm, fun i j s t hr e hne => ?_, fun y hy z hz w hw hr eyz eyw => ?_⟩
  · obtain ⟨x, hev, hx, -, hv⟩ := W.exists_coord_velocity L hr
    obtain ⟨x', hev', hx', -, hv'⟩ := W.exists_coord_velocity L (e ▸ hr)
    have hpp : planeProj (x s) = planeProj (x' t) := by
      refine W.planeProj_eq ?_
      rw [hev.self_of_nhds, e, ← hev'.self_of_nhds, W.proj_space]
    obtain ⟨e0, e1⟩ := Prod.ext_iff.1 hpp
    simp only [planeProj] at e0 e1
    have hxx : x s ≠ x' t := fun he =>
      hne (by rw [← hev.self_of_nhds, he, hev'.self_of_nhds])
    have hnz := himm i s hr
    have hnz' := himm j t (e ▸ hr)
    have hzero : ∀ {a : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (k : Fin 3),
        ContDiffAt ℝ ∞ γ a → (∀ᶠ u in 𝓝 a, γ u k = 0) → deriv γ a k = 0 := fun {a γ} k hγ h0 => by
      refine ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt a
        (hγ.differentiableAt (by simp)).hasDerivAt).deriv.symm.trans ?_
      exact (EventuallyEq.deriv_eq (h0.mono fun u hu => hu)).trans (deriv_const a 0)
    -- one branch is in each axis
    have main : ∀ {v v' : EuclideanSpace ℝ (Fin 3)}, v 1 = 0 → v' 0 = 0 →
        mfderiv 𝓘(ℝ, ℝ × ℝ) I W.base (planeProj (x s)) (planeProj v) ≠ 0 →
        mfderiv 𝓘(ℝ, ℝ × ℝ) I W.base (planeProj (x s)) (planeProj v') ≠ 0 →
        LinearIndependent ℝ (M := E) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I W.base (planeProj (x s)) (planeProj v),
          mfderiv 𝓘(ℝ, ℝ × ℝ) I W.base (planeProj (x s)) (planeProj v')] := by
      intro v v' hv1 hv0 hn hn'
      let D : ℝ × ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ × ℝ) I W.base (planeProj (x s))
      refine LinearIndependent.pair_iff.2 fun a b hab => ?_
      have hab' : a • D (planeProj v) + b • D (planeProj v') = 0 := hab
      rw [← map_smul, ← map_smul, ← map_add] at hab'
      have hz := (W.isSurfaceWindow.2.2 (planeProj (x s))).2
        (hab'.trans (map_zero D).symm : D _ = D 0)
      simp [planeProj, hv1, hv0] at hz
      obtain ⟨hza, hzb⟩ : a * v 0 = 0 ∧ b * v' 1 = 0 := Prod.ext_iff.1 hz
      refine ⟨(mul_eq_zero.1 hza).resolve_right fun h => hn ?_,
        (mul_eq_zero.1 hzb).resolve_right fun h => hn' ?_⟩
      · show D (planeProj v) = 0
        rw [show planeProj v = 0 from Prod.ext h hv1, map_zero]
      · show D (planeProj v') = 0
        rw [show planeProj v' = 0 from Prod.ext hv0 h, map_zero]
    have hcentre : ∀ q : EuclideanSpace ℝ (Fin 3), q 0 = 0 → q 1 = 0 → W.space q = L.curve i s →
        p (L.curve i s) = W.base 0 := fun q h0 h1 hq => by
      rw [← hq, W.proj_space, show planeProj q = 0 from Prod.ext h0 h1]
    rw [hv, hv', ← hpp]
    rw [hv] at hnz
    rw [hv', ← hpp] at hnz'
    rcases eventually_branch hx.continuousAt (hin i s hr x hev),
      eventually_branch hx'.continuousAt (hin j t (e ▸ hr) x' hev') with ⟨hb | hb, hb' | hb'⟩
    · refine absurd (PiLp.ext fun k => ?_) hxx
      fin_cases k
      exacts [e0, e1, by simp [hb.self_of_nhds.2, hb'.self_of_nhds.2, e0]]
    · exact ⟨hcentre _ (e0.trans hb'.self_of_nhds.1) hb.self_of_nhds.1 hev.self_of_nhds,
        main (hzero 1 hx (hb.mono fun u hu => hu.1)) (hzero 0 hx' (hb'.mono fun u hu => hu.1))
          hnz hnz'⟩
    · refine ⟨hcentre _ hb.self_of_nhds.1 (e1.trans hb'.self_of_nhds.1) hev.self_of_nhds,
        LinearIndependent.pair_symm_iff.1 ?_⟩
      exact main (hzero 1 hx' (hb'.mono fun u hu => hu.1)) (hzero 0 hx (hb.mono fun u hu => hu.1))
        hnz' hnz
    · refine absurd (PiLp.ext fun k => ?_) hxx
      fin_cases k
      exacts [e0, e1, by simp [hb.self_of_nhds.2, hb'.self_of_nhds.2]]
  · obtain ⟨a, ha, rfl⟩ := W.exists_space_eq_mem hS h hK hy hr
    obtain ⟨b, hb, rfl⟩ := W.exists_space_eq_mem hS h hK hz (eyz ▸ hr)
    obtain ⟨c, hc, rfl⟩ := W.exists_space_eq_mem hS h hK hw (eyw ▸ hr)
    obtain ⟨p0, p1⟩ := Prod.ext_iff.1 (W.planeProj_eq (eyz.trans (W.proj_space b)))
    obtain ⟨r0, r1⟩ := Prod.ext_iff.1 (W.planeProj_eq (eyw.trans (W.proj_space c)))
    simp only [planeProj] at p0 p1 r0 r1
    have hup : ∀ {u v : EuclideanSpace ℝ (Fin 3)}, u 0 = v 0 → u 1 = v 1 →
        u 2 = v 2 → W.space u = W.space v := fun h0 h1 h2 =>
      congrArg W.space (PiLp.ext fun k => by fin_cases k; exacts [h0, h1, h2])
    rcases ha, hb, hc with ⟨a' | a', b' | b', c' | c'⟩
    · exact .inl (hup p0 p1 (by rw [a'.2, b'.2, p0]))
    · exact .inl (hup p0 p1 (by rw [a'.2, b'.2, p0]))
    · exact .inr (.inl (hup r0 r1 (by rw [a'.2, c'.2, r0])))
    · exact .inr (.inr (hup (p0.symm.trans r0) (p1.symm.trans r1) (by rw [b'.2, c'.2])))
    · exact .inr (.inr (hup (p0.symm.trans r0) (p1.symm.trans r1)
        (by rw [b'.2, c'.2, p0.symm.trans r0])))
    · exact .inr (.inl (hup r0 r1 (by rw [a'.2, c'.2])))
    · exact .inl (hup p0 p1 (by rw [a'.2, b'.2]))
    · exact .inl (hup p0 p1 (by rw [a'.2, b'.2]))

end Canon.FibreWindow

end
