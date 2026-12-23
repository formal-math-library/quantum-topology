import Canon.Other.Proofs.Lemmas.Manifold.Cylinder
import Canon.Other.Proofs.Lemmas.Manifold.StraightCollar
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.TQFT.Bordism
import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# A cylinder inside a collar

Along a collar the manifold is pushed off the part below height one by a self-embedding that is the
identity high in the collar and off it, and the cylinder is embedded onto that part, the outgoing
end at the boundary. A homotopy from the identity to a retraction takes the pushed manifold back.

## Main definitions

* `Canon.CollarStretch.push`, `Canon.CollarStretch.cylinderPart`, `Canon.CollarStretch.retract`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.CollarStretch

open Canon.Manifold

/-- The stretched height. -/
def pushCoord (z : EuclideanHalfSpace 1) : EuclideanHalfSpace 1 :=
  halfLineMk (stretch (halfLineCoord z))

lemma one_le_stretch {s : ℝ} (hs : 0 ≤ s) : 1 ≤ stretch s :=
  (stretch_of_le zero_le_one).ge.trans' (by norm_num) |>.trans (strictMono_stretch.monotone hs)

lemma halfLineCoord_pushCoord (z : EuclideanHalfSpace 1) :
    halfLineCoord (pushCoord z) = stretch (halfLineCoord z) := by
  rw [pushCoord, halfLineCoord_mk, max_eq_left]
  exact zero_le_one.trans (one_le_stretch (halfLineCoord_nonneg z))

lemma pushCoord_of_le {z : EuclideanHalfSpace 1} (hz : 5 ≤ halfLineCoord z) : pushCoord z = z := by
  rw [pushCoord, stretch_of_ge hz, halfLineMk_coord]

lemma pushCoord_injective : Injective pushCoord := fun a b h => by
  have := congrArg halfLineCoord h
  rw [halfLineCoord_pushCoord, halfLineCoord_pushCoord] at this
  exact halfLineCoord_injective (strictMono_stretch.injective this)

lemma contMDiff_pushCoord : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ pushCoord :=
  contMDiffOn_halfLineMk.comp_contMDiff (contDiff_stretch.contMDiff.comp contMDiff_halfLineCoord)
    fun z => zero_le_one.trans (one_le_stretch (halfLineCoord_nonneg z))

lemma hasMFDerivAt_halfLineCoord (z : EuclideanHalfSpace 1) :
    HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ) halfLineCoord z
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) :=
  ((EuclideanSpace.proj (0 : Fin 1) :
    EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt.hasMFDerivAt).comp z (𝓡∂ 1).hasMFDerivAt

lemma differential_pushCoord (z : EuclideanHalfSpace 1) (w : EuclideanSpace ℝ (Fin 1)) :
    differential (𝓡∂ 1) (𝓡∂ 1) pushCoord z w 0 = deriv stretch (halfLineCoord z) * w 0 := by
  have hs : HasDerivAt stretch (deriv stretch (halfLineCoord z)) (halfLineCoord z) :=
    ((contDiff_stretch.differentiable (by simp)) _).hasDerivAt
  have h1 := mfderiv_comp z (hasMFDerivAt_halfLineCoord (pushCoord z)).mdifferentiableAt
    (contMDiff_pushCoord.mdifferentiable (by simp) z)
  have h2 : mfderiv (𝓡∂ 1) 𝓘(ℝ) (halfLineCoord ∘ pushCoord) z =
      (mfderiv 𝓘(ℝ) 𝓘(ℝ) stretch (halfLineCoord z)).comp
        (mfderiv (𝓡∂ 1) 𝓘(ℝ) halfLineCoord z) := by
    rw [show halfLineCoord ∘ pushCoord = stretch ∘ halfLineCoord from
      funext halfLineCoord_pushCoord]
    exact mfderiv_comp z hs.differentiableAt.mdifferentiableAt
      (hasMFDerivAt_halfLineCoord z).mdifferentiableAt
  rw [h2, (hasMFDerivAt_halfLineCoord z).mfderiv, (hasMFDerivAt_halfLineCoord _).mfderiv,
    hs.hasFDerivAt.hasMFDerivAt.mfderiv] at h1
  exact (DFunLike.congr_fun h1 w).symm.trans ((mul_comm _ _ : w 0 * _ = _ * w 0))

/-- The height in the collar of a time in the cylinder, its outgoing end on the boundary. -/
def cylinderCoord (t : Icc (0 : ℝ) 1) : EuclideanHalfSpace 1 := halfLineMk (1 - (t : ℝ))

lemma halfLineCoord_cylinderCoord (t : Icc (0 : ℝ) 1) :
    halfLineCoord (cylinderCoord t) = 1 - (t : ℝ) := by
  rw [cylinderCoord, halfLineCoord_mk, max_eq_left (by linarith [t.2.2])]

lemma cylinderCoord_injective : Injective cylinderCoord := fun a b h => by
  have := congrArg halfLineCoord h
  rw [halfLineCoord_cylinderCoord, halfLineCoord_cylinderCoord] at this
  exact Subtype.ext (by linarith)

lemma contMDiff_cylinderCoord : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ cylinderCoord :=
  contMDiffOn_halfLineMk.comp_contMDiff
    ((contDiff_const.sub contDiff_id).contMDiff.comp contMDiff_subtypeVal_Icc)
    fun t => sub_nonneg.2 t.2.2

lemma injective_differential_cylinderCoord (t : Icc (0 : ℝ) 1) :
    Injective (differential (𝓡∂ 1) (𝓡∂ 1) cylinderCoord t) := by
  set L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc (0:ℝ) 1 → ℝ) t
  set o : EuclideanSpace ℝ (Fin 1) := (1 : TangentSpace (𝓡∂ 1) t)
  have ho : L o = 1 := mfderiv_subtypeVal_Icc_one t
  have hval : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) t :=
    contMDiff_subtypeVal_Icc.mdifferentiableAt (n := 1) one_ne_zero
  have hf : HasDerivAt (fun s : ℝ => 1 - s) (-1) (t : ℝ) := (hasDerivAt_id (t : ℝ)).const_sub 1
  have h1 := mfderiv_comp t (hasMFDerivAt_halfLineCoord (cylinderCoord t)).mdifferentiableAt
    (contMDiff_cylinderCoord.mdifferentiable (by simp) t)
  have h2 : mfderiv (𝓡∂ 1) 𝓘(ℝ) (halfLineCoord ∘ cylinderCoord) t =
      (mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun s : ℝ => 1 - s) (t : ℝ)).comp
        (mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) t) := by
    rw [show halfLineCoord ∘ cylinderCoord = (fun s : ℝ => 1 - s) ∘ Subtype.val from
      funext halfLineCoord_cylinderCoord]
    exact mfderiv_comp t hf.differentiableAt.mdifferentiableAt hval
  rw [h2, (hasMFDerivAt_halfLineCoord _).mfderiv,
    hf.hasFDerivAt.hasMFDerivAt.mfderiv] at h1
  refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
  have hk : ∀ u, L u * (-1) = differential (𝓡∂ 1) (𝓡∂ 1) cylinderCoord t u 0 := fun u =>
    (DFunLike.congr_fun h1 u :)
  have hL : L w = 0 := by
    have := hk w
    rw [hw] at this
    simpa using this
  have hone : ∀ u : EuclideanSpace ℝ (Fin 1), u = u 0 • EuclideanSpace.single 0 (1 : ℝ) :=
    fun u => by ext i; rw [Subsingleton.elim i 0]; simp
  have he : L (EuclideanSpace.single 0 (1 : ℝ)) ≠ 0 := fun h => by
    rw [hone o, map_smul, h, smul_zero] at ho
    exact zero_ne_one ho
  rw [hone w, map_smul, smul_eq_mul, mul_eq_zero] at hL
  rw [hone w, hL.resolve_right he, zero_smul]

variable {X W : Type*} [TopologicalSpace X] [TopologicalSpace W]
  {c : X × EuclideanHalfSpace 1 → W}

variable (c) in
/-- The manifold pushed along the collar, off the part below height one. -/
def push : W → W := Function.extend c (fun q => c (q.1, pushCoord q.2)) id

variable (c) in
/-- The cylinder laid into the collar below height one. -/
def cylinderPart (p : X × Icc (0 : ℝ) 1) : W := c (p.1, cylinderCoord p.2)

/-- The height moved back by the share `u`. -/
def retractCoord (u : ℝ) (z : EuclideanHalfSpace 1) : EuclideanHalfSpace 1 :=
  halfLineMk ((1 - u) * halfLineCoord z + u * stretchDiffeomorph.symm (halfLineCoord z))

lemma retractCoord_of_le (u : ℝ) {z : EuclideanHalfSpace 1} (hz : 5 ≤ halfLineCoord z) :
    retractCoord u z = z := by
  rw [retractCoord, stretchDiffeomorph_symm_of_ge hz, ← add_mul, sub_add_cancel, one_mul,
    halfLineMk_coord]

lemma retractCoord_zero (z : EuclideanHalfSpace 1) : retractCoord 0 z = z := by
  simp [retractCoord]

lemma retractCoord_pushCoord (z : EuclideanHalfSpace 1) : retractCoord 1 (pushCoord z) = z := by
  rw [retractCoord, sub_self, zero_mul, zero_add, one_mul, halfLineCoord_pushCoord,
    show stretch (halfLineCoord z) = stretchDiffeomorph (halfLineCoord z) from rfl,
    Diffeomorph.symm_apply_apply, halfLineMk_coord]

lemma retractCoord_cylinderCoord (t : Icc (0 : ℝ) 1) : retractCoord 1 (cylinderCoord t) = 0 := by
  rw [retractCoord, sub_self, zero_mul, zero_add, one_mul, halfLineCoord_cylinderCoord,
    stretchDiffeomorph_symm_of_le (by linarith [t.2.1])]
  exact halfLineMk_of_nonpos (by linarith [t.2.1])

lemma retractCoord_bottom {u : ℝ} (hu : 0 ≤ u) : retractCoord u 0 = 0 := by
  rw [retractCoord, halfLineCoord_zero, stretchDiffeomorph_symm_of_le (by norm_num)]
  exact halfLineMk_of_nonpos (by linarith)

variable (c) in
/-- The homotopy moving back along the collar. -/
def retract (u : ℝ) : W → W := Function.extend c (fun q => c (q.1, retractCoord u q.2)) id

variable (hc : IsOpenEmbedding c)
include hc

lemma push_apply (q : X × EuclideanHalfSpace 1) : push c (c q) = c (q.1, pushCoord q.2) :=
  hc.injective.extend_apply _ _ q

omit [TopologicalSpace X] [TopologicalSpace W] hc in
lemma push_of_notMem {m : W} (hm : m ∉ range c) : push c m = m := extend_apply' _ _ _ hm

lemma retract_apply (u : ℝ) (q : X × EuclideanHalfSpace 1) :
    retract c u (c q) = c (q.1, retractCoord u q.2) :=
  hc.injective.extend_apply _ _ q

omit [TopologicalSpace X] [TopologicalSpace W] hc in
lemma retract_of_notMem (u : ℝ) {m : W} (hm : m ∉ range c) : retract c u m = m :=
  extend_apply' _ _ _ hm

variable (c) in
omit hc in
/-- The part of the collar up to height five. -/
def low : Set W := c '' (univ ×ˢ {z | halfLineCoord z ≤ 5})

lemma isClosed_low [CompactSpace X] [T2Space W] : IsClosed (low c) :=
  ((isCompact_univ.prod ((isCompact_Icc (a := (0 : ℝ)) (b := 5)).image continuous_halfLineMk
    |>.of_isClosed_subset (isClosed_le continuous_halfLineCoord continuous_const) fun z hz =>
      ⟨halfLineCoord z, ⟨halfLineCoord_nonneg z, hz⟩, halfLineMk_coord z⟩)).image
    hc.continuous).isClosed

lemma push_of_notMem_low {m : W} (hm : m ∉ low c) : push c m = m := by
  by_cases h : m ∈ range c
  · obtain ⟨q, rfl⟩ := h
    rw [push_apply hc, pushCoord_of_le]
    exact (not_le.1 fun hq => hm ⟨q, ⟨mem_univ _, hq⟩, rfl⟩).le
  · exact push_of_notMem h

lemma retract_of_notMem_low (u : ℝ) {m : W} (hm : m ∉ low c) : retract c u m = m := by
  by_cases h : m ∈ range c
  · obtain ⟨q, rfl⟩ := h
    rw [retract_apply hc, retractCoord_of_le]
    exact (not_le.1 fun hq => hm ⟨q, ⟨mem_univ _, hq⟩, rfl⟩).le
  · exact retract_of_notMem u h

lemma injective_push : Injective (push c) := fun m m' h => by
  by_cases hm : m ∈ range c <;> by_cases hm' : m' ∈ range c
  · obtain ⟨q, rfl⟩ := hm
    obtain ⟨q', rfl⟩ := hm'
    rw [push_apply hc, push_apply hc] at h
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (hc.injective h)
    rw [show q = q' from Prod.ext h₁ (pushCoord_injective h₂)]
  · obtain ⟨q, rfl⟩ := hm
    rw [push_apply hc, push_of_notMem hm'] at h
    exact absurd ⟨_, h⟩ hm'
  · obtain ⟨q, rfl⟩ := hm'
    rw [push_apply hc, push_of_notMem hm] at h
    exact absurd ⟨_, h.symm⟩ hm
  · rwa [push_of_notMem hm, push_of_notMem hm'] at h

lemma injective_cylinderPart : Injective (cylinderPart c) := fun p p' h => by
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (hc.injective h)
  exact Prod.ext h₁ (cylinderCoord_injective h₂)

lemma range_union : range (push c) ∪ range (cylinderPart c) = univ := by
  refine eq_univ_of_forall fun m => ?_
  by_cases hm : m ∈ range c
  · obtain ⟨⟨x, z⟩, rfl⟩ := hm
    rcases le_or_gt 1 (halfLineCoord z) with hz | hz
    · refine Or.inl ⟨c (x, halfLineMk (stretchDiffeomorph.symm (halfLineCoord z))), ?_⟩
      rw [push_apply hc]
      congr 2
      refine halfLineCoord_injective ?_
      have h0 : 0 ≤ stretchDiffeomorph.symm (halfLineCoord z) := by
        rw [← strictMono_stretch.le_iff_le, stretch_of_le zero_le_one, zero_add]
        exact hz.trans (stretchDiffeomorph.apply_symm_apply _).ge
      rw [halfLineCoord_pushCoord, halfLineCoord_mk, max_eq_left h0]
      exact stretchDiffeomorph.apply_symm_apply _
    · refine Or.inr ⟨(x, ⟨1 - halfLineCoord z, by linarith, by linarith [halfLineCoord_nonneg z]⟩),
        ?_⟩
      show c (x, _) = c (x, z)
      congr 2
      exact halfLineCoord_injective (by rw [halfLineCoord_cylinderCoord]; ring)
  · exact Or.inl ⟨m, push_of_notMem hm⟩

lemma range_inter : range (push c) ∩ range (cylinderPart c) =
    push c '' range (fun x => c (x, 0)) := by
  ext m
  constructor
  · rintro ⟨⟨a, rfl⟩, ⟨x, t⟩, ht⟩
    by_cases ha : a ∈ range c
    · obtain ⟨⟨y, z⟩, rfl⟩ := ha
      rw [push_apply hc] at ht
      obtain ⟨rfl, h₂⟩ := Prod.ext_iff.1 (hc.injective ht)
      have h₃ := congrArg halfLineCoord h₂
      rw [halfLineCoord_cylinderCoord, halfLineCoord_pushCoord] at h₃
      have hs : stretch (halfLineCoord z) = stretch 0 := by
        rw [stretch_of_le zero_le_one]
        linarith [t.2.1, one_le_stretch (halfLineCoord_nonneg z)]
      obtain rfl := halfLineCoord_eq_zero.1 (strictMono_stretch.injective hs)
      exact ⟨_, ⟨x, rfl⟩, rfl⟩
    · rw [push_of_notMem ha] at ht
      exact absurd ⟨_, ht⟩ ha
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    refine ⟨⟨_, rfl⟩, (x, 0), ?_⟩
    rw [push_apply hc]
    show c (x, _) = _
    congr 2
    exact halfLineCoord_injective (by
      rw [halfLineCoord_cylinderCoord, halfLineCoord_pushCoord, halfLineCoord_zero,
        stretch_of_le zero_le_one]; simp)

/-- The homotopy is continuous. -/
lemma continuous_retract [CompactSpace X] [T2Space W] :
    Continuous fun p : ℝ × W => retract c p.1 p.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨u, m⟩ => ?_
  by_cases hm : m ∈ low c
  · obtain ⟨q, -, rfl⟩ := hm
    have ho : IsOpenEmbedding (Prod.map id c : ℝ × (X × EuclideanHalfSpace 1) → ℝ × W) :=
      IsOpenEmbedding.id.prodMap hc
    refine (ho.continuousAt_iff (x := (u, q))).1 ?_
    refine ContinuousAt.congr (f := fun p : ℝ × (X × EuclideanHalfSpace 1) =>
      c (p.2.1, retractCoord p.1 p.2.2)) ?_ (Eventually.of_forall fun p =>
        (retract_apply hc p.1 p.2).symm)
    have hsym : Continuous stretchDiffeomorph.symm := stretchDiffeomorph.symm.continuous
    have hcoord : Continuous halfLineCoord := continuous_halfLineCoord
    exact (hc.continuous.comp (Continuous.prodMk (by fun_prop)
      (continuous_halfLineMk.comp (by fun_prop)))).continuousAt
  · refine continuousAt_snd.congr ?_
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
      (((isClosed_low hc)).isOpen_compl.mem_nhds hm)] with p hp
    exact (retract_of_notMem_low hc p.1 hp).symm

end CollarStretch

namespace Bordism

open Canon.Manifold CollarStretch

variable {d : ℕ} {X Y : ClosedOrientedManifold d} (W : Bordism X Y)

lemma eventually_push_eq {m : W.carrier} (hm : m ∉ low W.outCollar) :
    push W.outCollar =ᶠ[𝓝 m] id := by
  filter_upwards [(isClosed_low W.isOpenEmbedding_outCollar).isOpen_compl.mem_nhds hm] with u hu
  exact push_of_notMem_low W.isOpenEmbedding_outCollar hu

lemma push_comp_collar :
    push W.outCollar ∘ W.outCollar = W.outCollar ∘ Prod.map id pushCoord :=
  funext fun p => push_apply W.isOpenEmbedding_outCollar p

lemma hasMFDerivAt_prodPush (q : Y.Collar) :
    HasMFDerivAt (collarModel d) (collarModel d) (Prod.map id pushCoord : Y.Collar → Y.Collar) q
      ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin 1))).prod
        ((mfderiv (𝓡∂ 1) (𝓡∂ 1) pushCoord q.2).comp
          (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin 1))))) :=
  (hasMFDerivAt_fst (I := 𝓡 d) (I' := 𝓡∂ 1) q).prodMk
    (HasMFDerivAt.comp (f := @Prod.snd Y.carrier (EuclideanHalfSpace 1)) q
      (contMDiff_pushCoord.mdifferentiable (by simp) q.2).hasMFDerivAt
      (hasMFDerivAt_snd (I := 𝓡 d) (I' := 𝓡∂ 1) q))

lemma contMDiff_push : ContMDiff (collarModel d) (collarModel d) ∞ (push W.outCollar) := by
  intro m
  by_cases hm : m ∈ low W.outCollar
  · obtain ⟨q, -, rfl⟩ := hm
    have : Nonempty Y.carrier := ⟨q.1⟩
    have hr := W.isOpenEmbedding_outCollar.isOpen_range.mem_nhds (mem_range_self q)
    refine ((W.isLocalDiffeomorph_outCollar.contMDiff _).comp _
      (((contMDiff_id.prodMap contMDiff_pushCoord) _).comp _
        (W.contMDiffOn_invFun_outCollar.contMDiffAt hr))).congr_of_eventuallyEq ?_
    filter_upwards [hr] with u ⟨p, hp⟩
    rw [← hp, push_apply W.isOpenEmbedding_outCollar]
    show _ = W.outCollar (Prod.map id pushCoord (invFun W.outCollar (W.outCollar p)))
    rw [leftInverse_invFun W.isOpenEmbedding_outCollar.injective p]
    rfl
  · exact contMDiffAt_id.congr_of_eventuallyEq (W.eventually_push_eq hm)

/-- The differential of the push in the collar. -/
lemma differential_push_collar (q : Y.Collar)
    (v : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 1)) :
    differential (collarModel d) (collarModel d) (push W.outCollar) (W.outCollar q)
        (differential (collarModel d) (collarModel d) W.outCollar q v) =
      differential (collarModel d) (collarModel d) W.outCollar (q.1, pushCoord q.2)
        (v.1, differential (𝓡∂ 1) (𝓡∂ 1) pushCoord q.2 v.2) := by
  have hl : MDifferentiable (collarModel d) (collarModel d) W.outCollar :=
    W.isLocalDiffeomorph_outCollar.mdifferentiable (by simp)
  have h1 := mfderiv_comp q (W.contMDiff_push.mdifferentiable (by simp) _) (hl q)
  have h2 := mfderiv_comp q (hl (q.1, pushCoord q.2)) (hasMFDerivAt_prodPush q).mdifferentiableAt
  rw [(hasMFDerivAt_prodPush q).mfderiv] at h2
  rw [W.push_comp_collar] at h1
  exact DFunLike.congr_fun (h1.symm.trans h2) v

lemma injective_differential_push (m : W.carrier) :
    Injective (differential (collarModel d) (collarModel d) (push W.outCollar) m) := by
  by_cases hm : m ∈ low W.outCollar
  · obtain ⟨q, -, rfl⟩ := hm
    refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
    obtain ⟨v, rfl⟩ :=
      (bijective_differential (W.isLocalDiffeomorph_outCollar q) (by simp)).2 u
    rw [W.differential_push_collar] at hu
    have h := (injective_iff_map_eq_zero _).1
      (bijective_differential (W.isLocalDiffeomorph_outCollar _) (by simp)).1 _ hu
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
    have hw : v.2 = 0 := by
      have := congrArg (fun w : EuclideanSpace ℝ (Fin 1) => w 0) h₂
      rw [differential_pushCoord] at this
      ext i
      rw [Subsingleton.elim i 0]
      simpa [(deriv_stretch_pos _).ne'] using this
    rw [show v = 0 from Prod.ext h₁ hw, map_zero]
  · rw [differential, (W.eventually_push_eq hm).mfderiv_eq, mfderiv_id]
    exact injective_id

lemma isOrientationPreserving_push :
    IsOrientationPreserving W.orientation W.orientation (push W.outCollar) := by
  intro m
  by_cases hm : m ∈ low W.outCollar
  · obtain ⟨q, -, rfl⟩ := hm
    have : PreconnectedSpace (EuclideanHalfSpace 1) :=
      (Surjective.denseRange fun s => ⟨_, halfLineMk_coord s⟩).preconnectedSpace
        continuous_halfLineMk
    have hpre : IsPreconnected (W.outCollar '' ({q.1} ×ˢ univ)) :=
      (isPreconnected_singleton.prod isPreconnected_univ).image _
        W.isOpenEmbedding_outCollar.continuous.continuousOn
    refine PreservesOrientationAt.of_isPreconnected hpre
      (fun u _ => (W.contMDiff_push u).of_le (by simp))
      (fun u _ => ⟨W.injective_differential_push u,
        (LinearMap.injective_iff_surjective
          (f := (differential (collarModel d) (collarModel d) (push W.outCollar) u).toLinearMap)).1
            (W.injective_differential_push u)⟩)
      (x := W.outCollar (q.1, halfLineMk 6)) ⟨(q.1, halfLineMk 6), ⟨rfl, trivial⟩, rfl⟩ ?_
      ⟨q, ⟨rfl, trivial⟩, rfl⟩
    refine (preservesOrientationAt_id _).congr (W.eventually_push_eq ?_)
    rintro ⟨p, ⟨-, hp⟩, he⟩
    obtain rfl := W.isOpenEmbedding_outCollar.injective he
    simp only [mem_ofPred_eq, halfLineCoord_mk] at hp
    norm_num at hp
  · exact (preservesOrientationAt_id m).congr (W.eventually_push_eq hm)

lemma contMDiff_cylinderPart :
    ContMDiff (collarModel d) (collarModel d) ∞ (cylinderPart W.outCollar) :=
  W.isLocalDiffeomorph_outCollar.contMDiff.comp (contMDiff_id.prodMap contMDiff_cylinderCoord)

/-- The differential of the cylinder laid into the collar. -/
lemma differential_cylinderPart (p : Y.carrier × Icc (0 : ℝ) 1)
    (v : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 1)) :
    differential (collarModel d) (collarModel d) (cylinderPart W.outCollar) p v =
      differential (collarModel d) (collarModel d) W.outCollar (p.1, cylinderCoord p.2)
        (v.1, differential (𝓡∂ 1) (𝓡∂ 1) cylinderCoord p.2 v.2) := by
  have hψ : HasMFDerivAt (collarModel d) (collarModel d)
      (Prod.map id cylinderCoord : Y.carrier × Icc (0 : ℝ) 1 → Y.Collar) p
      ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin 1))).prod
        ((mfderiv (𝓡∂ 1) (𝓡∂ 1) cylinderCoord p.2).comp
          (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin 1))))) :=
    (hasMFDerivAt_fst (I := 𝓡 d) (I' := 𝓡∂ 1) p).prodMk
      (HasMFDerivAt.comp (f := @Prod.snd Y.carrier (Icc (0 : ℝ) 1)) p
        (contMDiff_cylinderCoord.mdifferentiable (by simp) p.2).hasMFDerivAt
        (hasMFDerivAt_snd (I := 𝓡 d) (I' := 𝓡∂ 1) p))
  have h := mfderiv_comp p
    (W.isLocalDiffeomorph_outCollar.mdifferentiable (by simp) (p.1, cylinderCoord p.2))
    hψ.mdifferentiableAt
  rw [hψ.mfderiv] at h
  exact DFunLike.congr_fun h v

lemma injective_differential_cylinderPart (p : Y.carrier × Icc (0 : ℝ) 1) :
    Injective (differential (collarModel d) (collarModel d) (cylinderPart W.outCollar) p) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  rw [W.differential_cylinderPart] at hv
  have h := (injective_iff_map_eq_zero _).1
    (bijective_differential (W.isLocalDiffeomorph_outCollar _) (by simp)).1 _ hv
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
  exact Prod.ext h₁
    ((injective_iff_map_eq_zero _).1 (injective_differential_cylinderCoord p.2) _ h₂)

lemma isOrientationPreserving_cylinderPart :
    IsOrientationPreserving Y.cylinderOrientation W.orientation (cylinderPart W.outCollar) := by
  intro p
  have : PreconnectedSpace (Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
  refine PreservesOrientationAt.of_isPreconnected
    (isPreconnected_singleton.prod isPreconnected_univ : IsPreconnected ({p.1} ×ˢ univ))
    (fun u _ => (W.contMDiff_cylinderPart u).of_le (by simp))
    (fun u _ => ⟨W.injective_differential_cylinderPart u,
      (LinearMap.injective_iff_surjective
        (f := (differential (collarModel d) (collarModel d)
          (cylinderPart W.outCollar) u).toLinearMap)).1 (W.injective_differential_cylinderPart u)⟩)
    (x := cylinderCollarTop Y.carrier (p.1, 0))
    ⟨by rw [cylinderCollarTop_zero]; rfl, trivial⟩ ?_ ⟨rfl, trivial⟩
  rw [← preservesOrientationAt_neg_neg_iff]
  refine PreservesOrientationAt.of_comp_right
    (Bordism.isOrientationReversing_cylinderCollarTop Y (p.1, 0)) ?_
    (W.contMDiff_cylinderPart.mdifferentiable (by simp) _)
    (isLocalDiffeomorph_cylinderCollarTop.mdifferentiable (by simp) _)
  refine PreservesOrientationAt.congr (f := W.outCollar)
    (W.isOrientationReversing_outCollar (p.1, 0)) ?_
  filter_upwards [(continuous_halfLineCoord.comp continuous_snd).continuousAt.preimage_mem_nhds
    (Iio_mem_nhds (show (halfLineCoord ∘ Prod.snd) (p.1, (0 : EuclideanHalfSpace 1)) < 1 / 16 by
      simp))] with u hu
  show W.outCollar (u.1, cylinderCoord (intervalFlip (intervalCollar u.2))) = W.outCollar u
  congr 1
  refine Prod.ext rfl (halfLineCoord_injective ?_)
  rw [halfLineCoord_cylinderCoord, coe_intervalFlip_apply, coe_intervalCollar,
    collarProfile_of_le (show halfLineCoord u.2 ≤ 1 / 16 from le_of_lt hu)]
  ring

end Bordism

end Canon

end
