import Canon.Other.Proofs.Lemmas.Skein.Torus.AngleLink
import Canon.Other.Proofs.Lemmas.Skein.TwicePuncturedDisc.Basic
import Canon.Other.Proofs.Skein.TwicePuncturedDisc

/-!
# Links in the thickened twice-punctured disc in planar coordinates

A vertically framed link in the thickened disc is given by planar coordinates, heights and the
length of its framing. Smooth families of such data give isotopies.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Real Set

namespace Canon.Skein.TwicePuncturedDisc

open Skein.Torus (toHeight coe_toHeight toHeight_coe)

/-- The model with corners of the thickened disc. -/
abbrev discModel := (𝓘(ℝ, ℝ × ℝ)).prod 𝓘(ℝ)

lemma origin_mem : ((0, 0) : ℝ × ℝ) ∈ twicePuncturedDisc :=
  mem_twicePuncturedDisc.2 ⟨by norm_num, by norm_num, by norm_num⟩

/-- A planar point as a point of the disc, with the origin outside the disc. -/
def toDisc (v : ℝ × ℝ) : twicePuncturedDisc :=
  open Classical in if h : v ∈ twicePuncturedDisc then ⟨v, h⟩ else ⟨(0, 0), origin_mem⟩

lemma coe_toDisc {v : ℝ × ℝ} (h : v ∈ twicePuncturedDisc) : (toDisc v : ℝ × ℝ) = v := by
  rw [toDisc, dif_pos h]

lemma toDisc_coe (v : twicePuncturedDisc) : toDisc v = v := Subtype.ext (coe_toDisc v.2)

/-- The point of planar coordinates `v` and height `z`, framed by the vertical vector `c`. -/
def discPoint (c : ℝ) (v : ℝ × ℝ) (z : ℝ) :
    TangentBundle discModel (twicePuncturedDisc × openUnitInterval) :=
  (equivTangentBundleProd 𝓘(ℝ, ℝ × ℝ) twicePuncturedDisc 𝓘(ℝ) openUnitInterval).symm
    (⟨toDisc v, 0⟩, ⟨toHeight z, c⟩)

lemma discPoint_proj (c : ℝ) (v : ℝ × ℝ) (z : ℝ) :
    (discPoint c v z).proj = (toDisc v, toHeight z) := rfl

lemma proj_discPoint_eq_iff {c c' : ℝ} {v w : ℝ × ℝ} {z z' : ℝ} (hv : v ∈ twicePuncturedDisc)
    (hw : w ∈ twicePuncturedDisc) (hz : z ∈ Ioo (0 : ℝ) 1) (hz' : z' ∈ Ioo (0 : ℝ) 1) :
    (discPoint c v z).proj = (discPoint c' w z').proj ↔ v = w ∧ z = z' := by
  rw [discPoint_proj, discPoint_proj, Prod.ext_iff, Subtype.ext_iff, Subtype.ext_iff,
    coe_toDisc hv, coe_toDisc hw, coe_toHeight hz, coe_toHeight hz']

/-- Planar coordinates and heights of the components of a link in the thickened disc. -/
structure IsDiscLink {n : ℕ} (V : Fin n → ℝ → ℝ × ℝ) (Z : Fin n → ℝ → ℝ) : Prop where
  smooth : ∀ i, ContDiff ℝ ∞ (V i)
  smooth_height : ∀ i, ContDiff ℝ ∞ (Z i)
  mem : ∀ i t, V i t ∈ twicePuncturedDisc
  height_mem : ∀ i t, Z i t ∈ Ioo (0 : ℝ) 1
  periodic : ∀ i t, V i (t + 1) = V i t
  periodic_height : ∀ i t, Z i (t + 1) = Z i t
  injective : ∀ i j s t, V i s = V j t → Z i s = Z j t → i = j ∧ ∃ k : ℤ, t = s + k
  immersion : ∀ i t, deriv (V i) t ≠ 0

lemma contMDiff_toDisc {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
    {v : N → ℝ × ℝ} (hv : ContMDiff J 𝓘(ℝ, ℝ × ℝ) ∞ v) (hmem : ∀ p, v p ∈ twicePuncturedDisc) :
    ContMDiff J 𝓘(ℝ, ℝ × ℝ) ∞ fun p => toDisc (v p) := by
  intro p
  refine (ContMDiffWithinAt.subtypeVal_comp_iff _ (fun q => toDisc (v q)) Set.univ p).1 ?_
  rw [show Subtype.val ∘ (fun q => toDisc (v q)) = v from funext fun q => coe_toDisc (hmem q)]
  exact hv p

lemma contMDiff_discPoint {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
    {c : N → ℝ} {v : N → ℝ × ℝ} {z : N → ℝ} (hc : ContMDiff J 𝓘(ℝ) ∞ c)
    (hv : ContMDiff J 𝓘(ℝ, ℝ × ℝ) ∞ v) (hvm : ∀ p, v p ∈ twicePuncturedDisc)
    (hz : ContMDiff J 𝓘(ℝ) ∞ z) (hmem : ∀ p, z p ∈ Ioo (0 : ℝ) 1) :
    ContMDiff J discModel.tangent ∞ fun p => discPoint (c p) (v p) (z p) := by
  have hh : ContMDiff J 𝓘(ℝ) ∞ fun p => toHeight (z p) := by
    rw [contMDiff_iff_val, show (fun p => (toHeight (z p) : ℝ)) = z from
      funext fun p => coe_toHeight (hmem p)]
    exact hz
  refine contMDiff_equivTangentBundleProd_symm.comp
    (((Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ × ℝ) : twicePuncturedDisc → Type _)).comp
      (contMDiff_toDisc hv hvm)).prodMk fun p => ?_)
  refine (Bundle.contMDiffAt_totalSpace (IB := 𝓘(ℝ))).2 ⟨hh p, ?_⟩
  convert hc p using 1
  funext q
  have h1 : deriv (chartAt ℝ (toHeight (z p)) ∘ (chartAt ℝ (toHeight (z q))).symm)
      (toHeight (z q) : ℝ) = 1 := by
    have he : (fun y => ((chartAt ℝ (toHeight (z q))).symm y : ℝ)) =ᶠ[𝓝 (toHeight (z q) : ℝ)]
        id := by
      simpa [Function.comp_def, chartAt_self_eq] using
        (TopologicalSpace.Opens.chartAt_subtype_val_symm_eventuallyEq (H := ℝ) openUnitInterval
          (x := toHeight (z q))).symm
    exact (Filter.EventuallyEq.deriv_eq he).trans (by simp)
  simp [TangentBundle.trivializationAt_apply]
  exact (congrArg (c q * ·) h1).trans (mul_one _)

lemma IsDiscLink.isFramedLinkBand {n : ℕ} {V : Fin n → ℝ → ℝ × ℝ} {Z : Fin n → ℝ → ℝ}
    (h : IsDiscLink V Z) {c : ℝ} (hc : c ≠ 0) :
    IsFramedLinkBand fun i t => discPoint c (V i t) (Z i t) := by
  refine ⟨fun i => contMDiff_discPoint contMDiff_const (h.smooth i).contMDiff (h.mem i)
    (h.smooth_height i).contMDiff (h.height_mem i), fun i t => ?_, fun i j s t hst => ?_,
    fun i t => ?_⟩
  · show discPoint c (V i (t + 1)) (Z i (t + 1)) = _
    rw [h.periodic_height, h.periodic]
  · obtain ⟨hv, hz⟩ := (proj_discPoint_eq_iff (h.mem i s) (h.mem j t) (h.height_mem i s)
      (h.height_mem j t)).1 hst
    exact h.injective i j s t hv hz
  · have hV : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun u => toDisc (V i u) :=
      contMDiff_toDisc (h.smooth i).contMDiff (h.mem i)
    have hH : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ fun u => toHeight (Z i u) := by
      rw [contMDiff_iff_val, show (fun u => (toHeight (Z i u) : ℝ)) = Z i from
        funext fun u => coe_toHeight (h.height_mem i u)]
      exact (h.smooth_height i).contMDiff
    set P := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun u => toDisc (V i u)) t (1 : ℝ) with hP
    have hne : P ≠ 0 := by
      intro h0
      apply h.immersion i t
      have hd := mfderiv_comp t ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
        (hV.mdifferentiableAt (by simp) (x := t))
        (g := (Subtype.val : twicePuncturedDisc → ℝ × ℝ))
      rw [show Subtype.val ∘ (fun u => toDisc (V i u)) = V i from
        funext fun u => coe_toDisc (h.mem i u), mfderiv_eq_fderiv] at hd
      rw [← fderiv_apply_one_eq_deriv, hd]
      exact (congrArg (fun w => mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) Subtype.val (toDisc (V i t)) w)
        h0).trans (ContinuousLinearMap.map_zero _)
    set W : ℝ := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ) (fun u => toHeight (Z i u)) t (1 : ℝ)
    have hv : curveVelocity discModel (fun u => (discPoint c (V i u) (Z i u)).proj) t = (P, W) := by
      show mfderiv 𝓘(ℝ, ℝ) discModel (fun u => (toDisc (V i u), toHeight (Z i u))) t (1 : ℝ) = _
      rw [mfderiv_prodMk (hV.mdifferentiableAt (by simp)) (hH.mdifferentiableAt (by simp))]
      rfl
    rw [hv]
    show LinearIndependent ℝ (M := (ℝ × ℝ) × ℝ) ![(P, W), (0, c)]
    rw [LinearIndependent.pair_iff]
    intro a b hab
    have h1 := congrArg Prod.fst hab
    have h2 := congrArg Prod.snd hab
    simp only [Prod.fst_add, Prod.smul_fst, smul_zero, add_zero, Prod.fst_zero] at h1
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.snd_zero] at h2
    obtain rfl := (smul_eq_zero.1 h1).resolve_right hne
    exact ⟨rfl, by simpa [hc] using h2⟩

/-- The link with the given planar coordinates and heights, framed by the vertical vector `c`. -/
def discLink {n : ℕ} {V : Fin n → ℝ → ℝ × ℝ} {Z : Fin n → ℝ → ℝ} (c : ℝ) (hc : c ≠ 0)
    (h : IsDiscLink V Z) : FramedLink discModel (twicePuncturedDisc × openUnitInterval) :=
  ⟨n, fun i t => discPoint c (V i t) (Z i t), h.isFramedLinkBand hc⟩

lemma support_discLink {n : ℕ} {V : Fin n → ℝ → ℝ × ℝ} {Z : Fin n → ℝ → ℝ} {c : ℝ} (hc : c ≠ 0)
    (h : IsDiscLink V Z) :
    (discLink c hc h).support = ⋃ i, range fun t => discPoint c (V i t) (Z i t) := rfl

/-- A smooth family of coordinates, valid for parameters in `[0, 1]`, gives an isotopy. -/
lemma isIsotopic_discLink {n : ℕ} {V : Fin n → ℝ → ℝ × ℝ} {Z : Fin n → ℝ → ℝ}
    {V' : Fin n → ℝ → ℝ × ℝ} {Z' : Fin n → ℝ → ℝ} {c c' : ℝ} {hc : c ≠ 0} {hc' : c' ≠ 0}
    {h : IsDiscLink V Z} {h' : IsDiscLink V' Z'}
    (C : ℝ → ℝ) (W : Fin n → ℝ × ℝ → ℝ × ℝ) (Y : Fin n → ℝ × ℝ → ℝ)
    (hC : ContDiff ℝ ∞ C) (hW : ∀ i, ContDiff ℝ ∞ (W i)) (hY : ∀ i, ContDiff ℝ ∞ (Y i))
    (hC0 : ∀ u ∈ Icc (0 : ℝ) 1, C u ≠ 0)
    (hlink : ∀ u ∈ Icc (0 : ℝ) 1, IsDiscLink (fun i t => W i (u, t)) fun i t => Y i (u, t))
    (start : C 0 = c ∧ ∀ i t, W i (0, t) = V i t ∧ Y i (0, t) = Z i t)
    (finish : C 1 = c' ∧ ∀ i t, W i (1, t) = V' i t ∧ Y i (1, t) = Z' i t) :
    (discLink c hc h).IsIsotopic (discLink c' hc' h') := by
  let a : ℝ → ℝ := Real.smoothTransition
  have ha : ∀ s, a s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have ha' : ContDiff ℝ ∞ fun p : ℝ × ℝ => a p.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  refine .rel _ _ ⟨Equiv.refl _, fun _ => false,
    fun i p => discPoint (C (a p.1)) (W i (a p.1, p.2)) (Y i (a p.1, p.2)), fun i => ?_,
    fun s => (hlink _ (ha s)).isFramedLinkBand (hC0 _ (ha s)), fun i t => ?_, fun i t => ?_⟩
  · exact contMDiff_discPoint (hC.comp ha').contMDiff
      ((hW i).comp (ha'.prodMk contDiff_snd)).contMDiff (fun p => (hlink _ (ha p.1)).mem i p.2)
      ((hY i).comp (ha'.prodMk contDiff_snd)).contMDiff
      fun p => (hlink _ (ha p.1)).height_mem i p.2
  · show discPoint _ _ _ = discPoint c (V i t) (Z i t)
    simp only [a, Real.smoothTransition.zero, start.1, (start.2 i t).1, (start.2 i t).2]
  · show discPoint _ _ _ = discPoint c' (V' i t) (Z' i t)
    simp only [a, Real.smoothTransition.one, finish.1, (finish.2 i t).1, (finish.2 i t).2]

lemma tangentMap_vmap_discPoint (J : Subinterval) (c : ℝ) (v : ℝ × ℝ) {z : ℝ}
    (hz : z ∈ Ioo (0 : ℝ) 1) :
    tangentMap discModel discModel (J.vmap twicePuncturedDisc) (discPoint c v z) =
      discPoint ((J.hi - J.lo) * c) v (J.lo + (J.hi - J.lo) * z) := by
  have hh : J.toFun (toHeight z) = toHeight (J.lo + (J.hi - J.lo) * z) := by
    rw [← toHeight_coe (J.toFun _)]
    simp [Subinterval.toFun, coe_toHeight hz]
  have h2 := ((Subinterval.isLocalDiffeomorph_toFun J).contMDiff.mdifferentiableAt
    (by simp) (x := toHeight z)).hasMFDerivAt
  have hd := (HasMFDerivAt.prodMap (p := (toDisc v, toHeight z))
    (mdifferentiableAt_id (I := 𝓘(ℝ, ℝ × ℝ)) (x := toDisc v)).hasMFDerivAt h2).mfderiv
  have hv : mfderiv discModel discModel (J.vmap twicePuncturedDisc) (toDisc v, toHeight z)
      ((0, c) : (ℝ × ℝ) × ℝ) = ((0, (J.hi - J.lo) * c) : (ℝ × ℝ) × ℝ) := by
    rw [show J.vmap twicePuncturedDisc = Prod.map id J.toFun from rfl, hd]
    exact Prod.ext ((mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (id : twicePuncturedDisc → twicePuncturedDisc)
      (toDisc v)).map_zero) (Skein.Torus.mfderiv_subinterval J _ c)
  refine Bundle.TotalSpace.ext (Prod.ext rfl ?_) (heq_of_eq hv)
  exact hh

end Canon.Skein.TwicePuncturedDisc

end
