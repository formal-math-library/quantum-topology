import Canon.Other.Proofs.Lemmas.Manifold.OpensVal
import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.CoreTransport
import Canon.Other.Proofs.Lemmas.Skein.TwicePuncturedDisc.DiscLink

/-!
# Links in the thickened twice-punctured disc with any framing, in coordinates

A point of space `(planar point, height)` over the disc with a vector there gives a framed point
of the thickened disc. Smooth families of such data give isotopies, also beside a link that
avoids an open set containing the family.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Real Set Function

namespace Canon.Skein.TwicePuncturedDisc

open Skein.Torus (toHeight coe_toHeight toHeight_coe)

/-- Space, as planar coordinates and a height. -/
abbrev spaceModel := 𝓘(ℝ, (ℝ × ℝ) × ℝ)

/-- The points of space over the disc at heights in `(0, 1)`. -/
def discRegion : Set ((ℝ × ℝ) × ℝ) := {p | p.1 ∈ twicePuncturedDisc ∧ p.2 ∈ Ioo (0 : ℝ) 1}

lemma isOpen_discRegion : IsOpen discRegion :=
  (twicePuncturedDisc.isOpen.preimage continuous_fst).inter (isOpen_Ioo.preimage continuous_snd)

/-- A point of space as a point of the thickened disc, with fixed values outside the region. -/
def spaceToDisc (p : (ℝ × ℝ) × ℝ) : twicePuncturedDisc × openUnitInterval :=
  (toDisc p.1, toHeight p.2)

/-- The coordinates of a point of the thickened disc. -/
def discToSpace (x : twicePuncturedDisc × openUnitInterval) : (ℝ × ℝ) × ℝ := (x.1, x.2)

lemma contMDiff_discToSpace : ContMDiff discModel spaceModel ∞ discToSpace :=
  (contMDiff_subtype_val.comp contMDiff_fst).prodMk_space
    (contMDiff_subtype_val.comp contMDiff_snd)

lemma discToSpace_mem (x : twicePuncturedDisc × openUnitInterval) : discToSpace x ∈ discRegion :=
  ⟨x.1.2, x.2.2⟩

lemma discToSpace_spaceToDisc {p : (ℝ × ℝ) × ℝ} (h : p ∈ discRegion) :
    discToSpace (spaceToDisc p) = p :=
  Prod.ext (coe_toDisc h.1) (coe_toHeight h.2)

lemma spaceToDisc_discToSpace (x : twicePuncturedDisc × openUnitInterval) :
    spaceToDisc (discToSpace x) = x :=
  Prod.ext (toDisc_coe _) (toHeight_coe _)

lemma injOn_spaceToDisc : InjOn spaceToDisc discRegion := fun p hp q hq h => by
  rw [← discToSpace_spaceToDisc hp, h, discToSpace_spaceToDisc hq]

lemma contMDiffOn_spaceToDisc : ContMDiffOn spaceModel discModel ∞ spaceToDisc discRegion := by
  intro p hp
  refine ContMDiffWithinAt.prodMk ?_ ?_
  · exact (ContMDiffWithinAt.subtypeVal_comp_iff _ _ _ p).1
      (((contDiff_fst (𝕜 := ℝ) (E := ℝ × ℝ) (F := ℝ) (n := ∞)).contMDiff p).contMDiffWithinAt.congr
          (fun q hq => coe_toDisc hq.1)
        (coe_toDisc hp.1))
  · exact (ContMDiffWithinAt.subtypeVal_comp_iff _ _ _ p).1
      (((contDiff_snd (𝕜 := ℝ) (E := ℝ × ℝ) (F := ℝ) (n := ∞)).contMDiff p).contMDiffWithinAt.congr
          (fun q hq => coe_toHeight hq.2)
        (coe_toHeight hp.2))

lemma mdifferentiableAt_spaceToDisc {p : (ℝ × ℝ) × ℝ} (hp : p ∈ discRegion) :
    MDifferentiableAt spaceModel discModel spaceToDisc p :=
  (contMDiffOn_spaceToDisc.contMDiffAt (isOpen_discRegion.mem_nhds hp)).mdifferentiableAt (by simp)

/-- The change to space coordinates has the identity as its differential. -/
lemma differential_discToSpace (x : twicePuncturedDisc × openUnitInterval) :
    differential discModel spaceModel discToSpace x = ContinuousLinearMap.id ℝ _ := by
  have hd : MDifferentiableAt discModel spaceModel discToSpace x :=
    contMDiff_discToSpace.mdifferentiableAt (by simp)
  have e1 := mfderiv_comp x
    ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).hasFDerivAt.hasMFDerivAt.mdifferentiableAt) hd
  have e2 := mfderiv_comp x
    ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).hasFDerivAt.hasMFDerivAt.mdifferentiableAt) hd
  have f1 := mfderiv_comp x
    ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
    (mdifferentiableAt_fst (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓘(ℝ)))
    (g := (Subtype.val : twicePuncturedDisc → ℝ × ℝ))
  have f2 := mfderiv_comp x
    ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
    (mdifferentiableAt_snd (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓘(ℝ)))
    (g := (Subtype.val : openUnitInterval → ℝ))
  rw [mfderiv_opens_val, mfderiv_fst] at f1
  rw [mfderiv_opens_val, mfderiv_snd] at f2
  rw [(ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).hasFDerivAt.hasMFDerivAt.mfderiv] at e1
  rw [(ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).hasFDerivAt.hasMFDerivAt.mfderiv] at e2
  refine ContinuousLinearMap.ext fun v => Prod.ext ?_ ?_
  · exact (DFunLike.congr_fun e1 v).symm.trans (DFunLike.congr_fun f1 v)
  · exact (DFunLike.congr_fun e2 v).symm.trans (DFunLike.congr_fun f2 v)

/-- Inside the region the change from space coordinates has the identity as its differential. -/
lemma differential_spaceToDisc {p : (ℝ × ℝ) × ℝ} (hp : p ∈ discRegion) :
    differential spaceModel discModel spaceToDisc p = ContinuousLinearMap.id ℝ _ := by
  have he : discToSpace ∘ spaceToDisc =ᶠ[𝓝 p] id :=
    Filter.eventually_of_mem (isOpen_discRegion.mem_nhds hp) fun q hq => discToSpace_spaceToDisc hq
  have hc : differential spaceModel spaceModel (discToSpace ∘ spaceToDisc) p =
      (differential discModel spaceModel discToSpace (spaceToDisc p)).comp
        (differential spaceModel discModel spaceToDisc p) :=
    mfderiv_comp p (contMDiff_discToSpace.mdifferentiableAt (by simp))
      (mdifferentiableAt_spaceToDisc hp)
  rw [differential_discToSpace, ContinuousLinearMap.id_comp] at hc
  rw [← hc]
  exact he.mfderiv_eq.trans mfderiv_id

/-- The framed point of the thickened disc given by a point of space and a vector there. -/
def spaceFramed (p f : (ℝ × ℝ) × ℝ) :
    TangentBundle discModel (twicePuncturedDisc × openUnitInterval) :=
  tangentMap spaceModel discModel spaceToDisc ⟨p, f⟩

lemma spaceFramed_eq {p : (ℝ × ℝ) × ℝ} (hp : p ∈ discRegion) (f : (ℝ × ℝ) × ℝ) :
    spaceFramed p f = (equivTangentBundleProd 𝓘(ℝ, ℝ × ℝ) twicePuncturedDisc 𝓘(ℝ)
      openUnitInterval).symm (⟨toDisc p.1, f.1⟩, ⟨toHeight p.2, f.2⟩) :=
  Bundle.TotalSpace.ext rfl (heq_of_eq (DFunLike.congr_fun (differential_spaceToDisc hp) f))

/-- With a vertical vector the framed point is that of links in planar coordinates. -/
lemma spaceFramed_vertical {p : (ℝ × ℝ) × ℝ} (hp : p ∈ discRegion) (c : ℝ) :
    spaceFramed p (0, c) = discPoint c p.1 p.2 :=
  spaceFramed_eq hp _

/-- Framed points depend smoothly on the point and the vector. -/
lemma contMDiff_spaceFramed {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]
    {p f : N → (ℝ × ℝ) × ℝ} (hp : ContDiff ℝ ∞ p) (hf : ContDiff ℝ ∞ f)
    (hmem : ∀ x, p x ∈ discRegion) :
    ContMDiff 𝓘(ℝ, N) discModel.tangent ∞ fun x => spaceFramed (p x) (f x) := by
  have hm : ContMDiff 𝓘(ℝ, N) spaceModel.tangent ∞
      fun x => (⟨p x, f x⟩ : TangentBundle spaceModel ((ℝ × ℝ) × ℝ)) := by
    have h := hp.contMDiff.prodMk hf.contMDiff
    erw [chartedSpaceSelf_prod] at h
    exact contMDiff_tangentBundleModelSpaceHomeomorph_symm.comp h
  exact fun x => (contMDiffAt_tangentMap isOpen_discRegion contMDiffOn_spaceToDisc
    (p := ⟨p x, f x⟩) (hmem x)).comp x (hm x)

/-- Coordinates of the components of a link in the thickened disc and of their framings. -/
structure IsDiscSpaceLink {n : ℕ} (V F : Fin n → ℝ → (ℝ × ℝ) × ℝ) : Prop where
  smooth : ∀ i, ContDiff ℝ ∞ (V i)
  smooth_framing : ∀ i, ContDiff ℝ ∞ (F i)
  mem : ∀ i t, V i t ∈ discRegion
  periodic : ∀ i, Periodic (V i) 1
  periodic_framing : ∀ i, Periodic (F i) 1
  injective : ∀ i j s t, V i s = V j t → i = j ∧ ∃ k : ℤ, t = s + k
  independent : ∀ i t, LinearIndependent ℝ ![deriv (V i) t, F i t]

variable {n : ℕ} {V F : Fin n → ℝ → (ℝ × ℝ) × ℝ}

lemma IsDiscSpaceLink.isFramedLinkBand (h : IsDiscSpaceLink V F) :
    IsFramedLinkBand fun i t => spaceFramed (V i t) (F i t) := by
  have hb : IsFramedLinkBand (I := spaceModel)
      fun i t => (⟨V i t, F i t⟩ : TangentBundle spaceModel ((ℝ × ℝ) × ℝ)) := by
    refine ⟨fun i => ?_, fun i t => ?_, h.injective, fun i t => ?_⟩
    · have h := (h.smooth i).contMDiff.prodMk (h.smooth_framing i).contMDiff
      erw [chartedSpaceSelf_prod] at h
      exact contMDiff_tangentBundleModelSpaceHomeomorph_symm.comp h
    · exact Bundle.TotalSpace.ext (h.periodic i t) (heq_of_eq (h.periodic_framing i t))
    · have hv : (curveVelocity spaceModel (fun u => V i u) t : (ℝ × ℝ) × ℝ) = deriv (V i) t := by
        show mfderiv 𝓘(ℝ, ℝ) spaceModel (V i) t (1 : ℝ) = _
        rw [mfderiv_eq_fderiv]
        exact fderiv_apply_one_eq_deriv (𝕜 := ℝ) (f := V i) (x := t)
      show LinearIndependent ℝ (M := (ℝ × ℝ) × ℝ)
          ![curveVelocity spaceModel (fun u => V i u) t, F i t]
      rw [hv]
      exact h.independent i t
  exact isFramedLinkBand_mapOn hb isOpen_discRegion contMDiffOn_spaceToDisc
    injOn_spaceToDisc (fun p hp a b hab => by
      have e := fun w => DFunLike.congr_fun (differential_spaceToDisc hp) w
      exact ((e a).symm.trans hab).trans (e b)) h.mem

/-- The link with the given coordinates and framings. -/
def IsDiscSpaceLink.link (h : IsDiscSpaceLink V F) :
    FramedLink discModel (twicePuncturedDisc × openUnitInterval) :=
  ⟨n, fun i t => spaceFramed (V i t) (F i t), h.isFramedLinkBand⟩

lemma IsDiscSpaceLink.support_link (h : IsDiscSpaceLink V F) :
    h.link.support = ⋃ i, range fun t => spaceFramed (V i t) (F i t) := rfl

lemma IsDiscSpaceLink.image_link (h : IsDiscSpaceLink V F) :
    h.link.image = ⋃ i, range fun t => spaceToDisc (V i t) := by
  simp only [FramedLink.image, support_link, image_iUnion, ← range_comp]
  rfl

variable {V' F' : Fin n → ℝ → (ℝ × ℝ) × ℝ}

/-- A smooth family of coordinates inside a set, valid for parameters in `[0, 1]`, gives an
isotopy beside a link outside that set. -/
lemma IsDiscSpaceLink.isIsotopic_union (h : IsDiscSpaceLink V F) (h' : IsDiscSpaceLink V' F')
    (W G : Fin n → ℝ × ℝ → (ℝ × ℝ) × ℝ)
    (hW : ∀ i, ContDiff ℝ ∞ (W i)) (hG : ∀ i, ContDiff ℝ ∞ (G i))
    (hlink : ∀ u ∈ Icc (0 : ℝ) 1,
      IsDiscSpaceLink (fun i t => W i (u, t)) fun i t => G i (u, t))
    (start : ∀ i t, W i (0, t) = V i t ∧ G i (0, t) = F i t)
    (finish : ∀ i t, W i (1, t) = V' i t ∧ G i (1, t) = F' i t)
    (C : FramedLink discModel (twicePuncturedDisc × openUnitInterval))
    {U : Set (twicePuncturedDisc × openUnitInterval)} (hC : Disjoint C.image U)
    (hU : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t, spaceToDisc (W i (u, t)) ∈ U)
    (hd : Disjoint h.link.image C.image) (hd' : Disjoint h'.link.image C.image) :
    (h.link.union C hd).IsIsotopic (h'.link.union C hd') := by
  let a : ℝ → ℝ := Real.smoothTransition
  have ha : ∀ s, a s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have ha' : ContDiff ℝ ∞ fun p : ℝ × ℝ => (a p.1, p.2) :=
    (Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd
  let Ψ : Fin (n + C.numComponents) → ℝ × ℝ →
      TangentBundle discModel (twicePuncturedDisc × openUnitInterval) :=
    Fin.append (fun i p => spaceFramed (W i (a p.1, p.2)) (G i (a p.1, p.2)))
      fun i p => C.band i p.2
  have hsmooth : ∀ i : Fin (n + C.numComponents),
      ContMDiff 𝓘(ℝ, ℝ × ℝ) discModel.tangent ∞ (Ψ i) := fun i => by
    induction i using Fin.addCases with
    | left i =>
      simp only [Ψ, Fin.append_left]
      exact contMDiff_spaceFramed ((hW i).comp ha') ((hG i).comp ha')
        fun p => (hlink _ (ha p.1)).mem i p.2
    | right i =>
      simp only [Ψ, Fin.append_right]
      exact (C.isFramedLinkBand.smooth i).comp contDiff_snd.contMDiff
  have hstart : ∀ (i : Fin (n + C.numComponents)) (t : ℝ), Ψ i (0, t) =
      Fin.append (fun i t => spaceFramed (V i t) (F i t)) C.band i t := fun i t => by
    induction i using Fin.addCases with
    | left i => simp [Ψ, a, Real.smoothTransition.zero, start i t]
    | right i => simp [Ψ]
  have hfinish : ∀ (i : Fin (n + C.numComponents)) (t : ℝ), Ψ i (1, t) =
      Fin.append (fun i t => spaceFramed (V' i t) (F' i t)) C.band i t := fun i t => by
    induction i using Fin.addCases with
    | left i => simp [Ψ, a, Real.smoothTransition.one, finish i t]
    | right i => simp [Ψ]
  have hband : ∀ s, IsFramedLinkBand fun (i : Fin (n + C.numComponents)) t => Ψ i (s, t) := by
    intro s
    have hs : (fun (i : Fin (n + C.numComponents)) t => Ψ i (s, t)) = Fin.append
        (fun i t => spaceFramed (W i (a s, t)) (G i (a s, t))) C.band := by
      funext i t
      induction i using Fin.addCases <;> simp [Ψ]
    rw [hs]
    exact (hlink _ (ha s)).isFramedLinkBand.append C.isFramedLinkBand fun i j u v huv =>
      hC.notMem_of_mem_left (C.proj_band_mem_image j v) (huv ▸ hU _ (ha s) i u)
  exact .rel _ _ ⟨Equiv.refl _, fun _ => false, Ψ, hsmooth, hband, hstart, hfinish⟩

/-- A smooth family of coordinates, valid for parameters in `[0, 1]`, gives an isotopy. -/
lemma IsDiscSpaceLink.isIsotopic (h : IsDiscSpaceLink V F) (h' : IsDiscSpaceLink V' F')
    (W G : Fin n → ℝ × ℝ → (ℝ × ℝ) × ℝ)
    (hW : ∀ i, ContDiff ℝ ∞ (W i)) (hG : ∀ i, ContDiff ℝ ∞ (G i))
    (hlink : ∀ u ∈ Icc (0 : ℝ) 1,
      IsDiscSpaceLink (fun i t => W i (u, t)) fun i t => G i (u, t))
    (start : ∀ i t, W i (0, t) = V i t ∧ G i (0, t) = F i t)
    (finish : ∀ i t, W i (1, t) = V' i t ∧ G i (1, t) = F' i t) :
    h.link.IsIsotopic h'.link := by
  have he : Disjoint (FramedLink.emptyLink discModel (twicePuncturedDisc × openUnitInterval)).image
      univ := disjoint_univ.2 (by simp [FramedLink.image, FramedLink.support, FramedLink.emptyLink])
  have hd : ∀ L : FramedLink discModel (twicePuncturedDisc × openUnitInterval), Disjoint L.image
      (FramedLink.emptyLink discModel (twicePuncturedDisc × openUnitInterval)).image :=
    fun L => by simp [FramedLink.image, FramedLink.support, FramedLink.emptyLink]
  have hsupp : ∀ L : FramedLink discModel (twicePuncturedDisc × openUnitInterval),
      (L.union (FramedLink.emptyLink _ _) (hd L)).support = L.support := fun L => by
    rw [FramedLink.support_union]
    simp [FramedLink.support, FramedLink.emptyLink]
  exact .trans _ _ _ (.trans _ _ _ (FramedLink.isIsotopic_of_support_eq (hsupp h.link).symm)
    (h.isIsotopic_union h' W G hW hG hlink start finish _ he (fun _ _ _ _ => mem_univ _)
      (hd _) (hd _))) (FramedLink.isIsotopic_of_support_eq (hsupp h'.link))

end Canon.Skein.TwicePuncturedDisc

end
