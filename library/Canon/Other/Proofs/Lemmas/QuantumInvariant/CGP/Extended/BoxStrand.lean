import Canon.Other.Proofs.Lemmas.Manifold.Graph.StrandChart
import Canon.Other.Proofs.Lemmas.Manifold.InjectiveLocalDiffeomorph
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.ModificationBox
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.OfPieces

/-!
# The strand through the box of a modification

In the coordinates of the box of a modification, moved up by one, one strand of the graph runs
straight up from height one to height three, and goes on below and above as a rising curve with a
framing field. A slightly larger box still meets the graph in this curve alone.

## Main definitions

* `Canon.ColouredTriple.boxCoordinates`, `Canon.ColouredTriple.boxNear`
* `Canon.ColouredTriple.IsBoxStrand`

## Main results

* `Canon.ColouredTriple.IsModificationBox.exists_boxStrand`
-/

noncomputable section

open CategoryTheory Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.ColouredTriple

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The coordinates of a box of a modification, moved up by one. -/
def boxCoordinates {N : Type} (φ : E3 → N) (x : E3) : N := φ (x - !₂[0, 0, 1])

/-- The box in these coordinates, enlarged by `η` on every side. -/
def boxNear (η : ℝ) : Set E3 :=
  {x | x 0 ∈ Icc (-η) (3 + η) ∧ x 1 ∈ Icc (-1 - η) (1 + η) ∧ x 2 ∈ Icc (1 - η) (3 + η)}

lemma sub_mem_modificationBox_iff {x : E3} :
    x - !₂[0, 0, 1] ∈ modificationBox ↔ x ∈ boxNear 0 := by
  simp [modificationBox, boxNear]
  norm_num

lemma boxCoordinates_image {N : Type} (φ : E3 → N) :
    boxCoordinates φ '' boxNear 0 = φ '' modificationBox := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, sub_mem_modificationBox_iff.2 hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x + !₂[0, 0, 1], sub_mem_modificationBox_iff.1 (by simpa using hx),
      by simp [boxCoordinates]⟩

variable {r : ℕ} [r.AtLeastTwo]

/-- The strand `e` on the parameters in `[a, b]`, read in coordinates `ψ` as the rising curve `c`
with the framing field `w`: between the heights one and three it is straight, and the box enlarged
by `η` meets the graph in it alone. -/
structure IsBoxStrand (X : ColouredTriple r) (P : UnrolledWeightModule r)
    (ψ : E3 → X.manifold.carrier) (e : X.graph.Strand) (a b η : ℝ) (c w : ℝ → E3) : Prop where
  lt : a < b
  le_add_one : b ≤ a + 1
  eta_pos : 0 < η
  eta_le : η ≤ 1 / 4
  mem_interior : ∀ t ∈ Icc a b, t ∈ interior (X.graph.domain e)
  smooth : ∃ S : Set ℝ, IsOpen S ∧ Icc a b ⊆ S ∧ ContDiffOn ℝ ∞ c S ∧ ContDiffOn ℝ ∞ w S
  colour : X.graph.strandColour e = P
  curve_eq : ∀ t ∈ Icc a b, X.graph.curve e t = ψ (c t)
  band_eq : ∀ t ∈ Icc a b,
    differential (𝓡 3) (𝓡 3) ψ (c t) (w t) = (X.graph.band e t).2
  velocity_eq : ∀ t ∈ Icc a b,
    differential (𝓡 3) (𝓡 3) ψ (c t) (deriv c t) = X.graph.velocity e t
  rising : ∀ t ∈ Icc a b, 0 < deriv c t 2
  near : ∀ t ∈ Icc a b, c t 0 ∈ Ioo (1 / 2 : ℝ) (3 / 2) ∧ c t 1 ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)
  below : c a 2 < 1 - η
  above : 3 + η < c b 2
  straight : ∀ t ∈ Icc a b, c t 2 ∈ Icc (1 : ℝ) 3 →
    c t = !₂[1, 0, c t 2] ∧ w t = !₂[-1, 0, 0] ∧ deriv c t = !₂[0, 0, deriv c t 2]
  alone : ∀ x ∈ boxNear η, ψ x ∈ X.graph.image → ∃ t ∈ Ioo a b, x = c t

variable {X : ColouredTriple r} {P : UnrolledWeightModule r} {φ : E3 → X.manifold.carrier}

namespace IsModificationBox

variable (h : X.IsModificationBox P φ)
include h

lemma isLocalDiffeomorph_coordinates :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (boxCoordinates φ) := fun x => by
  let L : E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3 :=
    { toEquiv := Equiv.subRight (!₂[0, 0, 1] : E3)
      contMDiff_toFun := (contDiff_id.sub contDiff_const).contMDiff
      contMDiff_invFun := (contDiff_id.add contDiff_const).contMDiff }
  exact (L.isLocalDiffeomorph x).comp (K := 𝓡 3) (P := X.manifold.carrier)
    (h.isLocalDiffeomorphAt (L x))

lemma injective_coordinates : Injective (boxCoordinates φ) := fun _ _ e =>
  sub_left_injective (h.injective e)

lemma differential_coordinates (x v : E3) :
    differential (𝓡 3) (𝓡 3) (boxCoordinates φ) x v =
      differential (𝓡 3) (𝓡 3) φ (x - !₂[0, 0, 1]) v := by
  have hd : HasFDerivAt (fun y : E3 => y - !₂[0, 0, 1]) (ContinuousLinearMap.id ℝ E3) x :=
    (hasFDerivAt_id x).sub_const _
  exact DFunLike.congr_fun
    ((((h.isLocalDiffeomorphAt _).mdifferentiableAt (by simp)).hasMFDerivAt.comp x
      hd.hasMFDerivAt).mfderiv) v

/-- What the graph carries at a point of the straight segment. -/
lemma of_curve_eq {e : X.graph.Strand} {t z : ℝ} (ht : t ∈ X.graph.domain e)
    (hz : z ∈ Icc (1 : ℝ) 3) (hc : X.graph.curve e t = boxCoordinates φ !₂[1, 0, z]) :
    X.graph.strandColour e = P ∧
      (X.graph.band e t).2 =
        differential (𝓡 3) (𝓡 3) (boxCoordinates φ) !₂[1, 0, z] !₂[-1, 0, 0] ∧
      ∃ a : ℝ, 0 < a ∧ X.graph.velocity e t =
        a • differential (𝓡 3) (𝓡 3) (boxCoordinates φ) !₂[1, 0, z] !₂[0, 0, 1] := by
  have hid : ∀ (p : X.manifold.carrier) (w : E3),
      differential (𝓡 3) (𝓡 3) id p w = w := fun p w => by
    rw [differential, mfderiv_id]
    rfl
  have hmem : X.graph.curve e t ∈ φ '' modificationBox := by
    rw [hc, ← boxCoordinates_image φ]
    exact ⟨_, ⟨⟨by simp, by simp⟩, ⟨by simp, by simp⟩, by simpa using hz⟩, rfl⟩
  obtain ⟨_, ⟨z', -, rfl⟩, heq⟩ := h.strandsAlong_eq.subset ⟨e, t, ht, hmem, rfl⟩
  simp only [placeStrand, id_eq, Prod.mk.injEq] at heq
  obtain ⟨hcol, hband, hray⟩ := heq
  have hp : φ !₂[1, 0, z'] = X.graph.curve e t :=
    (congrArg (fun q : TangentBundle (𝓡 3) X.manifold.carrier => q.proj) hband :)
  have hv : (differential (𝓡 3) (𝓡 3) φ !₂[1, 0, z'] (planeFraming !₂[0, 0, 1]) : E3) =
      differential (𝓡 3) (𝓡 3) id (X.graph.curve e t) (X.graph.band e t).2 :=
    (congrArg (fun q : TangentBundle (𝓡 3) X.manifold.carrier => (q.2 : E3)) hband :)
  have hx : (!₂[1, 0, z'] : E3) = !₂[1, 0, z] - !₂[0, 0, 1] := h.injective (hp.trans hc)
  rw [hx] at hv hray
  refine ⟨hcol.symm, ?_, ?_⟩
  · rw [h.differential_coordinates]
    refine ((hv.trans (hid _ _)).symm).trans
      (congrArg (differential (𝓡 3) (𝓡 3) φ _) ?_)
    ext i; fin_cases i <;> simp [planeFraming]
  · obtain ⟨a, ha, hav⟩ := hray.symm.subset ⟨1, mem_Ioi.2 one_pos, rfl⟩
    refine ⟨a, ha, ?_⟩
    rw [h.differential_coordinates]
    simpa [hid] using hav.symm

/-- The graph meets the box in the straight segment alone. -/
lemma eq_segment {x : E3} (hx : x ∈ boxNear 0) (hg : boxCoordinates φ x ∈ X.graph.image) :
    x 2 ∈ Icc (1 : ℝ) 3 ∧ x = !₂[1, 0, x 2] := by
  have hmem : boxCoordinates φ x ∈ φ '' modificationBox := by
    rw [← boxCoordinates_image φ]
    exact ⟨x, hx, rfl⟩
  rcases hg with hg | hg
  · obtain ⟨e, t, ht, he⟩ := mem_iUnion.1 hg
    rw [← he] at hmem
    obtain ⟨_, ⟨z, hz, rfl⟩, heq⟩ := h.strandsAlong_eq.subset ⟨e, t, ht, hmem, rfl⟩
    have hp : φ !₂[1, 0, z] = X.graph.curve e t :=
      (congrArg (fun q => (q.2.1).proj) heq :)
    have hxe : x - !₂[0, 0, 1] = !₂[1, 0, z] := h.injective (he.symm.trans hp.symm)
    have hx' : x = !₂[1, 0, z + 1] := by
      rw [sub_eq_iff_eq_add] at hxe
      rw [hxe]
      ext i; fin_cases i <;> simp
    rw [hx']
    exact ⟨by simp; constructor <;> linarith [hz.1, hz.2], by simp⟩
  · obtain ⟨k, hk⟩ := mem_iUnion.1 hg
    exact absurd hmem (disjoint_left.1 (h.disjoint_coupon k) hk)

/-- Every point of the segment is an inner point of a strand. -/
lemma exists_param {z : ℝ} (hz : z ∈ Icc (1 : ℝ) 3) :
    ∃ e, ∃ t ∈ X.graph.domain e, X.graph.curve e t = boxCoordinates φ !₂[1, 0, z] := by
  obtain ⟨e, t, ht, -, heq⟩ := h.strandsAlong_eq.symm.subset
    ⟨_, ⟨z - 1, ⟨by linarith [hz.1], by linarith [hz.2]⟩, rfl⟩, rfl⟩
  refine ⟨e, t, ht, ?_⟩
  have hp : φ !₂[1, 0, z - 1] = X.graph.curve e t := (congrArg (fun q => (q.2.1).proj) heq :)
  rw [← hp, boxCoordinates]
  congr 1
  ext i; fin_cases i <;> simp

/-- A parameter of a point of the segment is an inner one. -/
lemma mem_interior_of_curve_eq {e : X.graph.Strand} {t z : ℝ} (ht : t ∈ X.graph.domain e)
    (hz : z ∈ Icc (1 : ℝ) 3) (hc : X.graph.curve e t = boxCoordinates φ !₂[1, 0, z]) :
    t ∈ interior (X.graph.domain e) := by
  rcases e with i | i
  · simp [EmbeddedRibbonGraph.domain]
  · show t ∈ interior (Icc (0 : ℝ) 1)
    rw [interior_Icc]
    by_contra hn
    obtain ⟨k, rfl⟩ : ∃ k : Fin 2, ((k : ℕ) : ℝ) = t := by
      rcases ht.1.eq_or_lt with h0 | h0
      · exact ⟨0, by simpa using h0⟩
      · exact ⟨1, by simpa using le_antisymm (not_lt.1 fun h' => hn ⟨h0, h'⟩) ht.2⟩
    rcases hq : X.graph.endpoint (i, k) with ⟨co, p⟩ | f
    · refine disjoint_left.1 (h.disjoint_coupon co)
        ⟨_, (X.graph.label co).portPoint_mem p, (X.graph.attached i k co p hq).2.2.1.symm⟩ ?_
      rw [show (X.graph.edge i _).proj = _ from hc, ← boxCoordinates_image φ]
      exact ⟨_, ⟨⟨by simp, by simp⟩, ⟨by simp, by simp⟩, by simpa using hz⟩, rfl⟩
    · exact absurd f.2 (by simp [X.isClosed])

/-- One strand runs through the box, and a slightly larger box meets the graph in it alone. -/
theorem exists_boxStrand :
    ∃ e a b η c w, X.IsBoxStrand P (boxCoordinates φ) e a b η c w := by
  set ψ := boxCoordinates φ
  have hψ := h.isLocalDiffeomorph_coordinates
  have hψi := h.injective_coordinates
  set Φ := hψ.toPartialDiffeomorphOfInjective hψi
  set R := range ψ
  have hR : IsOpen R := hψ.isOpen_range
  set inv := Function.invFun ψ
  have hinv : ContMDiffOn (𝓡 3) (𝓡 3) ∞ inv R := Φ.contMDiffOn_invFun
  have hleft : ∀ x, inv (ψ x) = x := leftInverse_invFun hψi
  have hright : ∀ y ∈ R, ψ (inv y) = y := fun y hy => invFun_eq hy
  have hback : ∀ y ∈ R, ∀ v : E3, differential (𝓡 3) (𝓡 3) ψ (inv y)
      (mfderiv (𝓡 3) (𝓡 3) inv y v) = v := fun y hy v => by
    have hev : ψ ∘ inv =ᶠ[𝓝 y] id := eventually_of_mem (hR.mem_nhds hy) fun z hz => hright z hz
    have hc := mfderiv_comp (I'' := 𝓡 3) y ((hψ (inv y)).mdifferentiableAt (by simp))
      ((hinv.contMDiffAt (hR.mem_nhds hy)).mdifferentiableAt (by simp))
    rw [hev.mfderiv_eq, mfderiv_id] at hc
    exact (DFunLike.congr_fun hc v).symm
  obtain ⟨e, t₀, ht₀, hct₀⟩ := h.exists_param (z := 1) ⟨le_rfl, by norm_num⟩
  set γ := X.graph.curve e
  set I := interior (X.graph.domain e)
  have hbandI : ContMDiffOn 𝓘(ℝ) (𝓡 3).tangent ∞ (X.graph.band e) I := by
    rcases e with i | i
    · exact (X.graph.isFramedLinkBand.smooth i).contMDiffOn
    · exact (X.graph.smooth_edge i).mono interior_subset
  have hγI : ContMDiffOn 𝓘(ℝ) (𝓡 3) ∞ γ I := (Bundle.contMDiff_proj (IB := 𝓡 3)
    (TangentSpace (𝓡 3) : X.manifold.carrier → Type _)).comp_contMDiffOn hbandI
  set S := I ∩ γ ⁻¹' R
  have hS : IsOpen S := hγI.continuousOn.isOpen_inter_preimage isOpen_interior hR
  set c : ℝ → E3 := fun t => inv (γ t)
  set w : ℝ → E3 := fun t => (tangentMap (𝓡 3) (𝓡 3) inv (X.graph.band e t)).2
  have hcw : ContDiffOn ℝ ∞ c S ∧ ContDiffOn ℝ ∞ w S := by
    have hT : ContMDiffOn (𝓡 3).tangent (𝓡 3).tangent ∞ (tangentMap (𝓡 3) (𝓡 3) inv)
        (Bundle.TotalSpace.proj ⁻¹' R) := by
      refine (hinv.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hR.uniqueMDiffOn).congr ?_
      intro q hq
      rw [tangentMapWithin_eq_tangentMap (hR.uniqueMDiffOn q.proj hq)
        ((hinv.contMDiffAt (hR.mem_nhds hq)).mdifferentiableAt (by simp))]
    have hfl : ContMDiff (𝓡 3).tangent 𝓘(ℝ, E3 × E3) ∞
        (fun q : TangentBundle (𝓡 3) E3 => (q.proj, (q.2 : E3))) :=
      contMDiff_tangentBundleModelSpaceHomeomorph (I := 𝓡 3) (n := ∞)
    have hh := hfl.comp_contMDiffOn (hT.comp (hbandI.mono (inter_subset_left (t := γ ⁻¹' R)))
      fun t ht => ht.2)
    exact ⟨hh.contDiffOn.fst, hh.contDiffOn.snd⟩
  have hψc : ∀ t ∈ S, γ t = ψ (c t) := fun t ht => (hright _ ht.2).symm
  have hwband : ∀ t ∈ S, differential (𝓡 3) (𝓡 3) ψ (c t) (w t) = (X.graph.band e t).2 :=
    fun t ht => hback _ ht.2 _
  have hcd : ∀ t ∈ S, DifferentiableAt ℝ c t := fun t ht =>
    (hcw.1.contDiffAt (hS.mem_nhds ht)).differentiableAt (by simp)
  have hvel : ∀ t ∈ S, differential (𝓡 3) (𝓡 3) ψ (c t) (deriv c t) =
      X.graph.velocity e t := by
    intro t ht
    have hev : ψ ∘ c =ᶠ[𝓝 t] γ :=
      eventually_of_mem (hS.mem_nhds ht) fun u hu => (hψc u hu).symm
    have hd := (hψ (c t)).mdifferentiableAt (by simp) |>.hasMFDerivAt.comp t
      (hcd t ht).mdifferentiableAt.hasMFDerivAt
    show _ = mfderivWithin 𝓘(ℝ) (𝓡 3) γ (X.graph.domain e) t (1 : ℝ)
    rw [mfderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 ht.1), ← hev.mfderiv_eq, hd.mfderiv,
      mfderiv_eq_fderiv]
    exact congrArg (differential (𝓡 3) (𝓡 3) ψ (c t))
      (fderiv_apply_one_eq_deriv (f := c) (x := t)).symm
  -- data at a point of the segment
  set seg : Set E3 := {x | x 2 ∈ Icc (1 : ℝ) 3 ∧ x = !₂[1, 0, x 2]}
  have hdat : ∀ t ∈ S, c t ∈ seg → X.graph.strandColour e = P ∧ w t = !₂[-1, 0, 0] ∧
      0 < deriv c t 2 ∧ deriv c t = !₂[0, 0, deriv c t 2] := by
    intro t ht hseg
    have hct : X.graph.curve e t = ψ !₂[1, 0, c t 2] := (hψc t ht).trans (congrArg ψ hseg.2)
    obtain ⟨hcol, hband, a, ha, hv⟩ := h.of_curve_eq (interior_subset ht.1) hseg.1 hct
    have hinj := (bijective_differential (hψ (c t)) (by simp : (∞ : ℕ∞ω) ≠ 0)).injective
    rw [← hseg.2] at hband hv
    have hd : deriv c t = a • (!₂[0, 0, 1] : E3) :=
      hinj ((hvel t ht).trans (hv.trans (map_smul _ a _).symm))
    refine ⟨hcol, hinj ((hwband t ht).trans hband), by rw [hd]; simpa using ha, ?_⟩
    rw [hd]
    ext i; fin_cases i <;> simp
  have hfd : ∀ t ∈ S, HasDerivAt (fun u => c u 2) (deriv c t 2) t := fun t ht =>
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt t (hcd t ht).hasDerivAt
  have hmono : ∀ u v, Icc u v ⊆ S → (∀ t ∈ Icc u v, 0 < deriv c t 2) →
      StrictMonoOn (fun t => c t 2) (Icc u v) := fun u v huv hpos => by
    refine strictMonoOn_of_deriv_pos (convex_Icc u v)
      (fun t ht => (hfd t (huv ht)).continuousAt.continuousWithinAt) fun t ht => ?_
    rw [(hfd t (huv (interior_subset ht))).deriv]
    exact hpos t (interior_subset ht)
  have hI₀ := h.mem_interior_of_curve_eq ht₀ ⟨le_rfl, by norm_num⟩ hct₀
  have hS₀ : t₀ ∈ S := ⟨hI₀, ⟨_, hct₀.symm⟩⟩
  have hc₀ : c t₀ = !₂[1, 0, 1] := by
    show inv (γ t₀) = _
    rw [show γ t₀ = ψ !₂[1, 0, 1] from hct₀, hleft]
  -- the parameters of the segment
  set T := {t | t₀ ≤ t ∧ ∀ u ∈ Icc t₀ t, u ∈ S ∧ c u ∈ seg}
  have hT₀ : t₀ ∈ T := ⟨le_rfl, fun u hu => by
    rw [le_antisymm hu.2 hu.1, hc₀]
    exact ⟨hS₀, by simp, by simp⟩⟩
  have hTlt : ∀ t ∈ T, t < t₀ + 1 := fun t ht => by
    by_contra hge
    push Not at hge
    rcases e with i | i
    · have hm := hmono t₀ (t₀ + 1) (fun u hu => (ht.2 u ⟨hu.1, hu.2.trans hge⟩).1)
        (fun u hu => (hdat u (ht.2 u ⟨hu.1, hu.2.trans hge⟩).1
          (ht.2 u ⟨hu.1, hu.2.trans hge⟩).2).2.2.1)
      have hlt := hm (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith))
        (show t₀ < t₀ + 1 by linarith)
      have hp : γ (t₀ + 1) = γ t₀ :=
        congrArg (fun q => q.proj) (X.graph.isFramedLinkBand.periodic i t₀)
      simp [c, hp] at hlt
    · have h1 : t₀ ∈ Ioo (0 : ℝ) 1 := by simpa [I, EmbeddedRibbonGraph.domain] using hI₀
      have h2 := interior_subset (ht.2 (t₀ + 1) ⟨by linarith, hge⟩).1.1
      exact absurd (h2 : t₀ + 1 ∈ Icc (0 : ℝ) 1).2 (by linarith [h1.1])
  have hbdd : BddAbove T := ⟨t₀ + 1, fun t ht => (hTlt t ht).le⟩
  set t₂ := sSup T
  have ht₀₂ : t₀ ≤ t₂ := le_csSup hbdd hT₀
  have hlow : ∀ u ∈ Ico t₀ t₂, u ∈ S ∧ c u ∈ seg := fun u hu => by
    obtain ⟨t, ht, hut⟩ := exists_lt_of_lt_csSup ⟨t₀, hT₀⟩ hu.2
    exact ht.2 u ⟨hu.1, hut.le⟩
  have ht₂T : t₂ ∈ T := by
    refine ⟨ht₀₂, fun u hu => ?_⟩
    rcases hu.2.lt_or_eq with hlt | rfl
    · exact hlow u ⟨hu.1, hlt⟩
    rcases ht₀₂.eq_or_lt with heq | hlt
    · rw [← heq]; exact hT₀.2 t₀ (left_mem_Icc.2 le_rfl)
    have hdom : t₂ ∈ X.graph.domain e := by
      rcases e with i | i
      · exact mem_univ _
      · have hIcc : Ico t₀ t₂ ⊆ Icc (0 : ℝ) 1 := fun u hu => interior_subset (hlow u hu).1.1
        exact isClosed_Icc.closure_subset_iff.2 hIcc
          (by rw [closure_Ico hlt.ne]; exact right_mem_Icc.2 hlt.le)
    have hK : IsCompact (ψ '' seg) := by
      refine IsCompact.image ?_ hψ.contMDiff.continuous
      have : seg = (fun z : ℝ => (!₂[1, 0, z] : E3)) '' Icc 1 3 := by
        ext x
        constructor
        · exact fun hx => ⟨x 2, hx.1, hx.2.symm⟩
        · rintro ⟨z, hz, rfl⟩
          exact ⟨by simpa using hz, by simp⟩
      rw [this]
      exact isCompact_Icc.image ((PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop))
    obtain ⟨x, hx, hxe⟩ : γ t₂ ∈ ψ '' seg := by
      have hcont : ContinuousWithinAt γ (Ico t₀ t₂) t₂ := by
        have : ContinuousWithinAt γ (X.graph.domain e) t₂ := by
          rcases e with i | i
          · exact (X.graph.isFramedLinkBand.contMDiff_proj i).continuous.continuousWithinAt
          · exact ((Bundle.contMDiff_proj (IB := 𝓡 3)
              (TangentSpace (𝓡 3) : X.manifold.carrier → Type _)).comp_contMDiffOn
                (X.graph.smooth_edge i)).continuousOn t₂ hdom
        exact this.mono fun u hu => interior_subset (hlow u hu).1.1
      refine hK.isClosed.closure_subset (hcont.mem_closure
        (by rw [closure_Ico hlt.ne]; exact right_mem_Icc.2 hlt.le)
        fun u hu => ?_)
      exact ⟨c u, (hlow u hu).2, (hψc u (hlow u hu).1).symm⟩
    have hI₂ := h.mem_interior_of_curve_eq hdom hx.1 (hxe.symm.trans (congrArg ψ hx.2))
    refine ⟨⟨hI₂, ⟨x, hxe⟩⟩, ?_⟩
    show inv (γ t₂) ∈ seg
    rw [← hxe, hleft]
    exact hx
  have hseg : ∀ u ∈ Icc t₀ t₂, u ∈ S ∧ c u ∈ seg := ht₂T.2
  have hposseg : ∀ u ∈ Icc t₀ t₂, 0 < deriv c u 2 := fun u hu =>
    (hdat u (hseg u hu).1 (hseg u hu).2).2.2.1
  -- an open set of parameters about them
  set O := {t | t ∈ S ∧ 0 < deriv c t 2 ∧ c t 0 ∈ Ioo (1 / 2 : ℝ) (3 / 2) ∧
    c t 1 ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)}
  have hO : IsOpen O := by
    have hp : ∀ i, Continuous fun x : E3 => x i := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
    have hc' := hcw.1.continuousOn_deriv_of_isOpen hS (by simp)
    have := (((hp 2).comp_continuousOn hc').prodMk (((hp 0).comp_continuousOn
      hcw.1.continuousOn).prodMk ((hp 1).comp_continuousOn hcw.1.continuousOn))
        ).isOpen_inter_preimage hS (isOpen_Ioi.prod
          ((isOpen_Ioo (a := (1 / 2 : ℝ)) (b := 3 / 2)).prod
            (isOpen_Ioo (a := (-(1 / 2) : ℝ)) (b := 1 / 2))) (s := Ioi (0 : ℝ)))
    exact this
  have hsegO : Icc t₀ t₂ ⊆ O := fun u hu => by
    refine ⟨(hseg u hu).1, hposseg u hu, ?_⟩
    rw [(hseg u hu).2.2]
    norm_num
  have htop : c t₂ 2 = 3 := by
    refine (hseg t₂ (right_mem_Icc.2 ht₀₂)).2.1.2.eq_of_not_lt fun hlt => ?_
    have hev : ∀ᶠ u in 𝓝 t₂, u ∈ O ∧ c u 2 < 3 := by
      filter_upwards [hO.mem_nhds (hsegO (right_mem_Icc.2 ht₀₂)),
        (hfd t₂ (hseg t₂ (right_mem_Icc.2 ht₀₂)).1).continuousAt.eventually
          (eventually_lt_nhds hlt)] with u h1 h2 using ⟨h1, h2⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
    have hin : ∀ u ∈ Icc t₂ (t₂ + δ / 2), u ∈ O ∧ c u 2 < 3 := fun u hu =>
      hball (by rw [Real.dist_eq, abs_of_nonneg (by linarith [hu.1])]; linarith [hu.2])
    have hm := hmono t₂ (t₂ + δ / 2) (fun u hu => (hin u hu).1.1) fun u hu => (hin u hu).1.2.1
    have hnew : t₂ + δ / 2 ∈ T := by
      refine ⟨by linarith, fun u hu => ?_⟩
      rcases le_or_gt u t₂ with h' | h'
      · exact hseg u ⟨hu.1, h'⟩
      obtain ⟨⟨hS', -, hx, hy⟩, hlt3⟩ := hin u ⟨h'.le, hu.2⟩
      have h1 : (1 : ℝ) ≤ c u 2 := (hseg t₂ (right_mem_Icc.2 ht₀₂)).2.1.1.trans
        (hm (left_mem_Icc.2 (by linarith)) ⟨h'.le, hu.2⟩ h').le
      refine ⟨hS', h.eq_segment ?_ ?_⟩
      · simp only [boxNear, neg_zero, add_zero, sub_zero]
        exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ⟨by linarith [hy.1], by linarith [hy.2]⟩,
          h1, hlt3.le⟩
      · show ψ (c u) ∈ X.graph.image
        rw [← hψc u hS']
        exact .inl (mem_iUnion.2 ⟨e, u, interior_subset hS'.1, rfl⟩)
    linarith [le_csSup hbdd hnew]
  obtain ⟨δ, hδ, hδO⟩ := (isCompact_Icc (a := t₀) (b := t₂)).exists_cthickening_subset_open hO hsegO
  set δ' := min δ ((t₀ + 1 - t₂) / 2)
  have hδ' : 0 < δ' := lt_min hδ (by linarith [hTlt t₂ ht₂T])
  set a := t₀ - δ'
  set b := t₂ + δ'
  have habO : Icc a b ⊆ O := fun u hu => hδO (by
    have hmin : δ' ≤ δ := min_le_left _ _
    rcases le_or_gt u t₀ with h1 | h1
    · exact Metric.mem_cthickening_of_dist_le _ t₀ δ _ (left_mem_Icc.2 ht₀₂)
        (by rw [Real.dist_eq, abs_of_nonpos (by linarith)]; linarith [hu.1])
    rcases le_or_gt t₂ u with h2 | h2
    · exact Metric.mem_cthickening_of_dist_le _ t₂ δ _ (right_mem_Icc.2 ht₀₂)
        (by rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith [hu.2])
    · exact Metric.self_subset_cthickening _ ⟨h1.le, h2.le⟩)
  have hm := hmono a b (fun u hu => (habO hu).1) fun u hu => (habO hu).2.1
  have hz₀ : c t₀ 2 = 1 := by rw [hc₀]; simp
  have hmem₀ : t₀ ∈ Icc a b := ⟨by linarith, by linarith⟩
  have hmem₂ : t₂ ∈ Icc a b := ⟨by linarith, by linarith⟩
  have hca : c a 2 < 1 := hz₀ ▸ hm (left_mem_Icc.2 (by linarith)) hmem₀ (by linarith)
  have hcb : 3 < c b 2 := htop ▸ hm hmem₂ (right_mem_Icc.2 (by linarith)) (by linarith)
  -- the larger box
  have hsub : ∀ t ∈ Ioo a b, t ∈ interior (X.graph.domain e) := fun t ht =>
    (habO (Ioo_subset_Icc_self ht)).1.1
  have hba : b ≤ a + 1 := by linarith [min_le_right δ ((t₀ + 1 - t₂) / 2)]
  set F := ψ ⁻¹' (X.graph.image \ γ '' Ioo a b)
  have hF : IsClosed F :=
    (X.graph.isClosed_image_diff hsub hba).preimage hψ.contMDiff.continuous
  have hbox : IsCompact (boxNear 0) := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · simp only [boxNear, ofPred_and]
      exact (isClosed_Icc.preimage (by fun_prop)).inter
        ((isClosed_Icc.preimage (by fun_prop)).inter (isClosed_Icc.preimage (by fun_prop)))
    · refine (Metric.isBounded_closedBall (x := (0 : E3)) (r := 5)).subset fun x hx => ?_
      rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
      refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
      obtain ⟨⟨p, p'⟩, ⟨q, q'⟩, s, s'⟩ := hx
      simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
      nlinarith
  have hdisj : Disjoint (boxNear 0) F := disjoint_left.2 fun x hx ⟨himg, hn⟩ => by
    obtain ⟨hz, hxe⟩ := h.eq_segment hx himg
    have hcts : ContinuousOn (fun t => c t 2) (Icc t₀ t₂) := fun u hu =>
      (hfd u (hseg u hu).1).continuousAt.continuousWithinAt
    obtain ⟨u, hu, hue⟩ := intermediate_value_Icc ht₀₂ hcts
      (show x 2 ∈ Icc (c t₀ 2) (c t₂ 2) by rw [hz₀, htop]; exact hz)
    refine hn ⟨u, ⟨by linarith [hu.1], by linarith [hu.2]⟩, ?_⟩
    rw [hψc u (hseg u hu).1, (hseg u hu).2.2, hxe]
    simp only at hue
    rw [hue]
  obtain ⟨ρ, hρ, hthick⟩ := hbox.exists_cthickening_subset_open hF.isOpen_compl
    hdisj.subset_compl_right
  set η := min (min (ρ / 4) (1 / 4)) (min ((1 - c a 2) / 2) ((c b 2 - 3) / 2))
  have hη : 0 < η := lt_min (lt_min (by linarith) (by norm_num))
    (lt_min (by linarith) (by linarith))
  have hη1 : η ≤ ρ / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hη2 : η ≤ (1 - c a 2) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hη3 : η ≤ (c b 2 - 3) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hab : Icc a b ⊆ S := fun u hu => (habO hu).1
  refine ⟨e, a, b, η, c, w, ⟨by linarith, hba, hη,
    (min_le_left _ _).trans (min_le_right _ _), fun t ht => (hab ht).1, ⟨S, hS, hab, hcw⟩,
    (hdat t₀ hS₀ (hseg t₀ (left_mem_Icc.2 ht₀₂)).2).1, fun t ht => hψc t (hab ht),
    fun t ht => hwband t (hab ht), fun t ht => hvel t (hab ht), fun t ht => (habO ht).2.1,
    fun t ht => (habO ht).2.2, by linarith, by linarith, fun t ht hz => ?_, fun x hx hg => ?_⟩⟩
  · have hu : t ∈ Icc t₀ t₂ :=
      ⟨(hm.le_iff_le hmem₀ ht).1 (hz₀ ▸ hz.1 : c t₀ 2 ≤ c t 2),
        (hm.le_iff_le ht hmem₂).1 (htop ▸ hz.2 : c t 2 ≤ c t₂ 2)⟩
    obtain ⟨-, hw', -, hd⟩ := hdat t (hseg t hu).1 (hseg t hu).2
    exact ⟨(hseg t hu).2.2, hw', hd⟩
  · set p : E3 := !₂[max 0 (min (x 0) 3), max (-1) (min (x 1) 1), max 1 (min (x 2) 3)]
    have hp : p ∈ boxNear 0 := by
      simp [p, boxNear]
    have hd : dist x p ≤ ρ := by
      rw [EuclideanSpace.dist_eq]
      refine Real.sqrt_le_iff.2 ⟨hρ.le, ?_⟩
      obtain ⟨⟨x0, x0'⟩, ⟨x1, x1'⟩, x2, x2'⟩ := hx
      have e0 : |x 0 - max 0 (min (x 0) 3)| ≤ η := by
        rw [abs_le]; constructor <;> simp only [max_def, min_def] <;> split_ifs <;> linarith
      have e1 : |x 1 - max (-1) (min (x 1) 1)| ≤ η := by
        rw [abs_le]; constructor <;> simp only [max_def, min_def] <;> split_ifs <;> linarith
      have e2 : |x 2 - max 1 (min (x 2) 3)| ≤ η := by
        rw [abs_le]; constructor <;> simp only [max_def, min_def] <;> split_ifs <;> linarith
      simp only [Fin.sum_univ_three, Real.dist_eq, sq_abs]
      have s : ∀ y, |y| ≤ η → y ^ 2 ≤ η ^ 2 := fun y hy => by
        rw [← sq_abs y]; exact pow_le_pow_left₀ (abs_nonneg y) hy 2
      have := s _ e0
      have := s _ e1
      have := s _ e2
      simp [p]
      nlinarith
    have hxF : x ∈ Fᶜ := hthick (Metric.mem_cthickening_of_dist_le x p ρ _ hp hd)
    obtain ⟨t, ht, hte⟩ : ψ x ∈ γ '' Ioo a b := by_contra fun h' => hxF ⟨hg, h'⟩
    refine ⟨t, ht, hψi ?_⟩
    show ψ x = ψ (c t)
    rw [← hψc t (hab (Ioo_subset_Icc_self ht)), hte]

end IsModificationBox

end Canon.ColouredTriple

end
