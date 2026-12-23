import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.DiscPlumbing.CoreMap
import Canon.Other.Proofs.Lemmas.Skein.FramedLinkIsotopy
import Canon.Other.Proofs.Lemmas.Skein.UnionIsotopy

/-!
# A self-crossing seen from the disc

A chart in which a component of a link crosses itself as the figure eight does gives a map near
the cube and the figure eight of the disc that carries every link of the disc agreeing with a
model in the cube to the link agreeing with that model in the chart, less the other components,
which it keeps away from.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Real Set Module Filter Function

namespace Canon.Skein.DiscPlumbing

open Closure TwicePuncturedDisc Skein.Torus

/-- The figure eight of space at the heights `ζ`. -/
def kinkSet (ζ : ℝ → ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  range fun t => pt (ucoord t) (wcoord t) (ζ t)

/-- A point of the figure eight of space, squeezed into the disc. -/
lemma squeezePoint_kink (ζ : ℝ → ℝ) (t : ℝ) :
    squeezePoint (pt (ucoord t) (wcoord t) (ζ t)) = kinkPoint ζ t := by
  rw [squeezePoint_pt, kinkPoint]
  simp [kinkCurve, wcoord]
  congr 2
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {o : ManifoldOrientation I M} {χ : EuclideanSpace ℝ (Fin 3) → M} {K : Set (TangentBundle I M)}
  {L : FramedLink I M}

/-- **A self-crossing seen from the disc.** If in the chart `χ` the component `i` of `L`, with
parameter `b`, runs as the figure eight at heights `ζ` and the other components keep out of the
chart, there are a map near the cube and the figure eight and the link of the other components,
outside an open set round the image, such that a link of the disc with a model in the cube goes to
the link with that model in the chart, less those components. -/
theorem exists_selfCrossingMap (hχ : IsPositiveEmbedding o χ) {ζ : ℝ → ℝ}
    (hd : IsDiscLink (fun _ : Fin 1 => kinkCurve 0) fun _ t => Window.height (ζ t))
    (hζ : ∀ t, |ζ t| < 1) {b : ℝ → TangentBundle I M} (hb : IsFramedLinkBand fun _ : Fin 1 => b)
    {i : Fin L.numComponents} (hbi : range b = range (L.band i))
    (hwin : ∀ t, sn t ^ 2 < 1 / 8 →
      b t = tangentMap (𝓡 3) I χ ⟨pt (ucoord t) (wcoord t) (ζ t), vertical⟩)
    {S : Set (EuclideanSpace ℝ (Fin 3))} (hL : AgreesWith χ K S L)
    (hS : S ∩ modelBox = kinkSet ζ ∩ modelBox)
    (hfar : ∀ p, χ p ∈ L.image → χ p ∈ range (L.curve i)) :
    ∃ (Φ : twicePuncturedDisc × openUnitInterval → M)
      (O : Set (twicePuncturedDisc × openUnitInterval)) (C : FramedLink I M) (N : Set M),
      IsOpen O ∧ boxCoord ⁻¹' modelBox ∪ range (fun t => (kinkPoint ζ t).proj) ⊆ O ∧
      ContMDiffOn discModel I ∞ Φ O ∧
      InjOn Φ (boxCoord ⁻¹' modelBox ∪ range fun t => (kinkPoint ζ t).proj) ∧
      (∀ x ∈ boxCoord ⁻¹' modelBox ∪ range (fun t => (kinkPoint ζ t).proj),
        PreservesOrientationAt (thickeningOrientation TwicePuncturedDisc.orientation) o Φ x) ∧
      IsOpen N ∧ Disjoint C.image (closure N) ∧
      MapsTo Φ (boxCoord ⁻¹' modelBox ∪ range fun t => (kinkPoint ζ t).proj) N ∧
      ∀ (S' T : Set (EuclideanSpace ℝ (Fin 3)))
        (M' : FramedLink discModel (twicePuncturedDisc × openUnitInterval)) (L' : FramedLink I M),
        M'.support = squeezePoint '' T → T \ modelBox = kinkSet ζ \ modelBox →
        T ∩ modelBox = S' ∩ modelBox → AgreesWith χ K S' L' →
        L'.support = tangentMap discModel I Φ '' M'.support ∪ C.support := by
  -- the component meets the cube of the chart only as the figure eight does
  have hband : ∀ t, b t ∈ L.support := fun t => by
    obtain ⟨s, hs⟩ : b t ∈ range (L.band i) := hbi ▸ mem_range_self t
    exact mem_iUnion.2 ⟨i, s, hs⟩
  have hmem : ∀ t, ∀ p ∈ modelBox, (b t).proj = χ p → p ∈ kinkSet ζ ∩ modelBox := by
    intro t p hp h
    have ht := hband t
    rw [hL.2] at ht
    rcases ht with ht | ⟨r, hr, he⟩
    · exact absurd ⟨p, hp, h.symm⟩ (hL.1.notMem_of_mem_left ⟨_, ht, rfl⟩)
    · obtain rfl : r = p :=
        hχ.1.injective ((congrArg Bundle.TotalSpace.proj he : χ r = (b t).proj).trans h)
      exact hS ▸ hr
  obtain ⟨Φ, O, hO, hsub, hΦ, hinj, hpos, hΦb, hΦbox⟩ := exists_coreMap hχ hd hζ hb hwin
    fun t p hp h => (hmem t p hp h).1
  -- the other components
  let e : Fin (Fintype.card {j // j ≠ i}) → Fin L.numComponents :=
    fun k => ((Fintype.equivFin {j // j ≠ i}).symm k).1
  have he : Injective e := fun k l h =>
    (Fintype.equivFin {j // j ≠ i}).symm.injective (Subtype.ext h)
  let C : FramedLink I M := ⟨_, fun k t => L.band (e k) t, by
    simpa using L.isFramedLinkBand.reindex he fun _ => false⟩
  have hCsupp : C.support = ⋃ j ∈ {j | j ≠ i}, range (L.band j) := by
    ext z
    simp only [FramedLink.support, C, mem_iUnion, mem_range, mem_ofPred_eq, exists_prop]
    refine ⟨fun ⟨k, t, hk⟩ => ⟨e k, ((Fintype.equivFin {j // j ≠ i}).symm k).2, t, hk⟩,
      fun ⟨j, hj, t, hjt⟩ => ⟨Fintype.equivFin {j // j ≠ i} ⟨j, hj⟩, t, ?_⟩⟩
    simpa [e] using hjt
  have hsplit : L.support = range b ∪ C.support := by
    rw [hbi, hCsupp]
    ext z
    simp only [FramedLink.support, mem_iUnion, mem_union, mem_ofPred_eq, exists_prop]
    exact ⟨fun ⟨j, hj⟩ => (em (j = i)).imp (fun h => by rwa [h] at hj) fun h => ⟨j, h, hj⟩,
      fun h => h.elim (fun h => ⟨i, h⟩) fun ⟨j, _, hj⟩ => ⟨j, hj⟩⟩
  have hCi : ∀ z ∈ C.image, z ∉ range (L.curve i) := by
    rintro _ ⟨z, hz, rfl⟩ ⟨s, hs⟩
    rw [hCsupp] at hz
    simp only [mem_iUnion, mem_range, mem_ofPred_eq] at hz
    obtain ⟨j, hj, t, rfl⟩ := hz
    exact hj (L.isFramedLinkBand.injective i j s t hs).1.symm
  have hbC : range (fun t => (b t).proj) ⊆ range (L.curve i) := by
    rintro _ ⟨t, rfl⟩
    obtain ⟨s, hs⟩ : b t ∈ range (L.band i) := hbi ▸ mem_range_self t
    exact ⟨s, congrArg Bundle.TotalSpace.proj hs⟩
  -- an open set round the image
  set Q := χ '' {p : EuclideanSpace ℝ (Fin 3) | ∀ k, |p k| ≤ 1} ∪ range fun t => (b t).proj
  have hQ : IsCompact Q := by
    refine (IsCompact.image ?_ hχ.2.1.continuous).union (Function.Periodic.compact_of_continuous
      (fun t => congrArg Bundle.TotalSpace.proj (hb.periodic 0 t)) one_ne_zero
      (hb.contMDiff_proj 0).continuous)
    refine (isCompact_univ_pi fun _ : Fin 3 => isCompact_Icc (a := (-1 : ℝ)) (b := 1)).image
      (PiLp.continuous_toLp 2 fun _ : Fin 3 => ℝ) |>.of_isClosed_subset ?_ fun p hp =>
        ⟨p.ofLp, fun k _ => abs_le.1 (hp k), rfl⟩
    simp only [ofPred_forall]
    exact isClosed_iInter fun k => isClosed_le (by fun_prop) continuous_const
  have hQC : Disjoint Q C.image := disjoint_left.2 fun z hz hzC => hCi z hzC <| hz.elim
    (fun ⟨p, _, hp⟩ => hp ▸ hfar p (by
      obtain ⟨w, hw, hwp⟩ := (hp.symm ▸ hzC : χ p ∈ C.image)
      exact ⟨w, hsplit ▸ Or.inr hw, hwp⟩))
    fun hz => hbC hz
  obtain ⟨N, V, hN, hV, hQN, hCV, hNV⟩ :=
    SeparatedNhds.of_isCompact_isCompact hQ C.isCompact_image hQC
  have hCN : Disjoint C.image (closure N) := (hNV.closure_left hV).symm.mono_left hCV
  have hΦN : MapsTo Φ (boxCoord ⁻¹' modelBox ∪ range fun t => (kinkPoint ζ t).proj) N := by
    rintro x (hx | ⟨t, rfl⟩)
    · refine hQN (Or.inl ⟨boxCoord x, fun k => (hx k).le, ?_⟩)
      have h := congrArg Bundle.TotalSpace.proj (hΦbox _ hx)
      rw [← tangentMap_crossChart hx] at h
      have hxx : crossChart (boxCoord x) = x :=
        boxCoord_injective (boxCoord_crossChart hx)
      exact (h.symm.trans (congrArg Φ hxx) :)
    · exact hQN (Or.inr ⟨t, (congrArg Bundle.TotalSpace.proj (hΦb t)).symm⟩)
  refine ⟨Φ, O, C, N, hO, hsub, hΦ, hinj, hpos, hN, hCN, hΦN, fun S' T M' L' hM' hTout hTin hL' =>
      ?_⟩
  -- the fixed part outside the cube
  set B := b '' {t | pt (ucoord t) (wcoord t) (ζ t) ∉ modelBox}
  have hK : K = B ∪ C.support := by
    have hlp : localPiece χ S ⊆ range b := by
      rintro _ ⟨p, hp, rfl⟩
      obtain ⟨⟨s, rfl⟩, hs⟩ : p ∈ kinkSet ζ ∩ modelBox := hS ▸ hp
      exact ⟨s, hwin s ((sn_sq_lt_of_abs_ucoord_le (abs_lt_two_of_mem_modelBox hs).1.le).trans
        (by norm_num))⟩
    ext z
    constructor
    · intro hz
      have hzL : z ∈ L.support := hL.2 ▸ Or.inl hz
      rw [hsplit] at hzL
      refine hzL.imp ?_ id
      rintro ⟨t, rfl⟩
      refine ⟨t, fun ht => ?_, rfl⟩
      refine hL.1.notMem_of_mem_left ⟨_, hz, rfl⟩ ⟨_, ht, ?_⟩
      rw [hwin t ((sn_sq_lt_of_abs_ucoord_le (abs_lt_two_of_mem_modelBox ht).1.le).trans
        (by norm_num))]
      rfl
    · rintro (⟨t, ht, rfl⟩ | hz)
      · refine (hL.2 ▸ hband t : b t ∈ K ∪ localPiece χ S).resolve_right ?_
        rintro ⟨p, hp, hpt⟩
        obtain ⟨⟨s, rfl⟩, hs⟩ : p ∈ kinkSet ζ ∩ modelBox := hS ▸ hp
        dsimp only at hpt hs
        rw [← hwin s ((sn_sq_lt_of_abs_ucoord_le (abs_lt_two_of_mem_modelBox hs).1.le).trans
          (by norm_num))] at hpt
        obtain ⟨-, k, rfl⟩ := hb.injective 0 0 s t (congrArg Bundle.TotalSpace.proj hpt)
        refine ht ?_
        have hP : pt (ucoord (s + k)) (wcoord (s + k)) (ζ (s + k)) =
            pt (ucoord s) (wcoord s) (ζ s) := by
          have hz := hd.periodic_height
          have hu : Periodic ucoord 1 := ucoord_add_one
          have hw : Periodic wcoord 1 := fun t => by simp [wcoord, sn_add_one, cn_add_one]
          have hζp : Periodic ζ 1 := fun t => by
            have := hz 0 t
            simp only [Window.height] at this
            linarith
          rw [pt_eq_iff]
          exact ⟨by simpa using hu.int_mul k s, by simpa using hw.int_mul k s,
            by simpa using hζp.int_mul k s⟩
        rwa [hP]
      · refine (hL.2 ▸ (hsplit ▸ Or.inr hz) : z ∈ K ∪ localPiece χ S).resolve_right fun h => ?_
        exact hCi z.proj ⟨z, hz, rfl⟩ (hbC (by
          obtain ⟨t, rfl⟩ := hlp h
          exact ⟨t, rfl⟩))
  have hfun : ∀ p ∈ T ∩ modelBox, tangentMap discModel I Φ (squeezePoint p) =
      tangentMap (𝓡 3) I χ ⟨p, vertical⟩ := fun p hp => hΦbox p hp.2
  have hout : (fun p => tangentMap discModel I Φ (squeezePoint p)) '' (T \ modelBox) = B := by
    rw [hTout]
    ext z
    simp only [kinkSet, mem_image, Set.mem_sdiff, B, mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨⟨t, rfl⟩, ht⟩, rfl⟩
      exact ⟨t, ht, by rw [squeezePoint_kink, hΦb]⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨_, ⟨⟨t, rfl⟩, ht⟩, by rw [squeezePoint_kink, hΦb]⟩
  rw [hL'.2, hM', image_image, ← inter_union_sdiff T modelBox, image_union, hout,
    image_congr hfun, hTin, hK]
  simp only [localPiece]
  rw [union_assoc, union_comm C.support, ← union_assoc, union_comm B]

end Canon.Skein.DiscPlumbing

end
