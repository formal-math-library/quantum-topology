import Canon.Other.Proofs.Lemmas.Analysis.IncreasingSqueeze
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.Separation

/-!
# Outer links that avoid the further handlebodies

A link outside one standard handlebody is moved, by squeezing the heights above it, to a link that
avoids all further handlebodies lifted above it and has the same pairings with the links inside.
-/

noncomputable section

open Set
open scoped Manifold ContDiff Topology

open Canon.Skein (joinClass joinClass_eq)

namespace Canon.BHMVPlanar

variable {R : Type*} [CommRing R] (A : Rˣ)

/-- An outer link of one handlebody can be squeezed below the further ones without changing its
pairings with the links inside. -/
theorem exists_outer_joinClass_eq (g : ℕ) (l : List ℕ)
    (K : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (hK : Disjoint K.image (standardHandlebodyUnion [g] : Set (EuclideanSpace ℝ (Fin 3)))) :
    ∃ K' : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)),
      Disjoint K'.image (standardHandlebodyUnion (g :: l) : Set (EuclideanSpace ℝ (Fin 3))) ∧
      (∀ x ∈ K'.image, x 2 < 3 / 2) ∧
      joinClass R A (FramedLink.emptyLink _ _) K' = joinClass R A (FramedLink.emptyLink _ _) K ∧
      ∀ L : FramedLink (𝓡 3) (standardHandlebodyUnion [g]),
        joinClass R A (inSpace L) K' = joinClass R A (inSpace L) K := by
  obtain ⟨f, hf, hfd, hfix, hfb⟩ := exists_bounded_squeeze (a := 1) (b := 3 / 2) (by norm_num)
  obtain ⟨G, hG, hGv⟩ := exists_heightLift hf hfd
  have hone : Real.smoothTransition 1 = 1 := Real.smoothTransition.one_of_one_le le_rfl
  have hz : ∀ x, G 1 x 2 = f (x 2) := fun x => by simp [(hGv 1 x).2, hone]
  have hlow : ∀ x ∈ (standardHandlebodyUnion [g] : Set (EuclideanSpace ℝ (Fin 3))),
      ∀ s, G s x = x := fun x hx s => by
    obtain ⟨k, -, -, hk⟩ := mem_standardHandlebodyUnion.1 hx
    obtain ⟨k, hk0⟩ := k
    obtain rfl : k = 0 := by simpa using hk0
    have h1 : x 2 ≤ 1 := by simpa using hk.2.le
    have h := hGv s x
    rw [hfix _ h1, sub_self, mul_zero, add_zero] at h
    refine PiLp.ext fun i => ?_
    have hp := h.1
    simp only [planeCoord_apply, Complex.ext_iff] at hp
    fin_cases i
    exacts [hp.1, hp.2, h.2]
  let K' := K.map (hG.contDiff_member 1).contMDiff (hG.injective 1) (hG.injective_mfderiv 1)
  have hK' : K'.image = G 1 '' K.image := FramedLink.image_map ..
  have havoid : ∀ s, Disjoint (standardHandlebodyUnion [g] : Set (EuclideanSpace ℝ (Fin 3)))
      (G s '' K.image) := fun s => disjoint_left.2 fun x hx hx' => by
    obtain ⟨p, hp, hpx⟩ := hx'
    obtain rfl : p = x := hG.injective s (hpx.trans (hlow x hx s).symm)
    exact disjoint_left.1 hK hp hx
  have hheight : ∀ x ∈ K'.image, x 2 < 3 / 2 := fun x hx => by
    rw [hK'] at hx
    obtain ⟨p, -, rfl⟩ := hx
    rw [hz]
    exact hfb _
  have hpair : ∀ M : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)),
      M.image ⊆ standardHandlebodyUnion [g] →
      joinClass R A M K' = joinClass R A M K := fun M hM => by
    have hd : Disjoint M.image K.image := hK.symm.mono_left hM
    have hd' : Disjoint M.image K'.image := hK' ▸ (havoid 1).mono_left hM
    rw [joinClass_eq R A hd, joinClass_eq R A hd']
    refine (SkeinModule.mk_eq_mk_of_isIsotopic ?_).symm
    have hid : ∀ x, Function.Injective (mfderiv (𝓡 3) (𝓡 3)
        (id : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) x) := fun x => by
      rw [mfderiv_id]; exact Function.injective_id
    have key := M.isIsotopic_union_families K (g := fun _ => id) (g' := G)
      contMDiff_snd hG.contMDiff_family (fun _ => Function.injective_id) hG.injective
      (fun _ => hid) hG.injective_mfderiv
      (fun s => by rw [image_id]; exact (havoid s).mono_left hM)
      (f₀ := id) (f₁ := id) (f₀' := id) (f₁' := G 1) rfl rfl hG.zero rfl
      (hf₀ := contMDiff_id) (hi₀ := Function.injective_id) (hd₀ := hid)
      (hf₁ := contMDiff_id) (hi₁ := Function.injective_id) (hd₁ := hid)
      (hf₀' := contMDiff_id) (hi₀' := Function.injective_id) (hd₀' := hid)
      (hf₁' := (hG.contDiff_member 1).contMDiff) (hi₁' := hG.injective 1)
      (hd₁' := hG.injective_mfderiv 1)
      (by simpa only [FramedLink.map_id_eq] using hd)
      (by simpa only [FramedLink.map_id_eq] using hd')
    simpa only [FramedLink.map_id_eq] using key
  refine ⟨K', ?_, hheight, hpair _ (by simp [FramedLink.image, FramedLink.support,
    FramedLink.emptyLink]), fun L => hpair _ (image_inSpace_subset L)⟩
  refine disjoint_left.2 fun x hx hxU => ?_
  rcases (mem_union_cons g l).1 hxU with h | h
  · exact disjoint_left.1 (havoid 1) h (hK' ▸ hx)
  · obtain ⟨k, -, -, hk⟩ := mem_standardHandlebodyUnion.1 h
    have : (0 : ℝ) ≤ 2 * ((k : ℕ) : ℝ) := by positivity
    have h0 := hk.1
    have := hheight x hx
    simp [lowerTwo] at h0
    linarith

end Canon.BHMVPlanar
