import Canon.Other.Proofs.Lemmas.Topology.CircleLift
import Canon.Other.Proofs.Lemmas.Topology.CircleLiftStrips
import Canon.Other.Proofs.Lemmas.Manifold.Surface.NullhomotopicCurve
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Replacing a disc by another one with the same rim

A map which pushes part of a space onto a disc through a convex cell is homotopic to the inclusion
by straight segments in the cell. So when a disc in a set is replaced by another disc with the same
rim, the two lying in a cell, the loops of the new set are moved to loops of the old one inside the
ambient set, and maps to the circle keep their real lifts.

## Main definitions

* `Canon.IsDeformedInto`: a map of a set into another one homotopic to the inclusion.

## Main results

* `Canon.IsDeformedInto.exists_disc`: a loop that bounds a disc is moved to one that does.
* `Canon.exists_isDeformedInto_disc`: pushing a part of a cell onto a disc.
* `Canon.IsDiscMap.exists_eqOn_sphere`: discs with one rim are parametrised alike on it.
* `Canon.IsDiscMap.exists_transfer`: carrying one disc onto another with the same rim.
* `Canon.exists_circleLift_of_cell`, `Canon.exists_circleLift_union`: lifts on two closed sets with preconnected intersection.
-/

open Set Metric Function Topology

noncomputable section

namespace Canon

variable {X : Type*} [TopologicalSpace X]

/-- The map `ρ` takes `S` into `T`, keeps `A` pointwise and is homotopic in `O` to the inclusion
of `S`. -/
structure IsDeformedInto (O S T A : Set X) (ρ : X → X) : Prop where
  continuousOn : ContinuousOn ρ S
  mapsTo : MapsTo ρ S T
  eqOn : A.EqOn ρ id
  exists_homotopy : ∃ H : X × ℝ → X, ContinuousOn H (S ×ˢ Icc 0 1) ∧
    MapsTo H (S ×ˢ Icc 0 1) O ∧ (∀ x ∈ S, H (x, 0) = x) ∧ ∀ x ∈ S, H (x, 1) = ρ x

namespace IsDeformedInto

variable {O S T U A : Set X} {ρ σ : X → X}

/-- Two deformations in a row. -/
theorem comp (hρ : IsDeformedInto O S T A ρ) (hσ : IsDeformedInto O T U A σ) :
    IsDeformedInto O S U A (σ ∘ ρ) := by
  classical
  refine ⟨hσ.continuousOn.comp hρ.continuousOn hρ.mapsTo, hσ.mapsTo.comp hρ.mapsTo,
    fun x hx => by simp [hρ.eqOn hx, hσ.eqOn hx], ?_⟩
  obtain ⟨H, hH, hHO, hH0, hH1⟩ := hρ.exists_homotopy
  obtain ⟨K, hK, hKO, hK0, hK1⟩ := hσ.exists_homotopy
  let G : X × ℝ → X := fun p => if p.2 ≤ 1 / 2 then H (p.1, 2 * p.2) else K (ρ p.1, 2 * p.2 - 1)
  have h₁ : MapsTo (fun p : X × ℝ => (p.1, 2 * p.2)) (S ×ˢ Icc 0 (1 / 2)) (S ×ˢ Icc 0 1) :=
    fun p hp => ⟨hp.1, by linarith [hp.2.1], by linarith [hp.2.2]⟩
  have h₂ : MapsTo (fun p : X × ℝ => (ρ p.1, 2 * p.2 - 1)) (S ×ˢ Icc (1 / 2) 1) (T ×ˢ Icc 0 1) :=
    fun p hp => ⟨hρ.mapsTo hp.1, by linarith [hp.2.1], by linarith [hp.2.2]⟩
  have c₁ : ContinuousOn G (S ×ˢ Icc 0 (1 / 2)) :=
    (hH.comp (by fun_prop) h₁).congr fun p hp => if_pos hp.2.2
  have c₂ : ContinuousOn G (S ×ˢ Icc (1 / 2) 1) := by
    refine (hK.comp (ContinuousOn.prodMk (hρ.continuousOn.comp (by fun_prop) fun p hp => hp.1)
      (by fun_prop)) h₂).congr fun p hp => ?_
    by_cases h : p.2 ≤ 1 / 2
    · have he : p.2 = 1 / 2 := le_antisymm h hp.2.1
      simp only [G, if_pos h, comp_apply, he]
      norm_num
      rw [hH1 _ hp.1, hK0 _ (hρ.mapsTo hp.1)]
    · exact if_neg h
  refine ⟨G, fun p hp => ?_, fun p hp => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · have hsp : S ×ˢ Icc (0 : ℝ) 1 = S ×ˢ Icc 0 (1 / 2) ∪ S ×ˢ Icc (1 / 2) 1 := by
      rw [← prod_union, Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
    rw [hsp]
    refine ContinuousWithinAt.union ?_ ?_
    · by_cases h : p.2 ≤ 1 / 2
      · exact c₁ p ⟨hp.1, hp.2.1, h⟩
      · refine continuousWithinAt_of_notMem_closure fun hc => h ?_
        exact (closure_minimal (fun q hq => hq.2.2)
          (isClosed_le continuous_snd continuous_const) hc :)
    · by_cases h : 1 / 2 ≤ p.2
      · exact c₂ p ⟨hp.1, h, hp.2.2⟩
      · refine continuousWithinAt_of_notMem_closure fun hc => h ?_
        exact (closure_minimal (fun q hq => hq.2.1)
          (isClosed_le continuous_const continuous_snd) hc :)
  · by_cases h : p.2 ≤ 1 / 2
    · simp only [G, if_pos h]
      exact hHO (h₁ ⟨hp.1, hp.2.1, h⟩)
    · simp only [G, if_neg h]
      exact hKO (h₂ ⟨hp.1, (not_le.1 h).le, hp.2.2⟩)
  · simp [G, hH0 x hx]
  · norm_num [G]
    exact hK1 _ (hρ.mapsTo hx)

/-- A loop of `S` that bounds a disc in `O` is moved to a loop that bounds one. -/
theorem exists_disc (hρ : IsDeformedInto O S T A ρ) {f : ℂ → X}
    (hf : ContinuousOn f (closedBall 0 1)) (hfO : MapsTo f (closedBall 0 1) O)
    (hfS : MapsTo f (sphere 0 1) S) :
    ∃ f' : ℂ → X, ContinuousOn f' (closedBall 0 1) ∧ MapsTo f' (closedBall 0 1) O ∧
      (sphere 0 1).EqOn f' (ρ ∘ f) := by
  classical
  obtain ⟨H, hH, hHO, hH0, hH1⟩ := hρ.exists_homotopy
  let F : ℂ → X := fun z =>
    if ‖z‖ ≤ 1 / 2 then f ((2 : ℝ) • z) else H (f (‖z‖⁻¹ • z), 2 * ‖z‖ - 1)
  set A₁ := {z : ℂ | ‖z‖ ≤ 1 / 2}
  set A₂ := {z : ℂ | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1}
  have h₁ : MapsTo (fun z : ℂ => (2 : ℝ) • z) A₁ (closedBall 0 1) := fun z (hz : ‖z‖ ≤ 1 / 2) => by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  have hne : ∀ z ∈ A₂, ‖z‖ ≠ 0 := fun z hz => (lt_of_lt_of_le one_half_pos hz.1).ne'
  have hdir : MapsTo (fun z : ℂ => ‖z‖⁻¹ • z) A₂ (sphere 0 1) := fun z hz => by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hne z hz)]
  have h₂ : MapsTo (fun z : ℂ => (f (‖z‖⁻¹ • z), 2 * ‖z‖ - 1)) A₂ (S ×ˢ Icc 0 1) :=
    fun z hz => ⟨hfS (hdir hz), by linarith [hz.1], by linarith [hz.2]⟩
  have hA₁ : IsClosed A₁ := isClosed_le continuous_norm continuous_const
  have hA₂ : IsClosed A₂ := (isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const)
  have c₁ : ContinuousOn F A₁ := (hf.comp (by fun_prop) h₁).congr fun z hz => if_pos hz
  have c₂ : ContinuousOn F A₂ := by
    have hd : ContinuousOn (fun z : ℂ => ‖z‖⁻¹ • z) A₂ :=
      (continuousOn_id.norm.inv₀ hne).smul continuousOn_id
    refine (hH.comp (((hf.mono sphere_subset_closedBall).comp hd hdir).prodMk (by fun_prop))
      h₂).congr fun z hz => ?_
    by_cases h : ‖z‖ ≤ 1 / 2
    · have he : ‖z‖ = 1 / 2 := le_antisymm h hz.1
      simp only [F, if_pos h, comp_apply, he]
      norm_num
      rw [hH0 _ (hfS (by simp [he]))]
    · exact if_neg h
  have hcov : closedBall (0 : ℂ) 1 = A₁ ∪ A₂ := by
    ext z
    simp only [mem_closedBall_zero_iff, A₁, A₂, mem_union, mem_ofPred_eq]
    constructor
    · exact fun h => (le_total ‖z‖ (1 / 2)).imp_right fun h' => ⟨h', h⟩
    · rintro (h | h) <;> [linarith; exact h.2]
  refine ⟨F, hcov ▸ c₁.union_of_isClosed c₂ hA₁ hA₂, ?_, fun z hz => ?_⟩
  · rw [hcov]
    rintro z (hz | hz)
    · simp only [F, if_pos (show ‖z‖ ≤ 1 / 2 from hz)]
      exact hfO (h₁ hz)
    · by_cases h : ‖z‖ ≤ 1 / 2
      · simp only [F, if_pos h]
        exact hfO (h₁ h)
      · simp only [F, if_neg h]
        exact hHO (h₂ hz)
  · rw [mem_sphere_zero_iff_norm] at hz
    simp only [F, hz, if_neg (show ¬(1 : ℝ) ≤ 1 / 2 by norm_num)]
    norm_num
    exact hH1 _ (hfS (by simpa using hz))

end IsDeformedInto

/-- A closed part of a compact convex cell is pushed onto a disc in it by a map with prescribed
values on a closed set, and this map is homotopic to the identity along segments of the cell. -/
theorem exists_isDeformedInto_disc [T4Space X] {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {j : V → X} {C : Set V} (hC : IsCompact C) (hCc : Convex ℝ C)
    (hj : ContinuousOn j C) (hji : InjOn j C) {O A B D : Set X} {q : ℂ → X}
    (hjO : MapsTo j C O) (hA : IsClosed A) (hAO : A ⊆ O) (hB : IsClosed B) (hBC : B ⊆ j '' C)
    (hD : IsClosed D) (hAD : A ∩ B ⊆ D) (hq : IsDiscMap q) (hqB : q '' closedBall 0 1 ⊆ B)
    {φ : X → X} (hφ : ContinuousOn φ D) (hφq : MapsTo φ D (q '' closedBall 0 1))
    (hφA : (A ∩ B).EqOn φ id) :
    ∃ ρ, IsDeformedInto O (A ∪ B) (A ∪ q '' closedBall 0 1) A ρ ∧ D ∩ B ⊆ {x | ρ x = φ x} ∧
      MapsTo ρ B (q '' closedBall 0 1) := by
  classical
  have hQc : IsCompact (q '' closedBall (0 : ℂ) 1) :=
    (isCompact_closedBall 0 1).image_of_continuousOn hq.continuousOn
  set Q := q '' closedBall (0 : ℂ) 1
  -- the inverse of the disc and that of the cell
  set q' := invFunOn q (closedBall (0 : ℂ) 1)
  have hq' : ∀ y ∈ Q, q' y ∈ closedBall (0 : ℂ) 1 ∧ q (q' y) = y := fun y hy =>
    ⟨invFunOn_mem hy, invFunOn_eq hy⟩
  set j' := invFunOn j C
  have hj' : ∀ y ∈ j '' C, j' y ∈ C ∧ j (j' y) = y := fun y hy =>
    ⟨invFunOn_mem hy, invFunOn_eq hy⟩
  have hq'c : ContinuousOn q' Q :=
    (continuousOn_invFunOn (isCompact_closedBall 0 1) hq.continuousOn hq.injOn)
  have hj'c : ContinuousOn j' (j '' C) := continuousOn_invFunOn hC hj hji
  -- the prescribed values extended
  let φ₀ : C(D, closedBall (0 : ℂ) 1) :=
    ⟨fun x => ⟨q' (φ x), (hq' _ (hφq x.2)).1⟩,
      Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.1
        (hq'c.comp hφ hφq)) _⟩
  obtain ⟨Ψ, hΨ⟩ := φ₀.exists_restrict_eq hD
  let ρ : X → X := fun x => if x ∈ A then x else q (Ψ x)
  have hΨD : ∀ x ∈ D, q (Ψ x) = φ x := fun x hx => by
    have h1 : Ψ x = φ₀ ⟨x, hx⟩ := congrArg (fun F : C(D, closedBall (0 : ℂ) 1) => F ⟨x, hx⟩) hΨ
    rw [h1]
    exact (hq' _ (hφq hx)).2
  have hAB : ∀ x ∈ A ∩ B, q (Ψ x) = x := fun x hx => by rw [hΨD x (hAD hx)]; exact hφA hx
  have hρB : ∀ x ∈ B, ρ x = q (Ψ x) := fun x hx => by
    by_cases h : x ∈ A
    · simp only [ρ, if_pos h, hAB x ⟨h, hx⟩]
    · exact if_neg h
  have hqc : ContinuousOn (fun x => q (Ψ x)) univ :=
    hq.continuousOn.comp (continuous_subtype_val.comp Ψ.continuous).continuousOn fun x _ => (Ψ x).2
  have hcB : ContinuousOn ρ B := (hqc.mono (subset_univ _)).congr hρB
  have hcA : ContinuousOn ρ A := continuousOn_id.congr fun x hx => if_pos hx
  have hBQ : MapsTo ρ B Q := fun x hx => by rw [hρB x hx]; exact mem_image_of_mem q (Ψ x).2
  refine ⟨ρ, ⟨hcA.union_of_isClosed hcB hA hB, ?_, fun x hx => if_pos hx, ?_⟩,
    fun x hx => ?_, hBQ⟩
  · rintro x (hx | hx)
    · simp only [ρ, if_pos hx]
      exact Or.inl hx
    · exact Or.inr (hBQ hx)
  · have hρC : MapsTo ρ B (j '' C) := fun x hx => hBC (hqB (hBQ hx))
    let H : X × ℝ → X := fun p =>
      if p.1 ∈ A then p.1 else j ((1 - p.2) • j' p.1 + p.2 • j' (ρ p.1))
    have hseg : MapsTo (fun p : X × ℝ => (1 - p.2) • j' p.1 + p.2 • j' (ρ p.1))
        (B ×ˢ Icc 0 1) C := fun p hp => hCc (hj' _ (hBC hp.1)).1 (hj' _ (hρC hp.1)).1
      (by linarith [hp.2.2]) hp.2.1 (by ring)
    have hHB : ∀ p ∈ B ×ˢ Icc (0 : ℝ) 1,
        H p = j ((1 - p.2) • j' p.1 + p.2 • j' (ρ p.1)) := fun p hp => by
      by_cases h : p.1 ∈ A
      · simp only [H, if_pos h, show ρ p.1 = p.1 from if_pos h, ← add_smul, sub_add_cancel,
          one_smul, (hj' _ (hBC hp.1)).2]
      · exact if_neg h
    have c₁ : ContinuousOn H (A ×ˢ Icc 0 1) :=
      continuous_fst.continuousOn.congr fun p hp => if_pos hp.1
    have c₂ : ContinuousOn H (B ×ˢ Icc 0 1) := by
      refine (hj.comp ?_ hseg).congr hHB
      exact ((continuousOn_const.sub continuous_snd.continuousOn).smul
        (hj'c.comp continuous_fst.continuousOn fun p hp => hBC hp.1)).add
          (continuous_snd.continuousOn.smul
            (hj'c.comp (hcB.comp continuous_fst.continuousOn fun p hp => hp.1)
              fun p hp => hρC hp.1))
    refine ⟨H, ?_, ?_, ?_, ?_⟩
    · rw [union_prod]
      exact c₁.union_of_isClosed c₂ (hA.prod isClosed_Icc) (hB.prod isClosed_Icc)
    · rintro p ⟨hp, hpI⟩
      by_cases h : p.1 ∈ A
      · simp only [H, if_pos h]
        exact hAO h
      · have hpB : p.1 ∈ B := hp.resolve_left h
        rw [hHB p ⟨hpB, hpI⟩]
        exact hjO (hseg ⟨hpB, hpI⟩)
    · rintro x (hx | hx)
      · exact if_pos hx
      · rw [hHB (x, 0) ⟨hx, left_mem_Icc.2 zero_le_one⟩]
        simp [(hj' _ (hBC hx)).2]
    · rintro x (hx | hx)
      · simp only [H, ρ, if_pos hx]
      · rw [hHB (x, 1) ⟨hx, right_mem_Icc.2 zero_le_one⟩]
        simp [(hj' _ (hρC hx)).2]
  · exact (hρB x hx.2).trans (hΨD x hx.1)

/-- Of two discs with one rim the second can be parametrised so that it agrees with the first on
the rim. -/
theorem IsDiscMap.exists_eqOn_sphere [T2Space X] {f f' : ℂ → X} (hf : IsDiscMap f)
    (hf' : IsDiscMap f') (hrim : f' '' sphere 0 1 = f '' sphere 0 1) :
    ∃ G : ℂ → X, IsDiscMap G ∧ G '' closedBall 0 1 = f' '' closedBall 0 1 ∧
      (sphere 0 1).EqOn G f := by
  classical
  set r := fun u => invFunOn f' (sphere (0 : ℂ) 1) (f u)
  have hr : ∀ u ∈ sphere (0 : ℂ) 1, r u ∈ sphere (0 : ℂ) 1 ∧ f' (r u) = f u := fun u hu =>
    have hm : f u ∈ f' '' sphere 0 1 := hrim.symm ▸ mem_image_of_mem f hu
    ⟨invFunOn_mem hm, invFunOn_eq hm⟩
  have hrc : ContinuousOn r (sphere 0 1) :=
    (continuousOn_invFunOn (isCompact_sphere 0 1) (hf'.continuousOn.mono sphere_subset_closedBall)
      (hf'.injOn.mono sphere_subset_closedBall)).comp
        (hf.continuousOn.mono sphere_subset_closedBall)
      fun u hu => hrim.symm ▸ mem_image_of_mem f hu
  have hrj : InjOn r (sphere 0 1) := fun u hu v hv e =>
    hf.injOn (sphere_subset_closedBall hu) (sphere_subset_closedBall hv)
      (((hr u hu).2.symm.trans (congrArg f' e)).trans (hr v hv).2)
  have hrs : r '' sphere 0 1 = sphere 0 1 := by
    refine Subset.antisymm (image_subset_iff.2 fun u hu => (hr u hu).1) fun w hw => ?_
    obtain ⟨u, hu, e⟩ := hrim.subset (mem_image_of_mem f' hw)
    exact ⟨u, hu, hf'.injOn (sphere_subset_closedBall (hr u hu).1) (sphere_subset_closedBall hw)
      ((hr u hu).2.trans e)⟩
  -- the cone on the change of the rim
  let c : ℂ → ℂ := fun z => ‖z‖ • r (‖z‖⁻¹ • z)
  have hdir : ∀ z : ℂ, z ≠ 0 → ‖z‖⁻¹ • z ∈ sphere (0 : ℂ) 1 := fun z hz => by
    simp [hz]
  have hnorm : ∀ z, ‖c z‖ = ‖z‖ := fun z => by
    rcases eq_or_ne z 0 with rfl | hz
    · simp [c]
    · rw [norm_smul, norm_norm, mem_sphere_zero_iff_norm.1 (hr _ (hdir z hz)).1, mul_one]
  have hcc : Continuous c := continuous_iff_continuousAt.2 fun z => by
    rcases eq_or_ne z 0 with rfl | hz
    · rw [ContinuousAt, show c 0 = 0 by simp [c], tendsto_zero_iff_norm_tendsto_zero]
      simpa only [hnorm, norm_zero] using (continuous_norm (E := ℂ)).tendsto 0
    · have h1 : ContinuousOn (fun w : ℂ => ‖w‖⁻¹ • w) {0}ᶜ :=
        (continuousOn_id.norm.inv₀ fun w hw => norm_ne_zero_iff.2 hw).smul continuousOn_id
      exact ((continuous_norm.continuousOn.smul (hrc.comp h1 fun w hw => hdir w hw)).continuousAt
        (isOpen_compl_singleton.mem_nhds hz))
  have hcj : Injective c := fun z w e => by
    have hn : ‖z‖ = ‖w‖ := by rw [← hnorm z, e, hnorm]
    rcases eq_or_ne z 0 with rfl | hz
    · exact (norm_eq_zero.1 (hn.symm.trans norm_zero)).symm
    have hw : w ≠ 0 := fun h => hz (norm_eq_zero.1 (by simpa [h] using hn))
    simp only [c, hn] at e
    have h2 := hrj (hn ▸ hdir z hz) (hdir w hw)
      (smul_right_injective ℂ (norm_ne_zero_iff.2 hw) e)
    exact smul_right_injective ℂ (inv_ne_zero (norm_ne_zero_iff.2 hw)) h2
  have hcB : c '' closedBall 0 1 = closedBall 0 1 := by
    refine Subset.antisymm (image_subset_iff.2 fun z hz => ?_) fun w hw => ?_
    · simpa [hnorm] using hz
    rcases eq_or_ne w 0 with rfl | hw0
    · exact ⟨0, by simp, by simp [c]⟩
    obtain ⟨u, hu, e⟩ := hrs.symm.subset (hdir w hw0)
    have hu1 := mem_sphere_zero_iff_norm.1 hu
    refine ⟨‖w‖ • u, by simpa [norm_smul, hu1] using hw, ?_⟩
    have hwu : ‖‖w‖ • u‖ = ‖w‖ := by simp [hu1]
    simp only [c, hwu, inv_smul_smul₀ (norm_ne_zero_iff.2 hw0), e,
      smul_inv_smul₀ (norm_ne_zero_iff.2 hw0)]
  have hcm : MapsTo c (closedBall 0 1) (closedBall 0 1) := fun z hz => hcB ▸ mem_image_of_mem c hz
  refine ⟨f' ∘ c, ⟨hf'.continuousOn.comp hcc.continuousOn hcm,
    hf'.injOn.comp hcj.injOn hcm⟩, by rw [image_comp, hcB], fun u hu => ?_⟩
  simp [c, mem_sphere_zero_iff_norm.1 hu, (hr u hu).2]

/-- Off a closed set that meets one disc only in its rim, that disc is carried onto another with
the same rim by a map fixing the closed set. -/
theorem IsDiscMap.exists_transfer [T2Space X] {f f' : ℂ → X} (hf : IsDiscMap f)
    (hf' : IsDiscMap f') (hrim : f' '' sphere 0 1 = f '' sphere 0 1) {P : Set X} (hP : IsClosed P)
    (hPf : P ∩ f '' closedBall 0 1 ⊆ f '' sphere 0 1) :
    ∃ φ : X → X, ContinuousOn φ (P ∪ f '' closedBall 0 1) ∧ P.EqOn φ id ∧
      BijOn φ (f '' closedBall 0 1) (f' '' closedBall 0 1) := by
  classical
  obtain ⟨G, hG, hGi, hGs⟩ := hf.exists_eqOn_sphere hf' hrim
  set i := invFunOn f (closedBall (0 : ℂ) 1)
  have hi : ∀ z ∈ closedBall (0 : ℂ) 1, i (f z) = z := fun z hz =>
    hf.injOn.leftInvOn_invFunOn hz
  let φ : X → X := fun x => if x ∈ P then x else G (i x)
  have hφf : ∀ z ∈ closedBall (0 : ℂ) 1, φ (f z) = G z := fun z hz => by
    by_cases h : f z ∈ P
    · obtain ⟨w, hw, hwz⟩ := hPf ⟨h, mem_image_of_mem f hz⟩
      obtain rfl := hf.injOn (sphere_subset_closedBall hw) hz hwz
      simp only [φ, if_pos h, hGs hw]
    · simp only [φ, if_neg h, hi z hz]
  refine ⟨φ, (continuousOn_id.congr fun x hx => if_pos hx).union_of_isClosed ?_ hP
    ((isCompact_closedBall 0 1).image_of_continuousOn hf.continuousOn).isClosed,
    fun x hx => if_pos hx, ?_, ?_, ?_⟩
  · refine (hG.continuousOn.comp
      (continuousOn_invFunOn (isCompact_closedBall 0 1) hf.continuousOn hf.injOn)
      fun x hx => invFunOn_mem hx).congr ?_
    rintro _ ⟨z, hz, rfl⟩
    show φ (f z) = _
    rw [hφf z hz, comp_apply]
    exact congrArg G (hi z hz).symm
  · rintro _ ⟨z, hz, rfl⟩
    exact hφf z hz ▸ hGi ▸ mem_image_of_mem G hz
  · rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ h
    rw [hφf z hz, hφf w hw] at h
    exact congrArg f (hG.injOn hz hw h)
  · rw [← hGi]
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨f z, mem_image_of_mem f hz, hφf z hz⟩

/-- A map to the circle has a lift on a convex cell. -/
theorem exists_circleLift_of_cell [T2Space X] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {j : V → X} {C : Set V} (hC : IsCompact C) (hCc : Convex ℝ C) (hne : C.Nonempty)
    (hj : ContinuousOn j C) (hji : InjOn j C) {g : X → Circle} (hg : ContinuousOn g (j '' C)) :
    ∃ θ : X → ℝ, ContinuousOn θ (j '' C) ∧ ∀ x ∈ j '' C, Circle.exp (θ x) = g x := by
  classical
  have := hCc.contractibleSpace hne
  have := hCc.locallyPathConnectedSpace
  obtain ⟨L, hL, hLg⟩ := exists_circleExp_lift
    (hg.comp_continuous (hj.comp_continuous continuous_subtype_val fun v : C => v.2)
      fun v => mem_image_of_mem j v.2) ⟨_, hne.choose_spec⟩
  set i := invFunOn j C
  let θ : X → ℝ := fun x =>
    if h : x ∈ j '' C then 2 * Real.pi * L ⟨i x, invFunOn_mem h⟩ else 0
  refine ⟨θ, continuousOn_iff_continuous_domRestrict.2 ?_, fun x hx => ?_⟩
  · refine (((continuous_const (y := 2 * Real.pi)).mul (hL.comp
      (((continuousOn_invFunOn hC hj hji).comp_continuous
      continuous_subtype_val fun x => x.2).subtype_mk fun x => invFunOn_mem x.2))).congr
        fun x => ?_)
    exact (dif_pos x.2 : θ x = _).symm
  · simp only [θ, dif_pos hx, hLg]
    exact congrArg g (invFunOn_eq hx)

/-- Lifts on two closed sets with preconnected intersection give one on the union. -/
theorem exists_circleLift_union {g : X → Circle} {P Q : Set X} (hP : IsClosed P) (hQ : IsClosed Q)
    (hPQ : IsPreconnected (P ∩ Q))
    (h₁ : ∃ θ : X → ℝ, ContinuousOn θ P ∧ ∀ x ∈ P, Circle.exp (θ x) = g x)
    (h₂ : ∃ θ : X → ℝ, ContinuousOn θ Q ∧ ∀ x ∈ Q, Circle.exp (θ x) = g x) :
    ∃ θ : X → ℝ, ContinuousOn θ (P ∪ Q) ∧ ∀ x ∈ P ∪ Q, Circle.exp (θ x) = g x := by
  classical
  obtain ⟨a, ha, hag⟩ := h₁
  obtain ⟨b, hb, hbg⟩ := h₂
  obtain ⟨c, hc, hcg, hca⟩ := exists_circleLift_eqOn (g := g) inter_subset_right hPQ hb hbg
    (ha.mono inter_subset_left) fun x hx => hag x hx.1
  let θ : X → ℝ := fun x => if x ∈ P then a x else c x
  have eP : P.EqOn θ a := fun x hx => if_pos hx
  have eQ : Q.EqOn θ c := fun x hx => by
    by_cases h : x ∈ P
    · simp only [θ, if_pos h, hca ⟨h, hx⟩]
    · exact if_neg h
  refine ⟨θ, (ha.congr eP).union_of_isClosed (hc.congr eQ) hP hQ, ?_⟩
  rintro x (hx | hx)
  · rw [eP hx, hag x hx]
  · rw [eQ hx, hcg x hx]

end Canon
