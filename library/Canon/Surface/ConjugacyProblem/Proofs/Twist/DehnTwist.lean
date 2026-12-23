/-
Twists along the curves of a multicurve, with their tracks off the curves.
-/
import Canon.Lemmas.FundamentalGroup.HomeomorphAut
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnTwist.MappingClass
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Height
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Parallels
import Canon.Other.Proofs.Lemmas.Topology.DisjointNeighbourhoods
import Canon.Surface.ConjugacyProblem.Proofs.Filled.Fields

/-!
# Twists along a multicurve

The twists along disjoint bands make one diffeomorphism.  Off the cores it is joined to the
identity by moving the step to the jump at the core, so it fixes every class which can miss the
cores.

## Main results

* `NormalSurfaces.Conjugacy.exists_twist_diffeomorph`: the diffeomorphism.
* `NormalSurfaces.Conjugacy.exists_twistTrack`: its track off the cores.
* `NormalSurfaces.Conjugacy.MarkedSurface.exists_mulAut_of_homeomorph`: the automorphism of a
  homeomorphism.
* `NormalSurfaces.Conjugacy.MarkedSurface.exists_bands_of_isMulti`: disjoint bands about a
  multicurve.
-/

noncomputable section

open Set Function Topology Filter Canon
open scoped Manifold ContDiff unitInterval
open Canon.CharacterVariety.CharacterRigidity (SurfaceGroup)

namespace NormalSurfaces.Conjugacy

/-- The amount of a twist moved towards the jump at the core. -/
def twistAmount (u s : ℝ) : ℝ :=
  (1 - u) * Band.step s + u * if 0 < s then 1 else 0

/-- The amount is continuous off the core. -/
theorem continuousAt_twistAmount {u s : ℝ} (hs : s ≠ 0) :
    ContinuousAt (fun q : ℝ × ℝ => twistAmount q.1 q.2) (u, s) := by
  have hev : (fun q : ℝ × ℝ => twistAmount q.1 q.2) =ᶠ[𝓝 (u, s)]
      fun q => (1 - q.1) * Band.step q.2 + q.1 * if 0 < s then 1 else 0 := by
    rcases hs.lt_or_gt with h | h
    · filter_upwards [(isOpen_gt' (0 : ℝ)).preimage continuous_snd |>.mem_nhds h] with q hq
      simp [twistAmount, (show q.2 < 0 from hq).not_gt, h.not_gt]
    · filter_upwards [(isOpen_lt' (0 : ℝ)).preimage continuous_snd |>.mem_nhds h] with q hq
      simp [twistAmount, show 0 < q.2 from hq, h]
  refine ContinuousAt.congr ?_ hev.symm
  have := Band.contDiff_step.continuous
  fun_prop

/-- Beyond height one half the amount is a whole number. -/
theorem exists_int_twistAmount {s : ℝ} (hs : s ∉ Icc (-(1 / 2) : ℝ) (1 / 2)) :
    ∃ m : ℤ, ∀ u, twistAmount u s = m := by
  rcases lt_or_ge s (-(1 / 2)) with h | h
  · refine ⟨0, fun u => ?_⟩
    rw [twistAmount, Band.step, Real.smoothTransition.zero_of_nonpos (by linarith),
      if_neg (by linarith : ¬ 0 < s)]
    simp
  · have : 1 / 2 < s := not_le.1 fun hs' => hs ⟨h, hs'⟩
    refine ⟨1, fun u => ?_⟩
    rw [twistAmount, Band.step, Real.smoothTransition.one_of_one_le (by linarith),
      if_pos (by linarith : 0 < s)]
    simp

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {ι : Type*} [Finite ι] {e : ι → ℝ × ℝ → F}

/-- **The twists along disjoint bands** make one diffeomorphism. -/
theorem exists_twist_diffeomorph (he : ∀ i, IsAnnularBand (𝓡 2) (e i))
    (hdis : Pairwise fun i j => Disjoint (range (e i)) (range (e j))) (n : ι → ℤ) :
    ∃ Φ : F ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ F, (∀ i q, Φ (e i q) = e i (Band.shear (n i) q)) ∧
      ∀ x, (∀ i, x ∉ range (e i)) → Φ x = x := by
  classical
  cases nonempty_fintype ι
  suffices key : ∀ S : Finset ι, ∃ Φ : F ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ F,
      (∀ i ∈ S, ∀ q, Φ (e i q) = e i (Band.shear (n i) q)) ∧
      ∀ x, (∀ i ∈ S, x ∉ range (e i)) → Φ x = x by
    obtain ⟨Φ, h₁, h₂⟩ := key Finset.univ
    exact ⟨Φ, fun i => h₁ i (Finset.mem_univ i), fun x hx => h₂ x fun i _ => hx i⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨Diffeomorph.refl _ _ _, by simp, fun x _ => rfl⟩
  | insert a S ha ih =>
    obtain ⟨Φ, h₁, h₂⟩ := ih
    let T : F ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ F :=
      { toEquiv := (Band.twistHomeomorph (he a) (n a)).toEquiv
        contMDiff_toFun := Band.contMDiff_twist (he a) (n a)
        contMDiff_invFun := Band.contMDiff_twist (he a) (-n a) }
    have hT : ∀ x, T x = Band.twist (e a) (n a) x := fun _ => rfl
    refine ⟨Φ.trans T, fun i hi q => ?_, fun x hx => ?_⟩
    · show T (Φ (e i q)) = _
      rcases Finset.mem_insert.1 hi with rfl | hi
      · rw [h₂ _ fun j hj hmem => disjoint_left.1 (hdis (ne_of_mem_of_not_mem hj ha).symm)
          (mem_range_self q) hmem, hT, Band.twist_apply (he i)]
      · rw [h₁ i hi q, hT, Band.twist_of_notMem]
        exact fun h => disjoint_left.1 (hdis (ne_of_mem_of_not_mem hi ha))
          (mem_range_self (Band.shear (n i) q)) h
    · show T (Φ x) = x
      rw [h₂ x fun j hj => hx j (Finset.mem_insert_of_mem hj), hT,
        Band.twist_of_notMem (hx a (Finset.mem_insert_self a S))]

/-- **The track of the twists off the cores.** -/
theorem exists_twistTrack (he : ∀ i, IsAnnularBand (𝓡 2) (e i))
    (hdis : Pairwise fun i j => Disjoint (range (e i)) (range (e j))) (n : ι → ℤ) {Φ : F → F}
    (hband : ∀ i q, Φ (e i q) = e i (Band.shear (n i) q))
    (hout : ∀ x, (∀ i, x ∉ range (e i)) → Φ x = x) :
    ∃ H : ℝ × F → F, ContinuousOn H (univ ×ˢ {x | ∀ i t, e i (t, 0) ≠ x}) ∧
      (∀ x, H (0, x) = Φ x) ∧ (∀ x, (∀ i t, e i (t, 0) ≠ x) → H (1, x) = x) ∧
      (∀ u i q, H (u, e i q) = e i (q.1 + n i * twistAmount u q.2, q.2)) ∧
      ∀ u x, (∀ i t, e i (t, 0) ≠ x) → ∀ i t, e i (t, 0) ≠ H (u, x) := by
  classical
  cases nonempty_fintype ι
  set A : ι × ℝ × ℝ → F := fun p => e p.1 p.2
  let H : ℝ × F → F := fun w => extend A
    (fun p => e p.1 (p.2.1 + n p.1 * twistAmount w.1 p.2.2, p.2.2)) id w.2
  have hH : ∀ u i q, H (u, e i q) = e i (q.1 + n i * twistAmount u q.2, q.2) := fun u i q => by
    refine FactorsThrough.extend_apply (f := A) ?_ id (i, q)
    rintro ⟨j, a⟩ ⟨k, b⟩ h
    obtain rfl : j = k := by
      by_contra hjk
      exact disjoint_left.1 (hdis hjk) (mem_range_self a) ⟨b, h.symm⟩
    obtain ⟨h₂, m, h₁⟩ := (he j).injective_mod a b h
    show e j (a.1 + n j * twistAmount u a.2, a.2) = e j (b.1 + n j * twistAmount u b.2, b.2)
    rw [h₁, ← h₂, add_right_comm, (he j).apply_add_int]
  have hout' : ∀ u x, (∀ i, x ∉ range (e i)) → H (u, x) = x := fun u x hx =>
    extend_apply' _ _ _ fun ⟨p, hp⟩ => hx p.1 ⟨p.2, hp⟩
  have hzero : ∀ {i : ι} {q : ℝ × ℝ}, (∀ j t, e j (t, 0) ≠ e i q) → q.2 ≠ 0 := fun {i q} h e0 =>
    h i q.1 (congrArg (e i) (Prod.ext rfl e0.symm))
  refine ⟨H, ?_, fun x => ?_, fun x hx => ?_, hH, fun u x hx i t h => ?_⟩
  · rintro ⟨u, x⟩ ⟨-, hx⟩
    refine ContinuousAt.continuousWithinAt ?_
    by_cases hr : ∃ i, x ∈ e i '' (univ ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2))
    · obtain ⟨i, q, -, rfl⟩ := hr
      have hloc : IsLocalHomeomorph (e i) := (he i).isLocalDiffeomorph.isLocalHomeomorph
      have hmap : Filter.map (Prod.map (id : ℝ → ℝ) (e i)) (𝓝 (u, q)) = 𝓝 (u, e i q) := by
        rw [(nhds_prod_eq : 𝓝 (u, e i q) = 𝓝 u ×ˢ 𝓝 (e i q)), ← hloc.map_nhds_eq q,
          (nhds_prod_eq : 𝓝 (u, q) = 𝓝 u ×ˢ 𝓝 q)]
        exact (Filter.prod_map_map_eq' id (e i) (𝓝 u) (𝓝 q)).symm.trans (by rw [Filter.map_id])
      show Tendsto H (𝓝 (u, e i q)) (𝓝 (H (u, e i q)))
      rw [← hmap, tendsto_map'_iff]
      have hca : ContinuousAt (fun w : ℝ × ℝ × ℝ => twistAmount w.1 w.2.2) (u, q) :=
        ContinuousAt.comp (g := fun p : ℝ × ℝ => twistAmount p.1 p.2)
          (f := fun w : ℝ × ℝ × ℝ => (w.1, w.2.2)) (x := (u, q))
          (continuousAt_twistAmount (hzero hx)) (by fun_prop)
      have hc : ContinuousAt
          (fun w : ℝ × ℝ × ℝ => e i (w.2.1 + n i * twistAmount w.1 w.2.2, w.2.2)) (u, q) :=
        ((he i).contMDiff.continuous.continuousAt).comp
          (ContinuousAt.prodMk ((continuous_fst.comp continuous_snd).continuousAt.add
            (continuousAt_const.mul hca)) (continuous_snd.comp continuous_snd).continuousAt)
      rw [hH]
      exact Tendsto.congr (fun w => (hH w.1 i w.2).symm) hc
    · push Not at hr
      have hcl : IsClosed (⋃ i, e i '' (univ ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2))) :=
        isClosed_iUnion_of_finite fun i => Band.isClosed_image_strip (he i)
      refine continuousAt_snd.congr ?_
      have hxu : (u, x) ∈ Prod.snd ⁻¹' (⋃ i, e i '' (univ ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)))ᶜ :=
        fun h => let ⟨i, hi⟩ := mem_iUnion.1 h; hr i hi
      filter_upwards [(hcl.isOpen_compl.preimage continuous_snd).mem_nhds hxu] with w hw
      obtain ⟨v, y⟩ := w
      show y = H (v, y)
      by_cases hy : ∃ i, y ∈ range (e i)
      · obtain ⟨i, q, rfl⟩ := hy
        obtain ⟨m, hm⟩ := exists_int_twistAmount
          (fun hs => hw (mem_iUnion.2 ⟨i, q, ⟨trivial, hs⟩, rfl⟩) : q.2 ∉ Icc _ _)
        rw [hH, hm, ← Int.cast_mul, (he i).apply_add_int]
      · rw [hout' v y fun i hi => hy ⟨i, hi⟩]
  · by_cases hy : ∃ i, x ∈ range (e i)
    · obtain ⟨i, q, rfl⟩ := hy
      rw [hH, hband, Band.shear, twistAmount]
      simp
    · rw [hout' 0 x fun i hi => hy ⟨i, hi⟩, hout x fun i hi => hy ⟨i, hi⟩]
  · by_cases hy : ∃ i, x ∈ range (e i)
    · obtain ⟨i, q, rfl⟩ := hy
      rw [hH, twistAmount]
      by_cases hq : 0 < q.2
      · simp [hq, (he i).apply_add_int]
      · simp [hq]
    · exact hout' 1 x fun i hi => hy ⟨i, hi⟩
  · by_cases hy : ∃ j, x ∈ range (e j)
    · obtain ⟨j, q, rfl⟩ := hy
      rw [hH] at h
      obtain rfl : i = j := by
        by_contra hij
        exact disjoint_left.1 (hdis hij) (mem_range_self (t, 0)) (h ▸ mem_range_self _)
      exact hzero hx ((he i).injective_mod _ _ h).1.symm
    · exact hy ⟨i, (t, 0), h.trans (hout' u x fun j hj => hy ⟨j, hj⟩)⟩

namespace MarkedSurface

variable {G : ℕ} (M : MarkedSurface G)

/-- **The automorphism of a homeomorphism**: a loop represents an element exactly as its image
represents the image of the element. -/
theorem exists_mulAut_of_homeomorph (f : M.carrier ≃ₜ M.carrier) :
    ∃ φ : MulAut (SurfaceGroup G), ∀ (γ : ℝ → M.carrier) x,
      LoopRepresents γ (M.elt x) → LoopRepresents (fun t => f (γ t)) (M.elt (φ x)) := by
  set δ := PathConnectedSpace.somePath (f M.base) M.base
  refine ⟨(M.marking.trans (f.mulAutFundamentalGroup δ)).trans M.marking.symm,
    fun γ x ⟨ℓ, r, hℓ, hg⟩ => ?_⟩
  refine ⟨ℓ.map f.continuous, δ.symm.trans (r.map f.continuous), fun t => congrArg f (hℓ t), ?_⟩
  have hx : M.marking x = FundamentalGroup.Concat.mk ((r.trans ℓ).trans r.symm) :=
    MulOpposite.unop_injective hg
  simp only [MarkedSurface.elt, MulEquiv.trans_apply, MulEquiv.apply_symm_apply, hx,
    Homeomorph.mulAutFundamentalGroup_concatMk]
  rw [FundamentalGroup.Concat.mk, MulOpposite.unop_op]
  refine congrArg FundamentalGroup.fromPath ?_
  simp only [Path.map_trans, Path.map_symm, Path.trans_symm, Path.symm_symm,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc]

/-- **Disjoint bands about a multicurve.** -/
theorem exists_bands_of_isMulti {F₀ C : Finset M.Curve} (hC : (M.curveData F₀).IsMulti C) :
    ∃ (e : C → ℝ × ℝ → M.carrier) (he : ∀ i, IsAnnularBand (𝓡 2) (e i)),
      (Pairwise fun i j => Disjoint (range (e i)) (range (e j))) ∧
      ∀ i, M.Carries ((he i).parallel 0) i.1.1 := by
  obtain ⟨o⟩ := M.nonempty_orientation
  obtain ⟨γ, hγ, hcar⟩ := M.exists_minimalFamily_carries (fun i : C => i.1)
  have hd : Pairwise fun i j => Disjoint (γ i).range (γ j).range := fun i j hij => by
    have h0 : M.inter i.1 j.1 = 0 := hC _ i.2 _ j.2
    rw [inter_eq_ncard (hcar i) (hcar j) (hγ.transverse hij) (hγ.minimal hij),
      ncard_eq_zero (finite_inter_range o (hγ.transverse hij))] at h0
    exact disjoint_iff_inter_eq_empty.2 h0
  obtain ⟨O, hO, hOd⟩ := exists_pairwise_disjoint_open (fun i => (γ i).isCompact_range) hd
  choose e he hcore heO using fun i => exists_annularBand_subset o (hO i).1 (hO i).2
  exact ⟨e, he, fun i j hij => (hOd hij).mono (heO i) (heO j), fun i => (hcore i).symm ▸ hcar i⟩

end MarkedSurface

end NormalSurfaces.Conjugacy

end
