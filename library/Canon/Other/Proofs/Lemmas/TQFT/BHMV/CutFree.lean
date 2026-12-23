import Canon.Other.Proofs.Lemmas.TQFT.BHMV.LoopStacks
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PlanarRegion
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SpaceSpan

/-!
# Links that avoid all cuts are multiples of the empty link

The planar region slit along the cuts through its holes has no bounded holes, so its skein algebra
consists of the scalars. A link of the standard handlebodies that misses all the cuts is therefore
a multiple of the empty link in the state space.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.BHMVPlanar

open Skein (thickeningOrientation)
open Skein.Torus (planeManifoldOrientation)

/-- The planar region of genus `g` slit along the cuts above the centres of its holes. -/
def slitRegion (g : ℕ) : TopologicalSpace.Opens (ℝ × ℝ) :=
  ⟨(planarRegion g : Set (ℝ × ℝ)) ∩ ⋂ i : Fin g, {q | q.1 = 3 * ((i : ℝ) + 1) ∧ 1 ≤ q.2}ᶜ,
    (planarRegion g).isOpen.inter (isOpen_iInter_of_finite fun _ =>
      ((isClosed_eq continuous_fst continuous_const).inter
        (isClosed_le continuous_const continuous_snd)).isOpen_compl)⟩

lemma mem_slitRegion {g : ℕ} {q : ℝ × ℝ} : q ∈ slitRegion g ↔
    q ∈ planarRegion g ∧ ∀ i : Fin g, q.1 = 3 * ((i : ℝ) + 1) → q.2 < 1 := by
  show q ∈ (planarRegion g : Set (ℝ × ℝ)) ∩ _ ↔ _
  simp

lemma slitRegion_le (g : ℕ) : slitRegion g ≤ planarRegion g := fun _ h => h.1

/-- The upward ray from the centre of a hole misses the slit region. -/
lemma disjoint_ray_slitRegion {g : ℕ} (i : Fin g) :
    Disjoint ({3 * ((i : ℝ) + 1)} ×ˢ Ici (0 : ℝ)) (slitRegion g : Set (ℝ × ℝ)) := by
  rw [disjoint_left]
  rintro ⟨a, b⟩ ⟨ha, hb⟩ h
  obtain rfl : a = _ := ha
  have hb : (0 : ℝ) ≤ b := hb
  obtain ⟨h1, h2⟩ := mem_slitRegion.1 h
  have h3 : 1 < b ^ 2 := by simpa using (mem_planarRegion.1 h1).2 i
  nlinarith [h2 i rfl]

/-- Every point outside the slit region lies on an unbounded connected set outside it. -/
lemma exists_unbounded_slitRegion {g : ℕ} {p : ℝ × ℝ} (hp : p ∉ slitRegion g) :
    ∃ S : Set (ℝ × ℝ), IsPreconnected S ∧ p ∈ S ∧ ¬ Bornology.IsBounded S ∧
      Disjoint S (slitRegion g : Set (ℝ × ℝ)) := by
  by_cases hout : (3 * (g : ℝ) + 2) ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2
  · refine ⟨(fun t : ℝ => t • p) '' Ici 1,
      isPreconnected_Ici.image _ (by fun_prop), ⟨1, self_mem_Ici, one_smul _ _⟩, ?_, ?_⟩
    · rintro hb
      obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hb
      have hp0 : 0 < ‖p‖ := norm_pos_iff.2 fun h => by
        simp [h] at hout
        nlinarith [(show (0 : ℝ) ≤ g from g.cast_nonneg)]
      have ht : 1 ≤ max 1 ((C + 1) / ‖p‖) := le_max_left _ _
      have h := hC _ ⟨_, ht, rfl⟩
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans_le ht)] at h
      have := mul_le_mul_of_nonneg_right (le_max_right 1 ((C + 1) / ‖p‖)) hp0.le
      rw [div_mul_cancel₀ _ hp0.ne'] at this
      linarith
    · rw [disjoint_left]
      rintro _ ⟨t, ht, rfl⟩ h
      have h1 := (mem_planarRegion.1 (slitRegion_le g h)).1
      have ht : (1 : ℝ) ≤ t := ht
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_pow, ← mul_add] at h1
      nlinarith [mul_le_mul_of_nonneg_right (one_le_pow₀ ht (n := 2))
        (show 0 ≤ p.1 ^ 2 + p.2 ^ 2 by positivity)]
  have ray : ∀ i : Fin g, IsPreconnected ({3 * ((i : ℝ) + 1)} ×ˢ Ici (0 : ℝ)) ∧
      ¬ Bornology.IsBounded ({3 * ((i : ℝ) + 1)} ×ˢ Ici (0 : ℝ)) := fun i => by
    refine ⟨isPreconnected_singleton.prod isPreconnected_Ici, fun hb => ?_⟩
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hb
    have hm : (0 : ℝ) ≤ max C 0 + 1 := by positivity
    have h := (norm_snd_le _).trans (hC (3 * ((i : ℝ) + 1), max C 0 + 1) ⟨rfl, hm⟩)
    rw [Real.norm_eq_abs, abs_of_nonneg hm] at h
    linarith [le_max_left C 0]
  by_cases hhole : ∃ i : Fin g, (p.1 - 3 * ((i : ℝ) + 1)) ^ 2 + p.2 ^ 2 ≤ 1
  · obtain ⟨i, hi⟩ := hhole
    let c : ℝ := 3 * ((i : ℝ) + 1)
    let σ : ℝ → ℝ × ℝ := fun t => (c + t * (p.1 - c), t * p.2)
    refine ⟨σ '' Icc 0 1 ∪ {c} ×ˢ Ici (0 : ℝ), ?_, .inl ⟨1, right_mem_Icc.2 zero_le_one, ?_⟩,
      fun hb => (ray i).2 (hb.subset subset_union_right), ?_⟩
    · exact (isPreconnected_Icc.image _ (by fun_prop)).union (c, 0)
        ⟨0, left_mem_Icc.2 zero_le_one, by simp [σ]⟩ ⟨rfl, self_mem_Ici⟩ (ray i).1
    · simp [σ]
    · refine disjoint_union_left.2 ⟨?_, disjoint_ray_slitRegion i⟩
      rw [disjoint_left]
      rintro _ ⟨t, ht, rfl⟩ h
      have h1 := (mem_planarRegion.1 (slitRegion_le g h)).2 i
      simp only [σ, c, add_sub_cancel_left, mul_pow, ← mul_add] at h1
      nlinarith [pow_le_one₀ ht.1 ht.2 (n := 2), mul_le_mul (pow_le_one₀ ht.1 ht.2 (n := 2)) hi
        (by positivity) zero_le_one]
  push Not at hout hhole
  obtain ⟨i, h1, h2⟩ : ∃ i : Fin g, p.1 = 3 * ((i : ℝ) + 1) ∧ 1 ≤ p.2 := by
    by_contra! h
    exact hp (mem_slitRegion.2 ⟨mem_planarRegion.2 ⟨hout, hhole⟩, h⟩)
  exact ⟨_, (ray i).1, ⟨h1, zero_le_one.trans h2⟩, (ray i).2, disjoint_ray_slitRegion i⟩

variable {R : Type*} [CommRing R] {A : Rˣ}

/-- A link of one handlebody that misses its cuts is a multiple of the empty link. -/
lemma exists_vector_eq_smul_empty_singleton (g : ℕ)
    (L : FramedLink (𝓡 3) (standardHandlebodyUnion [g]))
    (h : ∀ j : Fin g, ∀ x ∈ L.image, (x : EuclideanSpace ℝ (Fin 3)) 0 = 3 * ((j : ℝ) + 1) →
      (x : EuclideanSpace ℝ (Fin 3)) 1 ≤ 1) :
    ∃ t : R, bhmvStateSpace.vector R A L =
      t • bhmvStateSpace.vector R A (FramedLink.emptyLink _ _) := by
  let i : slitRegion g → planarRegion g := TopologicalSpace.Opens.inclusion (slitRegion_le g)
  have hv := contMDiff_subtype_val (I := 𝓘(ℝ, ℝ × ℝ)) (U := slitRegion g) (n := ∞)
  have hi : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ i := fun q =>
    (ContMDiffWithinAt.subtypeVal_comp_iff _ i univ q).1 (hv q)
  have hii : Injective i := fun a b e => Subtype.ext (congrArg Subtype.val e :)
  have hio : IsOrientationPreserving (planeManifoldOrientation.restrict (slitRegion g))
      (planeManifoldOrientation.restrict (planarRegion g)) i := fun q =>
    PreservesOrientationAt.of_comp_left (o'' := planeManifoldOrientation) (g := Subtype.val)
      (planeManifoldOrientation.isOrientationPreserving_restrict _ _)
      (planeManifoldOrientation.isOrientationPreserving_restrict _ q)
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      (hi.mdifferentiableAt (by simp))
  let f := thickenedRegionMap g ∘ Prod.map i id
  have ht := contMDiff_thickenedRegionMap g
  have hth := Skein.contMDiff_thicken hi
  have hf : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (𝓡 3) ∞ f := ht.comp hth
  have hfi : Injective f :=
    (leftInverse_thickenedRegionInv g).injective.comp (hii.prodMap injective_id)
  have hfo : IsOrientationPreserving
      (thickeningOrientation (planeManifoldOrientation.restrict (slitRegion g)))
      (standardHandlebodyOrientation [g]) f :=
    (isOrientationPreserving_thickenedRegionMap g).comp
      (Skein.isOrientationPreserving_thicken hi hio) (ht.mdifferentiable (by simp))
      (hth.mdifferentiable (by simp))
  obtain ⟨L', hL'⟩ := FramedLink.exists_map_eq hf hfi (fun q => (hfo q).bijective) L fun x hx => by
    obtain ⟨hp, hz⟩ := mem_union_singleton.1 x.2
    refine ⟨(⟨(x.1 0, x.1 1), mem_slitRegion.2 ⟨hp, fun j e => ?_⟩⟩, ⟨x.1 2, hz⟩),
      rightInverse_thickenedRegionInv g x⟩
    refine lt_of_le_of_ne (h j x hx e) fun e1 => ?_
    have e' : x.1 0 = 3 * ((j : ℝ) + 1) := e
    have e1' : x.1 1 = 1 := e1
    simpa [e', e1'] using (mem_planarRegion.1 hp).2 j
  obtain ⟨r, hr⟩ : ∃ r : R, SkeinAlgebra.mk
      (planeManifoldOrientation.restrict (slitRegion g)) R A L' =
      algebraMap R _ r := by
    rw [← Skein.WritheForm.planeOrientation_eq]
    exact Skein.PlanarCircle.exists_eq_algebraMap_restrict R A
      (fun _ hp => exists_unbounded_slitRegion hp) _
  have hr' : SkeinModule.mk
      (thickeningOrientation (planeManifoldOrientation.restrict (slitRegion g)))
      R A L' = r • SkeinModule.mk _ R A (FramedLink.emptyLink _ _) := by
    rw [Algebra.algebraMap_eq_smul_one, SkeinAlgebra.one_eq_mk] at hr
    exact hr
  refine ⟨r, ?_⟩
  rw [bhmvStateSpace.vector, bhmvStateSpace.vector, ← hL', ← SkeinModule.map_mk (ho := hfo), hr',
    map_smul, SkeinModule.map_mk, Submodule.Quotient.mk_smul]
  refine congrArg (fun v : bhmvStateSpace R A [g] => r • v) (congrArg Submodule.Quotient.mk
    (SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq ?_)))
  rw [FramedLink.support_map]
  simp [FramedLink.support, FramedLink.emptyLink]

/-- A link of the standard handlebodies that misses all cuts is a multiple of the empty link. -/
theorem exists_vector_eq_smul_empty {genera : List ℕ}
    (L : FramedLink (𝓡 3) (standardHandlebodyUnion genera))
    (h : ∀ k j, Disjoint (inSpace L).image (cutPlane (genera := genera) k j)) :
    ∃ t : R, bhmvStateSpace.vector R A L =
      t • bhmvStateSpace.vector R A (FramedLink.emptyLink _ _) := by
  induction genera with
  | nil =>
    have hn : L.numComponents = 0 := Nat.eq_zero_of_not_pos fun hp => by
      obtain ⟨k, -⟩ := mem_standardHandlebodyUnion.1 (L.curve ⟨0, hp⟩ 0).2
      exact k.elim0
    refine ⟨1, ?_⟩
    rw [one_smul]
    exact congrArg Submodule.Quotient.mk (SkeinModule.mk_eq_mk_of_isIsotopic
      (.rel _ _ (.of_band_eq (finCongr hn) (fun _ => false) fun i => Fin.elim0 (finCongr hn i))))
  | cons g l ih =>
    obtain ⟨L₁, L₂, hL, hsupp⟩ := exists_split g l R A L
    have hmem : ∀ {x}, (∃ p ∈ L.support, p.proj = x) →
        (x : EuclideanSpace ℝ (Fin 3)) ∈ (inSpace L).image := fun {x} ⟨p, hp, hpx⟩ => by
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hp
      rw [inSpace, FramedLink.image_map, ← hpx]
      exact mem_image_of_mem _ (L.proj_band_mem_image i t)
    have hfirst : ∀ x ∈ L₁.image, ∃ p ∈ L.support, p.proj = firstIncl g l x := fun x hx => by
      obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hx
      refine ⟨tangentMap (𝓡 3) (𝓡 3) (firstIncl g l) (L₁.band i t), ?_, rfl⟩
      rw [hsupp]
      exact Or.inl (mem_image_of_mem _ (mem_iUnion.2 ⟨i, t, rfl⟩))
    have hrest : ∀ x ∈ L₂.image, ∃ p ∈ L.support, p.proj = restIncl g l x := fun x hx => by
      obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hx
      refine ⟨tangentMap (𝓡 3) (𝓡 3) (restIncl g l) (L₂.band i t), ?_, rfl⟩
      rw [hsupp]
      exact Or.inr (mem_image_of_mem _ (mem_iUnion.2 ⟨i, t, rfl⟩))
    obtain ⟨s, hs⟩ := exists_vector_eq_smul_empty_singleton (R := R) (A := A) g L₁ fun j
        x hx e => by
      refine not_lt.1 fun hlt => disjoint_left.1 (h ⟨0, Nat.succ_pos _⟩ j)
        (hmem (hfirst x hx)) ⟨e, hlt, ?_⟩
      simpa [firstIncl] using (mem_union_singleton.1 x.2).2
    obtain ⟨t, ht⟩ := ih L₂ fun k j => by
      rw [inSpace, FramedLink.image_map, disjoint_left]
      rintro _ ⟨x, hx, rfl⟩ ⟨e0, e1, e2⟩
      refine disjoint_left.1 (h ⟨k + 1, Nat.succ_lt_succ k.2⟩ j)
        (hmem (hrest x hx)) ⟨?_, ?_, ?_⟩
      · simpa [restIncl, raiseTwo, holeX] using e0
      · simpa [restIncl, raiseTwo] using e1
      · have e2' : (x : EuclideanSpace ℝ (Fin 3)) 2 - 2 * ((k : ℕ) : ℝ) ∈ Ioo (0 : ℝ) 1 := e2
        simp only [restIncl, raiseTwo, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply,
          smul_eq_mul, if_true, mul_one, Nat.cast_add, Nat.cast_one]
        convert e2' using 1
        ring
    refine ⟨s * t, ?_⟩
    rw [hL, hs, ht, map_smul, map_smul, LinearMap.smul_apply, smul_smul, mul_comm]
    refine congrArg (fun v : bhmvStateSpace R A (g :: l) => (s * t) • v) ?_
    show Submodule.Quotient.mk (SkeinModule.union₂ R A _ _ _ _ _ _ _
      (SkeinModule.mk _ R A _) (SkeinModule.mk _ R A _)) = Submodule.Quotient.mk _
    rw [SkeinModule.union₂_mk]
    refine congrArg Submodule.Quotient.mk (SkeinModule.mk_eq_mk_of_isIsotopic
      (FramedLink.isIsotopic_of_support_eq ?_))
    rw [FramedLink.support_union, FramedLink.support_map, FramedLink.support_map]
    simp [FramedLink.support, FramedLink.emptyLink]

end Canon.BHMVPlanar

end
