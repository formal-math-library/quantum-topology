import Canon.Other.Proofs.Lemmas.Manifold.Surface.MappingClassFamily
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.BasedArcs
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.HandleClass
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.PointSlide
import Canon.Other.Proofs.Manifold.Surface.MappingClassGroup

/-!
# Twists in the handles followed by the slide of the points

The marked points lie in a band round all the holes. The word of twists in the single handles
fixes them, the slide brings the `i`-th of them back after `i + 1` turns. Their composite is a
diffeomorphism of the marked standard surface, isotopic to the word once the points are forgotten,
and it acts on the based arcs between the points by the word, conjugated by powers of the loop
round all the holes.

## Main definitions

* `Canon.StandardSurface.slidePoints`: the marked points;
* `Canon.StandardSurface.wordSlide`: the composite;
* `Canon.StandardSurface.slideShift`: the loops by which it shifts arcs.

## Main results

* `Canon.StandardSurface.shiftsArcs_wordSlide`: the action on based arcs;
* `Canon.StandardSurface.handleClass_iterateShift`: the classes of the loops of the powers.
-/

noncomputable section

open Set Function
open scoped unitInterval Manifold ContDiff
open Path.Homotopic.Quotient (mk)

namespace Canon.StandardSurface

open HandlebodyProfile

variable {g : ℕ}

open scoped Classical in
/-- The `n` marked points. -/
def slidePoints (hg : 0 < g) (n : ℕ) : Finset (Surface g) :=
  (Finset.range n).image (slidePoint hg n)

/-- The marked points are the first `n` points of the band. -/
@[simp]
theorem mem_slidePoints {hg : 0 < g} {n : ℕ} {p : Surface g} :
    p ∈ slidePoints hg n ↔ ∃ i < n, slidePoint hg n i = p := by
  simp [slidePoints]

/-- There are `n` marked points. -/
theorem card_slidePoints (hg : 0 < g) (n : ℕ) : (slidePoints hg n).card = n := by
  classical
  rw [slidePoints, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j _ h
  exact slidePoint_injective hg (Nat.zero_lt_of_lt (Finset.mem_range.1 hi)) h

/-- Reversing the time is smooth. -/
theorem contMDiff_neg_time :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
      fun p : ℝ × Surface g => (-p.1, p.2) :=
  (contDiff_neg.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd

/-- The slides by opposite multiples form a smooth family. -/
theorem contMDiff_slideMap_neg (hg : 0 < g) (n : ℕ) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
    fun p : ℝ × Surface g => slideMap hg n (-p.1) p.2 := by
  have h := (contMDiff_slideMap hg n).comp (contMDiff_neg_time (g := g))
  exact h

/-- The slide is isotopic to the identity, the points being free. -/
theorem isSmoothlyIsotopicToId_pointSlide (hg : 0 < g) (n : ℕ) :
    IsSmoothlyIsotopicToId (𝓡 2) (∅ : Set (Surface g)) (pointSlide hg n) :=
  ⟨fun p => slideMap hg n p.1 p.2, fun p => slideMap hg n (-p.1) p.2,
    contMDiff_slideMap hg n, contMDiff_slideMap_neg hg n, fun t x => slideMap_neg hg n t x,
    fun t x => (congrArg (fun s => slideMap hg n s _) (neg_neg t).symm).trans
      (slideMap_neg hg n (-t) x),
    fun _ _ hp => hp.elim, fun x => slideMap_zero hg n x, fun x => (pointSlide_apply hg n x).symm⟩

/-- The twists in the handles followed by the slide. -/
def wordSlideDiffeomorph (hg : 0 < g) (n : ℕ) (k : ℕ → ℤ) :
    Surface g ≃ₘ⟮𝓡 2, 𝓡 2⟯ Surface g :=
  (handleWord g k g).trans (pointSlide hg n)

/-- The composite fixes each marked point. -/
theorem wordSlideDiffeomorph_slidePoint (hg : 2 ≤ g) {n i : ℕ} (hi : i < n) (k : ℕ → ℤ) :
    wordSlideDiffeomorph (g := g) (by omega) n k (slidePoint (by omega) n i) =
      slidePoint (by omega) n i := by
  simp [wordSlideDiffeomorph, handleWord_eq_self k g (slidePoint_mem hg n i),
    pointSlide_slidePoint _ hi]

/-- The composite as a marked diffeomorphism. -/
def wordSlide (hg : 2 ≤ g) (n : ℕ) (k : ℕ → ℤ) :
    markedDiffeomorphismGroup (StandardCollar.orientation g)
      (slidePoints (g := g) (by omega) n : Set (Surface g)) :=
  ⟨(wordSlideDiffeomorph (by omega) n k).toHomeomorph,
    ⟨(wordSlideDiffeomorph (by omega) n k).contMDiff,
      (wordSlideDiffeomorph (by omega) n k).symm.contMDiff⟩,
    ((isSmoothlyIsotopicToId_pointSlide (by omega) n).isOrientationPreserving _).comp
      (isOrientationPreserving_handleWord _ k g)
      ((pointSlide (by omega) n).mdifferentiable (by simp))
      ((handleWord g k g).mdifferentiable (by simp)), by
    refine (image_congr fun p hp => ?_).trans (image_id' _)
    obtain ⟨i, hi, rfl⟩ := mem_slidePoints.1 (Finset.mem_coe.1 hp)
    exact wordSlideDiffeomorph_slidePoint hg hi k⟩

/-- The twists in the handles as a diffeomorphism of the surface without marked points. -/
def unmarkedWord (k : ℕ → ℤ) :
    markedDiffeomorphismGroup (StandardCollar.orientation g) (∅ : Set (Surface g)) :=
  ⟨(handleWord g k g).toHomeomorph, ⟨(handleWord g k g).contMDiff,
    (handleWord g k g).symm.contMDiff⟩, isOrientationPreserving_handleWord _ k g,
    Set.image_empty _⟩

/-- Without marked points the composite has the class of the twists. -/
theorem mk_wordSlide (hg : 2 ≤ g) (n : ℕ) (k : ℕ → ℤ)
    (f : markedDiffeomorphismGroup (StandardCollar.orientation g) (∅ : Set (Surface g)))
    (hf : ⇑(f : Surface g ≃ₜ Surface g) = ⇑(wordSlide hg n k : Surface g ≃ₜ Surface g)) :
    MappingClassGroup.mk _ _ f = MappingClassGroup.mk _ _ (unmarkedWord k) := by
  symm
  rw [MappingClassGroup.mk_eq_mk_iff]
  have h := (isSmoothlyIsotopicToId_pointSlide (g := g) (by omega) n).conj
    (g := (unmarkedWord (g := g) k : Surface g ≃ₜ Surface g).symm)
    ⟨(handleWord g k g).symm.contMDiff, (handleWord g k g).contMDiff⟩ (Set.image_empty _)
  refine (congrArg (IsSmoothlyIsotopicToId (𝓡 2) ∅) ?_).mp h
  rw [hf]
  rfl

open scoped Classical in
/-- The loop by which the composite shifts arcs at a point: the loop round all the holes, as many
times as the point turns. -/
def slideShift (hg : 0 < g) (n : ℕ) (a : Surface g) : FundamentalGroup (Surface g) (base g) :=
  if h : ∃ i < n, slidePoint hg n i = a then turnLoop g 0 g true ^ ((h.choose + 1 : ℕ) : ℤ) else 1

/-- The loop at a marked point. -/
theorem slideShift_slidePoint (hg : 0 < g) {n i : ℕ} (hi : i < n) :
    slideShift hg n (slidePoint hg n i) = turnLoop g 0 g true ^ ((i + 1 : ℕ) : ℤ) := by
  have h : ∃ j < n, slidePoint hg n j = slidePoint hg n i := ⟨i, hi, rfl⟩
  rw [slideShift, dif_pos h, slidePoint_injective hg (by omega) h.choose_spec.2]

/-- Nothing is shifted at the base point. -/
theorem slideShift_base (hg : 0 < g) (n : ℕ) : slideShift hg n (base g) = 1 := by
  refine dif_neg fun ⟨i, _, h⟩ => ?_
  have h2 := incl_slideBand_two_pos (hg := hg) (-(1 / 4), slideHeight n i)
  rw [show slideBand hg (-(1 / 4), slideHeight n i) = base g from h] at h2
  simp at h2

/-- The base point and the marked points. -/
def arcEnds (hg : 0 < g) (n : ℕ) : Set (Surface g) := insert (base g) (slidePoints hg n : Set _)

/-- They lie in the front upper quarter. -/
theorem arcEnds_subset (hg : 2 ≤ g) (n : ℕ) :
    arcEnds (g := g) (by omega) n ⊆ quarter g (true, true) := by
  rintro p (rfl | hp)
  · exact base_mem _
  · obtain ⟨i, -, rfl⟩ := mem_slidePoints.1 (Finset.mem_coe.1 hp)
    exact (slidePoint_mem hg n i).1

/-- The twists keep the rays to the ends. -/
theorem movedArc_handleWord_ray (hg : 2 ≤ g) {n : ℕ} (k : ℕ → ℤ) {a : Surface g}
    (ha : a ∈ arcEnds (g := g) (by omega) n) (hfa : handleWord g k g a = a) :
    movedArc ⟨handleWord g k g, (handleWord g k g).continuous⟩ (handleWord_base k g) hfa
        (ray (arcEnds_subset hg n ha)) = ray (arcEnds_subset hg n ha) := by
  rcases ha with rfl | hp
  · rw [ray_base]
    refine congrArg mk (Path.ext (funext fun _ => ?_))
    exact handleWord_base k g
  · obtain ⟨i, -, rfl⟩ := mem_slidePoints.1 (Finset.mem_coe.1 hp)
    have hj := joinedIn_slidePoint hg n i
    set γ := hj.somePath
    have hγ : range γ ⊆ quarter g (true, true) :=
      range_subset_iff.2 fun t => (hj.somePath_mem t).1
    rw [← mk_eq_ray _ hγ]
    exact congrArg mk (Path.ext (funext fun t => handleWord_eq_self k g (hj.somePath_mem t)))

/-- The homotopy from the identity to the slide. -/
def slideHomotopy (hg : 0 < g) (n : ℕ) :
    (ContinuousMap.id (Surface g)).Homotopy ⟨pointSlide hg n, (pointSlide hg n).continuous⟩ where
  toFun p := slideMap hg n p.1 p.2
  continuous_toFun := by
    have hc : Continuous fun p : ℝ × Surface g => slideMap hg n p.1 p.2 :=
      (contMDiff_slideMap hg n).continuous
    exact hc.comp₂ (e := fun p : unitInterval × Surface g => (p.1 : ℝ))
      (f := fun p : unitInterval × Surface g => p.2)
      (continuous_subtype_val.comp continuous_fst) continuous_snd
  map_zero_left x := slideMap_zero hg n x
  map_one_left _ := rfl

/-- The slide shifts the arcs by the loops of the turns. -/
theorem shiftsArcs_pointSlide (hg : 2 ≤ g) (n : ℕ) :
    ShiftsArcs ⟨pointSlide (g := g) (by omega) n, (pointSlide (by omega) n).continuous⟩
      (arcEnds (by omega) n) id (slideShift (by omega) n) := by
  have track : ∀ a ∈ arcEnds (g := g) (by omega) n, ∃ τ : Path a a,
      (∀ t, τ t = slideHomotopy (by omega) n (t, a)) ∧
        ∀ ha : a ∈ quarter g (true, true),
          basedArc ha ha (mk τ) = slideShift (by omega) n a := by
    rintro a (rfl | hp)
    · refine ⟨Path.refl _, fun t => (slideMap_base _ n t).symm, fun ha => ?_⟩
      rw [Path.Homotopic.Quotient.mk_refl, basedArc_refl, slideShift_base]
    · obtain ⟨i, hi, rfl⟩ := mem_slidePoints.1 (Finset.mem_coe.1 hp)
      exact ⟨slideTrack _ hi, fun _ => rfl, fun ha => by
        rw [slideShift_slidePoint _ hi]; exact fromPath_slideTrack _ hi ha⟩
  intro a haZ
  obtain ⟨τa, hτa, hca⟩ := track a haZ
  have hfix : pointSlide (g := g) (by omega) n a = a :=
    ((slideHomotopy (g := g) (by omega) n).apply_one a).symm.trans ((hτa 1).symm.trans τa.target)
  refine ⟨hfix, fun b hbZ ha hb hfa hfb q => ?_⟩
  obtain ⟨τb, hτb, hcb⟩ := track b hbZ
  rw [basedArc_movedArc_of_homotopy (slideHomotopy (by omega) n) ha hb rfl rfl hfa hfb hτa hτb q,
    hca, hcb, id]
  refine congrArg (fun r => _ * basedArc ha hb r * _) ?_
  induction q using Path.Homotopic.Quotient.ind with | mk q => ?_
  exact congrArg mk (Path.ext rfl)

/-- The twists act on the arcs as on the loops. -/
theorem shiftsArcs_handleWord (hg : 2 ≤ g) (n : ℕ) (k : ℕ → ℤ) :
    ShiftsArcs ⟨handleWord g k g, (handleWord g k g).continuous⟩ (arcEnds (by omega) n)
      (loopAction (handleWord g k g) (handleWord_base k g)) fun _ => 1 := by
  intro a haZ
  have hfix : ∀ a ∈ arcEnds (g := g) (by omega) n, handleWord g k g a = a := by
    rintro p (rfl | hp)
    · exact handleWord_base k g
    · obtain ⟨i, -, rfl⟩ := mem_slidePoints.1 (Finset.mem_coe.1 hp)
      exact handleWord_eq_self k g (slidePoint_mem hg n i)
  refine ⟨hfix a haZ, fun b hbZ ha hb hfa hfb q => ?_⟩
  rw [inv_one, mul_one, one_mul]
  exact basedArc_movedArc_of_ray _ (handleWord_base k g) ha hb hfa hfb
    (movedArc_handleWord_ray hg k haZ hfa) (movedArc_handleWord_ray hg k hbZ hfb) q

/-- The composite acts on the based arcs by the twists, conjugated by the turns. -/
theorem shiftsArcs_wordSlide (hg : 2 ≤ g) (n : ℕ) (k : ℕ → ℤ) :
    ShiftsArcs ⟨(wordSlide hg n k : Surface g ≃ₜ Surface g), Homeomorph.continuous _⟩
      (arcEnds (by omega) n) (loopAction (handleWord g k g) (handleWord_base k g))
      (slideShift (by omega) n) := by
  have h := ShiftsArcs.comp (ψ' := MonoidHom.id _) (shiftsArcs_pointSlide hg n)
    (shiftsArcs_handleWord hg n k)
  simp only [MonoidHom.id_apply, mul_one] at h
  exact h

/-- A diffeomorphism with the class of a power of the composite acts on the based arcs as that
power. -/
theorem shiftsArcs_of_mk_eq_pow (hg : 2 ≤ g) {n : ℕ} (k : ℕ → ℤ) (m : ℕ)
    {f : markedDiffeomorphismGroup (StandardCollar.orientation g)
      (slidePoints (g := g) (by omega) n : Set (Surface g))}
    (hf : MappingClassGroup.mk _ _ f = MappingClassGroup.mk _ _ (wordSlide hg n k) ^ m) :
    ShiftsArcs ⟨(f : Surface g ≃ₜ Surface g), Homeomorph.continuous _⟩
      (slidePoints (g := g) (by omega) n : Set (Surface g))
      (⇑(loopAction (handleWord g k g) (handleWord_base k g)))^[m]
      (iterateShift (loopAction (handleWord g k g) (handleWord_base k g))
        (slideShift (by omega) n) m) := by
  have hpow : ∀ m : ℕ, ⇑((wordSlide hg n k ^ m : markedDiffeomorphismGroup _ _) :
      Surface g ≃ₜ Surface g) = (⇑(wordSlide hg n k : Surface g ≃ₜ Surface g))^[m] := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ', Function.iterate_succ', ← ih]
      rfl
  rw [← map_pow, eq_comm, MappingClassGroup.mk_eq_mk_iff] at hf
  obtain ⟨F, G, hF, -, -, -, hfix, h0, h1⟩ := hf
  set Φ := ((wordSlide hg n k ^ m : markedDiffeomorphismGroup _ _) : Surface g ≃ₜ Surface g)
  let H : ContinuousMap.Homotopy (⟨Φ, Φ.continuous⟩ : C(Surface g, Surface g))
      ⟨(f : Surface g ≃ₜ Surface g), Homeomorph.continuous _⟩ :=
    { toFun := fun p => Φ (F (p.1, p.2))
      continuous_toFun := Φ.continuous.comp
        (hF.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
      map_zero_left := fun x => congrArg Φ (h0 x)
      map_one_left := fun x => (congrArg Φ (h1 x)).trans (Φ.apply_symm_apply _) }
  have hshift := ((shiftsArcs_wordSlide hg n k).iterate m
    (f' := ⟨Φ, Φ.continuous⟩) (hpow m))
  have hsub : (slidePoints (g := g) (by omega) n : Set (Surface g)) ⊆ arcEnds (by omega) n :=
    subset_insert _ _
  refine (ShiftsArcs.mono hshift hsub).congr_homotopy H fun a ha t => ?_
  show Φ (F (t, a)) = a
  rw [hfix _ _ ha]
  exact (hshift a (hsub ha)).1

/-- The powers of the twists act on the exponent sums by the powers of the shears. -/
theorem handleClass_iterate_loopAction (k : ℕ → ℤ) (m : ℕ)
    (γ : FundamentalGroup (Surface g) (base g)) :
    (handleClass g ((⇑(loopAction (handleWord g k g) (handleWord_base k g)))^[m] γ)).toAdd =
      (handleShear fun j : Fin g => k j)^[m] (handleClass g γ).toAdd := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      handleClass_loopAction_handleWord, ih]

/-- The classes of the loops by which the powers shift: geometric sums of the shears. -/
theorem handleClass_iterateShift (hg : 0 < g) {n i : ℕ} (hi : i < n) (k : ℕ → ℤ) (m : ℕ) :
    (handleClass g (iterateShift (loopAction (handleWord g k g) (handleWord_base k g))
        (slideShift hg n) m (slidePoint hg n i))).toAdd =
      ∑ j ∈ Finset.range m,
        (handleShear fun l : Fin g => k l)^[j] (fun _ => (-((i : ℤ) + 1), 0)) := by
  induction m with
  | zero =>
    rw [iterateShift, map_one, toAdd_one, Finset.range_zero, Finset.sum_empty]
  | succ m ih =>
    rw [iterateShift, map_mul, toAdd_mul, handleClass_loopAction_handleWord, ih, map_sum,
      Finset.sum_range_succ', add_comm]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun j _ => (Function.iterate_succ_apply' _ _ _).symm
    · rw [slideShift_slidePoint hg hi, map_zpow, handleClass_turnLoop, toAdd_zpow, toAdd_ofAdd]
      funext l
      simp

end Canon.StandardSurface

end
