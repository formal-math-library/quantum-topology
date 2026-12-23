import Canon.Other.Proofs.Lemmas.Algebra.HandleShearPowers
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CurveCharacter
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CurveSideDisc
import Canon.Other.Proofs.Lemmas.Manifold.Surface.PeriodicCurve
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.WordSlide.Split

/-!
# The twists followed by the slide of the points are pseudo-Anosov

The exponent sums at the handles identify first homology with a sum of pairs of integers, on which
the powers of the composite act by powers of shears with no eigenvalue a root of unity. So no power
is trivial and none keeps a curve which does not separate. A power which keeps a separating curve
splits the pairs between the two sides. An arc on one side between two marked points forces that
side to have all pairs, so each side has some, and that is impossible.

## Main results

* `Canon.StandardSurface.exists_homologyEquiv`: first homology by exponent sums;
* `Canon.StandardSurface.isPseudoAnosov_wordSlide`: the composite is pseudo-Anosov.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff
open Path.Homotopic.Quotient (mk)

namespace Canon.StandardSurface

open HandlebodyProfile

variable {g : ℕ}

/-- The exponent sums of the based arcs give an isomorphism of first homology with the pairs of
integers of the handles. -/
theorem exists_homologyEquiv (g : ℕ) :
    ∃ Θ : ReducedHomology (Surface g) (0 + 1) ≃+ (Fin g → ℤ × ℤ),
      ∀ (a : Surface g) (ha : a ∈ quarter g (true, true)) (y : FundamentalGroup (Surface g) a),
        Θ (toReducedHomology a (abelianizedClass y)) =
          (handleClass g (basedArc ha ha y)).toAdd := by
  let c : AbelianizedFundamentalGroup (Surface g) (base g) →+ (Fin g → ℤ × ℤ) :=
    MonoidHom.toAdditiveLeft (Abelianization.lift (handleClass g))
  have hc : ∀ y, c (abelianizedClass y) = (handleClass g y).toAdd := fun y => rfl
  have hbij : Bijective c := by
    refine ⟨(injective_iff_map_eq_zero c).2 fun x hx => ?_, fun v => ?_⟩
    · obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective x.toMul
      obtain rfl : abelianizedClass y = x := congrArg Additive.ofMul hy
      have hmem : y ∈ (handleClass g).ker :=
        MonoidHom.mem_ker.2 (Multiplicative.toAdd.injective ((hc y).symm.trans hx))
      rw [ker_handleClass] at hmem
      exact congrArg Additive.ofMul ((QuotientGroup.eq_one_iff y).2 hmem)
    · obtain ⟨y, hy⟩ := handleClass_surjective g (.ofAdd v)
      exact ⟨abelianizedClass y, (hc y).trans (congrArg Multiplicative.toAdd hy)⟩
  let e := AddEquiv.ofBijective _ (bijective_toReducedHomology (base g))
  refine ⟨e.symm.trans (AddEquiv.ofBijective c hbij), fun a ha y => ?_⟩
  obtain ⟨r, hr⟩ := Quotient.exists_rep (ray ha)
  have hconj : AbelianizedFundamentalGroup.conj r.symm (abelianizedClass y) =
      abelianizedClass (basedArc ha ha y) := by
    rw [AbelianizedFundamentalGroup.conj_homologyClass]
    refine congrArg abelianizedClass ?_
    induction y using Path.Homotopic.Quotient.ind with | mk p => ?_
    show (mk r.symm).symm.trans ((mk p).trans (mk r.symm)) = _
    rw [← Path.Homotopic.Quotient.mk_symm r.symm, Path.symm_symm,
      Path.Homotopic.Quotient.mk_symm, show mk r = ray ha from hr,
      ← Path.Homotopic.Quotient.trans_assoc]
    rfl
  rw [← toReducedHomology_conj r.symm, hconj, AddEquiv.trans_apply]
  exact (congrArg c (e.symm_apply_apply _)).trans (hc _)

/-- The image of the class of a loop at a fixed point is that of the image of the loop. -/
theorem reducedMap_toReducedHomology_movedArc {a : Surface g} (f : C(Surface g, Surface g))
    (hfa : f a = a) (y : FundamentalGroup (Surface g) a) :
    reducedMap f (0 + 1) (toReducedHomology a (abelianizedClass y)) =
      toReducedHomology a
        (abelianizedClass (FundamentalGroup.fromPath (movedArc f hfa hfa y.toPath))) := by
  have key : ∀ {b : Surface g} (h : f a = b),
      toReducedHomology b (abelianizedClass (FundamentalGroup.mapOfEq f h y)) =
        toReducedHomology (f a)
          (AbelianizedFundamentalGroup.map f a (abelianizedClass y)) := by
    rintro b rfl
    rw [FundamentalGroup.mapOfEq_apply]
    exact congrArg (fun z => toReducedHomology (f a) (abelianizedClass z))
      (by induction y using Path.Homotopic.Quotient.ind with | mk p => rfl)
  rw [reducedMap_toReducedHomology, ← key hfa, FundamentalGroup.mapOfEq_apply]
  rfl

section Shifts

variable (hg : 2 ≤ g) {k : ℕ → ℤ} {n m : ℕ} {f : C(Surface g, Surface g)}
  (hf : ShiftsArcs f (slidePoints (g := g) (by omega) n : Set (Surface g))
    (⇑(loopAction (handleWord g k g) (handleWord_base k g)))^[m]
    (iterateShift (loopAction (handleWord g k g) (handleWord_base k g))
      (slideShift (by omega) n) m))

include hf

/-- On the exponent sums of arcs between the marked points a power acts by the power of the
shears, and adds a geometric sum of the difference of their indices. -/
theorem handleClass_movedArc {i l : ℕ} (hi : i < n) (hl : l < n)
    (ha : slidePoint (g := g) (by omega) n i ∈ quarter g (true, true))
    (hb : slidePoint (g := g) (by omega) n l ∈ quarter g (true, true))
    (hfa : f (slidePoint (by omega) n i) = slidePoint (by omega) n i)
    (hfb : f (slidePoint (by omega) n l) = slidePoint (by omega) n l)
    (q : Path.Homotopic.Quotient (slidePoint (g := g) (by omega) n i)
      (slidePoint (by omega) n l)) :
    (handleClass g (basedArc ha hb (movedArc f hfa hfb q))).toAdd =
      (handleShear fun j : Fin g => k j)^[m] (handleClass g (basedArc ha hb q)).toAdd +
        ∑ t ∈ Finset.range m,
          (handleShear fun j : Fin g => k j)^[t] (fun _ => ((i : ℤ) - l, 0)) := by
  rw [(hf _ (Finset.mem_coe.2 (mem_slidePoints.2 ⟨i, hi, rfl⟩))).2 _
      (Finset.mem_coe.2 (mem_slidePoints.2 ⟨l, hl, rfl⟩)) ha hb]
  simp only [map_mul, map_inv, toAdd_mul, toAdd_inv]
  rw [handleClass_iterate_loopAction, handleClass_iterateShift _ hi,
    handleClass_iterateShift _ hl, add_comm (Finset.sum _ _),
    add_assoc, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun t _ => ?_)
  rw [← iterate_map_sub]
  exact congrArg _ (funext fun _ => Prod.ext (by simp; ring) (sub_self _))

/-- On first homology a power acts by the power of the shears. -/
theorem homologyEquiv_reducedMap (hn : 0 < n)
    (Θ : ReducedHomology (Surface g) (0 + 1) ≃+ (Fin g → ℤ × ℤ))
    (hΘ : ∀ (a : Surface g) (ha : a ∈ quarter g (true, true)) (y : FundamentalGroup (Surface g) a),
      Θ (toReducedHomology a (abelianizedClass y)) = (handleClass g (basedArc ha ha y)).toAdd)
    (x : ReducedHomology (Surface g) (0 + 1)) :
    Θ (reducedMap f (0 + 1) x) = (handleShear fun j : Fin g => k j)^[m] (Θ x) := by
  obtain ⟨c, rfl⟩ := (bijective_toReducedHomology (slidePoint (g := g) (by omega) n 0)).2 x
  obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective c.toMul
  obtain rfl : abelianizedClass y = c := congrArg Additive.ofMul hy
  have ha := (slidePoint_mem hg n 0).1
  have hfa := (hf _ (Finset.mem_coe.2 (mem_slidePoints.2 ⟨0, hn, rfl⟩))).1
  rw [reducedMap_toReducedHomology_movedArc f hfa, hΘ _ ha, hΘ _ ha]
  refine (handleClass_movedArc hg hf hn hn ha ha hfa hfa y.toPath).trans ?_
  have h0 : (fun _ : Fin g => (((0 : ℕ) : ℤ) - (0 : ℕ), (0 : ℤ))) = 0 := funext fun _ => by simp
  rw [h0, Finset.sum_eq_zero fun t _ => iterate_map_zero _ t, add_zero]

/-- An arc between two marked points on a side which is kept forces every pair to the side. -/
theorem eq_univ_of_two_points (hng : n ≤ g) (hk : ∀ j < g, (g : ℤ) < k j) (hm : 0 < m)
    {W : Set (Surface g)} (hW : PathConnectedSpace W) (hfW : MapsTo f W W) {i l : ℕ} (hi : i < n)
    (hl : l < n) (hil : i ≠ l) (hiW : slidePoint (g := g) (by omega) n i ∈ W)
    (hlW : slidePoint (g := g) (by omega) n l ∈ W)
    {Θ : ReducedHomology (Surface g) (0 + 1) ≃+ (Fin g → ℤ × ℤ)}
    (hΘ : ∀ (a : Surface g) (ha : a ∈ quarter g (true, true)) (y : FundamentalGroup (Surface g) a),
      Θ (toReducedHomology a (abelianizedClass y)) = (handleClass g (basedArc ha ha y)).toAdd)
    {T : Set (Fin g)}
    (hT : ∀ u, Θ (reducedMap (subtypeInclusion W) (0 + 1) u) ∈ HandleShear.supportedOn T) :
    T = univ := by
  have ha := (slidePoint_mem hg n i).1
  have hb := (slidePoint_mem hg n l).1
  have hfa := (hf _ (Finset.mem_coe.2 (mem_slidePoints.2 ⟨i, hi, rfl⟩))).1
  have hfb := (hf _ (Finset.mem_coe.2 (mem_slidePoints.2 ⟨l, hl, rfl⟩))).1
  let q := PathConnectedSpace.somePath (⟨_, hiW⟩ : W) ⟨_, hlW⟩
  let fW : C(W, W) := ⟨hfW.restrict, f.continuous.restrict hfW⟩
  let w : Path (⟨_, hlW⟩ : W) ⟨_, hlW⟩ :=
    q.symm.trans ((q.map fW.continuous).cast (Subtype.ext hfa.symm) (Subtype.ext hfb.symm))
  set Q := mk (q.map continuous_subtype_val)
  have hw : FundamentalGroup.map (subtypeInclusion W) _ (FundamentalGroup.fromPath (mk w)) =
      FundamentalGroup.fromPath (Q.symm.trans (movedArc f hfa hfb Q)) := by
    show mk (w.map continuous_subtype_val) = _
    simp only [Q, movedArc, ← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_map,
      ← Path.Homotopic.Quotient.mk_cast, ← Path.Homotopic.Quotient.mk_trans]
    refine congrArg mk (Path.ext (funext fun t => ?_))
    simp only [w, Path.map_coe, Path.trans_apply, comp_apply]
    split_ifs <;> rfl
  have hmem := hT (toReducedHomology _ (abelianizedClass (FundamentalGroup.fromPath (mk w))))
  rw [reducedMap_toReducedHomology] at hmem
  have hval : Θ (toReducedHomology (slidePoint (g := g) (by omega) n l) (abelianizedClass
      (FundamentalGroup.map (subtypeInclusion W) (⟨_, hlW⟩ : W)
        (FundamentalGroup.fromPath (mk w))))) =
      (handleShear fun j : Fin g => k j)^[m] (handleClass g (basedArc ha hb Q)).toAdd -
        (handleClass g (basedArc ha hb Q)).toAdd +
        ∑ t ∈ Finset.range m,
          (handleShear fun j : Fin g => k j)^[t] (fun _ => ((i : ℤ) - l, 0)) := by
    rw [hw, hΘ _ hb]
    refine (congrArg (fun z => (handleClass g z).toAdd)
      (basedArc_trans hb ha hb Q.symm (movedArc f hfa hfb Q))).trans ?_
    rw [basedArc_symm ha hb, map_mul, map_inv, toAdd_mul, toAdd_inv,
      handleClass_movedArc hg hf hi hl ha hb hfa hfb]
    abel
  refine eq_univ_of_forall fun j => by_contra fun hj => ?_
  have h0 := HandleShear.mem_supportedOn.1 (hval ▸ hmem :) j hj
  simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_apply, HandleShear.iterate_handleShear_apply]
    at h0
  rw [add_eq_zero_iff_eq_neg, ← Finset.sum_neg_distrib] at h0
  have hkj := hk j j.isLt
  have hdvd := HandleShear.dvd_of_iterate_sub_eq_sum (k := fun j : Fin g => k j) (j := j)
    (a := (l : ℤ) - i) (by omega) hm.ne'
    (h0.trans (Finset.sum_congr rfl fun t _ => by
      rw [← iterate_map_neg]
      exact congrArg _ (by simp)))
  refine hil ?_
  have := Int.eq_zero_of_abs_lt_dvd hdvd (abs_lt.2 ⟨by omega, by omega⟩)
  omega

/-- A power keeps no curve with connected complement. -/
theorem not_image_eq_of_isPreconnected (hn : 0 < n) (hk : ∀ j < g, (g : ℤ) < k j) (hm : 0 < m)
    (h : Surface g ≃ₜ Surface g) (hh : ⇑h = ⇑f) {c : SimpleClosedCurve (𝓡 2) (Surface g)}
    (hc : IsPreconnected c.rangeᶜ) (hpc : slidePoint (g := g) (by omega) n 0 ∉ c.range) :
    h '' c.range ≠ c.range := by
  intro himg
  obtain rfl : (h : C(Surface g, Surface g)) = f := ContinuousMap.coe_injective hh
  obtain ⟨Θ, hΘ⟩ := exists_homologyEquiv g
  set p := slidePoint (g := g) (by omega) n 0
  have ha : p ∈ quarter g (true, true) := (slidePoint_mem hg n 0).1
  have hfa := (hf _ (Finset.mem_coe.2 (mem_slidePoints.2 ⟨0, hn, rfl⟩))).1
  obtain ⟨χ, hsurj, hinv⟩ := c.exists_character (StandardCollar.orientation g) hc hpc
  let E := (AddEquiv.ofBijective _ (bijective_toReducedHomology p)).trans Θ
  let χ' : (Fin g → ℤ × ℤ) →+ ℤ :=
    (MonoidHom.toAdditiveLeft (Abelianization.lift χ)).comp E.symm.toAddMonoidHom
  have hE : ∀ y, χ' (Θ (toReducedHomology p (abelianizedClass y))) = (χ y).toAdd := fun y => by
    show MonoidHom.toAdditiveLeft (Abelianization.lift χ) (E.symm (E (abelianizedClass y))) = _
    rw [E.symm_apply_apply]
    rfl
  obtain ⟨ε, hε, heq⟩ : ∃ ε : ℤ, ε ^ 2 = 1 ∧ ∀ v,
      χ' ((handleShear fun j : Fin g => k j)^[m] v) = ε * χ' v := by
    have hy : ∀ v, ∃ y, Θ (toReducedHomology p (abelianizedClass y)) = v ∧
        χ' ((handleShear fun j : Fin g => k j)^[m] v) =
          (χ (FundamentalGroup.mapOfEq (h : C(Surface g, Surface g)) hfa y)).toAdd := fun v => by
      obtain ⟨d, hd⟩ := E.surjective v
      obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective d.toMul
      obtain rfl : abelianizedClass y = d := congrArg Additive.ofMul hy
      refine ⟨y, hd, ?_⟩
      rw [← hd, show E (abelianizedClass y) = Θ (toReducedHomology p (abelianizedClass y)) from rfl,
        ← homologyEquiv_reducedMap hg hf hn Θ hΘ, reducedMap_toReducedHomology_movedArc _ hfa, hE,
        FundamentalGroup.mapOfEq_apply]
      rfl
    rcases hinv h hfa himg with hs | hs
    · refine ⟨1, one_pow 2, fun v => ?_⟩
      obtain ⟨y, rfl, hv⟩ := hy v
      rw [hv, hs, hE, one_mul]
    · refine ⟨-1, neg_one_sq, fun v => ?_⟩
      obtain ⟨y, rfl, hv⟩ := hy v
      rw [hv, hs, hE, toAdd_inv, neg_one_mul]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have hzero : ∀ j x, χ' (Pi.single j x) = 0 := fun j x => by
    have h1 := congrArg χ'
      (HandleShear.iterate_handleShear_single_quadratic (fun j : Fin g => k j) m j x)
    rw [map_add, map_zsmul, heq, heq, smul_eq_mul] at h1
    have htr := HandleShear.two_lt_powerTrace (HandleShear.three_le_trace (n := 2 * k j)
      (by have := hk j j.isLt; omega)) m
    rcases sq_eq_one_iff.1 hε with rfl | rfl <;> nlinarith
  obtain ⟨y, hy⟩ := hsurj (.ofAdd 1)
  have h1 := hE y
  rw [hy, ← Finset.univ_sum_single (Θ _), map_sum] at h1
  simp [hzero] at h1

/-- A power keeps no curve which is essential relative to the marked points and separates. -/
theorem not_image_eq_of_areSides (hn : 0 < n) (hng : n ≤ g) (hk : ∀ j < g, (g : ℤ) < k j)
    (hinj : Set.InjOn k (Set.Iio g)) (hm : 0 < m) (h : Surface g ≃ₜ Surface g) (hh : ⇑h = ⇑f)
    {c : SimpleClosedCurve (𝓡 2) (Surface g)}
    (hess : c.IsEssentialRel (slidePoints (g := g) (by omega) n : Set (Surface g)))
    {e : ℝ × ℝ → Surface g} {U V : Set (Surface g)} (hs : c.AreSides e U V)
    (hU : slidePoint (g := g) (by omega) n 0 ∈ U) :
    h '' c.range ≠ c.range := by
  intro himg
  obtain ⟨Θ, hΘ⟩ := exists_homologyEquiv g
  have hfix := fun i hi => (hf _ (Finset.mem_coe.2 (mem_slidePoints.2 ⟨i, hi, rfl⟩))).1
  obtain ⟨hUU, hVV⟩ := hs.image_eq h himg hU (by rw [congrFun hh, hfix 0 hn]; exact hU)
  have hmU : MapsTo f U U := by rw [← hh]; exact (mapsTo_image h U).mono_right hUU.subset
  have hmV : MapsTo f V V := by rw [← hh]; exact (mapsTo_image h V).mono_right hVV.subset
  let L : Set (Surface g) → AddSubgroup (Fin g → ℤ × ℤ) := fun W =>
    (Θ.toAddMonoidHom.comp (reducedMap (subtypeInclusion W) (0 + 1))).range
  have hinvL : ∀ W, MapsTo f W W → ∀ v ∈ L W, (handleShear fun j : Fin g => k j)^[m] v ∈ L W := by
    rintro W hW _ ⟨u, rfl⟩
    refine ⟨reducedMap ⟨hW.restrict, f.continuous.restrict hW⟩ (0 + 1) u, ?_⟩
    show Θ (reducedMap _ _ (reducedMap _ _ u)) = _
    rw [← reducedMap_comp, show (subtypeInclusion W).comp ⟨hW.restrict, f.continuous.restrict hW⟩ =
      f.comp (subtypeInclusion W) from rfl, reducedMap_comp]
    exact homologyEquiv_reducedMap hg hf hn Θ hΘ _
  have hsup : L U ⊔ L V = ⊤ := (AddSubgroup.eq_top_iff' _).2 fun v => by
    obtain ⟨u, w, huw⟩ := hs.exists_eq_add (Θ.symm v)
    rw [← Θ.apply_symm_apply v, ← huw, map_add]
    exact AddSubgroup.add_mem_sup ⟨u, rfl⟩ ⟨w, rfl⟩
  have hinf : L U ⊓ L V = ⊥ := (AddSubgroup.eq_bot_iff_forall _).2 fun v ⟨⟨u, hu⟩, ⟨w, hw⟩⟩ => by
    have huw := Θ.injective (hu.trans hw.symm)
    rw [← hu, (hs.injective_reducedMap (StandardCollar.orientation g)).2 u w huw, map_zero]
  have hk0 : ∀ j : Fin g, (0 : ℤ) < k j := fun j => by have := hk j j.isLt; omega
  obtain ⟨T, hLU, hLV⟩ := HandleShear.exists_eq_supportedOn hk0
    (fun i j hij => Fin.ext (hinj i.isLt j.isLt hij)) hm.ne' (hinvL U hmU) (hinvL V hmV) hsup hinf
  -- a side without pairs would hold two marked points
  have hnonempty : ∀ {e' : ℝ × ℝ → Surface g} {W W' : Set (Surface g)}, c.AreSides e' W W' →
      MapsTo f W W → ∀ S : Set (Fin g), L W = HandleShear.supportedOn S → S.Nonempty := by
    intro e' W W' hsW hmW S hS
    refine nonempty_iff_ne_empty.2 fun hS0 => ?_
    subst hS0
    have h0 : ∀ (x : W) (y : FundamentalGroup W x),
        abelianizedClass (FundamentalGroup.map (subtypeInclusion W) x y) = 0 := fun x y => by
      have hmem : Θ (reducedMap (subtypeInclusion W) (0 + 1)
          (toReducedHomology x (abelianizedClass y))) ∈ L W := ⟨_, rfl⟩
      rw [hS] at hmem
      have h1 : Θ (reducedMap (subtypeInclusion W) (0 + 1)
          (toReducedHomology x (abelianizedClass y))) = 0 :=
        funext fun j => HandleShear.mem_supportedOn.1 hmem j (notMem_empty j)
      rw [reducedMap_toReducedHomology] at h1
      exact (bijective_toReducedHomology (subtypeInclusion W x)).1
        ((Θ.injective (h1.trans (map_zero Θ).symm)).trans (map_zero _).symm)
    obtain ⟨p, ⟨hpW, hp⟩, q, ⟨hqW, hq⟩, hpq⟩ := not_subsingleton_iff.1
      (hsW.not_subsingleton_inter (StandardCollar.orientation g) h0 hess)
    obtain ⟨i, hi, rfl⟩ := mem_slidePoints.1 (Finset.mem_coe.1 hp)
    obtain ⟨l, hl, rfl⟩ := mem_slidePoints.1 (Finset.mem_coe.1 hq)
    have := eq_univ_of_two_points hg hf hng hk hm hsW.pathConnectedSpace hmW hi hl
      (fun hil => hpq (by rw [hil])) hpW hqW hΘ (T := ∅) fun u => hS ▸ ⟨u, rfl⟩
    exact (this ▸ notMem_empty (⟨0, by omega⟩ : Fin g)) trivial
  have hT : T.Nonempty := hnonempty hs hmU T hLU
  have hT1 : T ≠ univ := nonempty_compl.1 (hnonempty hs.symm hmV Tᶜ hLV)
  have hclass : ∀ w, (∃ y : FundamentalGroup U ⟨_, hU⟩,
      handleClass g (basedHom (slidePoint_mem hg n 0).1
        (FundamentalGroup.map (subtypeInclusion U) ⟨_, hU⟩ y)) = .ofAdd w) ↔
      w ∈ HandleShear.supportedOn T := fun w => by
    have := hs.pathConnectedSpace
    rw [← hLU]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨toReducedHomology _ (abelianizedClass y), ?_⟩
      show Θ (reducedMap _ _ _) = _
      rw [reducedMap_toReducedHomology]
      exact (hΘ _ (slidePoint_mem hg n 0).1 _).trans (congrArg Multiplicative.toAdd hy)
    · rintro ⟨u, rfl⟩
      obtain ⟨d, rfl⟩ := (bijective_toReducedHomology (⟨_, hU⟩ : U)).2 u
      obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective d.toMul
      obtain rfl : abelianizedClass y = d := congrArg Additive.ofMul hy
      refine ⟨y, Multiplicative.toAdd.injective (Eq.trans ?_ (congrArg Θ
        (reducedMap_toReducedHomology (subtypeInclusion U) _ _)).symm)⟩
      exact (hΘ _ (slidePoint_mem hg n 0).1 _).symm
  exact not_shiftsArcs_split hg hn k (fun j hj => by have := hk j hj; omega) hm hf hs hU hmU hT hT1
    hclass

end Shifts

/-- The twists in the handles by distinct large amounts, followed by the slide of the points, are
pseudo-Anosov. -/
theorem isPseudoAnosov_wordSlide (hg : 2 ≤ g) {n : ℕ} (hn : 0 < n) (hng : n ≤ g) {k : ℕ → ℤ}
    (hk : ∀ j < g, (g : ℤ) < k j) (hinj : Set.InjOn k (Set.Iio g)) :
    IsPseudoAnosov (MappingClassGroup.mk (StandardCollar.orientation g)
      (slidePoints (g := g) (by omega) n : Set (Surface g)) (wordSlide hg n k)) := by
  set P := (slidePoints (g := g) (by omega) n : Set (Surface g))
  refine ⟨⟨inferInstance, inferInstance, inferInstance, finrank_euclideanSpace_fin,
    Finset.finite_toSet _, by simp [ModelWithCorners.Boundaryless.boundary_eq_empty]⟩,
    fun hfin => ?_, fun hper => ?_⟩
  · obtain ⟨m, hm, hpow⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
    have hf : ShiftsArcs (ContinuousMap.id (Surface g)) P
        (⇑(loopAction (handleWord g k g) (handleWord_base k g)))^[m]
        (iterateShift (loopAction (handleWord g k g) (handleWord_base k g))
          (slideShift (by omega) n) m) :=
      shiftsArcs_of_mk_eq_pow hg k m (f := 1) (by rw [map_one, hpow])
    have ha := (slidePoint_mem hg n 0).1
    obtain ⟨y, hy⟩ := handleClass_surjective g (.ofAdd fun _ : Fin g => ((1 : ℤ), (0 : ℤ)))
    obtain ⟨q, rfl⟩ := basedArc_surjective ha ha y
    have h1 := handleClass_movedArc hg hf hn hn ha ha rfl rfl q
    have h2 : movedArc (ContinuousMap.id (Surface g)) rfl rfl q = q := by
      induction q using Path.Homotopic.Quotient.ind with | mk q => ?_
      exact congrArg mk (Path.ext rfl)
    rw [h2] at h1
    simp only [sub_self, show (fun _ : Fin g => ((0 : ℤ), (0 : ℤ))) = 0 from rfl, iterate_map_zero,
      Finset.sum_const_zero, add_zero] at h1
    rw [hy, toAdd_ofAdd] at h1
    have h3 := HandleShear.eq_zero_of_iterate_eq (k := fun j : Fin g => k j)
      (fun j => (show (0 : ℤ) < k j by have := hk j j.isLt; omega).ne') hm.ne' h1.symm
    simpa using congrFun h3 ⟨0, by omega⟩
  · obtain ⟨m, hm, f, hfm, c, hc, himg⟩ :=
      hper.exists_image_eq (Finset.finite_toSet _).isClosed
    have hf := shiftsArcs_of_mk_eq_pow hg k m hfm
    have hpc : slidePoint (g := g) (by omega) n 0 ∉ c.range := fun h0 => disjoint_left.1 hc.1 h0
      (.inl (Finset.mem_coe.2 (mem_slidePoints.2 ⟨0, hn, rfl⟩)))
    by_cases hconn : IsPreconnected c.rangeᶜ
    · exact not_image_eq_of_isPreconnected hg hf hn hk hm _ rfl hconn hpc himg
    · obtain ⟨e, U, V, hs⟩ := SimpleClosedCurve.exists_areSides (StandardCollar.orientation g) hconn
      rcases hs.union_eq.symm.subset hpc with h0 | h0
      · exact not_image_eq_of_areSides hg hf hn hng hk hinj hm _ rfl hc hs h0 himg
      · exact not_image_eq_of_areSides hg hf hn hng hk hinj hm _ rfl hc hs.symm h0 himg

end Canon.StandardSurface

end
