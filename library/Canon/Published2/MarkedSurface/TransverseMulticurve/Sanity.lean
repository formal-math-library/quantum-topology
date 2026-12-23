import Canon.Published2.MarkedSurface.TransverseMulticurve
import Canon.Skein.HomotopicMulticurves.Sanity
import Canon.Skein.MulticurveLink.Sanity
import Canon.Skein.ReidemeisterQuotient

/-!
# Tests for `Published2.TransverseMulticurve`

* Families: transversality read on a family of curves with any finite index type; running some
  curves backwards does not change it; a part of a transverse multicurve is transverse.
* Isotopy is an equivalence relation; isotopic multicurves are homotopic curve by curve.
* Links: a link has an underlying transverse multicurve, homotopic links have isotopic ones, and
  the superposition of two links lies over the union of theirs.
* Unions: the drawing of a union is the union of the drawings, and a multicurve which is not empty
  has no union with itself, because a strand is not transverse to its copy.
* Examples: the two middle segments of a square whose sides have marked midpoints form a
  transverse multicurve with one crossing, the union of the two single arcs.  In the plane two arcs
  with a common marked end may be bent, but they are not isotopic to two arcs with the same ends
  which leave it in the reverse order and cross once.
* Non-examples: two arcs which leave a marked point along one ray, and three segments through one
  point which is not marked.
-/

namespace Published2.TransverseMulticurveSanity

noncomputable section

open Set Skein Skein.HomotopicMulticurves Skein.HomotopicMulticurvesSanity TransverseMulticurve
open scoped Manifold ContDiff

section General

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] {M : Set S}

/-- The strands at the point `p` of a family of curves: pairs of an index and a parameter. -/
def strands {ι : Type*} (c : ι → MarkedCurve I S M) (p : S) : Set (ι × ℝ) :=
  {a | a.2 ∈ MarkedCurve.params (c a.1).loop ∧ (c a.1).toFun a.2 = p}

/-- The directions of two strands at a point are different: at a marked point as rays, at another
point as lines. -/
def Differ (M : Set S) (p : S) (v w : E) : Prop :=
  (p ∈ M → ¬SameRay ℝ v w) ∧ (p ∉ M → Submodule.span ℝ {v} ≠ Submodule.span ℝ {w})

open Classical in
/-- The indices of a finite family and the members of its multiset correspond. -/
theorem exists_equiv_map {ι α : Type*} [Fintype ι] (c : ι → α) :
    ∃ g : ι ≃ ((Finset.univ.val.map c : Multiset α) : Type _), ∀ i, (g i).1 = c i := by
  have hc := Multiset.mapEquiv_apply (Finset.univ.val : Multiset ι) c
  let f : ι → ((Finset.univ : Finset ι).val : Multiset ι) := fun i =>
    ⟨i, ⟨0, by simp [Multiset.count_univ]⟩⟩
  have hf : Function.Bijective f := by
    refine ⟨fun i j h => congrArg (fun a => a.1) h, fun a => ⟨a.1, ?_⟩⟩
    obtain ⟨i, k, hk⟩ := a
    have hk' : k < 1 := by simpa [Multiset.count_univ] using hk
    have hk0 : k = 0 := Nat.lt_one_iff.1 hk'
    subst hk0
    rfl
  exact ⟨(Equiv.ofBijective f hf).trans (Multiset.mapEquiv _ c), fun i => hc (f i)⟩

/-- **Transversality of a family.** The curves of a finite family form a transverse multicurve when
different strands at a point have different directions and at most two strands meet at a point
which is not marked. -/
theorem isTransverseMulticurve_map_iff {ι : Type*} [Fintype ι] (c : ι → MarkedCurve I S M) :
    IsTransverseMulticurve (Finset.univ.val.map c) ↔
      ∀ p, (∀ a ∈ strands c p, ∀ b ∈ strands c p, a ≠ b →
        Differ M p ((c a.1).outward a.2) ((c b.1).outward b.2)) ∧
          (p ∉ M → (strands c p).encard ≤ 2) := by
  classical
  obtain ⟨g, hg⟩ := exists_equiv_map c
  let G : ι × ℝ ≃ (Finset.univ.val.map c).ToType × ℝ :=
    g.prodCongr (Equiv.refl ℝ)
  have hmem : ∀ p a, G a ∈ multicurveStrands (Finset.univ.val.map c) p ↔ a ∈ strands c p := by
    intro p a
    simp only [multicurveStrands, strands, mem_ofPred_eq]
    show (a.2 ∈ MarkedCurve.params (g a.1).1.loop ∧ (g a.1).1.toFun a.2 = p) ↔ _
    rw [hg]
  have himg : ∀ p, G '' strands c p = multicurveStrands (Finset.univ.val.map c) p := by
    intro p
    ext b
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact (hmem p a).2 ha
    · intro hb
      exact ⟨G.symm b, (hmem p _).1 (by simpa using hb), by simp⟩
  have hout : ∀ a, (G a).1.1.outward (G a).2 = (c a.1).outward a.2 := fun a => by
    show (g a.1).1.outward a.2 = _
    rw [hg]
  refine forall_congr' fun p => and_congr ⟨fun h a ha b hb hab => ?_, fun h a ha b hb hab => ?_⟩ ?_
  · have := h (G a) ((hmem p a).2 ha) (G b) ((hmem p b).2 hb) (G.injective.ne hab)
    rw [hout, hout] at this
    exact this
  · obtain ⟨a, rfl⟩ := G.surjective a
    obtain ⟨b, rfl⟩ := G.surjective b
    have := h a ((hmem p a).1 ha) b ((hmem p b).1 hb) fun e => hab (e ▸ rfl)
    rw [hout, hout]
    exact this
  · rw [← himg, G.injective.injOn.encard_image]

/-- The velocity of a curve. -/
def velocity (c : MarkedCurve I S M) (t : ℝ) : E :=
  mfderivWithin 𝓘(ℝ) I c.toFun (MarkedCurve.domain c.loop) t (1 : ℝ)

/-- The velocity of a curve after a change of its parameter by an affine map. -/
theorem mfderivWithin_comp_affine (c : MarkedCurve I S M) {f : ℝ → S} (a b : ℝ)
    (hf : f = fun t => c.toFun (a * t + b))
    (hab : MapsTo (fun t : ℝ => a * t + b) (MarkedCurve.domain c.loop)
      (MarkedCurve.domain c.loop)) {t : ℝ} (ht : t ∈ MarkedCurve.domain c.loop) :
    (mfderivWithin 𝓘(ℝ) I f (MarkedCurve.domain c.loop) t (1 : ℝ) : E) =
      a • velocity c (a * t + b) := by
  subst hf
  have hu : UniqueDiffWithinAt ℝ (MarkedCurve.domain c.loop) t := uniqueDiffOn_domain c.loop t ht
  have hcd : MDifferentiableWithinAt 𝓘(ℝ) I c.toFun (MarkedCurve.domain c.loop) (a * t + b) :=
    ((curve_contMDiffOn c) _ (hab ht)).mdifferentiableWithinAt (by simp)
  have hf : HasFDerivAt (fun x : ℝ => a * x + b) (a • ContinuousLinearMap.id ℝ ℝ) t := by
    have h := ((hasDerivAt_id t).const_mul a).add_const b
    refine h.hasFDerivAt.congr_fderiv ?_
    ext
    simp
  have hgd : MDifferentiableWithinAt 𝓘(ℝ) 𝓘(ℝ) (fun x : ℝ => a * x + b)
      (MarkedCurve.domain c.loop) t :=
    mdifferentiableWithinAt_iff_differentiableWithinAt.2 hf.differentiableAt.differentiableWithinAt
  have key := mfderivWithin_comp t hcd hgd (fun x hx => hab hx)
    (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 hu)
  have hder : mfderivWithin 𝓘(ℝ) 𝓘(ℝ) (fun x : ℝ => a * x + b) (MarkedCurve.domain c.loop) t =
      a • ContinuousLinearMap.id ℝ ℝ :=
    hf.hasFDerivWithinAt.hasMFDerivWithinAt.mfderivWithin
      (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 hu)
  rw [hder] at key
  have e : (mfderivWithin 𝓘(ℝ) I (c.toFun ∘ fun x : ℝ => a * x + b) (MarkedCurve.domain c.loop) t
      (1 : ℝ) : E) =
      mfderivWithin 𝓘(ℝ) I c.toFun (MarkedCurve.domain c.loop) (a * t + b) (a • (1 : ℝ)) := by
    rw [key]
    rfl
  exact e.trans (map_smul (mfderivWithin 𝓘(ℝ) I c.toFun (MarkedCurve.domain c.loop) (a * t + b))
    a (1 : ℝ))

/-- The velocity of a curve run backwards. -/
theorem velocity_reverse (c : MarkedCurve I S M) {t : ℝ} (ht : t ∈ MarkedCurve.domain c.loop) :
    velocity (reverse c) t = -velocity c (1 - t) := by
  have e : ∀ x : ℝ, -1 * x + 1 = 1 - x := fun x => by ring
  have h := mfderivWithin_comp_affine c (f := (reverse c).toFun) (-1) 1
    (funext fun x => by rw [e]; rfl)
    (fun x hx => by
      show -1 * x + 1 ∈ _
      rw [e]
      exact mapsTo_one_sub_domain c.loop hx) ht
  rw [e, neg_one_smul] at h
  exact h

/-- The velocity of a loop is periodic. -/
theorem velocity_add_one (c : MarkedCurve I S M) (hc : c.loop = true) (t : ℝ) :
    velocity c (t + 1) = velocity c t := by
  have hd : MarkedCurve.domain c.loop = univ := by simp [MarkedCurve.domain, hc]
  have h := mfderivWithin_comp_affine c (f := c.toFun) 1 1
    (funext fun x => by rw [one_mul, curve_periodic c hc x]) (fun x _ => by rw [hd]; trivial)
    (show t ∈ MarkedCurve.domain c.loop by rw [hd]; trivial)
  rw [one_mul, one_smul] at h
  exact h.symm

/-- The parameter at which a curve passes the point which the curve run backwards passes at `t`. -/
def back (loop : Bool) (t : ℝ) : ℝ := if loop = true ∧ t = 0 then 0 else 1 - t

/-- The parameters of a curve are preserved. -/
theorem back_mem {loop : Bool} {t : ℝ} (ht : t ∈ MarkedCurve.params loop) :
    back loop t ∈ MarkedCurve.params loop := by
  cases loop
  · have h : t ∈ Icc (0 : ℝ) 1 := ht
    show back false t ∈ Icc (0 : ℝ) 1
    simp only [back, Bool.false_eq_true, false_and, if_false]
    exact ⟨by linarith [h.2], by linarith [h.1]⟩
  · have h : t ∈ Ico (0 : ℝ) 1 := ht
    show back true t ∈ Ico (0 : ℝ) 1
    by_cases h0 : t = 0
    · simp [back, h0]
    · simp only [back, h0, and_false, if_false]
      exact ⟨by linarith [h.2], by linarith [lt_of_le_of_ne h.1 (Ne.symm h0)]⟩

/-- Running backwards twice gives the parameter back. -/
theorem back_back {loop : Bool} {t : ℝ} (ht : t ∈ MarkedCurve.params loop) :
    back loop (back loop t) = t := by
  cases loop
  · simp [back]
  · have h : t ∈ Ico (0 : ℝ) 1 := ht
    by_cases h0 : t = 0
    · simp [back, h0]
    · have h1 : 1 - t ≠ 0 := by linarith [h.2]
      simp [back, h0, h1]

/-- The curve run backwards passes the same points. -/
theorem toFun_back (c : MarkedCurve I S M) (t : ℝ) :
    c.toFun (back c.loop t) = (reverse c).toFun t := by
  unfold back
  split_ifs with h
  · show c.toFun 0 = c.toFun (1 - t)
    rw [h.2, sub_zero]
    have := curve_periodic c h.1 0
    rw [zero_add] at this
    exact this.symm
  · rfl

/-- The curve run backwards leaves a marked point along the same vector, and passes another point
along the opposite vector. -/
theorem outward_reverse (c : MarkedCurve I S M) {t : ℝ} (ht : t ∈ MarkedCurve.params c.loop) :
    (reverse c).outward t = c.outward (back c.loop t) ∨
      ((reverse c).outward t = -c.outward (back c.loop t) ∧ (reverse c).toFun t ∉ M) := by
  have hout : ∀ (d : MarkedCurve I S M) (u : ℝ),
      d.outward u = if u = 1 then -velocity d u else velocity d u := fun _ _ => rfl
  have hsub : t ∈ MarkedCurve.domain c.loop := by
    revert ht
    cases c.loop
    · exact fun ht => ht
    · exact fun _ => by simp [MarkedCurve.domain]
  rw [hout, hout, velocity_reverse c hsub]
  cases hl : c.loop
  · rw [hl] at ht
    have h : t ∈ Icc (0 : ℝ) 1 := ht
    have hb : back false t = 1 - t := by simp [back]
    rw [hb]
    by_cases h1 : t = 1
    · left
      simp [h1]
    by_cases h0 : t = 0
    · left
      simp [h0]
    · right
      have h1' : 1 - t ≠ 1 := by
        intro e
        exact h0 (by linarith)
      refine ⟨by rw [if_neg h1, if_neg h1'], ?_⟩
      exact curve_notMem_marked c (1 - t) (Or.inr
        ⟨by linarith [lt_of_le_of_ne h.2 h1], by linarith [lt_of_le_of_ne h.1 (Ne.symm h0)]⟩)
  · rw [hl] at ht
    have h : t ∈ Ico (0 : ℝ) 1 := ht
    right
    refine ⟨?_, curve_notMem_marked c (1 - t) (Or.inl hl)⟩
    rw [if_neg h.2.ne]
    by_cases h0 : t = 0
    · have hb : back true t = 0 := by simp [back, h0]
      have := velocity_add_one c hl 0
      rw [zero_add] at this
      rw [hb, if_neg zero_ne_one, h0, sub_zero, this]
    · have hb : back true t = 1 - t := by simp [back, h0]
      have h1' : 1 - t ≠ 1 := by
        intro e
        exact h0 (by linarith)
      rw [hb, if_neg h1']

/-- **Directions of curves do not matter.** A family of curves stays transverse when some of them
are run backwards. -/
theorem isTransverseMulticurve_map_reverse {ι : Type*} [Fintype ι] {c : ι → MarkedCurve I S M}
    (h : IsTransverseMulticurve (Finset.univ.val.map c)) {c' : ι → MarkedCurve I S M}
    (hc : ∀ i, c' i = c i ∨ c' i = reverse (c i)) :
    IsTransverseMulticurve (Finset.univ.val.map c') := by
  classical
  rw [isTransverseMulticurve_map_iff] at h ⊢
  let φ : ι × ℝ → ι × ℝ := fun a => (a.1, if c' a.1 = c a.1 then a.2 else back (c a.1).loop a.2)
  have hl : ∀ i, (c' i).loop = (c i).loop := fun i => by
    rcases hc i with e | e <;> (rw [e]; try rfl)
  have hφ : ∀ p, MapsTo φ (strands c' p) (strands c p) := by
    rintro p ⟨i, t⟩ ⟨ht, hp⟩
    by_cases e : c' i = c i
    · simp only [φ, e, if_true]
      simp only [e] at ht hp
      exact ⟨ht, hp⟩
    · have e' := (hc i).resolve_left e
      simp only [φ, e, if_false]
      simp only [hl] at ht
      simp only [e'] at hp
      exact ⟨back_mem ht, by rw [toFun_back]; exact hp⟩
  have hinj : ∀ p, InjOn φ (strands c' p) := by
    rintro p ⟨i, t⟩ ⟨ht, -⟩ ⟨j, u⟩ ⟨hu, -⟩ hab
    obtain rfl : i = j := congrArg Prod.fst hab
    have h2 := congrArg Prod.snd hab
    simp only [hl] at ht hu
    by_cases e : c' i = c i
    · simp only [φ, e, if_true] at h2
      rw [h2]
    · simp only [φ, e, if_false] at h2
      rw [← back_back ht, h2, back_back hu]
  have hout : ∀ p, ∀ a ∈ strands c' p,
      (c' a.1).outward a.2 = (c (φ a).1).outward (φ a).2 ∨
        ((c' a.1).outward a.2 = -(c (φ a).1).outward (φ a).2 ∧ p ∉ M) := by
    rintro p ⟨i, t⟩ ⟨ht, hp⟩
    by_cases e : c' i = c i
    · left
      simp only [φ, e, if_true]
    · have e' := (hc i).resolve_left e
      simp only [hl] at ht
      simp only [φ, e, if_false]
      simp only [e'] at hp ⊢
      rw [← hp]
      exact outward_reverse (c i) ht
  refine fun p => ⟨fun a ha b hb hab => ?_, fun hp => ?_⟩
  · have hd := (h p).1 (φ a) (hφ p ha) (φ b) (hφ p hb) fun e => hab (hinj p ha hb e)
    refine ⟨fun hp => ?_, fun hp => ?_⟩
    · have ea := (hout p a ha).resolve_right fun h => h.2 hp
      have eb := (hout p b hb).resolve_right fun h => h.2 hp
      rw [ea, eb]
      exact hd.1 hp
    · have hs : ∀ a ∈ strands c' p, Submodule.span ℝ {(c' a.1).outward a.2} =
          Submodule.span ℝ {(c (φ a).1).outward (φ a).2} := fun a ha => by
        rcases hout p a ha with e | ⟨e, -⟩ <;> rw [e]
        rw [← neg_singleton, Submodule.span_neg]
      rw [hs a ha, hs b hb]
      exact hd.2 hp
  · exact (encard_le_encard_of_injOn (hφ p) (hinj p)).trans ((h p).2 hp)

open Classical in
/-- Isotopy with the final curves given as curves, run forwards or backwards. -/
theorem isIsotopic_iff {X Y : TransverseMulticurve I M} : X.IsIsotopic Y ↔
    ∃ (e : X.curves ≃ Y.curves) (F : X.curves → unitInterval → MarkedCurve I S M),
      (∀ x, MarkedCurve.IsRegularHomotopy (F x) ∧ F x 0 = x.1 ∧
        (F x 1 = (e x).1 ∨ F x 1 = reverse (e x).1)) ∧
      ∀ s, IsTransverseMulticurve (Finset.univ.val.map fun x => F x s) := by
  refine exists_congr fun e => exists_congr fun F => and_congr_left fun _ => forall_congr' fun x =>
    and_congr_right fun _ => and_congr_right fun _ => or_congr ?_ ?_
  · exact ⟨curve_eq_of_toFun_eq, fun h => by rw [h]⟩
  · exact ⟨fun h => curve_eq_of_toFun_eq (d := reverse (e x).1) h, fun h => by rw [h]; rfl⟩

open Classical in
/-- **Isotopy is an equivalence relation.** -/
theorem isIsotopic_equivalence :
    Equivalence (IsIsotopic : TransverseMulticurve I M → TransverseMulticurve I M → Prop) := by
  refine ⟨fun X => ?_, fun {X Y} h => ?_, fun {X Y Z} h h' => ?_⟩
  · refine isIsotopic_iff.2 ⟨Equiv.refl _, fun x _ => x.1,
      fun x => ⟨isRegularHomotopy_const _, rfl, Or.inl rfl⟩, fun _ => ?_⟩
    rw [Multiset.map_univ_coe]
    exact X.transverse
  · obtain ⟨e, F, hF, ht⟩ := isIsotopic_iff.1 h
    let back : X.curves → Prop := fun x => F x 1 ≠ (e x).1
    refine isIsotopic_iff.2 ⟨e.symm, fun y s => if back (e.symm y)
      then reverse (F (e.symm y) (unitInterval.symm s)) else F (e.symm y) (unitInterval.symm s), fun y => ?_, fun s => ?_⟩
    · have hy := hF (e.symm y)
      rw [e.apply_symm_apply] at hy
      by_cases hb : back (e.symm y)
      · have hb' : F (e.symm y) 1 ≠ y.1 := by
          have := hb
          simp only [back, e.apply_symm_apply] at this
          exact this
        simp only [hb, if_true, unitInterval.symm_zero, unitInterval.symm_one]
        exact ⟨isRegularHomotopy_reverse (isRegularHomotopy_symm hy.1),
          by rw [hy.2.2.resolve_left hb', reverse_reverse], Or.inr (by rw [hy.2.1])⟩
      · have hb' : F (e.symm y) 1 = y.1 := by
          have := not_not.1 hb
          rw [e.apply_symm_apply] at this
          exact this
        simp only [hb, if_false, unitInterval.symm_zero, unitInterval.symm_one]
        exact ⟨isRegularHomotopy_symm hy.1, hb', Or.inl hy.2.1⟩
    · refine isTransverseMulticurve_map_reverse
        (c := fun y => F (e.symm y) (unitInterval.symm s)) ?_ fun y => ?_
      · have := ht (unitInterval.symm s)
        rw [← Multiset.map_univ_val_equiv e.symm, Multiset.map_map] at this
        exact this
      · by_cases hb : back (e.symm y) <;> simp [hb]
  · obtain ⟨e, F, hF, ht⟩ := isIsotopic_iff.1 h
    obtain ⟨e', F', hF', ht'⟩ := isIsotopic_iff.1 h'
    let G : X.curves → unitInterval → MarkedCurve I S M := fun x s =>
      if F x 1 = (e x).1 then F' (e x) s else reverse (F' (e x) s)
    have hG : ∀ x, MarkedCurve.IsRegularHomotopy (G x) ∧ F x 1 = G x 0 ∧
        (G x 1 = (e' (e x)).1 ∨ G x 1 = reverse (e' (e x)).1) := fun x => by
      by_cases hx : F x 1 = (e x).1
      · simp only [G, hx, if_true]
        exact ⟨(hF' (e x)).1, (hF' (e x)).2.1.symm, (hF' (e x)).2.2⟩
      · simp only [G, hx, if_false]
        refine ⟨isRegularHomotopy_reverse (hF' (e x)).1, ?_, ?_⟩
        · rw [(hF' (e x)).2.1]
          exact (hF x).2.2.resolve_left hx
        · rcases (hF' (e x)).2.2 with h1 | h1
          · exact Or.inr (by rw [h1])
          · exact Or.inl (by rw [h1, reverse_reverse])
    refine isIsotopic_iff.2 ⟨e.trans e', fun x => concatFamily (F x) (G x), fun x =>
      ⟨isRegularHomotopy_concatFamily (hF x).1 (hG x).1 (hG x).2.1,
        (concatFamily_zero _ _).trans (hF x).2.1, (hG x).2.2.imp (concatFamily_one _ _).trans
          (concatFamily_one _ _).trans⟩,
      fun s => ?_⟩
    unfold concatFamily
    by_cases hs : (s : ℝ) ≤ 1 / 2
    · simp only [hs, if_true]
      exact ht _
    · simp only [hs, if_false]
      refine isTransverseMulticurve_map_reverse (c := fun x => F' (e x)
        (projIcc 0 1 zero_le_one (Real.smoothTransition (4 * s - 3)))) ?_ fun x => ?_
      · have := ht' (projIcc 0 1 zero_le_one (Real.smoothTransition (4 * s - 3)))
        rw [← Multiset.map_univ_val_equiv e, Multiset.map_map] at this
        exact this
      · by_cases hx : F x 1 = (e x).1 <;> simp [G, hx]

open Classical in
/-- Isotopic transverse multicurves are homotopic curve by curve. -/
theorem homotopicMulticurves_of_isIsotopic {X Y : TransverseMulticurve I M} (h : X.IsIsotopic Y) :
    HomotopicMulticurves X.curves Y.curves := by
  obtain ⟨e, F, hF, -⟩ := h
  exact ⟨e, fun x => ⟨F x, (hF x).1, (hF x).2.1, (hF x).2.2⟩⟩

/-- The transverse multicurve under a link. -/
def underlying (X : MulticurveLink I M) : TransverseMulticurve I M := ⟨X.curves, X.transverse⟩

/-- **Links**: homotopic links have isotopic transverse multicurves. -/
theorem isIsotopic_underlying {X Y : MulticurveLink I M} (h : X.Homotopic Y) :
    (underlying X).IsIsotopic (underlying Y) := by
  obtain ⟨e, F, rev, hF, ht, -⟩ := h
  refine ⟨e, F, fun x => ⟨(hF x).1, (hF x).2.1, ?_⟩, ht⟩
  have h := (hF x).2.2
  cases hr : rev x <;> simp only [hr, MulticurveLink.revParam, if_true, if_false,
    Bool.false_eq_true] at h
  · exact Or.inl h
  · exact Or.inr h

/-- **Links**: one link on top of another lies over the union of their multicurves. -/
theorem isUnion_underlying {X Y Z : MulticurveLink I M} (h : X.IsSuperposition Y Z) :
    IsUnion (underlying X) (underlying Y) (underlying Z) := h.1

/-- Every point of a curve, the ends of arcs included, lies on the drawing. -/
theorem toFun_mem_drawing {X : TransverseMulticurve I M} {c : MarkedCurve I S M}
    (hc : c ∈ X.curves) (t : ℝ) : c.toFun t ∈ X.drawing :=
  mem_iUnion₂_of_mem hc (mem_range_self t)

/-- The drawing of a union is the union of the drawings. -/
theorem drawing_eq_of_isUnion {X Y Z : TransverseMulticurve I M} (h : IsUnion X Y Z) :
    Z.drawing = X.drawing ∪ Y.drawing := by
  have h' : Z.curves = X.curves + Y.curves := h
  ext p
  simp only [drawing, h', Multiset.mem_add, mem_iUnion, exists_prop, mem_union, or_and_right,
    exists_or]

/-- The drawing is a compact subset of the surface. -/
theorem isCompact_drawing (X : TransverseMulticurve I M) : IsCompact X.drawing := by
  classical
  have h : X.drawing = ⋃ c ∈ X.curves.toFinset, range c.toFun := by simp [drawing]
  rw [h]
  exact X.curves.toFinset.isCompact_biUnion fun c _ => isCompact_range_toFun c

/-- **A strand is not transverse to its copy**: only the empty multicurve has a union with
itself. -/
theorem curves_eq_zero_of_isUnion_self {X Z : TransverseMulticurve I M} (h : IsUnion X X Z) :
    X.curves = 0 := by
  classical
  refine Multiset.eq_zero_of_forall_notMem fun c hc => ?_
  have h' : Z.curves = X.curves + X.curves := h
  obtain ⟨x, y, hxy, hx, hy⟩ := PlaneMarkedCurve.exists_ne_coe_eq (a := c) (m := Z.curves) (by
    rw [h', Multiset.count_add]
    have := Multiset.one_le_count_iff_mem.2 hc
    omega)
  have hp : (1 / 2 : ℝ) ∈ MarkedCurve.params c.loop := by
    cases c.loop
    · exact (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1)
    · exact (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Ico (0 : ℝ) 1)
  refine ((Z.transverse (c.toFun (1 / 2))).1 (x, 1 / 2) ⟨by rw [hx]; exact hp, by rw [hx]⟩
    (y, 1 / 2) ⟨by rw [hy]; exact hp, by rw [hy]⟩ fun e => hxy (congrArg Prod.fst e)).2
    (curve_notMem_marked c _ (Or.inr ⟨by norm_num, by norm_num⟩)) ?_
  simp only [hx, hy]

/-- **A part of a transverse multicurve is transverse.** -/
theorem isTransverseMulticurve_of_le {X Y : Multiset (MarkedCurve I S M)} (h : X ≤ Y)
    (hY : IsTransverseMulticurve Y) : IsTransverseMulticurve X := by
  classical
  intro p
  let f : X × ℝ → Y × ℝ := fun a =>
    (⟨a.1.1, Fin.castLE (Multiset.count_le_of_le _ h) a.1.2⟩, a.2)
  have hf : Function.Injective f := by
    rintro ⟨⟨c, i⟩, t⟩ ⟨⟨d, j⟩, u⟩ e
    have e1 : c = d := congrArg (fun a => a.1.1) e
    subst e1
    have e2 : (i : ℕ) = j := congrArg (fun a => (a.1.2 : ℕ)) e
    have e3 : t = u := congrArg Prod.snd e
    rw [Fin.ext e2, e3]
  have hmem : MapsTo f (multicurveStrands X p) (multicurveStrands Y p) := fun a ha => ha
  exact ⟨fun a ha b hb hab => (hY p).1 (f a) (hmem ha) (f b) (hmem hb) (hf.ne hab),
    fun hp => (encard_le_encard_of_injOn hmem hf.injOn).trans ((hY p).2 hp)⟩

end General

section Plane

open SwappedEnds MulticurveLinkSanity

attribute [local instance] Complex.finrank_real_complex_fact

/-- During a homotopy of arcs of the plane the direction at the initial end moves continuously. -/
theorem continuous_outward_zero {M : Set ℂ} {F : unitInterval → MarkedCurve 𝓘(ℝ, ℂ) ℂ M}
    (hF : MarkedCurve.IsRegularHomotopy F) (hl : (F 0).loop = false) :
    Continuous fun s => (F s).outward 0 := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  let G : ℝ × ℝ → ℂ := fun p => (F (projIcc 0 1 zero_le_one p.1)).toFun p.2
  have hG : ContDiffOn ℝ ∞ G (Icc 0 1 ×ˢ Icc 0 1) := by
    have h := contMDiffOn_iff_contDiffOn.1 hF.2.1
    rwa [hl, PlaneMarkedCurve.domain_false] at h
  have hu : UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one)
  have heq : ∀ s : unitInterval, (F s).outward 0 =
      fderivWithin ℝ G (Icc 0 1 ×ˢ Icc 0 1) ((s : ℝ), 0) (0, 1) := by
    intro s
    rw [(velocity_eq ((hF.1 s).trans hl) (Or.inl rfl)).1, if_neg zero_ne_one, one_smul]
    have hs : (fun u => G ((s : ℝ), u)) = (F s).toFun := by
      funext u
      simp only [G, projIcc_val]
    rw [← hs]
    exact (((hG ((s : ℝ), 0) ⟨s.2, h0⟩).differentiableWithinAt (by simp)).hasFDerivWithinAt
      |>.comp_hasDerivWithinAt 0 ((hasDerivAt_const 0 (s : ℝ)).prodMk
        (hasDerivAt_id' 0)).hasDerivWithinAt fun u hu => ⟨s.2, hu⟩).derivWithin
      (uniqueDiffOn_Icc zero_lt_one 0 h0)
  simp only [heq]
  exact ((hG.continuousOn_fderivWithin hu (by simp)).comp_continuous
    (f := fun s : unitInterval => ((s : ℝ), (0 : ℝ)))
    (continuous_subtype_val.prodMk continuous_const) fun s => ⟨s.2, h0⟩).clm_apply continuous_const

/-- The two arcs from `0` to `1 + i` and to `1 - i`, bent by the number `r`. -/
def bentPair (r : ℝ) (hr : r < 1 / 2 ∨ r = 1) : TransverseMulticurve 𝓘(ℝ, ℂ) swapMarked :=
  ⟨{swapArc r true, swapArc r false}, transverse_swap hr⟩

open Classical in
/-- **Crossings are not created.** Two arcs which meet only at their common end are not isotopic to
two arcs with the same ends which leave it in the reverse order and cross once. -/
theorem not_isIsotopic_bentPair (h₀ h₁) : ¬(bentPair 0 h₀).IsIsotopic (bentPair 1 h₁) := by
  intro h
  obtain ⟨e, F, hF, ht⟩ := isIsotopic_iff.1 h
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hmem : ∀ b, ∃ z : (bentPair 0 h₀).curves, z.1 = swapArc 0 b := fun b =>
    PlaneMarkedCurve.exists_coe_eq (show swapArc 0 b ∈ ({swapArc 0 true, swapArc 0 false} :
      Multiset (MarkedCurve 𝓘(ℝ, ℂ) ℂ swapMarked)) by cases b <;> simp)
  choose z hz using hmem
  have hend : ∀ b s, (F (z b) s).loop = false ∧ (F (z b) s).toFun 0 = 0 ∧
      (F (z b) s).toFun 1 = 1 + (endSide b : ℂ) * Complex.I := fun b s => by
    have h1 := (hF (z b)).1
    have h2 : F (z b) 0 = swapArc 0 b := (hF (z b)).2.1.trans (hz b)
    have h3 := h1.2.2 (by rw [h2]; rfl) s
    rw [h2, (swapArc_ends 0 b).1, (swapArc_ends 0 b).2] at h3
    exact ⟨(h1.1 s).trans (by rw [h2]; rfl), h3⟩
  have hlast : ∀ b, F (z b) 1 = swapArc 1 b := fun b => by
    obtain ⟨b', hb'⟩ : ∃ b', (e (z b)).1 = swapArc 1 b' := by
      have : (e (z b)).1 ∈ ({swapArc 1 true, swapArc 1 false} :
        Multiset (MarkedCurve 𝓘(ℝ, ℂ) ℂ swapMarked)) := Multiset.coe_mem
      rcases Multiset.mem_cons.1 this with h | h
      · exact ⟨true, h⟩
      · exact ⟨false, Multiset.mem_singleton.1 h⟩
    have h1 := (hend b 1).2
    rcases (hF (z b)).2.2 with h2 | h2 <;> rw [h2, hb'] at h1
    · rw [(swapArc_ends 1 b').2] at h1
      obtain rfl : b' = b := by
        have := congrArg Complex.im h1.2
        cases b <;> cases b' <;> first | rfl | (norm_num [endSide] at this)
      rw [h2, hb']
    · have h3 : (swapArc 1 b').toFun (1 - 0) = 0 := h1.1
      rw [sub_zero, (swapArc_ends 1 b').2] at h3
      have := congrArg Complex.re h3
      simp at this
  let D : unitInterval → ℝ := fun s =>
    endAngle ((F (z true) s).outward 0) - endAngle ((F (z false) s).outward 0)
  have hpos : ∀ b s, (F (z b) s).outward 0 ≠ 0 ∧ 0 ≤ ((F (z b) s).outward 0).re := fun b s =>
    re_outward_nonneg (hend b s).1 (Or.inl rfl) (hend b s).2.1
  have hD : Continuous D := by
    have hA : ∀ b, Continuous fun s => endAngle ((F (z b) s).outward 0) := fun b =>
      have hc := continuous_outward_zero (hF (z b)).1 (hend b 0).1
      (Complex.continuous_im.comp hc).div hc.norm fun s => norm_ne_zero_iff.2 (hpos b s).1
    exact (hA true).sub (hA false)
  have him : ∀ b (r : ℝ), ((swapArc r b).outward 0).im = endSide b * (1 - 2 * r) := fun b r => by
    rw [outward_swapArc _ _ h0, if_neg zero_ne_one]
    simp
  have hD0 : 0 < D 0 := by
    have h1 : ∀ b, F (z b) 0 = swapArc 0 b := fun b => (hF (z b)).2.1.trans (hz b)
    have hp : 0 < endAngle ((F (z true) 0).outward 0) :=
      div_pos (by rw [h1, him]; norm_num [endSide]) (norm_pos_iff.2 (hpos true 0).1)
    have hn : endAngle ((F (z false) 0).outward 0) < 0 :=
      div_neg_of_neg_of_pos (by rw [h1, him]; norm_num [endSide]) (norm_pos_iff.2 (hpos false 0).1)
    exact sub_pos.2 (hn.trans hp)
  have hD1 : D 1 < 0 := by
    have hn : endAngle ((F (z true) 1).outward 0) < 0 :=
      div_neg_of_neg_of_pos (by rw [hlast, him]; norm_num [endSide]) (norm_pos_iff.2 (hpos true 1).1)
    have hp : 0 < endAngle ((F (z false) 1).outward 0) :=
      div_pos (by rw [hlast, him]; norm_num [endSide]) (norm_pos_iff.2 (hpos false 1).1)
    exact sub_neg.2 (hn.trans hp)
  obtain ⟨s, hs⟩ := intermediate_value_univ 1 0 hD ⟨hD1.le, hD0.le⟩
  have hne : z true ≠ z false := fun e => swapArc_ne 0 ((hz true).symm.trans (e ▸ hz false))
  have hstr : ∀ b, (z b, (0 : ℝ)) ∈ strands (fun x => F x s) (0 : ℂ) := fun b =>
    ⟨by rw [(hend b s).1]; exact h0, (hend b s).2.1⟩
  exact (((isTransverseMulticurve_map_iff _).1 (ht s) 0).1 _ (hstr true) _
    (hstr false) fun e => hne (congrArg Prod.fst e)).1 (Or.inl le_rfl)
    (sameRay_of_endAngle_eq (hpos true s).2 (hpos false s).2 (hpos true s).1 (hpos false s).1
      (sub_eq_zero.1 hs))

/-- **Moving a multicurve**: the two arcs may be bent as long as they do not become tangent at
their common end. -/
theorem isIsotopic_bentPair : (bentPair 0 (Or.inl (by norm_num))).IsIsotopic
    (bentPair (1 / 4) (Or.inl (by norm_num))) := by
  obtain ⟨X, Y, hX, hY, h⟩ := exists_homotopic_moving
  have eX : underlying X = bentPair 0 (Or.inl (by norm_num)) := by
    cases X; cases hX; rfl
  have eY : underlying Y = bentPair (1 / 4) (Or.inl (by norm_num)) := by
    cases Y; cases hY; rfl
  exact eX ▸ eY ▸ isIsotopic_underlying h

open CrossArcs in
/-- **No orientation**: an arc is isotopic to the same arc run backwards. -/
theorem isIsotopic_of_backwards {X Y : TransverseMulticurve 𝓘(ℝ, ℂ) crossᶜ}
    (hX : X.curves = {crossArc 1 (Or.inl rfl)})
    (hY : Y.curves = {crossArc (-1) (Or.inr (Or.inl rfl))}) : X.IsIsotopic Y := by
  classical
  obtain ⟨X, hX'⟩ := X
  obtain ⟨Y, hY'⟩ := Y
  subst hX hY
  let e : ({crossArc 1 (Or.inl rfl)} : Multiset (MarkedCurve 𝓘(ℝ, ℂ) ℂ crossᶜ)) ≃
      ({crossArc (-1) (Or.inr (Or.inl rfl))} : Multiset (MarkedCurve 𝓘(ℝ, ℂ) ℂ crossᶜ)) :=
    Fintype.equivOfCardEq (by simp)
  refine isIsotopic_iff.2 ⟨e, fun x _ => x.1,
    fun x => ⟨isRegularHomotopy_const _, rfl, Or.inr (curve_eq_of_toFun_eq (funext fun t => ?_))⟩,
    fun _ => by rw [Multiset.map_univ_coe]; exact hX'⟩
  show x.1.toFun t = (e x).1.toFun (1 - t)
  rw [Multiset.mem_singleton.1 (Multiset.coe_mem (x := x)),
    Multiset.mem_singleton.1 (Multiset.coe_mem (x := e x))]
  simp only [crossArc, PlaneMarkedCurve.arc_toFun, PlaneMarkedCurve.projIcc_one_sub,
    Complex.ofRealCLM_apply]
  push_cast
  ring

/-- **Non-example**: two arcs which leave a marked point along one ray are not transverse. -/
theorem curves_ne_tangent (X : TransverseMulticurve 𝓘(ℝ, ℂ) swapMarked) :
    X.curves ≠ {swapArc (1 / 2) true, swapArc (1 / 2) false} := by
  classical
  intro hX
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hmem : ∀ first, ∃ z : X.curves, z.1 = swapArc (1 / 2) first := fun first =>
    PlaneMarkedCurve.exists_coe_eq (by rw [hX]; cases first <;> simp)
  obtain ⟨x, hx⟩ := hmem true
  obtain ⟨y, hy⟩ := hmem false
  refine ((X.transverse 0).1 (x, 0)
    ⟨by rw [hx]; exact h0, by rw [hx]; exact (swapArc_ends _ _).1⟩ (y, 0)
    ⟨by rw [hy]; exact h0, by rw [hy]; exact (swapArc_ends _ _).1⟩
    fun e => swapArc_ne (1 / 2) (hx.symm.trans ((congrArg (fun a => a.1.1) e).trans hy))).1
      (Or.inl le_rfl) ?_
  show SameRay ℝ (x.1.outward 0) (y.1.outward 0)
  rw [hx, hy, outward_swapArc _ _ h0, outward_swapArc _ _ h0]
  norm_num
  exact SameRay.refl _

/-- **Non-example**: three segments through one point which is not marked are not transverse,
although any two of them cross there. -/
theorem curves_ne_star (X : TransverseMulticurve 𝓘(ℝ, ℂ) ThreeSegments.starMarked) :
    X.curves ≠ {ThreeSegments.starArc 0, ThreeSegments.starArc 1, ThreeSegments.starArc 2} := by
  classical
  intro hX
  have hp : (0 : ℂ) ∉ ThreeSegments.starMarked := by
    rintro (⟨k, h⟩ | ⟨k, h⟩) <;> fin_cases k <;>
      simp [ThreeSegments.starTip, Complex.ext_iff] at h
  have hmem : ∀ k : Fin 3, ∃ z : X.curves, z.1 = ThreeSegments.starArc k := fun k =>
    PlaneMarkedCurve.exists_coe_eq (by rw [hX]; fin_cases k <;> simp)
  choose z hz using hmem
  have hf : Function.Injective fun k => (z k, (1 / 2 : ℝ)) := fun j k h => by
    have hzz : z j = z k := congrArg Prod.fst h
    have hjk : ThreeSegments.starArc j = ThreeSegments.starArc k :=
      (hz j).symm.trans (hzz ▸ hz k)
    have h1 := congrArg (fun c => MarkedCurve.toFun c 1) hjk
    simp only [ThreeSegments.starArc_apply _ (right_mem_Icc.2 zero_le_one)] at h1
    fin_cases j <;> fin_cases k <;> first | rfl | (norm_num [ThreeSegments.starTip,
      Complex.ext_iff] at h1)
  have hsub : (range fun k => (z k, (1 / 2 : ℝ))) ⊆ multicurveStrands X.curves (0 : ℂ) := by
    rintro _ ⟨k, rfl⟩
    exact ⟨by rw [hz k]; exact (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1),
      by rw [hz k]; exact ThreeSegments.starArc_half k⟩
  have h := (encard_le_encard hsub).trans ((X.transverse 0).2 hp)
  rw [← image_univ, hf.injOn.encard_image, encard_univ, ENat.card_eq_coe_fintype_card,
    Fintype.card_fin] at h
  norm_num at h

end Plane

section Square

open SquareArcModel MulticurveLinkSanity

attribute [local instance] fact_finrank_square

open Classical in
/-- **A marked surface of the source.** The square is compact and the midpoints of its sides are
four marked points on its boundary.  Each middle segment is a transverse multicurve, and the two
have a union: a transverse multicurve whose drawing is the pair of segments, with two strands at
the centre. -/
theorem exists_isUnion_middleArc :
    sides.Finite ∧ sides ⊆ sqModel.boundary Square ∧
      ∃ X Y Z : TransverseMulticurve sqModel sides, X.curves = {middleArc true} ∧
        Y.curves = {middleArc false} ∧ IsUnion X Y Z ∧
        Z.drawing = range (middle true) ∪ range (middle false) ∧
        (multicurveStrands Z.curves (mid, mid)).encard = 2 := by
  obtain ⟨hfin, hbd, -, X, a, b, ha, hb, hac, hbc, -⟩ := exists_square_link
  have hne : middleArc true ≠ middleArc false := fun e => by
    have h := congrArg (fun c : MarkedCurve sqModel Square sides => incl (c.toFun 0)) e
    change incl (middle true 0) = incl (middle false 0) at h
    rw [incl_middle _ (left_mem_Icc.2 zero_le_one), incl_middle _ (left_mem_Icc.2 zero_le_one)] at h
    simp [direction] at h
  have hm : ∀ c, middleArc c ∈ X.curves := fun c => by
    cases c
    · exact hbc ▸ Multiset.coe_mem
    · exact hac ▸ Multiset.coe_mem
  have hle : ({middleArc true} : Multiset (MarkedCurve sqModel Square sides)) + {middleArc false} ≤
      X.curves := by
    refine (Multiset.le_iff_subset ?_).2 fun c hc => ?_
    · exact Multiset.nodup_add.2 ⟨Multiset.nodup_singleton _, Multiset.nodup_singleton _, by
        simpa using hne.symm⟩
    · rcases Multiset.mem_add.1 hc with h | h <;> rw [Multiset.mem_singleton.1 h] <;> exact hm _
  have hZ := isTransverseMulticurve_of_le hle X.transverse
  let Z : TransverseMulticurve sqModel sides := ⟨_, hZ⟩
  refine ⟨hfin, hbd, ⟨_, isTransverseMulticurve_of_le (Multiset.le_add_right _ _) hZ⟩,
    ⟨_, isTransverseMulticurve_of_le (Multiset.le_add_left _ _) hZ⟩, Z, rfl, rfl, rfl, ?_, ?_⟩
  · simp only [drawing, Z, Multiset.mem_add, Multiset.mem_singleton, iUnion_iUnion_eq_or_left,
      iUnion_iUnion_eq_left]
    rfl
  · have hs : ∀ c, ∃ z : Z.curves, z.1 = middleArc c := fun c =>
      PlaneMarkedCurve.exists_coe_eq (by cases c <;> simp [Z])
    choose z hz using hs
    have hh : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hmid : ∀ c, middle c (1 / 2) = (mid, mid) := fun c => by
      have h := incl_middle c hh
      rw [show (2 * (1 / 2 : ℝ) - 1) = 0 by norm_num, zero_smul] at h
      exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
    have hp : (mid, mid) ∉ sides :=
      hmid true ▸ middle_notMem_sides true ⟨by norm_num, by norm_num⟩
    have hsub : ({(z true, (1 / 2 : ℝ)), (z false, (1 / 2 : ℝ))} : Set (Z.curves × ℝ)) ⊆
        multicurveStrands Z.curves (mid, mid) := by
      rintro _ (rfl | rfl)
      · exact ⟨by rw [hz]; exact hh, by rw [hz]; exact hmid true⟩
      · exact ⟨by rw [hz]; exact hh, by rw [hz]; exact hmid false⟩
    refine le_antisymm ((hZ _).2 hp)
      (le_trans (le_of_eq (encard_pair fun e => hne ?_).symm) (encard_le_encard hsub))
    exact (hz true).symm.trans ((congrArg (fun a => a.1.1) e).trans (hz false))

end Square

end

end Published2.TransverseMulticurveSanity
