import Canon.TangleGeneral.Higher.Proofs.Birth.RowGap
import Canon.TangleGeneral.Higher.Proofs.Birth.StarKeep

/-!
# Narrowing the rows about centres

The intervals of the rows of a family shrink at a rate about centres which keep a gap from them,
the points of the family staying.  When the family is cut submersively in each row further than
the rate times the gap from the centre, so are the narrowed intervals, and the narrowed boxes
hold every point of the fold, as no cut before the last time is submersive there.  So narrowing
keeps the fold and with it the stars.

## Main definitions

* `TangleGeneral.Higher.narrowIntervals p I`: the intervals with those of the rows narrowed.
* `TangleGeneral.Higher.IsNarrowing p σ c g R`: centres, gaps and rates which allow it.
* `TangleGeneral.Higher.IsNarrowing.narrowed`: the narrowed family.

## Main results

* `TangleGeneral.Higher.IsNarrowing.mem_boxFamily_of_isFoldTangent`: **the fold stays.**
* `TangleGeneral.Higher.IsNarrowing.isStarMember_narrowed`: stars are kept.
-/

open Set HigherBord
open TangleGeneral.Labels (LabelledSimplex pathStart)
open TangleGeneral.Continuous

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n l m : ℕ} {K : Fin (k + (n + 1)) → ℕ} {p : Fin (n + 1)}

section Intervals

variable (p) (I : ∀ i, IntSimplex (K i) l) {c : ExtSimplex l → Fin (k + (n + 1)) → ℝ}
  {R : ExtSimplex l → ℝ} (hc : ∀ i, ExtSimplex.IsSmooth fun s ↦ c s i)
  (hR : ExtSimplex.IsSmooth R) (hpos : ∀ s, 0 < R s)

/-- **The intervals with those of the rows narrowed** about centres at a rate. -/
def narrowIntervals : ∀ i, IntSimplex (K i) l := fun i ↦
  if IsNarrowRow k n p i then shrinkTimes (I i) (fun s ↦ c s i) R (hc i) hR hpos else I i

/-- The narrowed intervals. -/
theorem narrowIntervals_of_mem {i : Fin (k + (n + 1))} (hi : IsNarrowRow k n p i)
    (j : Fin (K i + 1)) (s : ExtSimplex l) :
    (narrowIntervals p I hc hR hpos i).a j s = c s i + R s * ((I i).a j s - c s i) ∧
      (narrowIntervals p I hc hR hpos i).b j s = c s i + R s * ((I i).b j s - c s i) := by
  rw [narrowIntervals, if_pos hi]
  exact ⟨rfl, rfl⟩

/-- The other intervals are kept. -/
theorem narrowIntervals_of_not_mem {i : Fin (k + (n + 1))} (hi : ¬ IsNarrowRow k n p i) :
    narrowIntervals p I hc hR hpos i = I i :=
  if_neg hi

/-- At the rate one nothing changes. -/
theorem narrowIntervals_of_forall_eq_one (h1 : ∀ s, R s = 1) :
    narrowIntervals p I hc hR hpos = I := funext fun i ↦ by
  unfold narrowIntervals
  split_ifs
  · ext j s <;> simp [shrinkTimes, h1]
  · rfl

/-- **Narrowing commutes with pulling back.** -/
theorem narrowIntervals_spatial (f : Fin (m + 1) → Fin (l + 1)) :
    (fun i ↦ (narrowIntervals p I hc hR hpos i).spatial f) =
      narrowIntervals p (fun i ↦ (I i).spatial f) (c := c ∘ ExtSimplex.map f)
        (fun i ↦ (hc i).comp_map f) (hR.comp_map f) fun _ ↦ hpos _ := funext fun i ↦ by
  unfold narrowIntervals
  split_ifs <;> rfl

end Intervals

/-- **Centres, gaps and rates which allow narrowing**: the centres keep the gap from the intervals
of the rows and lie between the outer ones, and further than the rate times the gap from them the
family is cut submersively in the rows. -/
structure IsNarrowing (p : Fin (n + 1)) (σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l)
    (c : ExtSimplex l → Fin (k + (n + 1)) → ℝ) (g R : ExtSimplex l → ℝ) : Prop where
  rate_mem : ∀ s, R s ∈ Ioc (0 : ℝ) 1
  gap_nonneg : ∀ s, 0 ≤ g s
  outer : ∀ s i, IsNarrowRow k n p i →
    (σ.I i).b 0 s + g s ≤ c s i ∧ c s i + g s ≤ (σ.I i).a (Fin.last _) s
  side : ∀ s i, IsNarrowRow k n p i → ∀ j,
    c s i + g s ≤ (σ.I i).a j s ∨ (σ.I i).b j s + g s ≤ c s i
  far : ∀ x ∈ σ.M, ∀ i, IsNarrowRow k n p i →
    R x.2.2 * g x.2.2 ≤ |x.2.1 i - c x.2.2 i| →
      IsSubmersiveOnAt (n + 1 + l) (Total.toAmbient '' σ.M) (cutProj 0 (k + (n + 1)) l i)
        (Submodule.prod ⊤ (simplexDirection l)) x.toAmbient

namespace IsNarrowing

section Family

variable {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l}
  {c : ExtSimplex l → Fin (k + (n + 1)) → ℝ} {g R : ExtSimplex l → ℝ}
  (h : IsNarrowing p σ c g R) (hc : ∀ i, ExtSimplex.IsSmooth fun s ↦ c s i)
  (hR : ExtSimplex.IsSmooth R)

include h

/-- Larger rates allow it as well. -/
theorem mono {R' : ExtSimplex l → ℝ} (hle : ∀ s, R s ≤ R' s) (hle' : ∀ s, R' s ≤ 1) :
    IsNarrowing p σ c g R' where
  rate_mem s := ⟨(h.rate_mem s).1.trans_le (hle s), hle' s⟩
  gap_nonneg := h.gap_nonneg
  outer := h.outer
  side := h.side
  far x hx i hi hx' :=
    h.far x hx i hi ((mul_le_mul_of_nonneg_right (hle _) (h.gap_nonneg _)).trans hx')

/-- The narrowed intervals. -/
abbrev intervals : ∀ i, IntSimplex (K i) l :=
  narrowIntervals p σ.I hc hR fun s ↦ (h.rate_mem s).1

/-- The narrowed boxes lie in the given ones. -/
theorem boxFamily_subset : boxFamily (h.intervals hc hR) ⊆ boxFamily σ.I := fun q hq i ↦ by
  obtain ⟨h₁, h₂⟩ := hq i
  by_cases hi : IsNarrowRow k n p i
  · obtain ⟨ha, hb⟩ := h.outer q.2 i hi
    obtain ⟨R₀, R₁⟩ := h.rate_mem q.2
    have hg := h.gap_nonneg q.2
    have := (σ.I i).lt 0 q.2
    have := (σ.I i).lt (Fin.last _) q.2
    rw [(narrowIntervals_of_mem p σ.I hc hR _ hi _ q.2).1] at h₁
    rw [(narrowIntervals_of_mem p σ.I hc hR _ hi _ q.2).2] at h₂
    constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 R₁) hg]
  · rw [intervals, narrowIntervals_of_not_mem p σ.I hc hR _ hi] at h₁ h₂
    exact ⟨h₁, h₂⟩

/-- **The narrowed intervals cut submersively.** -/
theorem cut_submersive (i : Fin (k + (n + 1))) (j : Fin (K i + 1)) :
    ∀ x ∈ σ.M, x.2 ∈ boxFamily (h.intervals hc hR) → (h.intervals hc hR i).a j x.2.2 ≤ x.2.1 i →
      x.2.1 i ≤ (h.intervals hc hR i).b j x.2.2 →
      IsSubmersiveOnAt (n + 1 + l) (Total.toAmbient '' σ.M) (cutProj 0 (k + (n + 1)) l i)
        (Submodule.prod ⊤ (simplexDirection l)) x.toAmbient := by
  intro x hx _ h₁ h₂
  by_cases hi : IsNarrowRow k n p i
  · rw [(narrowIntervals_of_mem p σ.I hc hR _ hi j _).1] at h₁
    rw [(narrowIntervals_of_mem p σ.I hc hR _ hi j _).2] at h₂
    refine h.far x hx i hi ?_
    obtain ⟨R₀, -⟩ := h.rate_mem x.2.2
    rcases h.side x.2.2 i hi j with e | e
    · refine le_trans ?_ (le_abs_self _)
      nlinarith [mul_le_mul_of_nonneg_left e R₀.le]
    · refine le_trans ?_ (neg_le_abs _)
      nlinarith [mul_le_mul_of_nonneg_left e R₀.le]
  · rw [intervals, narrowIntervals_of_not_mem p σ.I hc hR _ hi] at h₁ h₂
    exact σ.cut_submersive i j x hx h₁ h₂

/-- **The narrowed boxes hold the fold.** -/
theorem mem_boxFamily_of_isFoldTangent (hn : 0 < n) {x : Total 0 (k + (n + 1)) l} (hx : x ∈ σ.M)
    (hf : IsFoldTangent σ.M x) : x.2 ∈ boxFamily (h.intervals hc hR) := fun i ↦ by
  by_cases hi : IsNarrowRow k n p i
  · have hlt : |x.2.1 i - c x.2.2 i| < R x.2.2 * g x.2.2 :=
      not_le.1 fun e ↦ hf.not_isSubmersiveOnAt hn hi.ne.2 (h.far x hx i hi e)
    obtain ⟨hl, hr⟩ := abs_lt.1 hlt
    obtain ⟨ha, hb⟩ := h.outer x.2.2 i hi
    obtain ⟨R₀, -⟩ := h.rate_mem x.2.2
    obtain ⟨e₁, -⟩ := narrowIntervals_of_mem p σ.I hc hR (fun s ↦ (h.rate_mem s).1) hi 0 x.2.2
    obtain ⟨-, e₂⟩ :=
      narrowIntervals_of_mem p σ.I hc hR (fun s ↦ (h.rate_mem s).1) hi (Fin.last _) x.2.2
    have := (σ.I i).lt 0 x.2.2
    have := (σ.I i).lt (Fin.last _) x.2.2
    constructor
    · rw [intervals, e₁]
      nlinarith
    · rw [intervals, e₂]
      nlinarith
  · rw [intervals, narrowIntervals_of_not_mem p σ.I hc hR _ hi]
    exact σ.subset_box x hx i

end Family

section Labelled

variable {P : Type} [TopologicalSpace P]
  {a : C(P, RealGrassmannian (0 + k) (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1)))))}
  {σ : LabelledSimplex (r := 0) (e := k) (n := n + 1) a K l}
  {c : ExtSimplex l → Fin (k + (n + 1)) → ℝ} {g R : ExtSimplex l → ℝ}
  (h : IsNarrowing p σ.toPBordSimplex c g R) (hc : ∀ i, ExtSimplex.IsSmooth fun s ↦ c s i)
  (hR : ExtSimplex.IsSmooth R)

/-- **The narrowed family.** -/
def narrowed : LabelledSimplex (r := 0) (e := k) (n := n + 1) a K l :=
  σ.cutDown (h.intervals hc hR) (h.boxFamily_subset hc hR) (h.cut_submersive hc hR)

/-- At the rate one nothing changes. -/
theorem narrowed_of_forall_eq_one (h1 : ∀ s, R s = 1) : h.narrowed hc hR = σ := by
  have e := narrowIntervals_of_forall_eq_one p σ.I hc hR (fun s ↦ (h.rate_mem s).1) h1
  refine LabelledSimplex.ext_label (PBordSimplex.ext e ?_) fun _ _ _ ↦ rfl
  show σ.M ∩ Prod.snd ⁻¹' boxFamily (h.intervals hc hR) = σ.M
  rw [intervals, e]
  exact inter_eq_left.2 fun x hx ↦ σ.subset_box x hx

/-- **It depends on the centres and rates alone.** -/
theorem narrowed_congr {σ' : LabelledSimplex (r := 0) (e := k) (n := n + 1) a K l} (hσ : σ' = σ)
    {c' : ExtSimplex l → Fin (k + (n + 1)) → ℝ} {g' R' : ExtSimplex l → ℝ}
    (h' : IsNarrowing p σ'.toPBordSimplex c' g' R')
    (hc' : ∀ i, ExtSimplex.IsSmooth fun s ↦ c' s i) (hR' : ExtSimplex.IsSmooth R')
    (he : c' = c) (he' : R' = R) : h'.narrowed hc' hR' = h.narrowed hc hR := by
  subst hσ he he'
  rfl

/-- **It commutes with maps of vertices.** -/
theorem narrowed_spatial (f : Fin (m + 1) → Fin (l + 1)) {g' : ExtSimplex m → ℝ}
    (h' : IsNarrowing p (σ.spatial f).toPBordSimplex (c ∘ ExtSimplex.map f) g'
      (R ∘ ExtSimplex.map f)) :
    (h.narrowed hc hR).spatial f =
      h'.narrowed (fun i ↦ (hc i).comp_map f) (hR.comp_map f) := by
  have e := narrowIntervals_spatial p σ.I hc hR (fun s ↦ (h.rate_mem s).1) f
  refine LabelledSimplex.ext_label (PBordSimplex.ext e ?_) fun _ _ _ ↦ rfl
  show Total.map f ⁻¹' (σ.M ∩ Prod.snd ⁻¹' boxFamily (h.intervals hc hR)) = _ ∩ _
  rw [show h'.intervals (fun i ↦ (hc i).comp_map f) (hR.comp_map f) = _ from e.symm]
  rfl

/-- The narrowed family has the fold of the given one. -/
theorem foldPoints_narrowed (hn : 0 < n) (z : ℝ × ExtSimplex l) :
    foldPoints (h.narrowed hc hR).toPBordSimplex z = foldPoints σ.toPBordSimplex z := by
  ext y
  have hM : (h.narrowed hc hR).toPBordSimplex.M =
      σ.M ∩ Prod.snd ⁻¹' boxFamily (h.intervals hc hR) := rfl
  simp only [foldPoints, hM, mem_ofPred_eq, mem_inter_iff, mem_preimage, IsFoldTangent]
  constructor
  · rintro ⟨⟨hy, hb⟩, hf, hX⟩
    rw [verticalSpace_inter_box σ.M _ hb] at hf
    exact ⟨hy, hf, hX⟩
  · rintro ⟨hy, hf, hX⟩
    have hb := h.mem_boxFamily_of_isFoldTangent hc hR hn hy hf
    rw [verticalSpace_inter_box σ.M _ hb]
    exact ⟨⟨hy, hb⟩, hf, hX⟩

/-- **So it is a star where the family is.** -/
theorem isStarAt_narrowed_iff (hn : 0 < n) (s : ExtSimplex l) :
    IsStarAt (h.narrowed hc hR).toPBordSimplex s ↔ IsStarAt σ.toPBordSimplex s := by
  have hI : (h.narrowed hc hR).toPBordSimplex.I (Fin.last (k + n)) = σ.I (Fin.last (k + n)) :=
    narrowIntervals_of_not_mem p σ.I hc hR _ fun e ↦ e.ne.2 rfl
  have hpts := h.foldPoints_narrowed hc hR hn
  have hset : foldSet (h.narrowed hc hR).toPBordSimplex = foldSet σ.toPBordSimplex :=
    funext fun t ↦ Set.ext fun Y ↦ by simp only [foldSet, mem_ofPred_eq, hpts]
  have hsome : ∀ {A B : Set (Fin (k + (n + 1)) → ℝ)}, A = B →
      ∀ (ha : A.Nonempty) (hb : B.Nonempty), ha.some = hb.some := by
    rintro A _ rfl ha hb
    rfl
  have hval : foldValue (h.narrowed hc hR).toPBordSimplex = foldValue σ.toPBordSimplex := by
    funext z
    by_cases hz : z.1 ∈ foldSet σ.toPBordSimplex z.2
    · rw [foldValue, foldValue, dif_pos (hset ▸ hz), dif_pos hz]
      exact congrFun (hsome (hpts _) _ _) _
    · rw [foldValue, foldValue, dif_neg (hset ▸ hz), dif_neg hz, hI]
  simp only [IsStarAt, RisesAt, hI, hset, hval]

end Labelled

/-- **The members stay stars** when the given and the narrowed family have member charts. -/
theorem isStarMember_narrowed {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
    {σ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart π) K l}
    {c : ExtSimplex l → Fin (k + (n + 1)) → ℝ} {g R : ExtSimplex l → ℝ}
    (h : IsNarrowing p σ.toPBordSimplex c g R) (hc : ∀ i, ExtSimplex.IsSmooth fun s ↦ c s i)
    (hR : ExtSimplex.IsSmooth R) (hn : 0 < n) (hσ : HasMemberCharts σ.toPBordSimplex p)
    (hτ : HasMemberCharts (h.narrowed hc hR).toPBordSimplex p) {s : ExtSimplex l}
    (hs : IsStarMember (simplexMembers σ s)) :
    IsStarMember (simplexMembers (h.narrowed hc hR) s) :=
  (isStarMember_simplexMembers_iff (h.narrowed hc hR) (h.narrowed hc hR).toPBordSimplex
    (inter_eq_left.2 fun x hx ↦ (h.narrowed hc hR).subset_box x hx).symm
    (fun _ _ _ ↦ le_rfl) (fun _ _ _ ↦ le_rfl) (fun _ _ ↦ rfl) hn hτ s).2
    ((h.isStarAt_narrowed_iff hc hR hn s).2
      ((isStarMember_simplexMembers_iff σ σ.toPBordSimplex
        (inter_eq_left.2 fun x hx ↦ σ.subset_box x hx).symm
        (fun _ _ _ ↦ le_rfl) (fun _ _ _ ↦ le_rfl) (fun _ _ ↦ rfl) hn hσ s).1 hs))

end IsNarrowing

end TangleGeneral.Higher
