import Canon.Other.Proofs.Lemmas.Skein.MarkedStrands.Forward
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Topology.Order.IntermediateValue

/-!
# The state sum of a family of strands

The state sum of a family of strands runs over the orientations of its members; each orientation
is weighted by the product over the ends of the arcs, a tail and a head at a marked point being
weighted differently. It depends only on the points of the family.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

/-- Strands on a marked surface: regular paths, those which are arcs having their ends and only
these at marked points, without tangency elsewhere and with different inward directions at the
marked points. -/
structure Strands (S : MarkedSurface) (ι : Type*) where
  /-- Whether a strand is an arc. -/
  isArc : ι → Bool
  /-- The paths. -/
  curve : ι → ℝ → S.carrier
  isRegularPath : ∀ i, IsRegularPath S (curve i)
  mem_marked_iff : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
    curve i t ∈ S.marked ↔ isArc i = true ∧ ∃ b, t = endParam b
  isSeparatedAt : ∀ x ∉ S.marked, IsSeparatedAt S curve x
  end_unique : ∀ i j a b, ∀ r : ℝ, isArc i = true → isArc j = true →
    curve i (endParam a) = curve j (endParam b) → 0 < r →
    endVelocity S (curve i) a = r • endVelocity S (curve j) b → i = j ∧ a = b

namespace Strands

variable {ι κ : Type*} (F : Strands S ι) (G : Strands S κ)

/-- The points of the strands. -/
def image : Set S.carrier := ⋃ i, F.curve i '' Icc 0 1

/-- The parameters of a strand away from the marked points. -/
def inner (i : ι) : Set ℝ := {t ∈ Icc 0 1 | F.curve i t ∉ S.marked}

lemma half_mem_inner (i : ι) : (2⁻¹ : ℝ) ∈ F.inner i := by
  have h : (2⁻¹ : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  refine ⟨h, fun hm => ?_⟩
  obtain ⟨-, b, hb⟩ := (F.mem_marked_iff i _ h).1 hm
  cases b <;> norm_num [endParam] at hb

lemma isPreconnected_inner (i : ι) : IsPreconnected (F.inner i) := by
  rcases hi : F.isArc i with _ | _
  · have : F.inner i = Icc 0 1 :=
      Subset.antisymm (fun t ht => ht.1) fun t ht => ⟨ht, fun hm => by
        simp [F.mem_marked_iff i t ht, hi] at hm⟩
    exact this ▸ isPreconnected_Icc
  · have : F.inner i = Ioo 0 1 := by
      ext t
      refine ⟨fun ⟨ht, hm⟩ => ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩,
        fun ht => ⟨Ioo_subset_Icc_self ht, fun hm => ?_⟩⟩
      · intro h; exact hm ((F.mem_marked_iff i t ht).2 ⟨hi, false, by simp [endParam, ← h]⟩)
      · intro h; exact hm ((F.mem_marked_iff i t ht).2 ⟨hi, true, by simp [endParam, h]⟩)
      · obtain ⟨-, b, rfl⟩ := (F.mem_marked_iff i t (Ioo_subset_Icc_self ht)).1 hm
        cases b <;> simp [endParam] at ht
    exact this ▸ isPreconnected_Ioo

/-- The orientation `ε` follows the set `P` of vectors: the velocity of strand `i` away from the
marked points is in `P` exactly if `i` runs forwards. -/
def Follows (P : S.carrier → EuclideanSpace ℝ (Fin 2) → Prop) (ε : ι → Bool) : Prop :=
  ∀ i, ∀ t ∈ F.inner i,
    P (F.curve i t) (curveVelocityWithin S true (F.curve i) t) ↔ ε i = true

lemma follows_forward (ε : ι → Bool) : F.Follows (IsForward S F.curve ε) ε := fun i t ht =>
  (F.isSeparatedAt _ ht.2).isForward_iff ht.1 rfl

open Classical in
/-- The orientation read off from a set of vectors in the middle of each strand. -/
def pullback (P : S.carrier → EuclideanSpace ℝ (Fin 2) → Prop) (i : ι) : Bool :=
  decide (P (F.curve i 2⁻¹) (curveVelocityWithin S true (F.curve i) 2⁻¹))

variable {F G}

lemma follows_pullback {P : S.carrier → EuclideanSpace ℝ (Fin 2) → Prop}
    (h : ∀ i, ∀ t ∈ F.inner i, ∀ᶠ y in 𝓝[F.inner i] t,
      (P (F.curve i y) (curveVelocityWithin S true (F.curve i) y) ↔
        P (F.curve i t) (curveVelocityWithin S true (F.curve i) t))) :
    F.Follows P (F.pullback P) := fun i t ht => by
  classical
  rw [pullback, decide_eq_true_iff]
  exact iff_of_isPreconnected
    (P := fun y => P (F.curve i y) (curveVelocityWithin S true (F.curve i) y))
    (F.isPreconnected_inner i) (h i) ht (F.half_mem_inner i)

lemma Follows.unique {P : S.carrier → EuclideanSpace ℝ (Fin 2) → Prop} {ε ε' : ι → Bool}
    (h : F.Follows P ε) (h' : F.Follows P ε') : ε = ε' :=
  funext fun i => Bool.eq_iff_iff.2
    ((h i _ (F.half_mem_inner i)).symm.trans (h' i _ (F.half_mem_inner i)))

/-- `G` runs on `F` everywhere. -/
lemma isCoveredNear_of_subset (h : G.image ⊆ F.image) (j : κ) (s : ℝ) :
    IsCoveredNear S (G.curve j) F.curve s := by
  filter_upwards [self_mem_nhdsWithin] with y hy
  obtain ⟨i, t, ht, e⟩ := mem_iUnion.1 (h (mem_iUnion.2 ⟨j, mem_image_of_mem _ hy.1⟩))
  exact ⟨i, t, ht, e.symm⟩

variable [Finite ι] {ε : ι → Bool} {ε' : κ → Bool}

/-- The forward vectors of an orientation that follows `F` are forward for `F`. -/
lemma Follows.isForward (h : G.Follows (IsForward S F.curve ε) ε')
    (hcov : ∀ j, ∀ t ∈ G.inner j, IsCoveredNear S (G.curve j) F.curve t) {x : S.carrier}
    (hx : x ∉ S.marked) {u : EuclideanSpace ℝ (Fin 2)} (hu : IsForward S G.curve ε' x u) :
    IsForward S F.curve ε x u := by
  obtain ⟨j, t, ht, r, rfl, rfl, hr⟩ := hu
  have hiff := h j t ⟨ht, hx⟩
  rcases hj : ε' j with _ | _
  · simp only [hj, signOf_false] at hr
    have hneg := (isForward_or_neg F.isRegularPath (G.isRegularPath j) ht
      (hcov j t ⟨ht, hx⟩)).resolve_left fun h' => by simp [hj] at hiff; exact hiff h'
    simpa using hneg.smul (r := -r) (by linarith)
  · simp only [hj, signOf_true, mul_one] at hr
    exact (hiff.2 hj).smul hr

/-- Near an end of an arc the signed velocity of a following orientation is forward. -/
lemma Follows.eventually_isForward (h : G.Follows (IsForward S F.curve ε) ε') (j : κ) (b : Bool)
    (hcov : ∀ᶠ y in 𝓝[Icc 0 1 \ {endParam b}] endParam b,
      IsCoveredNear S (G.curve j) F.curve y) :
    ∀ᶠ y in 𝓝[Icc 0 1 \ {endParam b}] endParam b, IsForward S F.curve ε (G.curve j y)
      (signOf (ε' j) • curveVelocityWithin S true (G.curve j) y) := by
  have hne : ∀ᶠ y in 𝓝[Icc (0 : ℝ) 1 \ {endParam b}] endParam b, y ≠ endParam (!b) :=
    mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds (by cases b <;> simp [endParam]))
  filter_upwards [hcov, hne, self_mem_nhdsWithin] with y hy hy' hyI
  have hin : y ∈ G.inner j := ⟨hyI.1, fun hm => by
    obtain ⟨-, a, rfl⟩ := (G.mem_marked_iff j y hyI.1).1 hm
    rcases a.eq_or_eq_not b with rfl | rfl
    exacts [hyI.2 rfl, hy' rfl]⟩
  have hiff := h j y hin
  rcases hj : ε' j with _ | _
  · rw [signOf_false, neg_one_smul]
    exact (isForward_or_neg F.isRegularPath (G.isRegularPath j) hyI.1 hy).resolve_left
      fun h' => by simp [hj] at hiff; exact hiff h'
  · simpa [hj] using hiff

variable (F G) in
/-- The signed velocities of `G` near the ends of its arcs are forward for `F`. -/
def EndForward (ε : ι → Bool) (ε' : κ → Bool) : Prop :=
  ∀ j, G.isArc j = true → ∀ b, ∀ᶠ y in 𝓝[Icc 0 1 \ {endParam b}] endParam b,
    IsForward S F.curve ε (G.curve j y) (signOf (ε' j) • curveVelocityWithin S true (G.curve j) y)

/-- An end of `G` near which it follows `F` is an end of `F` with the same inward direction and
the same sense. -/
lemma EndForward.exists_end (h : EndForward F G ε ε') (j : κ) (hj : G.isArc j = true) (b : Bool) :
    ∃ i a, F.isArc i = true ∧ F.curve i (endParam a) = G.curve j (endParam b) ∧
      (∃ r : ℝ, 0 < r ∧ endVelocity S (G.curve j) b = r • endVelocity S (F.curve i) a) ∧
      (ε i != a) = (ε' j != b) := by
  obtain ⟨i, t, ht, ρ, hx, hv, hpos, hends⟩ :=
    exists_forward_end F.isRegularPath (G.isRegularPath j) b (ε' j) (h j hj b)
  obtain ⟨hi, a, rfl⟩ := (F.mem_marked_iff i t ht).1
    (hx.symm ▸ (G.mem_marked_iff j _ (endParam_mem_paramDomain b)).2 ⟨hj, b, rfl⟩)
  have hr := hends a rfl
  refine ⟨i, a, hi, hx, ⟨_, hr, ?_⟩, ?_⟩
  · have e : ∀ (c : ℝ → S.carrier) (d : Bool),
        endVelocity S c d = signOf (!d) • curveVelocityWithin S true c (endParam d) := by
      intro c d; cases d <;> rfl
    rw [e, e, hv, smul_smul, smul_smul, mul_assoc _ (signOf (!a)), signOf_mul_self, mul_one]
  · generalize ε i = p at hpos ⊢
    generalize ε' j = q at hpos ⊢
    cases a <;> cases b <;> cases p <;> cases q <;> simp at hr hpos ⊢ <;> linarith

section Sum

variable [Fintype ι] [Fintype κ] {K : Type*} [CommRing K] (z : Bool → S.carrier → K)

/-- The weight of an orientation: at each end of an arc `z true` or `z false` at its point, as the
strand leaves or reaches it. -/
def weight (F : Strands S ι) (ε : ι → Bool) : K :=
  ∏ i, if F.isArc i then z (ε i) (F.curve i 0) * z (!ε i) (F.curve i 1) else 1

/-- The sum of the weights of all orientations. -/
def stateSum [DecidableEq ι] (F : Strands S ι) : K := ∑ ε : ι → Bool, weight z F ε

omit [Finite ι] in
lemma weight_eq_prod_ends (F : Strands S ι) (ε : ι → Bool) :
    weight z F ε = ∏ a ∈ Finset.univ.filter (fun a : ι × Bool => F.isArc a.1 = true),
      z (ε a.1 != a.2) (F.curve a.1 (endParam a.2)) := by
  rw [Finset.prod_filter, Fintype.prod_prod_type, weight]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fintype.prod_bool]
  split_ifs
  · simp [endParam, mul_comm]
  · rw [mul_one]

omit [Finite ι] in
/-- Orientations that follow each other near the ends of the arcs have the same weight. -/
lemma weight_eq (h : EndForward F G ε ε') (h' : EndForward G F ε' ε) :
    weight z G ε' = weight z F ε := by
  rw [weight_eq_prod_ends, weight_eq_prod_ends]
  have he : ∀ a ∈ Finset.univ.filter (fun a : κ × Bool => G.isArc a.1 = true),
      ∃ b ∈ Finset.univ.filter (fun b : ι × Bool => F.isArc b.1 = true),
        F.curve b.1 (endParam b.2) = G.curve a.1 (endParam a.2) ∧
        (∃ r : ℝ, 0 < r ∧
          endVelocity S (G.curve a.1) a.2 = r • endVelocity S (F.curve b.1) b.2) ∧
        (ε b.1 != b.2) = (ε' a.1 != a.2) := fun a ha => by
    obtain ⟨i, c, hi, hx, hr, ht⟩ := h.exists_end a.1 (Finset.mem_filter.1 ha).2 a.2
    exact ⟨(i, c), Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩, hx, hr, ht⟩
  choose m hm hmx hmr hmt using he
  refine Finset.prod_bij m hm (fun a₁ ha₁ a₂ ha₂ e => ?_) (fun b hb => ?_) fun a ha => ?_
  · obtain ⟨r₁, h₁, e₁⟩ := hmr a₁ ha₁
    obtain ⟨r₂, h₂, e₂⟩ := hmr a₂ ha₂
    rw [e] at e₁
    obtain ⟨u, v⟩ := G.end_unique a₁.1 a₂.1 a₁.2 a₂.2 (r₁ / r₂) (Finset.mem_filter.1 ha₁).2
      (Finset.mem_filter.1 ha₂).2 (by rw [← hmx a₁ ha₁, ← hmx a₂ ha₂, e]) (div_pos h₁ h₂)
      (by rw [e₁, e₂, smul_smul, div_mul_cancel₀ _ h₂.ne'])
    exact Prod.ext u v
  · obtain ⟨j, c, hj, hx, ⟨r, hr, hrv⟩, -⟩ := h'.exists_end b.1 (Finset.mem_filter.1 hb).2 b.2
    have ha : (j, c) ∈ Finset.univ.filter (fun a : κ × Bool => G.isArc a.1 = true) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩
    refine ⟨(j, c), ha, ?_⟩
    obtain ⟨r', hr', hrv'⟩ := hmr _ ha
    obtain ⟨u, v⟩ := F.end_unique _ b.1 _ b.2 (r' * r)⁻¹ (Finset.mem_filter.1 (hm _ ha)).2
      (Finset.mem_filter.1 hb).2 (by rw [hmx _ ha, hx]) (inv_pos.2 (mul_pos hr' hr))
      (by rw [hrv, hrv', smul_smul, smul_smul, mul_assoc, mul_comm r r', inv_mul_cancel₀
        (mul_pos hr' hr).ne', one_smul])
    exact Prod.ext u v
  · rw [hmx a ha, hmt a ha]

end Sum

/-- An orientation of `F` determines one of strands with the same points. -/
lemma follows_pullback_forward (h : G.image ⊆ F.image) (ε : ι → Bool) :
    G.Follows (IsForward S F.curve ε) (G.pullback (IsForward S F.curve ε)) :=
  follows_pullback fun j t ht => (eventually_isForward_iff F.isRegularPath (G.isRegularPath j)
    (F.isSeparatedAt _ ht.2) (isCoveredNear_of_subset h j t)).filter_mono
      (nhdsWithin_mono _ fun _ hy => hy.1)

lemma pullback_pullback [Finite κ] (h : G.image = F.image) (ε : ι → Bool) :
    F.pullback (IsForward S G.curve (G.pullback (IsForward S F.curve ε))) = ε := by
  refine (follows_pullback_forward h.ge _).unique fun i t ht => ?_
  have hG := follows_pullback_forward h.le ε
  have hcov : ∀ j, ∀ t ∈ G.inner j, IsCoveredNear S (G.curve j) F.curve t :=
    fun j t _ => isCoveredNear_of_subset h.le j t
  refine ⟨fun hv => (F.follows_forward ε i t ht).1 (hG.isForward hcov ht.2 hv), fun hi => ?_⟩
  refine (isForward_or_neg G.isRegularPath (F.isRegularPath i) ht.1
    (isCoveredNear_of_subset h.ge i t)).resolve_right fun hv => ?_
  exact (F.isSeparatedAt _ ht.2).not_isForward_neg ((F.follows_forward ε i t ht).2 hi)
    (hG.isForward hcov ht.2 hv)

/-- The state sum depends only on the points of the strands. -/
theorem stateSum_eq_of_image_eq [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {K : Type*}
    [CommRing K]
    (z : Bool → S.carrier → K) (h : G.image = F.image) : stateSum z G = stateSum z F := by
  refine (Fintype.sum_bijective (fun ε => G.pullback (IsForward S F.curve ε))
    ⟨fun ε₁ ε₂ e => ?_, fun ε' => ⟨_, pullback_pullback h.symm ε'⟩⟩ _ _ fun ε => ?_).symm
  · rw [← pullback_pullback h ε₁, ← pullback_pullback h ε₂]
    exact congrArg (fun ε' => F.pullback (IsForward S G.curve ε')) e
  · set ε' := G.pullback (IsForward S F.curve ε)
    have h₁ : EndForward F G ε ε' := fun j _ b =>
      (follows_pullback_forward h.le ε).eventually_isForward j b
        (.of_forall fun y => isCoveredNear_of_subset h.le j y)
    have h₂ : EndForward G F ε' ε := fun i _ b => by
      refine Follows.eventually_isForward ?_ i b
        (.of_forall fun y => isCoveredNear_of_subset h.ge i y)
      have := follows_pullback_forward (F := G) (G := F) h.ge ε'
      rwa [pullback_pullback h ε] at this
    exact (weight_eq z h₁ h₂).symm

end Strands

end Canon.MarkedSurface
