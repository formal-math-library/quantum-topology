/-
The diagram of a drawing.
-/
import Canon.Other.Proofs.Lemmas.Manifold.PL.ComplexMotion
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Model.Drawing

/-!
# From drawings to diagrams

The segments of a drawing, cut at the crossings and shifted in height by a piecewise affine
function of the plane, are the edges of a diagram whose sheared high edges are the high segments.

## Main results

* `HandleCalculus.Shadow.Drawing.IsValid.exists_diagram`: the diagram and the function.
-/

noncomputable section

open Set Function Canon Canon.Ends

namespace HandleCalculus.Shadow

namespace Drawing

variable {ι : Type*} {D : Drawing ι} {g : ℝ × ℝ → ℝ} {c : ℝ} {i j : ι} {x : ℝ × ℝ} {s t t' : ℝ}
  {S : Finset ((((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)) × Bool)}

/-- A point of a segment with its height lowered by `g`. -/
def lift (D : Drawing ι) (g : ℝ × ℝ → ℝ) (i : ι) (t : ℝ) : (ℝ × ℝ) × ℝ :=
  (D.point i t, D.height i (D.point i t) - g (D.point i t))

@[simp] theorem lift_fst : (D.lift g i t).1 = D.point i t := rfl

/-- The lowered height is `c` at ends and takes opposite values at crossings. -/
structure IsLift (D : Drawing ι) (g : ℝ × ℝ → ℝ) (c : ℝ) : Prop where
  pos : 0 < c
  height_end : ∀ i, ∀ x ∈ D.ends i, D.height i x - g x = c
  height_cross : ∀ i j, i ≠ j → ∀ x, x ∈ D.seg i → x ∈ D.seg j → x ∉ D.ends i →
    (D.height i x - g x) + (D.height j x - g x) = 0 ∧ D.height i x - g x ≠ 0

/-- `S` consists of the lifted pieces between consecutive cuts. -/
def IsCutDiagram (D : Drawing ι) (g : ℝ × ℝ → ℝ)
    (S : Finset ((((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)) × Bool)) : Prop :=
  ∀ e, e ∈ S ↔ ∃ i t t', D.Consec i t t' ∧ e = ((D.lift g i t, D.lift g i t'), D.high i)

/-- A piece of a segment by its parameters. -/
theorem segment_point (h : t ≤ t') (i : ι) :
    segment ℝ (D.point i t) (D.point i t') = D.point i '' Icc t t' := by
  have hpt : D.point i = AffineMap.lineMap (D.fst i) (D.lst i) := by
    funext u
    rw [point, AffineMap.lineMap_apply_module']
    exact add_comm _ _
  rw [hpt, ← segment_eq_Icc h, image_segment]

/-- The lifted pieces through a point over a cut have an end there. -/
theorem IsValid.piece_end (hD : D.IsValid) {p : (ℝ × ℝ) × ℝ} (hc : D.IsCut i s)
    (hpx : p.1 = D.point i s) (h : D.Consec j t t')
    (hp : p ∈ segment ℝ (D.lift g j t) (D.lift g j t')) :
    p = D.lift g j t ∨ p = D.lift g j t' := by
  rw [segment_eq_image'] at hp
  obtain ⟨r, hr, rfl⟩ := hp
  have hpt : D.point j (t + r * (t' - t)) = D.point i s := by
    rw [← hpx]
    simp [point]
    module
  have hu : D.IsCut j (t + r * (t' - t)) := by
    by_cases hji : j = i
    · subst hji
      rwa [hD.point_injective j hpt]
    · exact ⟨h.mem_Icc ⟨by nlinarith [hr.1, h.2.2.1], by nlinarith [hr.2, h.2.2.1]⟩,
        Or.inr (Or.inr ⟨i, Ne.symm hji, hpt ▸ hc.mem_seg⟩)⟩
  rcases h.eq_of_isCut ⟨by nlinarith [hr.1, h.2.2.1], by nlinarith [hr.2, h.2.2.1]⟩ hu with e | e
  · left
    have hr0 : r = 0 := by
      by_contra h0
      exact mul_ne_zero h0 (sub_ne_zero.2 h.2.2.1.ne') (by linarith)
    simp [hr0]
  · right
    have hr1 : r = 1 := by
      by_contra h1
      exact mul_ne_zero (sub_ne_zero.2 h1) (sub_ne_zero.2 h.2.2.1.ne') (by linarith)
    simp [hr1]

/-- The directions of the pieces at a point over a cut. -/
theorem IsValid.mem_dirsAt_iff (hD : D.IsValid) (hS : D.IsCutDiagram g S) {p δ : (ℝ × ℝ) × ℝ}
    {f : Bool} (hc : D.IsCut i s) (hpx : p.1 = D.point i s) :
    (δ, f) ∈ dirsAt S p ↔ ∃ j t t', D.Consec j t t' ∧ D.high j = f ∧
      ((D.lift g j t = p ∧ δ = D.lift g j t' - p) ∨
        (D.lift g j t' = p ∧ δ = D.lift g j t - p)) := by
  constructor
  · rintro ⟨e, he, hf, hp, hδ, hδ0⟩
    obtain ⟨j, t, t', h, rfl⟩ := (hS _).1 he
    simp only at hf hδ hδ0
    refine ⟨j, t, t', h, hf.symm, ?_⟩
    rcases hD.piece_end hc hpx h hp with e | e
    · refine Or.inl ⟨e.symm, hδ.resolve_left fun hd => hδ0 ?_⟩
      rw [hd, e, sub_self]
    · refine Or.inr ⟨e.symm, hδ.resolve_right fun hd => hδ0 ?_⟩
      rw [hd, e, sub_self]
  · rintro ⟨j, t, t', h, rfl, hor⟩
    have hne : D.lift g j t ≠ D.lift g j t' := fun e =>
      h.2.2.1.ne (hD.point_injective j (congrArg Prod.fst e))
    refine ⟨_, (hS _).2 ⟨j, t, t', h, rfl⟩, rfl, ?_, ?_⟩
    · rcases hor with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [← e, liftedEdge]
      exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
    · rcases hor with ⟨e, rfl⟩ | ⟨e, rfl⟩
      · exact ⟨Or.inr rfl, sub_ne_zero.2 (e ▸ hne.symm)⟩
      · exact ⟨Or.inl rfl, sub_ne_zero.2 (e ▸ hne)⟩

/-- At a crossing the pieces of one segment make up a straight strand. -/
theorem IsValid.dirsAt_crossing [Fintype ι] (hD : D.IsValid) (hL : D.IsLift g c)
    (hS : D.IsCutDiagram g S) (hc : D.IsCut i s) (hx : D.point i s ∉ D.ends i) :
    ∃ δ δ' : (ℝ × ℝ) × ℝ, ∃ r : ℝ, 0 < r ∧ δ'.1 = -r • δ.1 ∧ δ ≠ δ' ∧
      dirsAt S (D.lift g i s) = {(δ, D.high i), (δ', D.high i)} := by
  rw [hD.point_mem_ends_iff, not_or] at hx
  have hs0 : 0 < s := hc.1.1.lt_of_ne (Ne.symm hx.1)
  have hs1 : s < 1 := hc.1.2.lt_of_ne hx.2
  obtain ⟨b, hb⟩ := hD.exists_consec_left hc hs0
  obtain ⟨a, ha⟩ := hD.exists_consec_right hc hs1
  refine ⟨D.lift g i a - D.lift g i s, D.lift g i b - D.lift g i s, (s - b) / (a - s),
    div_pos (sub_pos.2 hb.2.2.1) (sub_pos.2 ha.2.2.1), ?_, ?_, ?_⟩
  · have : (a - s) ≠ 0 := (sub_pos.2 ha.2.2.1).ne'
    simp only [lift, Prod.fst_sub, point, add_sub_add_left_eq_sub, ← sub_smul, smul_smul]
    congr 1
    field_simp
    ring
  · intro e
    have := hD.point_injective i (congrArg Prod.fst (sub_left_injective e))
    linarith [hb.2.2.1, ha.2.2.1]
  ext ⟨δ, f⟩
  rw [hD.mem_dirsAt_iff hS hc rfl]
  simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨j, t, t', h, rfl, hor⟩
    have hji : j = i := by
      by_contra hji
      have hmem : D.point i s ∈ D.seg j := by
        rcases hor with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [← lift_fst (g := g) (i := i), ← e, lift_fst]
        exacts [h.1.mem_seg, h.2.1.mem_seg]
      have hne : D.point i s ∉ D.ends i := by
        rw [hD.point_mem_ends_iff]
        tauto
      obtain ⟨h1, h2⟩ := hL.height_cross i j (Ne.symm hji) _ hc.mem_seg hmem hne
      have he : D.height j (D.point i s) = D.height i (D.point i s) := by
        rcases hor with ⟨e, -⟩ | ⟨e, -⟩
        · have e1 := congrArg Prod.fst e
          have e2 := congrArg Prod.snd e
          simp only [lift] at e1 e2
          rw [e1] at e2
          linarith
        · have e1 := congrArg Prod.fst e
          have e2 := congrArg Prod.snd e
          simp only [lift] at e1 e2
          rw [e1] at e2
          linarith
      exact h2 (by linarith)
    subst hji
    rcases hor with ⟨e, rfl⟩ | ⟨e, rfl⟩ <;>
      obtain rfl := hD.point_injective j (congrArg Prod.fst e)
    · exact Or.inl ⟨by rw [h.eq_right ha], rfl⟩
    · exact Or.inr ⟨by rw [h.eq_left hb], rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨i, s, a, ha, rfl, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨i, b, s, hb, rfl, Or.inr ⟨rfl, rfl⟩⟩

/-- Over an end of segments one piece of each begins, in different directions. -/
theorem IsValid.dirsAt_end [Fintype ι] (hD : D.IsValid) (hL : D.IsLift g c)
    (hS : D.IsCutDiagram g S) (hc : D.IsCut i s) (hx : D.point i s ∈ D.ends i) :
    ∃ dir : ι → (ℝ × ℝ) × ℝ,
      (∀ j k, D.point i s ∈ D.seg j → D.point i s ∈ D.seg k → dir j = dir k → j = k) ∧
      (∀ j, D.point i s ∈ D.seg j → ∃ w ∈ Icc (0 : ℝ) 1, D.point j w ≠ D.point i s ∧
        (dir j).1 = D.point j w - D.point i s) ∧
      ∀ δ f, (δ, f) ∈ dirsAt S (D.lift g i s) ↔
        ∃ j, D.point i s ∈ D.seg j ∧ δ = dir j ∧ f = D.high j := by
  classical
  set x := D.point i s
  have hend : ∀ j, x ∈ D.seg j → x ∈ D.ends j := fun j hj => hD.mem_ends i j x hx hj
  choose! w hwx hwuniq hwex using fun j hj => hD.exists_other (hend j hj)
  have hp : ∀ j u, D.point j u = x → x ∈ D.seg j → D.lift g j u = D.lift g i s := by
    intro j u e hj
    refine Prod.ext e ?_
    simp only [lift, e]
    rw [hL.height_end j x (hend j hj), hL.height_end i x hx]
  refine ⟨fun j => D.lift g j (w j) - D.lift g i s, fun j k hj hk e => ?_, fun j hj => ?_,
    fun δ f => ?_⟩
  · by_contra hjk
    have e' : D.point j (w j) = D.point k (w k) :=
      congrArg Prod.fst (sub_left_injective e)
    obtain ⟨t, t', h, hor⟩ := hwex j hj
    obtain ⟨u, u', h', hor'⟩ := hwex k hk
    have hwj : D.point j (w j) ∈ D.seg j := by
      rcases hor with ⟨-, e⟩ | ⟨-, e⟩
      exacts [e ▸ h.2.1.mem_seg, e ▸ h.1.mem_seg]
    have hwk : D.point j (w j) ∈ D.seg k := by
      rw [e']
      rcases hor' with ⟨-, e⟩ | ⟨-, e⟩
      exacts [e ▸ h'.2.1.mem_seg, e ▸ h'.1.mem_seg]
    exact hwx j hj (hD.meet j k hjk ⟨hwj, hwk⟩ ⟨hj, hk⟩)
  · obtain ⟨t, t', h, hor⟩ := hwex j hj
    refine ⟨w j, ?_, hwx j hj, rfl⟩
    rcases hor with ⟨-, e⟩ | ⟨-, e⟩
    exacts [e ▸ h.2.1.1, e ▸ h.1.1]
  rw [hD.mem_dirsAt_iff hS hc rfl]
  constructor
  · rintro ⟨j, t, t', h, rfl, ⟨e, rfl⟩ | ⟨e, rfl⟩⟩
    · have e1 : D.point j t = x := congrArg Prod.fst e
      have hj : x ∈ D.seg j := e1 ▸ h.1.mem_seg
      exact ⟨j, hj, by rw [(hwuniq j hj t t' h).1 e1], rfl⟩
    · have e1 : D.point j t' = x := congrArg Prod.fst e
      have hj : x ∈ D.seg j := e1 ▸ h.2.1.mem_seg
      exact ⟨j, hj, by rw [(hwuniq j hj t t' h).2 e1], rfl⟩
  · rintro ⟨j, hj, rfl, rfl⟩
    obtain ⟨t, t', h, ⟨e, e'⟩ | ⟨e, e'⟩⟩ := hwex j hj
    · exact ⟨j, t, t', h, rfl, Or.inl ⟨hp j t e hj, by rw [e']⟩⟩
    · exact ⟨j, t, t', h, rfl, Or.inr ⟨hp j t' e hj, by rw [e']⟩⟩

/-- A weighted mean of numbers above a bound is above it. -/
theorem lt_combo {u v l : ℝ} (hu : l < u) (hv : l < v) (ht : t ∈ Icc (0 : ℝ) 1) :
    l < (1 - t) * u + t * v := by
  rcases ht.2.eq_or_lt with rfl | h
  · simpa using hv
  · nlinarith [mul_lt_mul_of_pos_left hu (sub_pos.2 h), mul_le_mul_of_nonneg_left hv.le ht.1]

/-- A weighted mean of numbers below a bound is below it. -/
theorem combo_lt {u v l : ℝ} (hu : u < l) (hv : v < l) (ht : t ∈ Icc (0 : ℝ) 1) :
    (1 - t) * u + t * v < l := by
  have := lt_combo (neg_lt_neg hu) (neg_lt_neg hv) ht
  linarith

/-- The ends and crossings lie where a diagram allows. -/
theorem IsValid.point_bound (hD : D.IsValid) (ht : t ∈ Icc (0 : ℝ) 1) :
    |(D.point i t).1| < D.σ ∧ -D.ρ ≤ (D.point i t).2 ∧ (D.point i t).2 < D.ρ ∧
      ((D.point i t).2 = -D.ρ → D.point i t ∈ D.ends i) := by
  obtain ⟨a1, a2, a3⟩ := hD.bound i _ (Or.inl rfl : D.fst i ∈ D.ends i)
  obtain ⟨b1, b2, b3⟩ := hD.bound i _ (Or.inr rfl : D.lst i ∈ D.ends i)
  rw [abs_lt] at a1 b1
  have e1 : (D.point i t).1 = (1 - t) * (D.fst i).1 + t * (D.lst i).1 := by simp [point]; ring
  have e2 : (D.point i t).2 = (1 - t) * (D.fst i).2 + t * (D.lst i).2 := by simp [point]; ring
  refine ⟨abs_lt.2 ⟨e1 ▸ lt_combo a1.1 b1.1 ht, e1 ▸ combo_lt a1.2 b1.2 ht⟩,
    by nlinarith [ht.1, ht.2], e2 ▸ combo_lt a3 b3 ht, fun h => ?_⟩
  rw [hD.point_mem_ends_iff]
  rcases ht.1.eq_or_lt with h0 | h0
  · exact Or.inl h0.symm
  rcases ht.2.eq_or_lt with h1 | h1
  · exact Or.inr h1
  refine absurd ⟨?_, ?_⟩ (hD.not_both i) <;> nlinarith

/-- The lifted pieces make up a diagram. -/
theorem IsValid.isDiagram [Fintype ι] (hD : D.IsValid) (hL : D.IsLift g c)
    (hS : D.IsCutDiagram g S) : IsDiagram D.σ D.ρ S := by
  have hmem : ∀ e ∈ S, ∀ p ∈ ({e.1.1, e.1.2} : Set ((ℝ × ℝ) × ℝ)),
      ∃ i s, D.IsCut i s ∧ p = D.lift g i s := by
    intro e he p hp
    obtain ⟨i, t, t', h, rfl⟩ := (hS _).1 he
    rcases hp with rfl | rfl
    exacts [⟨i, t, h.1, rfl⟩, ⟨i, t', h.2.1, rfl⟩]
  refine ⟨hD.σ_pos, hD.ρ_pos, fun e he => ?_, fun e he => ?_, fun e he => ?_,
    fun e he e' he' hne => ?_, fun e he p hp => ?_, fun e he e' he' p hp p' hp' hne hpp => ?_⟩
  · obtain ⟨i, t, t', h, rfl⟩ := (hS _).1 he
    exact fun e => h.2.2.1.ne (hD.point_injective i e)
  · have key : ∀ i s, D.IsCut i s → (D.lift g i s).2 ≠ 0 := by
      intro i s hs
      by_cases hx : D.point i s ∈ D.ends i
      · simp only [lift]
        rw [hL.height_end i _ hx]
        exact hL.pos.ne'
      · obtain ⟨j, hj, hk, -⟩ := hD.exists_partner hs hx
        exact (hL.height_cross i j (Ne.symm hj) _ hs.mem_seg ((hk j).2 (Or.inr rfl)) hx).2
    obtain ⟨i, t, t', h, rfl⟩ := (hS _).1 he
    exact ⟨key i t h.1, key i t' h.2.1⟩
  · obtain ⟨i, t, t', h, rfl⟩ := (hS _).1 he
    rintro ⟨h1, h2⟩
    have e1 := hD.point_mem_ends_iff.1 ((hD.point_bound h.1.1).2.2.2 h1)
    have e2 := hD.point_mem_ends_iff.1 ((hD.point_bound h.2.1.1).2.2.2 h2)
    rcases e1 with rfl | rfl
    · rcases e2 with rfl | rfl
      · exact lt_irrefl _ h.2.2.1
      · exact hD.not_both i ⟨by simpa using h1, by simpa using h2⟩
    · linarith [h.2.2.1, h.2.1.1.2]
  · obtain ⟨i, t, t', h, rfl⟩ := (hS _).1 he
    obtain ⟨j, u, u', h', rfl⟩ := (hS _).1 he'
    simp only [lift_fst, segment_point h.2.2.1.le, segment_point h'.2.2.1.le]
    rintro _ ⟨⟨a, ha, rfl⟩, b, hb, hab⟩
    by_cases hij : i = j
    · subst hij
      obtain rfl := hD.point_injective i hab
      rcases lt_trichotomy t u with htu | rfl | htu
      · have h1 : t' ≤ u := (h.2.2.2 u h'.1).resolve_left (not_le.2 htu)
        obtain rfl : b = t' := le_antisymm ha.2 (h1.trans hb.1)
        obtain rfl : u = b := le_antisymm hb.1 h1
        exact ⟨Or.inr rfl, Or.inl rfl⟩
      · rw [h.eq_right h'] at hne
        exact absurd rfl hne
      · have h1 : u' ≤ t := (h'.2.2.2 t h.1).resolve_left (not_le.2 htu)
        obtain rfl : b = u' := le_antisymm hb.2 (h1.trans ha.1)
        obtain rfl : t = b := le_antisymm ha.1 h1
        exact ⟨Or.inl rfl, Or.inr rfl⟩
    · have hai : D.point i a ∈ D.seg i := mem_seg_iff.2 ⟨a, h.mem_Icc ha, rfl⟩
      have haj : D.point i a ∈ D.seg j := mem_seg_iff.2 ⟨b, h'.mem_Icc hb, hab⟩
      refine ⟨?_, ?_⟩
      · rcases h.eq_of_isCut ha ⟨h.mem_Icc ha, Or.inr (Or.inr ⟨j, Ne.symm hij, haj⟩)⟩
          with rfl | rfl
        exacts [Or.inl rfl, Or.inr rfl]
      · rcases h'.eq_of_isCut hb ⟨h'.mem_Icc hb, Or.inr (Or.inr ⟨i, hij, hab ▸ hai⟩)⟩
          with rfl | rfl
        exacts [Or.inl hab.symm, Or.inr hab.symm]
  · obtain ⟨i, s, hs, rfl⟩ := hmem e he p hp
    obtain ⟨b1, b2, b3, -⟩ := hD.point_bound (i := i) hs.1
    by_cases hx : D.point i s ∈ D.ends i
    · obtain ⟨dir, hinj, hdir, hdirs⟩ := hD.dirsAt_end hL hS hs hx
      by_cases hrim : (D.point i s).2 = -D.ρ
      · obtain ⟨hlow, honly⟩ := hD.rim i _ hx hrim
        obtain ⟨w, hw, hwx, hw1⟩ := hdir i hs.mem_seg
        refine Or.inl ⟨b1, hrim, dir i, ?_, ?_⟩
        · ext ⟨δ, f⟩
          rw [hdirs]
          simp only [mem_singleton_iff, Prod.mk.injEq]
          constructor
          · rintro ⟨j, hj, rfl, rfl⟩
            rw [honly j hj]
            exact ⟨rfl, hlow⟩
          · rintro ⟨rfl, rfl⟩
            exact ⟨i, hs.mem_seg, rfl, hlow.symm⟩
        · obtain ⟨-, c2, -, c4⟩ := hD.point_bound (i := i) hw
          rw [hw1, Prod.snd_sub, hrim, sub_pos]
          refine c2.lt_of_ne fun e => ?_
          rcases hD.point_mem_ends_iff.1 (c4 e.symm) with rfl | rfl <;>
            rcases hD.point_mem_ends_iff.1 hx with rfl | rfl
          · exact hwx rfl
          · exact hD.not_both i ⟨by simpa using e.symm, by simpa using hrim⟩
          · exact hD.not_both i ⟨by simpa using hrim, by simpa using e.symm⟩
          · exact hwx rfl
      have hins : IsInside D.σ D.ρ (D.point i s) :=
        ⟨b1, abs_lt.2 ⟨b2.lt_of_ne (Ne.symm hrim), b3⟩⟩
      rcases hD.valence i _ hx hrim with ⟨i', hi', hiff⟩ |
          ⟨i', i'', h1, h2, h3, f1, f2, f3, hiff⟩
      · have m1 := (hiff i).2 (Or.inl rfl)
        have m2 := (hiff i').2 (Or.inr rfl)
        refine Or.inr (Or.inl ⟨hins, dir i, dir i', D.high i, D.high i',
          fun e => hi' (hinj i i' m1 m2 e).symm, ?_⟩)
        ext ⟨δ, f⟩
        simp only [hdirs, hiff, mem_insert_iff, mem_singleton_iff, Prod.mk.injEq]
        constructor
        · rintro ⟨j, rfl | rfl, rfl, rfl⟩ <;> simp
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          exacts [⟨i, Or.inl rfl, rfl, rfl⟩, ⟨i', Or.inr rfl, rfl, rfl⟩]
      · have m1 := (hiff i).2 (Or.inl rfl)
        have m2 := (hiff i').2 (Or.inr (Or.inl rfl))
        have m3 := (hiff i'').2 (Or.inr (Or.inr rfl))
        refine Or.inr (Or.inr ⟨hins, dir i, dir i', dir i'', ?_,
          fun e => h1 (hinj i i' m1 m2 e).symm, fun e => h2 (hinj i i'' m1 m3 e).symm,
          fun e => h3 (hinj i' i'' m2 m3 e)⟩)
        ext ⟨δ, f⟩
        simp only [hdirs, hiff, mem_insert_iff, mem_singleton_iff, Prod.mk.injEq]
        constructor
        · rintro ⟨j, rfl | rfl | rfl, rfl, rfl⟩ <;> simp [f1, f2, f3]
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          exacts [⟨i, Or.inl rfl, rfl, f1.symm⟩, ⟨i', Or.inr (Or.inl rfl), rfl, f2.symm⟩,
            ⟨i'', Or.inr (Or.inr rfl), rfl, f3.symm⟩]
    · obtain ⟨δ, δ', r, -, -, hne, hd⟩ := hD.dirsAt_crossing hL hS hs hx
      have hins : IsInside D.σ D.ρ (D.point i s) := ⟨b1, abs_lt.2 ⟨b2.lt_of_ne fun e =>
        hx ((hD.point_bound hs.1).2.2.2 e.symm), b3⟩⟩
      exact Or.inr (Or.inl ⟨hins, δ, δ', _, _, hne, hd⟩)
  · obtain ⟨i, s, hs, rfl⟩ := hmem e he p hp
    obtain ⟨j, u, hu, rfl⟩ := hmem e' he' p' hp'
    simp only [lift_fst] at hpp
    have hij : i ≠ j := fun e => by
      subst e
      exact hne (by rw [hD.point_injective i hpp])
    have hj : D.point i s ∈ D.seg j := hpp ▸ hu.mem_seg
    have hx : D.point i s ∉ D.ends i := fun hx => hne (Prod.ext hpp (by
      simp only [lift, ← hpp]
      rw [hL.height_end i _ hx, hL.height_end j _ (hD.mem_ends i j _ hx hj)]))
    obtain ⟨hsum, hnz⟩ := hL.height_cross i j hij _ hs.mem_seg hj hx
    obtain ⟨δ, δ', r, hr, hδ, -, hd⟩ := hD.dirsAt_crossing hL hS hs hx
    refine ⟨?_, ⟨δ, δ', _, _, r, hr, hδ, hd⟩, fun e'' he'' p'' hp'' hp1 => ?_⟩
    · simp only [lift, ← hpp]
      rw [show D.height j (D.point i s) - g (D.point i s) =
        -(D.height i (D.point i s) - g (D.point i s)) by linarith, mul_neg]
      exact neg_lt_zero.2 (mul_self_pos.2 hnz)
    · obtain ⟨k, v, hv, rfl⟩ := hmem e'' he'' p'' hp''
      simp only [lift_fst] at hp1
      by_cases hki : k = i
      · subst hki
        exact Or.inl (by rw [hD.point_injective k hp1])
      · obtain rfl : k = j := (hD.pair i j k _ hs.mem_seg hx hj (hp1 ▸ hv.mem_seg) hij
          (Ne.symm hki)).symm
        exact Or.inr (by rw [hD.point_injective k (hp1.trans hpp)])

/-- A drawing gives a diagram and a shear that turns its high edges into the high segments, each
of its edges into a part of one. -/
theorem IsValid.exists_diagram [Fintype ι] (hD : D.IsValid) :
    ∃ (S : Finset ((((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)) × Bool)) (g : ℝ × ℝ → ℝ),
      IsDiagram D.σ D.ρ S ∧ IsPiecewiseAffineOn g univ ∧ (∀ q, |g q| < 1) ∧
      (∀ e ∈ S, ∀ p ∈ liftedEdge e, |p.2 + g p.1| < 1) ∧
      (∀ e ∈ S, ∃ i, e.2 = D.high i ∧ (D.high i = true → ∀ p ∈ liftedEdge e,
        ∃ t ∈ Icc (0 : ℝ) 1, p.1 = D.point i t ∧ p.2 + g p.1 =
          D.height i (D.fst i) + t * (D.height i (D.lst i) - D.height i (D.fst i)))) ∧
      ∀ z : Fin 3 → ℝ, z ∈ highGraph S g ↔ ∃ i, D.high i = true ∧ ∃ t ∈ Icc (0 : ℝ) 1,
        (z 0, z 1) = D.point i t ∧ z 2 =
          D.height i (D.fst i) + t * (D.height i (D.lst i) - D.height i (D.fst i)) := by
  classical
  obtain ⟨g₀, c, hc, hg₀, hend, hcross⟩ := hD.exists_lift
  have hL : D.IsLift g₀ c := ⟨hc, hend, hcross⟩
  let cuts : Set (ι × ℝ × ℝ) := {z | D.Consec z.1 z.2.1 z.2.2}
  have hcuts : cuts.Finite :=
    (Set.finite_iUnion fun i => ((finite_singleton i).prod
      ((hD.finite_isCut i).prod (hD.finite_isCut i)))).subset fun z hz =>
        mem_iUnion.2 ⟨z.1, rfl, hz.1, hz.2.1⟩
  let S := hcuts.toFinset.image fun z =>
    ((D.lift g₀ z.1 z.2.1, D.lift g₀ z.1 z.2.2), D.high z.1)
  have hS : D.IsCutDiagram g₀ S := fun e => by
    simp only [S, Finset.mem_image, Set.Finite.mem_toFinset, cuts, mem_ofPred_eq, Prod.exists]
    exact ⟨fun ⟨i, t, t', h, he⟩ => ⟨i, t, t', h, he.symm⟩,
      fun ⟨i, t, t', h, he⟩ => ⟨i, t, t', h, he.symm⟩⟩
  have hdia := hD.isDiagram hL hS
  -- the plane pieces form a straight complex
  let Γ : Finset (Finset D.cutPoints) := hcuts.toFinset.attach.image fun z =>
    {⟨D.point z.1.1 z.1.2.1, mem_iUnion.2 ⟨_, _, ((hcuts.mem_toFinset).1 z.2).1, rfl⟩⟩,
      ⟨D.point z.1.1 z.1.2.2, mem_iUnion.2 ⟨_, _, ((hcuts.mem_toFinset).1 z.2).2.1, rfl⟩⟩}
  have hpair : ∀ A B : D.cutPoints, convexHull ℝ ((↑) '' (({A, B} : Finset D.cutPoints) :
      Set D.cutPoints)) = segment ℝ (A : ℝ × ℝ) B := fun A B => by
    rw [Finset.coe_pair, image_pair, convexHull_pair]
  have hΓ : IsStraightComplex Γ ((↑) : D.cutPoints → ℝ × ℝ) := by
    refine ⟨Subtype.val_injective, fun σ hσ => ?_, fun σ hσ τ hτ hne => ?_⟩
    · obtain ⟨⟨z, hz⟩, -, rfl⟩ := Finset.mem_image.1 hσ
      exact affineIndependent_image_pair fun e =>
        ((hcuts.mem_toFinset).1 hz).2.2.1.ne (hD.point_injective _ e)
    · obtain ⟨⟨z, hz⟩, -, rfl⟩ := Finset.mem_image.1 hσ
      obtain ⟨⟨z', hz'⟩, -, rfl⟩ := Finset.mem_image.1 hτ
      rintro x ⟨hx, hx'⟩
      rw [hpair] at hx hx'
      have hee : ((D.lift g₀ z.1 z.2.1, D.lift g₀ z.1 z.2.2), D.high z.1) ≠
          ((D.lift g₀ z'.1 z'.2.1, D.lift g₀ z'.1 z'.2.2), D.high z'.1) := fun e => by
        simp only [Prod.mk.injEq] at e
        refine hne ?_
        congr 1
        · exact Subtype.ext (congrArg Prod.fst e.1.1)
        · exact congrArg _ (Subtype.ext (congrArg Prod.fst e.1.2))
      obtain ⟨h1, h2⟩ := hdia.meet _ ((hS _).2 ⟨_, _, _, (hcuts.mem_toFinset).1 hz, rfl⟩) _
        ((hS _).2 ⟨_, _, _, (hcuts.mem_toFinset).1 hz', rfl⟩) hee ⟨hx, hx'⟩
      refine subset_convexHull ℝ _ ⟨⟨x, ?_⟩, ⟨?_, ?_⟩, rfl⟩
      · rcases h1 with rfl | rfl
        · exact mem_iUnion.2 ⟨_, _, ((hcuts.mem_toFinset).1 hz).1, rfl⟩
        · exact mem_iUnion.2 ⟨_, _, ((hcuts.mem_toFinset).1 hz).2.1, rfl⟩
      · simpa [Subtype.ext_iff] using h1
      · simpa [Subtype.ext_iff] using h2
  obtain ⟨f, hf, -, -, hfΓ⟩ := hΓ.exists_interpolation fun v => g₀ v
  obtain ⟨M, hM0, hM1, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ M < 1 ∧ ∀ v ∈ D.cutPoints, |g₀ v| ≤ M := by
    rcases D.cutPoints.eq_empty_or_nonempty with h | h
    · exact ⟨0, le_rfl, one_pos, by simp [h]⟩
    · obtain ⟨v, hv, hmax⟩ := Set.exists_max_image _ (fun v => |g₀ v|) hD.finite_cutPoints h
      exact ⟨|g₀ v|, abs_nonneg _, hg₀ v hv, hmax⟩
  set g : ℝ × ℝ → ℝ := fun q => max (-M) (min (f q) M) with hg
  have hgpiece : ∀ i t t', D.Consec i t t' → ∀ r ∈ Icc (0 : ℝ) 1,
      g (D.point i t + r • (D.point i t' - D.point i t)) =
        g₀ (D.point i t) + r * (g₀ (D.point i t') - g₀ (D.point i t)) := by
    intro i t t' h r hr
    let A : D.cutPoints := ⟨D.point i t, mem_iUnion.2 ⟨_, _, h.1, rfl⟩⟩
    let B : D.cutPoints := ⟨D.point i t', mem_iUnion.2 ⟨_, _, h.2.1, rfl⟩⟩
    have hAB : A ≠ B := fun e => h.2.2.1.ne (hD.point_injective i (congrArg Subtype.val e))
    have hmem : ({A, B} : Finset D.cutPoints) ∈ Γ := Finset.mem_image.2
      ⟨⟨(i, t, t'), hcuts.mem_toFinset.2 h⟩, Finset.mem_attach _ _, rfl⟩
    let w : D.cutPoints → ℝ := fun v => if v = A then 1 - r else r
    have hwA : w A = 1 - r := if_pos rfl
    have hwB : w B = r := if_neg hAB.symm
    have hw := hfΓ _ hmem w (fun v _ => by
        simp only [w]
        split_ifs <;> linarith [hr.1, hr.2])
      (by rw [Finset.sum_pair hAB, hwA, hwB]; ring)
    simp only [Finset.sum_pair hAB, hwA, hwB, A, B] at hw
    have hpt : D.point i t + r • (D.point i t' - D.point i t) =
        (1 - r) • D.point i t + r • D.point i t' := by module
    rw [← hpt] at hw
    simp only [g, hw]
    have ha := abs_le.1 (hM _ A.2)
    have hb := abs_le.1 (hM _ B.2)
    rw [min_eq_left (by nlinarith [hr.1, hr.2]), max_eq_right (by nlinarith [hr.1, hr.2])]
    ring
  have hpart : ∀ e ∈ S, ∃ i, e.2 = D.high i ∧ (D.high i = true → ∀ p ∈ liftedEdge e,
      ∃ t ∈ Icc (0 : ℝ) 1, p.1 = D.point i t ∧ p.2 + g p.1 =
        D.height i (D.fst i) + t * (D.height i (D.lst i) - D.height i (D.fst i))) := by
    intro e he
    obtain ⟨i, t, t', h, rfl⟩ := (hS _).1 he
    refine ⟨i, rfl, fun hi p hp => ?_⟩
    obtain ⟨r, hr, rfl⟩ := mem_liftedEdge_iff.1 hp
    refine ⟨t + r * (t' - t), h.mem_Icc ⟨by nlinarith [hr.1, h.2.2.1],
      by nlinarith [hr.2, h.2.2.1]⟩, ?_, ?_⟩
    · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, lift, point]
      module
    · simp only [Prod.snd_add, Prod.fst_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
        Prod.snd_sub, lift, smul_eq_mul, hgpiece i t t' h r hr, hD.height_high i hi t h.1.1,
        hD.height_high i hi t' h.2.1.1]
      ring
  refine ⟨S, g, hdia, ((isPiecewiseAffineOn_const (-M) _).max
    (hf.min (isPiecewiseAffineOn_const M _))), fun q => ?_, fun e he p hp => ?_, hpart,
    fun z => ?_⟩
  · refine lt_of_le_of_lt (abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩) hM1
  · obtain ⟨i, t, t', h, rfl⟩ := (hS _).1 he
    obtain ⟨r, hr, rfl⟩ := mem_liftedEdge_iff.1 hp
    simp only [Prod.snd_add, Prod.fst_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub,
      lift, smul_eq_mul, hgpiece i t t' h r hr]
    have ha := abs_lt.1 (hD.abs_height i _ h.1.mem_seg)
    have hb := abs_lt.1 (hD.abs_height i _ h.2.1.mem_seg)
    rw [abs_lt]
    constructor
    · linarith [lt_combo ha.1 hb.1 hr]
    · linarith [combo_lt ha.2 hb.2 hr]
  · constructor
    · rintro ⟨e, he, hf', hz⟩
      obtain ⟨i, hi, hpi⟩ := hpart e he
      obtain ⟨t, ht, h01, h2⟩ := hpi (hi ▸ hf') _ hz
      exact ⟨i, hi ▸ hf', t, ht, h01, by simpa using h2⟩
    · rintro ⟨i, hi, s, hs, h01, h2⟩
      obtain ⟨t, t', h, hst⟩ := hD.exists_consec_mem i hs
      have hd : 0 < t' - t := sub_pos.2 h.2.2.1
      set r := (s - t) / (t' - t)
      have hr : r ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith [hst.1]) hd.le, (div_le_one hd).2 (by linarith [hst.2])⟩
      have hs' : s = t + r * (t' - t) := by rw [div_mul_cancel₀ _ hd.ne']; ring
      have e1 : (z 0, z 1) = D.point i t + r • (D.point i t' - D.point i t) := by
        rw [h01, hs']
        simp only [point]
        module
      refine ⟨_, (hS _).2 ⟨i, t, t', h, rfl⟩, hi, mem_liftedEdge_iff.2 ⟨r, hr, ?_⟩⟩
      refine Prod.ext ?_ ?_
      · simpa [lift] using e1.symm
      · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul, lift]
        rw [e1, hgpiece i t t' h r hr, hD.height_high i hi t h.1.1, hD.height_high i hi t' h.2.1.1,
          h2, hs']
        ring

end Drawing

end HandleCalculus.Shadow
