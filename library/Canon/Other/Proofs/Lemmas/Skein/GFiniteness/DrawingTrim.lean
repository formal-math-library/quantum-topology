import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.Layered
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.SweepLevels

/-!
# Moving the lines between the slices of a drawing

A slice without coupons can give a thin slab of vertical strands at its bottom to the slice below
it, and a slice that starts from no ends can take an empty slab below it.

## Main statements

* `Canon.Skein.IsSlice.trim`: a slab of vertical strands at the bottom of a slice.
* `Canon.Skein.IsSlice.extend`: an empty slab below a slice that starts from no ends.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.Skein

open RibbonExamples (Space)
open RibbonTangle (restrict_ribbonSet)

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {P : SpacePicture κ Coupon} {a b c d : ℝ}

/-- Regions with the same points of a picture cut out the same part of it. -/
lemma RibbonPicture.restrict_congr (P : SpacePicture κ Coupon) {U U' : Set Space}
    (h : ∀ z ∈ P.points, z ∈ U ↔ z ∈ U') : P.restrict U = P.restrict U' := by
  refine Prod.ext (Set.ext fun r => ?_) (Set.ext fun q => ?_)
  · exact and_congr_right fun hr => h _ (.inl ⟨r, hr, rfl⟩)
  · exact and_congr_right fun hq => exists_congr fun p => h _ (.inr (mem_iUnion₂.2 ⟨q, hq, p, rfl⟩))

/-- A part of a picture without coupons has none. -/
lemma RibbonPicture.coupons_restrict (hQ : P.coupons = ∅) (U : Set Space) :
    (P.restrict U).coupons = ∅ :=
  subset_eq_empty (fun _ hq => hq.1) hQ

/-- Without coupons the part of a part is the part in both regions. -/
lemma RibbonPicture.restrict_restrict_inter (hQ : P.coupons = ∅) (U U' : Set Space) :
    (P.restrict U).restrict U' = P.restrict (U ∩ U') :=
  Prod.ext (Set.ext fun _ => and_assoc)
    ((coupons_restrict (coupons_restrict hQ U) U').trans (coupons_restrict hQ _).symm)

/-- The parts of some strands that lie in a region are the strands of the picture there, when
nothing else is in the region. -/
lemma IsStrands.restrict {P : SpacePicture κ Coupon} {n k : ℕ} {e : Fin n → TangleEnd κ}
    {lo hi : Fin n → ℝ} {γ : Fin n → ℝ → Space}
    (h : IsStrands P e lo hi γ) (U : Set (Space)) (g : Fin k → Fin n)
    {e' : Fin k → TangleEnd κ} (he : ∀ j, e' j = e (g j)) {a b : Fin k → ℝ}
    (hab : ∀ j, lo (g j) ≤ a j ∧ b j ≤ hi (g j))
    (hin : ∀ j, ∀ y ∈ Icc (a j) (b j), γ (g j) y ∈ U)
    (hcover : ∀ i, ∀ y ∈ Icc (lo i) (hi i), γ i y ∈ U → ∃ j, g j = i ∧ y ∈ Icc (a j) (b j)) :
    IsStrands (P.restrict U) e' a b fun j => γ (g j) := by
  obtain ⟨hc, hy, hset, hrib⟩ := h
  have hsub : ∀ j, Icc (a j) (b j) ⊆ Icc (lo (g j)) (hi (g j)) := fun j =>
    Icc_subset_Icc (hab j).1 (hab j).2
  refine ⟨fun j => (hc _).mono (hsub j), fun j y hyj => hy _ y (hsub j hyj),
    Subset.antisymm ?_ (iUnion_subset fun j => ?_), fun d hd => ⟨(hrib d hd.1).1, ?_⟩⟩
  · rintro _ ⟨d, ⟨hd, hdU⟩, rfl⟩
    have hmem : d.framed.proj ∈ P.ribbonSet := ⟨d, hd, rfl⟩
    rw [hset, mem_iUnion] at hmem
    obtain ⟨i, y, hyi, hz⟩ := hmem
    change d.framed.proj ∈ U at hdU
    rw [← hz] at hdU
    obtain ⟨j, rfl, hyj⟩ := hcover i y hyi hdU
    exact mem_iUnion.2 ⟨j, y, hyj, hz⟩
  · rintro _ ⟨y, hyj, rfl⟩
    have hmem : γ (g j) y ∈ P.ribbonSet := hset ▸ mem_iUnion.2 ⟨g j, y, hsub j hyj, rfl⟩
    obtain ⟨d, hd, hde⟩ := hmem
    exact ⟨d, ⟨hd, (show d.framed.proj = _ from hde) ▸ hin j y hyj⟩, hde⟩
  · intro j y hyj hd'
    rw [he j]
    exact (hrib d hd.1).2 (g j) y ⟨(hab j).1.trans_lt hyj.1, hyj.2.trans_le (hab j).2⟩ hd'

/-- A point at a height in an interval is in its slab. -/
private lemma mem_slab {z : Space} {y : ℝ} (hz : z 1 = y) (hy : y ∈ Icc c d) :
    z ∈ {z : Space | z 1 ∈ Icc c d} :=
  show z 1 ∈ Icc c d from hz.symm ▸ hy

/-- The height of a point in a slab is in its interval. -/
private lemma of_mem_slab {z : Space} {y : ℝ} (hz : z 1 = y)
    (h : z ∈ {z : Space | z 1 ∈ Icc c d}) : y ∈ Icc c d :=
  hz ▸ h

/-- Vertical strands in a thinner slab. -/
lemma IsVertical.restrict_slab {s : List (TangleEnd κ)} (h : IsVertical P s a b) (hc : a ≤ c)
    (hd : d ≤ b) : IsVertical (P.restrict {z | z 1 ∈ Icc c d}) s c d := by
  obtain ⟨hQ, γ, hγ, hlt⟩ := h
  refine ⟨RibbonPicture.coupons_restrict hQ _, γ,
    hγ.restrict _ id (fun _ => rfl) (fun _ => ⟨hc, hd⟩) (fun j y hy => ?_) fun i y hy hU => ?_,
    fun i j hij y hy => hlt i j hij y (Icc_subset_Icc hc hd hy)⟩
  · exact mem_slab (hγ.2.1 j y (Icc_subset_Icc hc hd hy)) hy
  · exact ⟨i, rfl, of_mem_slab (hγ.2.1 i y hy) hU⟩

/-- Vertical strands on both sides of a line are vertical strands. -/
lemma IsVertical.append {U U' : Set Space} {l r : List (TangleEnd κ)}
    (hl : IsVertical (P.restrict U) l a b) (hr : IsVertical (P.restrict U') r a b)
    (hlt : ∀ u ∈ U, ∀ v ∈ U', u 1 = v 1 → u 0 < v 0) :
    IsVertical (P.restrict (U ∪ U')) (l ++ r) a b := by
  obtain ⟨hQl, γ, ⟨hcl, hyl, hsl, hrl⟩, hol⟩ := hl
  obtain ⟨hQr, δ, ⟨hcr, hyr, hsr, hrr⟩, hor⟩ := hr
  have hU : ∀ i, ∀ y ∈ Icc a b, γ i y ∈ U := fun i y hy => by
    have hm : γ i y ∈ (P.restrict U).ribbonSet := hsl ▸ mem_iUnion.2 ⟨i, y, hy, rfl⟩
    rw [restrict_ribbonSet] at hm
    exact hm.2
  have hU' : ∀ i, ∀ y ∈ Icc a b, δ i y ∈ U' := fun i y hy => by
    have hm : δ i y ∈ (P.restrict U').ribbonSet := hsr ▸ mem_iUnion.2 ⟨i, y, hy, rfl⟩
    rw [restrict_ribbonSet] at hm
    exact hm.2
  have hget : ∀ i : Fin (l ++ r).length, (l ++ r).get i =
      Fin.append l.get r.get (Fin.cast List.length_append i) := by
    intro i
    obtain ⟨i, rfl⟩ : ∃ i', Fin.cast List.length_append.symm i' = i :=
      ⟨Fin.cast List.length_append i, rfl⟩
    revert i
    refine Fin.addCases (fun i => ?_) fun i => ?_
    · simp [List.getElem_append_left]
    · simp [List.getElem_append_right]
  have hall : IsStrands (P.restrict (U ∪ U')) (Fin.append l.get r.get) (fun _ => a) (fun _ => b)
      (Fin.append γ δ) := by
    refine ⟨?_, ?_, ?_, fun e he =>
      ⟨he.2.elim (fun h => (hrl e ⟨he.1, h⟩).1) fun h => (hrr e ⟨he.1, h⟩).1, ?_⟩⟩
    · refine Fin.addCases (fun i => ?_) fun i => ?_
      · simpa using hcl i
      · simpa using hcr i
    · refine Fin.addCases (fun i => ?_) fun i => ?_
      · simpa using hyl i
      · simpa using hyr i
    · rw [restrict_ribbonSet, inter_union_distrib_left, ← restrict_ribbonSet,
        ← restrict_ribbonSet, hsl, hsr]
      ext z
      simp only [mem_union, mem_iUnion, mem_image]
      constructor
      · rintro (⟨i, h⟩ | ⟨i, h⟩)
        exacts [⟨Fin.castAdd _ i, by simpa using h⟩, ⟨Fin.natAdd _ i, by simpa using h⟩]
      · rintro ⟨i, h⟩
        revert h
        refine Fin.addCases (fun i h => .inl ⟨i, by simpa using h⟩)
          (fun i h => .inr ⟨i, by simpa using h⟩) i
    · refine Fin.addCases (fun i => ?_) fun i => ?_
      · simp only [Fin.append_left]
        exact fun y hy h => (hrl e ⟨he.1, h ▸ hU i y (Ioo_subset_Icc_self hy)⟩).2 i y hy h
      · simp only [Fin.append_right]
        exact fun y hy h => (hrr e ⟨he.1, h ▸ hU' i y (Ioo_subset_Icc_self hy)⟩).2 i y hy h
  have h' := hall.restrict (U ∪ U') (Fin.cast List.length_append)
    (e' := (l ++ r).get) hget (a := fun _ => a) (b := fun _ => b) (fun _ => ⟨le_rfl, le_rfl⟩)
    (fun j y hy => ?_) fun i y hy _ => ⟨Fin.cast List.length_append.symm i, by simp, hy⟩
  · rw [RibbonPicture.restrict_restrict P subset_rfl] at h'
    refine ⟨eq_empty_iff_forall_notMem.2 fun q hq => ?_, _, h', fun i j hij y hy => ?_⟩
    · obtain ⟨p, hp | hp⟩ := hq.2
      exacts [eq_empty_iff_forall_notMem.1 hQl q ⟨hq.1, p, hp⟩,
        eq_empty_iff_forall_notMem.1 hQr q ⟨hq.1, p, hp⟩]
    · obtain ⟨i, rfl⟩ : ∃ i', Fin.cast List.length_append.symm i' = i :=
        ⟨Fin.cast List.length_append i, rfl⟩
      obtain ⟨j, rfl⟩ : ∃ j', Fin.cast List.length_append.symm j' = j :=
        ⟨Fin.cast List.length_append j, rfl⟩
      simp only [Fin.cast_cast, Fin.cast_eq_self]
      have hij' : i < j := hij
      revert i j
      refine Fin.addCases (fun i => ?_) (fun i => ?_) <;>
        refine Fin.addCases (fun j => ?_) (fun j => ?_) <;> intro _ h <;>
        simp only [Fin.append_left, Fin.append_right]
      · exact hol i j h y hy
      · exact hlt _ (hU i y hy) _ (hU' j y hy) ((hyl i y hy).trans (hyr j y hy).symm)
      · exact absurd h (by simp only [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd]; omega)
      · exact hor i j (by simp only [Fin.lt_def, Fin.val_natAdd] at h ⊢; omega) y hy
  · revert hy
    refine Fin.addCases (fun i hy => ?_) (fun i hy => ?_) (Fin.cast List.length_append j)
    · simpa using .inl (hU i y hy)
    · simpa using .inr (hU' i y hy)

/-- A picture of no strands is one between any two levels. -/
lemma IsVertical.of_nil (h : IsVertical P [] a b) : IsVertical P [] c d := by
  obtain ⟨hQ, γ, ⟨-, -, hset, hrib⟩, -⟩ := h
  exact ⟨hQ, γ, ⟨fun i => i.elim0, fun i => i.elim0, hset.trans (by simp),
    fun e he => ⟨(hrib e he).1, fun i => i.elim0⟩⟩, fun i => i.elim0⟩

/-- An elementary tangle without coupons has vertical strands at its bottom. -/
lemma IsElementary.trim {g : SlicedTangle.Generator κ Coupon} (h : IsElementary P a b g)
    (hQ : P.coupons = ∅) : ∃ c ∈ Ioo a b,
      IsVertical (P.restrict {z | z 1 ∈ Icc a c}) g.src a c ∧
        IsElementary (P.restrict {z | z 1 ∈ Icc c b}) c b g := by
  have hQ' := RibbonPicture.coupons_restrict hQ
  cases g with
  | crossing x y o =>
    obtain ⟨-, γ, m, hm, hγ, hlo, hhi, heq, hdepth⟩ := h
    obtain ⟨c, hac, hcm⟩ := exists_between hm.1
    have hcb : c ≤ b := (hcm.trans hm.2).le
    refine ⟨c, ⟨hac, hcm.trans hm.2⟩, ⟨hQ' _, γ, hγ.restrict _ id
      (e' := (SlicedTangle.Generator.crossing (Coupon := Coupon) x y o).src.get)
      (Fin.forall_fin_two.2 ⟨rfl, rfl⟩) (fun _ => ⟨le_rfl, hcb⟩) (fun j u hu => ?_)
      (fun i u hu hU => ⟨i, rfl, of_mem_slab (hγ.2.1 i u hu) hU⟩), fun i j hij u hu => ?_⟩,
      hQ' _, γ, m, ⟨hcm, hm.2⟩, hγ.restrict _ id (fun _ => rfl) (fun _ => ⟨hac.le, le_rfl⟩)
        (fun j u hu => mem_slab (hγ.2.1 j u ⟨hac.le.trans hu.1, hu.2⟩) hu)
        (fun i u hu hU => ⟨i, rfl, of_mem_slab (hγ.2.1 i u hu) hU⟩),
      fun t ht => hlo t ⟨hac.le.trans ht.1, ht.2⟩, hhi, heq, hdepth⟩
    · exact mem_slab (hγ.2.1 j u ⟨hu.1, hu.2.trans hcb⟩) hu
    · have hi : (i : ℕ) = 0 := by have : (j : ℕ) < 2 := j.2; omega
      have hj : (j : ℕ) = 1 := by have : (j : ℕ) < 2 := j.2; omega
      rw [show i = (0 : Fin 2) from Fin.ext hi, show j = (1 : Fin 2) from Fin.ext hj]
      exact hlo u ⟨hu.1, hu.2.trans_lt hcm⟩
  | cup x =>
    obtain ⟨-, γ, m, hm, hγ, heq, hlt⟩ := h
    obtain ⟨c, hac, hcm⟩ := exists_between hm.1
    exact ⟨c, ⟨hac, hcm.trans hm.2⟩, ⟨hQ' _, _, hγ.restrict _ Fin.elim0
      (e' := (SlicedTangle.Generator.cup (Coupon := Coupon) x).src.get) (a := fun _ => a)
      (b := fun _ => c)
      (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
      (fun i u hu hU => absurd (of_mem_slab (hγ.2.1 i u hu) hU).2 (not_le.2 (hcm.trans_le hu.1))),
      fun i => i.elim0⟩, hQ' _, γ, m, ⟨hcm, hm.2⟩, hγ.restrict _ id (fun _ => rfl)
        (fun _ => ⟨le_rfl, le_rfl⟩)
        (fun j u hu => mem_slab (hγ.2.1 j u hu) ⟨hcm.le.trans hu.1, hu.2⟩)
        (fun i u hu _ => ⟨i, rfl, hu⟩), heq, hlt⟩
  | cap x =>
    obtain ⟨-, γ, m, hm, hγ, heq, hlt⟩ := h
    obtain ⟨c, hac, hcm⟩ := exists_between hm.1
    refine ⟨c, ⟨hac, hcm.trans hm.2⟩, ⟨hQ' _, γ, hγ.restrict _ id
      (e' := (SlicedTangle.Generator.cap (Coupon := Coupon) x).src.get)
      (Fin.forall_fin_two.2 ⟨rfl, rfl⟩) (fun _ => ⟨le_rfl, hcm.le⟩) (fun j u hu => ?_)
      (fun i u hu hU => ⟨i, rfl, of_mem_slab (hγ.2.1 i u hu) hU⟩), fun i j hij u hu => ?_⟩,
      hQ' _, γ, m, ⟨hcm, hm.2⟩, hγ.restrict _ id (fun _ => rfl) (fun _ => ⟨hac.le, le_rfl⟩)
        (fun j u hu => mem_slab (hγ.2.1 j u ⟨hac.le.trans hu.1, hu.2⟩)
          ⟨hu.1, hu.2.trans hm.2.le⟩)
        (fun i u hu hU => ⟨i, rfl, (of_mem_slab (hγ.2.1 i u hu) hU).1, hu.2⟩), heq,
      fun t ht => hlt t ⟨hac.le.trans ht.1, ht.2⟩⟩
    · exact mem_slab (hγ.2.1 j u ⟨hu.1, hu.2.trans hcm.le⟩) hu
    · have hi : (i : ℕ) = 0 := by have : (j : ℕ) < 2 := j.2; omega
      have hj : (j : ℕ) = 1 := by have : (j : ℕ) < 2 := j.2; omega
      rw [show i = (0 : Fin 2) from Fin.ext hi, show j = (1 : Fin 2) from Fin.ext hj]
      exact hlt u ⟨hu.1, hu.2.trans_lt hcm⟩
  | coupon box =>
    obtain ⟨_, _, _, _, -, -, -, -, hsing, -⟩ := h
    exact absurd (hQ.symm.trans hsing) (singleton_ne_empty _).symm

/-- A slice without coupons gives a slab of vertical strands at its bottom. -/
theorem IsSlice.trim {x : SlicedTangle.Slice κ Coupon} (h : IsSlice P x a b)
    (hQ : P.coupons = ∅) : ∃ c ∈ Ioo a b,
      IsVertical (P.restrict {z | z 1 ∈ Icc a c}) x.src a c ∧ IsSlice P x c b := by
  obtain ⟨p, q, hp, hq, hpq, hz, hl, hm, hr⟩ := h
  obtain ⟨c, hc, hlow, hhigh⟩ := hm.trim (RibbonPicture.coupons_restrict hQ _)
  have hl₁ := hl.restrict_slab (c := a) (d := c) le_rfl hc.2.le
  have hr₁ := hr.restrict_slab (c := a) (d := c) le_rfl hc.2.le
  have hl₂ := hl.restrict_slab (c := c) (d := b) hc.1.le le_rfl
  have hr₂ := hr.restrict_slab (c := c) (d := b) hc.1.le le_rfl
  rw [RibbonPicture.restrict_restrict_inter hQ] at hlow hhigh hl₁ hr₁ hl₂ hr₂
  refine ⟨c, hc, ?_, p, q, hp.mono (Icc_subset_Icc_left hc.1.le),
    hq.mono (Icc_subset_Icc_left hc.1.le), fun y hy => hpq y ⟨hc.1.le.trans hy.1, hy.2⟩,
    fun z hz' hy => hz z hz' ⟨hc.1.le.trans hy.1, hy.2⟩, ?_, ?_, ?_⟩
  · refine (congrArg (IsVertical · _ _ _) (P.restrict_congr fun z hz' => ?_)).mp
      (hl₁.append (hlow.append hr₁ ?_) ?_)
    · simp only [mem_union, mem_inter_iff, mem_ofPred_eq]
      constructor
      · rintro (⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩) <;> exact h
      · intro hy
        have hab : z 1 ∈ Icc a b := ⟨hy.1, hy.2.trans hc.2.le⟩
        obtain ⟨h1, h2⟩ := hz z hz' hab
        rcases lt_or_gt_of_ne h1 with h' | h'
        · exact .inl ⟨⟨hab, h'⟩, hy⟩
        rcases lt_or_gt_of_ne h2 with h'' | h''
        · exact .inr (.inl ⟨⟨hab, h', h''⟩, hy⟩)
        · exact .inr (.inr ⟨⟨hab, h''⟩, hy⟩)
    · rintro u ⟨⟨-, -, hu⟩, -⟩ v ⟨⟨-, hv⟩, -⟩ he
      rw [← he] at hv
      linarith
    · rintro u ⟨⟨hu1, hu⟩, -⟩ v (⟨⟨-, hv, -⟩, -⟩ | ⟨⟨-, hv⟩, -⟩) he <;> rw [← he] at hv
      · linarith
      · linarith [hpq _ hu1]
  · rw [P.restrict_congr fun z _ => ?_]
    exacts [hl₂, ⟨fun h => ⟨⟨⟨hc.1.le.trans h.1.1, h.1.2⟩, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩]
  · rw [P.restrict_congr fun z _ => ?_]
    exacts [hhigh, ⟨fun h => ⟨⟨⟨hc.1.le.trans h.1.1, h.1.2⟩, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩]
  · rw [P.restrict_congr fun z _ => ?_]
    exacts [hr₂, ⟨fun h => ⟨⟨⟨hc.1.le.trans h.1.1, h.1.2⟩, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩]

/-- A slice that starts from no ends takes an empty slab below it. -/
theorem IsSlice.extend {x : SlicedTangle.Slice κ Coupon} (h : IsSlice P x c b)
    (hQ : P.coupons = ∅) (hx : x.src = []) (hac : a ≤ c) (hcb : c ≤ b)
    (hempty : ∀ z ∈ P.points, z 1 ∉ Icc a c) : IsSlice P x a b := by
  obtain ⟨l, g, r⟩ := x
  obtain ⟨rfl, hgs, rfl⟩ : l = [] ∧ g.src = [] ∧ r = [] := by
    simpa [SlicedTangle.Slice.src] using hx
  obtain ⟨p, q, hp, hq, hpq, hz, hl, hm, hr⟩ := h
  have hmax : ∀ y ∈ Icc a b, max y c ∈ Icc c b := fun y hy => ⟨le_max_right _ _, max_le hy.2 hcb⟩
  have hcont : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc c b) →
      ContinuousOn (fun y => f (max y c)) (Icc a b) := fun hf =>
    hf.comp (continuous_id.max continuous_const).continuousOn hmax
  have habove : ∀ z ∈ P.points, z 1 ∈ Icc a b → c ≤ z 1 ∧ max (z 1) c = z 1 := fun z hz hy => by
    have : c ≤ z 1 := le_of_lt (lt_of_not_ge fun h => hempty z hz ⟨hy.1, h⟩)
    exact ⟨this, max_eq_left this⟩
  have hreg : ∀ (S : ℝ → Space → Prop), ∀ z ∈ P.points,
      (z 1 ∈ Icc a b ∧ S (max (z 1) c) z) ↔ (z 1 ∈ Icc c b ∧ S (z 1) z) := fun S z hz' => by
    constructor
    · rintro ⟨hy, h⟩
      obtain ⟨h1, h2⟩ := habove z hz' hy
      exact ⟨⟨h1, hy.2⟩, h2 ▸ h⟩
    · rintro ⟨hy, h⟩
      exact ⟨⟨hac.trans hy.1, hy.2⟩, (max_eq_left hy.1).symm ▸ h⟩
  refine ⟨fun y => p (max y c), fun y => q (max y c), hcont hp, hcont hq,
    fun y hy => hpq _ (hmax y hy), fun z hz' hy => ?_, ?_, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := habove z hz' hy
    show z 0 ≠ p (max (z 1) c) ∧ z 0 ≠ q (max (z 1) c)
    rw [h2]
    exact hz z hz' ⟨h1, hy.2⟩
  all_goals rw [P.restrict_congr fun z hz' => ?_]
  · exact hl.of_nil
  · exact hreg (fun y z => z 0 < p y) z hz'
  · cases g with
    | cup x =>
      obtain ⟨h0, γ, m, hm', h'⟩ := hm
      exact ⟨h0, γ, m, ⟨hac.trans_lt hm'.1, hm'.2⟩, h'⟩
    | crossing x y o => simp [SlicedTangle.Generator.src] at hgs
    | cap x => simp [SlicedTangle.Generator.src] at hgs
    | coupon box =>
      obtain ⟨_, _, _, _, -, -, -, -, hsing, -⟩ := hm
      exact absurd ((RibbonPicture.coupons_restrict hQ _).symm.trans hsing)
        (singleton_ne_empty _).symm
  · exact hreg (fun y z => p y < z 0 ∧ z 0 < q y) z hz'
  · exact hr.of_nil
  · exact hreg (fun y z => q y < z 0) z hz'

end Canon.Skein

end
