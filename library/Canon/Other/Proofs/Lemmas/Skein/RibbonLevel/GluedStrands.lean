import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.DrawingTrim

/-!
# Strands continued downwards

When vertical strands in a slab end at the points where the strands of a picture above the slab
begin, and carry the same ends there, they continue them: vertical strands stay vertical and an
elementary tangle stays that tangle over the larger range of heights.

## Main results

* `Canon.Skein.IsStrands.exists_glue`, `Canon.Skein.IsVertical.glue_below`,
  `Canon.Skein.IsElementary.extend_below`.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff

namespace Canon.Skein

open RibbonExamples (Space)
open RibbonTangle (restrict_ribbonSet IsEnd)

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {P : SpacePicture κ Coupon} {U U' : Set Space} {a b m : ℝ}

/-- Increasingly listed points with the same set are the same. -/
lemma eq_of_range_eq {n : ℕ} {f g : Fin n → Space} (hf : StrictMono fun i => f i 0)
    (hg : StrictMono fun i => g i 0) (h : range f = range g) : f = g := by
  have hx : (fun i => f i 0) = fun i => g i 0 := (hf.range_inj hg).1 <| by
    rw [show (fun i => f i 0) = (fun z : Space => z 0) ∘ f from rfl,
      show (fun i => g i 0) = (fun z : Space => z 0) ∘ g from rfl, range_comp, range_comp, h]
  funext i
  obtain ⟨j, hj⟩ : f i ∈ range g := h ▸ mem_range_self i
  obtain rfl : j = i := hg.injective (show g j 0 = g i 0 by rw [hj]; exact congrFun hx i)
  exact hj.symm

/-- The points of strands at a level. -/
lemma IsStrands.ribbonSet_level {n : ℕ} {e : Fin n → TangleEnd κ} {lo hi : Fin n → ℝ}
    {γ : Fin n → ℝ → Space} (h : IsStrands P e lo hi γ) (y : ℝ) :
    {z ∈ P.ribbonSet | z 1 = y} = (γ · y) '' {i | y ∈ Icc (lo i) (hi i)} := by
  ext z
  constructor
  · rintro ⟨hz, rfl⟩
    rw [h.2.2.1, mem_iUnion] at hz
    obtain ⟨i, u, hu, rfl⟩ := hz
    have e : γ i u 1 = u := h.2.1 i u hu
    rw [e]
    exact ⟨i, hu, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨h.2.2.1 ▸ mem_iUnion.2 ⟨i, y, hi, rfl⟩, h.2.1 i y hi⟩

/-- The points at a level are the same in the part below it and in the part above it. -/
lemma level_restrict_eq (hlev : ∀ z ∈ P.ribbonSet, z 1 = m → (z ∈ U ↔ z ∈ U')) :
    {z ∈ (P.restrict U).ribbonSet | z 1 = m} = {z ∈ (P.restrict U').ribbonSet | z 1 = m} := by
  rw [restrict_ribbonSet, restrict_ribbonSet]
  exact Set.ext fun z => ⟨fun h => ⟨⟨h.1.1, (hlev z h.1.1 h.2).1 h.1.2⟩, h.2⟩,
    fun h => ⟨⟨h.1.1, (hlev z h.1.1 h.2).2 h.1.2⟩, h.2⟩⟩

/-- Strands above a level and strands below it that end at their lowest points make strands. -/
lemma IsStrands.exists_glue {n k : ℕ} {e : Fin n → TangleEnd κ} {e₀ : Fin k → TangleEnd κ}
    {lo lo' hi : Fin n → ℝ} {γ : Fin n → ℝ → Space} {δ : Fin k → ℝ → Space}
    (h : IsStrands (P.restrict U') e lo hi γ)
    (hl : IsStrands (P.restrict U) e₀ (fun _ => a) (fun _ => m) δ) (g : Fin k → Fin n)
    (hg : Function.Injective g) (he : ∀ j, e₀ j = e (g j)) (ham : a ≤ m)
    (hlo : ∀ j, lo (g j) = m ∧ m ≤ hi (g j) ∧ lo' (g j) = a ∧ δ j m = γ (g j) m)
    (hrest : ∀ i, i ∉ range g → lo' i = lo i)
    (hU : ∀ z ∈ U, z 1 ≤ m) (hU' : ∀ z ∈ U', m ≤ z 1)
    (hend : ∀ j, ∀ d ∈ P.ribbons, d.framed.proj = δ j m → IsEnd d (e₀ j)) :
    ∃ γ' : Fin n → ℝ → Space, IsStrands (P.restrict (U ∪ U')) e lo' hi γ' ∧
      (∀ i y, m ≤ y → γ' i y = γ i y) ∧ ∀ j, ∀ y ≤ m, γ' (g j) y = δ j y := by
  obtain ⟨hc, hy, hset, hrib⟩ := h
  obtain ⟨hcl, hyl, hsetl, hribl⟩ := hl
  classical
  set γ' : Fin n → ℝ → Space := fun i y =>
    if h : (∃ j, g j = i) ∧ y < m then δ h.1.choose y else γ i y with hγ'
  have hup : ∀ i y, m ≤ y → γ' i y = γ i y := fun i y hm =>
    dif_neg fun h => (not_lt.2 hm) h.2
  have hdown : ∀ j, ∀ y ≤ m, γ' (g j) y = δ j y := fun j y hm => by
    rcases hm.eq_or_lt with rfl | hlt
    · rw [hup _ _ le_rfl, (hlo j).2.2.2]
    · have h : (∃ j', g j' = g j) ∧ y < m := ⟨⟨j, rfl⟩, hlt⟩
      rw [hγ']
      exact (dif_pos h).trans (congrArg (fun i => δ i y) (hg h.1.choose_spec))
  have hmemU' : ∀ i, ∀ y ∈ Icc (lo i) (hi i), γ i y ∈ U' := fun i y hyi => by
    have hm : γ i y ∈ (P.restrict U').ribbonSet := hset ▸ mem_iUnion.2 ⟨i, y, hyi, rfl⟩
    rw [restrict_ribbonSet] at hm
    exact hm.2
  have hother : ∀ i, i ∉ range g → ∀ y ∈ Icc (lo' i) (hi i),
      y ∈ Icc (lo i) (hi i) ∧ m ≤ y := fun i hi' y hyi => by
    rw [hrest i hi'] at hyi
    exact ⟨hyi, hy i y hyi ▸ hU' _ (hmemU' i y hyi)⟩
  refine ⟨γ', ⟨fun i => ?_, fun i y hyi => ?_, ?_, fun d hd => ?_⟩, hup, hdown⟩
  · by_cases hi' : i ∈ range g
    · obtain ⟨j, rfl⟩ := hi'
      obtain ⟨h1, h2, h3, -⟩ := hlo j
      rw [h3, ← Icc_union_Icc_eq_Icc ham h2]
      refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
      · exact (hcl j).congr fun y hy' => hdown j y hy'.2
      · exact (h1 ▸ hc (g j)).congr fun y hy' => hup _ y hy'.1
    · rw [hrest i hi']
      exact (hc i).congr fun y hy' => hup i y (hother i hi' y (by rwa [hrest i hi'])).2
  · by_cases hi' : i ∈ range g
    · obtain ⟨j, rfl⟩ := hi'
      obtain ⟨h1, -, h3, -⟩ := hlo j
      rcases le_total y m with hym | hym
      · rw [hdown j y hym]
        exact hyl j y ⟨h3 ▸ hyi.1, hym⟩
      · rw [hup _ y hym]
        exact hy _ y ⟨h1.trans_le hym, hyi.2⟩
    · obtain ⟨hyi', hym⟩ := hother i hi' y hyi
      rw [hup i y hym]
      exact hy i y hyi'
  · rw [restrict_ribbonSet, inter_union_distrib_left, ← restrict_ribbonSet, ← restrict_ribbonSet,
      hset, hsetl]
    ext z
    constructor
    · rintro (hz | hz) <;> obtain ⟨i, y, hyi, rfl⟩ := mem_iUnion.1 hz
      · exact mem_iUnion.2 ⟨g i, y, ⟨(hlo i).2.2.1.trans_le hyi.1, hyi.2.trans (hlo i).2.1⟩,
          hdown i y hyi.2⟩
      · have hym : m ≤ y := hy i y hyi ▸ hU' _ (hmemU' i y hyi)
        refine mem_iUnion.2 ⟨i, y, ⟨?_, hyi.2⟩, hup i y hym⟩
        by_cases hi' : i ∈ range g
        · obtain ⟨j, rfl⟩ := hi'
          rw [(hlo j).2.2.1]
          exact ham.trans hym
        · rw [hrest i hi']
          exact hyi.1
    · intro hz
      obtain ⟨i, y, hyi, rfl⟩ := mem_iUnion.1 hz
      by_cases hi' : i ∈ range g
      · obtain ⟨j, rfl⟩ := hi'
        rcases le_total y m with hym | hym
        · exact .inl (mem_iUnion.2 ⟨j, y, ⟨(hlo j).2.2.1 ▸ hyi.1, hym⟩, (hdown j y hym).symm⟩)
        · exact .inr (mem_iUnion.2
            ⟨g j, y, ⟨(hlo j).1.trans_le hym, hyi.2⟩, (hup _ y hym).symm⟩)
      · obtain ⟨hyi', hym⟩ := hother i hi' y hyi
        exact .inr (mem_iUnion.2 ⟨i, y, hyi', (hup i y hym).symm⟩)
  · have hfl : IsFramedLeft d :=
      hd.2.elim (fun h => (hribl d ⟨hd.1, h⟩).1) fun h => (hrib d ⟨hd.1, h⟩).1
    refine ⟨hfl, fun i y hyi heq => ?_⟩
    by_cases hi' : i ∈ range g
    · obtain ⟨j, rfl⟩ := hi'
      rcases lt_trichotomy y m with hym | rfl | hym
      · rw [hdown j y hym.le] at heq
        have hm : d.framed.proj ∈ (P.restrict U).ribbonSet := by
          rw [hsetl, heq]
          exact mem_iUnion.2 ⟨j, y, ⟨(hlo j).2.2.1 ▸ hyi.1.le, hym.le⟩, rfl⟩
        rw [restrict_ribbonSet] at hm
        exact he j ▸ (hribl d ⟨hd.1, hm.2⟩).2 j y ⟨(hlo j).2.2.1 ▸ hyi.1, hym⟩ heq
      · rw [hdown j y le_rfl] at heq
        exact he j ▸ hend j d hd.1 heq
      · rw [hup _ y hym.le] at heq
        have hyI : y ∈ Ioo (lo (g j)) (hi (g j)) := ⟨(hlo j).1.trans_lt hym, hyi.2⟩
        exact (hrib d ⟨hd.1, show d.framed.proj ∈ U' from
          heq ▸ hmemU' (g j) y (Ioo_subset_Icc_self hyI)⟩).2 (g j) y hyI heq
    · obtain ⟨hyi', hym⟩ := hother i hi' y (Ioo_subset_Icc_self hyi)
      rw [hup i y hym] at heq
      exact (hrib d ⟨hd.1, show d.framed.proj ∈ U' from heq ▸ hmemU' i y hyi'⟩).2 i y
        ⟨hrest i hi' ▸ hyi.1, hyi.2⟩ heq

/-- The coupons of two parts are those of the two regions. -/
lemma coupons_restrict_union (hQ : (P.restrict U).coupons = ∅) :
    (P.restrict (U ∪ U')).coupons = (P.restrict U').coupons := by
  refine Set.ext fun q => ⟨fun hq => ⟨hq.1, ?_⟩, fun hq => ⟨hq.1, ?_⟩⟩
  · obtain ⟨p, hp | hp⟩ := hq.2
    exacts [(eq_empty_iff_forall_notMem.1 hQ q ⟨hq.1, p, hp⟩).elim, ⟨p, hp⟩]
  · exact hq.2.imp fun p hp => .inr hp

/-- Vertical strands below vertical strands with the same ends are vertical strands. -/
lemma IsVertical.glue_below {s : List (TangleEnd κ)} {δ : Fin s.length → ℝ → Space}
    (h : IsVertical (P.restrict U') s m b) (hQ : (P.restrict U).coupons = ∅)
    (hδ : IsStrands (P.restrict U) s.get (fun _ => a) (fun _ => m) δ)
    (hord : ∀ i j, i < j → ∀ y ∈ Icc a m, δ i y 0 < δ j y 0) (ham : a ≤ m) (hmb : m ≤ b)
    (hU : ∀ z ∈ U, z 1 ≤ m) (hU' : ∀ z ∈ U', m ≤ z 1)
    (hlev : ∀ z ∈ P.ribbonSet, z 1 = m → (z ∈ U ↔ z ∈ U'))
    (hend : ∀ j, ∀ d ∈ P.ribbons, d.framed.proj = δ j m → IsEnd d (s.get j)) :
    IsVertical (P.restrict (U ∪ U')) s a b := by
  obtain ⟨hQ', γ, hγ, hlt⟩ := h
  have heq : (δ · m) = (γ · m) := by
    refine eq_of_range_eq (fun i j hij => hord i j hij m ⟨ham, le_rfl⟩)
      (fun i j hij => hlt i j hij m ⟨le_rfl, hmb⟩) ?_
    have h1 := hδ.ribbonSet_level m
    rw [level_restrict_eq hlev, hγ.ribbonSet_level m] at h1
    simpa [mem_Icc, ham, hmb, eq_comm] using h1
  obtain ⟨γ', hγ', hup, hdown⟩ := hγ.exists_glue (lo' := fun _ => a) hδ id
    Function.injective_id (fun _ => rfl) ham (fun j => ⟨rfl, hmb, rfl, congrFun heq j⟩)
    (fun i hi => absurd ⟨i, rfl⟩ hi) hU hU' hend
  refine ⟨(coupons_restrict_union hQ).trans hQ', γ', hγ', fun i j hij y hy => ?_⟩
  rcases le_total y m with hym | hym
  · have hi := hdown i y hym
    have hj := hdown j y hym
    simp only [id_eq] at hi hj
    rw [hi, hj]
    exact hord i j hij y ⟨hy.1, hym⟩
  · rw [hup i y hym, hup j y hym]
    exact hlt i j hij y ⟨hym, hy.2⟩

/-- An elementary tangle over vertical strands with its lower ends is that tangle. -/
lemma IsElementary.extend_below {g : SlicedTangle.Generator κ Coupon}
    {δ : Fin g.src.length → ℝ → Space}
    (h : IsElementary (P.restrict U') m b g) (hQ : (P.restrict U).coupons = ∅)
    (hδ : IsStrands (P.restrict U) g.src.get (fun _ => a) (fun _ => m) δ)
    (hord : ∀ i j, i < j → ∀ y ∈ Icc a m, δ i y 0 < δ j y 0) (ham : a ≤ m)
    (hU : ∀ z ∈ U, z 1 ≤ m) (hU' : ∀ z ∈ U', m ≤ z 1)
    (hlev : ∀ z ∈ P.ribbonSet, z 1 = m → (z ∈ U ↔ z ∈ U'))
    (hend : ∀ j, ∀ d ∈ P.ribbons, d.framed.proj = δ j m → IsEnd d (g.src.get j)) :
    IsElementary (P.restrict (U ∪ U')) a b g := by
  have hmono : StrictMono fun i => δ i m 0 := fun i j hij => hord i j hij m ⟨ham, le_rfl⟩
  have hrange : range (δ · m) = {z ∈ (P.restrict U').ribbonSet | z 1 = m} := by
    rw [← level_restrict_eq hlev, hδ.ribbonSet_level m]
    simp [mem_Icc, ham]
  cases g with
  | crossing x y o =>
    obtain ⟨hQ', γ, c, hc, hγ, hlt, hgt, hmeet, hdepth⟩ := h
    have heq : (δ · m) = fun i : Fin 2 => γ i m := by
      refine eq_of_range_eq hmono (Fin.strictMono_iff_lt_succ.2 fun i => ?_) ?_
      · obtain rfl := Fin.fin_one_eq_zero i
        exact hlt m ⟨le_rfl, hc.1⟩
      · rw [hrange, hγ.ribbonSet_level m]
        simp [mem_Icc, hc.1.le.trans hc.2.le]
        rfl
    obtain ⟨γ', hγ', hup, hdown⟩ := hγ.exists_glue (lo' := fun _ => a) hδ id
      Function.injective_id (Fin.forall_fin_two.2 ⟨rfl, rfl⟩) ham
      (fun j => ⟨rfl, hc.1.le.trans hc.2.le, rfl, congrFun heq j⟩)
      (fun i hi => absurd ⟨i, rfl⟩ hi) hU hU' hend
    refine ⟨(coupons_restrict_union hQ).trans hQ', γ', c, ⟨ham.trans_lt hc.1, hc.2⟩, hγ',
      fun t ht => ?_, fun t ht => ?_, ?_, ?_⟩
    · rcases le_total t m with htm | htm
      · have h0 := hdown (0 : Fin 2) t htm
        have h1 : γ' 1 t = δ (1 : Fin 2) t := hdown (1 : Fin 2) t htm
        exact (congrArg (fun z : Space => z 0) h0).trans_lt
          ((hord (0 : Fin 2) (1 : Fin 2) Fin.zero_lt_one t ⟨ht.1, htm⟩).trans_eq
            (congrArg (fun z : Space => z 0) h1).symm)
      · rw [hup 0 t htm, hup 1 t htm]
        exact hlt t ⟨htm, ht.2⟩
    · rw [hup 0 t (hc.1.trans ht.1).le, hup 1 t (hc.1.trans ht.1).le]
      exact hgt t ht
    · rw [hup 0 c hc.1.le, hup 1 c hc.1.le]
      exact hmeet
    · rw [hup 0 c hc.1.le, hup 1 c hc.1.le]
      exact hdepth
  | cup x =>
    obtain ⟨hQ', γ, c, hc, hγ, hmeet, hlt⟩ := h
    obtain ⟨γ', hγ', hup, -⟩ := hγ.exists_glue (lo' := fun _ => c) hδ Fin.elim0
      (fun i => i.elim0) (fun i => i.elim0) ham (fun i => i.elim0) (fun _ _ => rfl) hU hU'
      fun i => i.elim0
    refine ⟨(coupons_restrict_union hQ).trans hQ', γ', c, ⟨ham.trans_lt hc.1, hc.2⟩, hγ', ?_,
      fun t ht => ?_⟩
    · rw [hup 0 c hc.1.le, hup 1 c hc.1.le]
      exact hmeet
    · rw [hup 0 t (hc.1.trans ht.1).le, hup 1 t (hc.1.trans ht.1).le]
      exact hlt t ht
  | cap x =>
    obtain ⟨hQ', γ, c, hc, hγ, hmeet, hlt⟩ := h
    have heq : (δ · m) = fun i : Fin 2 => γ i m := by
      refine eq_of_range_eq hmono (Fin.strictMono_iff_lt_succ.2 fun i => ?_) ?_
      · obtain rfl := Fin.fin_one_eq_zero i
        exact hlt m ⟨le_rfl, hc.1⟩
      · rw [hrange, hγ.ribbonSet_level m]
        simp [mem_Icc, hc.1.le]
        rfl
    obtain ⟨γ', hγ', hup, hdown⟩ := hγ.exists_glue (lo' := fun _ => a) hδ id
      Function.injective_id (Fin.forall_fin_two.2 ⟨rfl, rfl⟩) ham
      (fun j => ⟨rfl, hc.1.le, rfl, congrFun heq j⟩)
      (fun i hi => absurd ⟨i, rfl⟩ hi) hU hU' hend
    refine ⟨(coupons_restrict_union hQ).trans hQ', γ', c, ⟨ham.trans_lt hc.1, hc.2⟩, hγ', ?_,
      fun t ht => ?_⟩
    · rw [hup 0 c hc.1.le, hup 1 c hc.1.le]
      exact hmeet
    · rcases le_total t m with htm | htm
      · have h0 := hdown (0 : Fin 2) t htm
        have h1 : γ' 1 t = δ (1 : Fin 2) t := hdown (1 : Fin 2) t htm
        exact (congrArg (fun z : Space => z 0) h0).trans_lt
          ((hord (0 : Fin 2) (1 : Fin 2) Fin.zero_lt_one t ⟨ht.1, htm⟩).trans_eq
            (congrArg (fun z : Space => z 0) h1).symm)
      · rw [hup 0 t htm, hup 1 t htm]
        exact hlt t ⟨htm, ht.2⟩
  | @coupon s t box =>
    obtain ⟨c, r, k, γ, hr, hk, hc, hck, hQ', hγ, hs, ht, hslt, htlt⟩ := h
    have heq : (δ · m) = fun i : Fin s.length => γ (Fin.castAdd _ i) m := by
      refine eq_of_range_eq hmono (fun i j hij => hslt i j hij m ⟨le_rfl, hc.le⟩) ?_
      rw [hrange, hγ.ribbonSet_level m]
      ext z
      simp only [mem_image, mem_ofPred_eq]
      constructor
      · rintro ⟨i, hi, rfl⟩
        revert hi
        refine Fin.addCases (fun i _ => ⟨i, rfl⟩) (fun i hi => ?_) i
        simp only [Fin.append_right, mem_Icc] at hi
        linarith [hi.1]
      · rintro ⟨i, rfl⟩
        exact ⟨Fin.castAdd _ i, ⟨(Fin.append_left (fun _ => m) (fun _ => c 1 + k) i).le,
          hc.le.trans_eq (Fin.append_left (fun _ => c 1) (fun _ => b) i).symm⟩, rfl⟩
    obtain ⟨γ', hγ', hup, hdown⟩ := hγ.exists_glue
      (lo' := Fin.append (fun _ => a) fun _ => c 1 + k) hδ (Fin.castAdd t.length)
      (Fin.castAdd_injective _ _) (fun j => (Fin.append_left s.get t.get j).symm) ham
      (fun j => ⟨Fin.append_left _ _ j,
        hc.le.trans_eq (Fin.append_left (fun _ => c 1) (fun _ => b) j).symm,
        Fin.append_left _ _ j, congrFun heq j⟩)
      (fun i => Fin.addCases (fun i hi => absurd ⟨i, rfl⟩ hi) (fun i _ => by simp) i) hU hU' hend
    have hk' : m ≤ c 1 + k := by linarith
    refine ⟨c, r, k, γ', hr, hk, ham.trans_lt hc, hck, (coupons_restrict_union hQ).trans hQ',
      hγ', fun i => ?_, fun j => ?_, fun i i' hii y hy => ?_, fun j j' hjj y hy => ?_⟩
    · rw [hup _ _ hc.le]
      exact hs i
    · rw [hup _ _ hk']
      exact ht j
    · rcases le_total y m with hym | hym
      · exact (congrArg (fun z : Space => z 0) (hdown i y hym)).trans_lt
          ((hord i i' hii y ⟨hy.1, hym⟩).trans_eq
            (congrArg (fun z : Space => z 0) (hdown i' y hym)).symm)
      · rw [hup _ y hym, hup _ y hym]
        exact hslt i i' hii y ⟨hym, hy.2⟩
    · rw [hup _ y (hk'.trans hy.1), hup _ y (hk'.trans hy.1)]
      exact htlt j j' hjj y hy

end Canon.Skein

end
