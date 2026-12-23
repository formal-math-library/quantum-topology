import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.DrawingTrim
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.StackedWord

/-!
# Vertical strands below a slice

Where a level is regular, the directions and colours of a picture pass across it, and a slab of
vertical strands below a slice joins the slice: the walls are continued between the strands.

## Main definitions

* `Canon.Skein.IsRegularAt`: a level without tangencies, approached from below.

## Main results

* `Canon.Skein.IsVertical.join`: two slabs of vertical strands make one.
* `Canon.Skein.IsSlice.prepend`: a slab of vertical strands below a slice.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

open RibbonExamples (Space)
open RibbonTangle (restrict_ribbonSet)

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {P : SpacePicture κ Coupon} {a b c : ℝ}

/-- A value between finitely many functions that keep their order is continued between them. -/
lemma exists_wall {ι : Type*} [Fintype ι] {f : ι → ℝ → ℝ} (hac : a ≤ c)
    (hf : ∀ i, ContinuousOn (f i) (Icc a c))
    (hord : ∀ i j, f i c < f j c → ∀ y ∈ Icc a c, f i y < f j y) (v : ℝ) :
    ∃ p : ℝ → ℝ, ContinuousOn p (Icc a c) ∧ p c = v ∧
      ∀ i, ∀ y ∈ Icc a c, (f i c < v → f i y < p y) ∧ (v < f i c → p y < f i y) := by
  classical
  obtain ⟨B, hB⟩ : ∃ B, ∀ i, ∀ y ∈ Icc a c, |f i y| ≤ B := by
    have h : ∀ i, ∃ B, ∀ y ∈ Icc a c, |f i y| ≤ B := fun i =>
      (isCompact_Icc.exists_bound_of_continuousOn (hf i)).imp fun B hB y hy => by
        simpa [Real.norm_eq_abs] using hB y hy
    choose B hB using h
    exact ⟨∑ i, |B i|, fun i y hy => (hB i y hy).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |B i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)))⟩
  set K : ℝ := max B |v| + 1
  have hK : ∀ i, ∀ y ∈ Icc a c, -K < f i y ∧ f i y < K := fun i y hy => by
    have := abs_le.1 ((hB i y hy).trans (le_max_left B |v|))
    constructor <;> simp only [K] <;> linarith [this.1, this.2]
  have hKv : -K < v ∧ v < K := by
    have := abs_le.1 (le_max_right B |v|)
    constructor <;> simp only [K] <;> linarith [this.1, this.2]
  let L := Finset.univ.filter fun i => f i c < v
  let U := Finset.univ.filter fun i => v < f i c
  let lo : ℝ → ℝ := fun y =>
    (insert none (L.image some)).sup' (Finset.insert_nonempty _ _) fun o => o.elim (-K) (f · y)
  let hi : ℝ → ℝ := fun y =>
    (insert none (U.image some)).inf' (Finset.insert_nonempty _ _) fun o => o.elim K (f · y)
  have hlo : ContinuousOn lo (Icc a c) := ContinuousOn.finset_sup'_apply _ fun o _ => by
    cases o
    exacts [continuousOn_const, hf _]
  have hhi : ContinuousOn hi (Icc a c) := ContinuousOn.finset_inf'_apply _ fun o _ => by
    cases o
    exacts [continuousOn_const, hf _]
  have hlt : ∀ y ∈ Icc a c, lo y < hi y := fun y hy => by
    simp only [lo, hi, Finset.sup'_lt_iff, Finset.lt_inf'_iff]
    rintro (_ | j) hj₁ (_ | i) hi₁ <;> simp [L, U] at hi₁ hj₁ <;> simp only [Option.elim]
    · linarith [hKv.1, hKv.2]
    · exact (hK i y hy).2
    · exact (hK j y hy).1
    · exact hord i j (hi₁.trans hj₁) y hy
  have hc : c ∈ Icc a c := right_mem_Icc.2 hac
  have hvc : lo c < v ∧ v < hi c := by
    simp only [lo, hi, Finset.sup'_lt_iff, Finset.lt_inf'_iff]
    constructor
    · rintro (_ | i) h <;> simp [L] at h
      exacts [hKv.1, h]
    · rintro (_ | i) h <;> simp [U] at h
      exacts [hKv.2, h]
  set θ : ℝ := (v - lo c) / (hi c - lo c)
  have hθ : 0 < θ ∧ θ < 1 :=
    ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩
  refine ⟨fun y => lo y + θ * (hi y - lo y), hlo.add (continuousOn_const.mul (hhi.sub hlo)),
    ?_, fun i y hy => ⟨fun h => ?_, fun h => ?_⟩⟩
  · show lo c + (v - lo c) / (hi c - lo c) * (hi c - lo c) = v
    rw [div_mul_cancel₀ _ (by linarith)]
    ring
  · have h1 : f i y ≤ lo y :=
      Finset.le_sup' (fun o : Option ι => o.elim (-K) (f · y))
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem some (by simp [L, h])))
    nlinarith [hlt y hy]
  · have h1 : hi y ≤ f i y :=
      Finset.inf'_le (fun o : Option ι => o.elim K (f · y))
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem some (by simp [U, h])))
    nlinarith [hlt y hy]

/-- A level at which no ribbon is horizontal and every ribbon point is a limit of ribbon points
below of one colour and direction. -/
def IsRegularAt (P : SpacePicture κ Coupon) (c : ℝ) : Prop :=
  ∀ d ∈ P.ribbons, d.framed.proj 1 = c → coord 1 d.direction ≠ 0 ∧
    ∀ W ∈ 𝓝 d.framed.proj, ∃ d' ∈ P.ribbons, d'.framed.proj ∈ W ∧ d'.framed.proj 1 < c ∧
      d'.colour = d.colour ∧ (0 < coord 1 d'.direction ↔ 0 < coord 1 d.direction)

/-- Vertical strands below a regular level have their colours and directions on it too. -/
lemma IsRegularAt.colour_direction {s : List (TangleEnd κ)}
    (hreg : IsRegularAt P c) (hac : a < c) {γ : Fin s.length → ℝ → Space}
    (hγ : IsStrands (P.restrict {z | z 1 ∈ Icc a c}) s.get (fun _ => a) (fun _ => c) γ)
    (hord : ∀ i j, i < j → γ i c 0 < γ j c 0) {d : RibbonPoint κ (𝓡 3) Space} (hd : d ∈ P.ribbons)
    {i : Fin s.length} (hi : d.framed.proj = γ i c) :
    d.colour = (s.get i).1 ∧
      bif (s.get i).2 then 0 < coord 1 d.direction else coord 1 d.direction < 0 := by
  obtain ⟨hcont, hh, hset, hrib⟩ := hγ
  have hc : c ∈ Icc a c := right_mem_Icc.2 hac.le
  have hdc : d.framed.proj 1 = c := by rw [hi, hh i c hc]
  obtain ⟨hne, hlim⟩ := hreg d hd hdc
  classical
  set F : Set Space := ⋃ j ∈ {j | j ≠ i}, γ j '' Icc a c
  have hF : IsClosed F := (Set.toFinite _).isClosed_biUnion fun j _ =>
    (isCompact_Icc.image_of_continuousOn (hcont j)).isClosed
  have hdF : d.framed.proj ∉ F := by
    simp only [F, mem_iUnion, mem_image, not_exists, not_and]
    intro j hj y hy e
    obtain rfl : y = c := by rw [← hh j y hy, e, hdc]
    rw [hi] at e
    rcases lt_or_gt_of_ne hj with h | h <;> exact (hord _ _ h).ne (by rw [e])
  obtain ⟨d', hd', ⟨hdW, hda⟩, hlt, hcol, hsign⟩ :=
    hlim (Fᶜ ∩ {z | a < z 1}) (Filter.inter_mem (hF.isOpen_compl.mem_nhds hdF)
      ((isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 3)).continuous).mem_nhds
        (show a < d.framed.proj 1 from hdc ▸ hac)))
  have hmem : d'.framed.proj ∈ (P.restrict {z | z 1 ∈ Icc a c}).ribbonSet :=
    ⟨d', ⟨hd', hda.le, hlt.le⟩, rfl⟩
  rw [hset] at hmem
  obtain ⟨j, y, hy, e⟩ := mem_iUnion.1 hmem
  obtain rfl : j = i := by
    by_contra hj
    exact hdW (mem_biUnion hj ⟨y, hy, e⟩)
  have hy' : y ∈ Ioo a c := by
    rw [← hh j y hy, e]
    exact ⟨hda, hlt⟩
  obtain ⟨h1, h2⟩ := (hrib d' ⟨hd', hda.le, hlt.le⟩).2 j y hy' e.symm
  refine ⟨hcol ▸ h1, ?_⟩
  cases hb : (s.get j).2 <;> rw [hb] at h2 <;> simp only [cond_false, cond_true] at h2 ⊢
  · exact lt_of_le_of_ne (not_lt.1 fun h => absurd (hsign.2 h) h2.not_gt) hne
  · exact hsign.1 h2

/-- Strands that begin on a level continue strands below it. -/
lemma IsStrands.prepend {n k : ℕ} {e : Fin n → TangleEnd κ} {lo lo' hi : Fin n → ℝ}
    {γ : Fin n → ℝ → Space} {e₀ : Fin k → TangleEnd κ} {δ : Fin k → ℝ → Space}
    {U₀ U : Set Space} (g : Fin k → Fin n) (hg : Injective g) (hac : a < c)
    (h : IsStrands (P.restrict U) e lo hi γ)
    (h₀ : IsStrands (P.restrict U₀) e₀ (fun _ => a) (fun _ => c) δ)
    (hseam : ∀ d ∈ P.ribbons, ∀ j, d.framed.proj = δ j c → d.colour = (e₀ j).1 ∧
      bif (e₀ j).2 then 0 < coord 1 d.direction else coord 1 d.direction < 0)
    (hU₀ : ∀ z ∈ P.ribbonSet, z ∈ U₀ → z 1 ≤ c) (hU : ∀ z ∈ P.ribbonSet, z ∈ U → c ≤ z 1)
    (hglue : ∀ z ∈ P.ribbonSet, z 1 = c → (z ∈ U ↔ z ∈ U₀)) (he : ∀ j, e (g j) = e₀ j)
    (hlo : ∀ j, lo (g j) = c ∧ lo' (g j) = a ∧ c ≤ hi (g j))
    (hrest : ∀ i, (∀ j, g j ≠ i) → c ≤ lo i ∧ lo' i = lo i)
    (hmeet : ∀ j, δ j c = γ (g j) c) :
    ∃ γ' : Fin n → ℝ → Space, IsStrands (P.restrict (U₀ ∪ U)) e lo' hi γ' ∧
      (∀ i y, c ≤ y → γ' i y = γ i y) ∧ ∀ j, ∀ y ≤ c, γ' (g j) y = δ j y := by
  classical
  obtain ⟨hc₁, hy₁, hs₁, hr₁⟩ := h
  obtain ⟨hc₀, hy₀, hs₀, hr₀⟩ := h₀
  let D : Fin n → ℝ → Space := extend g δ fun i _ => γ i c
  let γ' : Fin n → ℝ → Space := fun i y => D i (min y c) + γ i (max y c) - γ i c
  have hD : ∀ j, D (g j) = δ j := hg.extend_apply _ _
  have hD' : ∀ i, (∀ j, g j ≠ i) → ∀ y, D i y = γ i c := fun i hi y =>
    congrFun (extend_apply' δ _ i fun ⟨j, hj⟩ => hi j hj) y
  have hDc : ∀ i, D i c = γ i c := fun i => by
    by_cases hi : ∀ j, g j ≠ i
    · exact hD' i hi c
    · push Not at hi
      obtain ⟨j, rfl⟩ := hi
      rw [hD, hmeet]
  have hhigh : ∀ i y, c ≤ y → γ' i y = γ i y := fun i y hy => by
    simp [γ', min_eq_right hy, max_eq_left hy, hDc]
  have hlow : ∀ j, ∀ y ≤ c, γ' (g j) y = δ j y := fun j y hy => by
    simp [γ', min_eq_left hy, max_eq_right hy, hD]
  refine ⟨γ', ⟨fun i => ?_, fun i y hy => ?_, ?_, fun d hd => ⟨?_, fun i y hy hdy => ?_⟩⟩,
    hhigh, hlow⟩
  · by_cases hi : ∀ j, g j ≠ i
    · refine ((hc₁ i).congr fun y hy => hhigh i y ((hrest i hi).1.trans hy.1)).mono ?_
      rw [(hrest i hi).2]
    · push Not at hi
      obtain ⟨j, rfl⟩ := hi
      obtain ⟨e1, e2, e3⟩ := hlo j
      refine ContinuousOn.sub (ContinuousOn.add ?_ ?_) continuousOn_const
      · rw [hD]
        exact (hc₀ j).comp (continuous_id.min continuous_const).continuousOn fun y hy =>
          ⟨le_min (e2 ▸ hy.1) hac.le, min_le_right _ _⟩
      · exact (hc₁ _).comp (continuous_id.max continuous_const).continuousOn fun y hy =>
          ⟨e1 ▸ le_max_right _ _, max_le hy.2 e3⟩
  · rcases le_or_gt c y with hcy | hcy
    · rw [hhigh i y hcy]
      refine hy₁ i y ⟨?_, hy.2⟩
      by_cases hi : ∀ j, g j ≠ i
      · exact (hrest i hi).2 ▸ hy.1
      · push Not at hi
        obtain ⟨j, rfl⟩ := hi
        exact (hlo j).1 ▸ hcy
    · obtain ⟨j, rfl⟩ : ∃ j, g j = i := by
        by_contra hi
        push Not at hi
        exact (hrest i hi).1.not_gt ((((hrest i hi).2 ▸ hy.1 : lo i ≤ y)).trans_lt hcy)
      rw [hlow j y hcy.le]
      exact hy₀ j y ⟨(hlo j).2.1 ▸ hy.1, hcy.le⟩
  · rw [restrict_ribbonSet, inter_union_distrib_left, ← restrict_ribbonSet, ← restrict_ribbonSet,
      hs₀, hs₁]
    ext z
    simp only [mem_union, mem_iUnion, mem_image]
    constructor
    · rintro (⟨j, y, hy, rfl⟩ | ⟨i, y, hy, rfl⟩)
      · exact ⟨g j, y, ⟨(hlo j).2.1 ▸ hy.1, hy.2.trans (hlo j).2.2⟩, hlow j y hy.2⟩
      · by_cases hi : ∀ j, g j ≠ i
        · exact ⟨i, y, (hrest i hi).2.symm ▸ hy, hhigh i y ((hrest i hi).1.trans hy.1)⟩
        · push Not at hi
          obtain ⟨j, rfl⟩ := hi
          obtain ⟨e1, e2, -⟩ := hlo j
          exact ⟨g j, y, ⟨e2 ▸ hac.le.trans (e1 ▸ hy.1), hy.2⟩, hhigh _ y (e1 ▸ hy.1)⟩
    · rintro ⟨i, y, hy, rfl⟩
      by_cases hi : ∀ j, g j ≠ i
      · rw [(hrest i hi).2] at hy
        exact .inr ⟨i, y, hy, (hhigh i y ((hrest i hi).1.trans hy.1)).symm⟩
      · push Not at hi
        obtain ⟨j, rfl⟩ := hi
        obtain ⟨e1, e2, -⟩ := hlo j
        rcases le_or_gt y c with h | h
        · exact .inl ⟨j, y, ⟨e2 ▸ hy.1, h⟩, (hlow j y h).symm⟩
        · exact .inr ⟨g j, y, ⟨e1 ▸ h.le, hy.2⟩, (hhigh _ y h.le).symm⟩
  · exact hd.2.elim (fun h => (hr₀ d ⟨hd.1, h⟩).1) fun h => (hr₁ d ⟨hd.1, h⟩).1
  · have hmem : d.framed.proj ∈ P.ribbonSet := ⟨d, hd.1, rfl⟩
    by_cases hi : ∀ j, g j ≠ i
    · rw [(hrest i hi).2] at hy
      rw [hhigh i y ((hrest i hi).1.trans hy.1.le)] at hdy
      refine (hr₁ d ⟨hd.1, ?_⟩).2 i y hy hdy
      have : γ i y ∈ (P.restrict U).ribbonSet :=
        hs₁ ▸ mem_iUnion.2 ⟨i, y, Ioo_subset_Icc_self hy, rfl⟩
      rw [restrict_ribbonSet] at this
      exact hdy ▸ this.2
    · push Not at hi
      obtain ⟨j, rfl⟩ := hi
      obtain ⟨e1, e2, -⟩ := hlo j
      rw [he j]
      rw [e2] at hy
      rcases lt_trichotomy y c with h | rfl | h
      · rw [hlow j y h.le] at hdy
        refine (hr₀ d ⟨hd.1, ?_⟩).2 j y ⟨hy.1, h⟩ hdy
        have : δ j y ∈ (P.restrict U₀).ribbonSet :=
          hs₀ ▸ mem_iUnion.2 ⟨j, y, ⟨hy.1.le, h.le⟩, rfl⟩
        rw [restrict_ribbonSet] at this
        exact hdy ▸ this.2
      · exact hseam d hd.1 j (hdy.trans (hlow j y le_rfl))
      · rw [hhigh _ y h.le] at hdy
        rw [← he j]
        refine (hr₁ d ⟨hd.1, ?_⟩).2 (g j) y ⟨e1 ▸ h, hy.2⟩ hdy
        have : γ (g j) y ∈ (P.restrict U).ribbonSet :=
          hs₁ ▸ mem_iUnion.2 ⟨g j, y, ⟨e1 ▸ h.le, hy.2.le⟩, rfl⟩
        rw [restrict_ribbonSet] at this
        exact hdy ▸ this.2

/-- The points of strands on a level. -/
lemma IsStrands.inter_level {n k : ℕ} {e : Fin n → TangleEnd κ} {lo hi : Fin n → ℝ}
    {γ : Fin n → ℝ → Space} (hγ : IsStrands P e lo hi γ) (f : Fin k → Fin n)
    (hf : ∀ j, a ∈ Icc (lo (f j)) (hi (f j)))
    (hcov : ∀ i, a ∈ Icc (lo i) (hi i) → ∃ j, f j = i) :
    P.ribbonSet ∩ {z | z 1 = a} = range fun j => γ (f j) a := by
  obtain ⟨-, hy, hs, -⟩ := hγ
  ext z
  constructor
  · rintro ⟨hz, hza⟩
    rw [hs] at hz
    obtain ⟨i, y, hyi, rfl⟩ := mem_iUnion.1 hz
    obtain rfl : y = a := (hy i y hyi).symm.trans hza
    obtain ⟨j, rfl⟩ := hcov i hyi
    exact ⟨j, rfl⟩
  · rintro ⟨j, rfl⟩
    exact ⟨hs ▸ mem_iUnion.2 ⟨f j, a, hf j, rfl⟩, hy (f j) a (hf j)⟩

/-- An elementary tangle above vertical strands of its lower ends, on a regular level. -/
lemma IsElementary.prepend {g : SlicedTangle.Generator κ Coupon} {U₀ U : Set Space}
    {δ : Fin g.src.length → ℝ → Space} (hac : a < c) (h : IsElementary (P.restrict U) c b g)
    (h₀ : IsStrands (P.restrict U₀) g.src.get (fun _ => a) (fun _ => c) δ)
    (hord : ∀ i j, i < j → ∀ y ∈ Icc a c, δ i y 0 < δ j y 0)
    (hQ₀ : (P.restrict U₀).coupons = ∅)
    (hseam : ∀ d ∈ P.ribbons, ∀ j, d.framed.proj = δ j c → d.colour = (g.src.get j).1 ∧
      bif (g.src.get j).2 then 0 < coord 1 d.direction else coord 1 d.direction < 0)
    (hU₀ : ∀ z ∈ P.ribbonSet, z ∈ U₀ → z 1 ≤ c) (hU : ∀ z ∈ P.ribbonSet, z ∈ U → c ≤ z 1)
    (hglue : ∀ z ∈ P.ribbonSet, z 1 = c → (z ∈ U ↔ z ∈ U₀)) :
    IsElementary (P.restrict (U₀ ∪ U)) a b g := by
  classical
  have hcoup : (P.restrict (U₀ ∪ U)).coupons = (P.restrict U).coupons := by
    ext q
    refine ⟨fun ⟨hq, p, hp⟩ => hp.elim (fun hp => ?_) fun hp => ⟨hq, p, hp⟩,
      fun ⟨hq, p, hp⟩ => ⟨hq, p, .inr hp⟩⟩
    exact absurd (show q ∈ (P.restrict U₀).coupons from ⟨hq, p, hp⟩) (hQ₀ ▸ notMem_empty q)
  have hmeet : ∀ β : Fin g.src.length → Space, StrictMono (fun i => β i 0) →
      (P.restrict U).ribbonSet ∩ {z | z 1 = c} = range β → ∀ j, δ j c = β j := by
    intro β hβ hr
    have hc : c ∈ Icc a c := right_mem_Icc.2 hac.le
    refine congrFun (eq_of_range_eq (fun i j hij => hord i j hij c hc) hβ ?_)
    rw [← hr, restrict_ribbonSet]
    ext z
    constructor
    · rintro ⟨j, rfl⟩
      have hm : δ j c ∈ (P.restrict U₀).ribbonSet := h₀.2.2.1 ▸ mem_iUnion.2 ⟨j, c, hc, rfl⟩
      rw [restrict_ribbonSet] at hm
      exact ⟨⟨hm.1, (hglue _ hm.1 (h₀.2.1 j c hc)).2 hm.2⟩, h₀.2.1 j c hc⟩
    · rintro ⟨⟨hz, hzU⟩, hzc : z 1 = c⟩
      have hm : z ∈ (P.restrict U₀).ribbonSet := by
        rw [restrict_ribbonSet]
        exact ⟨hz, (hglue z hz hzc).1 hzU⟩
      rw [h₀.2.2.1] at hm
      obtain ⟨j, y, hy, rfl⟩ := mem_iUnion.1 hm
      obtain rfl : y = c := (h₀.2.1 j y hy).symm.trans hzc
      exact ⟨j, rfl⟩
  cases g with
  | crossing x y o =>
    obtain ⟨hQ, γ, m, hm, hγ, hlo, hhi, heq, hdepth⟩ := h
    have hb : ∀ j : Fin 2, δ j c = γ j c := by
      refine hmeet (fun j : Fin 2 => γ j c) ?_ ?_
      · intro i j hij
        have hi : (i : ℕ) = 0 := by have : (j : ℕ) < 2 := j.2; omega
        have hj : (j : ℕ) = 1 := by have : (j : ℕ) < 2 := j.2; omega
        show γ i c 0 < γ j c 0
        rw [show i = (0 : Fin 2) from Fin.ext hi, show j = (1 : Fin 2) from Fin.ext hj]
        exact hlo c ⟨le_rfl, hm.1⟩
      · exact hγ.inter_level id (fun _ => ⟨le_rfl, (hm.1.trans hm.2).le⟩) fun i _ => ⟨i, rfl⟩
    obtain ⟨γ', h', hhigh, hlow⟩ := hγ.prepend (lo' := fun _ => a) id injective_id hac h₀ hseam
      hU₀ hU hglue (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
      (fun _ => ⟨rfl, rfl, (hm.1.trans hm.2).le⟩) (fun i hi => absurd rfl (hi i)) hb
    refine ⟨hcoup.trans hQ, γ', m, ⟨hac.trans hm.1, hm.2⟩, h', fun t ht => ?_, fun t ht => ?_,
      ?_, ?_⟩
    · rcases le_or_gt t c with htc | htc
      · simp only [show ∀ i, γ' i t = δ i t from fun i => hlow i t htc]
        exact hord _ _ Fin.zero_lt_one t ⟨ht.1, htc⟩
      · rw [hhigh 0 t htc.le, hhigh 1 t htc.le]
        exact hlo t ⟨htc.le, ht.2⟩
    · rw [hhigh 0 t (hm.1.trans ht.1).le, hhigh 1 t (hm.1.trans ht.1).le]
      exact hhi t ht
    · rw [hhigh 0 m hm.1.le, hhigh 1 m hm.1.le]
      exact heq
    · rw [hhigh 0 m hm.1.le, hhigh 1 m hm.1.le]
      exact hdepth
  | cup x =>
    obtain ⟨hQ, γ, m, hm, hγ, heq, hlt⟩ := h
    obtain ⟨γ', h', hhigh, -⟩ := hγ.prepend (lo' := fun _ => m) Fin.elim0 (fun i => i.elim0) hac
      h₀ hseam hU₀ hU hglue (fun i => i.elim0) (fun i => i.elim0) (fun _ _ => ⟨hm.1.le, rfl⟩)
      fun i => i.elim0
    refine ⟨hcoup.trans hQ, γ', m, ⟨hac.trans hm.1, hm.2⟩, h', ?_, fun t ht => ?_⟩
    · rw [hhigh 0 m hm.1.le, hhigh 1 m hm.1.le]
      exact heq
    · rw [hhigh 0 t (hm.1.trans ht.1).le, hhigh 1 t (hm.1.trans ht.1).le]
      exact hlt t ht
  | cap x =>
    obtain ⟨hQ, γ, m, hm, hγ, heq, hlt⟩ := h
    have hb : ∀ j : Fin 2, δ j c = γ j c := by
      refine hmeet (fun j : Fin 2 => γ j c) ?_ ?_
      · intro i j hij
        have hi : (i : ℕ) = 0 := by have : (j : ℕ) < 2 := j.2; omega
        have hj : (j : ℕ) = 1 := by have : (j : ℕ) < 2 := j.2; omega
        show γ i c 0 < γ j c 0
        rw [show i = (0 : Fin 2) from Fin.ext hi, show j = (1 : Fin 2) from Fin.ext hj]
        exact hlt c ⟨le_rfl, hm.1⟩
      · exact hγ.inter_level id (fun _ => ⟨le_rfl, hm.1.le⟩) fun i _ => ⟨i, rfl⟩
    obtain ⟨γ', h', hhigh, hlow⟩ := hγ.prepend (lo' := fun _ => a) id injective_id hac h₀ hseam
      hU₀ hU hglue (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
      (fun _ => ⟨rfl, rfl, hm.1.le⟩) (fun i hi => absurd rfl (hi i)) hb
    refine ⟨hcoup.trans hQ, γ', m, ⟨hac.trans hm.1, hm.2⟩, h', ?_, fun t ht => ?_⟩
    · rw [hhigh 0 m hm.1.le, hhigh 1 m hm.1.le]
      exact heq
    · rcases le_or_gt t c with htc | htc
      · simp only [show ∀ i, γ' i t = δ i t from fun i => hlow i t htc]
        exact hord _ _ Fin.zero_lt_one t ⟨ht.1, htc⟩
      · rw [hhigh 0 t htc.le, hhigh 1 t htc.le]
        exact hlt t ⟨htc.le, ht.2⟩
  | @coupon s t box =>
    obtain ⟨o, r, k, γ, hr, hk, hco, hob, hsing, hγ, hs, ht, hso, hto⟩ := h
    have hb : ∀ j : Fin s.length, δ j c = γ (Fin.castAdd _ j) c := by
      refine hmeet (fun j => γ (Fin.castAdd _ j) c) (fun i j hij => hso i j hij c ⟨le_rfl, hco.le⟩)
        (hγ.inter_level (Fin.castAdd _) (fun j => by simp [hco.le]) fun i => ?_)
      refine Fin.addCases (fun i _ => ⟨i, rfl⟩) (fun i hi => ?_) i
      simp only [Fin.append_right, mem_Icc] at hi
      linarith [hi.1]
    obtain ⟨γ', h', hhigh, hlow⟩ := hγ.prepend
      (lo' := Fin.append (fun _ => a) fun _ => o 1 + k) (Fin.castAdd _)
      (Fin.castAdd_injective _ _) hac h₀ hseam hU₀ hU hglue (fun j => Fin.append_left _ _ j)
      (fun j => by simp [hco.le])
      (fun i hi => by
        revert hi
        refine Fin.addCases (fun i hi => absurd rfl (hi i)) (fun i _ => ?_) i
        simp only [Fin.append_right, and_true]
        linarith) hb
    refine ⟨o, r, k, γ', hr, hk, hac.trans hco, hob, hcoup.trans hsing, h', fun i => ?_,
      fun j => ?_, fun i i' hii y hy => ?_, fun j j' hjj y hy => ?_⟩
    · rw [hhigh _ _ hco.le]
      exact hs i
    · rw [hhigh _ _ (by linarith)]
      exact ht j
    · rcases le_or_gt y c with hyc | hyc
      · rw [hlow i y hyc, hlow i' y hyc]
        exact hord i i' hii y ⟨hy.1, hyc⟩
      · rw [hhigh _ _ hyc.le, hhigh _ _ hyc.le]
        exact hso i i' hii y ⟨hyc.le, hy.2⟩
    · rw [hhigh _ _ (by linarith [hy.1]), hhigh _ _ (by linarith [hy.1])]
      exact hto j j' hjj y hy

/-- Vertical strands below and above a regular level are vertical strands. -/
theorem IsVertical.join {s : List (TangleEnd κ)} (hreg : IsRegularAt P c) (hac : a < c)
    (hcb : c ≤ b) (h₀ : IsVertical (P.restrict {z | z 1 ∈ Icc a c}) s a c)
    (h : IsVertical (P.restrict {z | z 1 ∈ Icc c b}) s c b) :
    IsVertical (P.restrict {z | z 1 ∈ Icc a b}) s a b := by
  obtain ⟨hQ₀, δ, hδ, hord₀⟩ := h₀
  obtain ⟨hQ, γ, hγ, hord⟩ := h
  have hunion : {z : Space | z 1 ∈ Icc a b} = {z | z 1 ∈ Icc a c} ∪ {z | z 1 ∈ Icc c b} :=
    Set.ext fun z => by simp only [mem_union, mem_ofPred_eq]; rw [← mem_union,
      Icc_union_Icc_eq_Icc hac.le hcb]
  have hc₀ : c ∈ Icc a c := right_mem_Icc.2 hac.le
  have hc : c ∈ Icc c b := left_mem_Icc.2 hcb
  have hmeet : ∀ j, δ j c = γ j c := by
    have e₀ := hδ.inter_level (a := c) id (fun _ => hc₀) fun i _ => ⟨i, rfl⟩
    have e := hγ.inter_level (a := c) id (fun _ => hc) fun i _ => ⟨i, rfl⟩
    refine congrFun (eq_of_range_eq (fun i j hij => hord₀ i j hij c hc₀)
      (fun i j hij => hord i j hij c hc) (e₀.symm.trans (Eq.trans ?_ e)))
    simp only [restrict_ribbonSet]
    ext z
    simp only [mem_inter_iff, mem_ofPred_eq]
    constructor <;> rintro ⟨⟨hz, -⟩, hzc⟩ <;> exact ⟨⟨hz, by rw [hzc]; assumption⟩, hzc⟩
  obtain ⟨γ', h', hhigh, hlow⟩ := hγ.prepend (lo' := fun _ => a) id injective_id hac hδ
    (fun d hd j hj => hreg.colour_direction hac hδ (fun i k hik => hord₀ i k hik c hc₀) hd hj)
    (fun z _ hz => hz.2) (fun z _ hz => hz.1)
    (fun z _ hzc => ⟨fun _ => hzc ▸ hc₀, fun _ => hzc ▸ hc⟩) (fun _ => rfl)
    (fun _ => ⟨rfl, rfl, hcb⟩) (fun i hi => absurd rfl (hi i)) hmeet
  rw [hunion]
  refine ⟨eq_empty_iff_forall_notMem.2 ?_, γ', h', fun i j hij y hy => ?_⟩
  · rintro q ⟨hq, p, hp | hp⟩
    exacts [eq_empty_iff_forall_notMem.1 hQ₀ q ⟨hq, p, hp⟩,
      eq_empty_iff_forall_notMem.1 hQ q ⟨hq, p, hp⟩]
  · rcases le_or_gt y c with hyc | hyc
    · simp only [show ∀ i, γ' i y = δ i y from fun i => hlow i y hyc]
      exact hord₀ i j hij y ⟨hy.1, hyc⟩
    · rw [hhigh i y hyc.le, hhigh j y hyc.le]
      exact hord i j hij y ⟨hyc.le, hy.2⟩

/-- **A slab of vertical strands below a slice, on a regular level, joins it.** -/
theorem IsSlice.prepend {x : SlicedTangle.Slice κ Coupon} (hreg : IsRegularAt P c) (hac : a < c)
    (hcb : c ≤ b) (h₀ : IsVertical (P.restrict {z | z 1 ∈ Icc a c}) x.src a c)
    (h : IsSlice P x c b) : IsSlice P x a b := by
  classical
  obtain ⟨hQ₀, δ, hδ, hord₀⟩ := h₀
  obtain ⟨p, q, hp, hq, hpq, hz, ⟨hQl, γl, hγl, hordl⟩, hm, hQr, γr, hγr, hordr⟩ := h
  obtain ⟨β, hβ, hβ'⟩ := hm.exists_bottom
  have hβr := hβ'.symm
  have hc₀ : c ∈ Icc a c := right_mem_Icc.2 hac.le
  have hc : c ∈ Icc c b := left_mem_Icc.2 hcb
  have el := hγl.inter_level (a := c) id (fun _ => hc) fun i _ => ⟨i, rfl⟩
  have er := hγr.inter_level (a := c) id (fun _ => hc) fun i _ => ⟨i, rfl⟩
  have e₀ := hδ.inter_level (a := c) id (fun _ => hc₀) fun i _ => ⟨i, rfl⟩
  -- the points on the level, from left to right
  have hl : ∀ i, γl i c 1 = c ∧ γl i c 0 < p c := fun i => by
    have hmem : γl i c ∈ range fun i => γl (id i) c := ⟨i, rfl⟩
    rw [← el, restrict_ribbonSet] at hmem
    obtain ⟨⟨-, -, h2⟩, h3⟩ := hmem
    rw [show γl i c 1 = c from h3] at h2
    exact ⟨h3, h2⟩
  have hb : ∀ i, β i 1 = c ∧ p c < β i 0 ∧ β i 0 < q c := fun i => by
    have hmem : β i ∈ range β := ⟨i, rfl⟩
    rw [← hβr, restrict_ribbonSet] at hmem
    obtain ⟨⟨-, -, h2⟩, h3⟩ := hmem
    rw [show β i 1 = c from h3] at h2
    exact ⟨h3, h2⟩
  have hr : ∀ i, γr i c 1 = c ∧ q c < γr i c 0 := fun i => by
    have hmem : γr i c ∈ range fun i => γr (id i) c := ⟨i, rfl⟩
    rw [← er, restrict_ribbonSet] at hmem
    obtain ⟨⟨-, -, h2⟩, h3⟩ := hmem
    rw [show γr i c 1 = c from h3] at h2
    exact ⟨h3, h2⟩
  let φ : Fin (x.left.length + (x.gen.src.length + x.right.length)) → Space :=
    Fin.append (fun i => γl i c) (Fin.append β fun i => γr i c)
  have hlen : x.src.length = x.left.length + (x.gen.src.length + x.right.length) := by
    simp [SlicedTangle.Slice.src]
  have hφ : StrictMono fun i => φ i 0 := by
    intro i j
    revert i j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) <;> intro hij <;>
      simp only [φ, Fin.append_left, Fin.append_right]
    · exact hordl i j hij c hc
    · revert hij
      refine Fin.addCases (fun j _ => ?_) (fun j _ => ?_) j <;>
        simp only [Fin.append_left, Fin.append_right]
      · exact (hl i).2.trans (hb j).2.1
      · exact ((hl i).2.trans (hpq c hc)).trans (hr j).2
    · exact absurd hij (by simp only [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd]; omega)
    · revert hij
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
        refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> intro hij <;>
        simp only [Fin.append_left, Fin.append_right]
      · exact hβ (by simp only [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd] at hij ⊢; omega)
      · exact (hb i).2.2.trans (hr j).2
      · exact absurd hij (by simp only [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd]; omega)
      · exact hordr i j (by simp only [Fin.lt_def, Fin.val_natAdd] at hij ⊢; omega) c hc
  have hφr : range φ = P.ribbonSet ∩ {z | z 1 = c} := by
    ext z
    constructor
    · rintro ⟨i, rfl⟩
      refine Fin.addCases (fun i => ?_) (fun i => Fin.addCases (fun i => ?_) (fun i => ?_) i) i <;>
        simp only [φ, Fin.append_left, Fin.append_right]
      · have h := el.superset (mem_range_self i)
        rw [restrict_ribbonSet] at h
        exact ⟨h.1.1, h.2⟩
      · have h := hβr.superset (mem_range_self i)
        rw [restrict_ribbonSet] at h
        exact ⟨h.1.1, h.2⟩
      · have h := er.superset (mem_range_self i)
        rw [restrict_ribbonSet] at h
        exact ⟨h.1.1, h.2⟩
    · rintro ⟨hzP, hzc : z 1 = c⟩
      have hzI : z 1 ∈ Icc c b := hzc ▸ hc
      obtain ⟨h1, h2⟩ := hz z (.inl hzP) hzI
      rcases lt_or_gt_of_ne h1 with h1 | h1
      · obtain ⟨i, rfl⟩ := el.subset ⟨(restrict_ribbonSet _).superset ⟨hzP, hzI, h1⟩, hzc⟩
        exact ⟨Fin.castAdd _ i, by simp [φ]⟩
      rcases lt_or_gt_of_ne h2 with h2 | h2
      · obtain ⟨i, rfl⟩ := hβr.subset ⟨(restrict_ribbonSet _).superset ⟨hzP, hzI, h1, h2⟩, hzc⟩
        exact ⟨Fin.natAdd _ (Fin.castAdd _ i), by simp [φ]⟩
      · obtain ⟨i, rfl⟩ := er.subset ⟨(restrict_ribbonSet _).superset ⟨hzP, hzI, h2⟩, hzc⟩
        exact ⟨Fin.natAdd _ (Fin.natAdd _ i), by simp [φ]⟩
  have hδφ : ∀ i, δ (Fin.cast hlen.symm i) c = φ i := by
    refine congrFun (eq_of_range_eq
      (fun i j hij => hord₀ (Fin.cast hlen.symm i) (Fin.cast hlen.symm j) hij c hc₀) hφ ?_)
    rw [hφr, show range (fun i => δ (Fin.cast hlen.symm i) c) = range fun i => δ (id i) c from
      (finCongr hlen.symm).surjective.range_comp fun i => δ i c, ← e₀, restrict_ribbonSet]
    ext z
    simp only [mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ hc₀⟩, h.2⟩⟩
  -- the walls below
  let f : Fin x.src.length → ℝ → ℝ := fun i y => δ i y 0
  have hf : ∀ i, ContinuousOn (f i) (Icc a c) := fun i =>
    (EuclideanSpace.proj (0 : Fin 3)).continuous.comp_continuousOn (hδ.1 i)
  have hford : ∀ i j, f i c < f j c → ∀ y ∈ Icc a c, f i y < f j y := fun i j h y hy => by
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact hord₀ i j hij y hy
    · exact absurd h (lt_irrefl _)
    · exact absurd h (hord₀ j i hij c hc₀).not_gt
  obtain ⟨p₀, hp₀, hp₀c, hp₀f⟩ := exists_wall hac.le hf hford (p c)
  have hne : ∀ i, f i c ≠ p c ∧ f i c ≠ q c := fun i => by
    have hm : δ i c ∈ P.ribbonSet ∩ {z | z 1 = c} := by
      have h := e₀.superset (mem_range_self i)
      rw [restrict_ribbonSet] at h
      exact ⟨h.1.1, h.2⟩
    have := hz _ (.inl hm.1) (hm.2.symm ▸ hc)
    rwa [show δ i c 1 = c from hm.2] at this
  obtain ⟨q₀, hq₀, hq₀c, hq₀f⟩ := exists_wall (f := fun o : Option (Fin x.src.length) =>
      o.elim p₀ f) hac.le (fun o => by cases o; exacts [hp₀, hf _])
    (by
      rintro (_ | i) (_ | j) h y hy
      · exact absurd h (lt_irrefl _)
      · exact (hp₀f j y hy).2 (by simpa [hp₀c] using h)
      · exact (hp₀f i y hy).1 (by simpa [hp₀c] using h)
      · exact hford i j h y hy) (q c)
  have hp₀q : ∀ y ∈ Icc a c, p₀ y < q₀ y := fun y hy =>
    (hq₀f none y hy).1 (show p₀ c < q c from hp₀c.symm ▸ hpq c hc)
  have hside : ∀ i y, y ∈ Icc a c →
      (f i y < p₀ y ↔ f i c < p c) ∧ (q₀ y < f i y ↔ q c < f i c) ∧
        f i y ≠ p₀ y ∧ f i y ≠ q₀ y := fun i y hy => by
    have h1 := hp₀f i y hy
    have h2 := hq₀f (some i) y hy
    simp only [Option.elim] at h2
    rcases lt_or_gt_of_ne (hne i).1 with a1 | a1 <;>
      rcases lt_or_gt_of_ne (hne i).2 with a2 | a2
    all_goals
      refine ⟨?_, ?_, ?_, ?_⟩
    all_goals first
      | exact ⟨fun _ => a1, fun _ => h1.1 a1⟩
      | exact ⟨fun h => absurd h (h1.2 a1).not_gt, fun h => absurd h a1.not_gt⟩
      | exact ⟨fun _ => a2, fun _ => h2.2 a2⟩
      | exact ⟨fun h => absurd h (h2.1 a2).not_gt, fun h => absurd h a2.not_gt⟩
      | exact (h1.1 a1).ne
      | exact (h1.2 a1).ne'
      | exact (h2.1 a2).ne
      | exact (h2.2 a2).ne'
  let p' : ℝ → ℝ := fun y => p₀ (min y c) + p (max y c) - p c
  let q' : ℝ → ℝ := fun y => q₀ (min y c) + q (max y c) - q c
  have hmin : MapsTo (fun y => min y c) (Icc a b) (Icc a c) := fun y hy =>
    ⟨le_min hy.1 hac.le, min_le_right _ _⟩
  have hmax : MapsTo (fun y => max y c) (Icc a b) (Icc c b) := fun y hy =>
    ⟨le_max_right _ _, max_le hy.2 hcb⟩
  have hlow' : ∀ y ≤ c, p' y = p₀ y ∧ q' y = q₀ y := fun y hy => by
    simp [p', q', min_eq_left hy, max_eq_right hy]
  have hhigh' : ∀ y, c ≤ y → p' y = p y ∧ q' y = q y := fun y hy => by
    simp [p', q', min_eq_right hy, max_eq_left hy, hp₀c, hq₀c]
  -- the regions below and above
  have hcouple : ∀ R : Set Space, R ⊆ {z | z 1 ∈ Icc a c} → (P.restrict R).coupons = ∅ :=
    fun R hR => eq_empty_iff_forall_notMem.2 fun u ⟨hu, v, hv⟩ =>
      eq_empty_iff_forall_notMem.1 hQ₀ u ⟨hu, v, hR hv⟩
  have hbelow : ∀ (S₀ : ℝ → ℝ → ℝ → Prop) {k : ℕ} (g : Fin k → Fin x.src.length)
      (e : Fin k → TangleEnd κ), StrictMono g → (∀ j, e j = x.src.get (g j)) →
      (∀ j, ∀ y ∈ Icc a c, S₀ (p₀ y) (q₀ y) (f (g j) y)) →
      (∀ i, ∀ y ∈ Icc a c, S₀ (p₀ y) (q₀ y) (f i y) → ∃ j, g j = i) →
      IsStrands (P.restrict {z | z 1 ∈ Icc a c ∧ S₀ (p₀ (z 1)) (q₀ (z 1)) (z 0)}) e
          (fun _ => a) (fun _ => c) (fun j => δ (g j)) ∧
        (∀ d ∈ P.ribbons, ∀ j, d.framed.proj = δ (g j) c → d.colour = (e j).1 ∧
          bif (e j).2 then 0 < coord 1 d.direction else coord 1 d.direction < 0) ∧
        ∀ i j, i < j → ∀ y ∈ Icc a c, δ (g i) y 0 < δ (g j) y 0 := by
    intro S₀ k g e hg he hin hcov
    have h' := hδ.restrict {z | z 1 ∈ Icc a c ∧ S₀ (p₀ (z 1)) (q₀ (z 1)) (z 0)} g he
      (a := fun _ => a) (b := fun _ => c) (fun _ => ⟨le_rfl, le_rfl⟩)
      (fun j y hy => by
        show _ ∈ Icc a c ∧ S₀ _ _ _
        rw [hδ.2.1 (g j) y hy]
        exact ⟨hy, hin j y hy⟩)
      fun i y hy hU => by
        obtain ⟨j, hj⟩ := hcov i y hy (by
          have h := hU.2
          rwa [hδ.2.1 i y hy] at h)
        exact ⟨j, hj, hy⟩
    rw [RibbonPicture.restrict_restrict P (fun z hz => hz.1)] at h'
    refine ⟨h', fun d hd j hj => ?_, fun i j hij => hord₀ _ _ (hg hij)⟩
    rw [he j]
    exact hreg.colour_direction hac hδ (fun i k hik => hord₀ i k hik c hc₀) hd hj
  have hregion : ∀ (S₀ : ℝ → ℝ → ℝ → Prop), ∀ z ∈ P.points,
      (z 1 ∈ Icc a b ∧ S₀ (p' (z 1)) (q' (z 1)) (z 0)) ↔
        (z 1 ∈ Icc a c ∧ S₀ (p₀ (z 1)) (q₀ (z 1)) (z 0)) ∨
          (z 1 ∈ Icc c b ∧ S₀ (p (z 1)) (q (z 1)) (z 0)) := by
    intro S₀ z _
    constructor
    · rintro ⟨hy, hS⟩
      rcases le_total (z 1) c with h | h
      · rw [(hlow' _ h).1, (hlow' _ h).2] at hS
        exact .inl ⟨⟨hy.1, h⟩, hS⟩
      · rw [(hhigh' _ h).1, (hhigh' _ h).2] at hS
        exact .inr ⟨⟨h, hy.2⟩, hS⟩
    · rintro (⟨hy, hS⟩ | ⟨hy, hS⟩)
      · rw [← (hlow' _ hy.2).1, ← (hlow' _ hy.2).2] at hS
        exact ⟨⟨hy.1, hy.2.trans hcb⟩, hS⟩
      · rw [← (hhigh' _ hy.1).1, ← (hhigh' _ hy.1).2] at hS
        exact ⟨⟨hac.le.trans hy.1, hy.2⟩, hS⟩
  have hcongr : ∀ S₀ : ℝ → ℝ → ℝ → Prop,
      P.restrict {z | z 1 ∈ Icc a b ∧ S₀ (p' (z 1)) (q' (z 1)) (z 0)} =
        P.restrict ({z | z 1 ∈ Icc a c ∧ S₀ (p₀ (z 1)) (q₀ (z 1)) (z 0)} ∪
          {z | z 1 ∈ Icc c b ∧ S₀ (p (z 1)) (q (z 1)) (z 0)}) := fun S₀ =>
    P.restrict_congr (hregion S₀)
  have hat : ∀ (S₀ : ℝ → ℝ → ℝ → Prop), ∀ z ∈ P.ribbonSet, z 1 = c →
      (z ∈ {z : Space | z 1 ∈ Icc c b ∧ S₀ (p (z 1)) (q (z 1)) (z 0)} ↔
        z ∈ {z : Space | z 1 ∈ Icc a c ∧ S₀ (p₀ (z 1)) (q₀ (z 1)) (z 0)}) := by
    intro S₀ z _ hzc
    simp only [mem_ofPred_eq]
    rw [hzc, hp₀c, hq₀c]
    exact ⟨fun h => ⟨hc₀, h.2⟩, fun h => ⟨hc, h.2⟩⟩
  -- the three groups
  let gl : Fin x.left.length → Fin x.src.length := fun i => Fin.cast hlen.symm (Fin.castAdd _ i)
  let gm : Fin x.gen.src.length → Fin x.src.length := fun i =>
    Fin.cast hlen.symm (Fin.natAdd _ (Fin.castAdd _ i))
  let gr : Fin x.right.length → Fin x.src.length := fun i =>
    Fin.cast hlen.symm (Fin.natAdd _ (Fin.natAdd _ i))
  have hgl : ∀ i, δ (gl i) c = γl i c := fun i => by rw [hδφ]; simp [φ]
  have hgm : ∀ i, δ (gm i) c = β i := fun i => by rw [hδφ]; simp [φ]
  have hgr : ∀ i, δ (gr i) c = γr i c := fun i => by rw [hδφ]; simp [φ]
  have hcases : ∀ i, (∃ j, gl j = i) ∨ (∃ j, gm j = i) ∨ ∃ j, gr j = i := fun i => by
    obtain ⟨i, rfl⟩ : ∃ i', Fin.cast hlen.symm i' = i := ⟨Fin.cast hlen i, rfl⟩
    refine Fin.addCases (fun i => .inl ⟨i, rfl⟩)
      (fun i => Fin.addCases (fun i => .inr (.inl ⟨i, rfl⟩)) (fun i => .inr (.inr ⟨i, rfl⟩)) i) i
  have hget : (∀ j, x.left.get j = x.src.get (gl j)) ∧ (∀ j, x.gen.src.get j = x.src.get (gm j)) ∧
      ∀ j, x.right.get j = x.src.get (gr j) := by
    refine ⟨fun j => (List.getElem_append_left j.2).symm, fun j => Eq.symm ?_, fun j => Eq.symm ?_⟩
    · show (x.left ++ (x.gen.src ++ x.right))[x.left.length + (j : ℕ)]'(by simp; omega) = _
      simp [List.getElem_append_right, List.getElem_append_left]
    · show (x.left ++ (x.gen.src ++ x.right))[x.left.length + (x.gen.src.length + (j : ℕ))]'(by
        simp) = _
      simp [List.getElem_append_right]
  have hfl : ∀ j, f (gl j) c < p c := fun j => by simp [f, hgl, (hl j).2]
  have hfm : ∀ j, p c < f (gm j) c ∧ f (gm j) c < q c := fun j => by
    simp only [f, hgm]; exact (hb j).2
  have hfr : ∀ j, q c < f (gr j) c := fun j => by simp [f, hgr, (hr j).2]
  obtain ⟨hl₀, hls, hlo⟩ := hbelow (fun P _ X => X < P) gl x.left.get
    (fun i j (h : (i : ℕ) < j) => h) hget.1
    (fun j y hy => (hside _ y hy).1.2 (hfl j))
    (fun i y hy h => by
      have hh := (hside i y hy).1.1 h
      rcases hcases i with h' | ⟨j, rfl⟩ | ⟨j, rfl⟩
      · exact h'
      · exact absurd hh (hfm j).1.not_gt
      · exact absurd hh ((hpq c hc).trans (hfr j)).not_gt)
  obtain ⟨hm₀, hms, hmo⟩ := hbelow (fun P Q X => P < X ∧ X < Q) gm x.gen.src.get
    (fun i j (h : (i : ℕ) < j) => by show _ + (i : ℕ) < _ + (j : ℕ); omega) hget.2.1
    (fun j y hy => ⟨lt_of_le_of_ne (not_lt.1 fun h =>
        absurd ((hside _ y hy).1.1 h) (hfm j).1.not_gt) (hside _ y hy).2.2.1.symm,
      lt_of_le_of_ne (not_lt.1 fun h =>
        absurd ((hside _ y hy).2.1.1 h) (hfm j).2.not_gt) (hside _ y hy).2.2.2⟩)
    (fun i y hy h => by
      rcases hcases i with ⟨j, rfl⟩ | h' | ⟨j, rfl⟩
      · exact absurd ((hside _ y hy).1.2 (hfl j)) h.1.not_gt
      · exact h'
      · exact absurd ((hside _ y hy).2.1.2 (hfr j)) h.2.not_gt)
  obtain ⟨hr₀, hrs, hro⟩ := hbelow (fun _ Q X => Q < X) gr x.right.get
    (fun i j (h : (i : ℕ) < j) => by show _ + (_ + (i : ℕ)) < _ + (_ + (j : ℕ)); omega) hget.2.2
    (fun j y hy => (hside _ y hy).2.1.2 (hfr j))
    (fun i y hy h => by
      have hh := (hside i y hy).2.1.1 h
      rcases hcases i with ⟨j, rfl⟩ | ⟨j, rfl⟩ | h'
      · exact absurd hh ((hfl j).trans (hpq c hc)).not_gt
      · exact absurd hh (hfm j).2.not_gt
      · exact h')
  have hvert : ∀ (S₀ : ℝ → ℝ → ℝ → Prop) {s : List (TangleEnd κ)}
      (δ' : Fin s.length → ℝ → Space) (γ : Fin s.length → ℝ → Space),
      (P.restrict {z | z 1 ∈ Icc c b ∧ S₀ (p (z 1)) (q (z 1)) (z 0)}).coupons = ∅ →
      IsStrands (P.restrict {z | z 1 ∈ Icc a c ∧ S₀ (p₀ (z 1)) (q₀ (z 1)) (z 0)}) s.get
        (fun _ => a) (fun _ => c) δ' →
      (∀ d ∈ P.ribbons, ∀ j, d.framed.proj = δ' j c → d.colour = (s.get j).1 ∧
        bif (s.get j).2 then 0 < coord 1 d.direction else coord 1 d.direction < 0) →
      (∀ i j, i < j → ∀ y ∈ Icc a c, δ' i y 0 < δ' j y 0) →
      IsStrands (P.restrict {z | z 1 ∈ Icc c b ∧ S₀ (p (z 1)) (q (z 1)) (z 0)}) s.get
        (fun _ => c) (fun _ => b) γ →
      (∀ i j, i < j → ∀ y ∈ Icc c b, γ i y 0 < γ j y 0) → (∀ j, δ' j c = γ j c) →
      IsVertical (P.restrict {z | z 1 ∈ Icc a b ∧ S₀ (p' (z 1)) (q' (z 1)) (z 0)}) s a b := by
    intro S₀ s δ' γ hQ hd₀ hs₀ ho₀ hγ ho hmeet
    obtain ⟨γ', h', hhigh, hlow⟩ := hγ.prepend (lo' := fun _ => a) id injective_id hac hd₀ hs₀
      (fun z _ hz => hz.1.2) (fun z _ hz => hz.1.1) (hat S₀) (fun _ => rfl)
      (fun _ => ⟨rfl, rfl, hcb⟩) (fun i hi => absurd rfl (hi i)) hmeet
    rw [hcongr S₀]
    refine ⟨eq_empty_iff_forall_notMem.2 ?_, γ', h', fun i j hij y hy => ?_⟩
    · rintro u ⟨hu, v, hv | hv⟩
      · exact eq_empty_iff_forall_notMem.1 (hcouple _ fun z hz => hz.1) u ⟨hu, v, hv⟩
      · exact eq_empty_iff_forall_notMem.1 hQ u ⟨hu, v, hv⟩
    · rcases le_or_gt y c with hyc | hyc
      · simp only [show ∀ i, γ' i y = δ' i y from fun i => hlow i y hyc]
        exact ho₀ i j hij y ⟨hy.1, hyc⟩
      · rw [hhigh i y hyc.le, hhigh j y hyc.le]
        exact ho i j hij y ⟨hyc.le, hy.2⟩
  refine ⟨p', q', ((hp₀.comp (continuous_id.min continuous_const).continuousOn hmin).add
      (hp.comp (continuous_id.max continuous_const).continuousOn hmax)).sub continuousOn_const,
    ((hq₀.comp (continuous_id.min continuous_const).continuousOn hmin).add
      (hq.comp (continuous_id.max continuous_const).continuousOn hmax)).sub continuousOn_const,
    fun y hy => ?_, fun z hzP hy => ?_,
    hvert (fun P _ X => X < P) _ γl hQl hl₀ hls hlo hγl hordl hgl, ?_,
    hvert (fun _ Q X => Q < X) _ γr hQr hr₀ hrs hro hγr hordr hgr⟩
  · rcases le_or_gt y c with h | h
    · rw [(hlow' y h).1, (hlow' y h).2]
      exact hp₀q y ⟨hy.1, h⟩
    · rw [(hhigh' y h.le).1, (hhigh' y h.le).2]
      exact hpq y ⟨h.le, hy.2⟩
  · rcases le_or_gt (z 1) c with h | h
    · rw [(hlow' _ h).1, (hlow' _ h).2]
      have hmem : z ∈ (P.restrict {z | z 1 ∈ Icc a c}).ribbonSet := by
        rcases hzP with hzP | hzP
        · exact (restrict_ribbonSet _).superset ⟨hzP, hy.1, h⟩
        · obtain ⟨u, hu, v, rfl⟩ := mem_iUnion₂.1 hzP
          exact absurd (show u ∈ (P.restrict {z | z 1 ∈ Icc a c}).coupons from ⟨hu, v, hy.1, h⟩)
            (hQ₀ ▸ notMem_empty u)
      rw [hδ.2.2.1] at hmem
      obtain ⟨i, y, hyi, rfl⟩ := mem_iUnion.1 hmem
      rw [hδ.2.1 i y hyi]
      exact (hside i y hyi).2.2
    · rw [(hhigh' _ h.le).1, (hhigh' _ h.le).2]
      exact hz z hzP ⟨h.le, hy.2⟩
  · rw [hcongr fun P Q X => P < X ∧ X < Q]
    exact hm.prepend hac hm₀ hmo (hcouple _ fun z hz => hz.1) hms (fun z _ hz => hz.1.2)
      (fun z _ hz => hz.1.1) (hat fun P Q X => P < X ∧ X < Q)

end Canon.Skein

end
