import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.Sweep

/-!
# The bottom ends of a drawing

A drawing shows the bottom ends of its diagram along every line a little above the bottom face,
so a picture is a drawing of diagrams with only one list of bottom ends; for a generic tangle it
is the list of ends on the bottom face.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.Skein.RibbonTangle

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {P : SpacePicture κ Coupon} {a b y : ℝ}

/-- The part of a picture in a region on a horizontal line. -/
def sliceSet (P : SpacePicture κ Coupon) (U : Set Space) (y : ℝ) : Set Space :=
  {z ∈ P.ribbonSet ∩ U | z 1 = y}

/-- Monotone strands in a region show the ends of those over a height, if these are in order. -/
lemma hasEnds_of_isStrands {U : Set Space} {n : ℕ} {e : Fin n → TangleEnd κ} {lo hi : Fin n → ℝ}
    {γ : Fin n → ℝ → Space} (h : IsStrands (P.restrict U) e lo hi γ) (s : List (TangleEnd κ))
    (k : Fin s.length → Fin n) (he : ∀ i, e (k i) = s.get i)
    (hk : ∀ i, y ∈ Ioo (lo (k i)) (hi (k i)))
    (hout : ∀ j, y ∈ Icc (lo j) (hi j) → ∃ i, k i = j)
    (hord : ∀ i i', i < i' → γ (k i) y 0 < γ (k i') y 0) :
    HasEnds P (sliceSet P U y) s := by
  obtain ⟨-, hh, hcov, hd⟩ := h
  rw [restrict_ribbonSet] at hcov
  have hmem : ∀ i, γ (k i) y ∈ P.ribbonSet ∩ U := fun i =>
    hcov ▸ mem_iUnion.2 ⟨k i, mem_image_of_mem _ (Ioo_subset_Icc_self (hk i))⟩
  refine ⟨List.ofFn fun i => (s.get i, γ (k i) y), ?_, List.pairwise_ofFn.2 fun i i' h =>
    hord i i' h, fun z => ?_, fun z hz => hz.1.1, fun p hp d hdP hdz => ?_⟩
  · simp [List.map_ofFn, Function.comp_def]
  · simp only [List.map_ofFn, List.mem_ofFn, Function.comp_apply]
    constructor
    · rintro ⟨hz, rfl⟩
      obtain ⟨j, u, hu, rfl⟩ := mem_iUnion.1 (hcov ▸ hz)
      rw [hh j u hu] at hout ⊢
      obtain ⟨i, rfl⟩ := hout j hu
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨hmem i, hh _ _ (Ioo_subset_Icc_self (hk i))⟩
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hp
    have := (hd d ⟨hdP, hdz.symm ▸ (hmem i).2⟩).2 (k i) y (hk i) hdz
    rwa [he] at this

/-- Vertical strands show their ends inside their slab. -/
lemma hasEnds_of_isVertical {U : Set Space} {s : List (TangleEnd κ)}
    (h : IsVertical (P.restrict U) s a b) (hy : y ∈ Ioo a b) : HasEnds P (sliceSet P U y) s := by
  obtain ⟨-, γ, hγ, hord⟩ := h
  exact hasEnds_of_isStrands hγ s id (fun _ => rfl) (fun _ => hy) (fun j _ => ⟨j, rfl⟩)
    fun i i' hii => hord i i' hii y (Ioo_subset_Icc_self hy)

/-- The only increasing pair of indices of two strands. -/
lemma eq_zero_one_of_lt {i i' : Fin 2} (h : i < i') : i = 0 ∧ i' = 1 := by
  revert i i'
  decide

/-- An elementary tangle shows its lower ends a little above its bottom. -/
lemma exists_hasEnds_of_isElementary {U : Set Space} {g : SlicedTangle.Generator κ Coupon}
    (h : IsElementary (P.restrict U) a b g) :
    ∃ c ∈ Ioc a b, ∀ y ∈ Ioo a c, HasEnds P (sliceSet P U y) g.src := by
  cases g with
  | crossing x x' o =>
    obtain ⟨-, γ, m, hm, hγ, hlow, -⟩ := h
    refine ⟨m, ⟨hm.1, hm.2.le⟩, fun y hy =>
      hasEnds_of_isStrands hγ [x, x'] id (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
        (fun _ => ⟨hy.1, hy.2.trans hm.2⟩) (fun j _ => ⟨j, rfl⟩) fun i i' hii => ?_⟩
    obtain ⟨rfl, rfl⟩ := eq_zero_one_of_lt (show (i : Fin 2) < i' from hii)
    exact hlow y ⟨hy.1.le, hy.2⟩
  | cup x =>
    obtain ⟨-, γ, m, hm, hγ, -⟩ := h
    exact ⟨m, ⟨hm.1, hm.2.le⟩, fun y hy => hasEnds_of_isStrands hγ [] Fin.elim0 (fun i => i.elim0)
      (fun i => i.elim0) (fun j hj => absurd hy.2 hj.1.not_gt) fun i => i.elim0⟩
  | cap x =>
    obtain ⟨-, γ, m, hm, hγ, -, hlow⟩ := h
    refine ⟨m, ⟨hm.1, hm.2.le⟩, fun y hy =>
      hasEnds_of_isStrands hγ [x, x.flip] id (Fin.forall_fin_two.2 ⟨rfl, rfl⟩) (fun _ => hy)
        (fun j _ => ⟨j, rfl⟩) fun i i' hii => ?_⟩
    obtain ⟨rfl, rfl⟩ := eq_zero_one_of_lt (show (i : Fin 2) < i' from hii)
    exact hlow y ⟨hy.1.le, hy.2⟩
  | @coupon s t box =>
    obtain ⟨o, r, h, γ, -, hh, hao, hob, -, hγ, -, -, hord, -⟩ := h
    refine ⟨o 1, ⟨hao, by linarith⟩, fun y hy =>
      hasEnds_of_isStrands hγ s (Fin.castAdd _) (fun i => by simp)
        (fun i => by simpa using hy) (fun j hj => ?_) fun i i' hii =>
        hord i i' hii y ⟨hy.1.le, hy.2.le⟩⟩
    revert hj
    refine Fin.addCases (fun i _ => ⟨i, rfl⟩) (fun i hj => ?_) j
    simp only [Fin.append_right] at hj
    linarith [hj.1, hy.2]

/-- A word picture shows the ends at its bottom along every line a little above it. -/
lemma exists_hasEnds {w : List (SlicedTangle.Slice κ Coupon)} {s t : List (TangleEnd κ)}
    (hab : a < b) (h : IsWordPicture P w s a b) (hw : SlicedTangle.IsPath s w t) :
    ∃ c ∈ Ioc a b, ∀ y ∈ Ioo a c, HasEnds P {z ∈ P.ribbonSet | z 1 = y} s := by
  cases w with
  | nil =>
    refine ⟨b, ⟨hab, le_rfl⟩, fun y hy => ?_⟩
    have := hasEnds_of_isVertical h hy
    rwa [show sliceSet P {z | z 1 ∈ Icc a b} y = {z ∈ P.ribbonSet | z 1 = y} from
      Set.ext fun z => ⟨fun h => ⟨h.1.1, h.2⟩,
        fun h => ⟨⟨h.1, show z 1 ∈ Icc a b from h.2 ▸ Ioo_subset_Icc_self hy⟩, h.2⟩⟩] at this
  | cons x w =>
    obtain ⟨c, hc, ⟨p, q, -, -, hpq, havoid, hl, hm, hr⟩, -⟩ := h
    obtain ⟨c', hc', hm'⟩ := exists_hasEnds_of_isElementary hm
    refine ⟨c', ⟨hc'.1, hc'.2.trans hc.2.le⟩, fun y hy => ?_⟩
    have hy' : y ∈ Ioo a c := ⟨hy.1, hy.2.trans_le hc'.2⟩
    have hy'' := Ioo_subset_Icc_self hy'
    have h3 := (hasEnds_of_isVertical hl hy').append
      ((hm' y hy).append (hasEnds_of_isVertical hr hy') ?_) ?_
    · rw [← hw.1, SlicedTangle.Slice.src]
      convert h3 using 1
      ext z
      constructor
      · rintro ⟨hz, rfl⟩
        obtain ⟨h1, h2⟩ := havoid z (.inl hz) hy''
        rcases lt_or_gt_of_ne h1 with hl' | hg'
        · exact .inl ⟨⟨hz, hy'', hl'⟩, rfl⟩
        · rcases lt_or_gt_of_ne h2 with hl'' | hg''
          · exact .inr (.inl ⟨⟨hz, hy'', hg', hl''⟩, rfl⟩)
          · exact .inr (.inr ⟨⟨hz, hy'', hg''⟩, rfl⟩)
      · rintro (h | h | h) <;> exact ⟨h.1.1, h.2⟩
    · rintro u ⟨⟨-, -, -, hu⟩, rfl⟩ v ⟨⟨-, -, hv⟩, e⟩
      rw [← e] at hu
      exact hu.trans hv
    · rintro u ⟨⟨-, -, hu⟩, rfl⟩ v (⟨⟨-, -, hv, -⟩, e⟩ | ⟨⟨-, -, hv⟩, e⟩)
      · rw [← e] at hu
        exact hu.trans hv
      · rw [← e] at hu
        exact (hu.trans (hpq _ (e.symm ▸ hy''))).trans hv

/-- Pictures with the same decorated points on a set, up to the lengths of the directions, show
there the same ends. -/
lemma HasEnds.congr {Q : SpacePicture κ Coupon} {A : Set Space} {s : List (TangleEnd κ)}
    (h : HasEnds P A s) (hA : A ⊆ Q.ribbonSet)
    (hd : ∀ d' ∈ Q.ribbons, d'.framed.proj ∈ A → ∃ d ∈ P.ribbons, d.framed.proj = d'.framed.proj ∧
      d.colour = d'.colour ∧ ∃ r > 0, coord 1 d'.direction = r * coord 1 d.direction) :
    HasEnds Q A s := by
  obtain ⟨l, hl, hp, hm, -, he⟩ := h
  refine ⟨l, hl, hp, hm, hA, fun p hpl d' hd' e => ?_⟩
  obtain ⟨d, hdP, hproj, hcol, r, hr, hdir⟩ :=
    hd d' hd' ((hm _).2 (e ▸ List.mem_map.2 ⟨p, hpl, rfl⟩))
  obtain ⟨h1, h2⟩ := he p hpl d hdP (hproj.trans e)
  refine ⟨hcol ▸ h1, ?_⟩
  rw [hdir]
  cases hb : p.1.2 <;> simp only [hb, cond_true, cond_false] at h2 ⊢
  exacts [mul_neg_of_pos_of_neg hr h2, mul_pos hr h2]

end Canon.Skein.RibbonTangle

end
