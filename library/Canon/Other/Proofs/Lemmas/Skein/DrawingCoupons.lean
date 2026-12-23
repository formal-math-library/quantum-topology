import Canon.Other.Proofs.Skein.RibbonSkeinModule
import Canon.Other.Proofs.Lemmas.Skein.RibbonExamples
import Mathlib.Algebra.BigOperators.Finprod

/-!
# Products over the coupons of a drawing

A number for each coupon label gives a product over the coupons of a graph. It is the same for
isotopic graphs, and for a graph that agrees with a drawing in a cube it is the product outside
the cube times the product over the coupons of the diagram.

## Main statements

* `Canon.Skein.prod_coupons_isotopic`, `Canon.Skein.prod_coupons_agrees`.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.Skein

open SlicedTangle (Slice Generator)
open RibbonExamples

universe u v w

variable {A : Type w} [CommMonoid A] {κ : Type u}
  {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- The factor of a slice: that of its coupon, one for a slice without coupon. -/
def sliceFactor (f : CouponLabel κ Coupon → A) (x : Slice κ Coupon) : A :=
  match x.gen with
  | @Generator.coupon _ _ s t box => f ⟨s, t, box⟩
  | _ => 1

/-- The coupons of a word picture are those of its slices. -/
theorem exists_coupons_of_isWordPicture (f : CouponLabel κ Coupon → A) {P : SpacePicture κ Coupon} :
    ∀ {w : List (Slice κ Coupon)} {s : List (TangleEnd κ)}
      {a b : ℝ}, IsWordPicture P w s a b →
      ∃ S : Finset ((Icc (0 : ℝ × ℝ) 1 → Space) × CouponLabel κ Coupon),
        (∀ c, c ∈ S ↔ c ∈ P.coupons ∧ ∃ p, c.1 p 1 ∈ Icc a b) ∧
        (∀ c ∈ S, ∃ p, c.1 p 1 ∈ Ioo a b) ∧ ∏ c ∈ S, f c.2 = (w.map (sliceFactor f)).prod := by
  classical
  intro w
  induction w with
  | nil =>
    intro s a b h
    refine ⟨∅, fun c => ⟨fun hc => absurd hc (Finset.notMem_empty c), fun hc => ?_⟩, by simp,
      by simp⟩
    exact (h.1.le (show c ∈ (P.restrict {z | z 1 ∈ Icc a b}).coupons from hc)).elim
  | cons x w ih =>
    rintro s a b ⟨m, hm, ⟨p, q, -, -, hpq, hwall, hl, he, hr⟩, hw⟩
    obtain ⟨S, hS, hS', hprod⟩ := ih hw
    set Mid := (P.restrict {z | z 1 ∈ Icc a m ∧ p (z 1) < z 0 ∧ z 0 < q (z 1)}).coupons
    have hmid : ∀ c ∈ P.coupons, (∃ z, c.1 z 1 ∈ Icc a m) → c ∈ Mid := by
      rintro c hc ⟨z, hz⟩
      have hzP : c.1 z ∈ P.points := .inr (mem_iUnion₂.2 ⟨c, hc, mem_range_self _⟩)
      obtain ⟨hp', hq'⟩ := hwall _ hzP hz
      rcases lt_or_gt_of_ne hp' with h | h
      · exact (hl.1.le (⟨hc, z, hz, h⟩ : c ∈ (P.restrict
          {z | z 1 ∈ Icc a m ∧ z 0 < p (z 1)}).coupons)).elim
      rcases lt_or_gt_of_ne hq' with h' | h'
      · exact ⟨hc, z, hz, h, h'⟩
      · exact (hr.1.le (⟨hc, z, hz, h'⟩ : c ∈ (P.restrict
          {z | z 1 ∈ Icc a m ∧ q (z 1) < z 0}).coupons)).elim
    have hsplit : ∀ c, c ∈ P.coupons → ((∃ z, c.1 z 1 ∈ Icc a b) ↔
        c ∈ Mid ∨ ∃ z, c.1 z 1 ∈ Icc m b) := by
      refine fun c hc => ⟨fun ⟨z, hz⟩ => ?_, ?_⟩
      · rcases le_or_gt (c.1 z 1) m with h | h
        exacts [.inl (hmid c hc ⟨z, hz.1, h⟩), .inr ⟨z, h.le, hz.2⟩]
      · rintro (⟨-, z, hz, -⟩ | ⟨z, hz⟩)
        exacts [⟨z, hz.1, hz.2.trans hm.2.le⟩, ⟨z, hm.1.le.trans hz.1, hz.2⟩]
    have widen : ∀ c ∈ S, ∃ z, c.1 z 1 ∈ Ioo a b := fun c hc => by
      obtain ⟨z, hz⟩ := hS' c hc
      exact ⟨z, hm.1.trans hz.1, hz.2⟩
    obtain ⟨xl, g, xr⟩ := x
    cases g with
    | @coupon s' t' box =>
      obtain ⟨c₀, r, h, γ, hr0, hh, ha, hb, hK, -⟩ := he
      set K : (Icc (0 : ℝ × ℝ) 1 → Space) × CouponLabel κ Coupon :=
        (fun p => flatCoupon c₀ r h p, ⟨s', t', box⟩)
      have hKM : Mid = {K} := hK
      have hKS : K ∉ S := fun hin => by
        obtain ⟨z, hz⟩ := hS' K hin
        have h1 : (z : ℝ × ℝ).2 ≤ 1 := z.2.2.2
        have h2 := hz.1
        simp [K, flatCoupon_apply] at h2
        nlinarith
      refine ⟨insert K S, fun c => ?_, fun c hc => ?_, ?_⟩
      · rw [Finset.mem_insert, hS]
        constructor
        · rintro (rfl | ⟨hc, hz⟩)
          · have hKmem : K ∈ Mid := hKM ▸ rfl
            exact ⟨hKmem.1, (hsplit K hKmem.1).2 (.inl hKmem)⟩
          · exact ⟨hc, (hsplit c hc).2 (.inr hz)⟩
        · rintro ⟨hc, hz⟩
          rcases (hsplit c hc).1 hz with h | h
          exacts [.inl (hKM.le h), .inr ⟨hc, h⟩]
      · rcases Finset.mem_insert.1 hc with rfl | hc
        · refine ⟨⟨0, by simp⟩, ?_, ?_⟩ <;> simp [K, flatCoupon_apply] <;> linarith [hm.2]
        · exact widen c hc
      · rw [Finset.prod_insert hKS, hprod]
        simp [sliceFactor, K]
    | _ =>
      have hM : Mid = ∅ := he.1
      refine ⟨S, fun c => ?_, widen, by simp [hprod, sliceFactor]⟩
      rw [hS]
      refine ⟨fun ⟨hc, hz⟩ => ⟨hc, (hsplit c hc).2 (.inr hz)⟩, fun ⟨hc, hz⟩ => ⟨hc, ?_⟩⟩
      exact ((hsplit c hc).1 hz).resolve_left fun h => (hM.le h).elim

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Isotopic graphs have one product over their coupons. -/
theorem prod_coupons_isotopic (f : CouponLabel κ Coupon → A)
    {T T' : ClosedEmbeddedRibbonGraph κ Coupon I M} (h : T.IsIsotopic T') :
    ∏ c, f (T.1.label c) = ∏ c, f (T'.1.label c) := by
  induction h with
  | rel T T' h =>
    obtain ⟨_, _, _, -, -, -, -, -, -, -, eL, eE, eC, -, -, hC, -⟩ := h
    exact Fintype.prod_equiv eC _ _ fun c => by rw [hC]
  | refl T => rfl
  | symm T T' _ ih => exact ih.symm
  | trans T T' T'' _ _ ih ih' => exact ih.trans ih'

variable {V : Type u} [CategoryTheory.Category.{v} V] [CategoryTheory.MonoidalCategory V]
  [CategoryTheory.RightRigidCategory V]

/-- A graph that agrees with a drawing in a cube has the product outside times that over the
coupons of the diagram. -/
theorem prod_coupons_agrees (f : CouponLabel V (CouponColour V) → A) {φ : Space → M}
    (hφ : Function.Injective φ)
    {K : RibbonPicture V (CouponColour V) I M}
    {P : SpacePicture V (CouponColour V)} {s t : List (TangleEnd V)}
    {d : SlicedTangle V (CouponColour V) s t}
    {T : ClosedEmbeddedRibbonGraph V (CouponColour V) I M}
    (hd : IsDrawing P d) (hT : GraphAgreesWith φ K P T) :
    ∏ c, f (T.1.label c) = (∏ᶠ c ∈ K.coupons, f c.2) * (d.slices.map (sliceFactor f)).prod := by
  classical
  obtain ⟨S, hS, -, hprod⟩ := exists_coupons_of_isWordPicture f hd.2.1
  have hbox : P.coupons = ↑S := by
    ext c
    rw [Finset.mem_coe, hS]
    refine ⟨fun hc => ⟨hc, ⟨0, by simp⟩, abs_le.1 ?_⟩, And.left⟩
    exact (hd.1 _ (.inr (mem_iUnion₂.2 ⟨c, hc, mem_range_self _⟩))).2.1
  let g : (Icc (0 : ℝ × ℝ) 1 → Space) × CouponLabel V (CouponColour V) →
      (Icc (0 : ℝ × ℝ) 1 → M) × CouponLabel V (CouponColour V) :=
    fun c => (φ ∘ c.1, c.2)
  have hinj : Function.Injective fun c => ((fun p : Icc (0 : ℝ × ℝ) 1 => T.1.coupon c p,
      T.1.label c) : (Icc (0 : ℝ × ℝ) 1 → M) × CouponLabel V (CouponColour V)) :=
    fun c c' e => congrArg Prod.fst (T.1.injOn_coupon (x₁ := (c, 0)) (x₂ := (c', 0))
      (by simp) (by simp) (congrFun (congrArg Prod.fst e) ⟨0, by simp⟩))
  have hall : range (fun c => ((fun p : Icc (0 : ℝ × ℝ) 1 => T.1.coupon c p, T.1.label c) :
      (Icc (0 : ℝ × ℝ) 1 → M) × CouponLabel V (CouponColour V))) =
      K.coupons ∪ g '' ↑S := by
    rw [← hbox]
    exact congrArg Prod.snd hT.2.1
  have hfin : K.coupons.Finite := (Set.finite_range _).subset (hall ▸ subset_union_left)
  have hdisj : Disjoint K.coupons (g '' ↑S) := by
    rw [← hbox, Set.disjoint_right]
    rintro _ ⟨c, hc, rfl⟩ hK
    obtain ⟨h0, h1, h2⟩ := hd.1 _ (.inr (mem_iUnion₂.2 ⟨c, hc, mem_range_self ⟨0, by simp⟩⟩))
    refine Set.disjoint_left.1 hT.1 (.inr (mem_iUnion₂.2 ⟨_, hK, mem_range_self ⟨0, by simp⟩⟩))
      ⟨_, ?_, rfl⟩
    intro i
    fin_cases i
    exacts [h0.le, h1, h2.le]
  have hg : Function.Injective g := fun c c' e =>
    Prod.ext (funext fun p => hφ (congrFun (congrArg Prod.fst e) p))
      (congrArg Prod.snd e :)
  calc ∏ c, f (T.1.label c) = ∏ᶠ c, f (T.1.label c) := (finprod_eq_prod_of_fintype _).symm
    _ = ∏ᶠ x ∈ K.coupons ∪ g '' ↑S, f x.2 := by rw [← hall, finprod_mem_range hinj]
    _ = _ := by
      rw [finprod_mem_union hdisj hfin (S.finite_toSet.image g),
        finprod_mem_image hg.injOn, ← hprod, finprod_mem_coe_finset]

end Canon.Skein
