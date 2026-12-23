import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.DrawingTrim
import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Data.Finset.DenselyOrdered

/-!
# Slices of a picture made of branches

When a picture is made of finitely many branches, each a function of the height on an interval,
a slab shows one slice as soon as the branches in it are in the order of the slice at every
height: walls between them are then continuous selections, so none has to be given.

## Main definitions

* `Canon.Skein.Branch`, `Canon.Skein.IsBranched`: branches and the pictures made of them.
* `Canon.Skein.IsSlab`: the order of the branches in a slab.

## Main results

* `Canon.Skein.IsBranched.isSlice_cap`, `Canon.Skein.IsBranched.isSlice_cup`,
  `Canon.Skein.IsBranched.isSlice_crossing`, `Canon.Skein.IsBranched.isSlice_coupon`
* `Canon.Skein.IsBranched.isWordPicture_nil`
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon.Skein

open RibbonExamples (Space)
open SlicedTangle (Slice)

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- A function on an interval, for the abscissa of something in a slab. -/
abbrev Piece : Type := ℝ × ℝ × (ℝ → ℝ)

/-- Between finitely many functions on intervals, one family below the other wherever both are
defined, runs a continuous function. -/
lemma exists_between (low high : List Piece)
    (hlow : ∀ f ∈ low, ContinuousOn f.2.2 (Icc f.1 f.2.1))
    (hhigh : ∀ f ∈ high, ContinuousOn f.2.2 (Icc f.1 f.2.1))
    (hlt : ∀ f ∈ low, ∀ g ∈ high, ∀ y ∈ Icc f.1 f.2.1, y ∈ Icc g.1 g.2.1 → f.2.2 y < g.2.2 y) :
    ∃ p : ℝ → ℝ, Continuous p ∧ (∀ f ∈ low, ∀ y ∈ Icc f.1 f.2.1, f.2.2 y < p y) ∧
      ∀ f ∈ high, ∀ y ∈ Icc f.1 f.2.1, p y < f.2.2 y := by
  classical
  let t : ℝ → Set ℝ := fun y =>
    (⋂ f ∈ low, ⋂ (_ : y ∈ Icc f.1 f.2.1), Ioi (f.2.2 y)) ∩
      ⋂ f ∈ high, ⋂ (_ : y ∈ Icc f.1 f.2.1), Iio (f.2.2 y)
  have ht : ∀ y, Convex ℝ (t y) := fun y =>
    (convex_iInter₂ fun f _ => convex_iInter fun _ => convex_Ioi _).inter
      (convex_iInter₂ fun f _ => convex_iInter fun _ => convex_Iio _)
  have hne : ∀ y, (t y).Nonempty := fun y => by
    set A := ((low.filter fun f => y ∈ Icc f.1 f.2.1).map fun f => f.2.2 y).toFinset
    set B := ((high.filter fun f => y ∈ Icc f.1 f.2.1).map fun f => f.2.2 y).toFinset
    obtain ⟨v, hA, hB⟩ := Set.Finite.exists_between' A.finite_toSet B.finite_toSet
      fun u hu w hw => by
      simp only [A, B, List.coe_toFinset, mem_ofPred_eq, List.mem_map, List.mem_filter,
        decide_eq_true_eq] at hu hw
      obtain ⟨f, ⟨hf, hfy⟩, rfl⟩ := hu
      obtain ⟨g, ⟨hg, hgy⟩, rfl⟩ := hw
      exact hlt f hf g hg y hfy hgy
    refine ⟨v, ?_, ?_⟩ <;> simp only [mem_iInter]
    · exact fun f hf hy => hA _ (by simpa [A] using ⟨_, _, _, ⟨hf, hy⟩, rfl⟩)
    · exact fun f hf hy => hB _ (by simpa [B] using ⟨_, _, _, ⟨hf, hy⟩, rfl⟩)
  obtain ⟨g, hg⟩ := exists_continuous_forall_mem_convex_of_local_const ht fun y => by
    obtain ⟨v, hv, hv'⟩ := hne y
    simp only [mem_iInter] at hv hv'
    refine ⟨v, ?_⟩
    have hev : ∀ (R : ℝ → ℝ → Prop), (∀ a, IsOpen {u | R u a}) → ∀ f : Piece,
        ContinuousOn f.2.2 (Icc f.1 f.2.1) → (y ∈ Icc f.1 f.2.1 → R (f.2.2 y) v) →
        ∀ᶠ z in 𝓝 y, z ∈ Icc f.1 f.2.1 → R (f.2.2 z) v := fun R hR f hf h => by
      by_cases hy : y ∈ Icc f.1 f.2.1
      · exact eventually_nhdsWithin_iff.1 ((hf y hy).eventually ((hR v).mem_nhds (h hy)))
      · exact Filter.mem_of_superset (isClosed_Icc.isOpen_compl.mem_nhds hy) fun z hz hz' => absurd hz' hz
    filter_upwards [(eventually_all_finite (List.finite_toSet low)).2 fun f hf =>
        hev (· < ·) (fun a => isOpen_Iio) f (hlow f hf) (hv f hf),
      (eventually_all_finite (List.finite_toSet high)).2 fun f hf =>
        hev (· > ·) (fun a => isOpen_Ioi) f (hhigh f hf) (hv' f hf)] with z h h'
    exact ⟨mem_iInter₂.2 fun f hf => mem_iInter.2 (h f hf),
      mem_iInter₂.2 fun f hf => mem_iInter.2 (h' f hf)⟩
  refine ⟨g, g.continuous, fun f hf y hy => ?_, fun f hf y hy => ?_⟩
  · exact mem_iInter.1 (mem_iInter₂.1 (hg y).1 f hf) hy
  · exact mem_iInter.1 (mem_iInter₂.1 (hg y).2 f hf) hy

/-- A branch: a point for each height of an interval, with the end that it shows there. -/
structure Branch (κ : Type u) where
  /-- The colour and the direction. -/
  tip : TangleEnd κ
  /-- The lowest height. -/
  lo : ℝ
  /-- The highest height. -/
  hi : ℝ
  /-- The point at a height. -/
  point : ℝ → Space

/-- The abscissa of a branch, on its interval. -/
def Branch.piece (β : Branch κ) : Piece := (β.lo, β.hi, fun y => β.point y 0)

variable {ι : Type*}

/-- The branches are the strands of the picture. -/
def IsBranched (P : SpacePicture κ Coupon) (β : ι → Branch κ) : Prop :=
  ∃ (n : ℕ) (ε : Fin n ≃ ι), IsStrands P (fun i => (β (ε i)).tip) (fun i => (β (ε i)).lo)
    (fun i => (β (ε i)).hi) fun i => (β (ε i)).point

/-- The branches `L`, `M` and `R` are all that meet the slab, those in `L` and in `R` run through
it in their order, and at every height those in `L` are left of those in `M` and both are left of
those in `R`. -/
structure IsSlab (β : ι → Branch κ) (L M R : List ι) (a b : ℝ) : Prop where
  left_spans : ∀ i ∈ L, (β i).lo ≤ a ∧ b ≤ (β i).hi
  right_spans : ∀ i ∈ R, (β i).lo ≤ a ∧ b ≤ (β i).hi
  left_sorted : L.Pairwise fun i j => ∀ y ∈ Icc a b, (β i).point y 0 < (β j).point y 0
  right_sorted : R.Pairwise fun i j => ∀ y ∈ Icc a b, (β i).point y 0 < (β j).point y 0
  left_middle : ∀ i ∈ L, ∀ j ∈ M, ∀ y ∈ Icc a b, y ∈ Icc (β j).lo (β j).hi →
    (β i).point y 0 < (β j).point y 0
  middle_right : ∀ j ∈ M, ∀ k ∈ R, ∀ y ∈ Icc a b, y ∈ Icc (β j).lo (β j).hi →
    (β j).point y 0 < (β k).point y 0
  left_right : ∀ i ∈ L, ∀ k ∈ R, ∀ y ∈ Icc a b, (β i).point y 0 < (β k).point y 0
  exhaustive : ∀ i, ∀ y ∈ Icc a b, y ∈ Icc (β i).lo (β i).hi → i ∈ L ∨ i ∈ M ∨ i ∈ R

namespace IsBranched

variable {P : SpacePicture κ Coupon} {β : ι → Branch κ} (hP : IsBranched P β)
include hP

lemma point_one (i : ι) {y : ℝ} (hy : y ∈ Icc (β i).lo (β i).hi) : (β i).point y 1 = y := by
  obtain ⟨n, ε, h⟩ := hP
  simpa using h.2.1 (ε.symm i) y (by simpa using hy)

lemma continuousOn_piece (i : ι) :
    ContinuousOn (β i).piece.2.2 (Icc (β i).piece.1 (β i).piece.2.1) := by
  obtain ⟨n, ε, h⟩ := hP
  have := (EuclideanSpace.proj (0 : Fin 3)).continuous.comp_continuousOn (h.1 (ε.symm i))
  simp only [Equiv.apply_symm_apply] at this
  exact this

lemma exists_of_mem_ribbonSet {z : Space} (hz : z ∈ P.ribbonSet) :
    ∃ i, ∃ y ∈ Icc (β i).lo (β i).hi, (β i).point y = z := by
  obtain ⟨n, ε, h⟩ := hP
  rw [h.2.2.1, mem_iUnion] at hz
  obtain ⟨i, hi⟩ := hz
  exact ⟨ε i, hi⟩

/-- The parts of branches that lie in a region are its strands. -/
lemma isStrands_restrict {U : Set Space} {k : ℕ} (g : Fin k → ι) {e : Fin k → TangleEnd κ}
    {a b : Fin k → ℝ} (he : ∀ j, e j = (β (g j)).tip)
    (hab : ∀ j, (β (g j)).lo ≤ a j ∧ b j ≤ (β (g j)).hi)
    (hin : ∀ j, ∀ y ∈ Icc (a j) (b j), (β (g j)).point y ∈ U)
    (hcover : ∀ i, ∀ y ∈ Icc (β i).lo (β i).hi, (β i).point y ∈ U →
      ∃ j, g j = i ∧ y ∈ Icc (a j) (b j)) :
    IsStrands (P.restrict U) e a b fun j => (β (g j)).point := by
  obtain ⟨n, ε, h⟩ := hP
  have := h.restrict U (fun j => ε.symm (g j)) (e' := e) (fun j => by simpa using he j)
    (a := a) (b := b) (fun j => by simpa using hab j) (fun j => by simpa using hin j)
    fun i y hy hU => by
      obtain ⟨j, hj, hy'⟩ := hcover (ε i) y hy hU
      exact ⟨j, by simp [hj], hy'⟩
  simpa using this

/-- A row of branches that spans a region is a picture of vertical strands. -/
lemma isVertical_restrict {U : Set Space} {a b : ℝ} (L : List ι) {s : List (TangleEnd κ)}
    (hs : L.map (fun i => (β i).tip) = s) (hspan : ∀ i ∈ L, (β i).lo ≤ a ∧ b ≤ (β i).hi)
    (hsort : L.Pairwise fun i j => ∀ y ∈ Icc a b, (β i).point y 0 < (β j).point y 0)
    (hQ : ∀ c ∈ P.coupons, ∀ p, c.1 p ∉ U) (hin : ∀ i ∈ L, ∀ y ∈ Icc a b, (β i).point y ∈ U)
    (hcover : ∀ i, ∀ y ∈ Icc (β i).lo (β i).hi, (β i).point y ∈ U → i ∈ L ∧ y ∈ Icc a b) :
    IsVertical (P.restrict U) s a b := by
  subst hs
  refine ⟨eq_empty_iff_forall_notMem.2 fun c ⟨hc, p, hp⟩ => hQ c hc p hp,
    fun k => (β (L.get (k.cast (by simp)))).point,
    hP.isStrands_restrict (fun k => L.get (k.cast (by simp))) (fun k => by simp)
      (fun k => hspan _ (List.get_mem _ _)) (fun k => hin _ (List.get_mem _ _))
      fun i y hy hU => ?_,
    fun i j hij y hy => List.pairwise_iff_get.1 hsort (i.cast _) (j.cast _) hij y hy⟩
  obtain ⟨hi, hab⟩ := hcover i y hy hU
  obtain ⟨k, rfl⟩ := List.mem_iff_get.1 hi
  exact ⟨k.cast (by simp), rfl, hab⟩

/-- Above the last event a row of branches is a picture of no slices. -/
theorem isWordPicture_nil {a b : ℝ} (L : List ι) {s : List (TangleEnd κ)}
    (hs : L.map (fun i => (β i).tip) = s) (hspan : ∀ i ∈ L, (β i).lo ≤ a ∧ b ≤ (β i).hi)
    (hsort : L.Pairwise fun i j => ∀ y ∈ Icc a b, (β i).point y 0 < (β j).point y 0)
    (hex : ∀ i, ∀ y ∈ Icc a b, y ∈ Icc (β i).lo (β i).hi → i ∈ L)
    (hQ : ∀ c ∈ P.coupons, ∀ p, c.1 p 1 ∉ Icc a b) : IsWordPicture P [] s a b := by
  refine hP.isVertical_restrict L hs hspan hsort hQ (fun i hi y hy => ?_) fun i y hy hU => ?_
  · show _ ∈ Icc a b
    rwa [hP.point_one i ⟨(hspan i hi).1.trans hy.1, hy.2.trans (hspan i hi).2⟩]
  · change _ ∈ Icc a b at hU
    rw [hP.point_one i hy] at hU
    exact ⟨hex i y hU hy, hU⟩

/-- In a slab in order, with the coupons between the two given bounds, there are walls, and the
slice is that of the middle. -/
theorem isSlice {x : Slice κ Coupon} {L M R : List ι} {a b : ℝ} (lb rb : List Piece)
    (hs : IsSlab β L M R a b) (hl : L.map (fun i => (β i).tip) = x.left)
    (hr : R.map (fun i => (β i).tip) = x.right)
    (hlb : ∀ f ∈ lb, ContinuousOn f.2.2 (Icc f.1 f.2.1))
    (hrb : ∀ f ∈ rb, ContinuousOn f.2.2 (Icc f.1 f.2.1))
    (hL : ∀ i ∈ L, ∀ f ∈ lb, ∀ y ∈ Icc a b, y ∈ Icc f.1 f.2.1 → (β i).point y 0 < f.2.2 y)
    (hR : ∀ k ∈ R, ∀ f ∈ rb, ∀ y ∈ Icc a b, y ∈ Icc f.1 f.2.1 → f.2.2 y < (β k).point y 0)
    (hQ : ∀ c ∈ P.coupons, ∀ w, c.1 w 1 ∈ Icc a b → (∃ f ∈ lb, c.1 w 1 ∈ Icc f.1 f.2.1 ∧
      f.2.2 (c.1 w 1) ≤ c.1 w 0) ∧ ∃ f ∈ rb, c.1 w 1 ∈ Icc f.1 f.2.1 ∧ c.1 w 0 ≤ f.2.2 (c.1 w 1))
    (hgen : ∀ U : Set Space, (∀ z ∈ U, z 1 ∈ Icc a b) →
      (∀ j ∈ M, ∀ y ∈ Icc a b, y ∈ Icc (β j).lo (β j).hi → (β j).point y ∈ U) →
      (∀ i, ∀ y ∈ Icc (β i).lo (β i).hi, (β i).point y ∈ U → i ∈ M ∧ y ∈ Icc a b) →
      (∀ c ∈ P.coupons, ∀ w, c.1 w 1 ∈ Icc a b → c.1 w ∈ U) →
      IsElementary (P.restrict U) a b x.gen) :
    IsSlice P x a b := by
  classical
  let cut : Piece → Piece := fun f => (max f.1 a, min f.2.1 b, f.2.2)
  let pc : ι → Piece := fun i => cut (β i).piece
  have hcut : ∀ (f : Piece) y, y ∈ Icc (cut f).1 (cut f).2.1 ↔ y ∈ Icc f.1 f.2.1 ∧ y ∈ Icc a b :=
    fun f y => by simp [cut, mem_Icc]; tauto
  have hpc : ∀ i, ContinuousOn (pc i).2.2 (Icc (pc i).1 (pc i).2.1) := fun i =>
    (hP.continuousOn_piece i).mono fun y hy => ((hcut _ y).1 hy).1
  obtain ⟨q, hq, hMq, hqR⟩ := exists_between (L.map pc ++ M.map pc ++ rb.map cut) (R.map pc)
    (by
      simp only [List.mem_append, List.mem_map]
      rintro _ ((⟨i, -, rfl⟩ | ⟨i, -, rfl⟩) | ⟨f, hf, rfl⟩)
      exacts [hpc i, hpc i, (hrb f hf).mono fun y hy => ((hcut f y).1 hy).1])
    (by simpa using fun i _ => hpc i)
    (by
      simp only [List.mem_append, List.mem_map]
      rintro _ ((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨f, hf, rfl⟩) _ ⟨k, hk, rfl⟩ y hy hy'
      · exact hs.left_right i hi k hk y ((hcut _ y).1 hy).2
      · exact hs.middle_right i hi k hk y ((hcut _ y).1 hy).2 ((hcut _ y).1 hy).1
      · exact hR k hk f hf y ((hcut _ y).1 hy).2 ((hcut _ y).1 hy).1)
  obtain ⟨p, hp, hLp, hpM⟩ := exists_between (L.map pc)
    ((a, b, q) :: (M.map pc ++ lb.map cut))
    (by simpa using fun i _ => hpc i)
    (by
      simp only [List.mem_cons, List.mem_append, List.mem_map]
      rintro _ (rfl | ⟨i, -, rfl⟩ | ⟨f, hf, rfl⟩)
      exacts [hq.continuousOn, hpc i, (hlb f hf).mono fun y hy => ((hcut f y).1 hy).1])
    (by
      simp only [List.mem_cons, List.mem_append, List.mem_map]
      rintro _ ⟨i, hi, rfl⟩ _ (rfl | ⟨j, hj, rfl⟩ | ⟨f, hf, rfl⟩) y hy hy'
      · exact hMq _ (by simp only [List.mem_append, List.mem_map]; exact .inl (.inl ⟨i, hi, rfl⟩))
          y hy
      · exact hs.left_middle i hi j hj y ((hcut _ y).1 hy).2 ((hcut _ y).1 hy').1
      · exact hL i hi f hf y ((hcut _ y).1 hy).2 ((hcut _ y).1 hy').1)
  have hpq : ∀ y ∈ Icc a b, p y < q y := fun y hy => hpM _ (List.mem_cons_self ..) y hy
  have hLs : ∀ i ∈ L, ∀ y ∈ Icc a b, y ∈ Icc (β i).lo (β i).hi ∧ (β i).point y 0 < p y :=
    fun i hi y hy =>
      have h : y ∈ Icc (β i).lo (β i).hi :=
        ⟨(hs.left_spans i hi).1.trans hy.1, hy.2.trans (hs.left_spans i hi).2⟩
      ⟨h, hLp _ (List.mem_map_of_mem hi) y ((hcut _ y).2 ⟨h, hy⟩)⟩
  have hRs : ∀ i ∈ R, ∀ y ∈ Icc a b, y ∈ Icc (β i).lo (β i).hi ∧ q y < (β i).point y 0 :=
    fun i hi y hy =>
      have h : y ∈ Icc (β i).lo (β i).hi :=
        ⟨(hs.right_spans i hi).1.trans hy.1, hy.2.trans (hs.right_spans i hi).2⟩
      ⟨h, hqR _ (List.mem_map_of_mem hi) y ((hcut _ y).2 ⟨h, hy⟩)⟩
  have hMs : ∀ i ∈ M, ∀ y ∈ Icc a b, y ∈ Icc (β i).lo (β i).hi →
      p y < (β i).point y 0 ∧ (β i).point y 0 < q y := fun i hi y hy h =>
    ⟨hpM _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem hi))) y
        ((hcut _ y).2 ⟨h, hy⟩),
      hMq _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hi))) y
        ((hcut _ y).2 ⟨h, hy⟩)⟩
  have hQs : ∀ c ∈ P.coupons, ∀ w, c.1 w 1 ∈ Icc a b →
      p (c.1 w 1) < c.1 w 0 ∧ c.1 w 0 < q (c.1 w 1) := fun c hc w hw => by
    obtain ⟨⟨f, hf, hfy, hfx⟩, g, hg, hgy, hgx⟩ := hQ c hc w hw
    exact ⟨(hpM _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem hf))) _
        ((hcut f _).2 ⟨hfy, hw⟩)).trans_le hfx,
      hgx.trans_lt (hMq _ (List.mem_append_right _ (List.mem_map_of_mem hg)) _
        ((hcut g _).2 ⟨hgy, hw⟩))⟩
  have hcase : ∀ i, ∀ y ∈ Icc (β i).lo (β i).hi, y ∈ Icc a b →
      (i ∈ L ∧ (β i).point y 0 < p y ∧ (β i).point y 0 < q y) ∨
        (i ∈ M ∧ p y < (β i).point y 0 ∧ (β i).point y 0 < q y) ∨
        (i ∈ R ∧ q y < (β i).point y 0 ∧ p y < (β i).point y 0) := fun i y hy hab => by
    rcases hs.exhaustive i y hab hy with h | h | h
    · exact .inl ⟨h, (hLs i h y hab).2, (hLs i h y hab).2.trans (hpq y hab)⟩
    · exact .inr (.inl ⟨h, hMs i h y hab hy⟩)
    · exact .inr (.inr ⟨h, (hRs i h y hab).2, (hpq y hab).trans (hRs i h y hab).2⟩)
  refine ⟨p, q, hp.continuousOn, hq.continuousOn, hpq, fun z hz hzy => ?_, ?_, ?_, ?_⟩
  · rcases hz with hz | hz
    · obtain ⟨i, y, hy, rfl⟩ := hP.exists_of_mem_ribbonSet hz
      rw [hP.point_one i hy] at hzy ⊢
      rcases hcase i y hy hzy with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
      exacts [⟨h.1.ne, h.2.ne⟩, ⟨h.1.ne', h.2.ne⟩, ⟨h.2.ne', h.1.ne'⟩]
    · obtain ⟨c, hc, w, rfl⟩ := mem_iUnion₂.1 hz
      exact ⟨(hQs c hc w hzy).1.ne', (hQs c hc w hzy).2.ne⟩
  · refine hP.isVertical_restrict L hl hs.left_spans hs.left_sorted
      (fun c hc w ⟨hw, h⟩ => (h.trans (hQs c hc w hw).1).false)
      (fun i hi y hy => ⟨by rwa [hP.point_one i (hLs i hi y hy).1], by
        rw [hP.point_one i (hLs i hi y hy).1]; exact (hLs i hi y hy).2⟩) fun i y hy ⟨hab, h⟩ => ?_
    rw [hP.point_one i hy] at hab h
    rcases hcase i y hy hab with h' | ⟨-, h', -⟩ | ⟨-, -, h'⟩
    exacts [⟨h'.1, hab⟩, absurd h h'.not_gt, absurd h h'.not_gt]
  · refine hgen _ (fun z hz => hz.1) (fun j hj y hy h => ?_) (fun i y hy ⟨hab, h, h'⟩ => ?_)
      fun c hc w hw => ⟨hw, hQs c hc w hw⟩
    · show _ ∈ Icc a b ∧ _
      rw [hP.point_one j h]
      exact ⟨hy, hMs j hj y hy h⟩
    rw [hP.point_one i hy] at hab h h'
    rcases hcase i y hy hab with ⟨-, h'', -⟩ | ⟨h'', -⟩ | ⟨-, h'', -⟩
    exacts [absurd h h''.not_gt, ⟨h'', hab⟩, absurd h' h''.not_gt]
  · refine hP.isVertical_restrict R hr hs.right_spans hs.right_sorted
      (fun c hc w ⟨hw, h⟩ => (h.trans (hQs c hc w hw).2).false)
      (fun i hi y hy => ⟨by rwa [hP.point_one i (hRs i hi y hy).1], by
        rw [hP.point_one i (hRs i hi y hy).1]; exact (hRs i hi y hy).2⟩) fun i y hy ⟨hab, h⟩ => ?_
    rw [hP.point_one i hy] at hab h
    rcases hcase i y hy hab with ⟨-, -, h'⟩ | ⟨-, -, h'⟩ | h'
    exacts [absurd h h'.not_gt, absurd h h'.not_gt, ⟨h'.1, hab⟩]

/-- The two branches in a region are its two strands. -/
lemma isStrands_pair {U : Set Space} {i j : ι} {e e' : TangleEnd κ} {a b : ℝ}
    (hi₀ : (β i).tip = e ∧ (β i).lo ≤ a ∧ b ≤ (β i).hi)
    (hj₀ : (β j).tip = e' ∧ (β j).lo ≤ a ∧ b ≤ (β j).hi)
    (hin : ∀ k ∈ [i, j], ∀ y ∈ Icc a b, y ∈ Icc (β k).lo (β k).hi → (β k).point y ∈ U)
    (hcov : ∀ k, ∀ y ∈ Icc (β k).lo (β k).hi, (β k).point y ∈ U →
      k ∈ [i, j] ∧ y ∈ Icc a b) :
    IsStrands (P.restrict U) ![e, e'] (fun _ => a) (fun _ => b) ![(β i).point, (β j).point] := by
  have h : ![(β i).point, (β j).point] = fun k => (β (![i, j] k)).point :=
    funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  rw [h]
  refine hP.isStrands_restrict ![i, j] (Fin.forall_fin_two.2 ⟨hi₀.1.symm, hj₀.1.symm⟩)
    (Fin.forall_fin_two.2 ⟨hi₀.2, hj₀.2⟩) (Fin.forall_fin_two.2 ⟨?_, ?_⟩) fun k y hy hU => ?_
  · exact fun y hy => hin i (List.mem_cons_self ..) y hy
      ⟨hi₀.2.1.trans hy.1, hy.2.trans hi₀.2.2⟩
  · exact fun y hy => hin j (List.mem_cons_of_mem _ (List.mem_singleton_self _)) y hy
      ⟨hj₀.2.1.trans hy.1, hy.2.trans hj₀.2.2⟩
  · obtain ⟨hk, hab⟩ := hcov k y hy hU
    rcases List.mem_pair.1 hk with rfl | rfl
    exacts [⟨0, rfl, hab⟩, ⟨1, rfl, hab⟩]

section Elementary

variable {L R : List ι} {i j : ι} {l r : List (TangleEnd κ)} {a b m : ℝ}
  (hl : L.map (fun k => (β k).tip) = l) (hr : R.map (fun k => (β k).tip) = r)
  (hs : IsSlab β L [i, j] R a b) (hm : m ∈ Ioo a b)
  (hQ : ∀ c ∈ P.coupons, ∀ p, c.1 p 1 ∉ Icc a b)
include hl hr hs hm hQ

/-- A slab with one maximum between two rows. -/
theorem isSlice_cap {x : TangleEnd κ} (hi₀ : (β i).tip = x ∧ (β i).lo ≤ a ∧ (β i).hi = m)
    (hj₀ : (β j).tip = x.flip ∧ (β j).lo ≤ a ∧ (β j).hi = m)
    (hmeet : (β i).point m = (β j).point m)
    (hlt : ∀ y ∈ Ico a m, (β i).point y 0 < (β j).point y 0) :
    IsSlice P ⟨l, .cap x, r⟩ a b := by
  refine hP.isSlice [] [] hs hl hr (by simp) (by simp) (by simp) (by simp)
    (fun c hc w hw => absurd hw (hQ c hc w)) fun U hU hin hcov _ => ?_
  refine ⟨eq_empty_iff_forall_notMem.2 fun c ⟨hc, w, hw⟩ => hQ c hc w (hU _ hw),
    ![(β i).point, (β j).point], m, hm, ?_, hmeet, hlt⟩
  refine hP.isStrands_pair ⟨hi₀.1, hi₀.2.1, hi₀.2.2.ge⟩ ⟨hj₀.1, hj₀.2.1, hj₀.2.2.ge⟩
    (fun k hk y hy h => hin k hk y ⟨hy.1, hy.2.trans hm.2.le⟩ h) fun k y hy hU' => ?_
  obtain ⟨hk, hab⟩ := hcov k y hy hU'
  rcases List.mem_pair.1 hk with rfl | rfl
  exacts [⟨by simp, hab.1, hy.2.trans hi₀.2.2.le⟩, ⟨by simp, hab.1, hy.2.trans hj₀.2.2.le⟩]

/-- A slab with one minimum between two rows. -/
theorem isSlice_cup {x : TangleEnd κ} (hi₀ : (β i).tip = x ∧ b ≤ (β i).hi ∧ (β i).lo = m)
    (hj₀ : (β j).tip = x.flip ∧ b ≤ (β j).hi ∧ (β j).lo = m)
    (hmeet : (β i).point m = (β j).point m)
    (hlt : ∀ y ∈ Ioc m b, (β i).point y 0 < (β j).point y 0) :
    IsSlice P ⟨l, .cup x, r⟩ a b := by
  refine hP.isSlice [] [] hs hl hr (by simp) (by simp) (by simp) (by simp)
    (fun c hc w hw => absurd hw (hQ c hc w)) fun U hU hin hcov _ => ?_
  refine ⟨eq_empty_iff_forall_notMem.2 fun c ⟨hc, w, hw⟩ => hQ c hc w (hU _ hw),
    ![(β i).point, (β j).point], m, hm, ?_, hmeet, hlt⟩
  refine hP.isStrands_pair ⟨hi₀.1, hi₀.2.2.le, hi₀.2.1⟩ ⟨hj₀.1, hj₀.2.2.le, hj₀.2.1⟩
    (fun k hk y hy h => hin k hk y ⟨hm.1.le.trans hy.1, hy.2⟩ h) fun k y hy hU' => ?_
  obtain ⟨hk, hab⟩ := hcov k y hy hU'
  rcases List.mem_pair.1 hk with rfl | rfl
  exacts [⟨by simp, hi₀.2.2.ge.trans hy.1, hab.2⟩, ⟨by simp, hj₀.2.2.ge.trans hy.1, hab.2⟩]

/-- A slab with one crossing between two rows. -/
theorem isSlice_crossing {x x' : TangleEnd κ} {o : Bool}
    (hi₀ : (β i).tip = x ∧ (β i).lo ≤ a ∧ b ≤ (β i).hi)
    (hj₀ : (β j).tip = x' ∧ (β j).lo ≤ a ∧ b ≤ (β j).hi)
    (hlt : ∀ y ∈ Ico a m, (β i).point y 0 < (β j).point y 0)
    (hgt : ∀ y ∈ Ioc m b, (β j).point y 0 < (β i).point y 0)
    (hmeet : (β i).point m 0 = (β j).point m 0)
    (hdepth : bif o then (β j).point m 2 < (β i).point m 2
      else (β i).point m 2 < (β j).point m 2) :
    IsSlice P ⟨l, .crossing x x' o, r⟩ a b := by
  refine hP.isSlice [] [] hs hl hr (by simp) (by simp) (by simp) (by simp)
    (fun c hc w hw => absurd hw (hQ c hc w)) fun U hU hin hcov _ => ?_
  refine ⟨eq_empty_iff_forall_notMem.2 fun c ⟨hc, w, hw⟩ => hQ c hc w (hU _ hw),
    ![(β i).point, (β j).point], m, hm, ?_, hlt, hgt, hmeet, hdepth⟩
  exact hP.isStrands_pair hi₀ hj₀ hin hcov

end Elementary

/-- A slab with one flat coupon between two rows. -/
theorem isSlice_coupon {L R S T : List ι} {l r s t : List (TangleEnd κ)} {box : Coupon s t}
    {a b w h : ℝ} {c : Space} (hw : 0 < w) (hh : 0 < h) (hac : a < c 1) (hcb : c 1 + h < b)
    (hl : L.map (fun k => (β k).tip) = l) (hr : R.map (fun k => (β k).tip) = r)
    (hS : S.map (fun k => (β k).tip) = s) (hT : T.map (fun k => (β k).tip) = t)
    (hslab : IsSlab β L (S ++ T) R a b)
    (hSspan : ∀ i ∈ S, (β i).lo ≤ a ∧ (β i).hi = c 1)
    (hTspan : ∀ i ∈ T, (β i).lo = c 1 + h ∧ b ≤ (β i).hi)
    (hSsort : S.Pairwise fun i j => ∀ y ∈ Icc a (c 1), (β i).point y 0 < (β j).point y 0)
    (hTsort : T.Pairwise fun i j => ∀ y ∈ Icc (c 1 + h) b, (β i).point y 0 < (β j).point y 0)
    (hSport : ∀ k (hk : k < s.length), (β (S[k]'(by simpa [← hS] using hk))).point (c 1) =
      flatCoupon c w h (CouponLabel.portPoint (⟨s, t, box⟩ : CouponLabel κ Coupon) (.inl ⟨k, hk⟩)))
    (hTport : ∀ k (hk : k < t.length), (β (T[k]'(by simpa [← hT] using hk))).point (c 1 + h) =
      flatCoupon c w h (CouponLabel.portPoint (⟨s, t, box⟩ : CouponLabel κ Coupon) (.inr ⟨k, hk⟩)))
    (hmem : ((fun p : Icc (0 : ℝ × ℝ) 1 => flatCoupon c w h p),
      (⟨s, t, box⟩ : CouponLabel κ Coupon)) ∈ P.coupons)
    (hQ : ∀ d ∈ P.coupons, ∀ p, d.1 p 1 ∈ Icc a b →
      d = ((fun p : Icc (0 : ℝ × ℝ) 1 => flatCoupon c w h p), ⟨s, t, box⟩))
    (hLw : ∀ i ∈ L, ∀ y ∈ Icc (c 1) (c 1 + h), (β i).point y 0 < c 0)
    (hRw : ∀ i ∈ R, ∀ y ∈ Icc (c 1) (c 1 + h), c 0 + w < (β i).point y 0) :
    IsSlice P ⟨l, .coupon box, r⟩ a b := by
  subst hS hT
  have hbox : ∀ p : Icc (0 : ℝ × ℝ) 1, flatCoupon c w h p 1 ∈ Icc (c 1) (c 1 + h) ∧
      flatCoupon c w h p 0 ∈ Icc (c 0) (c 0 + w) := fun p => by
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := p.2
    simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one] at h1 h2 h3 h4
    simp [flatCoupon]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith
  refine hP.isSlice [(c 1, c 1 + h, fun _ => c 0)] [(c 1, c 1 + h, fun _ => c 0 + w)] hslab hl hr
    (by simp [continuousOn_const]) (by simp [continuousOn_const])
    (by simpa using fun i hi y _ _ h₁ h₂ => hLw i hi y ⟨h₁, h₂⟩)
    (by simpa using fun i hi y _ _ h₁ h₂ => hRw i hi y ⟨h₁, h₂⟩)
    (fun d hd p hp => ?_) fun U hU hin hcov hinQ => ?_
  · obtain rfl := hQ d hd p hp
    obtain ⟨h1, h0⟩ := hbox p
    exact ⟨⟨_, List.mem_singleton_self _, h1, h0.1⟩, _, List.mem_singleton_self _, h1, h0.2⟩
  refine ⟨c, w, h, Fin.append (fun k => (β (S.get (k.cast (List.length_map ..)))).point)
    (fun k => (β (T.get (k.cast (List.length_map ..)))).point), hw, hh, hac, hcb, ?_, ?_,
    fun k => ?_, fun k => ?_, fun k k' hk y hy => ?_, fun k k' hk y hy => ?_⟩
  · refine Set.ext fun d => ⟨fun ⟨hd, p, hp⟩ => hQ d hd p (hU _ hp), fun e => ?_⟩
    obtain rfl : d = _ := e
    refine ⟨hmem, ⟨0, left_mem_Icc.2 zero_le_one⟩, hinQ _ hmem _ ?_⟩
    have := (hbox ⟨0, left_mem_Icc.2 zero_le_one⟩).1
    exact ⟨hac.le.trans this.1, this.2.trans hcb.le⟩
  · convert hP.isStrands_restrict (U := U)
      (Fin.append (fun k => S.get (k.cast (List.length_map ..)))
        (fun k => T.get (k.cast (List.length_map ..))))
      (a := Fin.append (fun _ => a) fun _ => c 1 + h) (b := Fin.append (fun _ => c 1) fun _ => b)
      (fun k => ?_) (fun k => ?_) (fun k y hy => ?_) (fun i y hy hU' => ?_) using 1
    · ext k y : 2
      refine Fin.addCases (fun k => ?_) (fun k => ?_) k <;> simp
    · refine Fin.addCases (fun k => ?_) (fun k => ?_) k <;> simp
    · refine Fin.addCases (fun k => ?_) (fun k => ?_) k <;> simp only [Fin.append_left,
        Fin.append_right]
      exacts [⟨(hSspan _ (List.get_mem _ _)).1, (hSspan _ (List.get_mem _ _)).2.ge⟩,
        ⟨(hTspan _ (List.get_mem _ _)).1.le, (hTspan _ (List.get_mem _ _)).2⟩]
    · revert hy
      refine Fin.addCases (fun k => ?_) (fun k => ?_) k <;> simp only [Fin.append_left,
        Fin.append_right] <;> intro hy
      · exact hin _ (List.mem_append_left _ (List.get_mem _ _)) y
          ⟨hy.1, hy.2.trans (by linarith)⟩
          ⟨(hSspan _ (List.get_mem _ _)).1.trans hy.1,
            hy.2.trans (hSspan _ (List.get_mem _ _)).2.ge⟩
      · exact hin _ (List.mem_append_right _ (List.get_mem _ _)) y
          ⟨le_trans (by linarith) hy.1, hy.2⟩
          ⟨(hTspan _ (List.get_mem _ _)).1.le.trans hy.1,
            hy.2.trans (hTspan _ (List.get_mem _ _)).2⟩
    · obtain ⟨hi, hab⟩ := hcov i y hy hU'
      rcases List.mem_append.1 hi with h' | h'
      · obtain ⟨k, rfl⟩ := List.mem_iff_get.1 h'
        exact ⟨Fin.castAdd _ (k.cast (List.length_map ..).symm), by simp, by
          simpa using ⟨hab.1, hy.2.trans (hSspan _ h').2.le⟩⟩
      · obtain ⟨k, rfl⟩ := List.mem_iff_get.1 h'
        exact ⟨Fin.natAdd _ (k.cast (List.length_map ..).symm), by simp, by
          simpa using ⟨(hTspan _ h').1.ge.trans hy.1, hab.2⟩⟩
  · rw [Fin.append_left]
    exact hSport k k.2
  · rw [Fin.append_right]
    exact hTport k k.2
  · simp only [Fin.append_left]
    exact List.pairwise_iff_get.1 hSsort _ _ hk y hy
  · simp only [Fin.append_right]
    exact List.pairwise_iff_get.1 hTsort _ _ hk y hy

end IsBranched

end Canon.Skein

end
