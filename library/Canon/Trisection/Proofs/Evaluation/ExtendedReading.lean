/-
The strands over the bundles in a reading of a plumbed link.
-/
import Canon.Trisection.Proofs.Evaluation.CrossingOrder
import Canon.Trisection.Proofs.Evaluation.ExtendedLink
import Canon.Trisection.Proofs.Evaluation.LinkPassages
import Mathlib.Data.Finset.Sort

/-!
# Readings with the strands over the bundles

A reading of a plumbed link lists the points above on the second axes at the dual handles only.
Those at the dotted handles, listed along the axis, make it a reading with further strands over
the bundles, which has all the points on the arcs.

## Main definitions

* `HandleCalculus.IsExtendedReading`: a reading with the further strands and their places.

## Main results

* `HandleCalculus.IsPlumbedReading.exists_extendedReading`: every reading extends to one.
-/

noncomputable section

open Set Function Filter
open scoped ContDiff Topology

namespace HandleCalculus

/-- A sequence with given members in the strict order of distinct keys. -/
theorem exists_sorted_list {α : Type*} [Fintype α] (p : α → Prop) {key : α → ℝ}
    (hkey : ∀ x y, p x → p y → key x = key y → x = y) :
    ∃ l : List α, (l.Pairwise fun x y => key x < key y) ∧ ∀ x, x ∈ l ↔ p x := by
  classical
  let s : Finset α := Finset.univ.filter p
  let ks : Finset ℝ := s.image key
  have hk : ∀ r ∈ ks.sort (· ≤ ·), ∃ x, p x ∧ key x = r := fun r hr => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ((Finset.mem_sort _).1 hr)
    exact ⟨x, (Finset.mem_filter.1 hx).2, rfl⟩
  refine ⟨(ks.sort (· ≤ ·)).pmap (fun r hr => (hk r hr).choose) fun _ hr => hr, ?_, fun x => ?_⟩
  · refine List.Pairwise.pmap (ks.sortedLT_sort).pairwise _ ?_
    intro r hr r' hr' hlt
    rw [(hk r hr).choose_spec.2, (hk r' hr').choose_spec.2]
    exact hlt
  · rw [List.mem_pmap]
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact (hk r hr).choose_spec.1
    · intro hx
      have hr : key x ∈ ks.sort (· ≤ ·) := (Finset.mem_sort _).2
        (Finset.mem_image_of_mem key (Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩))
      exact ⟨key x, hr, hkey _ _ (hk _ hr).choose_spec.1 hx (hk _ hr).choose_spec.2⟩

variable {p q : ℕ} {P : PlumbingCharts (p + q)} {M : Canon.Link}
  {F : HandleForm p q M.numComponents}

/-- The places of the points below of data in handle form. -/
def HandleForm.belowPlace (place : F.Meet → Fin M.numComponents × ℝ) :
    (Σ i, Fin (F.n i)) ⊕ (Σ i, Fin (F.r i)) → Fin M.numComponents × ℝ :=
  Sum.elim (fun a => place (.inl (.inl a))) fun w => place (.inr w)

/-- The handles of the points below. -/
def HandleForm.belowHandle {g : ℕ} (F : HandleForm p q g) :
    (Σ i, Fin (F.n i)) ⊕ (Σ i, Fin (F.r i)) → Fin (p + q) :=
  Sum.elim (fun a => dualHandle a.1) fun w => dottedHandle w.1

/-- The places of the points above, those at the dotted handles given apart. -/
def HandleForm.abovePlace {X : Type} (place : F.Meet → Fin M.numComponents × ℝ)
    (placeX : X → Fin M.numComponents × ℝ) : (Σ i, Fin (F.m i)) ⊕ X → Fin M.numComponents × ℝ :=
  Sum.elim (fun b => place (.inl (.inr b))) placeX

/-- The handles of the points above. -/
def HandleForm.aboveHandle {g : ℕ} (F : HandleForm p q g) (num : Fin q → ℕ) :
    (Σ i, Fin (F.m i)) ⊕ (Σ i, Fin (num i)) → Fin (p + q) :=
  Sum.elim (fun b => dualHandle b.1) fun x => dottedHandle x.1

/-- The further strands `E` with their places extend the reading of a plumbed link to all its
points on the arcs. -/
structure IsExtendedReading (P : PlumbingCharts (p + q)) (M : Canon.Link)
    (F : HandleForm p q M.numComponents) (place : F.Meet → Fin M.numComponents × ℝ)
    (E : F.ExtraStrands) (placeX : (Σ i, Fin (E.num i)) → Fin M.numComponents × ℝ) : Prop where
  isArcPoints : IsArcPoints P M (F.belowPlace place) F.belowHandle
    (F.abovePlace place placeX) (F.aboveHandle E.num)
  extra_lt : ∀ i, StrictMono fun l => (P.coord (dottedHandle i)
    (M.curve (placeX ⟨i, l⟩).1 (placeX ⟨i, l⟩).2)).2
  sign_eq_one : ∀ x, E.sign x = 1 ↔
    (deriv (fun t => P.coord (dottedHandle x.1) (M.curve (placeX x).1 t)) (placeX x).2).1 < 0
  meets_sorted : ∀ j, (E.meets j).Pairwise fun x y =>
    (Sum.elim place placeX x).2 < (Sum.elim place placeX y).2
  mem_meets : ∀ j x, x ∈ E.meets j ↔ (Sum.elim place placeX x).1 = j

/-- A transversal link passes finitely often in a period through an arc above. -/
theorem IsPlumbed.finite_betaArc (hM : IsPlumbed P M) {i : Fin (p + q)}
    (htr : ∀ j t, M.curve j t ∈ P.betaArc i →
      (deriv (fun s => P.coord i (M.curve j s)) t).1 ≠ 0) :
    {w : Fin M.numComponents × ℝ | w.2 ∈ Ico (0 : ℝ) 1 ∧ M.curve w.1 w.2 ∈ P.betaArc i}.Finite := by
  classical
  suffices hj : ∀ j, {t ∈ Ico (0 : ℝ) 1 | M.curve j t ∈ P.betaArc i}.Finite by
    refine (Set.finite_iUnion fun j => (hj j).image (Prod.mk j)).subset fun w hw => ?_
    exact mem_iUnion.2 ⟨w.1, w.2, hw, rfl⟩
  intro j
  by_contra hinf
  obtain ⟨x, -, hx⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf isCompact_Icc
    fun t ht => Ico_subset_Icc_self ht.1
  have hiso : ∀ᶠ t in 𝓝[≠] x, M.curve j t ∉ P.betaArc i := by
    have hc : Continuous fun t => (M.shadow j t, M.curve j t 2) :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp (M.smooth j).continuous).prodMk
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp
          (M.smooth j).continuous)).prodMk
        ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp (M.smooth j).continuous)
    by_cases h1 : M.curve j x ∈ P.over i 1
    swap
    · exact eventually_nhdsWithin_of_eventually_nhds ((hc.fst.continuousAt.eventually
        ((P.isCompact_image i 1).isClosed.isOpen_compl.mem_nhds h1)).mono fun t ht h' => ht h'.1)
    have h2 : M.curve j x ∈ P.over i 2 := image_mono (prod_mono
      (Icc_subset_Icc (by norm_num) one_le_two) (Icc_subset_Icc (by norm_num) one_le_two)) h1
    rcases (hM.level_ne i j x h2).lt_or_gt with hl | hl
    · exact eventually_nhdsWithin_of_eventually_nhds ((hc.snd.continuousAt.eventually
        (eventually_lt_nhds hl)).mono fun t ht h' => absurd h'.2.2 (not_lt.2 ht.le))
    have hd := (IsPlumbed.contDiffAt_coord h2).differentiableAt (by simp)
    by_cases h0 : (P.coord i (M.curve j x)).1 = 0
    · have hd1 : HasDerivAt (fun t => (P.coord i (M.curve j t)).1)
          (deriv (fun t => P.coord i (M.curve j t)) x).1 x := by
        simpa using hd.hasDerivAt.hasFDerivAt.fst.hasDerivAt
      exact (hd1.eventually_ne (c := 0) (htr j x ⟨h1, h0, hl⟩)).mono fun t ht h' => ht h'.2.1
    · exact eventually_nhdsWithin_of_eventually_nhds
        ((hd.continuousAt.fst.eventually_ne h0).mono fun t ht h' => ht h'.2.1)
  obtain ⟨t, ht, ht'⟩ := (accPt_iff_frequently_nhdsNE.1 hx).and_eventually hiso |>.exists
  exact ht' ht.2

namespace IsPlumbedReading

variable {place : F.Meet → Fin M.numComponents × ℝ} (h : IsPlumbedReading P M F place)
include h

/-- Every reading extends to one with all the points on the arcs. -/
theorem exists_extendedReading :
    ∃ (E : F.ExtraStrands) (placeX : (Σ i, Fin (E.num i)) → Fin M.numComponents × ℝ),
      IsExtendedReading P M F place E placeX := by
  classical
  have hfin : ∀ i : Fin q, {w : Fin M.numComponents × ℝ | w.2 ∈ Ico (0 : ℝ) 1 ∧
      M.curve w.1 w.2 ∈ P.betaArc (dottedHandle i)}.Finite := fun i =>
    h.isPlumbed.finite_betaArc fun j t => h.transverse_beta j t _
  let val : Fin M.numComponents × ℝ → Fin q → ℝ := fun w i =>
    (P.coord (dottedHandle i) (M.curve w.1 w.2)).2
  have hval : ∀ i, ∀ w ∈ (hfin i).toFinset, ∀ w' ∈ (hfin i).toFinset,
      val w i = val w' i → w = w' := by
    intro i w hw w' hw' e
    obtain ⟨hw1, hw2⟩ := (hfin i).mem_toFinset.1 hw
    obtain ⟨hw1', hw2'⟩ := (hfin i).mem_toFinset.1 hw'
    have hsub : ∀ {x : EuclideanSpace ℝ (Fin 3)}, x ∈ P.betaArc (dottedHandle i) →
        x ∈ P.over (dottedHandle i) 2 := fun {x} hx => image_mono (prod_mono
      (Icc_subset_Icc (by norm_num) one_le_two) (Icc_subset_Icc (by norm_num) one_le_two)) hx.1
    have hsh : M.shadow w.1 w.2 = M.shadow w'.1 w'.2 :=
      (P.coord_mem (by norm_num) (hsub hw2)).2.symm.trans ((congrArg _
        (Prod.ext (hw2.2.1.trans hw2'.2.1.symm) e)).trans
          (P.coord_mem (by norm_num) (hsub hw2')).2)
    by_cases hs : w.1 = w'.1 ∧ ∃ z : ℤ, w'.2 = w.2 + z
    · obtain ⟨hj, z, hz⟩ := hs
      have hzl : ((-1 : ℤ) : ℝ) < z ∧ (z : ℝ) < ((1 : ℤ) : ℝ) := by
        push_cast
        constructor <;> linarith [hw1.1, hw1.2, hw1'.1, hw1'.2]
      rw [Int.cast_lt, Int.cast_lt] at hzl
      obtain rfl : z = 0 := by omega
      exact Prod.ext hj (by simpa using hz.symm)
    · obtain ⟨i₁, hi₁, hiff⟩ := h.isPlumbed.double _ _ _ _ hsh hs
      have : i₁ = dottedHandle i := by
        by_contra hc
        exact disjoint_left.1 (P.disjoint hc) (image_mono (prod_mono
          (Icc_subset_Icc (by norm_num) one_le_two) (Icc_subset_Icc (by norm_num) one_le_two)) hi₁)
          (hsub hw2)
      subst this
      exact absurd (hiff.2 hw2'.2.2) hw2.2.2.asymm
  have hlist : ∀ i, ∃ l : List {w // w ∈ (hfin i).toFinset},
      (l.Pairwise fun (x y : {w // w ∈ (hfin i).toFinset}) => val x.1 i < val y.1 i) ∧
        ∀ x, x ∈ l ↔ True := fun i =>
    exists_sorted_list _ fun x y _ _ e => Subtype.ext (hval i _ x.2 _ y.2 e)
  choose l hl hlmem using hlist
  let num : Fin q → ℕ := fun i => (l i).length
  let placeX : (Σ i, Fin (num i)) → Fin M.numComponents × ℝ := fun x => ((l x.1).get x.2).1
  have hX : ∀ x, (placeX x).2 ∈ Ico (0 : ℝ) 1 ∧
      M.curve (placeX x).1 (placeX x).2 ∈ P.betaArc (dottedHandle x.1) := fun x =>
    (hfin x.1).mem_toFinset.1 ((l x.1).get x.2).2
  have hXmono : ∀ i, StrictMono fun k => val (placeX ⟨i, k⟩) i := fun i a b hab =>
    List.pairwise_iff_get.1 (hl i) a b hab
  have hall : ∀ x, (Sum.elim place placeX x).2 ∈ Ico (0 : ℝ) 1 := by
    rintro (x | x)
    exacts [h.place_mem x, (hX x).1]
  have hhandle : ∀ {i i' : Fin (p + q)} {x : EuclideanSpace ℝ (Fin 3)}, x ∈ P.over i 1 →
      x ∈ P.over i' 1 → i = i' := fun {i i' x} h1 h1' => by
    by_contra hc
    exact disjoint_left.1 (P.disjoint hc) (image_mono (prod_mono
      (Icc_subset_Icc (by norm_num) one_le_two) (Icc_subset_Icc (by norm_num) one_le_two)) h1)
      (image_mono (prod_mono
      (Icc_subset_Icc (by norm_num) one_le_two) (Icc_subset_Icc (by norm_num) one_le_two)) h1')
  have hne : ∀ (x : F.Meet) (y : Σ i, Fin (num i)), place x ≠ placeX y := by
    intro x y e
    have hy := (hX y).2
    rw [← e] at hy
    rcases x with (a | b) | w
    · have ha := h.mem_alpha a
      have hh : dualHandle (q := q) a.1 = dottedHandle y.1 := hhandle ha.1 hy.1
      rw [hh] at ha
      exact ha.2.2.asymm hy.2.2
    · have hh := congrArg Fin.val (hhandle (h.mem_beta b).1 hy.1)
      simp at hh
      omega
    · have ha := h.mem_dotted w
      have hh : dottedHandle (p := p) w.1 = dottedHandle y.1 := hhandle ha.1 hy.1
      rw [hh] at ha
      exact ha.2.2.asymm hy.2.2
  have hinjX : Injective placeX := by
    rintro ⟨i, a⟩ ⟨i', b⟩ e
    have hi : i = i' := Fin.natAdd_injective q p
      (hhandle (hX ⟨i, a⟩).2.1 (e ▸ (hX ⟨i', b⟩).2.1))
    subst hi
    exact congrArg (Sigma.mk i) ((hXmono i).injective (congrArg (fun w => val w i) e))
  have hinj : Injective (Sum.elim place placeX) := h.injective.sumElim hinjX hne
  let key := fun x => (Sum.elim place placeX x).2
  have hmeets : ∀ j, ∃ L : List (F.Meet ⊕ Σ i, Fin (num i)),
      (L.Pairwise fun x y => key x < key y) ∧
        ∀ x, x ∈ L ↔ (Sum.elim place placeX x).1 = j := fun j =>
    exists_sorted_list _ fun x y hx hy e => hinj (Prod.ext (hx.trans hy.symm) e)
  choose meets hsorted hmem using hmeets
  let E : F.ExtraStrands :=
    { num := num
      sign := fun x => if (deriv (fun t => P.coord (dottedHandle x.1) (M.curve (placeX x).1 t))
        (placeX x).2).1 < 0 then 1 else -1
      meets := meets
      filterMap_meets := fun j => eq_of_pairwise_lt (fun x => (place x).2)
        ((hsorted j).filterMap _ fun x y hxy x' hx' y' hy' => by
          cases x <;> cases y <;> simp at hx' hy'
          subst hx' hy'
          exact hxy)
        (h.meets_sorted j) fun x => by
          rw [List.mem_filterMap, h.mem_meets]
          constructor
          · rintro ⟨(y | y), hy, hxy⟩
            · simp at hxy
              subst hxy
              exact (hmem j _).1 hy
            · simp at hxy
          · exact fun hx => ⟨.inl x, (hmem j _).2 hx, rfl⟩ }
  refine ⟨E, placeX, ⟨h.isPlumbed, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hXmono, fun x => ?_, hsorted,
    hmem⟩
  · rintro (a | w)
    exacts [h.mem_alpha a, h.mem_dotted w]
  · rintro (b | x)
    exacts [h.mem_beta b, (hX x).2]
  · intro j t i hi
    have hfr : M.curve j (Int.fract t) = M.curve j t := by
      rw [Int.fract]; simpa using (M.periodic j).sub_int_mul_eq (n := ⌊t⌋) (x := t)
    obtain ⟨x, hx⟩ := (h.exists_iff j (Int.fract t)
      ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩).2 (.inl ⟨i, hfr.symm ▸ hi⟩)
    rcases x with (a | b) | w
    · exact ⟨.inl a, congrArg Prod.fst hx, ⌊t⌋, by
        rw [show (F.belowPlace place (.inl a)).2 = _ from congrArg Prod.snd hx,
          Int.fract_add_floor]⟩
    · have hb := h.mem_beta b
      rw [hx, hfr] at hb
      have := hhandle hb.1 hi.1
      rw [this] at hb
      exact absurd hi.2.2 hb.2.2.asymm
    · exact ⟨.inr w, congrArg Prod.fst hx, ⌊t⌋, by
        rw [show (F.belowPlace place (.inr w)).2 = _ from congrArg Prod.snd hx,
          Int.fract_add_floor]⟩
  · intro j t i hi
    have hfr : M.curve j (Int.fract t) = M.curve j t := by
      rw [Int.fract]; simpa using (M.periodic j).sub_int_mul_eq (n := ⌊t⌋) (x := t)
    induction i using Fin.addCases with
    | left i =>
      obtain ⟨x, hx⟩ := (h.exists_iff j (Int.fract t)
        ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩).2 (.inr ⟨i, hfr.symm ▸ hi⟩)
      rcases x with (a | b) | w
      · have ha := h.mem_alpha a
        rw [hx, hfr] at ha
        rw [hhandle ha.1 hi.1] at ha
        exact absurd hi.2.2 ha.2.2.asymm
      · exact ⟨.inl b, congrArg Prod.fst hx, ⌊t⌋, by
          rw [show (F.abovePlace place placeX (.inl b)).2 = _ from congrArg Prod.snd hx,
            Int.fract_add_floor]⟩
      · have ha := h.mem_dotted w
        rw [hx, hfr] at ha
        rw [hhandle ha.1 hi.1] at ha
        exact absurd hi.2.2 ha.2.2.asymm
    | right i =>
      have hw : (j, Int.fract t) ∈ (hfin i).toFinset := (hfin i).mem_toFinset.2
        ⟨⟨Int.fract_nonneg t, Int.fract_lt_one t⟩, hfr.symm ▸ hi⟩
      obtain ⟨k, hk⟩ := List.mem_iff_get.1 ((hlmem i ⟨_, hw⟩).2 trivial)
      have hk' : placeX ⟨i, k⟩ = (j, Int.fract t) := congrArg Subtype.val hk
      exact ⟨.inr ⟨i, k⟩, congrArg Prod.fst hk', ⌊t⌋, by
        rw [show (F.abovePlace place placeX (.inr ⟨i, k⟩)).2 = _ from congrArg Prod.snd hk',
          Int.fract_add_floor]⟩
  · rintro ((a | w) | (b | x))
    exacts [h.place_mem _, h.place_mem _, h.place_mem _, (hX x).1]
  · intro x y e
    rcases x with (a | w) | (b | x) <;> rcases y with (a' | w') | (b' | x') <;>
      simp only [Sum.elim_inl, Sum.elim_inr, HandleForm.belowPlace, HandleForm.abovePlace] at e <;>
      first
      | (have := h.injective e; injections <;> subst_vars <;> rfl)
      | (have := hinjX e; subst_vars; rfl)
      | exact (hne _ _ e).elim
      | exact (hne _ _ e.symm).elim
  · rintro (a | w)
    exacts [h.transverse_alpha _ _ _ (h.mem_alpha a), h.transverse_alpha _ _ _ (h.mem_dotted w)]
  · rintro (b | x)
    exacts [h.transverse_beta _ _ _ (h.mem_beta b), h.transverse_beta _ _ _ (hX x).2]
  · show (if _ then (1 : ℤˣ) else -1) = 1 ↔ _
    split_ifs with hc
    · exact iff_of_true rfl hc
    · exact iff_of_false (by decide) hc

end IsPlumbedReading

end HandleCalculus
