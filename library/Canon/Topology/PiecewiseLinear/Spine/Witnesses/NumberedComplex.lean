/-
Complexes whose simplices are written as binary numbers.
-/
import Canon.Lemmas.HandleCalculus.Collapse.Calculus
import Canon.Lemmas.SimplicialComplex.ExchangeTest
import Canon.Lemmas.Topology.SpineModels.ToggleCollapse
import Canon.Topology.PiecewiseLinear.Spine

/-!
# Complexes written as lists of numbers

A set of labels below `N` is written as the number whose binary digits one stand at these labels,
and a complex as the list of its largest simplices.  Then a computer can check that the complex is a
manifold with boundary, that some labels lie off its boundary, that it is connected, and that it
collapses onto another one.

## Main results

* `SpineModels.isCombinatorialManifoldWithBoundary_numbered`
* `SpineModels.reflTransGen_collapse_numbered`
* `SpineModels.notMem_boundary_numbered`
* `SpineModels.isConnected_numbered`

This file contains lemmas and auxiliary definitions.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex PreAbstractSimplicialComplex

namespace SpineModels

variable {N : ℕ} {L : List ℕ}

/-- The complex of the nonempty sets of labels below `N` that are digits of one of the numbers. -/
def numbered (N : ℕ) (L : List ℕ) : PreAbstractSimplicialComplex (Fin N) where
  faces := {s | s.Nonempty ∧ ∃ t ∈ L, ∀ i ∈ s, t.testBit i}
  isRelLowerSet_faces := fun _ hs => ⟨hs.1, fun _ hts ht =>
    ⟨ht, hs.2.imp fun _ h => ⟨h.1, fun i hi => h.2 i (hts hi)⟩⟩⟩

/-! ### Manifolds -/

/-- **Manifolds recognised by exchanges**, for complexes written as numbers. -/
theorem isCombinatorialManifoldWithBoundary_numbered {n : ℕ} (hL : ∀ t ∈ L, t < 2 ^ N)
    (h : ∀ v < N, linkAt v L = [] ∨ isStandard n (reduce (linkAt v L))) :
    (realise (numbered N L)).IsCombinatorialManifoldWithBoundary (n + 1) := by
  let φ : ℕ → Fin N → ℝ := fun m => if hm : m < N then corner ⟨m, hm⟩ else 0
  have hφ : ∀ i : Fin N, φ i = corner i := fun i => by simp [φ]
  have himg : ∀ a : Finset (Fin N), (a.image Fin.val).image φ = a.image corner := fun a => by
    rw [Finset.image_image]
    exact Finset.image_congr fun i _ => hφ i
  have hlt : ∀ t ∈ L, ∀ x ∈ places t, x < N := fun t ht x hx => by
    by_contra hn
    rw [mem_places, Nat.testBit_lt_two_pow ((hL t ht).trans_le
      (Nat.pow_le_pow_right two_pos (not_lt.1 hn)))] at hx
    exact absurd hx (by decide)
  refine isCombinatorialManifoldWithBoundary_of_reduce (φ := φ) (fun x hx y hy hxy => ?_) hlt
    (Set.ext fun s => ⟨fun hs => ?_, ?_⟩) h
  · have : corner (⟨x, hx⟩ : Fin N) = corner ⟨y, hy⟩ :=
      (hφ ⟨x, hx⟩).symm.trans (hxy.trans (hφ ⟨y, hy⟩))
    exact congrArg Fin.val (corner_injective this)
  · obtain ⟨a, ⟨hne, t, ht, hat⟩, rfl⟩ := mem_faces_realise_iff.1 hs
    exact ⟨_, ⟨hne.image _, t, ht, Finset.image_subset_iff.2 fun i hi => mem_places.2 (hat i hi)⟩,
      himg a⟩
  · rintro ⟨u, ⟨hne, t, ht, hu⟩, rfl⟩
    obtain ⟨a, rfl⟩ : ∃ a : Finset (Fin N), a.image Fin.val = u := by
      refine ⟨Finset.univ.filter fun i => (i : ℕ) ∈ u, Finset.ext fun x => ?_⟩
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨i, hi, h⟩ => h ▸ hi, fun hx => ⟨⟨x, hlt t ht x (hu hx)⟩, hx, rfl⟩⟩
    show (a.image Fin.val).image φ ∈ (realise (numbered N L)).faces
    rw [himg, image_corner_mem_faces_iff]
    exact ⟨Finset.image_nonempty.1 hne, t, ht, fun i hi =>
      mem_places.1 (hu (Finset.mem_image_of_mem _ hi))⟩

/-! ### Collapses -/

/-- The open star of the simplex `A` is taken out when all members of the list above `A` have a
further label in common. -/
def collapseAt (L : List ℕ) (A : ℕ) : List ℕ :=
  let S := L.filter (isBelow A)
  let R := L.filter (!isBelow A ·)
  let l := labels A 4
  bif !Nat.beq A 0 && !Nat.beq (S.foldr (· &&& ·) (join S)) A &&
      Nat.beq (join (l.map (2 ^ ·))) A then
    (S.flatMap fun t => (l.map (2 ^ · ^^^ t)).filter fun u => !R.any (isBelow u ·)) ++ R
  else L

/-- Each member of either list lies below a member of the other. -/
def isSame (L L' : List ℕ) : Bool :=
  L.all (fun t => L'.any (isBelow t)) && L'.all fun t => L.any (isBelow t)

/-- A label common to all members of a list. -/
theorem exists_common {S : List ℕ} {A : ℕ} (hS : ∀ t ∈ S, isBelow A t) (hne : S ≠ [])
    (h : S.foldr (· &&& ·) (join S) ≠ A) : ∃ b, ¬A.testBit b ∧ ∀ t ∈ S, t.testBit b := by
  have key : ∀ (S : List ℕ) (m b : ℕ), (S.foldr (· &&& ·) m).testBit b =
      (m.testBit b && S.all (·.testBit b)) := by
    intro S m b
    induction S with
    | nil => simp
    | cons t S ih =>
      rw [List.foldr_cons, Nat.testBit_land, ih, List.all_cons]
      cases t.testBit b <;> cases m.testBit b <;> simp
  have hA : ∀ b, A.testBit b → (S.foldr (· &&& ·) (join S)).testBit b := fun b hb => by
    obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil S hne
    have hbt : ∀ t ∈ S, t.testBit b := fun t ht =>
      mem_places.1 (isBelow_iff.1 (hS t ht) (mem_places.2 hb))
    rw [key, Bool.and_eq_true, List.all_eq_true]
    exact ⟨mem_places.1 (mem_places_join.2 ⟨t, ht, mem_places.2 (hbt t ht)⟩), hbt⟩
  by_contra! hn
  refine h (Nat.eq_of_testBit_eq fun b => Bool.eq_iff_iff.2 ⟨fun hb => ?_, hA b⟩)
  by_contra hAb
  obtain ⟨t, ht, htb⟩ := hn b hAb
  rw [key, Bool.and_eq_true, List.all_eq_true] at hb
  exact htb (hb.2 t ht)

/-- A number without one of its digits. -/
theorem testBit_two_pow_xor {t a : ℕ} (ha : t.testBit a) (x : ℕ) :
    (2 ^ a ^^^ t).testBit x ↔ t.testBit x ∧ x ≠ a := by
  have := places_two_pow_xor (mem_places.2 ha)
  rw [← mem_places, this, Finset.mem_erase, mem_places, and_comm]

/-- The digits of a small number are small. -/
theorem lt_of_testBit {t a : ℕ} (ht : t < 2 ^ N) (ha : t.testBit a) : a < N := by
  by_contra hn
  rw [Nat.testBit_lt_two_pow (ht.trans_le (Nat.pow_le_pow_right two_pos (not_lt.1 hn)))] at ha
  exact absurd ha (by decide)

/-- A step does nothing or takes out the simplices above `A`, whose open star is a cone. -/
theorem collapseAt_spec (L : List ℕ) (A : ℕ) : collapseAt L A = L ∨
    (∃ a, A.testBit a) ∧ (∃ b, ¬A.testBit b ∧ ∀ t ∈ L, places A ⊆ places t → t.testBit b) ∧
      (∀ u ∈ collapseAt L A, ∃ t ∈ L, places u ⊆ places t ∧ ∃ a, A.testBit a ∧ ¬u.testBit a) ∧
      ∀ t ∈ L, ∀ a, A.testBit a → ∃ u ∈ collapseAt L A, (places t).erase a ⊆ places u := by
  unfold collapseAt
  extract_lets S R l
  cases hc : (!Nat.beq A 0 && !Nat.beq (S.foldr (· &&& ·) (join S)) A &&
    Nat.beq (join (l.map (2 ^ ·))) A)
  · exact .inl rfl
  simp only [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, Nat.beq_eq] at hc
  obtain ⟨⟨hA₀, hS⟩, hl⟩ := hc
  have hmemS : ∀ t, t ∈ S ↔ t ∈ L ∧ places A ⊆ places t := fun t => by
    rw [List.mem_filter, isBelow_iff]
  have hmemR : ∀ t, t ∈ R ↔ t ∈ L ∧ ¬places A ⊆ places t := fun t => by
    rw [List.mem_filter, Bool.not_eq_true', ← Bool.not_eq_true, isBelow_iff]
  have hmeml : ∀ a, a ∈ l ↔ A.testBit a := fun a => by
    rw [← mem_places, ← hl, places_join_two_pow, List.mem_toFinset]
  have hAt : ∀ {t a}, t ∈ S → a ∈ l → t.testBit a := fun ht ha =>
    mem_places.1 (((hmemS _).1 ht).2 (mem_places.2 ((hmeml _).1 ha)))
  obtain ⟨a₀, ha₀⟩ : ∃ a, A.testBit a := by
    by_contra! h
    exact hA₀ (Nat.zero_of_testBit_eq_false fun a => by simpa using h a)
  rcases eq_or_ne S [] with hS₀ | hS₀
  · refine .inl ?_
    rw [hS₀, List.flatMap_nil, List.nil_append]
    refine List.filter_eq_self.2 fun t ht => ?_
    rw [Bool.not_eq_true', ← Bool.not_eq_true, isBelow_iff]
    exact fun h => List.not_mem_nil (hS₀ ▸ (hmemS t).2 ⟨ht, h⟩)
  obtain ⟨b, hbA, hb⟩ := exists_common (fun t ht => (List.mem_filter.1 ht).2) hS₀ hS
  refine .inr ⟨⟨a₀, ha₀⟩, ⟨b, hbA, fun t ht h => hb t ((hmemS t).2 ⟨ht, h⟩)⟩, fun u hu => ?_,
    fun t ht a ha => ?_⟩
  · rcases List.mem_append.1 hu with hu | hu
    · obtain ⟨t, ht, hu⟩ := List.mem_flatMap.1 hu
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (List.mem_filter.1 hu).1
      have h := testBit_two_pow_xor (hAt ht ha)
      exact ⟨t, ((hmemS t).1 ht).1, fun x hx => mem_places.2 ((h x).1 (mem_places.1 hx)).1, a,
        (hmeml a).1 ha, fun e => ((h a).1 e).2 rfl⟩
    · obtain ⟨hu, hA⟩ := (hmemR u).1 hu
      obtain ⟨a, ha, hau⟩ := Finset.not_subset.1 hA
      exact ⟨u, hu, subset_rfl, a, mem_places.1 ha, fun e => hau (mem_places.2 e)⟩
  · by_cases hAt' : places A ⊆ places t
    · have htS := (hmemS t).2 ⟨ht, hAt'⟩
      have hal := (hmeml a).2 ha
      have he := places_two_pow_xor (mem_places.2 (hAt htS hal))
      cases hR : R.any (isBelow (2 ^ a ^^^ t) ·)
      · exact ⟨_, List.mem_append_left _ (List.mem_flatMap.2 ⟨t, htS, List.mem_filter.2
          ⟨List.mem_map.2 ⟨a, hal, rfl⟩, by rw [hR]; rfl⟩⟩), he.symm.subset⟩
      · obtain ⟨r, hr, h⟩ := List.any_eq_true.1 hR
        exact ⟨r, List.mem_append_right _ hr, he ▸ isBelow_iff.1 h⟩
    · exact ⟨t, List.mem_append_right _ ((hmemR t).2 ⟨ht, hAt'⟩), Finset.erase_subset _ _⟩

/-- **A step is a collapse.** -/
theorem collapse_collapseAt (hL : ∀ t ∈ L, t < 2 ^ N) (A : ℕ) :
    (∀ t ∈ collapseAt L A, t < 2 ^ N) ∧ Relation.ReflTransGen IsElementaryCollapse
      (realise (numbered N L)) (realise (numbered N (collapseAt L A))) := by
  rcases collapseAt_spec L A with h | ⟨⟨a₀, ha₀⟩, ⟨b, hbA, hb⟩, h₁, h₂⟩
  · rw [h]
    exact ⟨hL, .refl⟩
  refine ⟨fun u hu => ?_, ?_⟩
  · obtain ⟨t, ht, hut, -⟩ := h₁ u hu
    exact Nat.lt_pow_two_of_testBit u fun i hi => by
      by_contra h
      rw [Bool.not_eq_false] at h
      exact absurd (lt_of_testBit (hL t ht) (mem_places.1 (hut (mem_places.2 h)))) (not_lt.2 hi)
  -- the simplices that are left miss a label of `A`
  have hQ : ∀ s : Finset (Fin N), s ∈ (numbered N (collapseAt L A)).faces ↔
      s ∈ (numbered N L).faces ∧ ∃ a, A.testBit a ∧ ∀ i ∈ s, (i : ℕ) ≠ a := by
    refine fun s => ⟨?_, ?_⟩
    · rintro ⟨hne, u, hu, hsu⟩
      obtain ⟨t, ht, hut, a, ha, hau⟩ := h₁ u hu
      exact ⟨⟨hne, t, ht, fun i hi => mem_places.1 (hut (mem_places.2 (hsu i hi)))⟩, a, ha,
        fun i hi e => hau (e ▸ hsu i hi)⟩
    · rintro ⟨⟨hne, t, ht, hst⟩, a, ha, has⟩
      obtain ⟨u, hu, htu⟩ := h₂ t ht a ha
      exact ⟨hne, u, hu, fun i hi => mem_places.1
        (htu (Finset.mem_erase.2 ⟨has i hi, mem_places.2 (hst i hi)⟩))⟩
  have hall : ∀ s ∈ (numbered N L).faces, s ∉ (numbered N (collapseAt L A)).faces →
      (∀ a, A.testBit a → ∃ i ∈ s, (i : ℕ) = a) ∧
        ∃ t ∈ L, (∀ i ∈ s, t.testBit i) ∧ t.testBit b := by
    intro s hs hs'
    have h : ∀ a, A.testBit a → ∃ i ∈ s, (i : ℕ) = a := fun a ha => by
      by_contra! hn
      exact hs' ((hQ s).2 ⟨hs, a, ha, hn⟩)
    obtain ⟨-, t, ht, hst⟩ := hs
    refine ⟨h, t, ht, hst, hb t ht fun a ha => ?_⟩
    obtain ⟨i, hi, rfl⟩ := h a (mem_places.1 ha)
    exact mem_places.2 (hst i hi)
  by_cases hbN : b < N
  swap
  · have : numbered N (collapseAt L A) = numbered N L :=
      PreAbstractSimplicialComplex.ext (Set.ext fun s => ⟨fun h => ((hQ s).1 h).1, fun hs => by
        by_contra hs'
        obtain ⟨-, t, ht, -, hbt⟩ := hall s hs hs'
        exact hbN (lt_of_testBit (hL t ht) hbt)⟩)
    rw [this]
  refine reflTransGen_collapse_realise (fun s hs => ((hQ s).1 hs).1) (fun _ => ⟨b, hbN⟩)
    (fun _ => 0) (fun s hs hs' => ⟨?_, rfl, rfl⟩) (fun s hs hs' hbs => ?_)
    fun _ _ _ _ _ _ _ => ⟨le_rfl, fun _ => rfl⟩
  · obtain ⟨-, t, ht, hst, hbt⟩ := hall s hs hs'
    refine ⟨Finset.insert_nonempty _ _, t, ht, fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    exacts [hbt, hst i hi]
  · have hstill : ∀ a, A.testBit a → ∃ i ∈ s.erase ⟨b, hbN⟩, (i : ℕ) = a := fun a ha => by
      obtain ⟨i, hi, rfl⟩ := (hall s hs hs').1 a ha
      refine ⟨i, Finset.mem_erase.2 ⟨?_, hi⟩, rfl⟩
      rintro rfl
      exact hbA ha
    refine ⟨((numbered N L).isRelLowerSet_faces hs).2 (Finset.erase_subset _ _)
      ((hstill a₀ ha₀).imp fun _ h => h.1), fun h => ?_, rfl, rfl⟩
    obtain ⟨-, c, hc, hcs⟩ := (hQ _).1 h
    obtain ⟨i, hi, hic⟩ := hstill c hc
    exact hcs i hi hic

/-- Lists whose members lie below each other have one complex. -/
theorem numbered_congr {L' : List ℕ} (h : isSame L L') : numbered N L = numbered N L' := by
  have key : ∀ {L L' : List ℕ}, L.all (fun t => L'.any (isBelow t)) →
      (numbered N L).faces ⊆ (numbered N L').faces := by
    rintro L L' h s ⟨hne, t, ht, hst⟩
    obtain ⟨u, hu, htu⟩ := List.any_eq_true.1 (List.all_eq_true.1 h t ht)
    exact ⟨hne, u, hu, fun i hi => mem_places.1 (isBelow_iff.1 htu (mem_places.2 (hst i hi)))⟩
  rw [isSame, Bool.and_eq_true] at h
  exact PreAbstractSimplicialComplex.ext ((key h.1).antisymm (key h.2))

/-- **Collapses by given steps.** -/
theorem reflTransGen_collapse_numbered {L' : List ℕ} (l : List ℕ) (hL : ∀ t ∈ L, t < 2 ^ N)
    (h : isSame (l.foldl collapseAt L) L') : Relation.ReflTransGen IsElementaryCollapse
      (realise (numbered N L)) (realise (numbered N L')) := by
  rw [← numbered_congr h]
  clear h
  induction l generalizing L with
  | nil => exact .refl
  | cons A l ih =>
    obtain ⟨h₁, h₂⟩ := collapse_collapseAt hL A
    exact h₂.trans (ih h₁)

/-! ### Labels off the boundary -/

/-- The members are tetrahedra, and each triangle of one of them with a label in `I` lies in another
one. -/
def isInner (I : ℕ) (L : List ℕ) : Bool :=
  L.all fun t => let l := labels t 5
    decide l.Nodup && Nat.beq l.length 4 && Nat.beq (join (l.map (2 ^ ·))) t && l.all fun x =>
      Nat.beq (Nat.land (2 ^ x ^^^ t) I) 0 || L.any fun u => !Nat.beq t u && isBelow (2 ^ x ^^^ t) u

/-- The labels in a number as labels below `N`. -/
theorem exists_image_val {t : ℕ} (ht : t < 2 ^ N) :
    ∃ w : Finset (Fin N), w.image Fin.val = places t := by
  refine ⟨Finset.univ.filter fun i => t.testBit i, Finset.ext fun x => ?_⟩
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, mem_places]
  refine ⟨fun ⟨i, hi, h⟩ => h ▸ hi, fun hx => ⟨⟨x, ?_⟩, hx, rfl⟩⟩
  by_contra hn
  rw [Nat.testBit_lt_two_pow (ht.trans_le (Nat.pow_le_pow_right two_pos (not_lt.1 hn)))] at hx
  exact absurd hx (by decide)

/-- The members of such a list have four labels. -/
theorem card_places_of_isInner {I : ℕ} (h : isInner I L) {t : ℕ} (ht : t ∈ L) :
    places t = (labels t 5).toFinset ∧ (places t).card = 4 := by
  simp only [isInner, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq] at h
  obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, -⟩ := h t ht
  have : places t = (labels t 5).toFinset := by
    conv_lhs => rw [← h₃]
    exact places_join_two_pow _
  exact ⟨this, by rw [this, List.toFinset_card_of_nodup h₁, h₂]⟩

/-- A set of four labels in a member of the list is all of it. -/
theorem image_val_eq_places {I : ℕ} (h : isInner I L) {t : ℕ} (ht : t ∈ L) {w : Finset (Fin N)}
    (hwt : ∀ i ∈ w, t.testBit i) (hw : w.card = 4) : w.image Fin.val = places t :=
  Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 fun i hi => mem_places.2 (hwt i hi))
    (by rw [(card_places_of_isInner h ht).2,
      Finset.card_image_of_injective _ Fin.val_injective, hw])

/-- **Inner labels are off the boundary.** -/
theorem notMem_boundary_numbered {I : ℕ} {x : Fin N → ℝ} {i : Fin N} (hL : ∀ t ∈ L, t < 2 ^ N)
    (h : isInner I L) (hi : I.testBit i) (hx : x i ≠ 0) :
    x ∉ ((realise (numbered N L)).boundary 3).space := by
  have hinj : Function.Injective (Fin.val : Fin N → ℕ) := Fin.val_injective
  have h' := h
  simp only [isInner, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq,
    Bool.or_eq_true, List.any_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, isBelow_iff] at h'
  rw [boundary_realise]
  intro hb
  obtain ⟨-, u, -, hsu, hu, w, ⟨⟨-, t, ht, hwt⟩, huw, hw⟩, huniq⟩ :=
      (mem_space_realise_iff.1 hb).2.2
  have hwt' := image_val_eq_places h ht hwt hw
  obtain ⟨j, hj⟩ := Finset.card_eq_one.1 (show (w \ u).card = 1 by
    rw [Finset.card_sdiff_of_subset huw, hw, hu])
  have hjw := Finset.mem_sdiff.1 (hj.symm.subset (Finset.mem_singleton_self j))
  have hjt := mem_places.1 (hwt'.subset (Finset.mem_image_of_mem _ hjw.1))
  have hut : places (2 ^ (j : ℕ) ^^^ t) = u.image Fin.val := by
    rw [places_two_pow_xor (mem_places.2 hjt), ← hwt', ← Finset.image_erase hinj,
      ← Finset.sdiff_singleton_eq_erase, ← hj, Finset.sdiff_sdiff_eq_self huw]
  have hland : Nat.land (2 ^ (j : ℕ) ^^^ t) I ≠ 0 := fun e => by
    have h₁ : (2 ^ (j : ℕ) ^^^ t).testBit i := mem_places.1 (hut.symm.subset
      (Finset.mem_image_of_mem _ (hsu (Finset.mem_filter.2 ⟨Finset.mem_univ i, hx⟩))))
    have h₂ : (Nat.land (2 ^ (j : ℕ) ^^^ t) I).testBit i = true := by
      change ((2 ^ (j : ℕ) ^^^ t) &&& I).testBit i = true
      rw [Nat.testBit_land, h₁, hi]; rfl
    rw [e, Nat.zero_testBit] at h₂
    exact absurd h₂ (by decide)
  obtain ⟨t', ht', hne, hsub⟩ := ((h' t ht).2 j (List.mem_toFinset.1
    ((card_places_of_isInner h ht).1 ▸ mem_places.2 hjt))).resolve_left hland
  obtain ⟨w', hw'⟩ := exists_image_val (hL t' ht')
  have hw'card : w'.card = 4 := by
    rw [← Finset.card_image_of_injective _ hinj, hw', (card_places_of_isInner h ht').2]
  have := huniq w' ⟨⟨Finset.card_pos.1 (by omega), t', ht', fun i hi =>
    mem_places.1 (hw'.subset (Finset.mem_image_of_mem _ hi))⟩, ?_, hw'card⟩
  · refine hne (Nat.eq_of_testBit_eq fun x => Bool.eq_iff_iff.2 ?_)
    rw [← mem_places, ← mem_places, ← hwt', ← hw', this]
  · rw [hut, ← hw'] at hsub
    exact (Finset.image_subset_image_iff hinj).1 hsub

/-- A triangle in one tetrahedron alone gives a point of the boundary. -/
theorem nonempty_boundary_numbered {I t x : ℕ} (hL : ∀ t ∈ L, t < 2 ^ N) (h : isInner I L)
    (ht : t ∈ L) (hx : t.testBit x) (huniq : ∀ t' ∈ L, isBelow (2 ^ x ^^^ t) t' → t' = t) :
    ((realise (numbered N L)).boundary 3).space.Nonempty := by
  have hinj : Function.Injective (Fin.val : Fin N → ℕ) := Fin.val_injective
  obtain ⟨w, hw⟩ := exists_image_val (hL t ht)
  have hwcard : w.card = 4 := by
    rw [← Finset.card_image_of_injective _ hinj, hw, (card_places_of_isInner h ht).2]
  have hwt : ∀ i ∈ w, t.testBit i := fun i hi =>
      mem_places.1 (hw.subset (Finset.mem_image_of_mem _ hi))
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 (hw.symm.subset (mem_places.2 hx))
  have hu : (w.erase j).card = 3 := by rw [Finset.card_erase_of_mem hj, hwcard]
  obtain ⟨i, hi⟩ := Finset.card_pos.1 (by omega : 0 < (w.erase j).card)
  have hface : ∀ s ⊆ w, s.Nonempty → s ∈ (numbered N L).faces := fun s hs hne =>
    ⟨hne, t, ht, fun i hi => hwt i (hs hi)⟩
  rw [boundary_realise]
  refine ⟨corner i, (realise _).convexHull_subset_space (image_corner_mem_faces_iff.2
    (show w.erase j ∈ (freePart (numbered N L) 3).faces from
      ⟨hface _ (Finset.erase_subset _ _) ⟨i, hi⟩, _, hface _ (Finset.erase_subset _ _) ⟨i, hi⟩,
        subset_rfl, hu, w, ⟨hface w subset_rfl ⟨j, hj⟩, Finset.erase_subset _ _, hwcard⟩, ?_⟩))
    (subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hi)))⟩
  rintro w' ⟨⟨-, t', ht', hwt'⟩, huw', hw'⟩
  have e := image_val_eq_places h ht' hwt' hw'
  obtain rfl := huniq t' ht' (isBelow_iff.2 (by
    rw [places_two_pow_xor (mem_places.2 hx), ← hw, ← Finset.image_erase hinj, ← e]
    exact Finset.image_subset_image huw'))
  exact Finset.image_injective hinj (e.trans hw.symm)

/-! ### Connected complexes -/

/-- The labels reached from those of a number, one member after the other. -/
def reach (L : List ℕ) (m : ℕ) : ℕ :=
  L.foldl (fun m t => bif Nat.beq (Nat.land m t) 0 then m else m ||| t) m

/-- The points with weights at the labels of a number alone. -/
def cell (N t : ℕ) : Set (Fin N → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 ∧ ∀ i, x i ≠ 0 → t.testBit i}

/-- The polyhedron is the union of the cells of the members. -/
theorem mem_space_numbered_iff {x : Fin N → ℝ} :
    x ∈ (realise (numbered N L)).space ↔ ∃ t ∈ L, x ∈ cell N t := by
  rw [mem_space_realise_iff]
  constructor
  · rintro ⟨h0, h1, -, t, ht, hs⟩
    exact ⟨t, ht, h0, h1, fun i hi => hs i (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩)⟩
  · rintro ⟨t, ht, h0, h1, hs⟩
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h1.trans_ne one_ne_zero)
    exact ⟨h0, h1, ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩, t, ht,
      fun i hi => hs i (Finset.mem_filter.1 hi).2⟩

/-- A cell is convex. -/
theorem convex_cell (N t : ℕ) : Convex ℝ (cell N t) := by
  rintro x ⟨hx, hx', hxt⟩ y ⟨hy, hy', hyt⟩ a b ha hb hab
  refine ⟨fun i => add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i)), ?_, fun i hi => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hx', hy', mul_one, hab]
  · by_contra hn
    have h₁ : x i = 0 := by_contra fun h => hn (hxt i h)
    have h₂ : y i = 0 := by_contra fun h => hn (hyt i h)
    exact hi (by simp [h₁, h₂])

/-- The corners of a cell. -/
theorem corner_mem_cell {t : ℕ} {i : Fin N} (hi : t.testBit i) : corner i ∈ cell N t := by
  refine ⟨fun j => ?_, by simp [corner], fun j hj => ?_⟩
  · by_cases h : j = i <;> simp [corner, h]
  · rwa [show j = i by by_contra h; simp [corner, h] at hj]

/-- **A complex is connected** when its members are reached from one of them. -/
theorem isConnected_numbered {t₀ : ℕ} {i₀ : Fin N} (ht₀ : t₀ ∈ L) (hi₀ : t₀.testBit i₀)
    (hL : ∀ t ∈ L, t < 2 ^ N) {k : ℕ} (h : ∀ t ∈ L, isBelow t ((reach L)^[k] t₀)) :
    IsConnected (realise (numbered N L)).space := by
  let S := (realise (numbered N L)).space
  let C := connectedComponentIn S (corner i₀)
  have hS : ∀ t ∈ L, cell N t ⊆ S := fun t ht x hx => mem_space_numbered_iff.2 ⟨t, ht, hx⟩
  have hmem : corner i₀ ∈ S := hS t₀ ht₀ (corner_mem_cell hi₀)
  have hcell : ∀ t ∈ L, ∀ x ∈ cell N t, x ∈ C → cell N t ⊆ C := fun t ht x hx hxC => by
    rw [show C = connectedComponentIn S x from connectedComponentIn_eq hxC]
    exact (convex_cell N t).isPreconnected.subset_connectedComponentIn hx (hS t ht)
  let R (m : ℕ) : Prop := ∀ i : Fin N, m.testBit i → corner i ∈ C
  have hR₀ : R t₀ := fun i hi =>
    hcell t₀ ht₀ _ (corner_mem_cell hi₀) (mem_connectedComponentIn hmem) (corner_mem_cell hi)
  have hreach : ∀ m, R m → R (reach L m) := by
    have key : ∀ l : List ℕ, (∀ t ∈ l, t ∈ L) → ∀ m, R m →
        R (l.foldl (fun m t => bif Nat.beq (Nat.land m t) 0 then m else m ||| t) m) := by
      intro l
      induction l with
      | nil => exact fun _ _ => id
      | cons t l ih =>
        intro hl m hm
        refine ih (fun t ht => hl t (List.mem_cons_of_mem _ ht)) _ ?_
        have ht := hl t List.mem_cons_self
        show R (bif Nat.beq (Nat.land m t) 0 then m else m ||| t)
        cases hb : Nat.beq (Nat.land m t) 0
        swap; · exact hm
        obtain ⟨c, hc⟩ : ∃ c, (m &&& t).testBit c := by
          by_contra! hn
          rw [← Bool.not_eq_true, Nat.beq_eq] at hb
          exact hb (Nat.zero_of_testBit_eq_false fun c => by simpa using hn c)
        rw [Nat.testBit_land, Bool.and_eq_true] at hc
        obtain ⟨w, hw⟩ := exists_image_val (hL t ht)
        obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 (hw.symm.subset (mem_places.2 hc.2))
        intro i hi
        change (m ||| t).testBit i = true at hi
        rw [Nat.testBit_lor, Bool.or_eq_true] at hi
        exact hi.elim (hm i) fun hi =>
          hcell t ht _ (corner_mem_cell hc.2) (hm c hc.1) (corner_mem_cell hi)
    exact key L fun _ => id
  have hR : ∀ k, R ((reach L)^[k] t₀) := fun k => by
    induction k with
    | zero => exact hR₀
    | succ k ih => rw [Function.iterate_succ_apply']; exact hreach _ ih
  have hSC : S ⊆ C := fun x hx => by
    obtain ⟨t, ht, hxt⟩ := mem_space_numbered_iff.1 hx
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hxt.2.1.trans_ne one_ne_zero)
    have hit := hxt.2.2 i hi
    exact hcell t ht _ (corner_mem_cell hit)
      (hR k i (mem_places.1 (isBelow_iff.1 (h t ht) (mem_places.2 hit)))) hxt
  have hCS : C = S := (connectedComponentIn_subset S _).antisymm hSC
  exact ⟨⟨_, hmem⟩, show IsPreconnected S from hCS ▸ isPreconnected_connectedComponentIn⟩

/-! ### Spines -/

/-- **Spines recognised by a computer.**  The manifold has inner labels, a triangle in one
tetrahedron alone and one piece, and it collapses onto a polyhedron whose points lie off the other
labels. -/
theorem isSpine_numbered {I k t x : ℕ} {P : Set (Fin N → ℝ)} (hL : ∀ t ∈ L, t < 2 ^ N)
    (hm : ∀ v < N, linkAt v L = [] ∨ isStandard 2 (reduce (linkAt v L))) (hI : isInner I L)
    (ht : t ∈ L) (hx : t.testBit x) (huniq : ∀ t' ∈ L, isBelow (2 ^ x ^^^ t) t' → t' = t)
    (hc : ∀ t' ∈ L, isBelow t' ((reach L)^[k] t))
    (hP : PolyhedronCollapses (realise (numbered N L)).space P)
    (hPI : ∀ p ∈ P, ∃ i : Fin N, I.testBit i ∧ p i ≠ 0) : (realise (numbered N L)).IsSpine P :=
  ⟨by convert isCombinatorialManifoldWithBoundary_numbered hL hm <;> rfl,
    isConnected_numbered (i₀ := ⟨x, lt_of_testBit (hL t ht) hx⟩) ht hx hL hc,
    .inl ⟨nonempty_boundary_numbered hL hI ht hx huniq, fun p hp =>
      ⟨HandleCalculus.subset_of_polyhedronCollapses hP hp, (hPI p hp).elim fun _ h =>
        notMem_boundary_numbered hL hI h.1 h.2⟩, hP⟩⟩

/-! ### Shells -/

/-- The number with the given digits. -/
def digits (l : List ℕ) : ℕ := join (l.map (2 ^ ·))

/-- The tetrahedra between a tetrahedron and a smaller one inside it: the corners of the first and
of the second are given in this order. -/
def shell (l : List ℕ) : List ℕ :=
  [[0, 4, 5, 6], [0, 1, 5, 6], [0, 1, 2, 6], [0, 4, 5, 7], [0, 1, 5, 7], [0, 1, 3, 7], [0, 4, 6, 7],
    [0, 2, 6, 7], [0, 2, 3, 7], [1, 5, 6, 7], [1, 2, 6, 7], [1, 2, 3, 7]].map fun t =>
    digits (t.map (l.getD · 0))

end SpineModels

end
