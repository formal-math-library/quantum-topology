import Canon.Lemmas.Skein.MarkedAnnulus
import Canon.Lemmas.Skein.PlaneMarkedCurves
import Canon.Manifold.Models.ClosedBallArcs
import Canon.Skein.HomotopicMulticurves.Sanity
import Canon.Skein.SimpleMulticurveClass
import Canon.Skein.SimpleMulticurveClass.Witnesses.DiscTransversality
import Canon.Skein.SimpleMulticurveClass.Witnesses.PolygonCurves

/-!
# Tests for `Skein.IsSimpleMulticurve` and `Skein.SimpleMulticurveClass`

The examples are curves in two compact marked surfaces, the closed unit disc with finitely many
marked points on its boundary and the annulus, and curves in the complex plane with one, two or
three marked points: arcs along graphs of smooth functions over an interval between two marked
points, and loops and arcs along round circles.

## Compact marked surfaces

* The closed disc with the `n`-th roots of unity as marked points is a polygon (`polygon`). Its
  sides and the diagonals from one vertex, a triangulation, form a simple multicurve
  (`exists_isSimpleMulticurve_triangulation`).
* Every multicurve of the closed disc with finitely many marked points on its boundary is
  homotopic to a transverse multicurve (`exists_isTransverseMulticurve`).
* Not simple: the two diagonals of the square, which are transverse
  (`exists_isTransverseMulticurve_diagonals`); a round loop inside the disc
  (`exists_isUnknot_disc`); the boundary circle of the disc with one marked point
  (`exists_isContractibleArc_monogon`).
* Parallel circles of the annulus form a simple multicurve
  (`isSimpleMulticurve_parallelCircles`), whose class is determined by the number of circles
  (`mk_parallelCircles_eq_iff`). A circle run through twice is not simple
  (`not_isSimpleMulticurve_doubleLoop`).

## Simple multicurves

* `isSimpleMulticurve_iff`: a multicurve is simple exactly when no curve occurs twice in it, two
  different strands meet only at a marked point, which they leave along different rays, and no
  curve is an unknot or a contractible arc.
* Simple: the empty multicurve; two arcs with the same ends
  (`exists_isSimpleMulticurve_two_arcs`); two segments which leave a marked point along opposite
  rays (`exists_isSimpleMulticurve_adjacent_segments`); a loop around a marked point
  (`exists_isSimpleMulticurve_loop`); an arc from a marked point around a second marked point
  and back (`exists_isSimpleMulticurve_arc_around_marked_point`); concentric circles around a
  marked point (`isSimpleMulticurve_of_circles`).
* Not simple: a curve taken twice (`not_isSimpleMulticurve_pair_self`); two arcs which leave a
  marked point along one ray (`exists_not_isSimpleMulticurve_tangent_arcs`); two arcs which
  cross, although they are transverse (`exists_isTransverseMulticurve_not_isSimpleMulticurve`);
  an unknot (`exists_isUnknot_not_isSimpleMulticurve`); a contractible arc
  (`exists_isContractibleArc_not_isSimpleMulticurve`).
* The curves of a simple multicurve do not cross themselves
  (`injOn_toFun_of_isSimpleMulticurve`), they meet one another at marked points only
  (`mem_marked_of_isSimpleMulticurve`), and a part of a simple multicurve is simple
  (`isSimpleMulticurve_of_le`). Simple curves which meet at marked points only, and leave them
  along different rays, form a simple multicurve together (`isSimpleMulticurve_of_family`).

## Classes

* `exists_mk_eq`, `mk_eq_mk_iff`: every class is the class of a simple multicurve, and two simple
  multicurves have the same class exactly when they are homotopic multicurves.
* The number of curves and the marked points on the curves depend on the class only
  (`card_eq_of_mk_eq`, `marked_eq_of_mk_eq`), and the class of the empty multicurve contains
  nothing else (`mk_eq_mk_zero_iff`).
* One class: an arc and a deformation of it (`exists_mk_eq_mk_of_ne`), an arc and the same arc
  run backwards (`exists_mk_eq_mk_reverse`), two circles around one marked point
  (`exists_mk_eq_mk_circles`). Different classes: arcs with different ends (`exists_mk_ne_mk`),
  one circle and two circles (`exists_mk_eq_mk_circles`). The plane with one marked point has
  infinitely many classes (`infinite_simpleMulticurveClass`).
-/

namespace Skein.SimpleMulticurveClassSanity

open HomotopicMulticurves Set
open scoped Manifold ContDiff Real

section General

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] {M : Set S}

/-- The parameter `0` is a parameter of every curve. -/
theorem zero_mem_params (b : Bool) : (0 : ℝ) ∈ MarkedCurve.params b := by
  cases b <;> simp [MarkedCurve.params]

open Classical in
/-- **The empty multicurve** is simple. -/
theorem isSimpleMulticurve_zero : IsSimpleMulticurve (0 : Multiset (MarkedCurve I S M)) :=
  ⟨fun _ => ⟨fun s => isEmptyElim s.1, fun _ => by
      rw [Set.eq_empty_of_isEmpty (multicurveStrands (0 : Multiset (MarkedCurve I S M)) _)]
      simp⟩,
    fun _ _ s => isEmptyElim s.1, fun c hc => absurd hc (Multiset.notMem_zero c)⟩

open Classical in
/-- **Criterion.** A multicurve is simple exactly when no curve occurs twice in it, two
different strands meet only at a marked point, which they leave along different rays, and no
curve is an unknot or a contractible arc. -/
theorem isSimpleMulticurve_iff (X : Multiset (MarkedCurve I S M)) :
    IsSimpleMulticurve X ↔ X.Nodup ∧
      (∀ c ∈ X, ∀ d ∈ X, ∀ t ∈ MarkedCurve.params c.loop, ∀ u ∈ MarkedCurve.params d.loop,
        c.toFun t = d.toFun u → (c ≠ d ∨ t ≠ u) →
          c.toFun t ∈ M ∧ ¬SameRay ℝ (c.outward t) (d.outward u)) ∧
      ∀ c ∈ X, ¬c.IsUnknot ∧ ¬c.IsContractibleArc := by
  constructor
  · rintro ⟨htr, hcr, hc⟩
    refine ⟨?_, ?_, hc⟩
    · rw [Multiset.nodup_iff_count_le_one]
      intro a
      by_contra h
      obtain ⟨x, y, hxy, hx, hy⟩ := PlaneMarkedCurve.exists_ne_coe_eq (m := X) (a := a) (by omega)
      have hs : ((x, 0) : X × ℝ) ∈ multicurveStrands X (a.toFun 0) :=
        ⟨zero_mem_params _, by rw [hx]⟩
      have hs' : ((y, 0) : X × ℝ) ∈ multicurveStrands X (a.toFun 0) :=
        ⟨zero_mem_params _, by rw [hy]⟩
      have hne : ((x, 0) : X × ℝ) ≠ (y, 0) := fun e => hxy (congrArg Prod.fst e)
      by_cases hp : a.toFun 0 ∈ M
      · have h1 := ((htr _).1 _ hs _ hs' hne).1 hp
        apply h1
        show SameRay ℝ ((x : MarkedCurve I S M).outward 0) ((y : MarkedCurve I S M).outward 0)
        rw [hx, hy]
      · exact hne (hcr _ hp hs hs')
    · intro c hc d hd t ht u hu heq hne
      obtain ⟨x, rfl⟩ := PlaneMarkedCurve.exists_coe_eq hc
      obtain ⟨y, rfl⟩ := PlaneMarkedCurve.exists_coe_eq hd
      have hs : ((x, t) : X × ℝ) ∈ multicurveStrands X ((x : MarkedCurve I S M).toFun t) :=
        ⟨ht, rfl⟩
      have hs' : ((y, u) : X × ℝ) ∈ multicurveStrands X ((x : MarkedCurve I S M).toFun t) :=
        ⟨hu, heq.symm⟩
      have hne' : ((x, t) : X × ℝ) ≠ (y, u) := fun e => by
        rcases hne with h | h
        · exact h (congrArg (fun s : X × ℝ => (s.1 : MarkedCurve I S M)) e)
        · exact h (congrArg Prod.snd e)
      by_cases hp : (x : MarkedCurve I S M).toFun t ∈ M
      · exact ⟨hp, ((htr _).1 _ hs _ hs' hne').1 hp⟩
      · exact absurd (hcr _ hp hs hs') hne'
  · rintro ⟨hnd, hpair, hc⟩
    have key := PlaneMarkedCurve.strands_of_nodup hnd (fun c => MarkedCurve.params c.loop)
      (fun c => c.toFun) (fun c => c.outward) M hpair
    exact ⟨fun p => ⟨(key p).1, (key p).2.1⟩, fun p => (key p).2.2, hc⟩

/-- The parameters strictly between `0` and `1` are parameters of every curve. -/
theorem Ioo_subset_params (b : Bool) : Ioo (0 : ℝ) 1 ⊆ MarkedCurve.params b := by
  cases b
  · exact fun t ht => Ioo_subset_Icc_self ht
  · exact fun t ht => Ioo_subset_Ico_self ht

/-- **No repetition.** No curve occurs twice in a simple multicurve. -/
theorem nodup_of_isSimpleMulticurve {X : Multiset (MarkedCurve I S M)}
    (h : IsSimpleMulticurve X) : X.Nodup :=
  ((isSimpleMulticurve_iff X).1 h).1

/-- **A curve taken twice** is never a simple multicurve: its two copies are different strands
with the same tangent direction at each of their points. -/
theorem not_isSimpleMulticurve_pair_self (c : MarkedCurve I S M) :
    ¬IsSimpleMulticurve ({c, c} : Multiset (MarkedCurve I S M)) := fun h => by
  have h1 := nodup_of_isSimpleMulticurve h
  rw [Multiset.insert_eq_cons, Multiset.nodup_cons] at h1
  exact h1.1 (Multiset.mem_singleton_self c)

/-- **No crossing of a curve with itself.** A curve of a simple multicurve is injective on the
parameters strictly between `0` and `1`. -/
theorem injOn_toFun_of_isSimpleMulticurve {X : Multiset (MarkedCurve I S M)}
    (h : IsSimpleMulticurve X) {c : MarkedCurve I S M} (hc : c ∈ X) :
    InjOn c.toFun (Ioo 0 1) := by
  intro t ht u hu e
  by_contra hne
  exact c.2.2.2.2.2.2 t (Or.inr ht)
    (((isSimpleMulticurve_iff X).1 h).2.1 c hc c hc t (Ioo_subset_params _ ht) u
      (Ioo_subset_params _ hu) e (Or.inr hne)).1

/-- **No crossing of two curves.** Two different curves of a simple multicurve meet only at
marked points. -/
theorem mem_marked_of_isSimpleMulticurve {X : Multiset (MarkedCurve I S M)}
    (h : IsSimpleMulticurve X) {c d : MarkedCurve I S M} (hc : c ∈ X) (hd : d ∈ X) (hcd : c ≠ d)
    {t u : ℝ} (ht : t ∈ MarkedCurve.params c.loop) (hu : u ∈ MarkedCurve.params d.loop)
    (e : c.toFun t = d.toFun u) : c.toFun t ∈ M :=
  (((isSimpleMulticurve_iff X).1 h).2.1 c hc d hd t ht u hu e (Or.inl hcd)).1

/-- **Part of a simple multicurve.** A collection of some of the curves of a simple multicurve
is a simple multicurve. -/
theorem isSimpleMulticurve_of_le {X Y : Multiset (MarkedCurve I S M)} (hYX : Y ≤ X)
    (h : IsSimpleMulticurve X) : IsSimpleMulticurve Y := by
  rw [isSimpleMulticurve_iff] at h ⊢
  exact ⟨Multiset.nodup_of_le hYX h.1,
    fun c hc d hd => h.2.1 c (Multiset.mem_of_le hYX hc) d (Multiset.mem_of_le hYX hd),
    fun c hc => h.2.2 c (Multiset.mem_of_le hYX hc)⟩

/-- The marked points on a curve are the same for homotopic curves: the two ends of an arc stay
fixed during a homotopy, and a loop meets no marked point. -/
theorem range_inter_eq_of_homotopic {x y : MarkedCurve I S M} (h : MarkedCurve.Homotopic x y) :
    range x.toFun ∩ M = range y.toFun ∩ M := by
  obtain ⟨F, ⟨hloop, -, hends⟩, rfl, h1⟩ := h
  have harc : ∀ c : MarkedCurve I S M, c.loop = false →
      range c.toFun ∩ M = {c.toFun 0, c.toFun 1} := by
    intro c hl
    ext z
    constructor
    · rintro ⟨⟨t, rfl⟩, hz⟩
      have hcl := c.2.2.1 hl t
      have hmem := (projIcc (0 : ℝ) 1 zero_le_one t).2
      by_cases h0 : ((projIcc (0 : ℝ) 1 zero_le_one t : Icc (0 : ℝ) 1) : ℝ) = 0
      · left
        show c.toFun t = c.toFun 0
        rw [← h0]; exact hcl
      by_cases h1 : ((projIcc (0 : ℝ) 1 zero_le_one t : Icc (0 : ℝ) 1) : ℝ) = 1
      · right
        show c.toFun t = c.toFun 1
        rw [← h1]; exact hcl
      · exfalso
        refine c.2.2.2.2.2.2 _ (Or.inr ⟨lt_of_le_of_ne hmem.1 (Ne.symm h0),
          lt_of_le_of_ne hmem.2 h1⟩) ?_
        have hz' : c.toFun t ∈ M := hz
        rw [show c.toFun t = c.toFun (projIcc (0 : ℝ) 1 zero_le_one t) from hcl] at hz'
        exact hz'
    · rintro (rfl | rfl)
      · exact ⟨mem_range_self _, (c.2.2.2.2.2.1 hl).1⟩
      · exact ⟨mem_range_self _, (c.2.2.2.2.2.1 hl).2⟩
  have hloop' : ∀ c : MarkedCurve I S M, c.loop = true → range c.toFun ∩ M = ∅ := by
    intro c hl
    ext z
    simp only [mem_inter_iff, mem_range, mem_empty_iff_false, iff_false, not_and]
    rintro ⟨t, rfl⟩
    exact c.2.2.2.2.2.2 t (Or.inl hl)
  have hF : range (F 1).toFun ∩ M = range (F 0).toFun ∩ M := by
    cases hl : (F 0).loop
    · rw [harc _ ((hloop 1).trans hl), harc _ hl, (hends hl 1).1, (hends hl 1).2]
    · rw [hloop' _ ((hloop 1).trans hl), hloop' _ hl]
  rw [← hF]
  rcases h1 with h1 | h1
  · rw [h1]
  · rw [h1]
    congr 1
    ext z
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨1 - t, rfl⟩
    · rintro ⟨t, rfl⟩
      exact ⟨1 - t, by simp⟩

open Classical in
/-- The marked points on a multicurve are the same for homotopic multicurves. -/
theorem marked_eq_of_homotopicMulticurves {X Y : Multiset (MarkedCurve I S M)}
    (h : HomotopicMulticurves X Y) :
    {p | p ∈ M ∧ ∃ c ∈ X, p ∈ range c.toFun} = {p | p ∈ M ∧ ∃ c ∈ Y, p ∈ range c.toFun} := by
  obtain ⟨e, he⟩ := h
  ext p
  constructor
  · rintro ⟨hp, c, hc, hpc⟩
    obtain ⟨x, rfl⟩ := PlaneMarkedCurve.exists_coe_eq hc
    have h1 : p ∈ range (e x).1.toFun ∩ M := by
      rw [← range_inter_eq_of_homotopic (he x)]
      exact ⟨hpc, hp⟩
    exact ⟨hp, _, Multiset.coe_mem, h1.1⟩
  · rintro ⟨hp, c, hc, hpc⟩
    obtain ⟨y, rfl⟩ := PlaneMarkedCurve.exists_coe_eq hc
    have h0 := he (e.symm y)
    rw [e.apply_symm_apply] at h0
    have h1 : p ∈ range (e.symm y).1.toFun ∩ M := by
      rw [range_inter_eq_of_homotopic h0]
      exact ⟨hpc, hp⟩
    exact ⟨hp, _, Multiset.coe_mem, h1.1⟩

/-- **Every class is the class of a simple multicurve.** -/
theorem exists_mk_eq (x : SimpleMulticurveClass I M) :
    ∃ (X : Multiset (MarkedCurve I S M)) (hX : IsSimpleMulticurve X),
      SimpleMulticurveClass.mk X hX = x := by
  obtain ⟨⟨X, hX⟩, rfl⟩ := Quot.exists_rep x
  exact ⟨X, hX, rfl⟩

/-- **Homotopic simple multicurves have the same class.** -/
theorem mk_eq_mk_of_homotopicMulticurves {X Y : Multiset (MarkedCurve I S M)}
    (hX : IsSimpleMulticurve X) (hY : IsSimpleMulticurve Y) (h : HomotopicMulticurves X Y) :
    SimpleMulticurveClass.mk X hX = SimpleMulticurveClass.mk Y hY :=
  Quot.sound h

/-- **Equality of classes.** Two simple multicurves have the same class exactly when they are
homotopic multicurves: the classes are the classes of an equivalence relation. -/
theorem mk_eq_mk_iff {X Y : Multiset (MarkedCurve I S M)} (hX : IsSimpleMulticurve X)
    (hY : IsSimpleMulticurve Y) :
    SimpleMulticurveClass.mk X hX = SimpleMulticurveClass.mk Y hY ↔ HomotopicMulticurves X Y := by
  refine ⟨fun h => ?_, fun h => Quot.sound h⟩
  have heq : Equivalence fun X Y : {X : Multiset (MarkedCurve I S M) // IsSimpleMulticurve X} =>
      HomotopicMulticurves X.1 Y.1 :=
    ⟨fun X => HomotopicMulticurvesSanity.homotopicMulticurves_refl X.1,
      fun h => HomotopicMulticurvesSanity.homotopicMulticurves_symm h,
      fun h h' => HomotopicMulticurvesSanity.homotopicMulticurves_trans h h'⟩
  exact heq.eqvGen_iff.1 (Quot.eqvGen_exact h)

/-- **The number of curves** is the same for all simple multicurves of one class. -/
theorem card_eq_of_mk_eq {X Y : Multiset (MarkedCurve I S M)} (hX : IsSimpleMulticurve X)
    (hY : IsSimpleMulticurve Y)
    (h : SimpleMulticurveClass.mk X hX = SimpleMulticurveClass.mk Y hY) :
    Multiset.card X = Multiset.card Y :=
  congrArg (Quot.lift (fun X : {X : Multiset (MarkedCurve I S M) // IsSimpleMulticurve X} =>
    Multiset.card X.1) fun _ _ hab =>
      HomotopicMulticurvesSanity.card_eq_of_homotopicMulticurves hab) h

/-- **The marked points** on the curves are the same for all simple multicurves of one class:
the ends of the arcs do not move. -/
theorem marked_eq_of_mk_eq {X Y : Multiset (MarkedCurve I S M)} (hX : IsSimpleMulticurve X)
    (hY : IsSimpleMulticurve Y)
    (h : SimpleMulticurveClass.mk X hX = SimpleMulticurveClass.mk Y hY) :
    {p | p ∈ M ∧ ∃ c ∈ X, p ∈ range c.toFun} = {p | p ∈ M ∧ ∃ c ∈ Y, p ∈ range c.toFun} :=
  congrArg (Quot.lift (fun X : {X : Multiset (MarkedCurve I S M) // IsSimpleMulticurve X} =>
    {p | p ∈ M ∧ ∃ c ∈ X.1, p ∈ range c.toFun})
      fun _ _ hab => marked_eq_of_homotopicMulticurves hab) h

/-- **The class of the empty multicurve** contains the empty multicurve only. -/
theorem mk_eq_mk_zero_iff {X : Multiset (MarkedCurve I S M)} (hX : IsSimpleMulticurve X) :
    SimpleMulticurveClass.mk X hX = SimpleMulticurveClass.mk 0 isSimpleMulticurve_zero ↔
      X = 0 := by
  constructor
  · intro h
    have h1 := card_eq_of_mk_eq hX isSimpleMulticurve_zero h
    rwa [Multiset.card_zero, Multiset.card_eq_zero] at h1
  · rintro rfl
    rfl

/-- **An arc which does not meet itself.** An arc which is injective on `[0, 1]`, so that in
particular its two ends are different marked points, is by itself a simple multicurve. -/
theorem isSimpleMulticurve_singleton_of_injOn {c : MarkedCurve I S M} (hl : c.loop = false)
    (h : InjOn c.toFun (Icc 0 1)) : IsSimpleMulticurve ({c} : Multiset (MarkedCurve I S M)) := by
  rw [isSimpleMulticurve_iff]
  refine ⟨Multiset.nodup_singleton c, ?_, fun e he => ?_⟩
  · intro e he f hf t ht u hu heq hne
    rw [Multiset.mem_singleton] at he hf
    subst he hf
    rw [hl] at ht hu
    exact absurd (h ht hu heq) (Or.resolve_left hne (fun h' => h' rfl))
  · rw [Multiset.mem_singleton] at he
    subst he
    refine ⟨fun hu => Bool.noConfusion (hl.symm.trans hu.1), fun hu => ?_⟩
    have := h (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) hu.2.2.1
    exact zero_ne_one this

open Classical in
/-- **Families.** Simple curves form a simple multicurve together when any two of them meet at
marked points only, which they leave along different rays. -/
theorem isSimpleMulticurve_of_family {ι : Type*} [Fintype ι] {c : ι → MarkedCurve I S M}
    (hc : ∀ i, IsSimpleMulticurve {c i})
    (h : ∀ i j, i ≠ j → ∀ t ∈ MarkedCurve.params (c i).loop, ∀ u ∈ MarkedCurve.params (c j).loop,
      (c i).toFun t = (c j).toFun u →
        (c i).toFun t ∈ M ∧ ¬SameRay ℝ ((c i).outward t) ((c j).outward u)) :
    IsSimpleMulticurve (Finset.univ.val.map c) := by
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hinj : Function.Injective c := fun i j e => by
    by_contra hij
    exact (c i).2.2.2.2.2.2 _ (Or.inr hhalf) (h i j hij _ (Ioo_subset_params _ hhalf) _
      (Ioo_subset_params _ hhalf) (by rw [e])).1
  rw [isSimpleMulticurve_iff]
  refine ⟨Finset.univ.nodup.map hinj, fun a ha b hb t ht u hu e hne => ?_, fun a ha => ?_⟩
  · obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 ha
    obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hb
    by_cases hij : i = j
    · subst hij
      exact ((isSimpleMulticurve_iff _).1 (hc i)).2.1 _ (Multiset.mem_singleton_self _) _
        (Multiset.mem_singleton_self _) t ht u hu e hne
    · exact h i j hij t ht u hu e
  · obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 ha
    exact ((isSimpleMulticurve_iff _).1 (hc i)).2.2 _ (Multiset.mem_singleton_self _)

/-- Families of homotopic curves are homotopic multicurves. -/
theorem homotopicMulticurves_of_family {ι : Type*} [Fintype ι] {c d : ι → MarkedCurve I S M}
    (h : ∀ i, (c i).Homotopic (d i)) :
    HomotopicMulticurves (Finset.univ.val.map c) (Finset.univ.val.map d) :=
  (HomotopicMulticurvesSanity.homotopicMulticurves_iff_rel _ _).2
    (Multiset.rel_map.2 (Multiset.rel_refl_of_refl_on fun i _ => h i))

end General

section Disc

open Manifold DiscCurves PolygonArcs
open Complex (I)

attribute [local instance] DiscCurves.fact_finrank

/-- **The polygon with `n` vertices**: the closed unit disc, an oriented compact surface, with
the `n`-th roots of unity as marked points on its boundary. -/
noncomputable def polygon {n : ℕ} (hn : n ≠ 0) : MarkedSurface (ClosedBall 2) (vertices n) :=
  MarkedSurface.closedDisc (finite_vertices hn) fun p hp =>
    (norm_coord p).symm.trans (norm_coord_of_mem_vertices hn hp)

/-- **A triangulation of a polygon.** In the polygon with `n` vertices, for `n ≥ 2`, the `n` sides
and the `n - 3` diagonals from the marked point `1` to the marked points which are not its
neighbours form a simple multicurve. For `n ≥ 3` no two of these `2 n - 3` arcs are homotopic. -/
theorem exists_isSimpleMulticurve_triangulation {n : ℕ} (hn : 2 ≤ n) :
    ∃ c : Fin n ⊕ Fin (n - 3) → MarkedCurve (𝓡∂ 2) (ClosedBall 2) (vertices n),
      (∀ i, (c i).loop = false) ∧
      (∀ k, ∀ t ∈ Icc (0 : ℝ) 1, coord ((c (Sum.inl k)).toFun t) =
        Complex.exp ((2 * π / n * (k + t) : ℝ) * I)) ∧
      (∀ k, ∀ t ∈ Icc (0 : ℝ) 1, coord ((c (Sum.inr k)).toFun t) =
        (1 - t : ℝ) + t * Complex.exp ((2 * π / n * (k + 2) : ℝ) * I)) ∧
      (3 ≤ n → ∀ i j, (c i).Homotopic (c j) → i = j) ∧
      IsSimpleMulticurve (Finset.univ.val.map c) := by
  obtain ⟨c, hl, hside, hdiag, hinj, hends, hmeet⟩ := exists_sides_diagonals hn
  refine ⟨c, hl, hside, fun k t ht => ?_, fun hn3 i j h => hends hn3 i j
    (HomotopicMulticurvesSanity.ends_eq_of_homotopic h (hl i)), isSimpleMulticurve_of_family
    (fun i => isSimpleMulticurve_singleton_of_injOn (hl i) (hinj i)) fun i j hij t ht u hu => ?_⟩
  · rw [hdiag k t ht, diagonalPath, sidePath]
    push_cast
    ring_nf
  · rw [hl] at ht hu
    exact hmeet i j hij t ht u hu

/-- **Transversality.** In the closed disc with finitely many marked points on its boundary,
every multicurve is homotopic to a transverse multicurve. -/
theorem exists_isTransverseMulticurve {B : Set (ClosedBall 2)} (S : MarkedSurface (ClosedBall 2) B)
    (X : Multiset (MarkedCurve (𝓡∂ 2) (ClosedBall 2) B)) :
    ∃ Y, HomotopicMulticurves X Y ∧ IsTransverseMulticurve Y := by
  classical
  have hB : ∀ p ∈ B, ‖coord p‖ = 1 := fun p hp =>
    (norm_coord p).trans ((ClosedBall.isBoundaryPoint_iff p).1 (S.subset_boundary hp))
  rcases isEmpty_or_nonempty X with hX | hX
  · have hX0 : X = 0 := by
      rw [← Multiset.card_eq_zero, ← Multiset.card_coe, Fintype.card_eq_zero]
    exact ⟨X, HomotopicMulticurvesSanity.homotopicMulticurves_refl X,
      hX0 ▸ isSimpleMulticurve_zero.1⟩
  · obtain ⟨c, hc, htr⟩ := DiscTransversality.exists_isTransverseMulticurve hB fun x : X => x.1
    exact ⟨_, (congrArg (HomotopicMulticurves · _) (Multiset.map_univ_coe X)).mp
      (homotopicMulticurves_of_family hc), htr⟩

/-- **Crossing arcs.** In the square, the polygon with four vertices, the two diagonals form a
transverse multicurve which is not simple: they cross. -/
theorem exists_isTransverseMulticurve_diagonals :
    ∃ c d : MarkedCurve (𝓡∂ 2) (ClosedBall 2) (vertices 4), (c.loop = false ∧ d.loop = false) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, coord (c.toFun t) = 1 - 2 * t ∧
        coord (d.toFun t) = I * (1 - 2 * t)) ∧
      IsTransverseMulticurve {c, d} ∧ ¬IsSimpleMulticurve {c, d} := by
  obtain ⟨c, d, hl, h, htr⟩ := exists_diagonals_square
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hne : c ≠ d := fun e => by
    have e1 := (h 0 h0).1
    rw [e, (h 0 h0).2] at e1
    simpa using congrArg Complex.re e1
  refine ⟨c, d, hl, h, htr, fun hs => c.2.2.2.2.2.2 _ (Or.inr hhalf) ?_⟩
  refine mem_marked_of_isSimpleMulticurve hs (Multiset.mem_cons_self _ _)
    (Multiset.mem_cons_of_mem (Multiset.mem_singleton_self _)) hne (Ioo_subset_params _ hhalf)
    (Ioo_subset_params _ hhalf) (coord_injective ?_)
  rw [(h _ (Ioo_subset_Icc_self hhalf)).1, (h _ (Ioo_subset_Icc_self hhalf)).2]
  norm_num

/-- **An unknot.** A loop along a round circle inside the disc, with finitely many marked points
on the boundary, does not form a simple multicurve: it bounds a disc. -/
theorem exists_isUnknot_disc {B : Set (ClosedBall 2)} (S : MarkedSurface (ClosedBall 2) B) {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) : ∃ c : MarkedCurve (𝓡∂ 2) (ClosedBall 2) B,
      (∀ t, coord (c.toFun t) = r * Complex.exp ((2 * π * t : ℝ) * I)) ∧ c.IsUnknot ∧
        ¬IsSimpleMulticurve {c} := by
  obtain ⟨c, hc, h⟩ := PolygonArcs.exists_isUnknot (fun p hp =>
    (norm_coord p).trans ((ClosedBall.isBoundaryPoint_iff p).1 (S.subset_boundary hp))) hr
  exact ⟨c, fun t => (hc t).trans (zero_add _), h,
    fun hs => (hs.2.2 c (Multiset.mem_singleton_self c)).1 h⟩

/-- **A contractible arc.** In the disc with one marked point on the boundary, the arc once around
the boundary circle does not form a simple multicurve. -/
theorem exists_isContractibleArc_monogon :
    ∃ c : MarkedCurve (𝓡∂ 2) (ClosedBall 2) (vertices 1),
      (∀ t ∈ Icc (0 : ℝ) 1, coord (c.toFun t) = Complex.exp ((2 * π * t : ℝ) * I)) ∧
        c.IsContractibleArc ∧ ¬IsSimpleMulticurve {c} := by
  obtain ⟨c, hc, h⟩ := PolygonArcs.exists_isContractibleArc
  refine ⟨c, fun t ht => (hc t ht).trans ?_, h,
    fun hs => (hs.2.2 c (Multiset.mem_singleton_self c)).2 h⟩
  rw [PlaneMarkedCurve.circlePath, zero_add, Complex.ofReal_one, one_mul, Circle.coe_exp]

end Disc

section Annulus

open MarkedAnnulus

attribute [local instance] MarkedSquare.factZeroLtOne MarkedSquare.connectedSpaceIcc
  finrank_real_complex_fact' MarkedSquare.fact_finrank

/-- A circle of the annulus `[0, 1] × S¹` is a simple curve. -/
theorem isSimpleMulticurve_circleLoop (r : Icc (0 : ℝ) 1) :
    IsSimpleMulticurve {circleLoop r 1 one_ne_zero} := by
  have hr : ∀ {c}, c ∈ ({circleLoop r 1 one_ne_zero} : Multiset AnnulusCurve) →
      c = circleLoop r 1 one_ne_zero := Multiset.mem_singleton.1
  rw [isSimpleMulticurve_iff]
  refine ⟨Multiset.nodup_singleton _, fun c hc d hd t ht u hu e hne => ?_, fun c hc => ?_⟩
  · rw [hr hc, hr hd] at hne e
    rw [hr hc] at ht
    rw [hr hd] at hu
    exact absurd (circleLoop_one_injOn r ht hu e) (hne.resolve_left fun h => h rfl)
  · rw [hr hc]
    exact ⟨not_isUnknot_circleLoop r 1 one_ne_zero, fun h => Bool.noConfusion h.1⟩

/-- **Parallel circles.** In the annulus `[0, 1] × S¹`, a compact surface without marked points,
the circles at finitely many different heights form a simple multicurve. -/
theorem isSimpleMulticurve_parallelCircles {n : ℕ} {r : Fin n → Icc (0 : ℝ) 1}
    (hr : Function.Injective r) :
    IsSimpleMulticurve (Finset.univ.val.map fun i => circleLoop (r i) 1 one_ne_zero) :=
  isSimpleMulticurve_of_family (fun i => isSimpleMulticurve_circleLoop (r i))
    fun _ _ hij _ _ _ _ e => absurd (hr (congrArg Prod.fst e)) hij

/-- **Classes of the annulus.** Two multicurves of parallel circles of the annulus have the same
class exactly when they have the same number of circles. -/
theorem mk_parallelCircles_eq_iff {m n : ℕ} {r : Fin m → Icc (0 : ℝ) 1} {s : Fin n → Icc (0 : ℝ) 1}
    (hr : Function.Injective r) (hs : Function.Injective s) :
    SimpleMulticurveClass.mk _ (isSimpleMulticurve_parallelCircles hr) =
      SimpleMulticurveClass.mk _ (isSimpleMulticurve_parallelCircles hs) ↔ m = n := by
  constructor
  · intro h
    simpa using card_eq_of_mk_eq _ _ h
  · rintro rfl
    exact mk_eq_mk_of_homotopicMulticurves _ _ (homotopicMulticurves_of_family fun i =>
      circleLoop_homotopic (r i) 1 one_ne_zero (s i))

/-- **A circle run through twice** is not simple: it passes through its points again. -/
theorem not_isSimpleMulticurve_doubleLoop : ¬IsSimpleMulticurve {doubleLoop} := fun h =>
  (((isSimpleMulticurve_iff _).1 h).2.1 doubleLoop (Multiset.mem_singleton_self _) doubleLoop
    (Multiset.mem_singleton_self _) (1 / 2) ⟨by norm_num, by norm_num⟩ 0 (zero_mem_params _)
    (circleLoop_two_half ⊥) (Or.inr (by norm_num))).1

end Annulus

section Plane

attribute [local instance] Complex.finrank_real_complex_fact

variable {M : Set ℂ}

/-- The vector along which an arc of the plane which follows the smooth path `γ` leaves its
points: the velocity of `γ`, reversed at the final end. -/
theorem outward_of_arc_eq {c : MarkedCurve 𝓘(ℝ, ℂ) ℂ M} {γ : ℝ → ℂ} (hl : c.loop = false)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, c.toFun t = γ t) (hγ : ContDiff ℝ ∞ γ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : c.outward t = if t = 1 then -deriv γ t else deriv γ t := by
  have key := PlaneMarkedCurve.mfderivWithin_of_arc_eq hl h hγ ht
  by_cases h1 : t = 1
  · exact (if_pos h1).trans ((congrArg (fun v : ℂ => -v) key).trans (if_pos h1).symm)
  · exact (if_neg h1).trans (key.trans (if_neg h1).symm)

/-- The vector along which a loop of the plane which follows the path `γ` leaves its points of
parameter different from `1`: the velocity of `γ`. -/
theorem outward_of_loop_eq {c : MarkedCurve 𝓘(ℝ, ℂ) ℂ M} {γ : ℝ → ℂ} (hl : c.loop = true)
    (h : ∀ t, c.toFun t = γ t) {t : ℝ} (ht : t ≠ 1) : c.outward t = deriv γ t := by
  exact (if_neg ht).trans (PlaneMarkedCurve.mfderivWithin_of_loop_eq hl h t)

/-- **Graph arcs.** A collection of different arcs which follow the graphs over `[a, a + 1]` of
smooth functions is a simple multicurve as soon as any two of the functions have different
values at every point strictly between `0` and `1` and different derivatives at `0` and at
`1`: the arcs then meet only at their two common ends, which they leave along different
rays. -/
theorem isSimpleMulticurve_of_graphs {a : ℝ} (X : Multiset (MarkedCurve 𝓘(ℝ, ℂ) ℂ M))
    (g : MarkedCurve 𝓘(ℝ, ℂ) ℂ M → ℝ → ℝ) (hg : ∀ c ∈ X, ContDiff ℝ ∞ (g c))
    (hX : ∀ c ∈ X, c.loop = false ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      c.toFun t = ((a + t : ℝ) : ℂ) + ((g c t : ℝ) : ℂ) * Complex.I)
    (hnd : X.Nodup)
    (hne : ∀ c ∈ X, ∀ d ∈ X, c ≠ d → (∀ t ∈ Ioo (0 : ℝ) 1, g c t ≠ g d t) ∧
      deriv (g c) 0 ≠ deriv (g d) 0 ∧ deriv (g c) 1 ≠ deriv (g d) 1) :
    IsSimpleMulticurve X := by
  have hout : ∀ c ∈ X, ∀ t ∈ Icc (0 : ℝ) 1, c.outward t =
      if t = 1 then -(1 + ((deriv (g c) t : ℝ) : ℂ) * Complex.I)
      else 1 + ((deriv (g c) t : ℝ) : ℂ) * Complex.I := fun c hc t ht => by
    rw [outward_of_arc_eq (hX c hc).1 (γ := PlaneMarkedCurve.graphPath a (g c)) (hX c hc).2
      (PlaneMarkedCurve.contDiff_graphPath (hg c hc)) ht,
      PlaneMarkedCurve.deriv_graphPath (hg c hc)]
  have hray : ∀ x y : ℝ, x ≠ y → ¬SameRay ℝ (1 + (x : ℂ) * Complex.I) (1 + (y : ℂ) * Complex.I) :=
    fun x y hxy h => hxy (by
      have := congrArg Complex.im
        (PlaneMarkedCurve.eq_of_sameRay_of_re_eq_one (by simp) (by simp) h)
      simpa using this)
  rw [isSimpleMulticurve_iff]
  refine ⟨hnd, ?_, fun c hc => ⟨fun h => ?_, fun h => ?_⟩⟩
  · intro c hc d hd t ht u hu heq hcd
    rw [(hX c hc).1] at ht
    rw [(hX d hd).1] at hu
    have ht' : t ∈ Icc (0 : ℝ) 1 := ht
    have hu' : u ∈ Icc (0 : ℝ) 1 := hu
    rw [(hX c hc).2 t ht', (hX d hd).2 u hu'] at heq
    obtain ⟨rfl, hval⟩ := (PlaneMarkedCurve.graphPath_eq_iff (a := a)).1 heq
    have hcd' : c ≠ d := by
      rcases hcd with h | h
      · exact h
      · exact absurd rfl h
    obtain ⟨h1, h2, h3⟩ := hne c hc d hd hcd'
    have hends : t = 0 ∨ t = 1 := by
      by_contra h
      rw [not_or] at h
      exact h1 t ⟨lt_of_le_of_ne ht'.1 (Ne.symm h.1), lt_of_le_of_ne ht'.2 h.2⟩ hval
    rcases hends with rfl | rfl
    · refine ⟨(c.2.2.2.2.2.1 (hX c hc).1).1, ?_⟩
      rw [hout c hc 0 ht', hout d hd 0 hu', if_neg zero_ne_one, if_neg zero_ne_one]
      exact hray _ _ h2
    · refine ⟨(c.2.2.2.2.2.1 (hX c hc).1).2, ?_⟩
      rw [hout c hc 1 ht', hout d hd 1 hu', if_pos rfl, if_pos rfl, sameRay_neg_iff]
      exact hray _ _ h3
  · rw [MarkedCurve.IsUnknot, (hX c hc).1] at h
    exact Bool.noConfusion h.1
  · have h0 := (hX c hc).2 0 (left_mem_Icc.2 zero_le_one)
    have h1 := (hX c hc).2 1 (right_mem_Icc.2 zero_le_one)
    have h2 := congrArg Complex.re (h0.symm.trans (h.2.2.1.trans h1))
    simp at h2

open Classical in
/-- Two arcs which follow the graphs over `[a, a + 1]` of two smooth functions with different
values strictly between `0` and `1` and different derivatives at `0` and at `1` form a simple
multicurve. -/
theorem isSimpleMulticurve_pair_of_graphs {a : ℝ} {c d : MarkedCurve 𝓘(ℝ, ℂ) ℂ M}
    {gc gd : ℝ → ℝ} (hgc : ContDiff ℝ ∞ gc) (hgd : ContDiff ℝ ∞ gd)
    (hc : c.loop = false ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      c.toFun t = ((a + t : ℝ) : ℂ) + ((gc t : ℝ) : ℂ) * Complex.I)
    (hd : d.loop = false ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      d.toFun t = ((a + t : ℝ) : ℂ) + ((gd t : ℝ) : ℂ) * Complex.I)
    (h1 : ∀ t ∈ Ioo (0 : ℝ) 1, gc t ≠ gd t) (h2 : deriv gc 0 ≠ deriv gd 0)
    (h3 : deriv gc 1 ≠ deriv gd 1) : IsSimpleMulticurve {c, d} := by
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hcd : c ≠ d := fun e => h1 _ hhalf (by
    have e1 := hc.2 _ (Ioo_subset_Icc_self hhalf)
    rw [e, hd.2 _ (Ioo_subset_Icc_self hhalf)] at e1
    exact ((PlaneMarkedCurve.graphPath_eq_iff (a := a)).1 e1).2.symm)
  have hdc : d ≠ c := fun e => hcd e.symm
  have hmem : ∀ e ∈ ({c, d} : Multiset (MarkedCurve 𝓘(ℝ, ℂ) ℂ M)), e = c ∨ e = d :=
    fun e he => by simpa using he
  refine isSimpleMulticurve_of_graphs (a := a) {c, d} (fun e => if e = c then gc else gd)
    ?_ ?_ ?_ ?_
  · intro e he
    rcases hmem e he with rfl | rfl
    · simpa using hgc
    · simpa [hdc] using hgd
  · intro e he
    rcases hmem e he with rfl | rfl
    · simpa using hc
    · simpa [hdc] using hd
  · exact Multiset.nodup_cons.2 ⟨by simpa using hcd, Multiset.nodup_singleton d⟩
  · intro e he f hf hef
    rcases hmem e he with rfl | rfl <;> rcases hmem f hf with rfl | rfl
    · exact absurd rfl hef
    · simp only [if_true, if_neg hdc]
      exact ⟨h1, h2, h3⟩
    · simp only [if_true, if_neg hdc]
      exact ⟨fun t ht => (h1 t ht).symm, h2.symm, h3.symm⟩
    · exact absurd rfl hef

open Classical in
/-- Two different arcs which follow the graphs over `[a, a + 1]` of two smooth functions with
different derivatives wherever they agree form a transverse multicurve, whether or not the arcs
cross. -/
theorem isTransverseMulticurve_pair_of_graphs {a : ℝ} {c d : MarkedCurve 𝓘(ℝ, ℂ) ℂ M}
    {gc gd : ℝ → ℝ} (hgc : ContDiff ℝ ∞ gc) (hgd : ContDiff ℝ ∞ gd)
    (hc : c.loop = false ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      c.toFun t = ((a + t : ℝ) : ℂ) + ((gc t : ℝ) : ℂ) * Complex.I)
    (hd : d.loop = false ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      d.toFun t = ((a + t : ℝ) : ℂ) + ((gd t : ℝ) : ℂ) * Complex.I)
    (hcd : c ≠ d) (h : ∀ t ∈ Icc (0 : ℝ) 1, gc t = gd t → deriv gc t ≠ deriv gd t) :
    IsTransverseMulticurve {c, d} := by
  have hnd : ({c, d} : Multiset (MarkedCurve 𝓘(ℝ, ℂ) ℂ M)).Nodup :=
    Multiset.nodup_cons.2 ⟨by simpa using hcd, Multiset.nodup_singleton d⟩
  have hmem : ∀ x : ({c, d} : Multiset (MarkedCurve 𝓘(ℝ, ℂ) ℂ M)),
      (x : MarkedCurve 𝓘(ℝ, ℂ) ℂ M) = c ∨ (x : MarkedCurve 𝓘(ℝ, ℂ) ℂ M) = d := fun x =>
    (fun e (he : e ∈ ({c, d} : Multiset (MarkedCurve 𝓘(ℝ, ℂ) ℂ M))) =>
      show e = c ∨ e = d by simpa using he) _ Multiset.coe_mem
  have hout : ∀ (e : MarkedCurve 𝓘(ℝ, ℂ) ℂ M) (g : ℝ → ℝ), ContDiff ℝ ∞ g →
      (e.loop = false ∧ ∀ t ∈ Icc (0 : ℝ) 1,
        e.toFun t = ((a + t : ℝ) : ℂ) + ((g t : ℝ) : ℂ) * Complex.I) →
      ∀ t ∈ Icc (0 : ℝ) 1, e.outward t =
        if t = 1 then -(1 + ((deriv g t : ℝ) : ℂ) * Complex.I)
        else 1 + ((deriv g t : ℝ) : ℂ) * Complex.I := fun e g hg he t ht => by
    rw [outward_of_arc_eq he.1 (γ := PlaneMarkedCurve.graphPath a g) he.2
      (PlaneMarkedCurve.contDiff_graphPath hg) ht, PlaneMarkedCurve.deriv_graphPath hg]
  have hray : ∀ x y : ℝ, x ≠ y → ¬SameRay ℝ (1 + (x : ℂ) * Complex.I) (1 + (y : ℂ) * Complex.I) :=
    fun x y hxy h => hxy (by
      have := congrArg Complex.im
        (PlaneMarkedCurve.eq_of_sameRay_of_re_eq_one (by simp) (by simp) h)
      simpa using this)
  have hspan : ∀ x y : ℝ, x ≠ y → Submodule.span ℝ {(1 + (x : ℂ) * Complex.I : ℂ)} ≠
      Submodule.span ℝ {(1 + (y : ℂ) * Complex.I : ℂ)} :=
    fun x y hxy h => hxy (by
      have := congrArg Complex.im
        (PlaneMarkedCurve.eq_of_span_eq_of_re_eq_one (by simp) (by simp) h)
      simpa using this)
  -- the two arcs at the parameter `t`, when they are at the same point
  have hpair : ∀ (p : ℂ) (t : ℝ), t ∈ Icc (0 : ℝ) 1 → c.toFun t = p → d.toFun t = p →
      (p ∈ M → ¬SameRay ℝ (c.outward t) (d.outward t)) ∧
      (p ∉ M → Submodule.span ℝ {c.outward t} ≠ Submodule.span ℝ {d.outward t}) := by
    intro p t ht hct hdt
    have hval : gc t = gd t := by
      rw [hc.2 t ht] at hct
      rw [hd.2 t ht, ← hct] at hdt
      exact ((PlaneMarkedCurve.graphPath_eq_iff (a := a)).1 hdt).2.symm
    have hder := h t ht hval
    rw [hout c gc hgc hc t ht, hout d gd hgd hd t ht]
    refine ⟨fun _ => ?_, fun hp => ?_⟩
    · by_cases h1 : t = 1
      · rw [if_pos h1, if_pos h1, sameRay_neg_iff]
        exact hray _ _ hder
      · rw [if_neg h1, if_neg h1]
        exact hray _ _ hder
    · have h1 : t ≠ 1 := fun h1 => hp (by
        rw [← hct, h1]; exact (c.2.2.2.2.2.1 hc.1).2)
      rw [if_neg h1, if_neg h1]
      exact hspan _ _ hder
  intro p
  have hpar : ∀ s ∈ multicurveStrands ({c, d} : Multiset (MarkedCurve 𝓘(ℝ, ℂ) ℂ M)) p,
      s.2 ∈ Icc (0 : ℝ) 1 ∧ s.2 = p.re - a := by
    intro s hs
    obtain ⟨hs1, hs2⟩ := hs
    rcases hmem s.1 with e | e
    · rw [e] at hs1 hs2
      rw [hc.1] at hs1
      refine ⟨hs1, ?_⟩
      rw [hc.2 _ hs1] at hs2
      have := congrArg Complex.re hs2
      simp at this
      linarith
    · rw [e] at hs1 hs2
      rw [hd.1] at hs1
      refine ⟨hs1, ?_⟩
      rw [hd.2 _ hs1] at hs2
      have := congrArg Complex.re hs2
      simp at this
      linarith
  have hinj : ∀ s ∈ multicurveStrands ({c, d} : Multiset (MarkedCurve 𝓘(ℝ, ℂ) ℂ M)) p,
      ∀ s' ∈ multicurveStrands ({c, d} : Multiset (MarkedCurve 𝓘(ℝ, ℂ) ℂ M)) p,
      (s.1 : MarkedCurve 𝓘(ℝ, ℂ) ℂ M) = s'.1 → s = s' := fun s hs s' hs' e =>
    (PlaneMarkedCurve.pair_eq_iff_of_nodup hnd s s').2
      ⟨e, by rw [(hpar s hs).2, (hpar s' hs').2]⟩
  refine ⟨fun s hs s' hs' hne => ?_, fun _ => ?_⟩
  · have ht := (hpar s hs).1
    have htt : s'.2 = s.2 := by rw [(hpar s hs).2, (hpar s' hs').2]
    have hs2 := hs.2
    have hs2' := hs'.2
    rw [htt] at hs2'
    rw [htt]
    rcases hmem s.1 with e | e <;> rcases hmem s'.1 with e' | e'
    · exact absurd (hinj s hs s' hs' (e.trans e'.symm)) hne
    · rw [e] at hs2 ⊢
      rw [e'] at hs2' ⊢
      exact hpair p s.2 ht hs2 hs2'
    · rw [e] at hs2 ⊢
      rw [e'] at hs2' ⊢
      have key := hpair p s.2 ht hs2' hs2
      exact ⟨fun hp h => key.1 hp h.symm, fun hp h => key.2 hp h.symm⟩
    · exact absurd (hinj s hs s' hs' (e.trans e'.symm)) hne
  · refine (Set.encard_le_encard_of_injOn (f := fun s => (s.1 : MarkedCurve 𝓘(ℝ, ℂ) ℂ M))
      (t := {c, d}) (fun s _ => ?_) fun s hs s' hs' e => hinj s hs s' hs' e).trans
      (Set.encard_pair hcd).le
    rcases hmem s.1 with e | e
    · exact Or.inl e
    · exact Or.inr e

/-- There is an arc which follows the graph over `[a, a + 1]` of a smooth function vanishing at
`0` and at `1`, when `a` and `a + 1` are marked and no marked point has its real part strictly
between them. -/
theorem exists_graphArc (M : Set ℂ) (a : ℝ) (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (g0 : g 0 = 0)
    (g1 : g 1 = 0) (ha : (a : ℂ) ∈ M) (ha1 : ((a + 1 : ℝ) : ℂ) ∈ M)
    (hM : ∀ z ∈ M, z.re ∉ Ioo a (a + 1)) :
    ∃ c : MarkedCurve 𝓘(ℝ, ℂ) ℂ M, c.loop = false ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      c.toFun t = ((a + t : ℝ) : ℂ) + ((g t : ℝ) : ℂ) * Complex.I :=
  ⟨PlaneMarkedCurve.graphArc M a g hg g0 g1 ha ha1 hM, rfl,
    fun _ ht => PlaneMarkedCurve.graphArc_toFun_of_mem ht⟩

/-- `0` is a marked point of the plane with the marked points `0` and `1`. -/
theorem zero_mem_pair : ((0 : ℝ) : ℂ) ∈ ({0, 1} : Set ℂ) := by simp

/-- `1` is a marked point of the plane with the marked points `0` and `1`. -/
theorem one_mem_pair : ((0 + 1 : ℝ) : ℂ) ∈ ({0, 1} : Set ℂ) := by simp

/-- No marked point of the plane with the marked points `0` and `1` has its real part strictly
between `0` and `1`. -/
theorem re_notMem_of_mem_pair : ∀ z ∈ ({0, 1} : Set ℂ), z.re ∉ Ioo (0 : ℝ) (0 + 1) := by
  rintro z (rfl | rfl) <;> simp

/-- The arc from `0` to `1` along the graph of a smooth function which vanishes at `0` and at
`1`, in the plane with the marked points `0` and `1`. -/
noncomputable def unitArc (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (g0 : g 0 = 0) (g1 : g 1 = 0) :
    MarkedCurve 𝓘(ℝ, ℂ) ℂ {0, 1} :=
  PlaneMarkedCurve.graphArc {0, 1} 0 g hg g0 g1 zero_mem_pair one_mem_pair re_notMem_of_mem_pair

/-- The arc `unitArc g` follows the graph of `g`. -/
theorem unitArc_spec (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (g0 : g 0 = 0) (g1 : g 1 = 0) :
    (unitArc g hg g0 g1).loop = false ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      (unitArc g hg g0 g1).toFun t = ((0 + t : ℝ) : ℂ) + ((g t : ℝ) : ℂ) * Complex.I :=
  ⟨rfl, fun _ ht => PlaneMarkedCurve.graphArc_toFun_of_mem ht⟩

/-- The derivative of `t ↦ t (1 - t)`. -/
theorem deriv_mul_one_sub (x : ℝ) : deriv (fun t : ℝ => t * (1 - t)) x = 1 - 2 * x := by
  have h : HasDerivAt (fun t : ℝ => t * (1 - t)) (1 * (1 - x) + x * -1) x :=
    (hasDerivAt_id x).mul ((hasDerivAt_id x).const_sub 1)
  rw [h.deriv]
  ring

/-- The derivative of `t ↦ t² (1 - t)`. -/
theorem deriv_sq_mul_one_sub (x : ℝ) :
    deriv (fun t : ℝ => t ^ 2 * (1 - t)) x = 2 * x - 3 * x ^ 2 := by
  have h : HasDerivAt (fun t : ℝ => t ^ 2 * (1 - t))
      (((2 : ℕ) : ℝ) * x ^ (2 - 1) * 1 * (1 - x) + x ^ 2 * -1) x :=
    ((hasDerivAt_id x).pow 2).mul ((hasDerivAt_id x).const_sub 1)
  rw [h.deriv]
  norm_num
  ring

/-- **Two arcs with the same ends.** In the plane with the marked points `0` and `1`, the
segment from `0` to `1` and the arc `t ↦ t + t(1 - t) i` above it form a simple multicurve:
they meet only at `0` and at `1`, which they leave along different rays. -/
theorem exists_isSimpleMulticurve_two_arcs :
    ∃ c d : MarkedCurve 𝓘(ℝ, ℂ) ℂ {0, 1}, c.loop = false ∧ d.loop = false ∧
      (∀ t ∈ Icc (0 : ℝ) 1, c.toFun t = (t : ℂ)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, d.toFun t = (t : ℂ) + ((t * (1 - t) : ℝ) : ℂ) * Complex.I) ∧
      IsSimpleMulticurve {c, d} := by
  have hg : ContDiff ℝ ∞ fun t : ℝ => t * (1 - t) := by fun_prop
  refine ⟨unitArc (fun _ => 0) contDiff_const rfl rfl,
    unitArc (fun t => t * (1 - t)) hg (by simp) (by simp), rfl, rfl, fun t ht => ?_,
    fun t ht => ?_, ?_⟩
  · rw [(unitArc_spec _ _ _ _).2 t ht]; simp
  · rw [(unitArc_spec _ _ _ _).2 t ht]; simp
  · refine isSimpleMulticurve_pair_of_graphs contDiff_const hg (unitArc_spec _ _ _ _)
      (unitArc_spec _ _ _ _) (fun t ht => ?_) ?_ ?_
    · exact (mul_pos ht.1 (by linarith [ht.2])).ne
    · rw [deriv_mul_one_sub]; norm_num
    · rw [deriv_mul_one_sub]; norm_num

/-- **The same ray at a marked point.** In the plane with the marked points `0` and `1`, the
segment from `0` to `1` and the arc `t ↦ t + t²(1 - t) i`, which meets it only at `0` and at
`1` but is tangent to it at `0`, do not form a simple multicurve: the two arcs leave the marked
point `0` along the same ray. -/
theorem exists_not_isSimpleMulticurve_tangent_arcs :
    ∃ c d : MarkedCurve 𝓘(ℝ, ℂ) ℂ {0, 1}, c.loop = false ∧ d.loop = false ∧
      (∀ t ∈ Icc (0 : ℝ) 1, c.toFun t = (t : ℂ)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, d.toFun t = (t : ℂ) + ((t ^ 2 * (1 - t) : ℝ) : ℂ) * Complex.I) ∧
      ¬IsSimpleMulticurve {c, d} := by
  have hg : ContDiff ℝ ∞ fun t : ℝ => t ^ 2 * (1 - t) := by fun_prop
  refine ⟨unitArc (fun _ => 0) contDiff_const rfl rfl,
    unitArc (fun t => t ^ 2 * (1 - t)) hg (by simp) (by simp), rfl, rfl, fun t ht => ?_,
    fun t ht => ?_, fun h => ?_⟩
  · rw [(unitArc_spec _ _ _ _).2 t ht]; simp
  · rw [(unitArc_spec _ _ _ _).2 t ht]; simp
  · have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    have hne : unitArc (fun _ => 0) contDiff_const rfl rfl ≠
        unitArc (fun t => t ^ 2 * (1 - t)) hg (by simp) (by simp) := fun e => by
      have e1 := PlaneMarkedCurve.graphArc_injective e (t := 1 / 2) ⟨by norm_num, by norm_num⟩
      norm_num at e1
    have key := ((isSimpleMulticurve_iff _).1 h).2.1 _ (Multiset.mem_cons_self _ _) _
      (Multiset.mem_cons_of_mem (Multiset.mem_singleton_self _)) 0 h0 0 h0
      (by rw [(unitArc_spec _ _ _ _).2 0 h0, (unitArc_spec _ _ _ _).2 0 h0]; simp)
      (Or.inl hne)
    apply key.2
    rw [outward_of_arc_eq (unitArc_spec _ _ _ _).1 (γ := PlaneMarkedCurve.graphPath 0 _)
        (unitArc_spec _ _ _ _).2 (PlaneMarkedCurve.contDiff_graphPath contDiff_const) h0,
      outward_of_arc_eq (unitArc_spec _ _ _ _).1 (γ := PlaneMarkedCurve.graphPath 0 _)
        (unitArc_spec _ _ _ _).2 (PlaneMarkedCurve.contDiff_graphPath hg) h0,
      PlaneMarkedCurve.deriv_graphPath contDiff_const, PlaneMarkedCurve.deriv_graphPath hg,
      deriv_sq_mul_one_sub]
    simp only [deriv_const, zero_ne_one, if_false]
    norm_num
    exact SameRay.refl _

/-- The derivative of `t ↦ t (1 - t) (1 - 2 t)`. -/
theorem deriv_mul_one_sub_mul (x : ℝ) :
    deriv (fun t : ℝ => t * (1 - t) * (1 - 2 * t)) x = 1 - 6 * x + 6 * x ^ 2 := by
  have h : HasDerivAt (fun t : ℝ => t * (1 - t) * (1 - 2 * t))
      ((1 * (1 - x) + x * -1) * (1 - 2 * x) + x * (1 - x) * -(2 * 1)) x :=
    ((hasDerivAt_id x).mul ((hasDerivAt_id x).const_sub 1)).mul
      (((hasDerivAt_id x).const_mul 2).const_sub 1)
  rw [h.deriv]
  ring

/-- **A crossing.** In the plane with the marked points `0` and `1`, the segment from `0` to
`1` and the arc `t ↦ t + t(1 - t)(1 - 2t) i`, which crosses it at the point `1/2`, form a
transverse multicurve which is not simple. -/
theorem exists_isTransverseMulticurve_not_isSimpleMulticurve :
    ∃ c d : MarkedCurve 𝓘(ℝ, ℂ) ℂ {0, 1}, c.loop = false ∧ d.loop = false ∧
      (∀ t ∈ Icc (0 : ℝ) 1, c.toFun t = (t : ℂ)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        d.toFun t = (t : ℂ) + ((t * (1 - t) * (1 - 2 * t) : ℝ) : ℂ) * Complex.I) ∧
      IsTransverseMulticurve {c, d} ∧ ¬IsSimpleMulticurve {c, d} := by
  have hg : ContDiff ℝ ∞ fun t : ℝ => t * (1 - t) * (1 - 2 * t) := by fun_prop
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hne : unitArc (fun _ => 0) contDiff_const rfl rfl ≠
      unitArc (fun t => t * (1 - t) * (1 - 2 * t)) hg (by simp) (by norm_num) := fun e => by
    have e1 := PlaneMarkedCurve.graphArc_injective e (t := 1 / 4) ⟨by norm_num, by norm_num⟩
    norm_num at e1
  refine ⟨unitArc (fun _ => 0) contDiff_const rfl rfl,
    unitArc (fun t => t * (1 - t) * (1 - 2 * t)) hg (by simp) (by norm_num), rfl, rfl,
    fun t ht => ?_, fun t ht => ?_, ?_, fun h => ?_⟩
  · rw [(unitArc_spec _ _ _ _).2 t ht]; simp
  · rw [(unitArc_spec _ _ _ _).2 t ht]; simp
  · refine isTransverseMulticurve_pair_of_graphs contDiff_const hg (unitArc_spec _ _ _ _)
      (unitArc_spec _ _ _ _) hne fun t _ ht => ?_
    rw [deriv_mul_one_sub_mul, deriv_const]
    rcases mul_eq_zero.1 ht.symm with h1 | h1
    · rcases mul_eq_zero.1 h1 with h2 | h2
      · rw [h2]; norm_num
      · rw [show t = 1 by linarith]; norm_num
    · rw [show t = 1 / 2 by linarith]; norm_num
  · have key := ((isSimpleMulticurve_iff _).1 h).2.1 _ (Multiset.mem_cons_self _ _) _
      (Multiset.mem_cons_of_mem (Multiset.mem_singleton_self _)) (1 / 2) hhalf (1 / 2) hhalf
      (by rw [(unitArc_spec _ _ _ _).2 _ hhalf, (unitArc_spec _ _ _ _).2 _ hhalf]; norm_num)
      (Or.inl hne)
    have h1 := key.1
    rw [(unitArc_spec _ _ _ _).2 _ hhalf] at h1
    rcases h1 with h1 | h1
    · have := congrArg Complex.re h1
      norm_num at this
    · have := congrArg Complex.re h1
      norm_num at this

open Classical in
/-- Two arcs which follow graphs of smooth functions over the adjacent intervals `[a, a + 1]`
and `[a + 1, a + 2]` form a simple multicurve: they meet only at the marked point `a + 1`,
which they leave along different rays, one to the left and one to the right. -/
theorem isSimpleMulticurve_pair_of_adjacent_graphs {a : ℝ} {c d : MarkedCurve 𝓘(ℝ, ℂ) ℂ M}
    {gc gd : ℝ → ℝ} (hgc : ContDiff ℝ ∞ gc) (hgd : ContDiff ℝ ∞ gd)
    (hc : c.loop = false ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      c.toFun t = ((a + t : ℝ) : ℂ) + ((gc t : ℝ) : ℂ) * Complex.I)
    (hd : d.loop = false ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      d.toFun t = ((a + 1 + t : ℝ) : ℂ) + ((gd t : ℝ) : ℂ) * Complex.I) :
    IsSimpleMulticurve {c, d} := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hcd : c ≠ d := fun e => by
    have e1 := hc.2 0 h0
    rw [e, hd.2 0 h0] at e1
    have := congrArg Complex.re e1
    simp at this
  have hmem : ∀ e ∈ ({c, d} : Multiset (MarkedCurve 𝓘(ℝ, ℂ) ℂ M)), e = c ∨ e = d :=
    fun e he => by simpa using he
  have hre : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → (c.toFun t).re = a + t := fun ht => by
    rw [hc.2 _ ht]; simp
  have hre' : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → (d.toFun t).re = a + 1 + t := fun ht => by
    rw [hd.2 _ ht]; simp
  have houtc : c.outward 1 = -(1 + ((deriv gc 1 : ℝ) : ℂ) * Complex.I) := by
    rw [outward_of_arc_eq hc.1 (γ := PlaneMarkedCurve.graphPath a gc) hc.2
      (PlaneMarkedCurve.contDiff_graphPath hgc) h1, PlaneMarkedCurve.deriv_graphPath hgc,
      if_pos rfl]
  have houtd : d.outward 0 = 1 + ((deriv gd 0 : ℝ) : ℂ) * Complex.I := by
    rw [outward_of_arc_eq hd.1 (γ := PlaneMarkedCurve.graphPath (a + 1) gd) hd.2
      (PlaneMarkedCurve.contDiff_graphPath hgd) h0, PlaneMarkedCurve.deriv_graphPath hgd,
      if_neg zero_ne_one]
  have hray : ¬SameRay ℝ (d.outward 0) (c.outward 1) := by
    rw [houtc, houtd]
    exact PlaneMarkedCurve.not_sameRay_of_re_pos_of_re_neg (by simp) (by simp)
  rw [isSimpleMulticurve_iff]
  refine ⟨Multiset.nodup_cons.2 ⟨by simpa using hcd, Multiset.nodup_singleton d⟩, ?_, ?_⟩
  · intro e he f hf t ht u hu heq hne
    rcases hmem e he with rfl | rfl <;> rcases hmem f hf with rfl | rfl
    · rw [hc.1] at ht hu
      have := congrArg Complex.re heq
      rw [hre ht, hre hu] at this
      exact absurd (Or.resolve_left hne (fun h => h rfl)) (by simp; linarith)
    · rw [hc.1] at ht
      rw [hd.1] at hu
      have ht' : t ∈ Icc (0 : ℝ) 1 := ht
      have hu' : u ∈ Icc (0 : ℝ) 1 := hu
      have := congrArg Complex.re heq
      rw [hre ht, hre' hu] at this
      have e1 : t = 1 := by linarith [ht'.2, hu'.1]
      have e2 : u = 0 := by linarith [ht'.2, hu'.1]
      subst e1 e2
      exact ⟨(e.2.2.2.2.2.1 hc.1).2, fun h => hray h.symm⟩
    · rw [hd.1] at ht
      rw [hc.1] at hu
      have ht' : t ∈ Icc (0 : ℝ) 1 := ht
      have hu' : u ∈ Icc (0 : ℝ) 1 := hu
      have := congrArg Complex.re heq
      rw [hre' ht, hre hu] at this
      have e1 : u = 1 := by linarith [hu'.2, ht'.1]
      have e2 : t = 0 := by linarith [hu'.2, ht'.1]
      subst e1 e2
      exact ⟨(e.2.2.2.2.2.1 hd.1).1, hray⟩
    · rw [hd.1] at ht hu
      have := congrArg Complex.re heq
      rw [hre' ht, hre' hu] at this
      exact absurd (Or.resolve_left hne (fun h => h rfl)) (by simp; linarith)
  · intro e he
    rcases hmem e he with rfl | rfl
    · refine ⟨fun h => Bool.noConfusion (hc.1.symm.trans h.1), fun h => ?_⟩
      have := congrArg Complex.re h.2.2.1
      rw [hre h0, hre h1] at this
      simp at this
    · refine ⟨fun h => Bool.noConfusion (hd.1.symm.trans h.1), fun h => ?_⟩
      have := congrArg Complex.re h.2.2.1
      rw [hre' h0, hre' h1] at this
      simp at this

/-- **Opposite rays at a marked point.** In the plane with the marked points `0`, `1` and
`2`, the segment from `0` to `1` and the segment from `1` to `2` form a simple multicurve. At
the marked point `1` the two arcs have the same tangent line, but they leave `1` along
different rays, and this is what transversality asks at a marked point. -/
theorem exists_isSimpleMulticurve_adjacent_segments :
    ∃ c d : MarkedCurve 𝓘(ℝ, ℂ) ℂ {0, 1, 2}, c.loop = false ∧ d.loop = false ∧
      (∀ t ∈ Icc (0 : ℝ) 1, c.toFun t = (t : ℂ)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, d.toFun t = 1 + (t : ℂ)) ∧ IsSimpleMulticurve {c, d} := by
  obtain ⟨c, hc⟩ := exists_graphArc {0, 1, 2} 0 (fun _ => 0) contDiff_const rfl rfl (by simp)
    (by simp) (by rintro z (rfl | rfl | rfl) <;> simp)
  obtain ⟨d, hd⟩ := exists_graphArc {0, 1, 2} 1 (fun _ => 0) contDiff_const rfl rfl (by simp)
    (by norm_num) (by rintro z (rfl | rfl | rfl) <;> norm_num)
  refine ⟨c, d, hc.1, hd.1, fun t ht => ?_, fun t ht => ?_,
    isSimpleMulticurve_pair_of_adjacent_graphs (a := 0) (gc := fun _ => 0) (gd := fun _ => 0)
      contDiff_const contDiff_const hc ⟨hd.1, fun t ht => ?_⟩⟩
  · rw [hc.2 t ht]; simp
  · rw [hd.2 t ht]; simp
  · rw [hd.2 t ht]; simp

section Circles

open PlaneMarkedCurve

variable {c : MarkedCurve 𝓘(ℝ, ℂ) ℂ M} {z : ℂ} {r : ℝ}

/-- There is a loop which follows the circle of centre `z` and radius `|r|`, when no marked
point lies on this circle. -/
theorem exists_circleLoop (M : Set ℂ) (z : ℂ) (r : ℝ) (hr : r ≠ 0) (hM : ∀ w ∈ M, ‖w - z‖ ≠ |r|) :
    ∃ c : MarkedCurve 𝓘(ℝ, ℂ) ℂ M, c.loop = true ∧ ∀ t : ℝ,
      c.toFun t = z + (r : ℂ) * Complex.exp (((2 * π * t : ℝ) : ℂ) * Complex.I) :=
  ⟨circleLoop M z r hr hM, rfl, fun _ => rfl⟩

/-- There is an arc which runs once around the circle of centre `z` and radius `|r|` from the
marked point `z + r` back to it, when no other marked point lies on this circle. -/
theorem exists_circleArc (M : Set ℂ) (z : ℂ) (r : ℝ) (hr : r ≠ 0) (h0 : z + r ∈ M)
    (hM : ∀ w ∈ M, ‖w - z‖ = |r| → w = z + r) :
    ∃ c : MarkedCurve 𝓘(ℝ, ℂ) ℂ M, c.loop = false ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      c.toFun t = z + (r : ℂ) * Complex.exp (((2 * π * t : ℝ) : ℂ) * Complex.I) :=
  ⟨circleArc M z r hr h0 hM, rfl, fun _ ht => arc_toFun_of_mem ht⟩

/-- A loop along a round circle which has no marked point on it or inside it is an unknot. -/
theorem isUnknot_of_circle (hl : c.loop = true) (h : ∀ t, c.toFun t = circlePath z r t)
    (hr : r ≠ 0) (hM : ∀ w ∈ M, |r| < ‖w - z‖) : c.IsUnknot := by
  have e : c.toFun = circlePath z r := funext h
  refine ⟨hl, e ▸ injOn_circlePath z hr, discMap z r, isEmbedding_discMap z hr, ?_, fun w hw => ?_⟩
  · rw [image_discMap_sphere z hr, e, range_circlePath z hr]
  · exact absurd (norm_discMap_sub_le z r w) (not_le.2 (hM _ hw))

/-- A loop along a round circle whose centre is a marked point is not an unknot. -/
theorem not_isUnknot_of_circle (h : ∀ t, c.toFun t = circlePath z r t) (hr : r ≠ 0)
    (hz : z ∈ M) : ¬c.IsUnknot := by
  rintro ⟨-, -, e, he, himg, hM⟩
  have e' : c.toFun = circlePath z r := funext h
  rw [e', range_circlePath z hr] at himg
  exact not_exists_disc_avoiding_centre z hr ⟨e, he, himg, fun w hw => hM w (hw ▸ hz)⟩

/-- An arc which runs once around a round circle with no other marked point on it or inside it
is a contractible arc. -/
theorem isContractibleArc_of_circle (hl : c.loop = false)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, c.toFun t = circlePath z r t) (hr : r ≠ 0)
    (hM : ∀ w ∈ M, ‖w - z‖ ≤ |r| → w = z + r) : c.IsContractibleArc := by
  have h0 := h 0 (left_mem_Icc.2 zero_le_one)
  have h1 := h 1 (right_mem_Icc.2 zero_le_one)
  refine ⟨hl, fun s hs t ht e => ?_, ?_, discMap z r, isEmbedding_discMap z hr, ?_, fun w hw => ?_⟩
  · rw [h s (Ioo_subset_Icc_self hs), h t (Ioo_subset_Icc_self ht)] at e
    exact injOn_circlePath z hr (Ioo_subset_Ico_self hs) (Ioo_subset_Ico_self ht) e
  · rw [h0, h1, circlePath_zero, circlePath_one]
  · rw [image_discMap_sphere z hr, range_toFun_of_arc_eq hl h, image_circlePath z hr]
  · rw [h0, circlePath_zero]
    exact hM _ hw (norm_discMap_sub_le z r w)

/-- An arc which runs once around a round circle whose centre is a marked point is not a
contractible arc. -/
theorem not_isContractibleArc_of_circle (hl : c.loop = false)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, c.toFun t = circlePath z r t) (hr : r ≠ 0) (hz : z ∈ M) :
    ¬c.IsContractibleArc := by
  rintro ⟨-, -, -, e, he, himg, hM⟩
  rw [range_toFun_of_arc_eq hl h, image_circlePath z hr] at himg
  refine not_exists_disc_avoiding_centre z hr ⟨e, he, himg, fun w hw => ?_⟩
  have h1 := hM w (hw ▸ hz)
  rw [h 0 (left_mem_Icc.2 zero_le_one), circlePath_zero, hw] at h1
  have h2 : (r : ℂ) = 0 := by linear_combination -h1
  exact hr (Complex.ofReal_eq_zero.1 h2)

/-- **An arc around a marked point.** An arc which runs once around a round circle whose centre
is a marked point is by itself a simple multicurve: its two ends are at one marked point, which
they leave along opposite rays, and it cuts out no disc without a marked point inside. -/
theorem isSimpleMulticurve_singleton_of_circle (hl : c.loop = false)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, c.toFun t = circlePath z r t) (hr : r ≠ 0) (hz : z ∈ M) :
    IsSimpleMulticurve {c} := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hv : deriv (circlePath z r) 1 = deriv (circlePath z r) 0 := by
    rw [deriv_circlePath, deriv_circlePath, mul_one, mul_zero, Circle.exp_two_pi, Circle.exp_zero]
  have hout0 : c.outward 0 = deriv (circlePath z r) 0 := by
    rw [outward_of_arc_eq hl h (contDiff_circlePath z r) h0, if_neg zero_ne_one]
  have hout1 : c.outward 1 = -deriv (circlePath z r) 0 := by
    rw [outward_of_arc_eq hl h (contDiff_circlePath z r) h1, if_pos rfl, hv]
  have hray : ¬SameRay ℝ (c.outward 0) (c.outward 1) := fun hs => by
    rw [hout0, hout1] at hs
    exact deriv_circlePath_ne_zero z hr 0 (eq_zero_of_sameRay_self_neg hs)
  have hends : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, c.toFun t = c.toFun u → t ≠ u →
      u ≠ 1 → t = 1 ∧ u = 0 := by
    intro t ht u hu e hne hu1
    have hu' : u ∈ Ico (0 : ℝ) 1 := ⟨hu.1, lt_of_le_of_ne hu.2 hu1⟩
    rw [h t ht, h u hu] at e
    have ht1 : t = 1 := by
      by_contra ht1
      exact hne (injOn_circlePath z hr ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩ hu' e)
    refine ⟨ht1, ?_⟩
    rw [ht1, circlePath_one, ← circlePath_zero] at e
    exact (injOn_circlePath z hr (left_mem_Ico.2 zero_lt_one) hu' e).symm
  rw [isSimpleMulticurve_iff]
  refine ⟨Multiset.nodup_singleton c, ?_, fun e he => ?_⟩
  · intro e he f hf t ht u hu heq hne
    rw [Multiset.mem_singleton] at he hf
    subst he hf
    rw [hl] at ht hu
    have htu : t ≠ u := Or.resolve_left hne (fun h => h rfl)
    by_cases hu1 : u = 1
    · have ht1 : t ≠ 1 := fun h => htu (h.trans hu1.symm)
      obtain ⟨rfl, rfl⟩ := hends u hu t ht heq.symm (Ne.symm htu) ht1
      exact ⟨(f.2.2.2.2.2.1 hl).1, hray⟩
    · obtain ⟨rfl, rfl⟩ := hends t ht u hu heq htu hu1
      exact ⟨(f.2.2.2.2.2.1 hl).2, fun hs => hray hs.symm⟩
  · rw [Multiset.mem_singleton] at he
    subst he
    exact ⟨fun hu => Bool.noConfusion (hl.symm.trans hu.1),
      not_isContractibleArc_of_circle hl h hr hz⟩

/-- **Concentric circles.** A collection of different loops along round circles with one centre,
which is a marked point, and with different radii is a simple multicurve: the loops are
disjoint, and none of them is an unknot because each goes around the marked point. -/
theorem isSimpleMulticurve_of_circles (X : Multiset (MarkedCurve 𝓘(ℝ, ℂ) ℂ M)) (hz : z ∈ M)
    (hX : ∀ c ∈ X, c.loop = true ∧ ∃ r : ℝ, r ≠ 0 ∧ ∀ t : ℝ,
      c.toFun t = z + (r : ℂ) * Complex.exp (((2 * π * t : ℝ) : ℂ) * Complex.I))
    (hnd : X.Nodup) (hr : ∀ c ∈ X, ∀ d ∈ X, c ≠ d → ‖c.toFun 0 - z‖ ≠ ‖d.toFun 0 - z‖) :
    IsSimpleMulticurve X := by
  rw [isSimpleMulticurve_iff]
  refine ⟨hnd, ?_, fun c hc => ?_⟩
  · intro c hc d hd t ht u hu heq hne
    exfalso
    obtain ⟨hcl, r, hr0, hc'⟩ := hX c hc
    obtain ⟨hdl, r', hr0', hd'⟩ := hX d hd
    have hc'' : ∀ t, c.toFun t = circlePath z r t := hc'
    have hd'' : ∀ t, d.toFun t = circlePath z r' t := hd'
    have hcd : c = d := by
      by_contra hcd
      refine hr c hc d hd hcd ?_
      rw [hc'' 0, hd'' 0, norm_circlePath_sub, norm_circlePath_sub,
        ← norm_circlePath_sub z r t, ← norm_circlePath_sub z r' u, ← hc'' t, ← hd'' u, heq]
    subst hcd
    rw [hcl] at ht hu
    rw [hc'' t, hc'' u] at heq
    exact Or.resolve_left hne (fun h => h rfl) (injOn_circlePath z hr0 ht hu heq)
  · obtain ⟨hcl, r, hr0, hc'⟩ := hX c hc
    exact ⟨not_isUnknot_of_circle (r := r) hc' hr0 hz,
      fun h => Bool.noConfusion (hcl.symm.trans h.1)⟩

/-- **An unknot.** In the plane with the marked point `0`, the loop along the circle of centre
`3` and radius `1` is an unknot: it bounds a round disc without marked point. By itself it is
not a simple multicurve. -/
theorem exists_isUnknot_not_isSimpleMulticurve :
    ∃ c : MarkedCurve 𝓘(ℝ, ℂ) ℂ {0}, c.loop = true ∧
      (∀ t : ℝ, c.toFun t = 3 + Complex.exp (((2 * π * t : ℝ) : ℂ) * Complex.I)) ∧
      c.IsUnknot ∧ ¬IsSimpleMulticurve {c} := by
  obtain ⟨c, hl, h⟩ := exists_circleLoop {0} 3 1 one_ne_zero (by
    rintro w rfl; norm_num)
  have hu : c.IsUnknot := isUnknot_of_circle hl h one_ne_zero (by
    rintro w rfl; norm_num)
  refine ⟨c, hl, fun t => ?_, hu, fun hs => ?_⟩
  · rw [h t]; simp
  · exact (((isSimpleMulticurve_iff _).1 hs).2.2 c (Multiset.mem_singleton_self c)).1 hu

/-- **A loop around a marked point.** In the plane with the marked point `0`, the loop along
the unit circle is by itself a simple multicurve: it does not cross itself, and it is not an
unknot because every disc which it bounds contains the marked point. -/
theorem exists_isSimpleMulticurve_loop :
    ∃ c : MarkedCurve 𝓘(ℝ, ℂ) ℂ {0}, c.loop = true ∧
      (∀ t : ℝ, c.toFun t = Complex.exp (((2 * π * t : ℝ) : ℂ) * Complex.I)) ∧
      IsSimpleMulticurve {c} := by
  obtain ⟨c, hl, h⟩ := exists_circleLoop {0} 0 1 one_ne_zero (by
    rintro w rfl; norm_num)
  refine ⟨c, hl, fun t => ?_, ?_⟩
  · rw [h t]; simp
  · refine isSimpleMulticurve_of_circles (z := 0) {c} rfl (fun d hd => ?_)
      (Multiset.nodup_singleton c) fun d hd e he hde => ?_
    · rw [Multiset.mem_singleton.1 hd]
      exact ⟨hl, 1, one_ne_zero, h⟩
    · rw [Multiset.mem_singleton.1 hd, Multiset.mem_singleton.1 he] at hde
      exact absurd rfl hde

/-- **A contractible arc.** In the plane with the marked point `0`, the arc `t ↦ 1 - e^{2πit}`,
which runs once around the circle of centre `1` and radius `1` from `0` back to `0`, is a
contractible arc: it cuts out a round disc with no other marked point. By itself it is not a
simple multicurve. -/
theorem exists_isContractibleArc_not_isSimpleMulticurve :
    ∃ c : MarkedCurve 𝓘(ℝ, ℂ) ℂ {0}, c.loop = false ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        c.toFun t = 1 - Complex.exp (((2 * π * t : ℝ) : ℂ) * Complex.I)) ∧
      c.IsContractibleArc ∧ ¬IsSimpleMulticurve {c} := by
  obtain ⟨c, hl, h⟩ := exists_circleArc {0} 1 (-1) (by norm_num) (by simp) (by
    rintro w rfl _; simp)
  have hu : c.IsContractibleArc := isContractibleArc_of_circle hl h (by norm_num) (by
    rintro w rfl _; simp)
  refine ⟨c, hl, fun t ht => ?_, hu, fun hs => ?_⟩
  · rw [h t ht]; push_cast; ring
  · exact (((isSimpleMulticurve_iff _).1 hs).2.2 c (Multiset.mem_singleton_self c)).2 hu

/-- **The same arc around a second marked point.** In the plane with the marked points `0` and
`1`, the arc `t ↦ 1 - e^{2πit}` from `0` back to `0` goes around the marked point `1`, so it
cuts out no disc without a marked point inside, and by itself it is a simple multicurve. Its
two ends leave the marked point `0` along opposite rays. -/
theorem exists_isSimpleMulticurve_arc_around_marked_point :
    ∃ c : MarkedCurve 𝓘(ℝ, ℂ) ℂ {0, 1}, c.loop = false ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        c.toFun t = 1 - Complex.exp (((2 * π * t : ℝ) : ℂ) * Complex.I)) ∧
      IsSimpleMulticurve {c} := by
  obtain ⟨c, hl, h⟩ := exists_circleArc {0, 1} 1 (-1) (by norm_num) (by simp) (by
    rintro w (rfl | rfl) hw
    · simp
    · norm_num at hw)
  refine ⟨c, hl, fun t ht => ?_, isSimpleMulticurve_singleton_of_circle hl h (by norm_num)
    (by simp)⟩
  rw [h t ht]; push_cast; ring

end Circles

section Classes

open PlaneMarkedCurve

/-- **Two multicurves of one class.** In the plane with the marked points `0` and `1`, the
segment from `0` to `1` and the arc `t ↦ t + t(1 - t) i` are different curves, each of them is
by itself a simple multicurve, and the two simple multicurves have the same class: the arcs are
homotopic. -/
theorem exists_mk_eq_mk_of_ne :
    ∃ c d : MarkedCurve 𝓘(ℝ, ℂ) ℂ {0, 1}, c.loop = false ∧ d.loop = false ∧
      (∀ t ∈ Icc (0 : ℝ) 1, c.toFun t = (t : ℂ)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, d.toFun t = (t : ℂ) + ((t * (1 - t) : ℝ) : ℂ) * Complex.I) ∧
      c ≠ d ∧ ∃ (hc : IsSimpleMulticurve {c}) (hd : IsSimpleMulticurve {d}),
        SimpleMulticurveClass.mk {c} hc = SimpleMulticurveClass.mk {d} hd := by
  have hg : ContDiff ℝ ∞ fun t : ℝ => t * (1 - t) := by fun_prop
  have hpair : IsSimpleMulticurve {unitArc (fun _ => 0) contDiff_const rfl rfl,
      unitArc (fun t => t * (1 - t)) hg (by simp) (by simp)} := by
    refine isSimpleMulticurve_pair_of_graphs contDiff_const hg (unitArc_spec _ _ _ _)
      (unitArc_spec _ _ _ _) (fun t ht => ?_) ?_ ?_
    · exact (mul_pos ht.1 (by linarith [ht.2])).ne
    · rw [deriv_mul_one_sub]; norm_num
    · rw [deriv_mul_one_sub]; norm_num
  have hc := isSimpleMulticurve_of_le
    (Multiset.singleton_le.2 (Multiset.mem_cons_self _ _)) hpair
  have hd := isSimpleMulticurve_of_le (Multiset.singleton_le.2
    (Multiset.mem_cons_of_mem (Multiset.mem_singleton_self _))) hpair
  refine ⟨unitArc (fun _ => 0) contDiff_const rfl rfl,
    unitArc (fun t => t * (1 - t)) hg (by simp) (by simp), rfl, rfl, fun t ht => ?_,
    fun t ht => ?_, fun e => ?_, hc, hd,
    mk_eq_mk_of_homotopicMulticurves hc hd
      ((HomotopicMulticurvesSanity.homotopicMulticurves_singleton_iff _ _).2 graphArc_homotopic)⟩
  · rw [(unitArc_spec _ _ _ _).2 t ht]; simp
  · rw [(unitArc_spec _ _ _ _).2 t ht]; simp
  · have e1 := graphArc_injective e (t := 1 / 2) ⟨by norm_num, by norm_num⟩
    norm_num at e1

/-- **Two different classes.** In the plane with the marked points `0`, `1` and `2`, the segment
from `0` to `1` and the segment from `1` to `2` are simple multicurves with different classes:
the marked points at the ends of the arcs of a multicurve are the same for the whole class. -/
theorem exists_mk_ne_mk :
    ∃ c d : MarkedCurve 𝓘(ℝ, ℂ) ℂ {0, 1, 2}, c.loop = false ∧ d.loop = false ∧
      (∀ t ∈ Icc (0 : ℝ) 1, c.toFun t = (t : ℂ)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, d.toFun t = 1 + (t : ℂ)) ∧
      ∃ (hc : IsSimpleMulticurve {c}) (hd : IsSimpleMulticurve {d}),
        SimpleMulticurveClass.mk {c} hc ≠ SimpleMulticurveClass.mk {d} hd := by
  obtain ⟨c, hcl, hc⟩ := exists_graphArc {0, 1, 2} 0 (fun _ => 0) contDiff_const rfl rfl
    (by simp) (by simp) (by rintro z (rfl | rfl | rfl) <;> simp)
  obtain ⟨d, hdl, hd⟩ := exists_graphArc {0, 1, 2} 1 (fun _ => 0) contDiff_const rfl rfl
    (by simp) (by norm_num) (by rintro z (rfl | rfl | rfl) <;> norm_num)
  have hc' : ∀ t ∈ Icc (0 : ℝ) 1, c.toFun t = (t : ℂ) := fun t ht => by rw [hc t ht]; simp
  have hd' : ∀ t ∈ Icc (0 : ℝ) 1, d.toFun t = 1 + (t : ℂ) := fun t ht => by rw [hd t ht]; simp
  have hpair : IsSimpleMulticurve {c, d} :=
    isSimpleMulticurve_pair_of_adjacent_graphs (a := 0) (gc := fun _ => 0) (gd := fun _ => 0)
      contDiff_const contDiff_const ⟨hcl, hc⟩ ⟨hdl, fun t ht => by rw [hd t ht]; simp⟩
  have hsc := isSimpleMulticurve_of_le
    (Multiset.singleton_le.2 (Multiset.mem_cons_self _ _)) hpair
  have hsd := isSimpleMulticurve_of_le (Multiset.singleton_le.2
    (Multiset.mem_cons_of_mem (Multiset.mem_singleton_self _))) hpair
  refine ⟨c, d, hcl, hdl, hc', hd', hsc, hsd, fun e => ?_⟩
  have h1 := marked_eq_of_mk_eq hsc hsd e
  have h0 : (0 : ℂ) ∈ {p | p ∈ ({0, 1, 2} : Set ℂ) ∧
      ∃ e ∈ ({c} : Multiset (MarkedCurve 𝓘(ℝ, ℂ) ℂ {0, 1, 2})), p ∈ range e.toFun} :=
    ⟨by simp, c, Multiset.mem_singleton_self c, 0, by
      rw [hc' 0 (left_mem_Icc.2 zero_le_one)]; simp⟩
  rw [h1] at h0
  obtain ⟨-, e, he, h2⟩ := h0
  rw [Multiset.mem_singleton.1 he, range_toFun_of_arc_eq hdl hd'] at h2
  obtain ⟨t, ht, h3⟩ := h2
  have := congrArg Complex.re h3
  simp at this
  linarith [ht.1]

/-- **A multicurve and the same multicurve run backwards.** In the plane with the marked points
`0` and `1`, the segment from `0` to `1` and the segment from `1` to `0` are different curves,
and as simple multicurves they have the same class: a class has no orientation. -/
theorem exists_mk_eq_mk_reverse :
    ∃ c d : MarkedCurve 𝓘(ℝ, ℂ) ℂ {0, 1}, c.loop = false ∧ d.loop = false ∧
      (∀ t ∈ Icc (0 : ℝ) 1, c.toFun t = (t : ℂ)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, d.toFun t = 1 - (t : ℂ)) ∧
      c ≠ d ∧ ∃ (hc : IsSimpleMulticurve {c}) (hd : IsSimpleMulticurve {d}),
        SimpleMulticurveClass.mk {c} hc = SimpleMulticurveClass.mk {d} hd := by
  have hγ : ContDiff ℝ ∞ fun t : ℝ => (t : ℂ) := Complex.ofRealCLM.contDiff
  have hγ' : ContDiff ℝ ∞ fun t : ℝ => ((1 - t : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.sub contDiff_id)
  have hder : ∀ t : ℝ, deriv (fun t : ℝ => (t : ℂ)) t ≠ 0 := fun t => by
    have h : HasDerivAt (fun t : ℝ => (t : ℂ)) ((1 : ℝ) : ℂ) t := (hasDerivAt_id t).ofReal_comp
    rw [h.deriv]; simp
  have hder' : ∀ t : ℝ, deriv (fun t : ℝ => ((1 - t : ℝ) : ℂ)) t ≠ 0 := fun t => by
    have h : HasDerivAt (fun t : ℝ => ((1 - t : ℝ) : ℂ)) ((-1 : ℝ) : ℂ) t :=
      ((hasDerivAt_id t).const_sub 1).ofReal_comp
    rw [h.deriv]; simp
  have hM : ∀ t ∈ Ioo (0 : ℝ) 1, (t : ℂ) ∉ ({0, 1} : Set ℂ) := fun t ht h => by
    rcases h with h | h
    · exact ht.1.ne' (Complex.ofReal_eq_zero.1 h)
    · exact ht.2.ne (Complex.ofReal_eq_one.1 h)
  have hM' : ∀ t ∈ Ioo (0 : ℝ) 1, ((1 - t : ℝ) : ℂ) ∉ ({0, 1} : Set ℂ) := fun t ht =>
    hM (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  let c : MarkedCurve 𝓘(ℝ, ℂ) ℂ {0, 1} :=
    arc {0, 1} (fun t : ℝ => (t : ℂ)) hγ (fun t _ => hder t) (by simp) (by simp) hM
  let d : MarkedCurve 𝓘(ℝ, ℂ) ℂ {0, 1} :=
    arc {0, 1} (fun t : ℝ => ((1 - t : ℝ) : ℂ)) hγ' (fun t _ => hder' t) (by simp) (by simp) hM'
  have hc : ∀ t ∈ Icc (0 : ℝ) 1, c.toFun t = (t : ℂ) := fun t ht => arc_toFun_of_mem ht
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, d.toFun t = 1 - (t : ℂ) := fun t ht => by
    rw [show d.toFun t = ((1 - t : ℝ) : ℂ) from arc_toFun_of_mem ht]; push_cast; ring
  have hsc : IsSimpleMulticurve {c} := isSimpleMulticurve_singleton_of_injOn rfl
    fun s hs t ht e => by
      rw [hc s hs, hc t ht] at e
      exact Complex.ofReal_injective e
  have hsd : IsSimpleMulticurve {d} := isSimpleMulticurve_singleton_of_injOn rfl
    fun s hs t ht e => by
      rw [hd s hs, hd t ht] at e
      have e' : (s : ℂ) = t := by linear_combination -e
      exact Complex.ofReal_injective e'
  refine ⟨c, d, rfl, rfl, hc, hd, fun e => ?_, hsc, hsd,
    mk_eq_mk_of_homotopicMulticurves hsc hsd
      ((HomotopicMulticurvesSanity.homotopicMulticurves_singleton_iff _ _).2 ?_)⟩
  · have e1 := congrArg (fun x => MarkedCurve.toFun x 0) e
    simp only [hc 0 (left_mem_Icc.2 zero_le_one), hd 0 (left_mem_Icc.2 zero_le_one)] at e1
    norm_num at e1
  · exact arc_homotopic_reverse (γ := fun t : ℝ => (t : ℂ))

/-- **Concentric circles.** In the plane with the marked point `0`, the loops along the circles
of centre `0` and radii `1` and `2` are different curves; each is by itself a simple multicurve,
the two have the same class, and together they form a simple multicurve with two curves, whose
class is a different one. -/
theorem exists_mk_eq_mk_circles :
    ∃ c d : MarkedCurve 𝓘(ℝ, ℂ) ℂ {0}, c.loop = true ∧ d.loop = true ∧
      (∀ t : ℝ, c.toFun t = Complex.exp (((2 * π * t : ℝ) : ℂ) * Complex.I)) ∧
      (∀ t : ℝ, d.toFun t = 2 * Complex.exp (((2 * π * t : ℝ) : ℂ) * Complex.I)) ∧
      c ≠ d ∧ ∃ (hc : IsSimpleMulticurve {c}) (hd : IsSimpleMulticurve {d})
        (hcd : IsSimpleMulticurve {c, d}),
        SimpleMulticurveClass.mk {c} hc = SimpleMulticurveClass.mk {d} hd ∧
        SimpleMulticurveClass.mk {c, d} hcd ≠ SimpleMulticurveClass.mk {c} hc := by
  have hM1 : ∀ w ∈ ({0} : Set ℂ), ‖w - 0‖ ≠ |(1 : ℝ)| := by rintro w rfl; norm_num
  have hM2 : ∀ w ∈ ({0} : Set ℂ), ‖w - 0‖ ≠ |(2 : ℝ)| := by rintro w rfl; norm_num
  let c : MarkedCurve 𝓘(ℝ, ℂ) ℂ {0} := circleLoop {0} 0 1 one_ne_zero hM1
  let d : MarkedCurve 𝓘(ℝ, ℂ) ℂ {0} := circleLoop {0} 0 2 two_ne_zero hM2
  have hc : ∀ t : ℝ, c.toFun t = circlePath 0 1 t := fun t => rfl
  have hd : ∀ t : ℝ, d.toFun t = circlePath 0 2 t := fun t => rfl
  have hne : c ≠ d := fun e => by
    have e1 := congrArg (fun x => ‖MarkedCurve.toFun x 0 - 0‖) e
    simp only [hc, hd, norm_circlePath_sub] at e1
    norm_num at e1
  have hcd : IsSimpleMulticurve {c, d} := by
    have hmem : ∀ e ∈ ({c, d} : Multiset (MarkedCurve 𝓘(ℝ, ℂ) ℂ {0})), e = c ∨ e = d :=
      fun e he => by simpa using he
    have h1 : ‖c.toFun 0 - 0‖ = 1 := by rw [hc 0, norm_circlePath_sub]; norm_num
    have h2 : ‖d.toFun 0 - 0‖ = 2 := by rw [hd 0, norm_circlePath_sub]; norm_num
    refine isSimpleMulticurve_of_circles (z := 0) {c, d} rfl (fun e he => ?_)
      (Multiset.nodup_cons.2 ⟨by simpa using hne, Multiset.nodup_singleton d⟩)
      fun e he f hf hef => ?_
    · rcases hmem e he with rfl | rfl
      · exact ⟨rfl, 1, one_ne_zero, hc⟩
      · exact ⟨rfl, 2, two_ne_zero, hd⟩
    · rcases hmem e he with rfl | rfl <;> rcases hmem f hf with rfl | rfl
      · exact absurd rfl hef
      · rw [h1, h2]; norm_num
      · rw [h1, h2]; norm_num
      · exact absurd rfl hef
  have hsc := isSimpleMulticurve_of_le
    (Multiset.singleton_le.2 (Multiset.mem_cons_self _ _)) hcd
  have hsd := isSimpleMulticurve_of_le (Multiset.singleton_le.2
    (Multiset.mem_cons_of_mem (Multiset.mem_singleton_self _))) hcd
  refine ⟨c, d, rfl, rfl, fun t => ?_, fun t => ?_, hne, hsc, hsd, hcd,
    mk_eq_mk_of_homotopicMulticurves hsc hsd
      ((HomotopicMulticurvesSanity.homotopicMulticurves_singleton_iff _ _).2 ?_), fun e => ?_⟩
  · rw [hc t]; simp [circlePath, Circle.coe_exp]
  · rw [hd t]; simp [circlePath, Circle.coe_exp]
  · refine circleLoop_homotopic (fun s hs => ?_) fun s hs w hw => ?_
    · nlinarith [hs.1, hs.2]
    · rw [hw, sub_zero, norm_zero]
      exact (abs_pos.2 (by nlinarith [hs.1, hs.2])).ne
  · have := card_eq_of_mk_eq hcd hsc e
    simp at this

/-- **Infinitely many classes.** In the plane with the marked point `0` the set of classes of
simple multicurves is infinite: for every `n` the circles of centre `0` and radii `1`, ..., `n`
form a simple multicurve, and the simple multicurves of one class have the same number of
curves. -/
theorem infinite_simpleMulticurveClass :
    Infinite (SimpleMulticurveClass 𝓘(ℝ, ℂ) ({0} : Set ℂ)) := by
  have hpos : ∀ k : ℕ, (0 : ℝ) < k + 1 := fun k => by positivity
  have hM : ∀ k : ℕ, ∀ w ∈ ({0} : Set ℂ), ‖w - 0‖ ≠ |(k + 1 : ℝ)| := by
    rintro k w rfl
    rw [sub_zero, norm_zero]
    exact (abs_pos.2 (hpos k).ne').ne
  let circ : ℕ → MarkedCurve 𝓘(ℝ, ℂ) ℂ {0} := fun k =>
    circleLoop {0} 0 (k + 1) (hpos k).ne' (hM k)
  have hnorm : ∀ k, ‖(circ k).toFun 0 - 0‖ = k + 1 := fun k => by
    rw [show (circ k).toFun 0 = circlePath 0 (k + 1) 0 from rfl, norm_circlePath_sub]
    exact abs_of_pos (hpos k)
  have hinj : Function.Injective circ := fun k l e => by
    have e1 := congrArg (fun c => ‖MarkedCurve.toFun c 0 - 0‖) e
    simp only [hnorm] at e1
    exact_mod_cast add_right_cancel e1
  have hX : ∀ n : ℕ, IsSimpleMulticurve ((Multiset.range n).map circ) := fun n => by
    refine isSimpleMulticurve_of_circles (z := 0) _ rfl (fun c hc => ?_)
      ((Multiset.nodup_range n).map hinj) fun c hc d hd hcd => ?_
    · obtain ⟨k, -, rfl⟩ := Multiset.mem_map.1 hc
      exact ⟨rfl, k + 1, (hpos k).ne', fun t => rfl⟩
    · obtain ⟨k, -, rfl⟩ := Multiset.mem_map.1 hc
      obtain ⟨l, -, rfl⟩ := Multiset.mem_map.1 hd
      rw [hnorm, hnorm]
      exact fun e => hcd (congrArg circ (by exact_mod_cast add_right_cancel e))
  refine Infinite.of_injective
    (fun n : ℕ => SimpleMulticurveClass.mk ((Multiset.range n).map circ) (hX n)) fun n m e => ?_
  have h1 := card_eq_of_mk_eq (hX n) (hX m) e
  simpa using h1

end Classes

end Plane

end Skein.SimpleMulticurveClassSanity
