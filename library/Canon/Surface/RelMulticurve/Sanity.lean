/-
Tests for relative multicurves and their isotopy classes.
-/
import Canon.Surface.RelMulticurve
import Canon.Lemmas.Surface.Curve
import Canon.Lemmas.Surface.AnnulusArcs
import Canon.Lemmas.MarkedSurface.Isotopy

/-!
# Tests for relative multicurves

General properties of `Surface.IsRelMulticurve` and `Surface.RelMulticurveClass`, and examples on
the annulus `Circle × [0, 1]`, whose boundary consists of the circles at heights `0` and `1`.

* The end points are the points of the relative multicurve on the boundary; they are finitely
  many, an even number, and there are none on a surface without boundary.  Without end points
  the relative multicurves are the multicurves that miss the boundary.
* An isotopy that fixes the boundary carries relative multicurves to relative multicurves with
  the same end points; a class consists of the relative multicurves to which one of its members
  is carried by such an isotopy, and the members of a class join the same end points.
* On the annulus: an arc with both ends on the outer circle, alone or with the core circle, is
  a relative multicurve; an arc inside the boundary is not, nor is the core circle with a radial
  arc that crosses it, and neither is the unit circle of the plane, which bounds a disc.  A shear of the annulus that fixes the boundary carries a
  radial arc to another member of its class.  The two ways of joining four points of the outer circle by
  arcs next to that circle differ by a quarter turn of the annulus, which moves the boundary,
  and they lie in different classes.
-/

namespace Surface.RelMulticurveSanity

open Set Topology Surface.AnnulusArcs
open scoped Manifold unitInterval

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- The empty set is a relative multicurve without end points. -/
theorem isRelMulticurve_empty : IsRelMulticurve J (∅ : Set F) ∅ :=
  ⟨0, 0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun j => j.elim0, fun i => i.elim0,
    fun i => i.elim0, fun i => i.elim0, by simp, by ext; simp⟩

/-- Without end points, the relative multicurves are the multicurves that miss the boundary. -/
theorem isRelMulticurve_empty_iff {C : Set F} :
    IsRelMulticurve J ∅ C ↔ IsMulticurve C ∧ Disjoint C (J.boundary F) := by
  constructor
  · rintro ⟨n, m, c, γ, hc, -, hcc, -, -, rfl, hP⟩
    have hm : IsEmpty (Fin m) := ⟨fun j => by
      have : γ j 0 ∈ ({x | ∃ j, γ j 0 = x ∨ γ j 1 = x} : Set F) := ⟨j, Or.inl rfl⟩
      rw [← hP] at this
      exact this⟩
    have e : (⋃ j, range (γ j)) = ∅ := iUnion_of_empty _
    rw [e, union_empty]
    exact ⟨⟨n, c, fun i => ⟨(hc i).1, (hc i).2.1⟩, hcc, rfl⟩,
      disjoint_iUnion_left.2 fun i => (hc i).2.2⟩
  · rintro ⟨⟨n, c, hc, hcc, rfl⟩, hd⟩
    exact ⟨n, 0, c, Fin.elim0,
      fun i => ⟨(hc i).1, (hc i).2, hd.mono_left (subset_iUnion c i)⟩, fun j => j.elim0, hcc,
      fun i => i.elim0, fun i j => j.elim0, by simp, by ext; simp⟩

/-- The end points of a relative multicurve are its points on the boundary of the surface. -/
theorem inter_boundary_eq {P C : Set F} (h : IsRelMulticurve J P C) : C ∩ J.boundary F = P := by
  obtain ⟨n, m, c, γ, hc, hγ, -, -, -, rfl, rfl⟩ := h
  ext x
  constructor
  · rintro ⟨hx | hx, hb⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      exact absurd hb (disjoint_left.1 (hc i).2.2 hi)
    · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hx
      rcases ((hγ j).2 t).1 hb with rfl | rfl
      · exact ⟨j, Or.inl rfl⟩
      · exact ⟨j, Or.inr rfl⟩
  · rintro ⟨j, rfl | rfl⟩
    · exact ⟨Or.inr (mem_iUnion.2 ⟨j, mem_range_self _⟩), ((hγ j).2 0).2 (Or.inl rfl)⟩
    · exact ⟨Or.inr (mem_iUnion.2 ⟨j, mem_range_self _⟩), ((hγ j).2 1).2 (Or.inr rfl)⟩

/-- The end points of a relative multicurve lie on the boundary. -/
theorem ends_subset_boundary {P C : Set F} (h : IsRelMulticurve J P C) : P ⊆ J.boundary F := by
  rw [← inter_boundary_eq h]
  exact inter_subset_right

/-- A relative multicurve has an even number of end points. -/
theorem even_ncard_ends {P C : Set F} (h : IsRelMulticurve J P C) : P.Finite ∧ Even P.ncard := by
  obtain ⟨n, m, c, γ, -, hγ, -, hγγ, -, rfl, rfl⟩ := h
  have hP : {x | ∃ j, γ j 0 = x ∨ γ j 1 = x} = range (fun j => γ j 0) ∪ range fun j => γ j 1 := by
    ext x
    constructor
    · rintro ⟨j, h | h⟩
      · exact Or.inl ⟨j, h⟩
      · exact Or.inr ⟨j, h⟩
    · rintro (⟨j, h⟩ | ⟨j, h⟩)
      · exact ⟨j, Or.inl h⟩
      · exact ⟨j, Or.inr h⟩
  have hne : ∀ j j' (t t' : unitInterval), γ j t = γ j' t' → j = j' := by
    intro j j' t t' e
    by_contra hjj
    exact disjoint_left.1 (hγγ hjj) (mem_range_self t) (e ▸ mem_range_self t')
  have h0 : Function.Injective fun j => γ j 0 := fun j j' e => hne j j' 0 0 e
  have h1 : Function.Injective fun j => γ j 1 := fun j j' e => hne j j' 1 1 e
  have hd : Disjoint (range fun j => γ j 0) (range fun j => γ j 1) := by
    rw [disjoint_left]
    rintro _ ⟨j, rfl⟩ ⟨j', e⟩
    have hjj : j' = j := hne j' j 1 0 e
    subst hjj
    exact zero_ne_one ((hγ j').1.injective e).symm
  rw [hP]
  refine ⟨(finite_range _).union (finite_range _), ?_⟩
  rw [ncard_union_eq hd (finite_range _) (finite_range _), ← image_univ, ← image_univ,
    ncard_image_of_injective _ h0, ncard_image_of_injective _ h1]
  exact Even.add_self _

/-- A relative multicurve is compact. -/
theorem isCompact_of_isRelMulticurve {P C : Set F} (h : IsRelMulticurve J P C) : IsCompact C := by
  obtain ⟨n, m, c, γ, hc, hγ, -, -, -, rfl, -⟩ := h
  exact (isCompact_iUnion fun i => (hc i).1.isCompact).union
    (isCompact_iUnion fun j => isCompact_range (hγ j).1.continuous)

/-- On a surface without boundary a relative multicurve has no end points. -/
theorem ends_eq_empty_of_boundaryless [BoundarylessManifold J F] {P C : Set F}
    (h : IsRelMulticurve J P C) : P = ∅ := by
  have := ends_subset_boundary h
  rwa [ModelWithCorners.Boundaryless.boundary_eq_empty, subset_empty_iff] at this

/-- A single properly embedded arc is a relative multicurve; its end points are the two ends of
the arc. -/
theorem isRelMulticurve_range_arc {γ : unitInterval → F} (hγ : IsEmbedding γ)
    (hb : ∀ t, γ t ∈ J.boundary F ↔ t = 0 ∨ t = 1) :
    IsRelMulticurve J {γ 0, γ 1} (range γ) := by
  refine ⟨0, 1, Fin.elim0, fun _ => γ, fun i => i.elim0, fun _ => ⟨hγ, hb⟩, fun i => i.elim0,
    fun i j hij => absurd (Subsingleton.elim i j) hij, fun i => i.elim0,
    by rw [iUnion_of_empty, empty_union, iUnion_const], ?_⟩
  ext x
  simp only [mem_insert_iff, mem_singleton_iff, mem_ofPred_eq, exists_const, eq_comm]

/-- An isotopy of the surface that fixes the boundary carries a relative multicurve to a relative
multicurve with the same end points. -/
theorem isRelMulticurve_of_ambientIsotopic {P C C' : Set F} (h : IsRelMulticurve J P C)
    (hCC' : MarkedSurface.AmbientIsotopic (J.boundary F) C C') : IsRelMulticurve J P C' := by
  obtain ⟨n, m, c, γ, hc, hγ, hcc, hγγ, hcγ, rfl, rfl⟩ := h
  obtain ⟨g, -, -, hfix, rfl⟩ := hCC'
  have hb : ∀ x, g 1 x ∈ J.boundary F ↔ x ∈ J.boundary F := by
    intro x
    constructor
    · intro hx
      have : g 1 x = x := (g 1).injective (hfix 1 _ hx)
      rwa [this] at hx
    · intro hx
      rwa [hfix 1 x hx]
  refine ⟨n, m, fun i => g 1 '' c i, fun j => g 1 ∘ γ j, fun i => ⟨?_, ?_, ?_⟩, fun j => ⟨?_, ?_⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · exact (isSimpleClosedCurve_image_homeomorph (g 1) (c i)).2 (hc i).1
  · exact fun hd => (hc i).2.1 ((boundsDisk_image_homeomorph (g 1) (c i)).1 hd)
  · rw [disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ hx'
    exact disjoint_left.1 (hc i).2.2 hx ((hb x).1 hx')
  · exact (g 1).isEmbedding.comp (hγ j).1
  · exact fun t => (hb _).trans ((hγ j).2 t)
  · exact fun i i' hii => (disjoint_image_iff (g 1).injective).2 (hcc hii)
  · intro j j' hjj
    show Disjoint (range (g 1 ∘ γ j)) (range (g 1 ∘ γ j'))
    rw [range_comp, range_comp]
    exact (disjoint_image_iff (g 1).injective).2 (hγγ hjj)
  · intro i j
    rw [range_comp]
    exact (disjoint_image_iff (g 1).injective).2 (hcγ i j)
  · simp only [image_union, image_iUnion, range_comp]
  · ext x
    have e : ∀ j t, t = 0 ∨ t = 1 → g 1 (γ j t) = γ j t := fun j t ht =>
      hfix 1 _ (((hγ j).2 t).2 ht)
    simp only [mem_ofPred_eq, Function.comp_apply, e _ 0 (Or.inl rfl), e _ 1 (Or.inr rfl)]

/-- Isotopy fixing a set of points is an equivalence relation. -/
theorem equivalence_ambientIsotopic (M : Set F) :
    Equivalence (MarkedSurface.AmbientIsotopic M) :=
  ⟨fun K => MarkedSurface.exists_isotopy_refl M K, fun h => MarkedSurface.exists_isotopy_symm h,
    fun h h' => MarkedSurface.exists_isotopy_trans h h'⟩

/-- Two relative multicurves with the same end points have the same class exactly when an isotopy
that fixes the boundary carries one onto the other. -/
theorem mk_eq_mk_iff {P C C' : Set F} (h : IsRelMulticurve J P C) (h' : IsRelMulticurve J P C') :
    (Quot.mk _ ⟨C, h⟩ : RelMulticurveClass J P) = Quot.mk _ ⟨C', h'⟩ ↔
      MarkedSurface.AmbientIsotopic (J.boundary F) C C' := by
  constructor
  · intro e
    have hr : Equivalence fun C C' : {C : Set F // IsRelMulticurve J P C} =>
        MarkedSurface.AmbientIsotopic (J.boundary F) C.1 C'.1 :=
      ⟨fun C => (equivalence_ambientIsotopic _).refl C.1,
        fun h => (equivalence_ambientIsotopic _).symm h,
        fun h h' => (equivalence_ambientIsotopic _).trans h h'⟩
    exact (hr.eqvGen_iff).1 (Quot.eqvGen_exact e)
  · exact fun e => Quot.sound e

/-- Every class has a member, and its members are relative multicurves with the given end
points. -/
theorem exists_mem {P : Set F} (c : RelMulticurveClass J P) :
    ∃ C, C ∈ c ∧ IsRelMulticurve J P C := by
  induction c using Quot.ind with
  | _ C => exact ⟨C.1, ⟨C.2, rfl⟩, C.2⟩

/-- A member of a class is a relative multicurve with the given end points. -/
theorem isRelMulticurve_of_mem {P : Set F} {c : RelMulticurveClass J P} {C : Set F} (h : C ∈ c) :
    IsRelMulticurve J P C :=
  h.1

/-- A class consists of the sets onto which an isotopy that fixes the boundary carries a given
member. -/
theorem mem_iff_ambientIsotopic {P : Set F} {c : RelMulticurveClass J P} {C C' : Set F}
    (h : C ∈ c) : C' ∈ c ↔ MarkedSurface.AmbientIsotopic (J.boundary F) C C' := by
  obtain ⟨hC, rfl⟩ := h
  constructor
  · rintro ⟨hC', e⟩
    exact (mk_eq_mk_iff hC hC').1 e.symm
  · intro e
    have hC' := isRelMulticurve_of_ambientIsotopic hC e
    exact ⟨hC', ((mk_eq_mk_iff hC hC').2 e).symm⟩

/-- A relative multicurve lies in exactly one class. -/
theorem existsUnique_mem {P C : Set F} (h : IsRelMulticurve J P C) :
    ∃! c : RelMulticurveClass J P, C ∈ c :=
  ⟨Quot.mk _ ⟨C, h⟩, ⟨h, rfl⟩, fun _ hc => hc.2.symm⟩

/-- The class of the empty relative multicurve consists of the empty set alone. -/
theorem eq_empty_of_mem {c : RelMulticurveClass J (∅ : Set F)} {C : Set F} (h : ∅ ∈ c)
    (hC : C ∈ c) : C = ∅ := by
  obtain ⟨g, -, -, -, rfl⟩ := (mem_iff_ambientIsotopic h).1 hC
  exact image_empty _

/-- The members of a class join the same end points: if two end points lie in a connected part
of one member, they lie in a connected part of every member. -/
theorem exists_isPreconnected_of_mem {P : Set F} {c : RelMulticurveClass J P} {C C' : Set F}
    (hC : C ∈ c) (hC' : C' ∈ c) {p q : F} (hp : p ∈ P) (hq : q ∈ P) {S : Set F}
    (hS : IsPreconnected S) (hSC : S ⊆ C) (hpS : p ∈ S) (hqS : q ∈ S) :
    ∃ S' ⊆ C', IsPreconnected S' ∧ p ∈ S' ∧ q ∈ S' := by
  have hP := ends_subset_boundary (isRelMulticurve_of_mem hC)
  obtain ⟨g, -, -, hfix, rfl⟩ := (mem_iff_ambientIsotopic hC).1 hC'
  exact ⟨g 1 '' S, image_mono hSC, hS.image _ (g 1).continuous.continuousOn,
    ⟨p, hpS, hfix 1 p (hP hp)⟩, ⟨q, hqS, hfix 1 q (hP hq)⟩⟩

/-- Without end points, a class of relative multicurves determines an isotopy class of
multicurves of `Surface.MulticurveClass`: all its members are multicurves in that class. -/
theorem exists_multicurveClass (c : RelMulticurveClass J (∅ : Set F)) :
    ∃ c' : MulticurveClass F, ∀ C ∈ c, C ∈ c' := by
  obtain ⟨C₀, hC₀, h₀⟩ := exists_mem c
  have hm := (isRelMulticurve_empty_iff.1 h₀).1
  refine ⟨MulticurveClass.mk C₀ hm, fun C hC => ?_⟩
  have hm' := (isRelMulticurve_empty_iff.1 (isRelMulticurve_of_mem hC)).1
  refine ⟨hm', Quot.sound ?_⟩
  obtain ⟨g, hg, hg0, -, hg1⟩ := (mem_iff_ambientIsotopic hC).1 hC₀
  exact IsotopicB.of_ambientIsotopic ⟨g, hg, hg0, hg1⟩

end General

section Annulus

/-- An arc that leaves the outer circle of the annulus and comes back to it is a relative
multicurve whose end points are the two ends of the arc. -/
theorem isRelMulticurve_outerArc (w : Circle) :
    IsRelMulticurve ((𝓡 1).prod (𝓡∂ 1)) {(w, 1), (w * quarter, 1)} (range (outerArc w)) := by
  have h := isRelMulticurve_range_arc (J := (𝓡 1).prod (𝓡∂ 1)) (isEmbedding_outerArc w)
    (outerArc_mem_boundary_iff w)
  rwa [outerArc_zero, outerArc_one] at h

/-- The core circle of the annulus is a relative multicurve without end points. -/
theorem isRelMulticurve_core :
    IsRelMulticurve ((𝓡 1).prod (𝓡∂ 1)) ∅ {p : Circle × unitInterval | p.2 = half} :=
  isRelMulticurve_empty_iff.2 ⟨isMulticurve_circle_prod_level half, disjoint_core_boundary⟩

/-- The core circle of the annulus together with an arc that leaves the outer circle and comes
back to it: a relative multicurve with a closed curve and an arc. -/
theorem isRelMulticurve_core_union_outerArc (w : Circle) :
    IsRelMulticurve ((𝓡 1).prod (𝓡∂ 1)) {(w, 1), (w * quarter, 1)}
      ({p : Circle × unitInterval | p.2 = half} ∪ range (outerArc w)) := by
  refine ⟨1, 1, fun _ => {p | p.2 = half}, fun _ => outerArc w, fun _ => ⟨?_, ?_, ?_⟩,
    fun _ => ⟨isEmbedding_outerArc w, outerArc_mem_boundary_iff w⟩,
    fun i j hij => absurd (Subsingleton.elim i j) hij,
    fun i j hij => absurd (Subsingleton.elim i j) hij, fun _ _ => disjoint_core_outerArc w, ?_, ?_⟩
  · exact isSimpleClosedCurve_circle_prod_level half
  · exact fun h => not_isContractibleCurve_circle_prod_level half h.isContractibleCurve
  · exact disjoint_core_boundary
  · rw [iUnion_const, iUnion_const]
  · ext x
    simp only [mem_insert_iff, mem_singleton_iff, mem_ofPred_eq, exists_const, outerArc_zero,
      outerArc_one, eq_comm]

/-- Two arcs next to the outer circle of the annulus that join four points of it in pairs. -/
theorem isRelMulticurve_pairSet (w : Circle) :
    IsRelMulticurve ((𝓡 1).prod (𝓡∂ 1)) (ends w) (pairSet w) :=
  ⟨0, 2, Fin.elim0, pair w, fun i => i.elim0,
    fun j => ⟨isEmbedding_pair w j, pair_mem_boundary_iff w j⟩, fun i => i.elim0,
    pairwise_disjoint_pair w, fun i => i.elim0, by simp [iUnion_range_pair],
    (setOf_pair_ends w).symm⟩

/-- An arc that lies in the boundary of the annulus is not a relative multicurve, whatever the
end points. -/
theorem not_isRelMulticurve_rimArc (w : Circle) (P : Set (Circle × unitInterval)) :
    ¬ IsRelMulticurve ((𝓡 1).prod (𝓡∂ 1)) P (range (rimArc w)) := by
  intro h
  have hP : range (rimArc w) = P := by
    rw [← inter_boundary_eq h]
    exact (inter_eq_left.2 (range_subset_iff.2 (rimArc_mem_boundary w))).symm
  have hfin := (even_ncard_ends h).1
  rw [← hP] at hfin
  have : Infinite unitInterval := infinite_coe_iff.2 (Icc_infinite zero_lt_one)
  exact (infinite_range_of_injective (isEmbedding_rimArc w).injective) hfin

/-- The core circle of the annulus and a radial arc cross each other, so together they are not
a relative multicurve, whatever the end points: the arcs have to miss the closed curves. -/
theorem not_isRelMulticurve_core_union_radial (z : Circle) (P : Set (Circle × unitInterval)) :
    ¬ IsRelMulticurve ((𝓡 1).prod (𝓡∂ 1)) P
      ({p : Circle × unitInterval | p.2 = half} ∪ range (Prod.mk z)) := by
  rintro ⟨n, m, c, γ, hc, hγ, -, hγγ, hcγ, hC, -⟩
  set K : Set (Circle × unitInterval) := {p | p.2 = half}
  have hK : IsSimpleClosedCurve K := isSimpleClosedCurve_circle_prod_level half
  set C := K ∪ range (Prod.mk z : unitInterval → Circle × unitInterval) with hCdef
  have hconn : IsPreconnected C := hK.isConnected.isPreconnected.union (z, half)
    (show (z, half) ∈ K from rfl) (mem_range_self half)
    (isPreconnected_range (isEmbedding_prodMkRight z).continuous)
  have h0 : ((z, 0) : Circle × unitInterval) ∈ C := Or.inr (mem_range_self 0)
  obtain ⟨j, hj⟩ : ∃ j, ((z, 0) : Circle × unitInterval) ∈ range (γ j) := by
    rcases hC ▸ h0 with h | h
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact (disjoint_left.1 (hc i).2.2 hi ((radial_mem_boundary_iff z 0).2 (Or.inl rfl))).elim
    · exact mem_iUnion.1 h
  set B := (⋃ i, c i) ∪ ⋃ k : {k // k ≠ j}, range (γ k)
  have hAB : Disjoint (range (γ j)) B := by
    simp only [B, disjoint_union_right, disjoint_iUnion_right]
    exact ⟨fun i => (hcγ i j).symm, fun k => hγγ (Ne.symm k.2)⟩
  have hcover : C ⊆ range (γ j) ∪ B := by
    rw [hC]
    rintro x (hx | hx)
    · exact Or.inr (Or.inl hx)
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hx
      by_cases e : k = j
      · exact Or.inl (e ▸ hk)
      · exact Or.inr (Or.inr (mem_iUnion.2 ⟨⟨k, e⟩, hk⟩))
  have hsub : C ⊆ range (γ j) := by
    intro x hx
    refine (hcover hx).resolve_right fun hxB => ?_
    obtain ⟨y, -, hyA, hyB⟩ := isPreconnected_closed_iff.1 hconn _ _
      (isCompact_range (hγ j).1.continuous).isClosed
      ((isClosed_iUnion_of_finite fun i => (hc i).1.isCompact.isClosed).union
        (isClosed_iUnion_of_finite fun k : {k // k ≠ j} =>
          (isCompact_range (hγ k).1.continuous).isClosed))
      hcover ⟨_, h0, hj⟩ ⟨x, hx, hxB⟩
    exact disjoint_left.1 hAB hyA hyB
  have hKj : γ j '' (γ j ⁻¹' K) = K :=
    image_preimage_eq_of_subset fun x hx => hsub (Or.inl hx)
  have hS : IsPreconnected (γ j ⁻¹' K) := by
    rw [← (hγ j).1.isInducing.isPreconnected_image, hKj]
    exact hK.isConnected.isPreconnected
  obtain ⟨a, ha, b, hb, hab⟩ : ∃ a ∈ γ j ⁻¹' K, ∃ b ∈ γ j ⁻¹' K, a < b := by
    obtain ⟨a, ha, b, hb, hne⟩ : (γ j ⁻¹' K).Nontrivial :=
      (Set.Infinite.of_image (γ j) (hKj.symm ▸ hK.infinite)).nontrivial
    rcases lt_or_gt_of_ne hne with h | h
    exacts [⟨a, ha, b, hb, h⟩, ⟨b, hb, a, ha, h⟩]
  obtain ⟨u, hau, hub⟩ := exists_between hab
  have hu : u ∈ γ j ⁻¹' K := hS.Icc_subset ha hb ⟨hau.le, hub.le⟩
  have hdiff : IsPreconnected (γ j ⁻¹' K \ {u}) := by
    rw [← (hγ j).1.isInducing.isPreconnected_image, image_sdiff (hγ j).1.injective, hKj,
      image_singleton]
    exact (hK.isConnected_diff_singleton hu).isPreconnected
  exact (hdiff.Icc_subset ⟨ha, hau.ne⟩ ⟨hb, hub.ne'⟩ ⟨hau.le, hub.le⟩).2 rfl

/-- The unit circle of the plane bounds a disc, so it is not a relative multicurve. -/
theorem not_isRelMulticurve_unit_circle :
    ¬ IsRelMulticurve 𝓘(ℝ, ℂ) ∅ (Metric.sphere (0 : ℂ) 1) := fun h =>
  not_isMulticurve_unit_circle (isRelMulticurve_empty_iff.1 h).1

/-- A radial arc of the annulus, from the inner circle to the outer one, is a relative
multicurve. -/
theorem isRelMulticurve_radial (z : Circle) :
    IsRelMulticurve ((𝓡 1).prod (𝓡∂ 1)) {(z, 0), (z, 1)}
      (range (Prod.mk z : unitInterval → Circle × unitInterval)) :=
  isRelMulticurve_range_arc (isEmbedding_prodMkRight z) (radial_mem_boundary_iff z)

/-- A class has many members: a shear of the annulus that fixes the boundary carries a radial
arc to another arc of the same class. -/
theorem shear_image_radial_mem (z : Circle)
    {c : RelMulticurveClass ((𝓡 1).prod (𝓡∂ 1)) {((z, 0) : Circle × unitInterval), (z, 1)}}
    (h : range (Prod.mk z : unitInterval → Circle × unitInterval) ∈ c) :
    shear 1 '' range (Prod.mk z) ∈ c ∧
      shear 1 '' range (Prod.mk z : unitInterval → Circle × unitInterval) ≠ range (Prod.mk z) :=
  ⟨(mem_iff_ambientIsotopic h).2 ⟨shear, continuous_shear, shear_zero,
    fun t _ hx => shear_apply_of_mem_boundary t hx, rfl⟩, shear_one_image_radial_ne z⟩

/-- The empty set and the core circle of the annulus lie in different classes. -/
theorem core_notMem {c : RelMulticurveClass ((𝓡 1).prod (𝓡∂ 1)) (∅ : Set (Circle × unitInterval))}
    (h : ∅ ∈ c) : {p : Circle × unitInterval | p.2 = half} ∉ c := fun hc =>
  (show ((1 : Circle), half) ∉ (∅ : Set (Circle × unitInterval)) from fun h => h)
    (eq_empty_of_mem h hc ▸ (rfl : ((1 : Circle), half).2 = half))

/-- A quarter turn of the annulus carries the two arcs that join four points of the outer circle
in pairs to the two arcs that join them in the other way.  The quarter turn moves the boundary,
and the two pairs of arcs lie in different classes. -/
theorem pairSet_mul_quarter_notMem (w : Circle)
    {c : RelMulticurveClass ((𝓡 1).prod (𝓡∂ 1)) (ends w)} (h : pairSet w ∈ c) :
    pairSet (w * quarter) ∉ c := by
  intro h'
  have e : w * quarter * quarter ^ 2 * quarter = w := by
    rw [mul_assoc, mul_assoc, ← pow_succ, ← pow_succ', quarter_pow_four, mul_one]
  obtain ⟨S, hSc, hS, hp, hq⟩ := exists_isPreconnected_of_mem h h'
    (p := (w, 1)) (q := (w * quarter, 1)) (Or.inl rfl) (Or.inr (Or.inl rfl))
    (isPreconnected_range (isEmbedding_outerArc w).continuous) subset_union_left
    ⟨0, outerArc_zero w⟩ ⟨1, outerArc_one w⟩
  exact not_isPreconnected_of_subset_pairSet hS hSc hq hp ⟨0, outerArc_zero _⟩
    ⟨1, (outerArc_one _).trans (by rw [e])⟩

end Annulus

end Surface.RelMulticurveSanity
