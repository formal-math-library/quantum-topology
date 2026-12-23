import Canon.Topology.Knot.KhovanovRozansky.Cobordism.VerticalGluing
import Canon.Models.CobordismObjects

namespace KhovanovRozansky.VerticalGluingSanity

open OneCobordism TwoCobordism CobordismObjects

/-- Every piece of `annulus ⊔ annulus` lies on the component of the lower annulus.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §9, unnumbered (p. 95).
Catalogue: qt-con-cobordism-category-with-boundary-corners. -/
theorem glueMap_annulus (x : annulus.Comp ⊕ annulus.Comp) :
    glueMap annulus annulus x = glueMap annulus annulus (.inl (.inl circ0)) := by
  obtain ⟨hc, hq⟩ := circleObj_facts
  rcases x with (j | q) | (j | q)
  · rw [hc j]
  · exact isEmptyElim q
  · rw [hc j]
    exact (Quot.sound ⟨.inr circ0, rfl, rfl⟩).symm
  · exact isEmptyElim q

/-- Glued to itself along the middle circle, the annulus has exactly one component (a reading
that did not glue along the circles of the middle object would give two).
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §9, unnumbered (p. 95).
Catalogue: qt-con-cobordism-category-with-boundary-corners. -/
theorem card_gluedComp_annulus : Nat.card (GluedComp annulus annulus) = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun K K' => ?_⟩, ⟨glueMap annulus annulus (.inl (.inl circ0))⟩⟩
  obtain ⟨x, rfl⟩ := glueMap_surjective annulus annulus K
  obtain ⟨y, rfl⟩ := glueMap_surjective annulus annulus K'
  rw [glueMap_annulus x, glueMap_annulus y]

/-- The two pieces of `annulus ⊔ annulus` are related by `GlueRel` through the middle circle,
and not the other way round (the relation runs from the lower piece to the upper one).
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §9, unnumbered (p. 95).
Catalogue: qt-con-cobordism-category-with-boundary-corners. -/
theorem glueRel_annulus :
    GlueRel annulus annulus (.inl (.inl circ0)) (.inr (.inl circ0)) ∧
      ¬ GlueRel annulus annulus (.inr (.inl circ0)) (.inl (.inl circ0)) :=
  ⟨⟨.inr circ0, rfl, rfl⟩, fun ⟨_, h, _⟩ => Sum.inr_ne_inl h⟩

/-- The bottom circle and the top circle of the glued annulus lie on one component.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §9, unnumbered (p. 95).
Catalogue: qt-con-cobordism-category-with-boundary-corners. -/
theorem glueBoundary_annulus :
    glueBoundary annulus annulus (.inl circ0) = glueBoundary annulus annulus (.inr (.inl circ0)) :=
  Quot.sound ⟨.inr circ0, rfl, rfl⟩

/-- The glued annulus carries two boundary circles.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §9, unnumbered (p. 95).
Catalogue: qt-con-cobordism-category-with-boundary-corners. -/
theorem card_glueBoundary_annulus (K : GluedComp annulus annulus) :
    Nat.card {b // glueBoundary annulus annulus b = K} = 2 := by
  obtain ⟨-, hq⟩ := circleObj_facts
  have hK : ∀ K' : GluedComp annulus annulus, K' = K := fun K' =>
    (Nat.card_eq_one_iff_unique.1 card_gluedComp_annulus).1.elim K' K
  have h1 : Nat.card (Fin circleObj.circles) = 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fin]
    rfl
  have h0 : Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (circleObj.closing circleObj))) = 0 :=
    Nat.card_of_isEmpty
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun b => hK _), Nat.card_sum, Nat.card_sum, h1, h0]

/-- Each annulus has Euler number `0` (the module's `euler_cylinder_inl`; there are no strips).
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §9, unnumbered (p. 95).
Catalogue: qt-con-cobordism-category-with-boundary-corners. -/
theorem euler_annulus (k : annulus.Comp) : annulus.euler k = 0 := by
  obtain ⟨-, hq⟩ := circleObj_facts
  rcases k with j | q
  · exact euler_cylinder_inl circleObj j
  · exact isEmptyElim q

/-- The glued annulus has Euler number `0` (no arc of the middle object is glued, so nothing is
subtracted; a reading that subtracted one per glued circle would give `-1`).
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §9, unnumbered (p. 95).
Catalogue: qt-con-cobordism-category-with-boundary-corners. -/
theorem gluedEuler_annulus (K : GluedComp annulus annulus) : gluedEuler annulus annulus K = 0 := by
  classical
  have h0 : (∑ᶠ x, if glueMap annulus annulus x = K then
      Sum.elim annulus.euler annulus.euler x else 0) = 0 :=
    finsum_eq_zero_of_forall_eq_zero fun x => by
      rcases x with k | k <;> simp [euler_annulus]
  have h1 : IsEmpty (Tail (OrientedZeroManifold.std 0) (zeroManifold sEmpty sEmpty_balanced)) :=
    inferInstance
  rw [gluedEuler, Nat.card_of_isEmpty, Nat.cast_zero, sub_zero]
  convert h0

/-- With genus `0`, the glued annulus is a vertical gluing of the annulus with itself.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §9, unnumbered (p. 95).
Catalogue: qt-con-cobordism-category-with-boundary-corners. -/
theorem isVerticalGluing_glued_annulus :
    annulus.IsVerticalGluing annulus (glued annulus annulus fun _ => 0) :=
  isVerticalGluing_glued annulus annulus _ fun K => by
    rw [gluedEuler_annulus, card_glueBoundary_annulus]
    norm_num

/-- Near miss: with genus `1` (a torus with two holes) the glued normal form is not a vertical
gluing of the annulus with itself.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §9, unnumbered (p. 95).
Catalogue: qt-con-cobordism-category-with-boundary-corners. -/
theorem not_isVerticalGluing_glued_annulus_one :
    ¬ annulus.IsVerticalGluing annulus (glued annulus annulus fun _ => 1) := fun h => by
  obtain ⟨e, hg, -⟩ := isVerticalGluing_glued_annulus.isomorphic h
  have := hg (glueMap annulus annulus (.inl (.inl circ0)))
  exact absurd this (by simp [glued])

/-- The composite of the identity of `circleObj` with itself is the identity, as classes of
morphisms of `Cob_∅` (`TwoCobordismClass` on objects `OneManifold`).
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §9, unnumbered (p. 95).
Catalogue: qt-con-cobordism-category-with-boundary-corners. -/
theorem glued_annulus_class_eq :
    (Quot.mk _ (glued annulus annulus fun _ => 0) : TwoCobordismClass circleObj circleObj) =
      Quot.mk _ annulus := by
  obtain ⟨hc, hq⟩ := circleObj_facts
  have hA : ∀ k : annulus.Comp, k = .inl circ0 := by
    rintro (j | q)
    · rw [hc j]
    · exact isEmptyElim q
  refine Quot.sound ⟨Equiv.ofBijective (fun _ => .inl circ0) ⟨fun K K' _ => ?_, fun k =>
    ⟨glueMap annulus annulus (.inl (.inl circ0)), (hA k).symm⟩⟩, fun k => rfl, fun b => ?_⟩
  · obtain ⟨x, rfl⟩ := glueMap_surjective annulus annulus K
    obtain ⟨y, rfl⟩ := glueMap_surjective annulus annulus K'
    rw [glueMap_annulus x, glueMap_annulus y]
  · exact hA _

/-- The glued genus of the glued annulus is `(2 - 2 - 0) / 2 = 0` (a reading that forgot the
boundary circles would give `1`).
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §9, unnumbered (p. 95).
Catalogue: qt-con-cobordism-category-with-boundary-corners. -/
theorem gluedGenus_annulus (K : GluedComp annulus annulus) : gluedGenus annulus annulus K = 0 := by
  unfold gluedGenus
  rw [card_glueBoundary_annulus, gluedEuler_annulus]
  rfl

/-- The constructed composite of the annulus with itself is a vertical gluing, and its class is
the class of the annulus.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §9, unnumbered (p. 95).
Catalogue: qt-con-cobordism-category-with-boundary-corners. -/
theorem composite_annulus : annulus.IsVerticalGluing annulus (composite annulus annulus) ∧
    (Quot.mk _ (composite annulus annulus) : TwoCobordismClass circleObj circleObj) =
      Quot.mk _ annulus := by
  have h := (isVerticalGluing_composite_iff annulus annulus).2 ⟨_, isVerticalGluing_glued_annulus⟩
  exact ⟨h, (h.class_eq isVerticalGluing_glued_annulus).trans glued_annulus_class_eq⟩

/-- Composing the identity class with the class of the annulus with a handle gives that class
back, and that class is not the identity class.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §9, unnumbered (p. 95).
Catalogue: qt-con-cobordism-category-with-boundary-corners. -/
theorem compClass_handleAnnulus :
    compClass (Quot.mk _ annulus) (Quot.mk _ handleAnnulus) = Quot.mk _ handleAnnulus ∧
      (Quot.mk _ handleAnnulus : TwoCobordismClass circleObj circleObj) ≠ Quot.mk _ annulus := by
  refine ⟨compClass_cylinder_left _, fun h => ?_⟩
  let P : TwoCobordismClass circleObj circleObj → Prop :=
    Quot.lift (fun U => ∃ k, U.genus k = 1) fun U V ⟨e, hg, _⟩ => propext
      ⟨fun ⟨k, hk⟩ => ⟨e k, by rw [hg, hk]⟩,
        fun ⟨k, hk⟩ => ⟨e.symm k, by rw [← hg, Equiv.apply_symm_apply, hk]⟩⟩
  have h1 : P (Quot.mk _ handleAnnulus) := ⟨(), rfl⟩
  rw [h] at h1
  obtain ⟨k, hk⟩ := h1
  change (0 : ℕ) = 1 at hk
  exact absurd hk (by decide)

/-- Glued to itself along the arc, the strip has one component, of Euler number
`1 + 1 - 1 = 1` (a disc; a reading that did not subtract the glued arc would give `2`).
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §9, unnumbered (p. 95).
Catalogue: qt-con-cobordism-category-with-boundary-corners. -/
theorem gluedEuler_strip :
    Nat.card (GluedComp strip strip) = 1 ∧ ∀ K, gluedEuler strip strip K = 1 := by
  classical
  have hq : ∀ q : Quotient (Equiv.Perm.SameCycle.setoid (stripObj.closing stripObj)),
      q = Quotient.mk _ (.inr ⟨false, by decide⟩) := fun q =>
    Quotient.inductionOn q fun t => by rw [tail_sBool t]
  have hall : ∀ x : strip.Comp ⊕ strip.Comp,
      glueMap strip strip x = glueMap strip strip (.inl (.inr (Quotient.mk _ (.inr ⟨false, by
        decide⟩)))) := by
    rintro ((j | q) | (j | q))
    · exact absurd j.2 (Nat.not_lt_zero _)
    · rw [hq q]
    · exact absurd j.2 (Nat.not_lt_zero _)
    · rw [hq q]
      exact (Quot.sound ⟨.inl (.inr ⟨false, by decide⟩), rfl, rfl⟩).symm
  have hK : ∀ K K' : GluedComp strip strip, K = K' := fun K K' => by
    obtain ⟨x, rfl⟩ := glueMap_surjective strip strip K
    obtain ⟨y, rfl⟩ := glueMap_surjective strip strip K'
    rw [hall x, hall y]
  refine ⟨Nat.card_eq_one_iff_unique.2 ⟨⟨hK⟩, ⟨glueMap strip strip (.inl (.inr
    (Quotient.mk _ (.inr ⟨false, by decide⟩))))⟩⟩, fun K => ?_⟩
  have hside : ∀ side : strip.Comp → strip.Comp ⊕ strip.Comp,
      (∑ᶠ a, if glueMap strip strip (side a) = K then strip.euler a else 0) = 1 := by
    intro side
    refine (finsum_cylinder stripObj (g := fun a =>
      if glueMap strip strip (side a) = K then strip.euler a else 0)
      fun j => absurd j.2 (Nat.not_lt_zero _)).trans ?_
    have h1 : ∀ t, (if glueMap strip strip (side (.inr (Quotient.mk _ t))) = K then
        strip.euler (.inr (Quotient.mk _ t)) else 0) = 1 := fun t => by
      rw [if_pos (hK _ _)]
      exact euler_cylinder_inr stripObj _
    refine (finsum_congr h1).trans ?_
    rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ,
      ← Nat.card_eq_fintype_card, Nat.card_eq_one_iff_unique.2
      ⟨⟨fun t t' => (tail_sBool t).trans (tail_sBool t').symm⟩, ⟨.inr ⟨false, by decide⟩⟩⟩]
    simp
  let _ : Fintype strip.Comp := Fintype.ofFinite _
  have hsum : (∑ᶠ x, if glueMap strip strip x = K then
      Sum.elim strip.euler strip.euler x else 0) = 2 := by
    rw [finsum_eq_sum_of_fintype, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [← finsum_eq_sum_of_fintype, hside Sum.inl, ← finsum_eq_sum_of_fintype, hside Sum.inr]
    rfl
  have htail : Nat.card {t : Tail (OrientedZeroManifold.std 0) (zeroManifold sBool sBool_balanced)
      // glueMap strip strip (.inl (strip.comp (.inr (.inr (Quotient.mk _ t))))) = K} = 1 :=
    Nat.card_eq_one_iff_unique.2 ⟨⟨fun a b => Subtype.ext ((tail_sBool a.1).trans
      (tail_sBool b.1).symm)⟩, ⟨⟨.inr ⟨false, by decide⟩, hK _ _⟩⟩⟩
  rw [gluedEuler, htail, hsum]
  norm_num

/-- Associativity at three annuli: `annulus ∘ (annulus ∘ annulus)` is a vertical gluing of
`annulus ∘ annulus` and `annulus`, so the two bracketings have the same class.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §9, unnumbered (p. 95).
Catalogue: qt-con-cobordism-category-with-boundary-corners. -/
theorem assoc_annulus :
    (composite annulus annulus).IsVerticalGluing annulus
      (composite annulus (composite annulus annulus)) ∧
    compClass (compClass (Quot.mk _ annulus) (Quot.mk _ annulus)) (Quot.mk _ annulus) =
      compClass (Quot.mk _ annulus) (compClass (Quot.mk _ annulus) (Quot.mk _ annulus)) := by
  have hAA : ∃ U : TwoCobordism circleObj circleObj, annulus.IsVerticalGluing annulus U :=
    ⟨_, isVerticalGluing_glued_annulus⟩
  have hAB : ∃ U : TwoCobordism circleObj circleObj,
      annulus.IsVerticalGluing (composite annulus annulus) U :=
    ⟨_, isVerticalGluing_cylinder_left (composite annulus annulus)⟩
  have h := isVerticalGluing_assoc annulus annulus annulus hAA hAA hAB
  exact ⟨h, compClass_mk (composite annulus annulus) annulus h⟩

end KhovanovRozansky.VerticalGluingSanity
