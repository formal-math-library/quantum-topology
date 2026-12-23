import Canon.Topology.Knot.KhovanovRozansky.Cobordism.Category
import Canon.Models.PantsObjects

namespace KhovanovRozansky.GluingParitySanity

open OneCobordism TwoCobordism CobordismObjects PantsObjects

/-- A transposition of three points has an even number of cycles (two: the swapped pair and the
fixed point), read off its sign `-1`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §9, unnumbered (p. 95).
Catalogue: qt-con-cobordism-category-with-boundary-corners. -/
theorem even_card_quotient_swap :
    Even (Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (Equiv.swap (0 : Fin 3) 1)))) := by
  have h := sign_eq_neg_one_pow_card_quotient (Equiv.swap (0 : Fin 3) 1)
  rw [Equiv.Perm.sign_swap (by decide), Fintype.card_fin] at h
  rcases Nat.even_or_odd (Nat.card (Quotient (Equiv.Perm.SameCycle.setoid
    (Equiv.swap (0 : Fin 3) 1)))) with hz | hz
  · exact hz
  · have he : Even (3 + Nat.card (Quotient (Equiv.Perm.SameCycle.setoid
        (Equiv.swap (0 : Fin 3) 1)))) := (by decide : Odd 3).add_odd hz
    rw [he.neg_one_pow] at h
    norm_num at h

/-- A 3-cycle of three points has an odd number of cycles (one), read off its sign `1`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §9, unnumbered (p. 95).
Catalogue: qt-con-cobordism-category-with-boundary-corners. -/
theorem odd_card_quotient_finRotate :
    Odd (Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (finRotate 3)))) := by
  have h := sign_eq_neg_one_pow_card_quotient (finRotate 3)
  rw [sign_finRotate, Fintype.card_fin] at h
  rcases Nat.even_or_odd (Nat.card (Quotient (Equiv.Perm.SameCycle.setoid
    (finRotate 3)))) with hz | hz
  · have ho : Odd (3 + Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (finRotate 3)))) :=
      (by decide : Odd 3).add_even hz
    rw [ho.neg_one_pow] at h
    norm_num at h
  · exact hz

/-- When the glued surface has one component, every boundary circle lies on it.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §9, unnumbered (p. 95).
Catalogue: qt-con-cobordism-category-with-boundary-corners. -/
theorem card_glueBoundary_of_forall_eq {M N : OrientedZeroManifold} {c c' c'' : OneCobordism M N}
    {S : TwoCobordism c c'} {T : TwoCobordism c' c''} (h : ∀ K K' : GluedComp S T, K = K')
    (K : GluedComp S T) :
    Nat.card {b // glueBoundary S T b = K} = Nat.card (c.BoundaryCircle c'') :=
  Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => h _ _)

/-- The glued annulus has one component.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §9, unnumbered (p. 95).
Catalogue: qt-con-cobordism-category-with-boundary-corners. -/
theorem gluedComp_annulus_eq (K K' : GluedComp annulus annulus) : K = K' := by
  obtain ⟨hc, hq⟩ := circleObj_facts
  have hall : ∀ x : annulus.Comp ⊕ annulus.Comp,
      glueMap annulus annulus x = glueMap annulus annulus (.inl (.inl circ0)) := by
    rintro ((j | q) | (j | q))
    · rw [hc j]
    · exact isEmptyElim q
    · rw [hc j]
      exact (Quot.sound ⟨.inr circ0, rfl, rfl⟩).symm
    · exact isEmptyElim q
  obtain ⟨x, rfl⟩ := glueMap_surjective annulus annulus K
  obtain ⟨y, rfl⟩ := glueMap_surjective annulus annulus K'
  rw [hall x, hall y]

/-- The glued annulus carries two boundary circles (bottom and top).
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §9, unnumbered (p. 95).
Catalogue: qt-con-cobordism-category-with-boundary-corners. -/
theorem card_glueBoundary_annulus' (K : GluedComp annulus annulus) :
    Nat.card {b // glueBoundary annulus annulus b = K} = 2 := by
  rw [card_glueBoundary_of_forall_eq gluedComp_annulus_eq, Nat.card_sum, Nat.card_sum,
    Nat.card_of_isEmpty (α := Quotient _), Nat.card_eq_fintype_card, Fintype.card_fin]
  rfl

/-- The parity applied to the annulus glued to itself along a circle: the glued Euler number is
even.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §9, unnumbered (p. 95).
Catalogue: qt-con-cobordism-category-with-boundary-corners. -/
theorem even_gluedEuler_annulus (K : GluedComp annulus annulus) :
    Even (gluedEuler annulus annulus K) := by
  obtain ⟨r, hr⟩ := even_two_sub_card_sub_gluedEuler annulus annulus K
  rw [card_glueBoundary_annulus'] at hr
  exact ⟨-r, by push_cast at hr; omega⟩

/-- The glued strip has one component.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §9, unnumbered (p. 95).
Catalogue: qt-con-cobordism-category-with-boundary-corners. -/
theorem gluedComp_strip_eq (K K' : GluedComp strip strip) : K = K' := by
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
  obtain ⟨x, rfl⟩ := glueMap_surjective strip strip K
  obtain ⟨y, rfl⟩ := glueMap_surjective strip strip K'
  rw [hall x, hall y]

/-- The parity applied to the strip glued to itself along its arc: the glued component carries one
boundary circle (made of the two outer arcs and the two sides), so its Euler number is odd; a
reading that did not subtract the glued arc would give `1 + 1 = 2`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §9, unnumbered (p. 95).
Catalogue: qt-con-cobordism-category-with-boundary-corners. -/
theorem odd_gluedEuler_strip (K : GluedComp strip strip) : Odd (gluedEuler strip strip K) := by
  have hq : Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (stripObj.closing stripObj))) = 1 :=
    Nat.card_eq_one_iff_unique.2 ⟨⟨fun q q' => Quotient.inductionOn₂ q q' fun t t' => by
      rw [tail_sBool t, tail_sBool t']⟩, ⟨Quotient.mk _ (.inr ⟨false, by decide⟩)⟩⟩
  have hb : Nat.card {b // glueBoundary strip strip b = K} = 1 := by
    rw [card_glueBoundary_of_forall_eq gluedComp_strip_eq, Nat.card_sum, Nat.card_sum, hq,
      Nat.card_eq_fintype_card (α := Fin _), Fintype.card_fin]
    rfl
  obtain ⟨r, hr⟩ := even_two_sub_card_sub_gluedEuler strip strip K
  rw [hb] at hr
  exact ⟨-r, by push_cast at hr; omega⟩

/-- The genus inequality and the existence of a gluing applied to the strip glued to itself along
its arc: the glued component carries one boundary circle, so its Euler number is at most `1`
(and odd), and a vertical gluing of the strip with itself exists.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §9, unnumbered (p. 95).
Catalogue: qt-con-cobordism-category-with-boundary-corners. -/
theorem gluedEuler_le_strip (K : GluedComp strip strip) :
    gluedEuler strip strip K ≤ 1 ∧ ∃ U, strip.IsVerticalGluing strip U := by
  have hq : Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (stripObj.closing stripObj))) = 1 :=
    Nat.card_eq_one_iff_unique.2 ⟨⟨fun q q' => Quotient.inductionOn₂ q q' fun t t' => by
      rw [tail_sBool t, tail_sBool t']⟩, ⟨Quotient.mk _ (.inr ⟨false, by decide⟩)⟩⟩
  have hb : Nat.card {b // glueBoundary strip strip b = K} = 1 := by
    rw [card_glueBoundary_of_forall_eq gluedComp_strip_eq, Nat.card_sum, Nat.card_sum, hq,
      Nat.card_eq_fintype_card (α := Fin _), Fintype.card_fin]
    rfl
  have h := gluedEuler_le strip strip K
  rw [hb] at h
  exact ⟨by push_cast at h; omega, exists_isVerticalGluing strip strip⟩

/-- The pair of pants glued to the reversed pair of pants has one component.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §9, unnumbered (p. 95).
Catalogue: qt-con-cobordism-category-with-boundary-corners. -/
theorem gluedComp_pants_eq (K K' : GluedComp pants copants) : K = K' := by
  have hall : ∀ x : pants.Comp ⊕ copants.Comp,
      glueMap pants copants x = glueMap pants copants (.inl ()) := by
    rintro (⟨⟩ | ⟨⟩)
    · rfl
    · exact (Quot.sound ⟨.inr ⟨0, by decide⟩, rfl, rfl⟩).symm
  obtain ⟨x, rfl⟩ := glueMap_surjective pants copants K
  obtain ⟨y, rfl⟩ := glueMap_surjective pants copants K'
  rw [hall x, hall y]

/-- The pair of pants glued to the reversed pair of pants carries two boundary circles; by the
parity alone its Euler number is even (so not `-1`, the value of a reading that forgot one of the
two glued circles' pieces).
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §9, unnumbered (p. 95).
Catalogue: qt-con-cobordism-category-with-boundary-corners. -/
theorem even_gluedEuler_pants (K : GluedComp pants copants) :
    Nat.card {b // glueBoundary pants copants b = K} = 2 ∧ Even (gluedEuler pants copants K) := by
  have hb : Nat.card {b // glueBoundary pants copants b = K} = 2 := by
    rw [card_glueBoundary_of_forall_eq gluedComp_pants_eq, Nat.card_sum, Nat.card_sum,
      Nat.card_of_isEmpty (α := Quotient _), Nat.card_eq_fintype_card, Fintype.card_fin]
    rfl
  refine ⟨hb, ?_⟩
  obtain ⟨r, hr⟩ := even_two_sub_card_sub_gluedEuler pants copants K
  rw [hb] at hr
  exact ⟨-r, by push_cast at hr; omega⟩

/-- The glued Euler number of the pants glued to the reversed pants is `-1 + -1 - 0 = -2`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §9, unnumbered (p. 95).
Catalogue: qt-con-cobordism-category-with-boundary-corners. -/
theorem gluedEuler_pants (K : GluedComp pants copants) : gluedEuler pants copants K = -2 := by
  classical
  have hp : ∀ k, pants.euler k = -1 := fun k => by
    unfold TwoCobordism.euler
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv (p := fun b => pants.comp b = k) fun _ => rfl),
      Nat.card_sum, Nat.card_sum, Nat.card_of_isEmpty (α := Quotient _),
      Nat.card_eq_fintype_card (α := Fin _), Nat.card_eq_fintype_card (α := Fin _),
      Fintype.card_fin, Fintype.card_fin]
    rfl
  have hc : ∀ k, copants.euler k = -1 := fun k => by
    unfold TwoCobordism.euler
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv (p := fun b => copants.comp b = k) fun _ => rfl),
      Nat.card_sum, Nat.card_sum, Nat.card_of_isEmpty (α := Quotient _),
      Nat.card_eq_fintype_card (α := Fin _), Nat.card_eq_fintype_card (α := Fin _),
      Fintype.card_fin, Fintype.card_fin]
    rfl
  rw [gluedEuler, finsum_sum_split, Nat.card_of_isEmpty (α := Subtype _)]
  simp only [Sum.elim_inl, Sum.elim_inr, gluedComp_pants_eq _ K, if_true, hp, hc]
  change (∑ᶠ _ : Unit, (-1 : ℤ)) + (∑ᶠ _ : Unit, (-1 : ℤ)) - ((0 : ℕ) : ℤ) = -2
  rw [finsum_unique]
  norm_num

/-- The glued genus of the pants glued to the reversed pants is `(2 - 2 - (-2)) / 2 = 1`, and the
constructed composite is a vertical gluing: a torus with two holes.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §9, unnumbered (p. 95).
Catalogue: qt-con-cobordism-category-with-boundary-corners. -/
theorem gluedGenus_pants (K : GluedComp pants copants) :
    gluedGenus pants copants K = 1 ∧
      pants.IsVerticalGluing copants (composite pants copants) := by
  have hb := (even_gluedEuler_pants K).1
  refine ⟨?_, (isVerticalGluing_composite_iff pants copants).2
    ((exists_isVerticalGluing_iff pants copants).2 fun K' => ⟨1, ?_⟩)⟩
  · unfold gluedGenus
    rw [hb, gluedEuler_pants]
    rfl
  · rw [gluedEuler_pants, (even_gluedEuler_pants K').1]
    norm_num

/-- The reduction to the genus inequality, applied to the pants and the reversed pants: there
`χ = -2 ≤ 0 = 2 - b`, so a vertical gluing exists, and any one of them has genus `1` on its
component (a sphere with two holes, genus `0`, is not one).
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §9, unnumbered (p. 95).
Catalogue: qt-con-cobordism-category-with-boundary-corners. -/
theorem exists_isVerticalGluing_pants :
    (∃ U, pants.IsVerticalGluing copants U) ∧
      ∀ U, pants.IsVerticalGluing copants U → ∀ k, U.genus k = 1 := by
  have hex := exists_isVerticalGluing_of_le pants copants fun K => by
    rw [gluedEuler_pants, (even_gluedEuler_pants K).1]
    norm_num
  refine ⟨hex, fun U hU k => ?_⟩
  obtain ⟨e, hb, heu⟩ := (isVerticalGluing_iff pants copants U).1 hU
  obtain ⟨K, rfl⟩ := e.surjective k
  have h1 := heu K
  rw [TwoCobordism.euler, card_comp_eq pants copants e hb K, gluedEuler_pants,
    (even_gluedEuler_pants K).1] at h1
  omega

/-- The genus inequality for hypermaps at a transitive pair on three points, the 3-cycle and a
transposition (one orbit): the three cycle counts add up to at most `3 + 2 = 5`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §9, unnumbered (p. 95).
Catalogue: qt-con-cobordism-category-with-boundary-corners. -/
theorem card_quotient_add_le_finRotate_swap :
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (finRotate 3))) +
      Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (Equiv.swap (0 : Fin 3) 1))) +
      Nat.card (Quotient (Equiv.Perm.SameCycle.setoid
        ((finRotate 3).trans (Equiv.swap (0 : Fin 3) 1)))) ≤ 5 := by
  have h := card_quotient_add_le (finRotate 3) (Equiv.swap (0 : Fin 3) 1)
  have hm : Nat.card (Quot fun u v : Fin 3 =>
      v = finRotate 3 u ∨ v = Equiv.swap (0 : Fin 3) 1 u) ≤ 1 := by
    let r : Fin 3 → Fin 3 → Prop := fun u v => v = finRotate 3 u ∨ v = Equiv.swap (0 : Fin 3) 1 u
    have h01 : Relation.EqvGen r 0 1 := .rel _ _ (.inl (by decide))
    have h12 : Relation.EqvGen r 1 2 := .rel _ _ (.inl (by decide))
    have hall : ∀ u : Fin 3, Relation.EqvGen r 0 u := by
      intro u
      fin_cases u
      · exact .refl _
      · exact h01
      · exact .trans _ _ _ h01 h12
    have := Nat.card_le_card_of_surjective (fun _ : Unit => Quot.mk r 0) fun q => by
      induction q using Quot.ind with
      | mk u => exact ⟨(), Quot.eqvGen_sound (hall u)⟩
    rwa [Nat.card_unique (α := Unit)] at this
  rw [Fintype.card_fin] at h
  omega

section CategoryTests

open CategoryTheory

/-- In `Cob_∅` the pair of pants followed by the reversed pair of pants is the class of the torus
with two holes (the glued normal form of genus `1`), through the tie of composition to the
standing relation `IsVerticalGluing`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §9, unnumbered (p. 95).
Catalogue: qt-con-cobordism-category-with-boundary-corners. -/
theorem comp_pants_copants :
    CategoryStruct.comp (obj := OneManifold Empty sEmpty sEmpty_balanced)
      (Quot.mk _ pants : TwoCobordismClass circleObj twoCircleObj)
      (Quot.mk _ copants : TwoCobordismClass twoCircleObj circleObj) =
      (Quot.mk _ (glued pants copants fun _ => 1) : TwoCobordismClass circleObj circleObj) :=
  comp_mk_of_isVerticalGluing (isVerticalGluing_glued pants copants _ fun K => by
    rw [gluedEuler_pants, (even_gluedEuler_pants K).1]
    norm_num)

/-- Near miss: the pair of pants followed by the reversed pair of pants is not the identity of the
circle (the annulus, genus `0`): composition makes a handle.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §9, unnumbered (p. 95).
Catalogue: qt-con-cobordism-category-with-boundary-corners. -/
theorem comp_pants_copants_ne_id :
    CategoryStruct.comp (obj := OneManifold Empty sEmpty sEmpty_balanced)
      (Quot.mk _ pants : TwoCobordismClass circleObj twoCircleObj)
      (Quot.mk _ copants : TwoCobordismClass twoCircleObj circleObj) ≠ 𝟙 circleObj := by
  rw [comp_pants_copants, id_eq_cylinder]
  intro h
  let P : TwoCobordismClass circleObj circleObj → Prop :=
    Quot.lift (fun U => ∃ k, U.genus k = 1) fun U V ⟨e, hg, _⟩ => propext
      ⟨fun ⟨k, hk⟩ => ⟨e k, by rw [hg, hk]⟩,
        fun ⟨k, hk⟩ => ⟨e.symm k, by rw [← hg, Equiv.apply_symm_apply, hk]⟩⟩
  have h1 : P (Quot.mk _ (glued pants copants fun _ => 1)) := ⟨glueMap pants copants (.inl ()), rfl⟩
  rw [h] at h1
  obtain ⟨k, hk⟩ := h1
  change (0 : ℕ) = 1 at hk
  exact absurd hk (by decide)

/-- The identity laws and associativity of `Cob_{I,s}` at the strip object (one arc): composing the
identity with itself, in either bracketing with a third identity, gives the identity.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §9, unnumbered (p. 95).
Catalogue: qt-con-cobordism-category-with-boundary-corners. -/
theorem strip_laws :
    (𝟙 stripObj ≫ 𝟙 stripObj) ≫ 𝟙 stripObj = 𝟙 stripObj ≫ (𝟙 stripObj ≫ 𝟙 stripObj) ∧
      𝟙 stripObj ≫ 𝟙 stripObj = (Quot.mk _ strip : stripObj ⟶ stripObj) := by
  refine ⟨Category.assoc _ _ _, ?_⟩
  rw [Category.id_comp]
  rfl

end CategoryTests

end KhovanovRozansky.GluingParitySanity
