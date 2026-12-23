import Canon.Other.Proofs.Lemmas.TQFT.Extended.Completion.PreSides

/-!
# The cusp flips follow from one of them

In the bicategory presented by the relations of precoherent data, with pastings of cusps between
powers of the circle shuffles, all four cusp flips hold. Closed by left adjoints, each of their
sides is one saddle between pastings and takes two circles to one; at births every such closing of
the separating saddle has one value, so has every one of the joining saddle, and the given flip
equates the two values.

## Main results

* `Bord2.Oriented.Pre.flipRev`, `Bord2.Oriented.Pre.flip_turned`,
  `Bord2.Oriented.Pre.flipRev_turned`.
-/

namespace Canon.Bord2.Oriented.Pre

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData SymmetricMonoidalComputad
  SymmetricMonoidalPresentation SymmetricMonoidalPresentation.Free SymmetricMonoidalBicategory

/-- The separate closing of the identity of the pair is one circle, that of the two elbows two. -/
theorem hasCircles_separate :
    HasCircles (doubleCoev ≫ tensorHom (𝟙 pair) (𝟙 pair) ≫ separate) 1 ∧
      HasCircles (doubleCoev ≫ tensorHom (evHom ≫ coevHom) (𝟙 pair) ≫ separate) 2 := by
  have key : ∀ (u : Oriented.pair ⟶ Oriented.pair) {n : ℕ},
      classOf Oriented.cusps (Oriented.coevHom ≫ u ≫ Oriented.evHom) =
        End.of (coevClass ≫ evClass) ^ n →
      HasCircles (read (doubleCoevSentence ≫ tensorHom u (𝟙 Oriented.pair) ≫ separateSentence))
        n := by
    intro u n hu
    obtain ⟨i₀, _, hi₀, -, -⟩ := isConjugate_separate (𝟙 u)
    obtain ⟨i, hi⟩ := exists_iso_of_presented hi₀.inv
    exact (hasCircles_of_classOf hu).congr hi
  refine ⟨key (𝟙 _) (Eq.trans ?_ classOf_one), key _ (Eq.trans ?_ classOf_two)⟩
  · exact congrArg (coevClass ≫ ·) (Category.id_comp evClass)
  · exact (congrArg (coevClass ≫ ·) (Category.assoc evClass coevClass evClass)).trans
      (Category.assoc coevClass evClass (coevClass ≫ evClass)).symm

variable (hcoh : CuspCoherence)

include hcoh in
/-- The separate closing of the joining saddle gains a circle. -/
theorem separate_not_loses (a : ℕ)
    (h : HasCircles (doubleCoev ≫ tensorHom (𝟙 pair) (𝟙 pair) ≫ separate) (a + 1)) :
    ¬ HasCircles (doubleCoev ≫ tensorHom (evHom ≫ coevHom) (𝟙 pair) ≫ separate) a := by
  intro h'
  have e₁ := HasCircles.unique hcoh h hasCircles_separate.1
  have e₂ := HasCircles.unique hcoh h' hasCircles_separate.2
  omega

include hcoh in
/-- When some closing of the joining saddle takes two circles to one, its crossed closing loses a
circle. -/
theorem crossed_loses {f g : (unit : PreFree) ⟶ unit} {x : f ⟶ g}
    (hx : IsOccurrence cusps data.saddle.inv x) (hf : HasCircles f 2) (hg : HasCircles g 1) :
    ∃ a, HasCircles (doubleCoev ≫ tensorHom (𝟙 pair) (𝟙 pair) ≫ crossed) (a + 1) ∧
      HasCircles (doubleCoev ≫ tensorHom (evHom ≫ coevHom) (𝟙 pair) ≫ crossed) a := by
  obtain ⟨w, h, k, e⟩ := hx.exists_inContext
  obtain ⟨z, hz⟩ := exists_isConjugate_canonical data.saddle.inv w h k
  obtain ⟨n, hn⟩ : ∃ n, HasCircles z n := exists_iso_endoPow z
  have count : ∀ {K : tensorObj pair pair ⟶ (unit : PreFree)},
      IsConjugate cusps (inContext w h k data.saddle.inv)
        (inContext pair doubleCoev K data.saddle.inv ▷ z) →
      ∃ a, HasCircles (doubleCoev ≫ tensorHom (𝟙 pair) (𝟙 pair) ≫ K) (a + 1) ∧
        HasCircles (doubleCoev ≫ tensorHom (evHom ≫ coevHom) (𝟙 pair) ≫ K) a := by
    intro K c
    obtain ⟨h₁, h₂⟩ := HasCircles.of_isConjugate (e.trans c) hf hg
    obtain ⟨a, ha⟩ : ∃ a, HasCircles (doubleCoev ≫ tensorHom (𝟙 pair) (𝟙 pair) ≫ K) a :=
      exists_iso_endoPow _
    obtain ⟨b, hb⟩ : ∃ b,
        HasCircles (doubleCoev ≫ tensorHom (evHom ≫ coevHom) (𝟙 pair) ≫ K) b :=
      exists_iso_endoPow _
    have e₁ := HasCircles.unique hcoh (ha.comp hn) h₁
    have e₂ := HasCircles.unique hcoh (hb.comp hn) h₂
    exact ⟨b, (show a = b + 1 by omega) ▸ ha, hb⟩
  rcases hz with c | c
  · obtain ⟨a, ha, hb⟩ := count c
    exact (separate_not_loses hcoh a ha hb).elim
  · exact count c

include hcoh in
/-- Two closed occurrences of a 2-morphism of a pair, from two circles to one, have one value. -/
theorem value_occ_eq {u v : pair ⟶ pair} {η : u ⟶ v}
    (hexcl : ∀ a a', HasCircles (doubleCoev ≫ tensorHom u (𝟙 pair) ≫ separate) (a + 1) →
      HasCircles (doubleCoev ≫ tensorHom v (𝟙 pair) ≫ separate) a →
      HasCircles (doubleCoev ≫ tensorHom u (𝟙 pair) ≫ crossed) (a' + 1) →
      ¬ HasCircles (doubleCoev ≫ tensorHom v (𝟙 pair) ≫ crossed) a')
    {f g f' g' : (unit : PreFree) ⟶ unit} {x : f ⟶ g} {x' : f' ⟶ g'}
    (hx : IsOccurrence cusps η x) (hx' : IsOccurrence cusps η x')
    {φ : f ≅ endoPow circle 2} {ψ : g ≅ endoPow circle 1} {φ' : f' ≅ endoPow circle 2}
    {ψ' : g' ≅ endoPow circle 1} (hφ : IsPastingIso cusps φ) (hψ : IsPastingIso cusps ψ)
    (hφ' : IsPastingIso cusps φ') (hψ' : IsPastingIso cusps ψ') :
    value x φ ψ = value x' φ' ψ' := by
  obtain ⟨w, h, k, e⟩ := hx.exists_inContext
  obtain ⟨w', h', k', e'⟩ := hx'.exists_inContext
  obtain ⟨⟨φ₁, hφ₁⟩, ⟨ψ₁, hψ₁⟩⟩ := HasCircles.of_isConjugate e ⟨φ, hφ⟩ ⟨ψ, hψ⟩
  obtain ⟨⟨φ₁', hφ₁'⟩, ⟨ψ₁', hψ₁'⟩⟩ := HasCircles.of_isConjugate e' ⟨φ', hφ'⟩ ⟨ψ', hψ'⟩
  rw [value_eq_of_isConjugate hcoh e hφ hψ hφ₁ hψ₁,
    value_eq_of_isConjugate hcoh e' hφ' hψ' hφ₁' hψ₁']
  exact value_closing_eq hcoh η hexcl hφ₁ hψ₁ hφ₁' hψ₁'

/-- The closing of an occurrence by left adjoints is an occurrence. -/
theorem Ordered.occ_foldClosing {a b : PreFree} (O : Ordered a b)
    {L : a ⟶ tensorObj (tensorObj a b) a} {f g : tensorObj (tensorObj a b) a ⟶ a} {x : f ⟶ g}
    {u v : pair ⟶ pair} {η : u ⟶ v} (hx : IsOccurrence cusps η x) :
    IsOccurrence cusps η (O.foldClosing L x) :=
  ((hx.id_tensor _).whiskerRight _).whiskerLeft _

include hcoh in
/-- Between closings from two circles to one, an occurrence of the separating saddle equals one
of the joining saddle. -/
theorem eq_of_occ {a b : PreFree} (O : Ordered a b) {L : a ⟶ tensorObj (tensorObj a b) a}
    {f g : tensorObj (tensorObj a b) a ⟶ a} (A : L ⊣ f)
    (hA : IsBirthGood (O.adjClosed A).unit)
    (hf : HasCircles ((O.c' ≫ tensorHom (𝟙 b) L) ≫ O.closedFold f) 2)
    (hg : HasCircles ((O.c' ≫ tensorHom (𝟙 b) L) ≫ O.closedFold g) 1)
    {x y : f ⟶ g} (hx : IsOccurrence cusps data.saddle.hom x)
    (hy : IsOccurrence cusps data.saddle.inv y) : x = y := by
  obtain ⟨φ, hφ⟩ := hf
  obtain ⟨ψ, hψ⟩ := hg
  obtain ⟨⟨φ₀, hφ₀⟩, ⟨ψ₀, hψ₀⟩⟩ := hasCircles_plusOrder_left
  -- the two sides of the given flip
  have hx₀ := plusOrder.occ_foldClosing (L := plusOrder.unfoldLeft)
    (occ_flipCuspSaddle (d := data.elbowCells) isPastingOf_cusps.2.1.2
      (IsOccurrence.refl data.saddle.hom))
  have hy₀ := plusOrder.occ_foldClosing (L := plusOrder.unfoldLeft)
    (occ_flipSaddleCusp (d := data.elbowCells) isPastingOf_cusps.1.1
      (occ_saddleTurn.2 (IsOccurrence.refl data.saddle.inv)))
  obtain ⟨c, hc, hc'⟩ := crossed_loses hcoh hy₀ ⟨φ₀, hφ₀⟩ ⟨ψ₀, hψ₀⟩
  refine O.eq_of_value_eq hcoh A hA hφ (ψ := ψ) ?_
  refine (value_occ_eq hcoh ?_ (O.occ_foldClosing hx) hx₀ hφ hψ hφ₀ hψ₀).trans ?_
  · intro m m' _ _ h₁ h₂
    have e₁ := HasCircles.unique hcoh h₁ hc'
    have e₂ := HasCircles.unique hcoh h₂ hc
    omega
  refine Eq.trans ?_ (value_occ_eq hcoh ?_ hy₀ (O.occ_foldClosing hy) hφ₀ hψ₀ hφ hψ)
  · rw [isPrecoherent_data.cuspFlipPlus]
  · intro m m' h₁ h₂ _ _
    exact separate_not_loses hcoh m h₁ h₂

include hcoh in
/-- The reversed cusp flip at the positive point. -/
theorem flipRev : data.elbowCells.flipCuspSaddleRev = data.elbowCells.flipSaddleCuspRev :=
  eq_of_occ hcoh plusOrder plusOrder.adjRight plusOrder.good_adjClosed_adjRight
    hasCircles_plusOrder_right.1 hasCircles_plusOrder_right.2
    (occ_flipCuspSaddleRev isPastingOf_cusps.1.2 (occ_saddleTurn.1 (IsOccurrence.refl _)))
    (occ_flipSaddleCuspRev isPastingOf_cusps.2.1.1 (IsOccurrence.refl _))

include hcoh in
/-- The cusp flip at the negative point. -/
theorem flip_turned : data.turnedCells.flipCuspSaddle = data.turnedCells.flipSaddleCusp :=
  eq_of_occ hcoh minusOrder minusOrder.adjLeft minusOrder.good_adjClosed_adjLeft
    hasCircles_minusOrder_left.1 hasCircles_minusOrder_left.2
    (occ_flipCuspSaddle isPastingOf_cusps.2.2.2.2 (occ_saddleTurn.1 (IsOccurrence.refl _)))
    (occ_flipSaddleCusp isPastingOf_cusps.2.2.1.1 (IsOccurrence.refl _))

include hcoh in
/-- The reversed cusp flip at the negative point. -/
theorem flipRev_turned :
    data.turnedCells.flipCuspSaddleRev = data.turnedCells.flipSaddleCuspRev :=
  eq_of_occ hcoh minusOrder minusOrder.adjRight minusOrder.good_adjClosed_adjRight
    hasCircles_minusOrder_right.1 hasCircles_minusOrder_right.2
    (occ_flipCuspSaddleRev isPastingOf_cusps.2.2.1.2 (IsOccurrence.refl _))
    (occ_flipSaddleCuspRev isPastingOf_cusps.2.2.2.1 (occ_saddleTurn.2 (IsOccurrence.refl _)))

end Canon.Bord2.Oriented.Pre
