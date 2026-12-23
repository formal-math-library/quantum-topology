import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.AdaptedStratifications
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.BraidPerverse
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.PerverseLattices
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.RankOneShifts
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.StratumSheaf
import Canon.StatementNotions.WebsterWilliamson.Adic.Perverse
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.WebStack

/-!
# Tests of perverse complexes

* A direct summand of a perverse complex is perverse.
* A complex on a quotient is perverse if and only if the complex on the variety is. The cohomology
  sheaves in question vanish with coefficients in the algebraic closure of the `ℓ`-adic numbers.
* The perverse complexes are the heart of the perverse `t`-structure that stratifications of the
  variety define.
* There are no maps of negative degree between perverse complexes. So only one shift of a complex
  that is not zero can be perverse.
* The closed substack of the stack of a closed braid where the entries of some crossings vanish is
  irreducible, and it has the expected dimension in the variety. The constant sheaf on it is
  perverse only up to the shift by this dimension.
* The extensions `j_* O` and `j_! O` of the constant sheaf from the big cell of a crossing are
  perverse up to a shift, and so are the complexes of all closed braids.
* The constant sheaf on a split torus, with the trivial action of the torus, is perverse only up to
  the shift by the dimension of the torus.
-/

namespace WebsterWilliamson.Adic.IsPerverse.Sanity

open AlgebraicGeometry CategoryTheory DerivedCategory Limits QuotientStack braidStack
open FurtherNotions.WebsterWilliamson StatementNotions.WebsterWilliamson

noncomputable section

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k]

/-- The closed substack where the entries of the crossings in `S` vanish is irreducible. -/
theorem isIrreducibleComplement {S : Finset (Fin w.length)} {U : OpenPart (braidStack w k)}
    (hU : ∀ (A : Type) [CommRing A] [Algebra k A] (x : (braidStack w k).Points A),
      x ∈ U.1 A ↔ Ideal.span ((entry · x) '' (S : Set (Fin w.length))) = ⊤) :
    IsIrreducibleComplement U := by
  obtain ⟨L, _, _, z, hz, -⟩ := exists_genericPoint hU
  exact ⟨fun h ↦ hz (h.ge _ _ _ trivial), fun V W ↦ le_or_le_of_inf_le hU⟩

/-- The dimension of the closed substack where the entries of the crossings in `S` vanish. -/
theorem isComplementDim_iff_card {S : Finset (Fin w.length)} {U : OpenPart (braidStack w k)}
    (hU : ∀ (A : Type) [CommRing A] [Algebra k A] (x : (braidStack w k).Points A),
      x ∈ U.1 A ↔ Ideal.span ((entry · x) '' (S : Set (Fin w.length))) = ⊤) {d : ℕ} :
    IsComplementDim U d ↔ d + S.card = w.length * (n + 2) + n := by
  obtain ⟨X, e, h⟩ := exists_complement_iso hU
  have h₁ : S.card ≤ w.length := (Finset.card_le_univ S).trans_eq (Fintype.card_fin _)
  have h₂ := Nat.le_mul_of_pos_right w.length (Nat.succ_pos (n + 1))
  have h₃ : IsComplementDim U d ↔ w.length * (n + 2) + n - S.card = d :=
    ⟨fun ⟨_, i, hi⟩ ↦ Nat.cast_injective (R := WithBot ℕ∞)
      (h.symm.trans ((topologicalKrullDim_complement_eq U e i).trans hi)),
      fun h' ↦ ⟨X, e, h.trans (congrArg _ h')⟩⟩
  rw [h₃]
  lia

variable [Fintype k] {F : Type} [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  [NeZero (ℓ : k)] {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}
  [FiniteDimensional ℚ_[ℓ] E] {K L : RationalComplex (braidStack w k) F E}

/-- A direct summand of a perverse complex is perverse. -/
theorem of_retract {S : QuotientStack k} [S.IsAlgebraic] {K L : RationalComplex S F E}
    (r : Retract K L) (hL : IsPerverse L) : IsPerverse K :=
  (ObjectProperty.retractClosure _).prop_of_retract r hL

/-- A complex with a lattice on the quotient of a variety is perverse if and only if the complex on
the variety is. -/
theorem isPerverse_iff_forget {S : QuotientStack k} [S.IsAlgebraic]
    (L : (constructibleComplex S F E).FullSubcategory) : IsPerverse ((ofLattice S F E).obj L) ↔
      IsPerverse ((complexInverseImage F S.isSmooth_fromSpace E).obj ((ofLattice S F E).obj L)) :=
  isPerverse_forget_ofLattice_iff.symm

/-- The cohomology sheaves in question vanish with coefficients in the algebraic closure of the
`ℓ`-adic numbers. -/
theorem isPerverse_iff_isZero {S : QuotientStack k} [S.IsAlgebraic]
    (L : (constructibleComplex S F E).FullSubcategory) : IsPerverse ((ofLattice S F E).obj L) ↔
      ∀ (U : OpenPart S.spaceStack) (d : ℕ), IsIrreducibleComplement U → IsComplementDim U d →
        ∃ V : OpenPart S.spaceStack, ¬ V.1 ≤ U.1 ∧
          (∀ j > -(d : ℤ), IsZero ((ScalarExtension.of (IntegerRing E) (AlgebraicClosure ℚ_[ℓ]) _ ⋙
            Idempotents.toKaroubi _).obj ((closedRestriction F E U ⋙ Plus.homologyFunctor _ j ⋙
              closedImage F E U ⋙ restriction F E V).obj ((forgetGroup S F E).obj L).obj))) ∧
          ∀ j < -(d : ℤ), IsZero ((ScalarExtension.of (IntegerRing E) (AlgebraicClosure ℚ_[ℓ]) _ ⋙
            Idempotents.toKaroubi _).obj ((closedSupport F E U ⋙ Plus.homologyFunctor _ j ⋙
              closedImage F E U ⋙ restriction F E V).obj ((forgetGroup S F E).obj L).obj)) :=
  isPerverse_ofLattice_iff_isZero

/-- A complex is perverse if and only if it satisfies the conditions of the perverse `t`-structure
for arbitrarily fine stratifications of the variety. The strata are smooth and irreducible, and the
cohomology sheaves are locally constant on them. -/
theorem isPerverse_iff_isStratification {S : QuotientStack k} [S.IsAlgebraic]
    (L : (constructibleComplex S F E).FullSubcategory) {X : Over (Spec (.of k))}
    (e : S.spaceStack.space ≅ (algSpec (.of k)).rightOp ⋙ yoneda.obj X) :
    IsPerverse ((ofLattice S F E).obj L) ↔ ∀ P : Set (Set X.left), IsStratification P →
      ∃ Q, IsStratification Q ∧ (∀ s ∈ Q, ∃ t ∈ P, s ⊆ t) ∧ ∀ s ∈ Q,
        (IsIrreducible s ∧ IsSmoothPart X.hom s ∧ IsLisseOn e ((forgetGroup S F E).obj L) s) ∧
          IsPerverseOn e ((forgetGroup S F E).obj L) s :=
  isPerverse_iff_isInPerverseHeart e

/-- A complex is perverse if and only if it satisfies the conditions of the perverse `t`-structure
for all these stratifications. -/
theorem isPerverse_iff_forall_isStratification {S : QuotientStack k} [S.IsAlgebraic]
    (L : (constructibleComplex S F E).FullSubcategory) {X : Over (Spec (.of k))}
    (e : S.spaceStack.space ≅ (algSpec (.of k)).rightOp ⋙ yoneda.obj X) :
    IsPerverse ((ofLattice S F E).obj L) ↔ ∀ Q : Set (Set X.left), IsStratification Q →
      (∀ s ∈ Q, IsIrreducible s ∧ IsSmoothPart X.hom s ∧
        IsLisseOn e ((forgetGroup S F E).obj L) s) →
      ∀ s ∈ Q, IsPerverseOn e ((forgetGroup S F E).obj L) s :=
  isPerverse_iff_forall_isPerverseOn e

/-- There are no maps of negative degree between perverse complexes. -/
theorem eq_zero_of_neg (hK : IsPerverse K) (hL : IsPerverse L) {a : ℤ} (ha : a < 0)
    (f : K ⟶ L⟦a⟧) : f = 0 := by
  let G := toWeilRational (braidStack w k) F E
  have hK' : Weil.HasLattice (HasPerverseDegrees ℓ) ((G.obj K)⟦(0 : ℤ)⟧) :=
    (Weil.HasLattice _).prop_of_iso ((shiftFunctorZero _ ℤ).symm.app _)
      (hasPerverseDegrees_toWeilRational hK)
  have hL' : Weil.HasLattice (HasPerverseDegrees ℓ) ((G.obj (L⟦a⟧))⟦-a⟧) :=
    (Weil.HasLattice _).prop_of_iso
      (G.mapIso ((shiftFunctorCompIsoId _ a (-a) (by simp)).symm.app L) ≪≫
        (G.commShiftIso (-a)).app _) (hasPerverseDegrees_toWeilRational hL)
  exact G.map_injective ((eq_zero_of_shift_lt (wellFounded_openPart_braidStack w k)
    (fun U hU ↦ exists_isComplementDim (fun _ _ _ ↦ braidStack.existsUnique_mapPoint) hU.1)
    hK' hL' (by lia) _).trans (G.map_zero _ _).symm)

/-- Only one shift of a complex that is not zero can be perverse. -/
theorem eq_of_isPerverse (hK : ¬ IsZero K) {a b : ℤ} (ha : IsPerverse (K⟦a⟧))
    (hb : IsPerverse (K⟦b⟧)) : a = b := by
  have key {a b : ℤ} (ha : IsPerverse (K⟦a⟧)) (hb : IsPerverse (K⟦b⟧)) : b ≤ a :=
    le_of_not_gt fun h ↦ hK (isZero_of_isPerverse_shift (wellFounded_openPart_braidStack w k)
      (fun U hU ↦ exists_isComplementDim (fun _ _ _ ↦ braidStack.existsUnique_mapPoint) hU.1)
      ha hb h)
  exact (key hb ha).antisymm (key ha hb)

/-- The constant sheaf on the closed substack where the entries of the crossings in `S` vanish is
perverse only up to the shift by the dimension of the substack. -/
theorem isPerverse_stratumSheaf_iff {S : Finset (Fin w.length)} {U : OpenPart (braidStack w k)}
    (hU : ∀ (A : Type) [CommRing A] [Algebra k A] (x : (braidStack w k).Points A),
      x ∈ U.1 A ↔ Ideal.span ((entry · x) '' (S : Set (Fin w.length))) = ⊤) {d : ℕ}
    (hd : IsComplementDim U d) (u : (IntegerRing E)ˣ) {a : ℤ} :
    IsPerverse ((stratumSheaf k F u S)⟦a⟧) ↔ a = d := by
  have hd' : (w.length * (n + 2) + n - S.card : ℤ) = d := by
    have := (isComplementDim_iff_card hU).1 hd
    lia
  have h : IsPerverse ((stratumSheaf k F u S)⟦(d : ℤ)⟧) := by
    have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
    obtain ⟨q, hq⟩ : ∃ q : (IntegerRing E)ˣ, (q : IntegerRing E) = Nat.card k :=
      ⟨Units.map (algebraMap ℤ_[ℓ] (IntegerRing E)).toMonoidHom (isUnit_natCard k ℓ).unit, by simp⟩
    exact hd' ▸ isPerverse_shift_ofLattice (nonempty_singleFunctor_iso (Iso.refl _))
      (perverseDegrees_constant hq S u)
  refine ⟨fun ha ↦ eq_of_isPerverse (not_isZero_stratumSheaf u S) ha h, ?_⟩
  rintro rfl
  exact h

/-- The shift in terms of the number of the vanishing entries: every one of them lowers the
dimension by one. -/
theorem isPerverse_stratumSheaf_iff_card (S : Finset (Fin w.length)) (u : (IntegerRing E)ˣ)
    {a : ℤ} : IsPerverse ((stratumSheaf k F u S)⟦a⟧) ↔ a + S.card = w.length * (n + 2) + n := by
  obtain ⟨U, hU⟩ := exists_openPart_entries k S
  have h₁ : S.card ≤ w.length := (Finset.card_le_univ S).trans_eq (Fintype.card_fin _)
  obtain ⟨d, h₂⟩ := Nat.exists_eq_add_of_le'
    (h₁.trans ((Nat.le_mul_of_pos_right w.length (Nat.succ_pos (n + 1))).trans
      (Nat.le_add_right _ n)))
  rw [isPerverse_stratumSheaf_iff hU ((isComplementDim_iff_card hU).2 h₂.symm) u]
  lia

/-- Let `j` and `j'` be the inclusions of the open substacks where the entries of the positive and
of the negative crossings of a closed braid are invertible. The complex `j'_! j'^* j_* O`, with half
twists, is perverse up to a shift. For one crossing, it is `j_* O` or `j'_! O`. -/
theorem exists_isPerverse_openExtension (r : SquareRoot E k) {U U' : OpenPart (braidStack w k)}
    (hU : ∀ (A : Type) [CommRing A] [Algebra k A] (x : (braidStack w k).Points A),
      x ∈ U.1 A ↔ ∀ a, (w.get a).2 → IsUnit (entry a x))
    (hU' : ∀ (A : Type) [CommRing A] [Algebra k A] (x : (braidStack w k).Points A),
      x ∈ U'.1 A ↔ ∀ a, ¬ (w.get a).2 → IsUnit (entry a x)) :
    ∃ (h : constructibleComplex _ F E (openExtension F E U U')) (d : ℤ),
      IsPerverse (((twistShift _ F r w.length).obj ((ofLattice _ F E).obj ⟨_, h⟩))⟦d⟧) :=
  ⟨(exists_openExtension_braidStack_iso hU hU').1, _, isPerverse_openExtension r hU hU' _⟩

end

end WebsterWilliamson.Adic.IsPerverse.Sanity

namespace Supplements.WebsterWilliamson.Adic.IsPerverse

open CategoryTheory DerivedCategory Limits _root_.WebsterWilliamson QuotientStack
open _root_.WebsterWilliamson.Adic IsPerverse.Sanity FurtherNotions.WebsterWilliamson

section

variable (n : ℕ) (k : Type) [Field k]

/-- For the closure of the trivial braid, the space is the group. -/
theorem nonempty_space_iso :
    Nonempty ((braidStack (n := n) [] k).space ≅ (braidStack (n := n) [] k).group ⋙ forget _) := by
  have h (A : Type) [CommRing A] (a : Fin 1) : Function.Bijective
      (blockSubgroup.diagonal (A := A) (levelBlocks ([] : List (Fin (n - 1) × Bool)) a)) := by
    obtain rfl : a = Fin.last 0 := Subsingleton.elim _ _
    exact blockSubgroup.bijective_diagonal
  let e : (braidStack (n := n) [] k).group ⋙ forget _ ≅ (braidStack (n := n) [] k).space :=
    NatIso.ofComponents (fun A ↦ (Equiv.ofBijective _ ((Function.Bijective.piMap (h A)).comp
      (Equiv.curry (Fin 1) (Fin n) Aˣ).bijective)).toIso) fun f ↦ by
        ext t
        exact funext fun a ↦ (blockSubgroup.map_diagonal ..).symm
  exact ⟨e.symm⟩

/-- For the closure of the trivial braid, the group is a split torus. -/
theorem nonempty_group_mulEquiv (A : Type) [CommRing A] [Algebra k A] :
    Nonempty ((braidStack (n := n) [] k).Group A ≃* (Fin n → Aˣ)) :=
  ⟨MulEquiv.arrowCongr (Equiv.uniqueProd (Fin n) (Fin 1)) (.refl _)⟩

end

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F] [IsAlgClosure k F]
  {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)] {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}
  [FiniteDimensional ℚ_[ℓ] E]

theorem isPerverse_rankOneSheaf_iff {n : ℕ} {w : List (Fin (n - 1) × Bool)} {u : (IntegerRing E)ˣ}
    {a : ℤ} : IsPerverse ((rankOneSheaf (braidStack w k) F u)⟦a⟧) ↔ a = w.length * (n + 2) + n := by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  obtain ⟨K, i, rfl⟩ := exists_rankOneSystem_iso (w := w) (k := k) (F := F) (u := u)
  obtain ⟨q, hq⟩ : ∃ q : (IntegerRing E)ˣ, (q : IntegerRing E) = Nat.card k :=
    ⟨Units.map (algebraMap ℤ_[ℓ] (IntegerRing E)).toMonoidHom (isUnit_natCard k ℓ).unit, by simp⟩
  have h : IsPerverse ((rankOneSheaf (braidStack w k) F u)⟦(w.length * (n + 2) + n -
      (∅ : Finset (Fin w.length)).card : ℤ)⟧) :=
    isPerverse_shift_ofLattice i ((perverseDegrees ℓ (braidStack w k) F (IntegerRing E)).prop_of_iso
      ((shiftFunctorAdd' _ _ _ _ (zero_add _)).app _) (perverseDegrees_constant hq ∅ u))
  rw [Finset.card_empty, Nat.cast_zero, sub_zero] at h
  refine ⟨fun ha ↦ eq_of_isPerverse not_isZero_rankOneSheaf ha h, ?_⟩
  rintro rfl
  exact h

variable (k F E) in
/-- The constant sheaf on a split torus is perverse only up to the shift by the dimension of the
torus. This is so for the quotient by the torus itself, although this stack has dimension zero. -/
theorem exists_torus (n : ℕ) : ∃ (S : QuotientStack k) (_ : S.IsAlgebraic) (O : ModuleSystem S F E)
    (h : constructibleComplex S F E ((Plus.singleFunctor _ 0).obj O)),
      Nonempty (S.space ≅ S.group ⋙ forget _) ∧
      (∀ (A : Type) [CommRing A] [Algebra k A], Nonempty (S.Group A ≃* (Fin n → Aˣ))) ∧
      O.obj = Weil.constantSystem S F (1 : Aut (localCohomology.ringModIdeals
        (localCohomology.idealPowersDiagram (.span {(ℓ : IntegerRing E)})))) ∧
      ∀ a : ℤ, IsPerverse (((ofLattice S F E).obj ⟨_, h⟩)⟦a⟧) ↔ a = n :=
  ⟨braidStack (n := n) [] k, inferInstance, _, constructibleComplex_rankOneSystem _ F 1,
    nonempty_space_iso n k, fun A _ _ ↦ nonempty_group_mulEquiv n k A,
    congrArg (Weil.constantSystem _ F) (map_one (scalarAut _)), fun _ ↦
      isPerverse_rankOneSheaf_iff.trans (by simp)⟩

end Supplements.WebsterWilliamson.Adic.IsPerverse
