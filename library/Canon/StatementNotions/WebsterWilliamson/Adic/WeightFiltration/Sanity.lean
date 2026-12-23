import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.BraidWeightFiltration
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.DiagramFiltrations
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.RankOneShifts
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.FiltrationUnique
import Canon.Lemmas.StatementNotions.WebsterWilliamson.TripleValues
import Canon.StatementNotions.WebsterWilliamson.Adic.Hypercohomology.Sanity
import Canon.StatementNotions.WebsterWilliamson.Adic.WeightFiltration
import Canon.StatementNotions.WebsterWilliamson.FilteredObject.Sanity
import Canon.Lemmas.Supplements.WebsterWilliamson.PerverseExtensions

/-!
# Tests of weight filtrations and the chromatographic spectral sequence

* A complex is pure of weight `v` if and only if it has a filtration with pure pieces, only one of them,
  which stands in the position `v`. A sheaf that is not mixed has no filtration with pure pieces.
* The sheaf of a closed braid has exactly one weight filtration. If the braid has one crossing, then
  there are at least two graded pieces.
* The zero complex has a filtration with pure pieces that does not consist of perverse sheaves. A
  weight filtration of the zero complex has no graded pieces.
* A filtration with pure pieces consists of perverse sheaves if and only if one shift makes the
  complex and all graded pieces perverse.
* The first page of the chromatographic spectral sequence is the hypercohomology of the graded
  pieces. The second page is the homology of the global chromatographic complex.
* The late pages are the graded pieces of a finite filtration of the hypercohomology of the complex.
* The second page for the trivial braid on `n` strands is the tensor product of the cohomology of
  the torus of rank `n` with that of its classifying stack.
* The second page for an inverse crossing of two strands is, up to a shift, the one of the trivial
  braid on one strand. Both closures are unknots.
-/

namespace WebsterWilliamson.Adic.PureFiltration.Sanity

open CategoryTheory Limits SpectralObject FurtherNotions.WebsterWilliamson
open Supplements.WebsterWilliamson

noncomputable section

theorem nonempty_page_two_iso_homology {C A : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ]
    [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Category* A]
    [Abelian A] (W : Triangulated.SpectralObject C EInt)
    (hW : ∃ a b : ℤ, (∀ i ≤ a, IsZero (W.quotient (bot_le : ⊥ ≤ (i : EInt)))) ∧
      ∀ i ≥ b, IsZero (W.quotient (le_top : (i : EInt) ≤ ⊤))) (H : C ⥤ A) [H.IsHomological] {q : ℤ}
    {G : C ⥤ A} [G.PreservesZeroMorphisms] (e : shiftFunctor C q ⋙ H ≅ G) (p : ℤ) :
    Nonempty (((filtrationSpectralSequence W hW H).1.page 2).X (p, q) ≅
      ((G.mapHomologicalComplex _).obj (gradedComplex W antitone_coe_neg)).homology p) :=
  (FilteredObjectSanity.nonempty_page_two_iso W hW H p q).map
    (· ≪≫ HomologicalComplex.homologyMapIso ((NatIso.mapHomologicalComplex e _).app _) p)

section Filtration

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} [S.IsAlgebraic] {F : Type} [Field F]
  [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]
  {K : RationalComplex S F E}

/-- If a filtration has only one graded piece, then this is the complex. -/
theorem nonempty_graded_iso (W : PureFiltration K) {v : ℤ} (h : ∀ i ≠ v, IsZero (W.graded i)) :
    Nonempty (W.graded v ≅ K) :=
  (nonempty_graded_iso_of_isZero W.finite h).map (· ≪≫ W.iso)

/-- A complex is pure of weight `v` if and only if it has a filtration with pure pieces, only one of
them, which stands in the position `v`. -/
theorem isPure_iff {v : ℤ} :
    IsPure v K ↔ ∃ W : PureFiltration K, ∀ i ≠ v, IsZero (W.graded i) := by
  refine ⟨fun h ↦ ?_, fun ⟨W, hW⟩ ↦
    (IsPure v).prop_of_iso (nonempty_graded_iso W hW).some (W.isPure v)⟩
  obtain ⟨W, ⟨e⟩, hf, ⟨e'⟩, hW⟩ := exists_single K v
  refine ⟨⟨W, e, hf, fun i ↦ ?_⟩, hW⟩
  obtain rfl | hi := eq_or_ne i v
  · exact (IsPure i).prop_of_iso e'.symm h
  · exact FurtherNotions.WebsterWilliamson.isPure_of_isZero (hW i hi) i

/-- A filtration with only one graded piece consists of perverse sheaves if and only if a shift makes
the complex perverse. -/
theorem isPerverse_iff (W : PureFiltration K) {v : ℤ} (h : ∀ i ≠ v, IsZero (W.graded i)) :
    W.IsPerverse ↔ ∃ d : ℤ, Adic.IsPerverse.shift d K := by
  refine exists_congr fun d ↦ ⟨fun h' ↦ Adic.IsPerverse.prop_of_iso
    ((shiftFunctor _ d).mapIso W.iso) (h' bot_le), fun hK _ _ ↦
      isPerverse_shift_quotient W.finite fun i ↦ ?_⟩
  obtain rfl | hi := eq_or_ne i v
  · exact Adic.IsPerverse.prop_of_iso
      ((shiftFunctor _ d).mapIso (nonempty_graded_iso W h).some.symm) hK
  · exact FurtherNotions.WebsterWilliamson.isPerverse_of_isZero
      ((shiftFunctor _ d).map_isZero (h i hi))

variable (S F E) in
theorem nonempty_shift_hypercohomology_iso (n : ℤ) :
    Nonempty (shiftFunctor _ n ⋙ hypercohomology S F E 0 ≅ hypercohomology S F E n) :=
  (hypercohomology.Sanity.nonempty_shift_iso n 0).map (· ≪≫ eqToIso (by rw [add_zero]))

/-- **The first page** is the hypercohomology of the graded pieces. -/
theorem nonempty_spectralSequence_one_iso (W : PureFiltration K) (p q : ℤ) :
    Nonempty ((W.spectralSequence.page 1).X (p, q) ≅
      (hypercohomology S F E (p + q)).obj (W.graded (-p))) := by
  obtain ⟨e⟩ := FilteredObjectSanity.nonempty_page_one_iso W.toSpectralObject W.finite
    (hypercohomology S F E 0) p q
  exact (nonempty_shift_hypercohomology_iso S F E (p + q)).map (e ≪≫ ·.app _)

/-- **The second page** is the homology of the global chromatographic complex: the hypercohomology
of the complex of the graded pieces, whose differentials are the boundary maps between them. -/
theorem nonempty_spectralSequence_two_iso (W : PureFiltration K) (p q : ℤ) :
    Nonempty ((W.spectralSequence.page 2).X (p, q) ≅
      (((hypercohomology S F E q).mapHomologicalComplex _).obj
        (gradedComplex W.toSpectralObject antitone_coe_neg)).homology p) := by
  obtain ⟨e⟩ := nonempty_shift_hypercohomology_iso S F E q
  exact nonempty_page_two_iso_homology W.toSpectralObject W.finite _ e p

/-- **Convergence**: the late pages are the graded pieces of a finite filtration of the
hypercohomology. -/
theorem convergesTo (W : PureFiltration K) :
    ConvergesTo W.spectralSequence fun n ↦ (hypercohomology S F E n).obj K :=
  (FilteredObjectSanity.convergesTo _ W.finite (hypercohomology S F E 0) W.iso).of_iso fun n ↦
    (nonempty_shift_hypercohomology_iso S F E n).map (·.app K)

/-- **The gradings**: the part with the indices `j`, `m` and `l` of the first page is the part of
weight `j - m` of the hypercohomology in degree `j - l` of the graded piece `l`. -/
theorem nonempty_page_one_iso (W : PureFiltration K) (j m l : ℤ) :
    Nonempty (W.page 1 j m l ≅ (weightFunctor (Nat.card k) (j - m)).obj
      ((hypercohomology S F E (j - l)).obj (W.graded l))) := by
  obtain ⟨e⟩ := nonempty_spectralSequence_one_iso W (-l) j
  rw [neg_neg, neg_add_eq_sub] at e
  exact ⟨(weightFunctor _ _).mapIso e⟩

/-- A pure complex of weight `v` has a filtration for which all pages are its
hypercohomology, in the part with `l = v`. -/
theorem exists_page_iso {v : ℤ} (h : IsPure v K) : ∃ W : PureFiltration K, ∀ (i : ℤ) (hi : 1 ≤ i)
    (j m : ℤ), (∀ l ≠ v, IsZero (W.page i j m l)) ∧
      Nonempty (W.page i j m v ≅ (weightFunctor (Nat.card k) (j - m)).obj
        ((hypercohomology S F E (j - v)).obj K)) := by
  obtain ⟨W, hW⟩ := isPure_iff.1 h
  refine ⟨W, fun i hi j m ↦ ?_⟩
  have h₁ : ∀ p ≠ -v, ∀ q, IsZero ((W.spectralSequence.page 1).X (p, q)) := fun p hp q ↦
    ((hypercohomology S F E _).map_isZero (hW (-p) (by lia))).of_iso
      (nonempty_spectralSequence_one_iso W p q).some
  obtain ⟨h₂, h₃⟩ := nonempty_page_iso_of_isZero _ h₁ i hi
  obtain ⟨e⟩ := nonempty_page_one_iso W j m v
  exact ⟨fun l hl ↦ (weightFunctor _ _).map_isZero (h₂ (-l) (by lia) j),
    ⟨(weightFunctor _ _).mapIso (h₃ j).some ≪≫ e ≪≫ (hypercohomology S F E (j - v) ⋙
      weightFunctor _ _).mapIso (nonempty_graded_iso W hW).some⟩⟩

end Filtration

section Braids

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k] [Fintype k] {F : Type}
  [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

/-- The constant sheaf of rank one on which the Frobenius automorphism acts by the unit `u` has a
filtration with pure pieces if and only if `u` is a Weil number. Otherwise it is not mixed. -/
theorem nonempty_rankOneSheaf_iff {u : (IntegerRing E)ˣ} :
    Nonempty (PureFiltration (rankOneSheaf (braidStack w k) F u)) ↔ ∃ v, IsWeilNumber (Nat.card k)
      v (algebraMap (IntegerRing E) (AlgebraicClosure (FractionRing (IntegerRing E))) u) :=
  ⟨fun ⟨W⟩ ↦ exists_isWeilNumber_of_graded W.iso W.finite fun i ↦ ⟨i, (W.isPure i).1⟩,
    fun ⟨_, hv⟩ ↦ (isPure_iff.1 (isPure_rankOneSheaf_iff.2 hv)).nonempty⟩

variable (w k F E) in
/-- The zero complex has a filtration that does not consist of perverse sheaves. A shift makes
each of its graded pieces perverse, but no shift does so for all of them. -/
theorem exists_not_isPerverse : ∃ (K : RationalComplex (braidStack w k) F E)
    (W : PureFiltration K), IsZero K ∧ (∀ i, ∃ d : ℤ, Adic.IsPerverse.shift d (W.graded i)) ∧
      ¬ W.IsPerverse := by
  obtain ⟨W, h₀, hW, h, h'⟩ := exists_spectralObject_not_isPerverse w k F E
  exact ⟨_, ⟨W, .refl _, hW, fun i ↦ (h i).1⟩, h₀, fun i ↦ (h i).2,
    fun ⟨d, hd⟩ ↦ h' ⟨d, fun _ ↦ hd _⟩⟩

variable {r : SquareRoot E k}

/-- The sheaf of a closed braid has a weight filtration. -/
theorem nonempty_weightFiltration :
    Nonempty (WeightFiltration (diagramSheaf F (uncolouredClosure w) r)) :=
  exists_isPerverse_diagramSheaf.elim fun W h ↦ ⟨⟨W, h⟩⟩

/-- **Uniqueness**: the sheaf of a closed braid has only one weight filtration. -/
theorem nonempty_iso (W W' : WeightFiltration (diagramSheaf F (uncolouredClosure w) r)) :
    Nonempty (W.toSpectralObject ≅ W'.toSpectralObject) := by
  have h (W : WeightFiltration (diagramSheaf F (closedBraid w 1) r)) :
      IsFiltration Adic.IsPerverse IsPure (diagramSheaf F (closedBraid w 1) r) W.toSpectralObject :=
    ⟨⟨W.iso⟩, W.finite, W.isPerverse.imp fun d hd ↦
      ⟨Adic.IsPerverse.prop_of_iso ((shiftFunctor _ d).mapIso W.iso) (hd _), fun _ ↦ hd _⟩,
      W.isPure⟩
  exact nonempty_iso_of_isFiltration_diagramSheaf (h W) (h W')

/-- The sheaf of a closed braid with one crossing is not pure. -/
theorem not_isPure_crossing (i : Fin (n - 1)) (s : Bool) (v : ℤ) :
    ¬ IsPure v (diagramSheaf F (uncolouredClosure [(i, s)]) r) := fun h ↦ by
  obtain ⟨e, hK⟩ := isPerverse_letterCell [(i, s)] F r
  have hφ := isIsomorphism_closedBraidMap [(i, s)] k
  obtain ⟨e'⟩ := nonempty_inverseImage_diagramSheaf_iso r
    (constructibleComplex_letterCell [(i, s)] k F E) hφ.isEquivalence.isSmooth
  obtain ⟨W, hW⟩ := isPure_iff.1 ((IsPure v).prop_of_iso e' (isPure_inverseImage _ h))
  obtain ⟨W', -⟩ := Weil.WeightFiltration.exists_forall_nonempty_iso (w := [(i, s)]) (F := F) r
  obtain ⟨e₁⟩ := nonempty_weightFiltration_iso e ((isPerverse_iff W hW).2 ⟨_, hK⟩) W'
  obtain ⟨e₂⟩ := SpectralObject.nonempty_graded_iso e₁ v
  exact not_isPure_one_crossing i s r v ((Weil.IsPure v).prop_of_iso (e₂.symm ≪≫
    (toWeilRational _ F E).mapIso (nonempty_graded_iso W hW).some ≪≫ e.some) (W'.2.2.2.2 v))

/-- The weight filtrations of the sheaf of a closed braid with one crossing have at least two graded
pieces. -/
theorem exists_not_isZero_graded {i : Fin (n - 1)} {s : Bool}
    (W : PureFiltration (diagramSheaf F (uncolouredClosure [(i, s)]) r)) :
    ∃ a b : ℤ, a ≠ b ∧ ¬ IsZero (W.graded a) ∧ ¬ IsZero (W.graded b) := by
  by_contra! h
  obtain ⟨v, hv⟩ : ∃ v, ∀ j ≠ v, IsZero (W.graded j) := by
    by_cases h₀ : ∃ v, ¬ IsZero (W.graded v)
    · exact h₀.imp fun v hv j hj ↦ h v j hj.symm hv
    · exact ⟨0, fun j _ ↦ not_not.1 (not_exists.1 h₀ j)⟩
  exact not_isPure_crossing i s v (isPure_iff.2 ⟨W, hv⟩)

variable (j a l : ℤ)

/-- **The trivial braid** on `n` strands. The second page is the cohomology of a torus of rank `n`,
with classes of degree `a` and weight `2 a`, times the cohomology of its classifying stack, with
classes of degree and weight `2 m`. -/
theorem finrank_page_nil
    {W : PureFiltration (diagramSheaf F (uncolouredClosure ([] : List (Fin (n - 1) × Bool))) r)}
    (hW : W.IsPerverse) : Module.finrank (AlgebraicClosure ℚ_[ℓ]) (W.page 2 j (-a) l) =
      if l = 0 ∧ 0 ≤ a ∧ a ≤ j ∧ Even (j - a) then
        n.choose a.toNat * n.multichoose ((j - a) / 2).toNat else 0 := by
  obtain ⟨e⟩ := nonempty_page_diagramSheaf_equiv hW j (-a) l
  rw [neg_neg, ← sub_eq_add_neg] at e
  rw [e.finrank_eq, finrank_tripleHomology_nil]

/-- **The inverse crossing** of two strands, whose closure is an unknot. -/
theorem finrank_page_inverse
    {W : PureFiltration (diagramSheaf F (uncolouredClosure [((0 : Fin (2 - 1)), false)]) r)}
    (hW : W.IsPerverse) : Module.finrank (AlgebraicClosure ℚ_[ℓ]) (W.page 2 j (-a) l) =
      if l = -1 ∧ (a = 1 ∨ a = 2) ∧ a ≤ j + 1 ∧ Odd (j - a) then 1 else 0 := by
  obtain ⟨e⟩ := nonempty_page_diagramSheaf_equiv hW j (-a) l
  rw [neg_neg, ← sub_eq_add_neg] at e
  rw [e.finrank_eq, finrank_tripleHomology_inverse]

end Braids

end

end WebsterWilliamson.Adic.PureFiltration.Sanity

namespace Supplements.WebsterWilliamson.Adic.WeightFiltration

open CategoryTheory Limits _root_.WebsterWilliamson _root_.WebsterWilliamson.Adic
open _root_.WebsterWilliamson.SpectralObject FurtherNotions.WebsterWilliamson Pretriangulated

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F] [IsAlgClosure k F]
  {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)] {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}
  [FiniteDimensional ℚ_[ℓ] E]

/-- A filtration consists of perverse sheaves if and only if one shift makes the complex and all
graded pieces perverse. -/
theorem isPerverse_iff_graded {S : QuotientStack k} [S.IsAlgebraic] {K : RationalComplex S F E}
    (W : PureFiltration K) : W.IsPerverse ↔
      ∃ d : ℤ, Adic.IsPerverse (K⟦d⟧) ∧ ∀ i, Adic.IsPerverse ((W.graded i)⟦d⟧) :=
  exists_congr fun d ↦
    ⟨fun h ↦ ⟨Adic.IsPerverse.prop_of_iso ((shiftFunctor _ d).mapIso W.iso) (h _), fun _ ↦ h _⟩,
      fun h _ _ ↦ isPerverse_shift_quotient W.finite h.2⟩

/-- A filtration of the zero object in the category of perverse sheaves has no graded pieces. -/
theorem isZero_graded {n : ℕ} {w : List (Fin (n - 1) × Bool)}
    {K : RationalComplex (braidStack w k) F E} (hK : IsZero K) {W : PureFiltration K}
    (hW : W.IsPerverse) (i : ℤ) : IsZero (W.graded i) := by
  obtain ⟨d, hd⟩ := hW
  have h₀ (j : EInt) : IsZero (W.quotient (bot_le : ⊥ ≤ j)) := by
    have hT := W.triangle_distinguished (homOfLE (bot_le : ⊥ ≤ j)) (homOfLE le_top)
    have := (Triangle.isZero₂_iff_isIso₃ _ hT).1 (hK.of_iso W.iso)
    refine isZero_of_isPerverse_shift (wellFounded_openPart_braidStack w k)
      (fun U hU ↦ exists_isComplementDim (fun _ _ _ ↦ braidStack.existsUnique_mapPoint) hU.1)
      (hd bot_le) ?_ (lt_one_add d)
    exact Adic.IsPerverse.prop_of_iso ((shiftFunctor _ d).mapIso (asIso (W.triangle _ _).mor₃) ≪≫
      (shiftFunctorAdd' _ 1 d (1 + d) rfl).symm.app _) (hd le_top)
  have hT := W.triangle_distinguished (homOfLE (bot_le : ⊥ ≤ ((i - 1 : ℤ) : EInt)))
    (homOfLE (WithBotTop.coe_le_coe.2 (sub_one_lt i).le))
  exact (Triangle.isZero₃_iff _ hT).2 ⟨(h₀ i).eq_of_src _ _,
    ((shiftFunctor _ (1 : ℤ)).map_isZero (h₀ _)).eq_of_tgt _ _⟩

end Supplements.WebsterWilliamson.Adic.WeightFiltration
