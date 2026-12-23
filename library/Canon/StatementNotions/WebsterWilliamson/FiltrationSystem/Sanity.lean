import Canon.Lemmas.StatementNotions.WebsterWilliamson.FiltrationConvergence
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.CrossingPieces
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.WeightFiltration
import Canon.Lemmas.StatementNotions.WebsterWilliamson.TripleValues
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.MixedFiltrations
import Canon.StatementNotions.WebsterWilliamson.FiltrationSystem
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.FiltrationUnique

/-!
# Tests of the weight filtrations and the geometric invariant

* A pure shifted perverse complex of weight `v` has a weight filtration. It has only one graded
  piece, in the position `v`. A sheaf that is not mixed has no weight filtration.
* The sheaf of a closed braid has a weight filtration. For one crossing the graded pieces are the
  constant sheaf and the constant sheaf on the closed stratum, in the positions `0` and `1`, or `0`
  and `-1` for an inverse crossing.
* The zero complex, the constant sheaves on the closures of strata and the sheaves of closed braids
  have only one weight filtration. So the geometric invariants do not depend on the filtration.
* The first page of the chromatographic spectral sequence, with its differentials, is the global
  chromatographic complex: the hypercohomology of the complex of the graded pieces. The second page
  is its homology.
* The late pages are the graded pieces of a finite filtration of the hypercohomology of the complex.
* The second page for the trivial braid on `n` strands is the tensor product of the cohomology of
  the torus of rank `n` with that of its classifying stack.
* The second page for an inverse crossing of two strands is, up to a shift, the one of the trivial
  braid on one strand. Both closures are unknots.
-/

namespace WebsterWilliamson.Weil.WeightFiltration.Sanity

open CategoryTheory Limits Pretriangulated SpectralObject

noncomputable section

/-- The value of a shifted functor on a shifted object. -/
private theorem nonempty_shift_obj_iso {C A : Type*} [Category* C] [Category* A] [HasShift C ℤ]
    {H G : C ⥤ A} {X Y : C} {p q : ℤ} (e : X ≅ Y⟦p⟧) (e' : shiftFunctor C (p + q) ⋙ H ≅ G) :
    Nonempty ((shiftFunctor C q ⋙ H).obj X ≅ G.obj Y) :=
  ⟨H.mapIso ((shiftFunctor C q).mapIso e ≪≫ ((shiftFunctorAdd C p q).app Y).symm) ≪≫ e'.app Y⟩

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k] [Fintype k] {F : Type}
  [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

section General

variable {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {W : Triangulated.SpectralObject C EInt} {K : C}
  (hK : Nonempty (W.quotient (bot_le : (⊥ : EInt) ≤ ⊤) ≅ K))
  (hW : ∃ a b : ℤ, (∀ i ≤ a, IsZero (W.quotient (bot_le : ⊥ ≤ (i : EInt)))) ∧
    ∀ i ≥ b, IsZero (W.quotient (le_top : (i : EInt) ≤ ⊤)))

include hK hW in
/-- If a finite filtration has only one graded piece, then this is the object. -/
theorem nonempty_graded_iso_of_isZero {v : ℤ} (h : ∀ i ≠ v, IsZero (W.graded i)) :
    Nonempty (W.graded v ≅ K) := by
  obtain ⟨e⟩ := hK
  obtain ⟨a, b, ha, hb⟩ := hW
  have key {i j : EInt} (hij : i ≤ j) (hv : ∀ l : ℤ, i < l → l ≤ j → l ≠ v) :
      IsZero (W.quotient hij) :=
    prop_quotient W ha hb (fun _ ↦ id) (fun T hT ↦ T.isZero₂_of_isZero₁₃ hT) hij
      fun l hl hl' ↦ h l (hv l hl hl')
  have h₁ := W.triangle_distinguished (homOfLE (bot_le : ⊥ ≤ ((v - 1 : ℤ) : EInt)))
    (homOfLE (WithBotTop.coe_le_coe.2 (sub_one_lt v).le))
  have h₂ := W.triangle_distinguished (homOfLE (bot_le : ⊥ ≤ (v : EInt))) (homOfLE le_top)
  have i₁ := (Triangle.isZero₁_iff_isIso₂ _ h₁).1 (key bot_le fun l _ hl ↦ by
    have := WithBotTop.coe_le_coe.1 hl
    lia)
  have i₂ := (Triangle.isZero₃_iff_isIso₁ _ h₂).1 (key le_top fun l hl _ ↦ by
    have := WithBotTop.coe_lt_coe.1 hl
    lia)
  exact ⟨(@asIso _ _ _ _ _ i₁).symm ≪≫ @asIso _ _ _ _ _ i₂ ≪≫ e⟩

end General

section Filtration

variable {K : RationalComplex (braidStack w k) F E}

/-- A pure shifted perverse complex of weight `v` has a weight filtration with one graded piece. -/
theorem exists_of_isPure {v d : ℤ} (h : IsPerverse (K⟦d⟧)) (h' : IsPure v K) :
    ∃ W : WeightFiltration K, Nonempty (W.toSpectralObject.graded v ≅ K) ∧
      ∀ i ≠ v, IsZero (W.toSpectralObject.graded i) := by
  obtain ⟨W, hW, hv⟩ := IsFiltration.exists_single (fun _ ↦ isPerverse_isPure_of_isZero) h h'
  exact ⟨⟨W, hW⟩, hv⟩

/-- The constant sheaf of rank one on which the Frobenius automorphism acts by the unit `u` has a
weight filtration if and only if `u` is a Weil number. Otherwise it is not mixed. -/
theorem nonempty_rankOneSheaf_iff {u : (IntegerRing E)ˣ} :
    Nonempty (WeightFiltration (rankOneSheaf (braidStack w k) F u)) ↔ ∃ v, IsWeilNumber (Nat.card k)
      v (algebraMap (IntegerRing E) (AlgebraicClosure (FractionRing (IntegerRing E))) u) := by
  refine ⟨fun ⟨W⟩ ↦ exists_isWeilNumber_of_weightFiltration W, fun ⟨v, hv⟩ ↦ ?_⟩
  obtain ⟨d, hd⟩ := exists_isPerverse_rankOneSheaf (w := w) (k := k) (F := F) (u := u)
  obtain ⟨W, -⟩ := exists_of_isPure hd (hasWeight_rankOneSheaf hv le_rfl le_rfl)
  exact ⟨W⟩

/-- The weight filtration of a zero complex has no graded pieces. -/
theorem isZero_graded (hK : IsZero K) (W : WeightFiltration K) (i : ℤ) :
    IsZero (W.toSpectralObject.graded i) :=
  isZero_graded_of_isZero hK W.2 i

/-- The weight filtration of the constant sheaf on the closure of a stratum has only one graded
piece. Its position is the weight. -/
theorem isZero_graded_iff {S : Finset (Fin w.length)} (r : SquareRoot E k) {v : ℤ}
    (W : WeightFiltration (stratumSheaf k F S (r.1 ^ v))) (i : ℤ) :
    IsZero (W.toSpectralObject.graded i) ↔ i ≠ v := by
  obtain ⟨⟨e⟩, h⟩ := isZero_graded_of_isFiltration r W.2
  refine ⟨?_, h i⟩
  rintro hi rfl
  exact not_isZero_stratumSheaf _ (hi.of_iso e.symm)

/-- The sheaf of a closed braid has a weight filtration. -/
theorem nonempty_braidSheaf (r : SquareRoot E k) : Nonempty (WeightFiltration (braidSheaf w F r)) :=
  nonempty_subtype.2 (exists_spectralObject_braidSheaf w F r)

/-- The sheaf of a closed braid has only one weight filtration. -/
theorem nonempty_iso {r : SquareRoot E k} (W W' : WeightFiltration (braidSheaf w F r)) :
    Nonempty (W.toSpectralObject ≅ W'.toSpectralObject) :=
  nonempty_iso_of_isFiltration W.2 W'.2

/-- The sheaf of a closed braid with one crossing is not a graded piece of its weight filtration. -/
theorem isEmpty_graded_iso {i : Fin (n - 1)} {s : Bool} {r : SquareRoot E k}
    (W : WeightFiltration (braidSheaf [(i, s)] F r)) (v : ℤ) :
    IsEmpty (W.toSpectralObject.graded v ≅ braidSheaf [(i, s)] F r) :=
  ⟨fun e ↦ not_isPure_one_crossing i s r v ((IsPure v).prop_of_iso e (W.2.2.2.2 v))⟩

/-- If a weight filtration has only one graded piece, then this is the complex. -/
theorem nonempty_graded_iso {K : RationalComplex (braidStack w k) F E} (W : WeightFiltration K)
    {v : ℤ} (h : ∀ i ≠ v, IsZero (W.toSpectralObject.graded i)) :
    Nonempty (W.toSpectralObject.graded v ≅ K) :=
  nonempty_graded_iso_of_isZero W.2.1 W.2.2.1 h

/-- The weight filtration of the sheaf of a closed braid with one crossing has two graded pieces. In
the position `0` it is the shifted constant sheaf. The other one is the constant sheaf on the closed
stratum, in the position `1` for a crossing and `-1` for an inverse crossing. -/
theorem nonempty_graded_one_crossing_iso {i : Fin (n - 1)} {s : Bool} {r : SquareRoot E k}
    (W : WeightFiltration (braidSheaf [(i, s)] F r)) {v : ℤ} (hv : v = if s then 1 else -1) :
    Nonempty (W.toSpectralObject.graded 0 ≅ (stratumSheaf k F ∅ (r.1 ^ (-1 : ℤ)))⟦(1 : ℤ)⟧) ∧
      Nonempty (W.toSpectralObject.graded v ≅ stratumSheaf k F Finset.univ (r.1 ^ v)) ∧
        ∀ j, j ≠ 0 → j ≠ v → IsZero (W.toSpectralObject.graded j) :=
  Weil.nonempty_graded_one_crossing_iso W.2 hv

/-- The first page is the hypercohomology of the graded pieces. -/
theorem nonempty_page_one_iso (W : WeightFiltration K) (p q : ℤ) :
    Nonempty ((W.spectralSequence.page 1).X (p, q) ≅
      (hypercohomology _ F E (p + q)).obj (W.toSpectralObject.graded (-p))) := by
  obtain ⟨e⟩ := nonempty_gradedComplex_X_iso W.1 p
  let e₀ : shiftFunctor _ (p + q) ⋙ hypercohomology (braidStack w k) F E 0 ≅
      hypercohomology _ F E (p + q) :=
    hypercohomologyShiftIso _ F E (p + q) 0 ≪≫ eqToIso (by rw [add_zero])
  let := Functor.ShiftSequence.tautological (hypercohomology (braidStack w k) F E 0) ℤ
  exact (nonempty_shift_obj_iso e e₀).map
    fun e' ↦ firstPageIso W.1 (hypercohomology _ F E 0) p q ≪≫ e'

set_option maxHeartbeats 1000000 in
/-- The graded pieces form the local chromatographic complex `M`, whose differentials are the
boundary maps between neighbouring pieces. The first page with its differentials is the
hypercohomology of `M`, the global chromatographic complex. The second page is its homology. -/
theorem exists_isGradedComplex (W : WeightFiltration K) :
    ∃ M : CochainComplex (RationalComplex (braidStack w k) F E) ℤ, IsGradedComplex K M ∧
      (∀ p, Nonempty (M.X p ≅ (W.toSpectralObject.graded (-p))⟦p⟧)) ∧
      (∃ e : ∀ p q, (W.spectralSequence.page 1).X (p, q) ≅ (hypercohomology _ F E q).obj (M.X p),
        ∀ p q, (W.spectralSequence.page 1).d (p, q) (p + 1, q) ≫ (e (p + 1) q).hom =
          (e p q).hom ≫ (hypercohomology _ F E q).map (M.d p (p + 1))) ∧
      ∀ p q, Nonempty ((W.spectralSequence.page 2).X (p, q) ≅
        (((hypercohomology (braidStack w k) F E q).mapHomologicalComplex _).obj M).homology p) := by
  have hW := W.2
  revert hW
  rintro ⟨⟨e⟩, ⟨a, b, ha, hb⟩, -⟩
  let e₀ (q : ℤ) : shiftFunctor _ q ⋙ hypercohomology (braidStack w k) F E 0 ≅
      hypercohomology _ F E q :=
    hypercohomologyShiftIso _ F E q 0 ≪≫ eqToIso (by rw [add_zero])
  let := Functor.ShiftSequence.tautological (hypercohomology (braidStack w k) F E 0) ℤ
  refine ⟨_, (isGradedComplex_gradedComplex W.1 ha hb).of_iso e, nonempty_gradedComplex_X_iso W.1,
    ⟨fun p q ↦ firstPageIso W.1 (hypercohomology _ F E 0) p q ≪≫ (e₀ q).app _, fun p q ↦ ?_⟩,
    fun p q ↦ ⟨secondPageIso W.1 (hypercohomology _ F E 0) p q ≪≫
      HomologicalComplex.homologyMapIso ((NatIso.mapHomologicalComplex (e₀ q) _).app _) p⟩⟩
  have h := firstPageIso_comm W.1 (hypercohomology _ F E 0) (p := p) rfl q
  exact (Category.assoc ..).symm.trans ((congrArg (· ≫ (e₀ q).hom.app _) h.symm).trans
    ((Category.assoc ..).trans ((congrArg (_ ≫ ·) ((e₀ q).hom.naturality _)).trans
      (Category.assoc ..).symm)))

/-- The late pages are the graded pieces of a finite filtration of the hypercohomology. -/
theorem exists_filtration (W : WeightFiltration K) (m : ℤ) :
    ∃ (H : Rep.{1} (AlgebraicClosure ℚ_[ℓ]) (Multiplicative ℤ)) (V : ℤ →o Subobject H) (r₀ : ℤ),
      Nonempty (H ≅ (hypercohomology _ F E m).obj K) ∧ (∃ a b, V a = ⊥ ∧ V b = ⊤) ∧
        ∀ r, r₀ ≤ r → ∀ (hr : 1 ≤ r) (p : ℤ),
          Nonempty ((W.spectralSequence.page r).X (p, m - p) ≅
            cokernel ((V (-p - 1)).ofLE (V (-p)) (V.monotone (sub_one_lt (-p)).le))) := by
  obtain ⟨H, V, r₀, ⟨e⟩, h⟩ := SpectralObject.exists_filtration
    (hypercohomology (braidStack w k) F E 0) W.2.1.some W.2.2.1 m
  let e₀ : shiftFunctor _ m ⋙ hypercohomology (braidStack w k) F E 0 ≅ hypercohomology _ F E m :=
    hypercohomologyShiftIso _ F E m 0 ≪≫ eqToIso (by rw [add_zero])
  exact ⟨H, V, r₀, ⟨e ≪≫ e₀.app _⟩, h⟩

end Filtration

section Values

variable {r : SquareRoot E k}

/-- The geometric invariants do not depend on the weight filtration. -/
theorem nonempty_page_iso (W W' : WeightFiltration (braidSheaf w F r)) (i : ℤ) (hi : 1 ≤ i)
    (j a l : ℤ) : Nonempty (W.page i j a l ≅ W'.page i j a l) :=
  (nonempty_spectralSequence_iso (hypercohomology _ F E 0) (nonempty_iso W W')).map fun e ↦
    (weightFunctor _ _).mapIso
      ((SpectralSequence.pageFunctor _ _ _ i ⋙ HomologicalComplex.eval _ _ (-l, j)).mapIso e)

set_option maxHeartbeats 1000000 in
/-- The first geometric invariant is the hypercohomology of the graded pieces. The second one is the
homology of the global chromatographic complex. Both are divided into the parts of each weight. -/
theorem exists_page_iso (W : WeightFiltration (braidSheaf w F r)) :
    ∃ M : CochainComplex (RationalComplex (braidStack w k) F E) ℤ,
      IsGradedComplex (braidSheaf w F r) M ∧ ∀ j a l,
        Nonempty (W.page 1 j a l ≅ (weightFunctor (Nat.card k) (j - a)).obj
          ((hypercohomology _ F E (-l + j)).obj (W.toSpectralObject.graded l))) ∧
        Nonempty (W.page 2 j a l ≅ (weightFunctor (Nat.card k) (j - a)).obj
          ((((hypercohomology (braidStack w k) F E j).mapHomologicalComplex _).obj M).homology
            (-l))) := by
  have hW := exists_isGradedComplex W
  revert hW
  rintro ⟨M, hM, -, -, h⟩
  refine ⟨M, hM, fun j a l ↦ ⟨?_, (h (-l) j).map (weightFunctor _ _).mapIso⟩⟩
  have h₁ := nonempty_page_one_iso W (-l) j
  rw [neg_neg] at h₁
  exact h₁.map (weightFunctor _ _).mapIso

/-- The trivial braid on `n` strands has a weight filtration. The second page is the cohomology of a
torus of rank `n`, with classes of degree `a` and weight `2 a`, times the cohomology of its
classifying stack, with classes of degree and weight `2 m`. -/
theorem finrank_page_nil :
    Nonempty (WeightFiltration (braidSheaf ([] : List (Fin (n - 1) × Bool)) F r)) ∧
      ∀ (W : WeightFiltration (braidSheaf ([] : List (Fin (n - 1) × Bool)) F r)) (j a l : ℤ),
        Module.finrank (AlgebraicClosure ℚ_[ℓ]) (W.page 2 j (-a) l) =
          if l = 0 ∧ 0 ≤ a ∧ a ≤ j ∧ Even (j - a) then
            n.choose a.toNat * n.multichoose ((j - a) / 2).toNat else 0 := by
  refine ⟨nonempty_braidSheaf r, fun W j a l ↦ ?_⟩
  obtain ⟨e⟩ := (nonempty_page_equiv [] F r).2 W j (-a) l
  rw [neg_neg, ← sub_eq_add_neg] at e
  rw [e.finrank_eq, finrank_tripleHomology_nil]

/-- An inverse crossing of two strands has a weight filtration. Its closure is an unknot. -/
theorem finrank_page_inverse :
    Nonempty (WeightFiltration (braidSheaf [((0 : Fin (2 - 1)), false)] F r)) ∧
      ∀ (W : WeightFiltration (braidSheaf [((0 : Fin (2 - 1)), false)] F r)) (j a l : ℤ),
        Module.finrank (AlgebraicClosure ℚ_[ℓ]) (W.page 2 j (-a) l) =
          if l = -1 ∧ (a = 1 ∨ a = 2) ∧ a ≤ j + 1 ∧ Odd (j - a) then 1 else 0 := by
  refine ⟨nonempty_braidSheaf r, fun W j a l ↦ ?_⟩
  obtain ⟨e⟩ := (nonempty_page_equiv _ F r).2 W j (-a) l
  rw [neg_neg, ← sub_eq_add_neg] at e
  rw [e.finrank_eq, finrank_tripleHomology_inverse]

end Values

end

end WebsterWilliamson.Weil.WeightFiltration.Sanity
