import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.CrossingOrder
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.BraidSheaf
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.BraidUnique
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.FiltrationUnique
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.OpenStratum
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.WeightFiltration
import Canon.StatementNotions.WebsterWilliamson.BraidStack.Sanity
import Canon.StatementNotions.WebsterWilliamson.BraidSystem

/-!
# Tests of the sheaf of a closed braid

* Where the matrices of all `m` crossings lie in the open cells, the sheaf is `E⟨m⟩`. Let `i` be the
  inclusion of the complement of the open cell of a crossing. Then `i^!` of the sheaf is zero for a
  generator, and `i^*` is zero for an inverse generator. These properties determine the sheaf.
* The open cell of a crossing is the big Bruhat cell: the matrices that move the first basis vector
  out of its line.
* The sheaf is perverse up to a shift. For one crossing it is not pure.
* The second page of its chromatographic spectral sequence is the triply graded homology.
* It corresponds to the sheaf that is formed with the charts of all levels.
-/

namespace WebsterWilliamson.Weil.braidSheaf.Sanity

open CategoryTheory Limits QuotientStack DerivedCategory StatementNotions.WebsterWilliamson

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k] [Fintype k] {F : Type}
  [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]
  (r : SquareRoot E k)

omit [Fintype k] in
open Matrix in
/-- The points of the open cell of a crossing with values in a field are those whose matrix `g`
moves the line `V` of the first basis vector: `V ∩ gV = 0`. So it is the big Bruhat cell. -/
theorem eq_openCell_iff (U : OpenPart (braidStack w k)) (a : Fin w.length) :
    U = braidStack.openCell w k a ↔ ∀ (K : Type) [Field K] [Algebra k K]
      (x : (braidStack w k).Points K), x ∈ U.1 K ↔
        Disjoint (K ∙ (Pi.single 0 1 : Fin 2 → K))
          (K ∙ (((braidStack.Sanity.vertices x).1 a).1.1 *ᵥ (Pi.single 0 1 : Fin 2 → K))) := by
  have h (K : Type) [Field K] [Algebra k K] (x : (braidStack w k).Points K) :=
    isUnit_iff_ne_zero.trans (braidStack.Sanity.entry_ne_zero_iff x a)
  refine ⟨?_, fun hU ↦ OpenPart.eq_of_field fun K _ _ x ↦ (hU K x).trans (h K x).symm⟩
  rintro rfl
  exact h

/-- The sheaf has a lattice with the two properties that determine it. -/
theorem exists_lattice : ∃ L : (latticeComplex (braidStack w k) F E).FullSubcategory,
    Nonempty (braidSheaf w F r ≅ (ofLattice _ F E).obj L) ∧
      (∀ a, IsZero ((closedPart F _ (braidStack.openCell w k a) (w.get a).2).obj L.obj)) ∧
      Nonempty (stratumPart ∅ false L.obj ≅ stratumPart ∅ false (((Plus.singleFunctor _ 0).obj
        (constantSystem _ F (scalarAut (adicQuotients ℓ (IntegerRing E))
          (r.1 ^ (-w.length : ℤ)))))⟦(w.length : ℤ)⟧)) := by
  obtain ⟨L, hL, h⟩ := exists_lattice_toSystem_iso (k := k) w F r
  refine ⟨L, hL, fun a ↦ ?_, (nonempty_stratumPart_toSystem_iff h
    (nonempty_shift_constantSystem_iso _ _ _)).2 (nonempty_openStratum_iso _ _
      (nonempty_foldr_twistShift_iso_of_perm r (.refl _)))⟩
  obtain ⟨e⟩ := nonempty_foldr_twistShift_iso_of_perm (F := F) r
    (List.perm_cons_erase (List.mem_finRange a))
  obtain ⟨_, _⟩ := exists_isTriangulated_closedPart F (IntegerRing E) (braidStack.openCell w k a)
    (w.get a).2
  exact (isZero_closedPart_toSystem_iff _ _ h).2
    (((shiftFunctor _ _).map_isZero (QuotientStack.isZero_closedPart_extension _ _ _)).of_iso
      ((Charts.closedPart F _ _ _).mapIso e ≪≫ ((Charts.closedPart F _ _ _).commShiftIso _).app _))

/-- The two properties determine the sheaf. -/
theorem nonempty_ofLattice_iso {L : (latticeComplex (braidStack w k) F E).FullSubcategory}
    (h : ∀ a, IsZero ((closedPart F _ (braidStack.openCell w k a) (w.get a).2).obj L.obj))
    (h' : Nonempty (stratumPart ∅ false L.obj ≅ stratumPart ∅ false (((Plus.singleFunctor _ 0).obj
      (constantSystem _ F (scalarAut (adicQuotients ℓ (IntegerRing E))
        (r.1 ^ (-w.length : ℤ)))))⟦(w.length : ℤ)⟧))) :
    Nonempty (braidSheaf w F r ≅ (ofLattice _ F E).obj L) := by
  obtain ⟨L₀, ⟨i⟩, h₀, ⟨e₀⟩⟩ := exists_lattice (w := w) (F := F) r
  obtain ⟨e⟩ := nonempty_iso_of_isZero_closedPart h₀ h (h'.map fun e ↦ e₀ ≪≫ e.symm)
  exact ⟨i ≪≫ (ofLattice _ F E).mapIso (ObjectProperty.isoMk _ e)⟩

/-- The sheaf is perverse up to a shift. -/
theorem exists_isPerverse : ∃ d : ℤ, IsPerverse ((braidSheaf w F r)⟦d⟧) :=
  ⟨_, isPerverse_shift_braidSheaf w F r⟩

/-- For one crossing, the sheaf is not pure. So it is not the constant sheaf on the group of the
crossing. -/
theorem not_isPure (i : Fin (n - 1)) (s : Bool) (v : ℤ) : ¬ IsPure v (braidSheaf [(i, s)] F r) :=
  not_isPure_one_crossing i s r v

/-- The sheaf has a weight filtration. The second page of the spectral sequence of the filtration is
the triply graded homology of the braid. -/
theorem exists_page_equiv : Nonempty (WeightFiltration (braidSheaf w F r)) ∧
    ∀ (W : WeightFiltration (braidSheaf w F r)) (j a l : ℤ),
      Nonempty (W.page 2 j a l ≃ₗ[AlgebraicClosure ℚ_[ℓ]] Soergel.tripleHomology
        (Soergel.rouquierEK (AlgebraicClosure ℚ_[ℓ]) n w) (-a) (j + a - Multiplicative.toAdd
          (Braid.BraidGroup.exponentSum n (Braid.BraidGroup.mk n (FreeGroup.mk w)))) (-l)) :=
  nonempty_page_equiv w F r

/-- The equivalence with the complexes on the charts of all levels keeps the sheaf. -/
theorem exists_equivalence :
    ∃ Ψ : Charts.RationalComplex (braidStack w k) F E ⥤
        RationalComplex (braidStack w k) F E,
      Ψ.IsEquivalence ∧ Nonempty (Charts.ofLattice _ F E ⋙ Ψ ≅
        toSystemComplex _ F E ⋙ ofLattice _ F E) ∧
      Nonempty (Ψ.obj (Charts.braidSheaf w F r) ≅ braidSheaf w F r) := by
  obtain ⟨Ψ, _, -, h, -, ⟨e⟩⟩ := exists_rationalComplex_equivalence (braidStack w k) F E
  exact ⟨Ψ, h, ⟨e⟩, nonempty_braidSheaf_iso w F r e⟩

/-- For one crossing, `i^*` of the sheaf is not zero for a generator, and `i^!` is not zero for an
inverse generator. -/
theorem not_hasLattice_closed (i : Fin (n - 1)) (s : Bool) (a : Fin [(i, s)].length) :
    ¬ HasLattice (fun L ↦ IsZero ((closedPart F _ (braidStack.openCell _ k a) (!s)).obj L))
      (braidSheaf [(i, s)] F r) := by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  obtain ⟨_, _⟩ := hasFrobeniusForm_padicInt ℓ (IntegerRing E)
  intro h
  obtain ⟨L, hL, ⟨t⟩⟩ := hasLattice_iff.1 h
  obtain rfl : a = ⟨0, Nat.one_pos⟩ := Fin.ext (by simp)
  obtain ⟨L', ⟨i'⟩, ⟨j⟩⟩ := exists_lattice_toSystem_iso (k := k) [(i, s)] F r
  obtain ⟨e⟩ := nonempty_foldr_twistShift_iso_of_perm (w := [(i, s)]) (F := F) r (L := [0])
    (.refl _)
  let T := (toSystem (braidStack [(i, s)] k) F (IntegerRing E)).mapDerivedPlus
  exact WebsterWilliamson.not_isZero_closedPart_of_isSummandUpTo (w := [(i, s)]) ⟨0, Nat.one_pos⟩ s
    (.of_map T (((isSummandUpTo_of_retract (.trans (.ofIso i'.symm) t)).map
      (latticeComplex _ F E).ι).of_iso (j.symm ≪≫ T.mapIso e)
        (T.objObjPreimageIso L.obj).symm))
    ((isZero_closedPart_toSystem_iff _ _ ⟨T.objObjPreimageIso L.obj⟩).1 hL)

end WebsterWilliamson.Weil.braidSheaf.Sanity
