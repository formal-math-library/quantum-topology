import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.CoefficientField
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.WeilConditions
import Canon.Lemmas.StatementNotions.WebsterWilliamson.RankOneMaps
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.RankOneTwist
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.NullSystems
import Canon.Lemmas.WebsterWilliamson.CoefficientLimit.InductiveLimit
import Canon.Lemmas.WebsterWilliamson.GaloisDescent.RationalComplexes
import Canon.StatementNotions.WebsterWilliamson.RationalSystem.Sanity

/-!
# Tests of the equivariant derived category with coefficients in the algebraic closure

The category does not depend on the field `E` of the lattices. It is the inductive limit of the
categories with coefficients in the finite extensions. Its idempotents split, and `ℓ` has a square
root. Every complex is a direct summand of one with a lattice, and the maps between complexes with
lattices are combinations of maps between the lattices. A complex with a lattice vanishes if and
only if a power of `ℓ` kills the lattice, so it vanishes if its cohomology is zero in the sense of
Artin and Rees. The constant sheaves of rank one are determined by the action of the Frobenius
automorphism. All complexes are bounded.

The maps from a constant sheaf of rank one to the shifts of a complex have exact sequences with the
hypercohomology groups of the complex. On the point, only the scalars and one extension remain. On
the classifying stack of the multiplicative group, there are extensions in higher degrees.
-/

namespace WebsterWilliamson.Adic.RationalComplex.Sanity

open CategoryTheory Limits DerivedCategory QuotientStack StatementNotions.WebsterWilliamson
open FurtherNotions.WebsterWilliamson
open TensorProduct

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} [S.IsAlgebraic] {F : Type} [Field F]
  [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

variable (S F E) in
/-- The category does not depend on the field `E` of the lattices. -/
theorem nonempty_equivalence (E' : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ]))
    [FiniteDimensional ℚ_[ℓ] E'] : Nonempty (RationalComplex S F E ≌ RationalComplex S F E') :=
  FurtherNotions.WebsterWilliamson.nonempty_rationalComplex_equivalence S F E E'

section

open Bicategory Published2 ComplementaryLemmas.DirectedPseudoColimit
open scoped Pseudofunctor.StrongTrans

variable (S F E) in
/-- The category is the inductive limit of the categories with coefficients in the finite extensions
of the `ℓ`-adic numbers, along the extensions of scalars. The functor from the category with
coefficients in `E` is the extension of scalars. -/
theorem exists_isBicolimit :
    ∃ (D : LocallyDiscrete (FiniteExtension ℓ) ⥤ᵖ Cat.{1, 1})
      (e : ∀ i, D.obj ⟨i⟩ ≌ FieldComplex S F i.down.1)
      (τ : D ⟶ Bicolimit.constant _ (Cat.of (RationalComplex S F E))), Bicolimit.IsBicolimit τ ∧
        (∀ (i j : FiniteExtension ℓ) [h : Fact (i ≤ j)], Nonempty (CatCommSq (e i).functor
          (push D h.out) (FieldComplex.extend S F i.down.1 j.down.1) (e j).functor)) ∧
        Nonempty ((e ⟨⟨E, inferInstance⟩⟩).functor ⋙ FieldComplex.toRational S F E ≅
          leg τ ⟨⟨E, inferInstance⟩⟩) :=
  Adic.exists_isBicolimit S F E

end

variable (S F E) in
/-- The category is equivalent to the category of the constructible complexes of sheaves over the
finite field `k`. The equivalence extends the inverse image. -/
theorem exists_equivalence_base :
    ∃ (Ψ : RationalBaseComplex S E ⥤ RationalComplex S F E) (_ : Ψ.CommShift ℤ),
      Ψ.IsTriangulated ∧ Ψ.IsEquivalence ∧ Ψ.Linear (AlgebraicClosure ℚ_[ℓ]) ∧
        Nonempty ((ScalarExtension.of _ _ _ ⋙ Idempotents.toKaroubi _) ⋙ Ψ ≅
          extendComplex S E F ⋙ ofLattice S F E) :=
  exists_rationalBaseComplex_equivalence S E F

variable (S F E) in
/-- Idempotents split. -/
theorem isIdempotentComplete : IsIdempotentComplete (RationalComplex S F E) := inferInstance

/-- The number `ℓ` has a square root. -/
theorem exists_mul_self (K : RationalComplex S F E) : ∃ f : End K, f * f = ℓ := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (ℓ : AlgebraicClosure ℚ_[ℓ]) two_pos
  exact ⟨algebraMap _ _ a, by rw [← map_mul, ← sq, ha, map_natCast]⟩

/-- Every complex is a direct summand of a complex with a lattice. -/
theorem exists_retract (K : RationalComplex S F E) :
    ∃ L, Nonempty (Retract K ((ofLattice S F E).obj L)) :=
  ⟨K.X.obj, ⟨K.retract⟩⟩

/-- A direct summand of a direct summand of a complex with a lattice is one. -/
theorem hasLattice_of_retract {P : ObjectProperty (Plus (ModuleSystem S F E))}
    {K K' : RationalComplex S F E} (r : Retract K K') (h : HasLattice P K') : HasLattice P K := by
  obtain ⟨L, hL, ⟨r'⟩⟩ := h
  exact ⟨L, hL, ⟨r.trans r'⟩⟩

/-- The maps between complexes with lattices are the linear combinations of maps between the
lattices, with coefficients in the algebraic closure. -/
theorem nonempty_hom_equiv (L M : (constructibleComplex S F E).FullSubcategory) :
    Nonempty (((ofLattice S F E).obj L ⟶ (ofLattice S F E).obj M) ≃ₗ[AlgebraicClosure ℚ_[ℓ]]
      AlgebraicClosure ℚ_[ℓ] ⊗[IntegerRing E] (L ⟶ M)) :=
  ⟨{ toFun f := f.f
     map_add' _ _ := rfl
     map_smul' _ _ := rfl
     invFun f := (Idempotents.toKaroubi _).map f
     left_inv _ := Idempotents.Karoubi.hom_ext _ _ rfl
     right_inv _ := rfl }⟩

/-- A complex with a lattice vanishes if and only if a power of `ℓ` kills the lattice. -/
theorem isZero_iff (L : (constructibleComplex S F E).FullSubcategory) :
    IsZero ((ofLattice S F E).obj L) ↔ ∃ m : ℕ, ℓ ^ m • 𝟙 L = 0 :=
  ScalarExtension.isZero_iff

/-- All complexes are bounded. -/
theorem exists_isLE (K : RationalComplex S F E) : ∃ m : ℤ, HasLattice (·.IsLE m) K := by
  have key : constructibleComplex S F E ≤ Plus.TStructure.t.minus := by
    refine (ObjectProperty.triangEnvelope_le_iff _).2 ?_
    rintro K ⟨V, hV, ⟨e⟩⟩
    exact Plus.TStructure.t.minus.prop_of_iso e ⟨0, inferInstance⟩
  obtain ⟨m, hm⟩ := key _ K.X.obj.property
  exact ⟨m, _, ⟨K.X.obj, hm, ⟨Iso.refl _⟩⟩, ⟨K.retract⟩⟩

/-- A complex with a lattice vanishes if its cohomology is zero in the sense of Artin and Rees: in
every degree the transition maps between members of some distance `r` are zero. -/
theorem isZero_of_null (L : (constructibleComplex S F E).FullSubcategory)
    (h : ∀ j : ℤ, ∃ r : ℕ, ∀ m : ℕ,
      ((Plus.homologyFunctor _ j).obj L.obj).obj.obj.a.map (homOfLE (m.le_add_right r)).op = 0) :
    IsZero ((ofLattice S F E).obj L) := by
  have hn : cohomologyProperty (nullSystem S F (IntegerRing E))
      ((adicι S F E).mapDerivedPlus.obj L.obj) := fun j ↦
    (nullSystem S F (IntegerRing E)).prop_of_iso
      (((adicι S F E).mapDerivedPlusHomologyIso j).symm.app L.obj) (h j)
  have h₀ : IsZero ((toWeilComplex S F E).obj L) := .of_full_of_faithful_of_isZero
    (Weil.constructibleComplex S F E).ι _ ((isZero_obj_iff (AdicComplex.of S F _)).2 hn)
  have h₁ : IsZero ((toWeilRational S F E).obj ((ofLattice S F E).obj L)) :=
    ((Weil.ofConstructible S F E).map_isZero h₀).of_iso
      ((ScalarExtension.ofKaroubiIso _ (toWeilComplex S F E)).app L)
  exact (IsZero.iff_id_eq_zero _).2 ((toWeilRational S F E).map_injective (h₁.eq_of_src _ _))

/-- The maps are those of the complexes of Weil systems. -/
theorem nonempty_homEquiv {X Y : RationalComplex S F E} {X' Y' : Weil.RationalComplex S F E}
    (i : (toWeilRational S F E).obj X ≅ X') (i' : (toWeilRational S F E).obj Y ≅ Y') (j : ℤ) :
    Nonempty ((X ⟶ Y⟦j⟧) ≃ₗ[AlgebraicClosure ℚ_[ℓ]] (X' ⟶ Y'⟦j⟧)) :=
  let T := toWeilRational S F E
  ⟨(LinearEquiv.ofBijective (T.mapLinearMap _) ⟨T.map_injective, T.map_surjective⟩).trans
    (Linear.homCongr _ i ((T.commShiftIso j).app _ ≪≫ (shiftFunctor _ j).mapIso i'))⟩

/-- The maps from a constant sheaf of rank one to the shifts of a complex have exact sequences with
the hypercohomology groups of the complex. The maps between these are the difference of the
geometric Frobenius automorphism and the unit by which it acts on the sheaf. -/
theorem exists_exact (L : (constructibleComplex S F E).FullSubcategory) (u : (IntegerRing E)ˣ)
    (j : ℤ) :
    let K := AlgebraicClosure ℚ_[ℓ]
    let H (i : ℤ) := (hypercohomology S F E i).obj ((ofLattice S F E).obj L)
    let φ (i : ℤ) (x : H i) := (H i).ρ (.ofAdd 1) x - algebraMap (IntegerRing E) K u • x
    ∃ (δ : H (j - 1) →ₗ[K] rankOneSheaf S F u ⟶ ((ofLattice S F E).obj L)⟦j⟧)
      (ε : (rankOneSheaf S F u ⟶ ((ofLattice S F E).obj L)⟦j⟧) →ₗ[K] H j),
      Function.Exact (φ (j - 1)) δ ∧ Function.Exact δ ε ∧ Function.Exact ε (φ j) := by
  intro K H φ
  let M := (toWeilComplex S F E).obj L
  let a := algebraMap (IntegerRing E) K u
  obtain ⟨δ, ε, h₁, h₂, h₃⟩ := Weil.exists_exact_rankOneSheaf M u j
  let i : (toWeilRational S F E).obj ((ofLattice S F E).obj L) ≅
      (Weil.ofConstructible S F E).obj M :=
    (ScalarExtension.ofKaroubiIso _ (toWeilComplex S F E)).app L
  let f (i' : ℤ) : H i' ≅
      (Weil.hypercohomology S F E i').obj ((Weil.ofConstructible S F E).obj M) :=
    (FurtherNotions.WebsterWilliamson.nonempty_hypercohomology_iso S F E i').some.app _ ≪≫
      (Weil.hypercohomology S F E i').mapIso i
  let e (i' : ℤ) := (Representation.equivOfIso (f i')).toLinearEquiv
  have he (i' : ℤ) : Weil.frobeniusSub _ a ∘ₗ (e i').toLinearMap =
      (e i').toLinearMap ∘ₗ Weil.frobeniusSub (H i') a :=
    Weil.sub_smul_comp ((Representation.equivOfIso (f i')).isIntertwining' (.ofAdd 1)).symm a
  let g := (nonempty_homEquiv (toWeilRankOneIso S F u) i j).some
  let δ' := g.symm.toLinearMap ∘ₗ δ ∘ₗ (e (j - 1)).toLinearMap
  let ε' := (e j).symm.toLinearMap ∘ₗ ε ∘ₗ g.toLinearMap
  have hδ : δ ∘ₗ (e (j - 1)).toLinearMap = g.toLinearMap ∘ₗ δ' :=
    LinearMap.ext fun _ ↦ (g.apply_symm_apply _).symm
  have hε : ε ∘ₗ g.toLinearMap = (e j).toLinearMap ∘ₗ ε' :=
    LinearMap.ext fun _ ↦ ((e j).apply_symm_apply _).symm
  exact ⟨δ', ε', (Function.Exact.iff_of_ladder_linearEquiv (he _) hδ).1 h₁,
    (Function.Exact.iff_of_ladder_linearEquiv hδ hε).1 h₂,
      (Function.Exact.iff_of_ladder_linearEquiv hε (he _)).1 h₃⟩

open scoped Classical in
/-- On the point, the endomorphisms of a constant sheaf of rank one are the scalars, and its
extensions by itself form a space of dimension one. There are no other maps between the shifts of
such sheaves. -/
theorem rank_maps_basePoint (u v : (IntegerRing E)ˣ) (j : ℤ) :
    Module.rank (AlgebraicClosure ℚ_[ℓ]) (rankOneSheaf (basePoint k) F u ⟶
      (rankOneSheaf _ F v)⟦j⟧) = if u = v ∧ (j = 0 ∨ j = 1) then 1 else 0 :=
  (nonempty_homEquiv (toWeilRankOneIso (basePoint k) F u)
    (toWeilRankOneIso _ F v) j).some.rank_eq.trans
    (Weil.RationalComplex.Sanity.rank_maps_basePoint u v j)

open scoped Classical in
/-- The complexes are equivariant: on the classifying stack of the multiplicative group, there are
extensions in higher degrees, too. In the degrees `2 * n` and `2 * n + 1`, these are extensions by
the constant sheaf of the sheaf on which the geometric Frobenius automorphism acts as `q ^ n`. -/
theorem rank_maps_multiplicativeStack (u : (IntegerRing E)ˣ) (j : ℤ) :
    Module.rank (AlgebraicClosure ℚ_[ℓ]) (rankOneSheaf (multiplicativeStack k) F u ⟶
      (rankOneSheaf _ F 1)⟦j⟧) = if ∃ n : ℕ, (Nat.card k : IntegerRing E) ^ n = u ∧
        (j = 2 * n ∨ j = 2 * n + 1) then 1 else 0 :=
  (nonempty_homEquiv (toWeilRankOneIso (multiplicativeStack k) F u)
    (toWeilRankOneIso _ F 1) j).some.rank_eq.trans
    (Weil.RationalComplex.Sanity.rank_maps_multiplicativeStack u j)

/-- The constant sheaves of rank one on the stack of a closed braid are determined by the action of
the Frobenius automorphism, and their shifts by the degree. -/
theorem nonempty_iso_iff {n : ℕ} {w : List (Fin (n - 1) × Bool)} (u v : (IntegerRing E)ˣ)
    (d e : ℤ) : Nonempty ((rankOneSheaf (braidStack w k) F u)⟦d⟧ ≅
      (rankOneSheaf (braidStack w k) F v)⟦e⟧) ↔ u = v ∧ d = e := by
  let T := toWeilRational (braidStack w k) F E
  refine ⟨fun ⟨i⟩ ↦ Weil.eq_of_nonempty_rankOneSheaf_iso
    ⟨(shiftFunctor _ d).mapIso (toWeilRankOneIso _ F u).symm ≪≫ (T.commShiftIso d).symm.app _ ≪≫
      T.mapIso i ≪≫ (T.commShiftIso e).app _ ≪≫
        (shiftFunctor _ e).mapIso (toWeilRankOneIso _ F v)⟩, ?_⟩
  rintro ⟨rfl, rfl⟩
  exact ⟨.refl _⟩

end WebsterWilliamson.Adic.RationalComplex.Sanity
