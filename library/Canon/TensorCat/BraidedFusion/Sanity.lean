/-
Tests for braided fusion categories.
-/
import Canon.Lemmas.FusionMat.Dagger
import Canon.Lemmas.TensorCat.PairVec
import Canon.Lemmas.TensorCat.SVec
import Canon.Lemmas.TensorCat.SimpleUnit
import Canon.Lemmas.TensorCat.VecFusion
import Canon.Lemmas.TensorCat.VecG.Fusion
import Canon.Lemmas.TensorCat.VecG.TrivialTwistPivotal
import Canon.TensorCat.Basic.Sanity
import Canon.TensorCat.BraidedFusion
import Canon.TensorCat.FusionRank
import Mathlib.CategoryTheory.Monoidal.FunctorCategory
import Mathlib.GroupTheory.Perm.Fin

/-!
# Braided fusion categories: tests

* General properties: a `k`-linear monoidal category carries the structure of a braided fusion
  category exactly when it is a fusion category that admits a braiding (`nonempty_iff`), over
  an algebraically closed field a multifusion category with simple unit object that admits a
  braiding (`nonempty_iff_simple_unit`); the structure is determined by its braiding
  (`eq_of_braiding_eq`); in a braided fusion category the unit object is simple
  (`simple_unit`) and the tensor product is commutative up to isomorphism
  (`nonempty_tensor_iso`).
* Examples: finite-dimensional vector spaces (`nonempty_fgModuleCat`); the representations of
  the group with two elements with the exchange of factors, of rank two, in which the sign
  line braids with itself by `1` (`repTwo`); the same fusion category with the Koszul sign,
  in which it braids with itself by `-1`, a different structure (`sVec`, `repTwo_ne_sVec`,
  `exists_ne`); the Fibonacci category, whose braiding is not symmetric
  (`exists_not_symmetric`).
* Non-examples: pairs of vector spaces, a braided multifusion category whose unit object is
  not simple (`isEmpty_pairFGModuleCat`); graded vector spaces of a group that is not
  commutative (`isEmpty_vecG`), for the symmetric group on three letters a fusion category
  without braidings (`isEmpty_vecG_perm`).
-/

namespace TensorCat.BraidedFusionSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

section General

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- A `k`-linear monoidal category carries the structure of a braided fusion category exactly
when it is a fusion category and admits a braiding. -/
theorem nonempty_iff :
    Nonempty (BraidedFusionCategory k C) ↔ IsFusion k C ∧ Nonempty (BraidedCategory C) :=
  ⟨fun ⟨B⟩ => ⟨B.isFusion, ⟨B.braiding⟩⟩, fun ⟨h, ⟨b⟩⟩ => ⟨⟨h, b⟩⟩⟩

/-- The structure of a braided fusion category on a given linear monoidal category is
determined by its braiding. -/
theorem eq_of_braiding_eq (B B' : BraidedFusionCategory k C) (h : B.braiding = B'.braiding) :
    B = B' := by
  obtain ⟨hF, b⟩ := B
  obtain ⟨hF', b'⟩ := B'
  subst h
  rfl

/-- The unit object of a braided fusion category is simple. -/
theorem simple_unit (B : BraidedFusionCategory k C) : Simple (𝟙_ C) :=
  have := B.isFusion
  IsFusion.simple_unit k C

/-- In a braided fusion category the tensor product is commutative up to isomorphism. -/
theorem nonempty_tensor_iso (B : BraidedFusionCategory k C) (X Y : C) :
    Nonempty (X ⊗ Y ≅ Y ⊗ X) :=
  ⟨B.braiding.braiding X Y⟩

end General

/-- Over an algebraically closed field, as in the source, a `k`-linear monoidal category
carries the structure of a braided fusion category exactly when it is a multifusion category
(rigid and semisimple, with finite-dimensional spaces of morphisms and finitely many simple
objects up to isomorphism) whose unit object is simple and which admits a braiding. -/
theorem nonempty_iff_simple_unit {k : Type u} [Field k] [IsAlgClosed k] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] :
    Nonempty (BraidedFusionCategory k C) ↔
      IsMultifusion k C ∧ Simple (𝟙_ C) ∧ Nonempty (BraidedCategory C) := by
  rw [nonempty_iff, BasicSanity.isFusion_iff_simple_unit, and_assoc]

section Vec

variable (k : Type u) [Field k]

/-- The finite-dimensional vector spaces over a field, with the exchange of factors, form a
braided fusion category. -/
theorem nonempty_fgModuleCat : Nonempty (BraidedFusionCategory k (FGModuleCat.{u} k)) :=
  ⟨⟨fgModuleCat_isFusion, inferInstance⟩⟩

/-- The pairs of finite-dimensional vector spaces, with the exchange of factors in each
component, form a braided multifusion category that is not a braided fusion category: the
unit object is not simple. -/
theorem isEmpty_pairFGModuleCat :
    IsEmpty (BraidedFusionCategory k (Discrete WalkingPair ⥤ FGModuleCat.{u} k)) :=
  ⟨fun B => pairFGModuleCat_unit_end_not_surjective B.isFusion.unit_end.2⟩

end Vec

section RepTwo

/-- The finite-dimensional complex representations of the group with two elements, with the
exchange of the two factors of a tensor product as braiding: a braided fusion category. -/
noncomputable def repTwo : BraidedFusionCategory ℂ SVec.Rep where
  isFusion := SVec.isFusion
  braiding := inferInstance

/-- The braiding of `repTwo` is symmetric. -/
theorem repTwo_braiding_symmetry (B : BraidedFusionCategory ℂ SVec.Rep) (hB : B = repTwo)
    (X Y : SVec.Rep) :
    (B.braiding.braiding X Y).hom ≫ (B.braiding.braiding Y X).hom = 𝟙 (X ⊗ Y) := by
  subst hB
  exact SymmetricCategory.symmetry X Y

/-- In `repTwo` the sign line braids with itself by the identity. -/
theorem repTwo_braiding_fermion_fermion (B : BraidedFusionCategory ℂ SVec.Rep)
    (hB : B = repTwo) :
    (B.braiding.braiding SVec.fermion SVec.fermion).hom = 𝟙 (SVec.fermion ⊗ SVec.fermion) := by
  subst hB
  exact SVec.swap_fermion_fermion

/-- The braided fusion category `repTwo` has rank two: its simple objects are, up to
isomorphism, the unit object and the sign line. -/
theorem fusionRank_repTwo :
    @fusionRank ℂ _ SVec.Rep _ _ _ _ repTwo.isFusion = 2 := by
  have hu : Simple (𝟙_ SVec.1) := SVec.simple_unit
  have hf : Simple SVec.fermion := SVec.simple_fermion
  change Nat.card (SimpleClass SVec.1) = 2
  refine Nat.card_eq_two_iff.2 ⟨SimpleClass.mk (𝟙_ SVec.1), SimpleClass.mk SVec.fermion, ?_, ?_⟩
  · intro h
    obtain ⟨e⟩ := Quotient.exact h
    exact SVec.not_nonempty_fermion_iso_unit ⟨e.symm⟩
  · refine Set.eq_univ_of_forall fun a => ?_
    obtain ⟨X, rfl⟩ := Quotient.exists_rep a
    have := X.2
    rcases SVec.nonempty_iso_unit_or_fermion_of_simple X.1 with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
    · exact Or.inl (Quotient.sound ⟨e⟩)
    · exact Or.inr (Quotient.sound ⟨e⟩)

/-- Super vector spaces: the same fusion category, with the exchange of factors with the
Koszul sign as braiding. -/
noncomputable def sVec : BraidedFusionCategory ℂ SVec.Rep where
  isFusion := SVec.isFusion
  braiding := SVec.instSymmetricCategory.toBraidedCategory

/-- In `sVec` the odd line braids with itself by `-1`. -/
theorem sVec_braiding_fermion_fermion (B : BraidedFusionCategory ℂ SVec.Rep) (hB : B = sVec) :
    (B.braiding.braiding SVec.fermion SVec.fermion).hom =
      -𝟙 (SVec.fermion ⊗ SVec.fermion) := by
  subst hB
  exact SVec.braiding_fermion_fermion

/-- The braiding is part of the structure: on the representations of the group with two
elements, the exchange of factors and the exchange with the Koszul sign are two different
structures of a braided fusion category. -/
theorem repTwo_ne_sVec : repTwo ≠ sVec := fun h => by
  have h1 := repTwo_braiding_fermion_fermion repTwo rfl
  rw [sVec_braiding_fermion_fermion repTwo h] at h1
  have hf : Simple SVec.fermion := SVec.simple_fermion
  have h2 : 𝟙 (SVec.fermion ⊗ SVec.fermion) = 0 := by
    have h3 : (2 : ℂ) • 𝟙 (SVec.fermion ⊗ SVec.fermion) = 0 := by
      rw [two_smul]
      nth_rewrite 1 [← h1]
      exact neg_add_cancel _
    exact (smul_eq_zero.1 h3).resolve_left two_ne_zero
  obtain ⟨e⟩ := SVec.nonempty_fermion_tensor_fermion_iso_unit
  have hu : Simple (𝟙_ SVec.1) := SVec.simple_unit
  apply id_nonzero (𝟙_ SVec.1)
  rw [← e.inv_hom_id, ← Category.id_comp e.hom, h2, zero_comp, comp_zero]

/-- A fusion category may carry more than one structure of a braided fusion category. -/
theorem exists_ne : ∃ B B' : BraidedFusionCategory ℂ SVec.Rep, B ≠ B' :=
  ⟨repTwo, sVec, repTwo_ne_sVec⟩

end RepTwo

section Fib

open FSymbol.Fibonacci in
/-- A braiding of a braided fusion category need not be symmetric: in the Fibonacci category
over the complex numbers the double braiding of the object `τ` with itself is not the
identity. -/
theorem exists_not_symmetric :
    ∃ (B : BraidedFusionCategory ℂ (Fib complexDatum)) (X Y : Fib complexDatum),
      (B.braiding.braiding X Y).hom ≫ (B.braiding.braiding Y X).hom ≠ 𝟙 (X ⊗ Y) :=
  ⟨⟨Fib.isFusion complexDatum, inferInstance⟩, Fib.obj complexDatum 1, Fib.obj complexDatum 1,
    Fib.not_centralize_tau⟩

end Fib

section VecG

variable (k : Type u) [Field k] {G : Type} [Group G] (ω : groupCohomology.mulCocycles₃ G kˣ)

/-- The graded vector spaces of a group that is not commutative carry no structure of a
braided fusion category: a braiding would make the lines of degrees `g h` and `h g`
isomorphic. -/
theorem isEmpty_vecG {g h : G} (hgh : g * h ≠ h * g) :
    IsEmpty (BraidedFusionCategory k (VecG k ω)) :=
  ⟨fun B => (VecG.isEmpty_braidedCategory ω hgh).false B.braiding⟩

/-- The graded vector spaces of the symmetric group on three letters form a fusion category
that carries no structure of a braided fusion category. -/
theorem isEmpty_vecG_perm (ω : groupCohomology.mulCocycles₃ (Equiv.Perm (Fin 3)) kˣ) :
    IsFusion k (VecG k ω) ∧ IsEmpty (BraidedFusionCategory k (VecG k ω)) :=
  ⟨VecG.isFusion, isEmpty_vecG k ω (g := Equiv.swap 0 1) (h := Equiv.swap 1 2) (by decide)⟩

end VecG

end TensorCat.BraidedFusionSanity
