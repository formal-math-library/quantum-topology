import Canon.RepresentationTheory.Soergel.Bimodule.Category

universe w v u

open CategoryTheory Limits MonoidalCategory ZeroObject

namespace CategoryTheory.Soergel

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C] [HasShift C ℤ]
  {J : Type w} (bs : J → C)

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

/-- Degenerate: the empty direct sum, a zero object, lies in `SC²`.
Catalogue: rt-def-category-soergel-bimodules. -/
theorem shiftedSums_zero : shiftedSums bs (0 : C) :=
  ⟨0, Fin.elim0, Fin.elim0, ⟨(isZero_zero C).iso
    ((IsZero.iff_id_eq_zero _).2 (biproduct.hom_ext _ _ fun a ↦ a.elim0))⟩⟩

/-- Every shift `B_j(m)` of a Bott–Samelson object, `m ∈ ℤ` of either sign, lies in `SC²`.
Catalogue: rt-def-category-soergel-bimodules. -/
theorem shiftedSums_shift (j : J) (m : ℤ) : shiftedSums bs ((bs j)⟦m⟧) :=
  ⟨1, fun _ ↦ j, fun _ ↦ m, ⟨(biproductUniqueIso fun _ : Fin 1 ↦ (bs j)⟦m⟧).symm⟩⟩

/-- Degenerate: with no Bott–Samelson objects, every object of `SC²` is zero.
Catalogue: rt-def-category-soergel-bimodules. -/
theorem isZero_of_shiftedSums_of_isEmpty [IsEmpty J] {X : C} (hX : shiftedSums bs X) :
    IsZero X := by
  obtain ⟨n, j, m, ⟨e⟩⟩ := hX
  exact IsZero.of_iso
    ((IsZero.iff_id_eq_zero _).2 (biproduct.hom_ext _ _ fun a ↦ isEmptyElim (j a))) e

/-- `SBim` is idempotent complete: it is the Karoubi envelope of `SC²`, not `SC²` itself.
Catalogue: rt-def-category-soergel-bimodules. -/
theorem isIdempotentComplete_sBim : IsIdempotentComplete (SBim bs) := inferInstance

/-- Soergel's Lemma 5.13 criterion: `X ⊕ Y ≅ Z` with `Y`, `Z` in `SC²` makes `X` special.
Catalogue: rt-def-additive-closure-add-b-special-bimodules. -/
theorem isSpecial_of_biprod_iso {X Y Z : C} (hY : shiftedSums bs Y) (hZ : shiftedSums bs Z)
    (e : X ⊞ Y ≅ Z) : IsSpecial bs X :=
  ⟨Y, Z, hY, hZ, ⟨e⟩⟩

/-- Every object of `SC²` is special (`X ⊕ 0 ≅ X`).
Catalogue: rt-def-additive-closure-add-b-special-bimodules. -/
theorem isSpecial_of_shiftedSums {X : C} (hX : shiftedSums bs X) : IsSpecial bs X :=
  ⟨0, X, shiftedSums_zero bs, hX, ⟨(isoBiprodZero (isZero_zero C)).symm⟩⟩

/-- A direct summand `X` of a shifted Bott–Samelson object, `B_j(m) ≅ X ⊕ X'`, lies in
`add B` (whether or not it is known to be special).
Catalogue: rt-def-additive-closure-add-b-special-bimodules. -/
theorem isAddB_of_iso_biprod (j : J) (m : ℤ) {X X' : C} (e : (bs j)⟦m⟧ ≅ X ⊞ X') :
    IsAddB bs X :=
  ⟨_, X', isSpecial_of_shiftedSums bs (shiftedSums_shift bs j m), ⟨e⟩⟩

/-- Special objects lie in `add B` (`X ≅ X ⊕ 0`).
Catalogue: rt-def-additive-closure-add-b-special-bimodules. -/
theorem isAddB_of_isSpecial {X : C} (hX : IsSpecial bs X) : IsAddB bs X :=
  ⟨X, 0, hX, ⟨isoBiprodZero (isZero_zero C)⟩⟩

/-- Non-instance: with no Bott–Samelson objects, every object of `add B` is zero.
Catalogue: rt-def-additive-closure-add-b-special-bimodules. -/
theorem isZero_of_isAddB_of_isEmpty [IsEmpty J] {X : C} (hX : IsAddB bs X) : IsZero X := by
  obtain ⟨Y, X', ⟨Y', Z, -, hZ, ⟨f⟩⟩, ⟨e⟩⟩ := hX
  exact IsZero.of_mono (biprod.inl ≫ e.inv ≫ biprod.inl ≫ f.hom)
    (isZero_of_shiftedSums_of_isEmpty bs hZ)

variable (IsPerverse : ObjectProperty C)

/-- Degenerate: a zero object is p-split (it has no indecomposable summand).
Catalogue: rt-def-p-split-soergel-bimodule. -/
theorem isPSplit_zero : IsPSplit IsPerverse (0 : C) := by
  rintro Y Y' ⟨e⟩ hY
  exact (hY.1 (IsZero.of_mono (biprod.inl ≫ e.inv) (isZero_zero C))).elim

/-- A shift `B(m)` of a perverse object, if indecomposable, is p-split, for every `m ∈ ℤ`.
Catalogue: rt-def-p-split-soergel-bimodule. -/
theorem isPSplit_shift {B : C} (hB : IsPerverse B) (m : ℤ) (hBm : Indecomposable (B⟦m⟧)) :
    IsPSplit IsPerverse (B⟦m⟧) := by
  rintro Y Y' ⟨e⟩ hY
  have h : IsZero Y' := (hBm.2 Y Y' e).resolve_left hY.1
  exact ⟨B, m, hB, ⟨isoBiprodZero h ≪≫ e.symm⟩⟩

/-- Non-instance: when no object is perverse, no indecomposable object is p-split.
Catalogue: rt-def-p-split-soergel-bimodule. -/
theorem not_isPSplit_of_indecomposable {X : C} (hX : Indecomposable X) :
    ¬ IsPSplit (fun _ ↦ False) X := fun h ↦ by
  obtain ⟨B, m, hB, -⟩ := h X 0 ⟨isoBiprodZero (isZero_zero C)⟩ hX
  exact hB

end CategoryTheory.Soergel

namespace CategoryTheory.SplitGrothendieckSemiring

variable {D : Type u} [Category.{v} D] [Preadditive D] [HasFiniteBiproducts D]
  [MonoidalCategory D] [MonoidalPreadditive D]

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

/-- `⟨M⟩ + ⟨N⟩ = ⟨M ⊕ N⟩`.
Catalogue: rt-def-semiring-nb-soergel-bimodules-up-isomorphism. -/
theorem mk_add_mk (X Y : D) : mk X + mk Y = mk (X ⊞ Y) :=
  congr_toSkeleton_of_iso
    (biprod.mapIso (fromSkeletonToSkeletonIso X) (fromSkeletonToSkeletonIso Y))

/-- `⟨M⟩ ⟨N⟩ = ⟨M ⊗ N⟩`.
Catalogue: rt-def-semiring-nb-soergel-bimodules-up-isomorphism. -/
theorem mk_mul_mk (X Y : D) : mk X * mk Y = mk (X ⊗ Y) :=
  congr_toSkeleton_of_iso
    (tensorIso (fromSkeletonToSkeletonIso X) (fromSkeletonToSkeletonIso Y))

/-- Degenerate: `⟨M⟩ = 0` exactly when `M` is a zero object.
Catalogue: rt-def-semiring-nb-soergel-bimodules-up-isomorphism. -/
theorem mk_eq_zero_iff (X : D) : mk X = 0 ↔ IsZero X :=
  (toSkeleton_eq_toSkeleton_iff (X := X) (Y := (0 : D))).trans
    ⟨fun ⟨e⟩ ↦ (isZero_zero D).of_iso e, fun h ↦ ⟨h.iso (isZero_zero D)⟩⟩

/-- `v ⟨M⟩ = ⟨M(1)⟩`: the generator `v` of `ℕ[v, v⁻¹]` acts by the shift `(1)`, not `(-1)`.
Catalogue: rt-def-semiring-nb-soergel-bimodules-up-isomorphism. -/
theorem single_one_smul_mk [HasShift D ℤ] (X : D) :
    AddMonoidAlgebra.single (1 : ℤ) (1 : ℕ) • mk X = mk (X⟦(1 : ℤ)⟧) := by
  change (Finsupp.single (1 : ℤ) (1 : ℕ)).sum (fun n c ↦ c • vShift n (mk X)) = _
  rw [Finsupp.sum_single_index]
  · rw [one_smul]
    exact congr_toSkeleton_of_iso ((shiftFunctor D (1 : ℤ)).mapIso (fromSkeletonToSkeletonIso X))
  · exact zero_smul ℕ _

end CategoryTheory.SplitGrothendieckSemiring
