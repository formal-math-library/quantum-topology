/-
Tests for standard generators of surface groups.
-/
import Canon.AlgebraicGeometry.CharacterVariety.Basic
import Canon.Lemmas.SU2Rep.Goldman
import Canon.Lemmas.SU2Rep.SymplecticVolume
import Canon.Lemmas.SU2Rep.TraceChart
import Canon.Published3.Goldman.SurfaceGenerators
import Canon.Surface.StandardGenerators

/-!
# Tests for `Published3.IsSurfaceGenerators`

* the standard generators are the images of the letters of `SurfaceGroup g` under an isomorphism;
* they generate the group, satisfy the relation, and have the universal property;
* for a closed oriented surface they are what `Surface.IsStandardGeneratorSystem` asks of the group;
* the generators of the torus group `ℤ²` are an example; those of the trivial group are none,
  although they generate it and satisfy the relation.
-/

namespace Published3.SurfaceGeneratorsSanity

open scoped commutatorElement

variable {π : Type*} [Group π] {g : ℕ} {a b : Fin g → π}

/-- The relation. -/
theorem prod_eq_one (h : IsSurfaceGenerators a b) : (List.ofFn fun i => ⁅a i, b i⁆).prod = 1 :=
  SU2Rep.IsStandardGenerators.prod_ofFn_eq_one h

/-- The elements generate the group. -/
theorem closure_eq_top (h : IsSurfaceGenerators a b) :
    Subgroup.closure (Set.range a ∪ Set.range b) = ⊤ :=
  SU2Rep.IsStandardGenerators.closure_eq_top h

/-- The universal property: elements of a group that satisfy the relation are the values of a
homomorphism. -/
theorem exists_hom {H : Type*} [Group H] (h : IsSurfaceGenerators a b) (A B : Fin g → H)
    (hAB : (List.ofFn fun i => ⁅A i, B i⁆).prod = 1) :
    ∃ φ : π →* H, (∀ i, φ (a i) = A i) ∧ ∀ i, φ (b i) = B i := by
  obtain ⟨φ, hφ⟩ := SU2Rep.IsStandardGenerators.exists_hom h (Sum.elim A B) (by
    rw [SU2Rep.lift_commutatorProd, ← hAB]
    exact SU2Rep.prod_take_ofFn_self _)
  exact ⟨φ, fun i => by simpa using hφ (FreeGroup.of (Sum.inl i)),
    fun i => by simpa using hφ (FreeGroup.of (Sum.inr i))⟩

/-- The standard generators are the images of the letters of the group `SurfaceGroup g` under an
isomorphism. -/
theorem iff_exists_mulEquiv :
    IsSurfaceGenerators a b ↔ ∃ e : SurfaceGroup g ≃* π,
      (∀ i, e (PresentedGroup.of (Sum.inl i)) = a i) ∧
        ∀ i, e (PresentedGroup.of (Sum.inr i)) = b i := by
  have hr : SU2Rep.commutatorProd (fun j : Fin g => FreeGroup.of (Sum.inl j : Fin g ⊕ Fin g))
      (fun j : Fin g => FreeGroup.of (Sum.inr j)) g = SurfaceGroup.relator g :=
    SU2Rep.prod_take_ofFn_self _
  constructor
  · rintro ⟨h1, h2⟩
    rw [hr] at h2
    exact ⟨(QuotientGroup.quotientMulEquivOfEq h2.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective _ h1), fun i => FreeGroup.lift_apply_of,
      fun i => FreeGroup.lift_apply_of⟩
  · rintro ⟨e, h1, h2⟩
    have he : FreeGroup.lift (Sum.elim a b) =
        e.toMonoidHom.comp (PresentedGroup.mk {SurfaceGroup.relator g}) :=
      FreeGroup.ext_hom _ _ fun x => by
        rcases x with i | i
        · exact FreeGroup.lift_apply_of.trans (h1 i).symm
        · exact FreeGroup.lift_apply_of.trans (h2 i).symm
    refine ⟨?_, ?_⟩
    · rw [he]
      exact e.surjective.comp (PresentedGroup.mk_surjective _)
    · rw [he, hr]
      exact (MonoidHom.ker_mulEquiv_comp _ e).trans (QuotientGroup.ker_mk' _)

/-- For a closed surface the standard systems of generators of its fundamental group are of this
kind. -/
theorem iff_isPresentedBySurfaceRelation :
    IsSurfaceGenerators a b ↔ Surface.IsPresentedBySurfaceRelation a b ![] := by
  let F : FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin 0) ≃* FreeGroup (Fin g ⊕ Fin g) :=
    FreeGroup.freeGroupCongr (Equiv.sumEmpty _ _)
  have hF : FreeGroup.lift (Sum.elim (Sum.elim a b) ![]) =
      (FreeGroup.lift (Sum.elim a b)).comp F.toMonoidHom := by
    refine FreeGroup.ext_hom _ _ fun x => ?_
    rcases x with x | x
    · simp [F]
    · exact x.elim0
  have hr : F ((List.ofFn fun i : Fin g =>
      ⁅(FreeGroup.of (Sum.inl (Sum.inl i)) : FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin 0)),
        FreeGroup.of (Sum.inl (Sum.inr i))⁆).prod *
      (List.ofFn fun j : Fin 0 => FreeGroup.of (Sum.inr j)).prod) =
      SU2Rep.commutatorProd (fun j : Fin g => FreeGroup.of (Sum.inl j : Fin g ⊕ Fin g))
        (fun j : Fin g => FreeGroup.of (Sum.inr j)) g := by
    refine Eq.trans ?_ (SU2Rep.prod_take_ofFn_self _).symm
    simp [F, map_list_prod, List.map_ofFn, Function.comp_def, commutatorElement_def]
  rw [Surface.IsPresentedBySurfaceRelation, hF, ← MonoidHom.comap_ker]
  refine and_congr (EquivLike.surjective_comp F _).symm ?_
  rw [← hr, ← (Subgroup.comap_injective F.surjective).eq_iff]
  refine Eq.congr rfl ((Subgroup.comap_normalClosure _ F).symm.trans ?_)
  congr 1
  ext x
  exact F.injective.eq_iff

/-- In genus zero the group is trivial. -/
theorem genus_zero {π : Type} [Group π] (a b : Fin 0 → π) :
    IsSurfaceGenerators a b ↔ Subsingleton π := by
  constructor
  · intro h
    have h1 := closure_eq_top h
    rw [Set.range_eq_empty, Set.range_eq_empty, Set.union_self, Subgroup.closure_empty] at h1
    exact subsingleton_of_forall_eq 1 fun x => Subgroup.mem_bot.1 (h1 ▸ Subgroup.mem_top x)
  · intro h
    exact ⟨fun x => ⟨1, Subsingleton.elim _ _⟩, Subsingleton.elim _ _⟩

/-- **Example.**  The group `ℤ²` of the torus with its two generators. -/
theorem torus : IsSurfaceGenerators (fun _ : Fin 1 => Multiplicative.ofAdd ((1, 0) : ℤ × ℤ))
    (fun _ : Fin 1 => Multiplicative.ofAdd ((0, 1) : ℤ × ℤ)) :=
  SU2Rep.torus_presentation

/-- **Non-example.**  The trivial group is not the group of the torus: the relation is not the only
one. -/
theorem not_trivial : ¬ IsSurfaceGenerators (fun _ : Fin 1 => (1 : Multiplicative Unit)) fun _ =>
    1 :=
  fun h => by
    obtain ⟨φ, h1, -⟩ := exists_hom h (fun _ => Multiplicative.ofAdd (1 : ℤ)) 1 (by simp)
    exact absurd (h1 0) (by rw [map_one]; decide)

end Published3.SurfaceGeneratorsSanity
