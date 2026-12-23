/-
Tests for the objects preserved by a factor and for the sets `[s]`.
-/
import Canon.TensorCat.PreservedByFactor
import Canon.Lemmas.TensorCat.IsoRepresentatives
import Canon.Lemmas.TensorCat.SymmetricModular
import Canon.Lemmas.TensorCat.TensorZero
import Canon.Lemmas.TensorCat.UnitFactor.Pair
import Canon.Lemmas.TensorCat.UnitFactor.Splitting

/-!
# Tests for `TensorCat.UnitFactor.IsPreserved` and `TensorCat.UnitFactor.IsPreservedSimples`

Objects preserved by a factor `s`:

* the property depends only on the isomorphism class of the object (`isPreserved_of_iso`) and
  passes to tensor products `T ⊗ U` (`isPreserved_tensor`);
* with a simple unit object every object is preserved (`isPreserved_of_simple_unit`), and the
  unit object is preserved only when it is simple (`isPreserved_unit_iff`);
* the classes of `s.simples`, over which the Gauss sums of `s` run, are those of the simple
  objects preserved by `s` (`mk_mem_simples_iff_isPreserved`);
* in a multifusion category every simple object is preserved by exactly one factor
  (`existsUnique_isPreserved`), and a factor preserves itself and no other factor
  (`isPreserved_unitFactor_iff`);
* in the direct sum `C ⊕ C` of a fusion category with itself the factor `(𝟙, 0)` preserves
  exactly the pairs `(X, 0)`, and likewise for `(0, 𝟙)` (`isPreserved_pair_iff`).

Sets `[s]`:

* a set is a set `[s]` exactly when it is a set of representatives of the isomorphism classes
  of the simple objects preserved by `s` (`isPreservedSimples_iff`);
* such sets exist (`isPreservedSimples_image_out`), any two have isomorphic members
  (`existsUnique_iso_of_isPreservedSimples`), and each lists the classes of `s.simples` once
  (`isPreservedSimples_iff_simples`);
* with a simple unit object they are the sets of representatives of all simple objects
  (`isPreservedSimples_iff_of_simple_unit`), and in a multifusion category the sets of
  distinct factors have no isomorphic members (`isEmpty_iso_of_isPreservedSimples_of_ne`).

Finite-dimensional vector spaces over a field `k`, whose unit object `k` is simple, and pairs
of them, whose unit object `(k, k)` is the direct sum of the factors `(k, 0)` and `(0, k)`:

* the factor of vector spaces preserves every vector space (`isPreserved_vec`), `{k}` is a set
  `[s]` (`isPreservedSimples_vec`) and every set `[s]` has exactly one member
  (`exists_eq_singleton_of_isPreservedSimples_vec`);
* the empty set, a set with two isomorphic members and a set with a member that is not simple
  are not sets `[s]` (`not_isPreservedSimples_vec_empty`,
  `not_isPreservedSimples_vec_twistedUnit`, `not_isPreservedSimples_vec_zero`);
* no factor of the pairs preserves the unit object `(k, k)` (`not_isPreserved_unit_pairVec`);
  the factor `(k, 0)` preserves `(k, 0)` and not `(0, k)` (`isPreserved_pairAt_pairVec`), the
  set `{(k, 0)}` is a set `[s]` for it (`isPreservedSimples_pairVec`), such a factor exists
  (`exists_isPreserved_pairVec`), and the set `{(k, 0), (0, k)}` of all simple pairs is not one
  for any factor (`not_isPreservedSimples_pairVec_both`).
-/

namespace TensorCat

namespace PreservedByFactorSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

/-! ### Objects preserved by a factor -/

section Preserved

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [MonoidalCategory C]

/-- Property. Being preserved by a factor depends only on the isomorphism class of the
object. -/
theorem isPreserved_of_iso (s : UnitFactor C) {T T' : C} (e : T ≅ T') (h : s.IsPreserved T) :
    s.IsPreserved T' := by
  obtain ⟨f⟩ := h
  exact ⟨(whiskerLeftIso _ e).symm ≪≫ f ≪≫ e⟩

/-- Property. If `T` is preserved by the factor `s`, so is every tensor product `T ⊗ U`. -/
theorem isPreserved_tensor (s : UnitFactor C) {T : C} (h : s.IsPreserved T) (U : C) :
    s.IsPreserved (T ⊗ U) := by
  obtain ⟨f⟩ := h
  exact ⟨(α_ _ _ _).symm ≪≫ whiskerRightIso f U⟩

/-- Property. With a simple unit object, which is then its own only factor, every object is
preserved: `𝟙 ⊗ T ≅ T`. -/
theorem isPreserved_of_simple_unit [Simple (𝟙_ C)] (s : UnitFactor C) (T : C) :
    s.IsPreserved T :=
  have := s.isIso_arrow
  unitSubobject_nonempty_tensor_iso s.subobject T

/-- Property. The unit object is preserved by a factor only when it is simple: from
`s ⊗ 𝟙 ≅ 𝟙` the unit object is isomorphic to the simple object `s`. -/
theorem isPreserved_unit_iff (s : UnitFactor C) : s.IsPreserved (𝟙_ C) ↔ Simple (𝟙_ C) := by
  constructor
  · rintro ⟨f⟩
    have := s.simple
    exact Simple.of_iso (f.symm ≪≫ ρ_ _)
  · intro h
    exact isPreserved_of_simple_unit s _

/-- Property. The classes of simple objects in the set `s.simples`, over which the Gauss sums
of the factor `s` run, are the classes of the simple objects preserved by `s`. -/
theorem mk_mem_simples_iff_isPreserved (s : UnitFactor C) (X : C) [Simple X] :
    SimpleClass.mk X ∈ s.simples ↔ s.IsPreserved X :=
  s.mem_simples_iff X

end Preserved

section Multifusion

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- Property. In a multifusion category every simple object is preserved by exactly one
factor. -/
theorem existsUnique_isPreserved [IsMultifusion k C] (X : C) [Simple X] :
    ∃! s : UnitFactor C, s.IsPreserved X := by
  have := IsLocallyFinite.hasKernels k C
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  obtain ⟨s, hs, hu⟩ :=
    UnitFactor.existsUnique_mem_simples (exists_bicone_simple k (𝟙_ C)) (SimpleClass.mk X)
  exact ⟨s, (s.mem_simples_iff X).1 hs, fun t ht => hu t ((t.mem_simples_iff X).2 ht)⟩

/-- Property. In a multifusion category a factor preserves itself and no other factor: the
tensor product of two distinct factors is zero. -/
theorem isPreserved_unitFactor_iff [IsMultifusion k C] (s s' : UnitFactor C) :
    s.IsPreserved (s'.subobject : C) ↔ s = s' := by
  have := IsLocallyFinite.hasKernels k C
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have h := exists_bicone_simple k (𝟙_ C)
  constructor
  · rintro ⟨f⟩
    by_contra hne
    have := s'.simple
    exact Simple.not_isZero _ ((UnitFactor.isZero_tensor_of_ne h hne).of_iso f.symm)
  · rintro rfl
    exact UnitFactor.nonempty_tensor_self_iso h s

/-- Example. In the direct sum `C ⊕ C` of a fusion category with itself, the category of pairs
of objects of `C`, the factor `(𝟙, 0)` preserves exactly the pairs `(X, 0)` and the factor
`(0, 𝟙)` exactly the pairs `(0, X)`: the factor whose component at the index other than `j` is
zero preserves the pairs whose component at that index is zero. -/
theorem isPreserved_pair_iff [IsFusion k C] (s : UnitFactor (Discrete WalkingPair ⥤ C))
    (j : WalkingPair)
    (hz : IsZero ((s.subobject : Discrete WalkingPair ⥤ C).obj ⟨WalkingPair.swap j⟩))
    (X : Discrete WalkingPair ⥤ C) :
    s.IsPreserved X ↔ IsZero (X.obj ⟨WalkingPair.swap j⟩) := by
  have := UnitFactor.isIso_app_of_isZero_swap k s hz
  have hmp : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB (k := k)
  exact pairUnitSubobject_nonempty_tensor_iso_iff j s.subobject hz X

end Multifusion

/-! ### The sets `[s]` -/

section Simples

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [MonoidalCategory C]

/-- Property. A set `S` is a set `[s]` exactly when it is a set of representatives of the
isomorphism classes of the simple objects preserved by `s`: its members are simple objects
preserved by `s`, isomorphic members are equal, and every simple object preserved by `s` is
isomorphic to a member. -/
theorem isPreservedSimples_iff (s : UnitFactor C) (S : Set C) :
    s.IsPreservedSimples S ↔ (∀ P ∈ S, Simple P ∧ s.IsPreserved P) ∧
      (∀ P ∈ S, ∀ Q ∈ S, Nonempty (P ≅ Q) → P = Q) ∧
      ∀ X : C, Simple X → s.IsPreserved X → ∃ P ∈ S, Nonempty (X ≅ P) :=
  (maximal_pairwise_isEmpty_iso_iff (fun P => Simple P ∧ s.IsPreserved P) S).trans
    ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun X hX hp => h3 X ⟨hX, hp⟩⟩,
      fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun X hX => h3 X hX.1 hX.2⟩⟩

/-- Property. Sets `[s]` exist: the chosen representatives of the classes in `s.simples`, the
index set of the Gauss sums of the factor `s`, form one. -/
theorem isPreservedSimples_image_out (s : UnitFactor C) :
    s.IsPreservedSimples (SimpleClass.out '' s.simples) := by
  rw [isPreservedSimples_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro P ⟨i, hi, rfl⟩
    exact ⟨inferInstance, hi⟩
  · rintro P ⟨i, hi, rfl⟩ Q ⟨j, hj, rfl⟩ h
    rw [SimpleClass.eq_of_nonempty_out_iso h]
  · intro X hX hp
    exact ⟨(SimpleClass.mk X).out, ⟨SimpleClass.mk X, (s.mem_simples_iff X).2 hp, rfl⟩,
      ⟨(SimpleClass.nonempty_out_mk_iso X).some.symm⟩⟩

/-- Property. The choice of a set `[s]` does not matter: every member of one such set is
isomorphic to exactly one member of any other. -/
theorem existsUnique_iso_of_isPreservedSimples {s : UnitFactor C} {S S' : Set C}
    (h : s.IsPreservedSimples S) (h' : s.IsPreservedSimples S') {P : C} (hP : P ∈ S) :
    ∃! Q, Q ∈ S' ∧ Nonempty (P ≅ Q) := by
  rw [isPreservedSimples_iff] at h h'
  obtain ⟨Q, hQ, ⟨e⟩⟩ := h'.2.2 P (h.1 P hP).1 (h.1 P hP).2
  exact ⟨Q, ⟨hQ, ⟨e⟩⟩, fun Q' ⟨hQ', ⟨e'⟩⟩ => h'.2.1 Q' hQ' Q hQ ⟨e'.symm ≪≫ e⟩⟩

/-- Property. A set `[s]` lists the classes in `s.simples` once each: its members are
isomorphic to representatives of classes in `s.simples`, and every class in `s.simples` has
exactly one member of the set among its objects. -/
theorem isPreservedSimples_iff_simples (s : UnitFactor C) (S : Set C) :
    s.IsPreservedSimples S ↔ (∀ P ∈ S, ∃ i ∈ s.simples, Nonempty (P ≅ i.out)) ∧
      ∀ i ∈ s.simples, ∃! P, P ∈ S ∧ Nonempty (P ≅ i.out) := by
  rw [isPreservedSimples_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun P hP => ?_, fun i hi => ?_⟩
    · have := (h1 P hP).1
      exact ⟨SimpleClass.mk P, (s.mem_simples_iff P).2 (h1 P hP).2,
        ⟨(SimpleClass.nonempty_out_mk_iso P).some.symm⟩⟩
    · obtain ⟨P, hP, ⟨e⟩⟩ := h3 i.out inferInstance hi
      exact ⟨P, ⟨hP, ⟨e.symm⟩⟩, fun P' ⟨hP', ⟨e'⟩⟩ => h2 P' hP' P hP ⟨e' ≪≫ e⟩⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun P hP => ?_, fun P hP Q hQ ⟨f⟩ => ?_, fun X hX hp => ?_⟩
    · obtain ⟨i, hi, ⟨e⟩⟩ := h1 P hP
      exact ⟨Simple.of_iso e, isPreserved_of_iso s e.symm hi⟩
    · obtain ⟨i, hi, ⟨e⟩⟩ := h1 P hP
      exact (h2 i hi).unique ⟨hP, ⟨e⟩⟩ ⟨hQ, ⟨f.symm ≪≫ e⟩⟩
    · obtain ⟨P, ⟨hP, ⟨e⟩⟩, -⟩ := h2 (SimpleClass.mk X) ((s.mem_simples_iff X).2 hp)
      exact ⟨P, hP, ⟨(SimpleClass.nonempty_out_mk_iso X).some.symm ≪≫ e.symm⟩⟩

/-- Property. With a simple unit object a set `[s]` is a set of representatives of the
isomorphism classes of all simple objects. -/
theorem isPreservedSimples_iff_of_simple_unit [Simple (𝟙_ C)] (s : UnitFactor C) (S : Set C) :
    s.IsPreservedSimples S ↔ (∀ P ∈ S, Simple P) ∧
      (∀ P ∈ S, ∀ Q ∈ S, Nonempty (P ≅ Q) → P = Q) ∧
      ∀ X : C, Simple X → ∃ P ∈ S, Nonempty (X ≅ P) := by
  rw [isPreservedSimples_iff]
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨fun P hP => (h1 P hP).1, h2,
      fun X hX => h3 X hX (isPreserved_of_simple_unit s X)⟩,
    fun ⟨h1, h2, h3⟩ => ⟨fun P hP => ⟨h1 P hP, isPreserved_of_simple_unit s P⟩, h2,
      fun X hX _ => h3 X hX⟩⟩

end Simples

section SimplesMultifusion

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- Property. In a multifusion category the sets `[s]` of distinct factors have no isomorphic
members: the factors split the simple objects. -/
theorem isEmpty_iso_of_isPreservedSimples_of_ne [IsMultifusion k C] {s s' : UnitFactor C}
    (hne : s ≠ s') {S S' : Set C} (h : s.IsPreservedSimples S) (h' : s'.IsPreservedSimples S')
    {P Q : C} (hP : P ∈ S) (hQ : Q ∈ S') : IsEmpty (P ≅ Q) := by
  rw [isPreservedSimples_iff] at h h'
  refine ⟨fun e => hne ?_⟩
  have := (h.1 P hP).1
  exact (existsUnique_isPreserved k P).unique (h.1 P hP).2
    (isPreserved_of_iso s' e.symm (h'.1 Q hQ).2)

end SimplesMultifusion

/-! ### Finite-dimensional vector spaces, and pairs of them -/

section Vec

variable (k : Type) [Field k]

/-- Example. In the category of finite-dimensional vector spaces over a field `k`, whose unit
object `k` is simple, the factor preserves every vector space. -/
theorem isPreserved_vec (s : UnitFactor (FGModuleCat.{0} k)) (V : FGModuleCat.{0} k) :
    s.IsPreserved V :=
  have := fgModuleCat_simple_unit k
  isPreserved_of_simple_unit s V

/-- Example. For finite-dimensional vector spaces the set `{k}` is a set `[s]`. -/
theorem isPreservedSimples_vec (s : UnitFactor (FGModuleCat.{0} k)) :
    s.IsPreservedSimples {𝟙_ (FGModuleCat.{0} k)} := by
  have := fgModuleCat_simple_unit k
  rw [isPreservedSimples_iff_of_simple_unit]
  refine ⟨?_, ?_, ?_⟩
  · rintro P rfl
    infer_instance
  · rintro P rfl Q rfl -
    rfl
  · intro X hX
    exact ⟨_, rfl, fgModuleCat_simple_iso_unit k X⟩

/-- Property. For finite-dimensional vector spaces every set `[s]` has exactly one member, a
vector space of dimension one. -/
theorem exists_eq_singleton_of_isPreservedSimples_vec (s : UnitFactor (FGModuleCat.{0} k))
    {S : Set (FGModuleCat.{0} k)} (h : s.IsPreservedSimples S) :
    ∃ P, S = {P} ∧ Nonempty (P ≅ 𝟙_ (FGModuleCat.{0} k)) := by
  have := fgModuleCat_simple_unit k
  rw [isPreservedSimples_iff_of_simple_unit] at h
  obtain ⟨P, hP, ⟨e⟩⟩ := h.2.2 (𝟙_ (FGModuleCat.{0} k)) inferInstance
  refine ⟨P, Set.eq_singleton_iff_unique_mem.2 ⟨hP, fun Q hQ => ?_⟩, ⟨e.symm⟩⟩
  have := h.1 Q hQ
  exact h.2.1 Q hQ P hP ⟨(fgModuleCat_simple_iso_unit k Q).some ≪≫ e⟩

/-- Non-example. The empty set is not a set `[s]`: it is not maximal. -/
theorem not_isPreservedSimples_vec_empty (s : UnitFactor (FGModuleCat.{0} k)) :
    ¬ s.IsPreservedSimples (∅ : Set (FGModuleCat.{0} k)) := fun h => by
  obtain ⟨P, hP, -⟩ := exists_eq_singleton_of_isPreservedSimples_vec k s h
  exact Set.singleton_ne_empty P hP.symm

/-- Non-example. A set with two distinct isomorphic members is not a set `[s]`: the unit object
`k` together with `twistedUnit k`, the set `k` with the vector space structure transported
along `x ↦ x + 1`. -/
theorem not_isPreservedSimples_vec_twistedUnit (s : UnitFactor (FGModuleCat.{0} k)) :
    ¬ s.IsPreservedSimples {𝟙_ (FGModuleCat.{0} k), twistedUnit k} := fun h => by
  obtain ⟨P, hP, -⟩ := exists_eq_singleton_of_isPreservedSimples_vec k s h
  have h1 : 𝟙_ (FGModuleCat.{0} k) ∈ ({P} : Set (FGModuleCat.{0} k)) :=
    hP ▸ Set.mem_insert _ _
  have h2 : twistedUnit k ∈ ({P} : Set (FGModuleCat.{0} k)) :=
    hP ▸ Set.mem_insert_of_mem _ rfl
  exact twistedUnit_ne k (h2.trans h1.symm)

/-- Non-example. A set with a member that is not simple is not a set `[s]`: the unit object
together with the zero vector space, which the factor preserves. -/
theorem not_isPreservedSimples_vec_zero (s : UnitFactor (FGModuleCat.{0} k)) :
    ¬ s.IsPreservedSimples {𝟙_ (FGModuleCat.{0} k), FGModuleCat.of k PUnit} := fun h => by
  rw [isPreservedSimples_iff] at h
  have hs := (h.1 (FGModuleCat.of k PUnit) (Set.mem_insert_of_mem _ rfl)).1
  exact Simple.not_isZero _ ((fgModuleCat_isZero_iff_finrank (FGModuleCat.of k PUnit)).2
    Module.finrank_zero_of_subsingleton)

end Vec

section PairVec

variable (k : Type) [Field k]

/-- Non-example. In the category of pairs of finite-dimensional vector spaces, whose unit
object `(k, k)` is the direct sum of the factors `(k, 0)` and `(0, k)`, no factor preserves
the unit object. -/
theorem not_isPreserved_unit_pairVec
    (s : UnitFactor (Discrete WalkingPair ⥤ FGModuleCat.{0} k)) :
    ¬ s.IsPreserved (𝟙_ (Discrete WalkingPair ⥤ FGModuleCat.{0} k)) :=
  fun h => pair_not_simple_unit ((isPreserved_unit_iff s).1 h)

/-- Example. In the category of pairs of finite-dimensional vector spaces the factor at the
index `j`, whose component at the other index is zero, preserves the pair with `k` at `j` and
`0` at the other index, and does not preserve the pair with `k` at the other index. -/
theorem isPreserved_pairAt_pairVec (s : UnitFactor (Discrete WalkingPair ⥤ FGModuleCat.{0} k))
    (j : WalkingPair)
    (hz : IsZero ((s.subobject : Discrete WalkingPair ⥤ FGModuleCat.{0} k).obj
      ⟨WalkingPair.swap j⟩)) :
    s.IsPreserved (pairAt j (𝟙_ (FGModuleCat.{0} k))) ∧
      ¬ s.IsPreserved (pairAt (WalkingPair.swap j) (𝟙_ (FGModuleCat.{0} k))) := by
  have := (fgModuleCat_isModular_refl k).1.1
  have := fgModuleCat_simple_unit k
  refine ⟨(isPreserved_pair_iff k s j hz _).2 (pairAt_isZero_swap j _), fun h => ?_⟩
  exact Simple.not_isZero (𝟙_ (FGModuleCat.{0} k))
    (((isPreserved_pair_iff k s j hz _).1 h).of_iso (pairAtIso (WalkingPair.swap j) _).symm)

/-- Example. In the category of pairs of finite-dimensional vector spaces, for the factor at
the index `j` the one pair with `k` at `j` and `0` at the other index is a set `[s]`. -/
theorem isPreservedSimples_pairVec (s : UnitFactor (Discrete WalkingPair ⥤ FGModuleCat.{0} k))
    (j : WalkingPair)
    (hz : IsZero ((s.subobject : Discrete WalkingPair ⥤ FGModuleCat.{0} k).obj
      ⟨WalkingPair.swap j⟩)) :
    s.IsPreservedSimples {pairAt j (𝟙_ (FGModuleCat.{0} k))} := by
  have := (fgModuleCat_isModular_refl k).1.1
  have := fgModuleCat_simple_unit k
  rw [isPreservedSimples_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro P rfl
    exact ⟨pairAt_simple j _, (isPreserved_pairAt_pairVec k s j hz).1⟩
  · rintro P rfl Q rfl -
    rfl
  · intro X hX hp
    have hX0 := (isPreserved_pair_iff k s j hz X).1 hp
    have hXj : Simple (X.obj ⟨j⟩) := pair_simple_at_of_simple j hX hX0
    refine ⟨_, rfl, ?_⟩
    rw [pair_nonempty_iso_iff, pair_forall_iff j]
    exact ⟨⟨(fgModuleCat_simple_iso_unit k (X.obj ⟨j⟩)).some ≪≫ (pairAtIso j _).symm⟩,
      ⟨hX0.iso (pairAt_isZero_swap j _)⟩⟩

/-- Non-example. In the category of pairs of finite-dimensional vector spaces the set of the
two simple pairs `(k, 0)` and `(0, k)`, a set of representatives of all the simple objects, is
not a set `[s]` for any factor `s`: one of its members is not preserved. -/
theorem not_isPreservedSimples_pairVec_both
    (s : UnitFactor (Discrete WalkingPair ⥤ FGModuleCat.{0} k)) :
    ¬ s.IsPreservedSimples {pairAt WalkingPair.left (𝟙_ (FGModuleCat.{0} k)),
      pairAt WalkingPair.right (𝟙_ (FGModuleCat.{0} k))} := fun h => by
  have := (fgModuleCat_isModular_refl k).1.1
  rw [isPreservedSimples_iff] at h
  obtain ⟨e, he⟩ := UnitFactor.exists_pairEquiv k (C := FGModuleCat.{0} k)
  obtain ⟨j, rfl⟩ := e.surjective s
  have hz := (he j (e j)).2 rfl
  refine (isPreserved_pairAt_pairVec k (e j) j hz).2 (h.1 _ ?_).2
  cases j
  · exact Set.mem_insert_of_mem _ rfl
  · exact Set.mem_insert _ _

/-- Example. Such factors exist: the category of pairs of finite-dimensional vector spaces has a
factor that preserves the pair `(k, 0)` and does not preserve the pair `(0, k)`, and for which
the one pair `(k, 0)` is a set `[s]`. -/
theorem exists_isPreserved_pairVec :
    ∃ s : UnitFactor (Discrete WalkingPair ⥤ FGModuleCat.{0} k),
      s.IsPreserved (pairAt WalkingPair.left (𝟙_ (FGModuleCat.{0} k))) ∧
        ¬ s.IsPreserved (pairAt WalkingPair.right (𝟙_ (FGModuleCat.{0} k))) ∧
          s.IsPreservedSimples {pairAt WalkingPair.left (𝟙_ (FGModuleCat.{0} k))} := by
  have := (fgModuleCat_isModular_refl k).1.1
  obtain ⟨e, he⟩ := UnitFactor.exists_pairEquiv k (C := FGModuleCat.{0} k)
  have hz := (he WalkingPair.left (e WalkingPair.left)).2 rfl
  exact ⟨e WalkingPair.left, (isPreserved_pairAt_pairVec k _ _ hz).1,
    (isPreserved_pairAt_pairVec k _ _ hz).2, isPreservedSimples_pairVec k _ _ hz⟩

end PairVec

end PreservedByFactorSanity

end TensorCat
