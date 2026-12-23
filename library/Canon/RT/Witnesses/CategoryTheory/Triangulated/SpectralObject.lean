import Canon.CategoryTheory.Triangulated.SpectralObject
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.CategoryTheory.Triangulated.TStructure.Induced

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.Pretriangulated
  _root_.CategoryTheory.Triangulated

namespace RT.Witnesses.CategoryTheory.Triangulated.SpectralObject

section General

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, Functor.Additive (shiftFunctor C n)] [Pretriangulated C] [IsTriangulated C]

/-- The t-structure induced by `t` on its bounded objects `t.bounded` is non-degenerate: an
object `≥ a` for some `a` which is `≤ a - 1` is zero (and dually). -/
theorem onBounded_isNonDegenerate (t : TStructure C) :
    (t.bounded.tStructure t).IsNonDegenerate where
  isZero_of_forall_le X hX := by
    obtain ⟨⟨a, _⟩, -⟩ := X.property
    have : t.IsLE X.obj (a - 1) := ⟨hX (a - 1)⟩
    exact IsZero.of_full_of_faithful_of_isZero t.bounded.ι X (t.isZero X.obj (a - 1) a)
  isZero_of_forall_ge X hX := by
    obtain ⟨-, ⟨b, _⟩⟩ := X.property
    have : t.IsGE X.obj (b + 1) := ⟨hX (b + 1)⟩
    exact IsZero.of_full_of_faithful_of_isZero t.bounded.ι X (t.isZero X.obj b (b + 1))

/-- For any t-structure `t`, its bounded objects carry the t-structure induced by `t` and `t`
(taken twice), and it is non-degenerate. -/
theorem bounded_hasCommonInducedTStructure (t : TStructure C) :
    t.bounded.HasCommonInducedTStructure t t where
  hasInduced := inferInstance
  le_iff _ _ _ := Iff.rfl
  ge_iff _ _ _ := Iff.rfl
  isNonDegenerate := onBounded_isNonDegenerate t

end General

section Product

open ZeroObject

variable (D : Type*) [Category* D] (D' : Type*) [Category* D']

instance prodPreadditive [Preadditive D] [Preadditive D'] : Preadditive (D × D') where
  homGroup X Y := inferInstanceAs (AddCommGroup ((X.1 ⟶ Y.1) × (X.2 ⟶ Y.2)))
  add_comp _ _ _ _ _ _ := Prod.ext (Preadditive.add_comp _ _ _ _ _ _)
    (Preadditive.add_comp _ _ _ _ _ _)
  comp_add _ _ _ _ _ _ := Prod.ext (Preadditive.comp_add _ _ _ _ _ _)
    (Preadditive.comp_add _ _ _ _ _ _)

variable {D D'} in
@[simp] lemma prod_zero_fst [Preadditive D] [Preadditive D'] (X Y : D × D') :
    (0 : X ⟶ Y).1 = 0 := rfl

variable {D D'} in
@[simp] lemma prod_zero_snd [Preadditive D] [Preadditive D'] (X Y : D × D') :
    (0 : X ⟶ Y).2 = 0 := rfl

variable {D D'} in
@[simp] lemma prod_neg_fst [Preadditive D] [Preadditive D'] {X Y : D × D'} (f : X ⟶ Y) :
    (-f).1 = -f.1 := rfl

variable {D D'} in
@[simp] lemma prod_neg_snd [Preadditive D] [Preadditive D'] {X Y : D × D'} (f : X ⟶ Y) :
    (-f).2 = -f.2 := rfl

variable {D D'} in
lemma prod_isZero_iff [Preadditive D] [Preadditive D'] (X : D × D') :
    IsZero X ↔ IsZero X.1 ∧ IsZero X.2 := by
  simp only [IsZero.iff_id_eq_zero]
  constructor
  · intro h
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  · rintro ⟨h₁, h₂⟩
    exact Prod.ext h₁ h₂

instance prodHasZeroObject [Preadditive D] [Preadditive D'] [HasZeroObject D]
    [HasZeroObject D'] : HasZeroObject (D × D') :=
  ⟨⟨((0 : D), (0 : D')), (prod_isZero_iff _).2 ⟨isZero_zero D, isZero_zero D'⟩⟩⟩

variable [HasShift D ℤ] [HasShift D' ℤ]

/-- The componentwise shift on `D × D'`. -/
noncomputable def prodShiftCore : ShiftMkCore (D × D') ℤ where
  F n := (shiftFunctor D n).prod (shiftFunctor D' n)
  zero := NatIso.ofComponents
    (fun X ↦ Iso.prod ((shiftFunctorZero D ℤ).app X.1) ((shiftFunctorZero D' ℤ).app X.2))
    (fun f ↦ Prod.ext (by simp) (by simp))
  add a b := NatIso.ofComponents
    (fun X ↦ Iso.prod ((shiftFunctorAdd D a b).app X.1) ((shiftFunctorAdd D' a b).app X.2))
    (fun f ↦ Prod.ext (by simp) (by simp))
  assoc_hom_app m₁ m₂ m₃ X := Prod.ext
    (by simpa [shiftFunctorAdd'] using shiftFunctorAdd_assoc_hom_app m₁ m₂ m₃ X.1)
    (by simpa [shiftFunctorAdd'] using shiftFunctorAdd_assoc_hom_app m₁ m₂ m₃ X.2)
  zero_add_hom_app n X := Prod.ext
    (by simpa using shiftFunctorAdd_zero_add_hom_app n X.1)
    (by simpa using shiftFunctorAdd_zero_add_hom_app n X.2)
  add_zero_hom_app n X := Prod.ext
    (by simpa using shiftFunctorAdd_add_zero_hom_app n X.1)
    (by simpa using shiftFunctorAdd_add_zero_hom_app n X.2)

noncomputable instance prodHasShift : HasShift (D × D') ℤ :=
  hasShiftMk (D × D') ℤ (prodShiftCore D D')

variable {D D'}

@[simp] lemma prod_shift_obj (n : ℤ) (X : D × D') :
    (shiftFunctor (D × D') n).obj X = (X.1⟦n⟧, X.2⟦n⟧) := rfl

@[simp] lemma prod_shift_map_fst (n : ℤ) {X Y : D × D'} (f : X ⟶ Y) :
    ((shiftFunctor (D × D') n).map f).1 = f.1⟦n⟧' := rfl

@[simp] lemma prod_shift_map_snd (n : ℤ) {X Y : D × D'} (f : X ⟶ Y) :
    ((shiftFunctor (D × D') n).map f).2 = f.2⟦n⟧' := rfl

variable [Preadditive D] [Preadditive D'] [HasZeroObject D] [HasZeroObject D']
  [∀ n : ℤ, (shiftFunctor D n).Additive] [∀ n : ℤ, (shiftFunctor D' n).Additive]

instance prodShiftAdditive (n : ℤ) : (shiftFunctor (D × D') n).Additive where
  map_add := Prod.ext (Functor.map_add _) (Functor.map_add _)

/-- The first component of a triangle in `D × D'`. -/
noncomputable def triFst (T : Triangle (D × D')) : Triangle D :=
  Triangle.mk T.mor₁.1 T.mor₂.1 T.mor₃.1

/-- The second component of a triangle in `D × D'`. -/
noncomputable def triSnd (T : Triangle (D × D')) : Triangle D' :=
  Triangle.mk T.mor₁.2 T.mor₂.2 T.mor₃.2

/-- An isomorphism of triangles of `D × D'` gives one of first components. -/
noncomputable def triFstIso {T₁ T₂ : Triangle (D × D')} (e : T₁ ≅ T₂) :
    triFst T₁ ≅ triFst T₂ :=
  Triangle.isoMk _ _ ((_root_.CategoryTheory.Prod.fst D D').mapIso (Triangle.π₁.mapIso e))
    ((_root_.CategoryTheory.Prod.fst D D').mapIso (Triangle.π₂.mapIso e))
    ((_root_.CategoryTheory.Prod.fst D D').mapIso (Triangle.π₃.mapIso e))
    (by exact congrArg Prod.fst e.hom.comm₁) (by exact congrArg Prod.fst e.hom.comm₂)
    (by exact congrArg Prod.fst e.hom.comm₃)

/-- An isomorphism of triangles of `D × D'` gives one of second components. -/
noncomputable def triSndIso {T₁ T₂ : Triangle (D × D')} (e : T₁ ≅ T₂) :
    triSnd T₁ ≅ triSnd T₂ :=
  Triangle.isoMk _ _ ((_root_.CategoryTheory.Prod.snd D D').mapIso (Triangle.π₁.mapIso e))
    ((_root_.CategoryTheory.Prod.snd D D').mapIso (Triangle.π₂.mapIso e))
    ((_root_.CategoryTheory.Prod.snd D D').mapIso (Triangle.π₃.mapIso e))
    (by exact congrArg Prod.snd e.hom.comm₁) (by exact congrArg Prod.snd e.hom.comm₂)
    (by exact congrArg Prod.snd e.hom.comm₃)

variable [Pretriangulated D] [Pretriangulated D']

/-- `D × D'` is pretriangulated, a triangle being distinguished when both of its components are.
-/
noncomputable instance prodPretriangulated : Pretriangulated (D × D') where
  distinguishedTriangles := {T | triFst T ∈ distTriang D ∧ triSnd T ∈ distTriang D'}
  isomorphic_distinguished T₁ h T₂ e :=
    ⟨isomorphic_distinguished _ h.1 _ (triFstIso e), isomorphic_distinguished _ h.2 _ (triSndIso e)⟩
  contractible_distinguished X := by
    have h₀ := (prod_isZero_iff _).1 (isZero_zero (D × D'))
    refine ⟨isomorphic_distinguished _ (contractible_distinguished X.1) _
      (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (h₀.1.iso (isZero_zero D)) ?_ ?_ ?_),
      isomorphic_distinguished _ (contractible_distinguished X.2) _
      (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (h₀.2.iso (isZero_zero D')) ?_ ?_ ?_)⟩
    all_goals first
      | exact (isZero_zero _).eq_of_tgt _ _
      | exact h₀.1.eq_of_src _ _
      | exact h₀.2.eq_of_src _ _
      | rfl
  distinguished_cocone_triangle {X Y} f := by
    obtain ⟨Z₁, g₁, h₁, H₁⟩ := distinguished_cocone_triangle f.1
    obtain ⟨Z₂, g₂, h₂, H₂⟩ := distinguished_cocone_triangle f.2
    exact ⟨(Z₁, Z₂), (g₁, g₂), (h₁, h₂), H₁, H₂⟩
  rotate_distinguished_triangle T :=
    and_congr (rotate_distinguished_triangle (triFst T))
      (rotate_distinguished_triangle (triSnd T))
  complete_distinguished_triangle_morphism T₁ T₂ h₁ h₂ a b comm := by
    obtain ⟨c₁, hc₁, hc₁'⟩ := complete_distinguished_triangle_morphism _ _ h₁.1 h₂.1 a.1 b.1
      (congrArg Prod.fst comm)
    obtain ⟨c₂, hc₂, hc₂'⟩ := complete_distinguished_triangle_morphism _ _ h₁.2 h₂.2 a.2 b.2
      (congrArg Prod.snd comm)
    exact ⟨(c₁, c₂), Prod.ext hc₁ hc₂, Prod.ext hc₁' hc₂'⟩

/-- The product t-structure on `D × D'`: `X ≤ n` iff both components are. -/
def prodTStructure (t : TStructure D) (t' : TStructure D') : TStructure (D × D') where
  le n X := t.le n X.1 ∧ t'.le n X.2
  ge n X := t.ge n X.1 ∧ t'.ge n X.2
  le_isClosedUnderIsomorphisms n :=
    ⟨fun e h ↦ ⟨(t.le n).prop_of_iso ((_root_.CategoryTheory.Prod.fst D D').mapIso e) h.1,
      (t'.le n).prop_of_iso ((_root_.CategoryTheory.Prod.snd D D').mapIso e) h.2⟩⟩
  ge_isClosedUnderIsomorphisms n :=
    ⟨fun e h ↦ ⟨(t.ge n).prop_of_iso ((_root_.CategoryTheory.Prod.fst D D').mapIso e) h.1,
      (t'.ge n).prop_of_iso ((_root_.CategoryTheory.Prod.snd D D').mapIso e) h.2⟩⟩
  le_shift n a n' h X hX := ⟨t.le_shift n a n' h _ hX.1, t'.le_shift n a n' h _ hX.2⟩
  ge_shift n a n' h X hX := ⟨t.ge_shift n a n' h _ hX.1, t'.ge_shift n a n' h _ hX.2⟩
  zero' _ _ f hX hY := Prod.ext (t.zero' f.1 hX.1 hY.1) (t'.zero' f.2 hX.2 hY.2)
  le_zero_le X hX := ⟨t.le_zero_le _ hX.1, t'.le_zero_le _ hX.2⟩
  ge_one_le X hX := ⟨t.ge_one_le _ hX.1, t'.ge_one_le _ hX.2⟩
  exists_triangle_zero_one A := by
    obtain ⟨X₁, Y₁, hX₁, hY₁, f₁, g₁, h₁, H₁⟩ := t.exists_triangle_zero_one A.1
    obtain ⟨X₂, Y₂, hX₂, hY₂, f₂, g₂, h₂, H₂⟩ := t'.exists_triangle_zero_one A.2
    exact ⟨(X₁, X₂), (Y₁, Y₂), ⟨hX₁, hX₂⟩, ⟨hY₁, hY₂⟩, (f₁, f₂), (g₁, g₂), (h₁, h₂), H₁, H₂⟩

end Product

section Shifted

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- The t-structure `t` shifted by `k`: `X ≤ n` iff `X ≤ n + k` for `t`. -/
def shiftedTStructure (t : TStructure C) (k : ℤ) : TStructure C where
  le n := t.le (n + k)
  ge n := t.ge (n + k)
  le_shift n a n' h X hX := t.le_shift (n + k) a (n' + k) (by lia) X hX
  ge_shift n a n' h X hX := t.ge_shift (n + k) a (n' + k) (by lia) X hX
  zero' X Y f hX hY := by
    have : t.IsLE X (0 + k) := ⟨hX⟩
    have : t.IsGE Y (1 + k) := ⟨hY⟩
    exact t.zero f (0 + k) (1 + k)
  le_zero_le := t.le_monotone (by lia)
  ge_one_le := t.ge_antitone (by lia)
  exists_triangle_zero_one A := t.exists_triangle A (0 + k) (1 + k) (by lia)

end Shifted

section Model

open ZeroObject

variable {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]
  {D' : Type*} [Category* D'] [Preadditive D'] [HasZeroObject D'] [HasShift D' ℤ]
  [∀ n : ℤ, (shiftFunctor D' n).Additive] [Pretriangulated D']

/-- The objects `(X, 0)` of `D × D'` with `X` bounded for `t`. -/
def boundedFst (t : TStructure D) : ObjectProperty (D × D') :=
  fun X ↦ t.bounded X.1 ∧ IsZero X.2

instance (t : TStructure D) : (boundedFst (D' := D') t).IsTriangulated where
  exists_zero := ⟨((0 : D), (0 : D')), (prod_isZero_iff _).2 ⟨isZero_zero D, isZero_zero D'⟩,
    ⟨⟨⟨0, t.isGE_of_isZero (isZero_zero D) 0⟩, ⟨0, t.isLE_of_isZero (isZero_zero D) 0⟩⟩,
      isZero_zero D'⟩⟩
  isStableUnderShiftBy a := ⟨fun X hX ↦ ⟨t.bounded.le_shift a _ hX.1,
    (shiftFunctor D' a).map_isZero hX.2⟩⟩
  ext₂' T hT h₁ h₃ := ObjectProperty.le_isoClosure _ _
    ⟨by
      obtain ⟨Y, hY, ⟨e⟩⟩ := t.bounded.ext_of_isTriangulatedClosed₂' _ hT.1 h₁.1 h₃.1
      exact t.bounded.prop_of_iso e.symm hY,
    Triangle.isZero₂_of_isZero₁₃ _ hT.2 h₁.2 h₃.2⟩

instance boundedFst_hasInducedTStructure (t : TStructure D) (t' : TStructure D') :
    (boundedFst (D' := D') t).HasInducedTStructure (prodTStructure t t') where
  exists_triangle_zero_one A hA := by
    obtain ⟨X, Y, hX, hY, f, g, h, hT, ⟨X', hX', ⟨eX⟩⟩, ⟨Y', hY', ⟨eY⟩⟩⟩ :=
      ObjectProperty.HasInducedTStructure.exists_triangle_zero_one (P := t.bounded) (t := t)
        A.1 hA.1
    exact ⟨(X, A.2), (Y, 0), ⟨⟨hX.le, (t'.isLE_of_isZero hA.2 0).le⟩⟩,
      ⟨⟨hY.ge, (t'.isGE_of_isZero (isZero_zero D') 1).ge⟩⟩, (f, 𝟙 A.2), (g, 0), (h, 0),
      ⟨hT, contractible_distinguished A.2⟩,
      ⟨(X', A.2), ⟨hX', hA.2⟩, ⟨Iso.prod eX (Iso.refl _)⟩⟩,
      ⟨(Y', 0), ⟨hY', isZero_zero D'⟩, ⟨Iso.prod eY (Iso.refl _)⟩⟩⟩

/-- On `D × D'`, the t-structures `t × t'` and `t × t'[1]` (different as soon as `t'` is not
shift-invariant) induce one non-degenerate t-structure on `{(X, 0) | X t-bounded}`. -/
theorem boundedFst_hasCommonInducedTStructure (t : TStructure D) (t' : TStructure D') :
    (boundedFst (D' := D') t).HasCommonInducedTStructure (prodTStructure t t')
      (prodTStructure t (shiftedTStructure t' 1)) where
  hasInduced := inferInstance
  le_iff n _ hX := and_congr Iff.rfl
    (iff_of_true (t'.isLE_of_isZero hX.2 n).le (t'.isLE_of_isZero hX.2 (n + 1)).le)
  ge_iff n _ hX := and_congr Iff.rfl
    (iff_of_true (t'.isGE_of_isZero hX.2 n).ge (t'.isGE_of_isZero hX.2 (n + 1)).ge)
  isNonDegenerate :=
    { isZero_of_forall_le := fun X hX ↦ by
        obtain ⟨⟨⟨a, _⟩, -⟩, h₂⟩ := X.property
        have : t.IsLE X.obj.1 (a - 1) := ⟨(hX (a - 1)).1⟩
        exact IsZero.of_full_of_faithful_of_isZero (boundedFst t).ι X
          ((prod_isZero_iff _).2 ⟨t.isZero X.obj.1 (a - 1) a, h₂⟩)
      isZero_of_forall_ge := fun X hX ↦ by
        obtain ⟨⟨-, ⟨b, _⟩⟩, h₂⟩ := X.property
        have : t.IsGE X.obj.1 (b + 1) := ⟨(hX (b + 1)).1⟩
        exact IsZero.of_full_of_faithful_of_isZero (boundedFst t).ι X
          ((prod_isZero_iff _).2 ⟨t.isZero X.obj.1 b (b + 1), h₂⟩) }

end Model

attribute [local instance] HasDerivedCategory.standard

open ZeroObject

/-- The canonical t-structure on `D(ℤ-Mod)`. -/
noncomputable abbrev tZ : TStructure (DerivedCategory (ModuleCat.{0} ℤ)) :=
  DerivedCategory.TStructure.t

/-- `Dtot = D^b(ℤ-Mod)` inside `D sec = D(ℤ-Mod)`, both t-structures the canonical one: the two
induce one non-degenerate t-structure on it, with core `Mtot` the heart `ℤ-Mod`.
See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke
eigensheaves*, 7.4.7 (case `sec+ = sec-`); the canonical t-structure is BBD 1.3.2. -/
theorem dZ_bounded_common :
    tZ.bounded.HasCommonInducedTStructure tZ tZ :=
  bounded_hasCommonInducedTStructure tZ

/-- Non-degeneracy of the model: `ℤ` placed in degree `0` is a bounded object of `D(ℤ-Mod)` (it
lies in the heart) and is not a zero object. -/
theorem bounded_derivedCategory_int_single_zero :
    tZ.bounded ((DerivedCategory.singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ)) ∧
      ¬ IsZero ((DerivedCategory.singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ)) := by
  refine ⟨⟨⟨0, inferInstance⟩, ⟨0, inferInstance⟩⟩, ?_⟩
  intro h
  have h' : IsZero (ModuleCat.of ℤ ℤ) := by
    rw [IsZero.iff_id_eq_zero]
    apply (DerivedCategory.singleFunctor (ModuleCat.{0} ℤ) 0).map_injective
    rw [_root_.CategoryTheory.Functor.map_id, _root_.CategoryTheory.Functor.map_zero]
    exact h.eq_of_src _ _
  have : (1 : ℤ) = 0 := by
    simpa using congrArg (fun φ => (φ : ModuleCat.of ℤ ℤ ⟶ _).hom (1 : ℤ))
      (h'.eq_of_src (𝟙 _) 0)
  exact one_ne_zero this

/-- The second t-structure of the model: the canonical one on the first factor, the canonical one
shifted by one on the second (`X ≤ n` iff `X ≤ n + 1`). -/
noncomputable abbrev tZMinus :
    TStructure (DerivedCategory (ModuleCat.{0} ℤ) × DerivedCategory (ModuleCat.{0} ℤ)) :=
  prodTStructure tZ (shiftedTStructure tZ 1)

/-- The first t-structure of the model: the canonical one on both factors. -/
noncomputable abbrev tZPlus :
    TStructure (DerivedCategory (ModuleCat.{0} ℤ) × DerivedCategory (ModuleCat.{0} ℤ)) :=
  prodTStructure tZ tZ

/-- `Dtot = {(X, 0) | X ∈ D^b(ℤ-Mod)}` inside `D sec = D(ℤ-Mod) × D(ℤ-Mod)`, with `t₊ = t × t`
and `t₋ = t × t[1]` (`t` canonical; `t₊ ≠ t₋`, see `dZ_prod_tStructures_ne`): the two induce one
non-degenerate t-structure on `Dtot`, whose heart is `ℤ-Mod × 0`.
See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke
eigensheaves*, 7.4.7 (a `D sec` carrying two different t-structures); the canonical
t-structure is BBD 1.3.2. -/
theorem dZ_prod_common :
    (boundedFst (D' := DerivedCategory (ModuleCat.{0} ℤ)) tZ).HasCommonInducedTStructure
      tZPlus tZMinus :=
  boundedFst_hasCommonInducedTStructure tZ tZ

/-- The two t-structures of the model differ: `(0, ℤ[0])` is `≤ -1` for `t₋` but not for `t₊`. -/
theorem dZ_prod_tStructures_ne : tZPlus ≠ tZMinus := by
  intro h
  let Z := (DerivedCategory.singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ)
  have hm : tZMinus.le (-1) ((0 : DerivedCategory (ModuleCat.{0} ℤ)), Z) :=
    ⟨(tZ.isLE_of_isZero (isZero_zero _) (-1)).le, (inferInstance : tZ.IsLE Z 0).le⟩
  rw [← h] at hm
  have : tZ.IsLE Z (-1) := ⟨hm.2⟩
  exact bounded_derivedCategory_int_single_zero.2 (tZ.isZero Z (-1) 0)

/-- `Dtot` of the model is not zero: it contains `(ℤ[0], 0)`, a non-zero object. -/
theorem dZ_prod_boundedFst_single :
    boundedFst tZ ((DerivedCategory.singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ),
        (0 : DerivedCategory (ModuleCat.{0} ℤ))) ∧
      ¬ IsZero ((DerivedCategory.singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ),
        (0 : DerivedCategory (ModuleCat.{0} ℤ))) :=
  ⟨⟨bounded_derivedCategory_int_single_zero.1, isZero_zero _⟩,
    fun h ↦ bounded_derivedCategory_int_single_zero.2 ((prod_isZero_iff _).1 h).1⟩

end RT.Witnesses.CategoryTheory.Triangulated.SpectralObject
