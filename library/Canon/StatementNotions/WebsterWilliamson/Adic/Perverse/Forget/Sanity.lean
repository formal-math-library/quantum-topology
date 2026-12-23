import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.ForgetGroup
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Isomorphism.OpenExtension
import Canon.Lemmas.WebsterWilliamson.Approximation.SpaceSquare
import Canon.StatementNotions.WebsterWilliamson.Adic.RationalComplex.Sanity

/-!
# Tests of the forgetful functor

* The inverse images of an underlying complex under the action of the group and under the projection
  are isomorphic, as they are for equivariant complexes.
* The functor commutes with the inverse images under smooth equivariant maps.
* The constant sheaves on the quotient have the constant sheaves on the variety as underlying
  complexes.
* A complex is zero if and only if the underlying complex is.
* If the group is trivial, then the functor is full and faithful.
* On the classifying stack of the multiplicative group, the functor takes a map that is not zero to
  zero: it forgets equivariant cohomology classes.
-/

namespace WebsterWilliamson.Adic.forgetGroup.Sanity

open CategoryTheory DerivedCategory Idempotents Limits QuotientStack LisseEtale
open FurtherNotions.WebsterWilliamson StatementNotions.WebsterWilliamson
open Weil (sheafInverseImage)
open scoped TensorProduct

noncomputable section

section Action

variable {k : Type} [Field k] (S : QuotientStack k)

/-- The product of the group and the variety, without an action. -/
def actionSpace : QuotientStack k :=
  .mk ((Functor.const _).obj (.of PUnit))
    { obj A := S.Group A × S.Points A
      map f := ↾fun x ↦ (mapGroup f.hom x.1, mapPoint f.hom x.2)
      map_id A := by
        ext x
        · exact mapGroup_id x.1
        · exact mapPoint_id x.2
      map_comp f g := by
        ext x
        · exact mapGroup_comp g.hom f.hom x.1
        · exact mapPoint_comp g.hom f.hom x.2 }
    (fun _ ↦ { smul _ x := x, one_smul _ := rfl, mul_smul _ _ _ := rfl }) fun _ _ _ ↦ rfl

/-- The projection to the variety. -/
def projection : Map (actionSpace S) S.spaceStack where
  onGroup _ _ _ := 1
  onPoints x := x.2
  onGroup_mapGroup _ _ := rfl
  onPoints_mapPoint _ _ := rfl
  onPoints_smul _ _ := rfl

/-- The action of the group on the variety. -/
def action : Map (actionSpace S) S.spaceStack where
  onGroup _ _ _ := 1
  onPoints x := x.1 • x.2
  onGroup_mapGroup _ _ := rfl
  onPoints_mapPoint f x := (mapPoint_smul f x.1 x.2).symm
  onPoints_smul _ _ := rfl

section

variable {S} {F : Type} [Field F] [Algebra k F] [Algebra.IsSeparable k F] {A : CommAlgCat.{0} k}
  {f : F →ₐ[k] A} (hf : f.toRingHom.FiniteType) {x y : S.Points A} (hx : IsSmooth x)
  (hy : IsSmooth y) (g : S.Group A) (e : g • x = y)

/-- An element of the group that takes one point to another gives an isomorphism of schemes over the
quotient stack. -/
def isoOfSMul : @Iso (LisseEtale S F) _ ⟨⟨A, f, x⟩, hf, hx⟩ ⟨⟨A, f, y⟩, hf, hy⟩ where
  hom := .mk (AlgHom.id k A) (AlgHom.id_comp f) g (e.trans (mapPoint_id y).symm)
  inv := .mk (AlgHom.id k A) (AlgHom.id_comp f) g⁻¹
    ((inv_smul_eq_iff.2 e.symm).trans (mapPoint_id x).symm)
  hom_inv_id := Hom.ext rfl <| by
    change mapGroup (AlgHom.id k A) g⁻¹ * g = 1
    rw [mapGroup_id, inv_mul_cancel]
  inv_hom_id := Hom.ext rfl <| by
    change mapGroup (AlgHom.id k A) g * g⁻¹ = 1
    rw [mapGroup_id, mul_inv_cancel]

end

variable [S.IsAlgebraic]

theorem isSmooth_projection : (projection S).IsSmooth := by
  intro A _ _ x hx B _ _ I hI y f g h
  obtain ⟨t, ht⟩ := Supplements.WebsterWilliamson.surjective_mapGroup (S := S) hI (mapGroup f x.1)
  obtain ⟨f', g', h₁, h₂, h₃⟩ := hx B I hI (t, y) f g (Prod.ext ht.symm h)
  exact ⟨f', g', h₁, h₂, congrArg Prod.snd h₃⟩

theorem isSmooth_action : (action S).IsSmooth := by
  intro A _ _ x hx B _ _ I hI (y : S.Points B) f g h
  obtain ⟨t, ht⟩ := Supplements.WebsterWilliamson.surjective_mapGroup (S := S) hI (mapGroup f x.1)
  have h' : mapPoint (S := S) f (x.1 • x.2) = mapPoint (Ideal.Quotient.mkₐ k I) y := h
  obtain ⟨f', g', h₁, h₂, h₃⟩ := hx B I hI (t, t⁻¹ • y) f g (Prod.ext ht.symm (by
    change mapPoint f x.2 = mapPoint (Ideal.Quotient.mkₐ k I) (t⁻¹ • y)
    rw [mapPoint_smul, ← h', map_inv, ht, mapPoint_smul, inv_smul_smul]))
  refine ⟨f', g', h₁, h₂, ?_⟩
  have h₄ : mapGroup f' x.1 = t := congrArg Prod.fst h₃
  have h₅ : mapPoint f' x.2 = t⁻¹ • y := congrArg Prod.snd h₃
  change mapPoint (S := S) f' (x.1 • x.2) = y
  rw [mapPoint_smul, h₄, h₅, smul_inv_smul]

variable (F : Type) [Field F] [Algebra k F] [Algebra.IsSeparable k F]

/-- The projection and the action have isomorphic composites with the map to the quotient. -/
def actionIso : lisseMap F (isSmooth_projection S) ⋙ lisseMap F S.isSmooth_fromSpace ≅
    lisseMap F (isSmooth_action S) ⋙ lisseMap F S.isSmooth_fromSpace :=
  NatIso.ofComponents (fun p ↦ isoOfSMul p.finiteType
      (S.isSmooth_fromSpace (isSmooth_projection S p.isSmooth))
      (S.isSmooth_fromSpace (isSmooth_action S p.isSmooth)) p.point.1 rfl) fun {p q} f ↦
    Hom.ext rfl <| by
      have h : p.point.1 = mapGroup f.algHom q.point.1 := congrArg Prod.fst f.translation_smul
      change mapGroup f.algHom (q.point.1 : S.Group q.ring) * 1 =
        mapGroup (AlgHom.id k p.ring) (1 : S.Group p.ring) * p.point.1
      rw [h, map_one, mul_one, one_mul]

/-- The inverse images of a sheaf on the quotient under the action and under the projection are
isomorphic. -/
def sheafActionIso (R : Type) [CommRing R] :
    sheafInverseImage F S.isSmooth_fromSpace R ⋙ sheafInverseImage F (isSmooth_action S) R ≅
      sheafInverseImage F S.isSmooth_fromSpace R ⋙ sheafInverseImage F (isSmooth_projection S) R :=
  NatIso.ofComponents (fun K ↦ (fullyFaithfulSheafToPresheaf _ _).preimageIso
    (Functor.isoWhiskerRight (NatIso.op (actionIso S F)) K.obj)) fun g ↦
      (fullyFaithfulSheafToPresheaf _ _).map_injective (by
        ext p : 2
        exact (g.hom.naturality _).symm)

/-- The same for Weil systems. -/
def systemActionIso [Fintype k] [Algebra.IsAlgebraic k F] (R : Type) [CommRing R] :
    Weil.inverseImage F S.isSmooth_fromSpace R ⋙ Weil.inverseImage F (isSmooth_action S) R ≅
      Weil.inverseImage F S.isSmooth_fromSpace R ⋙ Weil.inverseImage F (isSmooth_projection S) R :=
  mapSystemSquare (sheafActionIso S F R) fun K ↦
    ObjectProperty.hom_ext _ (NatTrans.ext (funext fun p ↦ by
      obtain ⟨⟨⟨A, f, x⟩, hf, hx⟩⟩ := p
      exact ((congrArg (_ ≫ ·) (Category.comp_id _)).trans (Category.comp_id _)).trans
        ((Category.id_comp _).trans (Category.id_comp _)).symm))

end Action

section Maps

variable {k : Type} [Field k] {S T : QuotientStack k}

variable {φ : Map S T} (hφ : φ.IsSmooth)

include hφ in
/-- Let an equivariant map of varieties with an action of the same group give a smooth map of the
quotients. Then it is smooth itself. -/
theorem isSmooth_onSpace [S.IsAlgebraic]
    (h : ∀ (A : Type) [CommRing A] [Algebra k A], Function.Bijective (φ.onGroup A)) :
    φ.onSpace.IsSmooth := by
  intro A _ _ x hx B _ _ I hI (y : T.Points B) f _ h₁
  let q := Ideal.Quotient.mkₐ k I
  have h₂ : mapPoint f (φ.onPoints (S.fromSpace.onPoints x)) = mapPoint q y := h₁
  obtain ⟨f', t, hf', ht, h₃⟩ := hφ (S.isSmooth_fromSpace hx) B I hI y f 1
    ((one_smul _ _).trans h₂)
  obtain ⟨g, rfl⟩ := (h B).2 t
  have hg : mapGroup q g = 1 := (h _).1 (by rw [φ.onGroup_mapGroup, ht, map_one])
  let z : S.Points B := g • mapPoint f' (S.fromSpace.onPoints x)
  have hz : mapPoint f (S.fromSpace.onPoints x) = mapPoint q z := by
    rw [mapPoint_smul, hg, one_smul, ← mapPoint_comp, hf']
  obtain ⟨f'', _, hf'', -, h₄⟩ := hx B I hI z f 1 hz
  replace h₄ : mapPoint f'' (S.fromSpace.onPoints x) = z := h₄
  refine ⟨f'', 1, hf'', rfl, ?_⟩
  change mapPoint f'' (φ.onPoints (S.fromSpace.onPoints x)) = y
  rw [← φ.onPoints_mapPoint, h₄, φ.onPoints_smul, φ.onPoints_mapPoint, h₃]

/-- **The forgetful functors commute with the inverse images** under smooth equivariant maps. The
groups may be different: the restriction to another group has the same underlying complexes. -/
theorem nonempty_inverseImage_iso [Fintype k] [S.IsAlgebraic] [T.IsAlgebraic]
    (hφ' : φ.onSpace.IsSmooth) (F : Type) [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ}
    [Fact ℓ.Prime] [NeZero (ℓ : k)] (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ]))
    [FiniteDimensional ℚ_[ℓ] E] :
    Nonempty (latticeInverseImage F hφ E ⋙ forgetGroup S F E ≅
      forgetGroup T F E ⋙ latticeInverseImage F hφ' E) :=
  ⟨forgetGroupSquare hφ hφ' F E⟩

end Maps

section Complexes

variable {k : Type} [Field k] [Fintype k]

section

variable (S : QuotientStack k) [S.IsAlgebraic] (F : Type) [Field F] [Algebra k F] [IsAlgClosure k F]
  {ℓ : ℕ} [Fact ℓ.Prime] (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ]))

/-- The same for `ℓ`-adic systems. -/
def adicActionIso :
    adicInverseImage F S.isSmooth_fromSpace E ⋙ adicInverseImage F (isSmooth_action S) E ≅
      adicInverseImage F S.isSmooth_fromSpace E ⋙ adicInverseImage F (isSmooth_projection S) E :=
  NatIso.ofComponents (fun K ↦
      ObjectProperty.isoMk _ ((systemActionIso S F (IntegerRing E)).app K.obj)) fun f ↦
    ObjectProperty.hom_ext _ ((systemActionIso S F (IntegerRing E)).hom.naturality f.hom)

variable [NeZero (ℓ : k)] [FiniteDimensional ℚ_[ℓ] E]

/-- The inverse images of the underlying complex under the action and under the projection are
isomorphic. -/
theorem nonempty_action_iso :
    Nonempty (forgetGroup S F E ⋙ (constructibleComplex S.spaceStack F E).ι ⋙
        (adicInverseImage F (isSmooth_action S) E).mapDerivedPlus ≅
      forgetGroup S F E ⋙ (constructibleComplex S.spaceStack F E).ι ⋙
        (adicInverseImage F (isSmooth_projection S) E).mapDerivedPlus) :=
  ⟨Functor.isoWhiskerLeft (constructibleComplex S F E).ι (derivedSquare (adicActionIso S F E))⟩

end

variable {S T : QuotientStack k} [S.IsAlgebraic] [T.IsAlgebraic] {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

instance : (forgetGroup S F E).Additive :=
  inferInstanceAs (latticeInverseImage F _ E).Additive

/-- The inverse image of a constant sheaf of rank one. -/
def rankOneIso {φ : Map S T} (hφ : φ.IsSmooth) (u : (IntegerRing E)ˣ) :
    (latticeInverseImage F hφ E).obj ⟨_, constructibleComplex_rankOneSystem T F u⟩ ≅
      ⟨_, constructibleComplex_rankOneSystem S F u⟩ :=
  ObjectProperty.isoMk _ ((singlePlusIso (adicInverseImage F hφ E)).app _ ≪≫
    (Plus.singleFunctor _ 0).mapIso (ObjectProperty.isoMk _ (inverseImageConstantIso F hφ _)))

/-- The constant sheaves on the quotient have the constant sheaves on the variety as underlying
complexes, with the same action of the Frobenius automorphism. -/
theorem nonempty_rankOne_iso (u : (IntegerRing E)ˣ) :
    Nonempty ((forgetGroup S F E).obj ⟨_, constructibleComplex_rankOneSystem S F u⟩ ≅
      ⟨_, constructibleComplex_rankOneSystem S.spaceStack F u⟩) :=
  ⟨rankOneIso S.isSmooth_fromSpace u⟩

/-- A complex is zero if and only if the underlying complex is. -/
theorem isZero_iff {L : (constructibleComplex S F E).FullSubcategory} :
    IsZero ((forgetGroup S F E).obj L) ↔ IsZero L :=
  isZero_forgetGroup_iff

/-- If the group is trivial, then the functor is full and faithful. -/
theorem full_and_faithful (h : ∀ (A : Type) [CommRing A] [Algebra k A], Subsingleton (S.Group A)) :
    (forgetGroup S F E).Full ∧ (forgetGroup S F E).Faithful := by
  have : Fact S.fromSpace.IsEquivalence := ⟨IsIsomorphism.isEquivalence fun A _ _ ↦
    ⟨⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun g ↦ ⟨1, (h A).elim _ _⟩⟩, Function.bijective_id⟩⟩
  let G := (adicInverseImage F S.isSmooth_fromSpace E).mapDerivedPlus
  exact ⟨⟨fun f ↦ ⟨ObjectProperty.homMk (G.preimage f.hom),
      ObjectProperty.hom_ext _ (G.map_preimage f.hom)⟩⟩,
    ⟨fun h ↦ ObjectProperty.hom_ext _ (G.map_injective congr(($h).hom))⟩⟩

end Complexes

section Classes

section

variable {ℓ : ℕ} [Fact ℓ.Prime] {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}
  [FiniteDimensional ℚ_[ℓ] E] {C D : Type*} [Category* C] [Preadditive C] [Linear (IntegerRing E) C]
  [Category* D] [Preadditive D] [Linear (IntegerRing E) D]

variable (E C) in
/-- The objects of `C`, with the maps over the algebraic closure. -/
abbrev ofObject : C ⥤ Karoubi (ScalarExtension (IntegerRing E) (AlgebraicClosure ℚ_[ℓ]) C) :=
  ScalarExtension.of _ _ _ ⋙ toKaroubi _

/-- Let there be maps between two objects that are not zero over the algebraic closure, but none
between their images under a functor. Then the functor takes a map that is not zero to zero. -/
theorem exists_map_eq_zero_of_subsingleton {T : C ⥤ D} [T.Additive] {X Y : C}
    (h : Nontrivial ((ofObject E C).obj X ⟶ (ofObject E C).obj Y))
    (h' : Subsingleton ((ofObject E D).obj (T.obj X) ⟶ (ofObject E D).obj (T.obj Y))) :
    ∃ f : X ⟶ Y, f ≠ 0 ∧ T.map f = 0 := by
  obtain ⟨f, hf⟩ : ∃ f : X ⟶ Y,
      (ScalarExtension.of (IntegerRing E) (AlgebraicClosure ℚ_[ℓ]) C).map f ≠ 0 := by
    by_contra! h₁
    have key (x : AlgebraicClosure ℚ_[ℓ] ⊗[IntegerRing E] (X ⟶ Y)) : x = 0 := by
      induction x with
      | zero => rfl
      | add x y hx hy => rw [hx, hy, add_zero]
      | tmul a f =>
        rw [← mul_one a, ← smul_eq_mul, ← TensorProduct.smul_tmul']
        exact (congrArg (a • ·) (h₁ f)).trans (smul_zero a)
    exact not_subsingleton_iff_nontrivial.2 h
      (subsingleton_of_forall_eq 0 fun g ↦ Karoubi.hom_ext _ _ (key g.f))
  obtain ⟨m, hm⟩ := ScalarExtension.of_map_eq_zero_iff_exists_pow.1
    ((toKaroubi _).map_eq_zero_iff.1 (h'.elim ((ofObject E D).map (T.map f)) 0))
  exact ⟨ℓ ^ m • f, fun h ↦ hf (ScalarExtension.of_map_eq_zero_iff_exists_pow.2 ⟨m, h⟩),
    T.map_nsmul.trans hm⟩

end

variable (k : Type) [Field k]

/-- The map from the point to the variety of the classifying stack, which is a point. -/
def toPoint : Map (basePoint k) (multiplicativeStack k).spaceStack where
  onGroup _ _ _ := 1
  onPoints _ := ⟨fun i ↦ i.elim, fun _ h ↦ h.elim⟩
  onGroup_mapGroup _ _ := rfl
  onPoints_mapPoint _ _ := Subtype.ext (funext fun i ↦ i.elim)
  onPoints_smul _ _ := rfl

instance : Fact (toPoint k).IsEquivalence :=
  ⟨IsIsomorphism.isEquivalence fun _ _ _ ↦ ⟨⟨fun _ _ _ ↦ rfl, fun _ ↦ ⟨1, rfl⟩⟩,
    ⟨fun _ _ _ ↦ rfl, fun _ ↦ ⟨PUnit.unit, Subtype.ext (funext fun i ↦ i.elim)⟩⟩⟩⟩

theorem isSmooth_toPoint : (toPoint k).IsSmooth :=
  Map.IsEquivalence.isSmooth Fact.out

variable {k} [Fintype k] {F : Type} [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ}
  [Fact ℓ.Prime] [NeZero (ℓ : k)] {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}
  [FiniteDimensional ℚ_[ℓ] E] {q : (IntegerRing E)ˣ}

variable (k F) in
/-- The constant sheaf of rank one on the classifying stack where the Frobenius automorphism acts by
the unit `u`. -/
abbrev lattice (u : (IntegerRing E)ˣ) :
    (constructibleComplex (multiplicativeStack k) F E).FullSubcategory :=
  ⟨_, constructibleComplex_rankOneSystem _ F u⟩

/-- The classifying stack has a cohomology class of degree two. -/
theorem nontrivial_hom (hq : (q : IntegerRing E) = Nat.card k) :
    Nontrivial ((ofLattice _ F E).obj (lattice k F q) ⟶
      (ofLattice _ F E).obj ((lattice k F 1)⟦(2 : ℤ)⟧)) := by
  have h : Nontrivial (rankOneSheaf (multiplicativeStack k) F q ⟶
      (rankOneSheaf _ F 1)⟦(2 : ℤ)⟧) := by
    rw [← rank_pos_iff_nontrivial (R := AlgebraicClosure ℚ_[ℓ]),
      RationalComplex.Sanity.rank_maps_multiplicativeStack,
      if_pos ⟨1, (pow_one _).trans hq.symm, .inl rfl⟩]
    exact one_pos
  exact @Equiv.nontrivial _ _ ((Iso.refl (rankOneSheaf _ F q)).homCongr
    (((ofLattice _ F E).commShiftIso (2 : ℤ)).app (lattice k F 1))) h

/-- The point has no such class. -/
theorem subsingleton_hom (hq : q ≠ 1) :
    Subsingleton ((ofLattice _ F E).obj ((forgetGroup _ F E ⋙
        latticeInverseImage F (isSmooth_toPoint k) E).obj (lattice k F q)) ⟶
      (ofLattice _ F E).obj ((forgetGroup _ F E ⋙
        latticeInverseImage F (isSmooth_toPoint k) E).obj ((lattice k F 1)⟦(2 : ℤ)⟧))) := by
  let T := latticeInverseImage F (multiplicativeStack k).isSmooth_fromSpace E ⋙
    latticeInverseImage F (isSmooth_toPoint k) E
  let e (u : (IntegerRing E)ˣ) :
      T.obj (lattice k F u) ≅ ⟨_, constructibleComplex_rankOneSystem _ F u⟩ :=
    (latticeInverseImage F _ E).mapIso (rankOneIso (multiplicativeStack k).isSmooth_fromSpace u) ≪≫
      rankOneIso _ u
  have h : Subsingleton (rankOneSheaf (basePoint k) F q ⟶ (rankOneSheaf _ F 1)⟦(2 : ℤ)⟧) :=
    rank_zero_iff.1 ((RationalComplex.Sanity.rank_maps_basePoint q 1 2).trans
      (if_neg fun h ↦ hq h.1))
  exact @Equiv.subsingleton _ _ (((ofLattice _ F E).mapIso (e q)).homCongr
    (((T ⋙ ofLattice _ F E).commShiftIso (2 : ℤ)).app (lattice k F 1) ≪≫
      (shiftFunctor _ (2 : ℤ)).mapIso ((ofLattice _ F E).mapIso (e 1)))) h

variable (k F E) in
/-- Equivariant cohomology classes are forgotten: on the classifying stack of the multiplicative
group, the functor takes a map of degree two between constant sheaves to zero. -/
theorem exists_map_eq_zero :
    ∃ (u : (IntegerRing E)ˣ) (f : lattice k F u ⟶ (lattice k F 1)⟦(2 : ℤ)⟧),
      f ≠ 0 ∧ (forgetGroup _ F E).map f = 0 := by
  obtain ⟨q, hq⟩ : ∃ q : (IntegerRing E)ˣ, (q : IntegerRing E) = Nat.card k :=
    ⟨Units.map (algebraMap ℤ_[ℓ] (IntegerRing E)).toMonoidHom (isUnit_natCard k ℓ).unit, by simp⟩
  have hq' : q ≠ 1 := fun h ↦ (Finite.one_lt_card (α := k)).ne' (Nat.cast_injective
    (R := IntegerRing E) (by rw [← hq, h, Units.val_one, Nat.cast_one]))
  obtain ⟨f, h₁, h₂⟩ := exists_map_eq_zero_of_subsingleton (E := E)
    (nontrivial_hom (F := F) hq) (subsingleton_hom hq')
  let G := (adicInverseImage F (isSmooth_toPoint k) E).mapDerivedPlus
  exact ⟨q, f, h₁, ObjectProperty.hom_ext _
    (G.map_injective (congr(($h₂).hom).trans (G.map_zero _ _).symm))⟩

end Classes

end

end WebsterWilliamson.Adic.forgetGroup.Sanity
