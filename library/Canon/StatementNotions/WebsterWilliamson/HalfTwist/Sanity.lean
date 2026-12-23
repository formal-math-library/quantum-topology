import Canon.Lemmas.StatementNotions.WebsterWilliamson.BaseChange.Isomorphisms
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.BaseTwists
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.RankOneTwist
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.RationalComplex
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.TwistShift
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.TwistWeights
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.Weights
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.WeightBounds
import Canon.StatementNotions.WebsterWilliamson.ConstantSheaf.Sanity
import Canon.StatementNotions.WebsterWilliamson.HalfTwist

/-!
# Tests of the half Tate twists

* The geometric Frobenius automorphism acts on the sections of `K(d/2)` as on those of `K`, with the
  additional factor `r ^ (-d)`.
* Half twists add up, and two of them are a Tate twist: the roots of unity are a subsheaf of the
  twist `K(1)` of a constant sheaf that contains the roots of unity of the field.
* The weights of `K(d/2)` are those of `K` minus `d`. So a mixed perverse complex on the stack of a
  closed braid that is not zero is not isomorphic to its half twists.
* Over every finite field there is a half Tate sheaf, and it is not the constant sheaf.
* The functor `⟨d⟩` takes a sheaf to a half twist of it in degree `-d`. It keeps the weights, unlike
  the shift and the half twist.
* The complexes on the charts of all levels are equivalent to those on the lisse-étale site. The
  equivalence keeps the functors `⟨d⟩`.
-/

namespace WebsterWilliamson.Weil.halfTwist.Sanity

open CategoryTheory Limits DerivedCategory QuotientStack StatementNotions.WebsterWilliamson
  WeilSystem.Sanity Weil.Sanity

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} [S.IsAlgebraic] {F : Type} [Field F]
  [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]
  (r : SquareRoot E k) (d e : ℤ)

section Sheaf

variable (V : WeilSystem S F (IntegerRing E)) (hV : IsConstructible ℓ V.obj.a)

/-- The complex of a constructible Weil sheaf in degree zero. -/
noncomputable abbrev ofSheaf : RationalComplex S F E :=
  (ofLattice S F E).obj ⟨(Plus.singleFunctor _ 0).obj V,
    ObjectProperty.le_triangEnvelope _ _ (ObjectProperty.prop_map_obj _ _ hV)⟩

private lemma nonempty_ofSheaf_iso : Nonempty ((halfTwist S F r d).obj (ofSheaf V hV) ≅
    ofSheaf ((unitTwist S F (r.1 ^ (-d))).obj V) hV) :=
  ⟨(complexTwistIso S F (r.1 ^ (-d))).app _ ≪≫
    (ofLattice S F E).mapIso (ObjectProperty.isoMk _ ((singlePlusIso _).app V))⟩

/-- A half twist of a sheaf is a sheaf with the same sections, on which the geometric Frobenius
automorphism acts with the additional factor `r ^ (-d)`. -/
theorem exists_equiv_conjMap :
    ∃ (W : WeilSystem S F (IntegerRing E)) (hW : IsConstructible ℓ W.obj.a)
      (i : ∀ m p, sections W m p ≃ₗ[IntegerRing E] sections V m p),
      Nonempty ((halfTwist S F r d).obj (ofSheaf V hV) ≅ ofSheaf W hW) ∧
      (∀ m p q (f : p ⟶ q) s, i m p ((W.obj.a.obj m).obj.map f.op s) =
        (V.obj.a.obj m).obj.map f.op (i m q s)) ∧
      ∀ m p s, i m p (conjMap W m p s) = r.1 ^ (-d) • conjMap V m p (i m _ s) :=
  ⟨(unitTwist S F (r.1 ^ (-d))).obj V, hV, fun _ _ ↦ .refl _ _, nonempty_ofSheaf_iso r d V hV,
    fun _ _ _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- The sections of `W` of level `m` contain the roots of unity, with their Frobenius
automorphism. -/
def ContainsRoots (W : WeilSystem S F (IntegerRing E)) (m : ℕᵒᵖ) (n : ℕ) : Prop :=
  ∃ j : ∀ p, roots n p →+ sections W m p, (∀ p, Function.Injective (j p)) ∧
    (∀ p q (f : p ⟶ q) u, (W.obj.a.obj m).obj.map f.op (j q u) = j p (rootMap n f u)) ∧
    ∀ p u, conjMap W m p (j ((LisseEtale.conj (frobenius k F).symm).obj p) u) = j p u

/-- Two half twists are a Tate twist: the roots of unity are a subsheaf of the twist `K(1)` of a
constant sheaf `K` that contains the roots of unity of the field. -/
theorem exists_containsRoots {n : ℕ} [NeZero n] (hF : (primitiveRoots n F).Nonempty)
    {M : ℕᵒᵖ ⥤ ModuleCat.{0} (IntegerRing E)}
    (hM : IsConstructible ℓ (constantSystem S F (1 : Aut M)).obj.a) {m : ℕᵒᵖ}
    {i : Additive (rootsOfUnity n F) →+ M.obj m} (hi : Function.Injective i) :
    ∃ (W : WeilSystem S F (IntegerRing E)) (hW : IsConstructible ℓ W.obj.a),
      Nonempty ((halfTwist S F r 2).obj (ofSheaf _ hM) ≅ ofSheaf W hW) ∧ ContainsRoots W m n := by
  have h (x : M.obj m) : r.1 ^ (-2 : ℤ) • Fintype.card k • x = x := by
    have hr : (r.1 ^ 2 : (IntegerRing E)ˣ) • x = Nat.card k • x :=
      (congrArg (· • x) r.2).trans (Nat.cast_smul_eq_nsmul _ _ x)
    rw [← Nat.card_eq_fintype_card, ← hr, zpow_neg, inv_smul_eq_iff]
    rfl
  refine ⟨(unitTwist S F (r.1 ^ (-2 : ℤ))).obj (constantSystem S F (1 : Aut M)), hM,
    nonempty_ofSheaf_iso r 2 _ hM, rootSection 1 hF i, injective_rootSection 1 hF hi,
    fun p q f u ↦ map_rootSection 1 hF i f u, fun p u ↦ LocallyConstant.ext fun P ↦ ?_⟩
  exact (congrArg (fun ξ ↦ r.1 ^ (-2 : ℤ) • i ξ) (rootValues_conj hF p u P)).trans
    ((congrArg (r.1 ^ (-2 : ℤ) • ·) (map_nsmul i _ _)).trans (h _))

end Sheaf

variable (S F) in
/-- The half twist for `d = 0` is the identity. -/
theorem nonempty_zero_iso : Nonempty (halfTwist S F r 0 ≅ 𝟭 (RationalComplex S F E)) := by
  let i : unitTwist S F (r.1 ^ (-0 : ℤ)) ≅ 𝟭 (WeilSystem S F (IntegerRing E)) :=
    eqToIso (by rw [neg_zero, zpow_zero]) ≪≫ unitTwistOne S F
  let j : latticeTwist S F (r.1 ^ (-0 : ℤ)) ≅ 𝟭 _ :=
    ((latticeComplex S F E).fullyFaithfulι.whiskeringRight _).preimageIso
      (Functor.isoWhiskerLeft (latticeComplex S F E).ι
        (NatIso.mapDerivedPlus i ≪≫ Functor.mapDerivedPlusId _))
  let H : RationalComplex S F E ⥤ RationalComplex S F E := complexTwist S F (r.1 ^ (-0 : ℤ))
  exact ⟨ScalarExtension.natIsoOfIsEquivalence (constructibleOfLattice S F E) (G := H) (H := 𝟭 _)
    (complexTwistIso S F _ ≪≫ Functor.isoWhiskerRight j (ofLattice S F E) ≪≫
      Functor.leftUnitor _ ≪≫ (Functor.rightUnitor _).symm)⟩

variable (S F) in
/-- Half twists add up. -/
theorem nonempty_comp_iso :
    Nonempty (halfTwist S F r d ⋙ halfTwist S F r e ≅ halfTwist S F r (d + e)) := by
  let U (d : ℤ) : WeilSystem S F (IntegerRing E) ⥤ WeilSystem S F (IntegerRing E) :=
    unitTwist S F (r.1 ^ (-d))
  let T (d : ℤ) :
      (latticeComplex S F E).FullSubcategory ⥤ (latticeComplex S F E).FullSubcategory :=
    latticeTwist S F (r.1 ^ (-d))
  let i : U d ⋙ U e ≅ U (d + e) := unitTwistComp S F (by rw [← zpow_add, neg_add_rev])
  let j : T d ⋙ T e ≅ T (d + e) :=
    ((latticeComplex S F E).fullyFaithfulι.whiskeringRight _).preimageIso
      (Functor.isoWhiskerLeft (latticeComplex S F E).ι
        (((U d).mapDerivedPlusComp (U e)).symm ≪≫ NatIso.mapDerivedPlus i))
  let H (d : ℤ) : RationalComplex S F E ⥤ RationalComplex S F E := complexTwist S F (r.1 ^ (-d))
  let o (d : ℤ) : ofLattice S F E ⋙ H d ≅ T d ⋙ ofLattice S F E := complexTwistIso S F _
  exact ⟨ScalarExtension.natIsoOfIsEquivalence (constructibleOfLattice S F E) (G := H d ⋙ H e)
    (H := H (d + e)) (Functor.isoWhiskerRight (o d) (H e) ≪≫ Functor.isoWhiskerLeft (T d) (o e) ≪≫
      Functor.isoWhiskerRight j (ofLattice S F E) ≪≫ (o (d + e)).symm)⟩

/-- A half twist lowers the weights of a complex. -/
theorem hasWeight_halfTwist [Fact S.HasSmoothSpace] {K : RationalComplex S F E} {v : ℤ} :
    (HasWeightLE v K → HasWeightLE (v - d) ((halfTwist S F r d).obj K)) ∧
      (HasWeightGE v K → HasWeightGE (v - d) ((halfTwist S F r d).obj K)) :=
  ⟨fun h ↦ h.halfTwist d r, fun h ↦ h.halfTwist d r⟩

/-- The functor `⟨d⟩` keeps the weights of a complex. -/
theorem hasWeight_twistShift [Fact S.HasSmoothSpace] {K : RationalComplex S F E} {v : ℤ} :
    (HasWeightLE v K → HasWeightLE v ((twistShift S F r d).obj K)) ∧
      (HasWeightGE v K → HasWeightGE v ((twistShift S F r d).obj K)) :=
  ⟨fun h ↦ h.twistShift d r, fun h ↦ h.twistShift d r⟩

section Braid

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {K : RationalComplex (braidStack w k) F E}
  (hK : ¬ IsZero K) (hK' : IsPerverse (K⟦e⟧)) {u v : ℤ}

include hK hK'

/-- Let `K` be a complex on the stack of a closed braid that is perverse up to a shift, pure of
weight `v` and not zero. Then `K(d/2)` is pure of the weight `v - d` only, `K[d]` of the weight
`v + d` only, and `K⟨d⟩` of the weight `v` only. -/
theorem isPure_iff (h : IsPure v K) :
    (IsPure u ((halfTwist _ F r d).obj K) ↔ u = v - d) ∧ (IsPure u (K⟦d⟧) ↔ u = v + d) ∧
      (IsPure u ((twistShift _ F r d).obj K) ↔ u = v) := by
  have key {a : ℤ} (ha : IsPure a K) : a = v :=
    (le_of_hasWeight hK hK' ha.2 h.1).antisymm (le_of_hasWeight hK hK' h.2 ha.1)
  have h₁ {a : ℤ} {L : RationalComplex (braidStack w k) F E} (hL : IsPure a (L⟦d⟧)) :
      IsPure (a + -d) L :=
    ⟨(HasWeightLE _).prop_of_iso (shiftShiftNeg L d) (hL.1.shift (-d)),
      (HasWeightGE _).prop_of_iso (shiftShiftNeg L d) (hL.2.shift (-d))⟩
  have h₂ {a : ℤ} (ha : IsPure a ((halfTwist _ F r d).obj K)) : a - -d = v := by
    obtain ⟨i⟩ := nonempty_comp_iso (braidStack w k) F r d (-d)
    obtain ⟨j⟩ := nonempty_zero_iso (braidStack w k) F r
    rw [add_neg_cancel] at i
    exact key ⟨(HasWeightLE _).prop_of_iso ((i ≪≫ j).app K) (ha.1.halfTwist (-d) r),
      (HasWeightGE _).prop_of_iso ((i ≪≫ j).app K) (ha.2.halfTwist (-d) r)⟩
  refine ⟨⟨fun hu ↦ ?_, ?_⟩, ⟨fun hu ↦ ?_, ?_⟩, ⟨fun hu ↦ ?_, ?_⟩⟩
  · have := h₂ hu
    lia
  · rintro rfl
    exact ⟨h.1.halfTwist d r, h.2.halfTwist d r⟩
  · have := key (h₁ hu)
    lia
  · rintro rfl
    exact ⟨h.1.shift d, h.2.shift d⟩
  · have := h₂ (h₁ hu)
    lia
  · rintro rfl
    exact ⟨h.1.twistShift d r, h.2.twistShift d r⟩

/-- A mixed complex on the stack of a closed braid that is perverse up to a shift and not zero is
not isomorphic to any of its half twists. -/
theorem isEmpty_halfTwist_iso (hu : HasWeightGE u K) (hv : HasWeightLE v K) (hd : d ≠ 0) :
    IsEmpty ((halfTwist _ F r d).obj K ≅ K) := by
  refine ⟨fun i ↦ ?_⟩
  have h (m : ℕ) : HasWeightGE (u - m * d) K ∧ HasWeightLE (v - m * d) K := by
    induction m with
    | zero => simpa using ⟨hu, hv⟩
    | succ m h =>
      rw [Nat.cast_add_one, add_one_mul, ← sub_sub, ← sub_sub]
      exact ⟨(HasWeightGE _).prop_of_iso i (h.1.halfTwist d r),
        (HasWeightLE _).prop_of_iso i (h.2.halfTwist d r)⟩
  have h₁ := le_of_hasWeight hK hK' hu (h ((v - u).natAbs + 1)).2
  have h₂ := le_of_hasWeight hK hK' (h ((v - u).natAbs + 1)).1 hv
  have h₃ := le_abs_self (v - u)
  push_cast at h₁ h₂
  obtain hd | hd := hd.lt_or_gt <;> nlinarith [abs_nonneg (v - u)]

end Braid

/-- The functor `⟨d⟩` on the constant sheaf of rank one on the space of a closed braid. The
Frobenius automorphism acts with an additional factor, and the sheaf moves to the degree `-d`. -/
theorem nonempty_twistShift_iso_iff {n : ℕ} {w : List (Fin (n - 1) × Bool)}
    {u v : (IntegerRing E)ˣ} :
    Nonempty ((twistShift _ F r d).obj (rankOneSheaf (braidStack w k) F u) ≅
      (rankOneSheaf _ F v)⟦e⟧) ↔ r.1 ^ (-d) * u = v ∧ d = e := by
  obtain ⟨i⟩ := nonempty_twist_rankOneSheaf_iso (G := twistShift (braidStack w k) F r d) rfl
    (refl (r.1 ^ (-d) * u))
  refine ⟨fun ⟨j⟩ ↦ eq_of_nonempty_rankOneSheaf_iso ⟨i.symm ≪≫ j⟩, ?_⟩
  rintro ⟨rfl, rfl⟩
  exact ⟨i⟩

variable (k F) in
/-- Over every finite field there is a half Tate sheaf, and it is not the constant sheaf. -/
theorem exists_isEmpty_iso (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : k)] {n : ℕ}
    (w : List (Fin (n - 1) × Bool)) :
    ∃ (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])) (_ : FiniteDimensional ℚ_[ℓ] E)
      (r : SquareRoot E k),
        IsEmpty ((halfTwist _ F r 1).obj (rankOneSheaf (braidStack w k) F 1) ≅
          rankOneSheaf _ F 1) := by
  obtain ⟨E, h, ⟨r⟩⟩ := exists_squareRoot k ℓ
  refine ⟨E, h, r, ⟨fun i ↦ ?_⟩⟩
  have h' : r.1 ^ (-1 : ℤ) = r.1 ^ (0 : ℤ) := by
    simpa using ((nonempty_twistShift_iso_iff r 1 1).1
      ⟨(shiftFunctor (RationalComplex (braidStack w k) F E) (1 : ℤ)).mapIso i⟩).1
  exact absurd (squareRoot_zpow_injective r h') (by norm_num)

/-- The equivalence with the complexes on the charts of all levels keeps the functors `⟨d⟩`. -/
theorem nonempty_toSystem_iso {L L' : (Charts.constructibleComplex S F _ ℓ).FullSubcategory}
    (i : Nonempty ((Charts.twistShift S F r d).obj L.obj ≅ L'.obj)) :
    Nonempty ((twistShift S F r d).obj ((toSystemComplex S F E ⋙ ofLattice S F E).obj L) ≅
      (toSystemComplex S F E ⋙ ofLattice S F E).obj L') := by
  obtain ⟨i⟩ := i
  obtain ⟨t⟩ := nonempty_unitTwist_toSystem_iso S F (r.1 ^ (-d))
  let T := (toSystem S F (IntegerRing E)).mapDerivedPlus
  let X := (latticeTwist S F (r.1 ^ (-d))).obj ((toSystemComplex S F E).obj L)
  exact ⟨(shiftFunctor _ d).mapIso ((complexTwistIso S F (r.1 ^ (-d))).app _) ≪≫
      ((ofLattice S F E).commShiftIso d).symm.app X ≪≫ (ofLattice S F E).mapIso
        (ObjectProperty.isoMk _ (((latticeComplex S F E).ι.commShiftIso d).app X ≪≫
          (shiftFunctor _ d).mapIso (t.symm.app L.obj) ≪≫ (T.commShiftIso d).symm.app _ ≪≫
            T.mapIso ((shiftFunctor _ d).mapIso ((rightDerivedExactIso
              (Charts.unitTwist S F (r.1 ^ (-d)))).symm.app L.obj) ≪≫ i)))⟩

end WebsterWilliamson.Weil.halfTwist.Sanity
