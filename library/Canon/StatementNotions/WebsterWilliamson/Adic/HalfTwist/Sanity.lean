import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.HalfTwist
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.WeightTwists
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.BaseTwists
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.RankOneTwist
import Canon.StatementNotions.WebsterWilliamson.Adic.HalfTwist
import Canon.StatementNotions.WebsterWilliamson.ConstantSheaf.Sanity
import Canon.Lemmas.Supplements.WebsterWilliamson.SupportTwist
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.WeilConditions
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.MixedRestrictions
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.SupportStalks
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.TwistWeights

/-!
# Tests of the half Tate twists of complexes of `ℓ`-adic systems

* The geometric Frobenius automorphism acts on the sections of `K(d/2)` as on those of `K`, with the
  additional factor `r ^ (-d)`.
* Half twists add up, and two of them are a Tate twist: the roots of unity are a subsheaf of the
  twist of the constant `ℓ`-adic sheaf.
* Over every finite field there is a half Tate sheaf. It is not the constant sheaf.
* The functor `⟨d⟩` takes a sheaf to a half twist of it in degree `-d`. It keeps the weights.
-/

namespace WebsterWilliamson.Adic.halfTwist.Sanity

open CategoryTheory DerivedCategory QuotientStack FurtherNotions.WebsterWilliamson
  StatementNotions.WebsterWilliamson WeilSystem.Sanity Weil.Sanity

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} [S.IsAlgebraic] {F : Type} [Field F]
  [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]
  (r : SquareRoot E k) (d e : ℤ)

section Sheaf

variable (V : ModuleSystem S F E) (hV : Weil.IsConstructible ℓ V.obj.obj.a ∧ IsTorsionFree V)

/-- The complex of a constructible `ℓ`-adic sheaf without torsion in degree zero. -/
noncomputable abbrev ofSheaf : RationalComplex S F E :=
  (ofLattice S F E).obj ⟨(Plus.singleFunctor _ 0).obj V,
    ObjectProperty.le_triangEnvelope _ _ (ObjectProperty.prop_map_obj _ _ hV)⟩

/-- The half twist of a sheaf has the factor `r ^ (-d)` in its Frobenius isomorphism. -/
theorem nonempty_ofSheaf_iso : Nonempty ((halfTwist S F r d).obj (ofSheaf V hV) ≅
    ofSheaf ((sheafTwist S F r d).obj V) hV) :=
  ⟨(ofLatticeTwistIso S F r d).app _ ≪≫
    (ofLattice S F E).mapIso (ObjectProperty.isoMk _ ((singlePlusIso (sheafTwist S F r d)).app V))⟩

/-- The geometric Frobenius automorphism acts on the sections of a half twist with an additional
factor. -/
theorem exists_equiv_conjMap :
    ∃ (W : ModuleSystem S F E) (hW : Weil.IsConstructible ℓ W.obj.obj.a ∧ IsTorsionFree W)
      (i : ∀ m p, sections W.obj m p ≃ₗ[IntegerRing E] sections V.obj m p),
      Nonempty ((halfTwist S F r d).obj (ofSheaf V hV) ≅ ofSheaf W hW) ∧
      (∀ m p q (f : p ⟶ q) s, i m p ((W.obj.obj.a.obj m).obj.map f.op s) =
        (V.obj.obj.a.obj m).obj.map f.op (i m q s)) ∧
      ∀ m p s, i m p (conjMap W.obj m p s) = r.1 ^ (-d) • conjMap V.obj m p (i m _ s) :=
  ⟨(sheafTwist S F r d).obj V, hV, fun _ _ ↦ .refl _ _, nonempty_ofSheaf_iso r d V hV,
    fun _ _ _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

end Sheaf

section Roots

variable (E) in
/-- A power of `ℓ` that divides an integer in the ring of integers of `E` divides it. -/
theorem pow_dvd_of_dvd_intCast : ∀ {m : ℕ} {a : ℤ}, (ℓ : IntegerRing E) ^ m ∣ a → (ℓ : ℤ) ^ m ∣ a
  | 0, _, _ => by simp
  | m + 1, a, h => by
    have hℓ : (ℓ : IntegerRing E) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero
    have ha : (ℓ : ℤ) ∣ a := by
      by_contra ha
      obtain ⟨x, y, hxy⟩ := (Nat.prime_iff_prime_int.1 Fact.out).coprime_iff_not_dvd.2 ha
      have h' := congrArg (Int.cast (R := IntegerRing E)) hxy
      push_cast at h'
      exact not_isUnit_natCast ℓ (IntegerRing E) (isUnit_of_dvd_one (h' ▸
        ((dvd_mul_left _ _).add (((dvd_pow_self _ m.succ_ne_zero).trans h).mul_left _))))
    obtain ⟨b, rfl⟩ := ha
    rw [pow_succ']
    refine mul_dvd_mul_left _ (pow_dvd_of_dvd_intCast ?_)
    rw [pow_succ'] at h
    push_cast at h
    exact (mul_dvd_mul_iff_left hℓ).1 h

variable (E) in
/-- The `ℓ ^ m`-th roots of unity of a field are a subgroup of `O / ℓ ^ m`. -/
theorem exists_injective_rootsOfUnity (F : Type) [Field F] (m : ℕ)
    [HasEnoughRootsOfUnity F (ℓ ^ m)] :
    ∃ i : Additive (rootsOfUnity (ℓ ^ m) F) →+ (adicQuotients ℓ (IntegerRing E)).obj (.op m),
      Function.Injective i := by
  have : NeZero (ℓ ^ m) := ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩
  let O := IntegerRing E
  let f : ℤ →+ (adicQuotients ℓ O).obj (.op m) :=
    (Ideal.Quotient.mk (Ideal.span {(ℓ : O)} ^ m)).toAddMonoidHom.comp (Int.castAddHom O)
  have hf (a : ℤ) : f a = 0 ↔ ((ℓ ^ m : ℕ) : ℤ) ∣ a := by
    have h : f a = 0 ↔ (ℓ : O) ^ m ∣ a := by
      rw [← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow]
      exact Ideal.Quotient.eq_zero_iff_mem
    rw [h, Nat.cast_pow]
    refine ⟨pow_dvd_of_dvd_intCast E, fun ⟨b, hb⟩ ↦ ⟨b, ?_⟩⟩
    rw [hb, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  let R := Additive (rootsOfUnity (ℓ ^ m) F)
  have h : Nat.card R = ℓ ^ m := HasEnoughRootsOfUnity.natCard_rootsOfUnity F (ℓ ^ m)
  let e := zmodAddCyclicAddEquiv (G := R) inferInstance
  let g := ZMod.lift (Nat.card R) ⟨f, (hf _).2 (by rw [h])⟩
  refine ⟨g.comp e.symm.toAddMonoidHom, Function.Injective.comp (g := g)
    ((ZMod.lift_injective _).2 fun a ha ↦ ?_) e.symm.injective⟩
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, h]
  exact (hf a).1 ha

/-- Two half twists are a Tate twist: the `ℓ ^ m`-th roots of unity are a subsheaf of the `m`-th
member of the twist `K(1)` of the constant `ℓ`-adic sheaf `K`. -/
theorem exists_injective_roots (m : ℕ) :
    ∃ (W : ModuleSystem S F E) (hW : Weil.IsConstructible ℓ W.obj.obj.a ∧ IsTorsionFree W)
      (j : ∀ p, roots (ℓ ^ m) p →+ sections W.obj (.op m) p),
      Nonempty ((halfTwist S F r 2).obj (rankOneSheaf S F 1) ≅ ofSheaf W hW) ∧
      (∀ p, Function.Injective (j p)) ∧
      (∀ p q (f : p ⟶ q) u,
        (W.obj.obj.a.obj (.op m)).obj.map f.op (j q u) = j p (rootMap (ℓ ^ m) f u)) ∧
      ∀ p u, conjMap W.obj (.op m) p (j ((LisseEtale.conj (frobenius k F).symm).obj p) u) =
        j p u := by
  have hℓ : (ℓ : F) ≠ 0 := by
    rw [← map_natCast (algebraMap k F), Ne, map_eq_zero]
    exact NeZero.ne _
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  have : NeZero ((ℓ ^ m : ℕ) : F) := ⟨by rw [Nat.cast_pow]; exact pow_ne_zero _ hℓ⟩
  have : NeZero (ℓ ^ m) := ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot F (ℓ ^ m)
  have hF : (primitiveRoots (ℓ ^ m) F).Nonempty := ⟨ζ, (mem_primitiveRoots (NeZero.pos _)).2 hζ⟩
  obtain ⟨i, hi⟩ := exists_injective_rootsOfUnity E F m
  let θ := scalarAut (adicQuotients ℓ (IntegerRing E)) (1 : (IntegerRing E)ˣ)
  have key (p : LisseEtale S F) (u) : r.1 ^ (-2 : ℤ) • conjMap (Weil.constantSystem S F θ) (.op m) p
      (rootSection θ hF i ((LisseEtale.conj (frobenius k F).symm).obj p) u) =
        rootSection θ hF i p u := by
    have h (x : (adicQuotients ℓ (IntegerRing E)).obj (.op m)) :
        r.1 ^ (-2 : ℤ) • Fintype.card k • x = x := by
      have hr : (r.1 ^ 2 : (IntegerRing E)ˣ) • x = Nat.card k • x :=
        (congrArg (· • x) r.2).trans (Nat.cast_smul_eq_nsmul _ _ x)
      rw [← Nat.card_eq_fintype_card, ← hr, zpow_neg, inv_smul_eq_iff]
      rfl
    have hθ (x) : θ.hom.app (.op m) x = x := one_smul (IntegerRing E) x
    exact LocallyConstant.ext fun P ↦ (congrArg (r.1 ^ (-2 : ℤ) • ·) ((hθ _).trans
      ((congrArg i (rootValues_conj hF p u P)).trans (map_nsmul i _ _)))).trans (h _)
  obtain ⟨W, hW, t, ht, ht', ht''⟩ := exists_equiv_conjMap r 2 (rankOneSystem S F 1)
    ⟨isConstructible_rankOneSystem S F 1, isTorsionFree_rankOneSystem S F 1⟩
  refine ⟨W, hW, fun p ↦ (t _ p).symm.toAddMonoidHom.comp (rootSection θ hF i p), ht, ?_, ?_, ?_⟩
  · exact fun p ↦ (t _ p).symm.injective.comp (injective_rootSection θ hF hi p)
  · exact fun p q f u ↦ (t _ p).injective ((ht' _ p q f _).trans
      ((congrArg _ ((t _ q).apply_symm_apply _)).trans
        ((map_rootSection θ hF i f u).trans ((t _ p).apply_symm_apply _).symm)))
  · exact fun p u ↦ (t _ p).injective ((ht'' _ p _).trans
      ((congrArg (fun s ↦ r.1 ^ (-2 : ℤ) • conjMap (Weil.constantSystem S F θ) _ p s)
        ((t _ _).apply_symm_apply _)).trans ((key p u).trans ((t _ p).apply_symm_apply _).symm)))

end Roots

variable (S F) in
/-- Half twists add up. -/
theorem nonempty_comp_iso :
    Nonempty (halfTwist S F r d ⋙ halfTwist S F r e ≅ halfTwist S F r (d + e)) := by
  let i : sheafTwist S F r d ⋙ sheafTwist S F r e ≅ sheafTwist S F r (d + e) :=
    ((ObjectProperty.fullyFaithfulι _).whiskeringRight _).preimageIso
      (Functor.isoWhiskerLeft (adicι S F E)
        (Weil.unitTwistComp S F (by rw [← zpow_add, neg_add_rev])))
  let j : latticeTwist S F r d ⋙ latticeTwist S F r e ≅ latticeTwist S F r (d + e) :=
    ((constructibleComplex S F E).fullyFaithfulι.whiskeringRight _).preimageIso
      (Functor.isoWhiskerLeft (constructibleComplex S F E).ι
        (((sheafTwist S F r d).mapDerivedPlusComp (sheafTwist S F r e)).symm ≪≫
          NatIso.mapDerivedPlus i))
  let o (d : ℤ) := ofLatticeTwistIso S F r (E := E) d
  exact ⟨ScalarExtension.karoubiNatIso (F := halfTwist S F r d ⋙ halfTwist S F r e)
    (Functor.isoWhiskerRight (o d) (halfTwist S F r e) ≪≫
      Functor.isoWhiskerLeft (latticeTwist S F r d) (o e) ≪≫
        Functor.isoWhiskerRight j (ofLattice S F E) ≪≫ (o (d + e)).symm)⟩

/-- The functor `⟨d⟩` keeps the weights of a complex. -/
theorem hasWeight_twistShift {K : RationalComplex S F E} {v : ℤ} :
    (HasWeightLE v K → HasWeightLE v ((twistShift S F r d).obj K)) ∧
      (HasWeightGE v K → HasWeightGE v ((twistShift S F r d).obj K)) := by
  have h := hasWeight_shift (K := (halfTwist S F r d).obj K) (v := v - d) d
  rw [sub_add_cancel] at h
  exact ⟨fun hK ↦ h.1 ((hasWeight_halfTwist r d).1 hK),
    fun hK ↦ h.2 ((hasWeight_halfTwist r d).2 hK)⟩

/-- The functor `⟨d⟩` on the constant sheaf of rank one on the space of a closed braid. The
Frobenius automorphism acts with an additional factor, and the sheaf moves to the degree `-d`. -/
theorem nonempty_twistShift_iso_iff {n : ℕ} {w : List (Fin (n - 1) × Bool)}
    {u v : (IntegerRing E)ˣ} :
    Nonempty ((twistShift _ F r d).obj (rankOneSheaf (braidStack w k) F u) ≅
      (rankOneSheaf _ F v)⟦e⟧) ↔ r.1 ^ (-d) * u = v ∧ d = e := by
  obtain ⟨i⟩ := nonempty_twist_rankOneSheaf_iso (S := braidStack w k) (F := F)
    (rfl : r.1 ^ (-d) * u = _) (G := sheafTwist _ F r d) rfl (T := latticeTwist _ F r d) rfl rfl
  let T := toWeilRational (braidStack w k) F E
  let c (d : ℤ) (v) : T.obj ((rankOneSheaf _ F v)⟦d⟧) ≅ (Weil.rankOneSheaf _ F v)⟦d⟧ :=
    (T.commShiftIso d).app _ ≪≫ (shiftFunctor _ d).mapIso (toWeilRankOneIso _ F v)
  refine ⟨fun ⟨j⟩ ↦ Weil.eq_of_nonempty_rankOneSheaf_iso ⟨(c d _).symm ≪≫
    T.mapIso ((shiftFunctor _ d).mapIso i.symm ≪≫ j) ≪≫ c e v⟩, ?_⟩
  rintro ⟨rfl, rfl⟩
  exact ⟨(shiftFunctor _ d).mapIso i⟩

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
    simpa using ((nonempty_twistShift_iso_iff r 1 1).1 ⟨(shiftFunctor _ (1 : ℤ)).mapIso i⟩).1
  exact absurd (squareRoot_zpow_injective r h') (by norm_num)

end WebsterWilliamson.Adic.halfTwist.Sanity
