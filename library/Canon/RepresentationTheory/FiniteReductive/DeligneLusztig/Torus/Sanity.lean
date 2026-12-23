import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.CocharacterTorus
import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.GLTwoDualTori
import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.MultiplicativeGroup
import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.SLTwoFrobenius
import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.SLTwoRootDatum
import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.SplitTorus
import Canon.RepresentationTheory.FiniteReductive.DeligneLusztig.Torus

section Tests

open HopfAlgebra ComplementaryLemmas

/-- A stable maximal torus meets the unipotent radical of its Borel subgroup only in the unit. -/
theorem frobeniusTorus_radical_inf_torus {k H : Type} [Field k] [CommRing H] [HopfAlgebra k H]
    {φ : H →ₐc[k] H} (T : FrobeniusTorus φ) : T.radical ⊓ T.torus = ⊥ :=
  dynamicRadical_inf_dynamicLevi T.cocharacter

variable {k : Type} [Field k] [IsAlgClosed k] {p f : ℕ} [Fact p.Prime] [CharP k p]

omit [CharP k p] in
/-- The multiplicative group is its only stable maximal torus. -/
theorem frobeniusTorus_multiplicativeGroup :
    ∃ T : FrobeniusTorus (GmFrobenius.frobenius k p f), T.torus = ⊤ ∧
      ∀ T' : FrobeniusTorus (GmFrobenius.frobenius k p f), T'.torus = T.torus :=
  have h (T : FrobeniusTorus (GmFrobenius.frobenius k p f)) : T.torus = ⊤ := dynamicLevi_eq_top _ k
  ⟨GmFrobenius.torus k p f, h _, fun T => (h T).trans (h _).symm⟩

/-- The diagonal matrices are a stable maximal torus of `GL₂`. -/
theorem exists_frobeniusTorus_glTwo :
    ∃ T : FrobeniusTorus (GLTwoFrobenius.frobenius k p f), ∀ g : Matrix.GeneralLinearGroup (Fin 2) k,
      GLTwoFrobenius.pointsEquiv k k g ∈ T.torus ↔ g 0 1 = 0 ∧ g 1 0 = 0 := by
  refine ⟨GLTwoFrobenius.splitTorus k p f, fun g => ?_⟩
  rw [FrobeniusTorus.torus, show (GLTwoFrobenius.splitTorus k p f).cocharacter =
    GLTwoFrobenius.diagonalCocharacter k from rfl, GLTwoFrobenius.dynamicLevi_diagonalCocharacter,
    ← GLTwoFrobenius.mem_diagonalTorus]
  exact Subgroup.mem_map_equiv.trans (by simp)

omit [IsAlgClosed k] in
/-- `GL₂` itself is not a torus. -/
theorem frobeniusTorus_glTwo_ne_top (T : FrobeniusTorus (GLTwoFrobenius.frobenius k p f)) :
    T.torus ≠ ⊤ := by
  intro h
  let u : Matrix.SpecialLinearGroup (Fin 2) k →* Points k (HopfPoint.GLTwo k) k :=
    (GLTwoFrobenius.pointsEquiv k k).toMonoidHom.comp Matrix.SpecialLinearGroup.toGL
  have hu : Function.Injective u :=
    (GLTwoFrobenius.pointsEquiv k k).injective.comp Matrix.SpecialLinearGroup.toGL_injective
  have h1 := T.comm (u ⟨!![1, 1; 0, 1], by simp⟩) (h.ge trivial) (u ⟨!![1, 0; 1, 1], by simp⟩)
    (h.ge trivial)
  have h2 : (!![1, 1; 0, 1] * !![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) k) =
      !![1, 0; 1, 1] * !![1, 1; 0, 1] :=
    congrArg Subtype.val (hu ((map_mul u _ _).trans (h1.trans (map_mul u _ _).symm)))
  simpa using congrFun (congrFun h2 0) 0

/-- Every stable maximal torus of `GL₂` is in duality with itself. -/
theorem exists_dualTori_glTwo (hf : 1 ≤ f) (T : FrobeniusTorus (GLTwoFrobenius.frobenius k p f)) :
    ∃ P : DualTori (GLTwoFrobenius.frobenius k p f) (GLTwoFrobenius.frobenius k p f) Bool
      ReductivePinningSanity.GL2.XG (ℤ × ℤ), Set.range P.point = T.torus ∧ Set.range P.point' = T.torus := by
  obtain ⟨P, -, h⟩ := GLTwoFrobenius.exists_isConj hf T
  exact ⟨P, h⟩

/-- `SL₂` is not dual to itself. -/
theorem isEmpty_dualTori_slTwo {ι X Y : Type} [Finite ι] [AddCommGroup X] [AddCommGroup Y]
    [Module.Finite ℤ X] [Module.Finite ℤ Y] :
    IsEmpty (DualTori (SLTwoFrobenius.frobenius k p f) (SLTwoFrobenius.frobenius k p f) ι X Y) :=
  ⟨fun P => SLTwoSplitting.rootDatum_ne_flip _ _ P.rootDatum_eq⟩

omit [CharP k p] in
/-- The multiplicative groups with the Frobenius endomorphisms for different powers of `p` are not dual. -/
theorem isEmpty_dualTori_multiplicativeGroup {g : ℕ} (hfg : f ≠ g) :
    IsEmpty (DualTori (GmFrobenius.frobenius k p f) (GmFrobenius.frobenius k p g) Empty ℤ ℤ) := by
  refine ⟨fun P => hfg (Nat.pow_right_injective (Fact.out : p.Prime).two_le ?_)⟩
  have : Infinite k := IsAlgClosed.instInfinite
  have hy : ∃ y, P.splitting.rootDatum.toLinearMap 1 y ≠ 0 := by
    by_contra! h
    exact one_ne_zero (P.splitting.rootDatum.toLinearMap.toPerfPair.injective
      ((LinearMap.ext h).trans (map_zero _).symm))
  obtain ⟨y, hy⟩ := hy
  have h := P.adjoint 1 y
  rw [GmFrobenius.frobenius_eq_nsmul P, show P.frobenius' y = p ^ g • y from
    GmFrobenius.frobenius_eq_nsmul P.symm y, map_nsmul, map_nsmul, LinearMap.smul_apply, nsmul_eq_mul,
    nsmul_eq_mul] at h
  exact_mod_cast mul_right_cancel₀ hy h

end Tests
