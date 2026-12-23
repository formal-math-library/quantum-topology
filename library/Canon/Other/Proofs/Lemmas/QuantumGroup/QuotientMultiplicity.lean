import Canon.Other.Proofs.Lemmas.QuantumGroup.Tilting.QuotientFusion
import Canon.Other.Proofs.Lemmas.QuantumGroup.WallTensor
import Canon.Other.Proofs.Category.Fusion.GrothendieckRing.Multiplicity

/-!
# Multiplicities in the quotient of tilting modules

Let `A` be a set of dominant weights inside the walls such that, for `n` in `A`, the tilting
module `T(n)` exists, is the Weyl module and has non-zero dimension, while the indecomposable
tilting modules with a maximal weight outside `A` have dimension zero and are killed by the
alternating sums over the affine Weyl group of the Weyl multiplicities. Then, for `c` in `A` and
any tilting module `X`, the dimension of the space of morphisms from `T(c)` to `X` modulo
negligible morphisms is the alternating sum over `w` of the multiplicities of the `W(w · c)` in
`X`. For `X` a tensor product `T(a) ⊗ T(b)` these multiplicities are the classical ones.

## Main statements

* `Canon.LusztigSpecialisation.finrank_hom_tiltingQuotient`
* `Canon.LusztigSpecialisation.weylMultiplicity_tensor_eq_tensorMultiplicity`
* `Canon.multiplicity_mk_eq_finrank_hom`
* `Canon.IsSplittingFamily.bijective_simpleClass_mk`
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits

namespace Canon

universe v u' u

/-- In a semisimple category over an algebraically closed field the multiplicity of the class of
a simple object is the dimension of the space of morphisms from that object. -/
theorem multiplicity_mk_eq_finrank_hom {k : Type u} [Field k] [IsAlgClosed k] {C : Type u'}
    [Category.{v} C] [Abelian C] [Linear k C] [∀ X : C, IsArtinianObject X]
    [∀ X : C, IsNoetherianObject X] [IsSemisimpleCategory C]
    [∀ X Y : C, Module.Finite k (X ⟶ Y)] (X S : C) [Simple S] :
    multiplicity k X (SimpleClass.mk S) = Module.finrank k (S ⟶ X) := by
  rw [multiplicity_eq_finrank_hom]
  obtain ⟨e⟩ := SimpleClass.mk_eq_mk_iff.1 (SimpleClass.mk_rep (SimpleClass.mk S))
  exact HomFinrank.finrank_hom_congr e (Iso.refl _)

/-- The members of a splitting family are, without repetition, all the simple objects up to
isomorphism. -/
theorem IsSplittingFamily.bijective_simpleClass_mk {k : Type u} [Field k] {Q : Type u'}
    [Category.{v} Q] [Preadditive Q] [Linear k Q] {ι : Type*} {s : ι → Q}
    [∀ a, Simple (s a)] (h : IsSplittingFamily k s) :
    Function.Bijective fun a => SimpleClass.mk (s a) := by
  refine ⟨fun a b hab => ?_, fun c => ?_⟩
  · by_contra hne
    obtain ⟨e⟩ := SimpleClass.mk_eq_mk_iff.1 hab
    exact h.id_ne_zero a (by rw [← e.hom_inv_id, h.eq_zero a b hne e.hom, zero_comp])
  · obtain ⟨X, hX, rfl⟩ := c.mk_surjective
    obtain ⟨a, ⟨e⟩⟩ := h.exists_iso_of_simple X
    exact ⟨a, SimpleClass.mk_eq_mk_iff.2 ⟨e.symm⟩⟩

namespace LusztigSpecialisation

variable {I : Type} [Fintype I] {D : CartanDatum I} {k : Type u} [Field k] [CharZero k] {ζ : kˣ}
  {l : ℕ}

/-- The multiplicity of `W(κ)` in a tensor product of modules with the characters of `W(a)` and
`W(b)` is the classical tensor multiplicity. -/
theorem weylMultiplicity_tensor_eq_tensorMultiplicity (hD : D.IsFiniteType)
    {X Y : FinDimModule k (LusztigSpecialisation D ζ)} (hX : IsTypeOne D ζ X)
    (hY : IsTypeOne D ζ Y) {a b : I → ℕ} (ea : Nonempty (X ≃ₗ[LusztigSpecialisation D ζ]
      WeylModule D ζ a)) (eb : Nonempty (Y ≃ₗ[LusztigSpecialisation D ζ] WeylModule D ζ b))
    (κ : I → ℤ) :
    weylMultiplicity D ζ (X ⊗ Y : FinDimModule k (LusztigSpecialisation D ζ)) κ =
      D.tensorMultiplicity (fun i => (a i : ℤ)) (fun i => (b i : ℤ)) κ := by
  obtain ⟨ea⟩ := ea
  obtain ⟨eb⟩ := eb
  obtain ⟨hsupp, hprod⟩ := hD.tensorMultiplicity_spec (fun i => (a i : ℤ)) (fun i => (b i : ℤ))
  refine weylMultiplicity_eq_of_formalCharacter_eq_sum hD hsupp ?_ κ
  rw [formalCharacter_tensor hX hY, formalCharacter_congr ea, formalCharacter_congr eb,
    formalCharacter_weylModule hD, formalCharacter_weylModule hD, hprod]

/-- The alternating sums of Weyl multiplicities are additive on direct sums of tilting
modules. -/
theorem finsum_weylMultiplicity_bicone (hD : D.IsFiniteType)
    {X Y : (tiltingModules D ζ).FullSubcategory} (b : BinaryBicone X Y) (hb : b.IsBilimit)
    (c : I → ℤ) :
    (∑ᶠ w : D.affineWeylGroup l, (LinearEquiv.det w.1.linear : ℤ) *
        weylMultiplicity D ζ b.pt.obj (w.1 (c + D.weylVector) - D.weylVector)) =
      (∑ᶠ w : D.affineWeylGroup l, (LinearEquiv.det w.1.linear : ℤ) *
        weylMultiplicity D ζ X.obj (w.1 (c + D.weylVector) - D.weylVector)) +
      ∑ᶠ w : D.affineWeylGroup l, (LinearEquiv.det w.1.linear : ℤ) *
        weylMultiplicity D ζ Y.obj (w.1 (c + D.weylVector) - D.weylVector) := by
  let toLin : ∀ {U V : (tiltingModules D ζ).FullSubcategory}, (U ⟶ V) →
      (U.obj →ₗ[LusztigSpecialisation D ζ] V.obj) := fun f =>
    { f.hom.hom.hom.hom with map_smul' := FinDimModule.comm_apply f.hom }
  have happ : ∀ {U V : (tiltingModules D ζ).FullSubcategory} {f g : U ⟶ V}, f = g →
      ∀ x, toLin f x = toLin g x := fun h x => by rw [h]
  have h1 : ∀ x, toLin b.fst (toLin b.inl x) = x := happ b.inl_fst
  have h2 : ∀ x, toLin b.snd (toLin b.inr x) = x := happ b.inr_snd
  have h3 : ∀ x, toLin b.snd (toLin b.inl x) = 0 := happ b.inl_snd
  have htot : b.fst ≫ b.inl + b.snd ≫ b.inr = 𝟙 b.pt :=
    BinaryCofan.IsColimit.hom_ext hb.isColimit (by simp) (by simp)
  have h4 : ∀ z, toLin b.inl (toLin b.fst z) + toLin b.inr (toLin b.snd z) = z :=
    happ htot
  have hexact : Function.Exact (toLin b.inl) (toLin b.snd) := fun z =>
    ⟨fun hz => ⟨toLin b.fst z, by simpa [hz] using h4 z⟩, by rintro ⟨x, rfl⟩; exact h3 x⟩
  rw [← finsum_add_distrib (finite_support_weylMultiplicity hD X.property.1 X.property.2.1 c)
    (finite_support_weylMultiplicity hD Y.property.1 Y.property.2.1 c)]
  refine finsum_congr fun w => ?_
  rw [weylMultiplicity_of_exact b.pt.property.1 (Function.LeftInverse.injective h1)
    (Function.RightInverse.surjective h2) hexact, mul_add]

variable [IsAlgClosed k]

/-- Modulo negligible morphisms the space of morphisms from `T(c)` to a tilting module has the
dimension given by the alternating sum of the Weyl multiplicities. -/
theorem finrank_hom_tiltingQuotient (hD : D.IsFiniteType)
    [(tiltingModules D ζ).IsMonoidal] [IsClosedUnderRightDuals (tiltingModules D ζ)]
    (A : Set (I → ℕ)) :
    letI := FinDimModule.pivotalCategory (isPivotalElement_pivotalElement (k := k) (ζ := ζ) hD)
    letI := DualClosed.rightRigidCategory (tiltingModules D ζ)
    letI := DualClosed.pivotalCategory (tiltingModules D ζ)
    haveI := tiltingModules_isAdditiveSpherical (k := k) (ζ := ζ) hD
    (∀ n ∈ A, ∃ T : (tiltingModules D ζ).FullSubcategory, IsHighestWeightTilting D ζ T.obj n) →
    (∀ n ∈ A, ∀ T : (tiltingModules D ζ).FullSubcategory,
      IsHighestWeightTilting D ζ T.obj n → catDim T ≠ 0) →
    (∀ (n : I → ℕ) (T : (tiltingModules D ζ).FullSubcategory),
      IsIndecomposableModule (LusztigSpecialisation D ζ) T.obj →
      IsMaximalWeight D ζ T.obj (fun i => (n i : ℤ)) → n ∉ A → catDim T = 0) →
    (∀ n ∈ A, ∀ T : (tiltingModules D ζ).FullSubcategory,
      IsHighestWeightTilting D ζ T.obj n →
      Nonempty (T.obj ≃ₗ[LusztigSpecialisation D ζ] WeylModule D ζ n)) →
    (∀ n ∈ A, ∀ w ∈ D.weightLattice.weylGroup, ∀ i,
      |w ((fun i => (n i : ℤ)) + D.weylVector) i| < D.translationMultiple l i) →
    ∀ c ∈ A,
    (∀ (n : I → ℕ) (T : (tiltingModules D ζ).FullSubcategory),
      IsIndecomposableModule (LusztigSpecialisation D ζ) T.obj →
      IsMaximalWeight D ζ T.obj (fun i => (n i : ℤ)) → n ∉ A →
      (∑ᶠ w : D.affineWeylGroup l, (LinearEquiv.det w.1.linear : ℤ) *
        weylMultiplicity D ζ T.obj
          (w.1 ((fun i => (c i : ℤ)) + D.weylVector) - D.weylVector)) = 0) →
    ∀ Tc : (tiltingModules D ζ).FullSubcategory, IsHighestWeightTilting D ζ Tc.obj c →
    ∀ X : (tiltingModules D ζ).FullSubcategory,
      (Module.finrank k
        ((NegligibleQuotient.functor (tiltingModules D ζ).FullSubcategory).obj Tc ⟶
          (NegligibleQuotient.functor (tiltingModules D ζ).FullSubcategory).obj X) : ℤ) =
      ∑ᶠ w : D.affineWeylGroup l, (LinearEquiv.det w.1.linear : ℤ) *
        weylMultiplicity D ζ X.obj
          (w.1 ((fun i => (c i : ℤ)) + D.weylVector) - D.weylVector) := by
  classical
  let := FinDimModule.pivotalCategory (isPivotalElement_pivotalElement (k := k) (ζ := ζ) hD)
  let := DualClosed.rightRigidCategory (tiltingModules D ζ)
  let := DualClosed.pivotalCategory (tiltingModules D ζ)
  have := tiltingModules_isAdditiveSpherical (k := k) (ζ := ζ) hD
  intro hex hne hzero hW hwalls c hc hΦ Tc hTc X
  have := tiltingModules_isStableUnderRetracts (D := D) (ζ := ζ) hD
  have := isIdempotentComplete_fullSubcategory (tiltingModules D ζ)
  have := fun U V : (tiltingModules D ζ).FullSubcategory =>
    IsAdditiveSpherical.finiteDimensional (k := k) U V
  obtain ⟨T, hT, hs⟩ := exists_isSplittingFamily_tiltingQuotient hD A hex hne hzero
  let F := NegligibleQuotient.functor (tiltingModules D ζ).FullSubcategory
  have hfin : ∀ U : (tiltingModules D ζ).FullSubcategory, Module.Finite k (F.obj Tc ⟶ F.obj U) :=
    fun U => Module.Finite.of_surjective (F.mapLinearMap k) F.map_surjective
  obtain ⟨eTc⟩ := exists_iso_of_isHighestWeightTilting hD (hT ⟨c, hc⟩) hTc
  -- both sides as functions of the split class of the module
  let L : SplitK0 (tiltingModules D ζ).FullSubcategory →+ ℤ :=
    SplitK0.lift (fun U => (Module.finrank k (F.obj Tc ⟶ F.obj U) : ℤ))
      (fun U V e => congrArg Nat.cast (LinearEquiv.finrank_eq
        (Linear.homCongr k (Iso.refl (F.obj Tc)) (F.mapIso e))))
      fun U V b hb => by
        have hm : ∀ {U V : (tiltingModules D ζ).FullSubcategory} {W : NegligibleQuotient
            (tiltingModules D ζ).FullSubcategory} (f : W ⟶ F.obj U) {g h : U ⟶ V}, g = h →
            f ≫ F.map g = f ≫ F.map h := fun f g h e => by rw [e]
        let e : (F.obj Tc ⟶ F.obj b.pt) ≃ₗ[k]
            (F.obj Tc ⟶ F.obj U) × (F.obj Tc ⟶ F.obj V) :=
          LinearEquiv.ofLinearMap
            ((Linear.rightComp k _ (F.map b.fst)).prod (Linear.rightComp k _ (F.map b.snd)))
            ((Linear.rightComp k _ (F.map b.inl)).coprod (Linear.rightComp k _ (F.map b.inr)))
            (LinearMap.ext fun p => Prod.ext
              (by simp [← F.map_comp, Category.assoc])
              (by simp [← F.map_comp, Category.assoc]))
            (LinearMap.ext fun f => by
              simpa [Preadditive.comp_add, Category.assoc] using hm f
                (BinaryCofan.IsColimit.hom_ext hb.isColimit
                  (f := b.fst ≫ b.inl + b.snd ≫ b.inr) (g := 𝟙 b.pt) (by simp) (by simp)))
        rw [e.finrank_eq, Module.finrank_prod, Nat.cast_add]
  let R : SplitK0 (tiltingModules D ζ).FullSubcategory →+ ℤ :=
    SplitK0.lift (fun U => ∑ᶠ w : D.affineWeylGroup l, (LinearEquiv.det w.1.linear : ℤ) *
        weylMultiplicity D ζ U.obj (w.1 ((fun i => (c i : ℤ)) + D.weylVector) - D.weylVector))
      (fun U V e => finsum_congr fun w => congrArg (_ * ·) (weylMultiplicity_congr
        (LinearEquiv.ofLinearMap
          { e.hom.hom.hom.hom.hom with map_smul' := FinDimModule.comm_apply e.hom.hom }
          { e.inv.hom.hom.hom.hom with map_smul' := FinDimModule.comm_apply e.inv.hom }
          (LinearMap.ext fun x => LinearMap.congr_fun
            (congrArg (fun m => m.hom.hom.hom.hom) e.inv_hom_id) x)
          (LinearMap.ext fun x => LinearMap.congr_fun
            (congrArg (fun m => m.hom.hom.hom.hom) e.hom_inv_id) x)) _))
      fun U V b hb => finsum_weylMultiplicity_bicone hD b hb _
  suffices h : L (SplitK0.of X) = R (SplitK0.of X) by simpa [L, R] using h
  obtain ⟨m, Y, s, r, -, -, -, hY, hK⟩ := exists_local_decomposition k X
  rw [hK, map_sum, map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [L, R, SplitK0.lift_of]
  have := hY t
  have hYi := (isLocalRing_end_iff_isIndecomposableModule (Y t)).1 (hY t)
  have := hYi.1
  obtain ⟨μ, hμ⟩ := (Y t).property.1.exists_weight_ne_bot
  obtain ⟨j, hj, -⟩ := exists_isMaximalWeight hD hμ
  obtain ⟨n, rfl⟩ := hj.exists_natCast
  by_cases hn : n ∈ A
  · obtain ⟨eY⟩ := ((hT ⟨n, hn⟩).nonempty_linearEquiv_of_isMaximalWeight hD
      (T ⟨n, hn⟩).property.1 (Y t).property.1 (Y t).property.2 hYi hj)
    obtain ⟨eW⟩ := hW n hn _ (hT ⟨n, hn⟩)
    rw [LinearEquiv.finrank_eq (Linear.homCongr k (F.mapIso eTc) (F.mapIso (isoOfLinearEquiv eY))),
      finsum_congr fun w => congrArg (_ * ·) (weylMultiplicity_congr (eY.trans eW) _),
      finsum_weylMultiplicity_weylModule hD n (fun i => by
        show 0 < (c i : ℤ) + D.weylVector i
        simp only [CartanDatum.weylVector]
        omega) (hwalls n hn) (hwalls c hc)]
    by_cases hcn : c = n
    · subst hcn
      rw [if_pos rfl, ← Nat.cast_one, Nat.cast_inj]
      refine (finrank_eq_one_iff_of_nonzero' (𝟙 (F.obj (T ⟨c, hc⟩))) (hs.id_ne_zero _)).2 ?_
      exact fun f => (hs.exists_smul _ f).imp fun a h => h.symm
    · rw [if_neg fun h => hcn (funext fun i => by exact_mod_cast congrFun h i)]
      have : Subsingleton (F.obj (T ⟨c, hc⟩) ⟶ F.obj (T ⟨n, hn⟩)) :=
        ⟨fun f g => (hs.eq_zero _ _ (fun h => hcn (congrArg Subtype.val h)) f).trans
          (hs.eq_zero _ _ (fun h => hcn (congrArg Subtype.val h)) g).symm⟩
      rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero]
  · rw [hΦ n (Y t) hYi hj hn]
    have h0 : F.map (𝟙 (Y t)) = 0 := (NegligibleQuotient.map_id_eq_zero_iff (k := k)
      (catTrace_eq_zero_of_isNilpotent (tiltingModules D ζ) hD)).2 (hzero n (Y t) hYi hj hn)
    have : Subsingleton (F.obj Tc ⟶ F.obj (Y t)) := ⟨fun f g => by
      rw [← Category.comp_id f, ← Category.comp_id g, ← F.map_id, h0, comp_zero, comp_zero]⟩
    rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero]

end LusztigSpecialisation

end Canon

end
