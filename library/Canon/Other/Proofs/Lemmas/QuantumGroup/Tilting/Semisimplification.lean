import Canon.Other.Proofs.Lemmas.QuantumGroup.Tilting.Classification
import Canon.Other.Proofs.Lemmas.QuantumGroup.TypeOneSemisimplification

/-!
# Semisimplification of the category of tilting modules

Let `A` be a finite set of dominant weights such that `T(n)` exists and has non-zero dimension for
`n` in `A`, while the indecomposable tilting modules with a maximal weight outside `A` have
dimension zero. Then the classes of the `T(n)`, `n` in `A`, split the quotient of tilting modules
by negligible morphisms: they are its simple objects, without repetition.

## Main statements

* `Canon.LusztigSpecialisation.exists_iso_of_isHighestWeightTilting`
* `Canon.LusztigSpecialisation.exists_isSplittingFamily_tiltingQuotient`
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon.LusztigSpecialisation

universe u

variable {I : Type} {D : CartanDatum I} {k : Type u} [Field k] [CharZero k] {ζ : kˣ}

/-- Retracts of tilting modules are tilting. -/
theorem tiltingModules_isStableUnderRetracts (hD : D.IsFiniteType) :
    (tiltingModules D ζ).IsStableUnderRetracts where
  of_retract {X Y} r hY := by
    let i : X →ₗ[LusztigSpecialisation D ζ] Y :=
      { r.i.hom.hom.hom with map_smul' := FinDimModule.comm_apply r.i }
    let p : Y →ₗ[LusztigSpecialisation D ζ] X :=
      { r.r.hom.hom.hom with map_smul' := FinDimModule.comm_apply r.r }
    have h : p ∘ₗ i = LinearMap.id := LinearMap.ext fun x =>
      LinearMap.congr_fun (congrArg (fun m => m.hom.hom.hom) r.retract) x
    refine ⟨eq_top_iff.2 fun x _ => ?_, hY.2.of_retraction hD hY.1 h⟩
    rw [show x = p (i x) from (LinearMap.congr_fun h x).symm]
    exact hY.1.map_mem_iSup p _

/-- A tilting module has local endomorphism ring in the category exactly when it is
indecomposable. -/
theorem isLocalRing_end_iff_isIndecomposableModule (T : (tiltingModules D ζ).FullSubcategory) :
    IsLocalRing (End T) ↔ IsIndecomposableModule (LusztigSpecialisation D ζ) T.obj := by
  let φ : End T →+* Module.End (LusztigSpecialisation D ζ) T.obj :=
    { toFun := fun f => { f.hom.hom.hom.hom with map_smul' := FinDimModule.comm_apply f.hom }
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hφ : Function.Bijective φ :=
    ⟨fun f g h => ObjectProperty.hom_ext _ (FinDimModule.hom_ext (FGModuleCat.hom_ext
        (LinearMap.ext fun x => LinearMap.congr_fun h x))),
      fun g => ⟨ObjectProperty.homMk ⟨FGModuleCat.ofHom (g.restrictScalars k),
        fun a => LinearMap.ext fun x => g.map_smul a x⟩, LinearMap.ext fun x => rfl⟩⟩
  let e := RingEquiv.ofBijective φ hφ
  constructor
  · intro hl
    refine ⟨?_, fun p q hpq => ?_⟩
    · by_contra hn
      rw [not_nontrivial_iff_subsingleton] at hn
      exact zero_ne_one (α := End T) (e.injective (Subsingleton.elim _ _))
    · let π : Module.End (LusztigSpecialisation D ζ) T.obj :=
        p.subtype ∘ₗ p.projectionOnto q hpq
      have hπ : IsIdempotentElem π := LinearMap.ext fun x => congrArg Subtype.val
        (Submodule.projectionOnto_apply_left hpq (p.projectionOnto q hpq x))
      rcases NegligibleQuotient.eq_zero_or_one_of_isIdempotentElem (hπ.map e.symm) with h | h
      · refine .inl ((Submodule.eq_bot_iff _).2 fun x hx => ?_)
        have h1 := LinearMap.congr_fun (e.symm.map_eq_zero_iff.1 h) x
        rwa [show π x = x from congrArg Subtype.val
          (Submodule.projectionOnto_apply_left hpq ⟨x, hx⟩)] at h1
      · refine .inr ((Submodule.eq_bot_iff _).2 fun x hx => ?_)
        have h1 := LinearMap.congr_fun (e.symm.map_eq_one_iff.1 h) x
        rw [show π x = 0 from congrArg Subtype.val
          (Submodule.projectionOnto_apply_right hpq ⟨x, hx⟩)] at h1
        exact h1.symm
  · intro hT
    have := hT.1
    have : Nontrivial (End T) := e.toEquiv.nontrivial
    refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun f => ?_
    refine (hT.bijective_or_isNilpotent (k := k) (e f)).imp (fun hb => ?_) fun hn => ?_
    · exact (MulEquiv.isUnit_map e).1 ((Module.End.isUnit_iff _).2 hb)
    · exact IsNilpotent.isUnit_one_sub (by simpa using hn.map e.symm)

/-- A linear equivalence of tilting modules over the algebra is an isomorphism. -/
def isoOfLinearEquiv {T T' : (tiltingModules D ζ).FullSubcategory}
    (e : T.obj ≃ₗ[LusztigSpecialisation D ζ] T'.obj) : T ≅ T' :=
  ObjectProperty.isoMk _ (FinDimModule.isoMk (e.restrictScalars k).toFGModuleCatIso fun a =>
    LinearMap.ext fun x => e.map_smul a x)

/-- Any two `T(n)` are isomorphic in the category of tilting modules. -/
theorem exists_iso_of_isHighestWeightTilting (hD : D.IsFiniteType) {n : I → ℕ}
    {T T' : (tiltingModules D ζ).FullSubcategory} (h : IsHighestWeightTilting D ζ T.obj n)
    (h' : IsHighestWeightTilting D ζ T'.obj n) : Nonempty (T' ≅ T) :=
  (h'.nonempty_linearEquiv hD T'.property.1 T.property.1 h).map isoOfLinearEquiv

/-- Isomorphic tilting modules have the same highest weight. -/
theorem eq_of_iso_of_isHighestWeightTilting (hD : D.IsFiniteType) {n n' : I → ℕ}
    {T T' : (tiltingModules D ζ).FullSubcategory} (h : IsHighestWeightTilting D ζ T.obj n)
    (h' : IsHighestWeightTilting D ζ T'.obj n') (e : T ≅ T') : n = n' := by
  have aux : ∀ {T T' : (tiltingModules D ζ).FullSubcategory} (e : T ≅ T') {μ : I → ℤ},
      weightSpace D ζ T.obj μ ≠ ⊥ → weightSpace D ζ T'.obj μ ≠ ⊥ := by
    intro T T' e μ hμ
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 hμ
    let f : T.obj →ₗ[LusztigSpecialisation D ζ] T'.obj :=
      { e.hom.hom.hom.hom.hom with map_smul' := FinDimModule.comm_apply e.hom.hom }
    refine (Submodule.ne_bot_iff _).2 ⟨f x, map_mem_weightSpace f hx, fun h0 => hx0 ?_⟩
    have h1 := congrArg (e.inv.hom.hom.hom.hom) h0
    rwa [map_zero, show e.inv.hom.hom.hom.hom (f x) = x from
      LinearMap.congr_fun (congrArg (fun m => m.hom.hom.hom.hom) e.hom_inv_id) x] at h1
  obtain ⟨a, ha, ea⟩ := h'.2.2.2.2 _ (aux e h.2.2.2.1)
  obtain ⟨b, hb, eb⟩ := h.2.2.2.2 _ (aux e.symm h'.2.2.2.1)
  have h0 : a + b = 0 := hD.rootHom_injective (by
    rw [map_add, map_zero]
    linear_combination (norm := module) (-1 : ℤ) • (ea + eb))
  have ha0 : a = 0 := le_antisymm (h0 ▸ le_add_of_nonneg_right hb) ha
  rw [ha0, map_zero, add_zero] at ea
  funext i
  exact_mod_cast (congrFun ea i).symm

variable [IsAlgClosed k]

/-- If the `T(n)` with `n` in a finite set `A` exist and have non-zero dimension and the
indecomposable tilting modules with a maximal weight outside `A` have dimension zero, then the
classes of the `T(n)`, `n` in `A`, split the quotient of tilting modules by negligible
morphisms. -/
theorem exists_isSplittingFamily_tiltingQuotient (hD : D.IsFiniteType)
    [(tiltingModules D ζ).IsMonoidal] [IsClosedUnderRightDuals (tiltingModules D ζ)]
    (A : Set (I → ℕ)) :
    letI := FinDimModule.pivotalCategory (isPivotalElement_pivotalElement (k := k) (ζ := ζ) hD)
    letI := DualClosed.rightRigidCategory (tiltingModules D ζ)
    letI := DualClosed.pivotalCategory (tiltingModules D ζ)
    (∀ n ∈ A, ∃ T : (tiltingModules D ζ).FullSubcategory, IsHighestWeightTilting D ζ T.obj n) →
    (∀ n ∈ A, ∀ T : (tiltingModules D ζ).FullSubcategory,
      IsHighestWeightTilting D ζ T.obj n → catDim T ≠ 0) →
    (∀ (n : I → ℕ) (T : (tiltingModules D ζ).FullSubcategory),
      IsIndecomposableModule (LusztigSpecialisation D ζ) T.obj →
      IsMaximalWeight D ζ T.obj (fun i => (n i : ℤ)) → n ∉ A → catDim T = 0) →
    ∃ T : A → (tiltingModules D ζ).FullSubcategory,
      (∀ a : A, IsHighestWeightTilting D ζ (T a).obj (a : I → ℕ)) ∧
      IsSplittingFamily k fun a =>
        (NegligibleQuotient.functor (tiltingModules D ζ).FullSubcategory).obj (T a) := by
  let := FinDimModule.pivotalCategory (isPivotalElement_pivotalElement (k := k) (ζ := ζ) hD)
  let := DualClosed.rightRigidCategory (tiltingModules D ζ)
  let := DualClosed.pivotalCategory (tiltingModules D ζ)
  intro hex hne hzero
  have := tiltingModules_isStableUnderRetracts (ζ := ζ) hD
  choose T hT using fun a : A => hex a a.2
  refine ⟨T, hT, isSplittingFamily_typeOneQuotient _ hD (fun _ h => h.1) T
    (fun a => (isLocalRing_end_iff_isIndecomposableModule _).2 (hT a).2.1)
    (fun a => hne a a.2 _ (hT a)) (fun a b hab => ⟨fun e => hab (Subtype.ext
      (eq_of_iso_of_isHighestWeightTilting hD (hT a) (hT b) e))⟩) fun Q hQ hQ0 => ?_⟩
  have hQi := (isLocalRing_end_iff_isIndecomposableModule Q).1 hQ
  have := hQi.1
  obtain ⟨μ, hμ⟩ := Q.property.1.exists_weight_ne_bot
  obtain ⟨l, hl, -⟩ := exists_isMaximalWeight hD hμ
  obtain ⟨n, rfl⟩ := hl.exists_natCast
  by_cases hn : n ∈ A
  · exact ⟨⟨n, hn⟩, ((hT ⟨n, hn⟩).nonempty_linearEquiv_of_isMaximalWeight hD
      (T ⟨n, hn⟩).property.1 Q.property.1 Q.property.2 hQi hl).map isoOfLinearEquiv⟩
  · exact absurd (hzero n Q hQi hl hn) hQ0

end Canon.LusztigSpecialisation

end
