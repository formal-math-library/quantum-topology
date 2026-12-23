import Canon.Other.Proofs.Lemmas.Category.LocalDecomposition
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylTopWeight
import Mathlib.LinearAlgebra.Projection

/-!
# Classification of indecomposable tilting modules

Maps into modules with dual Weyl filtrations extend over quotients with Weyl filtrations. An
endomorphism of an indecomposable module of finite dimension is bijective or nilpotent, so two
indecomposable tilting modules with a common maximal weight are isomorphic, and a tilting module
with greatest weight `n` has a direct summand which is the indecomposable one of highest weight
`n`.

## Main statements

* `Canon.LusztigSpecialisation.exists_extension`
* `Canon.IsIndecomposableModule.bijective_or_isNilpotent`
* `Canon.LusztigSpecialisation.IsTilting.of_isCompl`: summands of tilting modules are tilting.
* `Canon.LusztigSpecialisation.IsHighestWeightTilting.nonempty_linearEquiv`: uniqueness of `T(n)`.
* `Canon.LusztigSpecialisation.exists_isHighestWeightTilting_summand`
-/

noncomputable section

open Module CategoryTheory

namespace Canon

/-- An endomorphism of an indecomposable finite-dimensional module is bijective or nilpotent. -/
theorem IsIndecomposableModule.bijective_or_isNilpotent {k R V : Type*} [Field k] [Ring R]
    [Algebra k R] [AddCommGroup V] [Module k V] [Module R V] [IsScalarTower k R V]
    [FiniteDimensional k V] (hV : IsIndecomposableModule R V) (φ : Module.End R V) :
    Function.Bijective φ ∨ IsNilpotent φ := by
  have : SMulCommClass R k V := IsScalarTower.to_smulCommClass'
  have : FiniteDimensional k (Module.End R V) := Module.Finite.of_injective
    (LinearMap.restrictScalarsₗ k R V V k) (LinearMap.restrictScalars_injective k)
  refine (isUnit_or_isNilpotent (k := k) (fun e he => ?_) φ).imp_left
    (Module.End.isUnit_iff φ).1
  rcases hV.2 _ _ (LinearMap.IsIdempotentElem.isCompl he) with h | h
  · exact .inl (LinearMap.range_eq_bot.1 h)
  · refine .inr (LinearMap.ext fun x => LinearMap.ker_eq_bot.1 h ?_)
    exact LinearMap.congr_fun he x

namespace LusztigSpecialisation

section

variable {I : Type*} {D : CartanDatum I} {k : Type*} [Field k] [CharZero k] {ζ : kˣ}
  {V : Type*} [AddCommGroup V] [Module k V] [Module (LusztigSpecialisation D ζ) V]
  [IsScalarTower k (LusztigSpecialisation D ζ) V]

/-- The image of a module of type 1 lies in the span of the weight spaces. -/
lemma IsTypeOne.map_mem_iSup (hV : IsTypeOne D ζ V) {W : Type*} [AddCommGroup W] [Module k W]
    [Module (LusztigSpecialisation D ζ) W] [IsScalarTower k (LusztigSpecialisation D ζ) W]
    (f : V →ₗ[LusztigSpecialisation D ζ] W) (v : V) : f v ∈ ⨆ ρ, weightSpace D ζ W ρ := by
  have hv : v ∈ ⨆ ρ, weightSpace D ζ V ρ := by
    rw [show ⨆ ρ, weightSpace D ζ V ρ = ⊤ from hV]; trivial
  induction hv using Submodule.iSup_induction' with
  | mem ρ v hv => exact Submodule.mem_iSup_of_mem ρ (map_mem_weightSpace f hv)
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb

/-- A product of modules of type 1 is of type 1. -/
lemma IsTypeOne.prod (hV : IsTypeOne D ζ V) {W : Type*} [AddCommGroup W] [Module k W]
    [Module (LusztigSpecialisation D ζ) W] [IsScalarTower k (LusztigSpecialisation D ζ) W]
    (hW : IsTypeOne D ζ W) : IsTypeOne D ζ (V × W) := by
  refine eq_top_iff.2 fun x _ => ?_
  rw [show x = LinearMap.inl (LusztigSpecialisation D ζ) V W x.1 +
    LinearMap.inr (LusztigSpecialisation D ζ) V W x.2 by simp]
  exact add_mem (hV.map_mem_iSup _ _) (hW.map_mem_iSup _ _)

/-- In complementary submodules one of the two has each weight of the module. -/
lemma weightSpace_ne_bot_of_isCompl {p q : Submodule (LusztigSpecialisation D ζ) V}
    (h : IsCompl p q) {μ : I → ℤ} (hμ : weightSpace D ζ V μ ≠ ⊥) :
    weightSpace D ζ p μ ≠ ⊥ ∨ weightSpace D ζ q μ ≠ ⊥ := by
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hμ
  by_contra! hb
  have h1 := map_mem_weightSpace (p.projectionOnto q h) hv
  have h2 := map_mem_weightSpace (q.projectionOnto p h.symm) hv
  rw [hb.1, Submodule.mem_bot, Submodule.projectionOnto_apply_eq_zero_iff] at h1
  rw [hb.2, Submodule.mem_bot, Submodule.projectionOnto_apply_eq_zero_iff] at h2
  exact hv0 (Submodule.disjoint_def.1 h.disjoint v h2 h1)

/-- A weight of a module lies in an indecomposable direct summand. -/
theorem exists_isCompl_isIndecomposableModule [FiniteDimensional k V] {μ : I → ℤ}
    (hμ : weightSpace D ζ V μ ≠ ⊥) :
    ∃ p q : Submodule (LusztigSpecialisation D ζ) V, IsCompl p q ∧
      IsIndecomposableModule (LusztigSpecialisation D ζ) p ∧ weightSpace D ζ p μ ≠ ⊥ := by
  let S : Set (Submodule (LusztigSpecialisation D ζ) V) :=
    {p | (∃ q, IsCompl p q) ∧ weightSpace D ζ p μ ≠ ⊥}
  have hS : S.Nonempty := by
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hμ
    exact ⟨⊤, ⟨⊥, isCompl_top_bot⟩, (Submodule.ne_bot_iff _).2
      ⟨⟨v, trivial⟩, (mem_weightSpace_submodule ⊤).2 hv, fun e => hv0 (congrArg Subtype.val e)⟩⟩
  have : IsArtinian (LusztigSpecialisation D ζ) V := isArtinian_of_tower k inferInstance
  obtain ⟨p, ⟨⟨q, hpq⟩, hp⟩, hmin⟩ := IsArtinian.set_has_minimal S hS
  refine ⟨p, q, hpq, ⟨?_, fun a b hab => ?_⟩, hp⟩
  · obtain ⟨x, -, hx⟩ := (Submodule.ne_bot_iff _).1 hp
    exact nontrivial_of_ne x 0 hx
  by_contra! hne
  have hlt : ∀ a b : Submodule (LusztigSpecialisation D ζ) p, IsCompl a b → b ≠ ⊥ →
      weightSpace D ζ a μ = ⊥ := by
    intro a b hab hb
    by_contra ha
    have hle : a.map p.subtype < p := by
      refine lt_of_le_of_ne (Submodule.map_subtype_le p a) fun e => hb ?_
      rw [← hab.symm.inf_eq_bot, inf_eq_left.2]
      intro x _
      obtain ⟨y, hy, hyx⟩ := e.ge x.2
      rwa [← Subtype.ext hyx]
    refine hmin (a.map p.subtype) ⟨⟨b.map p.subtype ⊔ q, ?_, ?_⟩, ?_⟩ hle
    · have hd : Disjoint (a.map p.subtype) (b.map p.subtype) :=
        Submodule.disjoint_map p.injective_subtype hab.disjoint
      refine hd.disjoint_sup_right_of_disjoint_sup_left ?_
      rw [← Submodule.map_sup, hab.sup_eq_top, Submodule.map_subtype_top]
      exact hpq.disjoint
    · rw [codisjoint_iff, ← sup_assoc, ← Submodule.map_sup, hab.sup_eq_top,
        Submodule.map_subtype_top, hpq.sup_eq_top]
    · obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 ha
      let e := Submodule.equivMapOfInjective p.subtype p.injective_subtype a
      exact (Submodule.ne_bot_iff _).2 ⟨e x, map_mem_weightSpace e.toLinearMap hx,
        fun h => hx0 (e.map_eq_zero_iff.1 h)⟩
  rcases weightSpace_ne_bot_of_isCompl hab hp with h | h
  · exact h (hlt a b hab hne.2)
  · exact h (hlt b a hab.symm hne.1)

end

universe u

variable {I : Type} {D : CartanDatum I} {k : Type u} [Field k] [CharZero k] {ζ : kˣ}

/-- A map into a module with a dual Weyl filtration extends along an injection whose cokernel has
a Weyl filtration. -/
theorem exists_extension (hD : D.IsFiniteType) {A V W : Type u} [AddCommGroup A]
    [Module (LusztigSpecialisation D ζ) A] [AddCommGroup V] [Module k V]
    [Module (LusztigSpecialisation D ζ) V] [IsScalarTower k (LusztigSpecialisation D ζ) V]
    [FiniteDimensional k V] [AddCommGroup W] [Module k W] [Module (LusztigSpecialisation D ζ) W]
    [IsScalarTower k (LusztigSpecialisation D ζ) W] [FiniteDimensional k W]
    (hV : IsTypeOne D ζ V) (hW : IsTypeOne D ζ W) {f : A →ₗ[LusztigSpecialisation D ζ] V}
    (hf : Function.Injective f) (hfQ : HasWeylFiltration D ζ (V ⧸ LinearMap.range f))
    (hWd : HasDualWeylFiltration D ζ W) (h : A →ₗ[LusztigSpecialisation D ζ] W) :
    ∃ h' : V →ₗ[LusztigSpecialisation D ζ] W, h' ∘ₗ f = h := by
  -- the pushout
  let R := LinearMap.range ((-h).prod f)
  let g : ((W × V) ⧸ R) →ₗ[LusztigSpecialisation D ζ] V ⧸ LinearMap.range f :=
    R.liftQ ((LinearMap.range f).mkQ ∘ₗ LinearMap.snd _ W V) (by
      rintro _ ⟨a, rfl⟩
      exact (Submodule.Quotient.mk_eq_zero _).2 ⟨a, rfl⟩)
  have hg : Function.Surjective g := fun x => by
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ x
    exact ⟨R.mkQ (0, v), rfl⟩
  let ι : W →ₗ[LusztigSpecialisation D ζ] (W × V) ⧸ R := R.mkQ ∘ₗ LinearMap.inl _ W V
  have hι : Function.Injective ι := (injective_iff_map_eq_zero _).2 fun w hw => by
    obtain ⟨a, ha⟩ := (Submodule.Quotient.mk_eq_zero R).1 hw
    obtain ⟨ha1, ha2⟩ := Prod.mk.inj (show ((-h) a, f a) = (w, 0) from ha)
    rw [← ha1, hf (ha2.trans f.map_zero.symm), map_zero]
  have hker : LinearMap.range ι = LinearMap.ker g := by
    refine le_antisymm ?_ fun x hx => ?_
    · rintro _ ⟨w, rfl⟩
      exact (Submodule.Quotient.mk_eq_zero _).2 (zero_mem _)
    obtain ⟨⟨w, v⟩, rfl⟩ := R.mkQ_surjective x
    obtain ⟨a, ha⟩ := (Submodule.Quotient.mk_eq_zero _).1 (show Submodule.Quotient.mk v = 0 from hx)
    refine ⟨w + h a, (Submodule.Quotient.eq R).2 ⟨-a, ?_⟩⟩
    simp [ha]
  have : FiniteDimensional k ((W × V) ⧸ R) :=
    Module.Finite.of_surjective (R.mkQ.restrictScalars k) R.mkQ_surjective
  obtain ⟨s, hs⟩ := exists_section hD ((hW.prod hV).of_surjective R.mkQ_surjective) hg hfQ
    (hker ▸ hWd.of_linearEquiv (LinearEquiv.ofInjective ι hι))
  let r : ((W × V) ⧸ R) →ₗ[LusztigSpecialisation D ζ] W :=
    (LinearEquiv.ofInjective ι hι).symm.toLinearMap ∘ₗ
      LinearMap.codRestrict (LinearMap.range ι) (LinearMap.id - s ∘ₗ g) fun x => by
        rw [hker, LinearMap.mem_ker]
        simp [show g (s (g x)) = g x from LinearMap.congr_fun hs (g x)]
  have hr : ∀ w, r (ι w) = w := fun w => by
    refine (LinearEquiv.symm_apply_eq _).2 (Subtype.ext ?_)
    have h0 : g (ι w) = 0 := hker.le ⟨w, rfl⟩
    simp [h0]
  refine ⟨r ∘ₗ R.mkQ ∘ₗ LinearMap.inr _ W V, LinearMap.ext fun a => ?_⟩
  have e : R.mkQ (0, f a) = ι (h a) := (Submodule.Quotient.eq R).2 ⟨a, by simp⟩
  show r (R.mkQ (0, f a)) = h a
  rw [e, hr]

variable (hD : D.IsFiniteType)
include hD

/-- A direct summand of a module with a dual Weyl filtration has a dual Weyl filtration. -/
theorem HasDualWeylFiltration.of_retraction {V A : Type u} [AddCommGroup V] [Module k V]
    [Module (LusztigSpecialisation D ζ) V] [IsScalarTower k (LusztigSpecialisation D ζ) V]
    [FiniteDimensional k V] [AddCommGroup A] [Module k A] [Module (LusztigSpecialisation D ζ) A]
    [IsScalarTower k (LusztigSpecialisation D ζ) A] [FiniteDimensional k A]
    (hV : IsTypeOne D ζ V) (hW : HasDualWeylFiltration D ζ V)
    {ι : A →ₗ[LusztigSpecialisation D ζ] V} {π : V →ₗ[LusztigSpecialisation D ζ] A}
    (h : π ∘ₗ ι = LinearMap.id) : HasDualWeylFiltration D ζ A := by
  have := hD.1
  have hg := isPivotalElement_pivotalElement (ζ := ζ) hD
  have hfin : ∀ n, Module.Finite k (WeylModule D ζ n) := fun n => finiteDimensional_weylModule hD
  let X : FinDimModule k (LusztigSpecialisation D ζ) :=
    FinDimModule.of k (LusztigSpecialisation D ζ) A
  let Y : FinDimModule k (LusztigSpecialisation D ζ) :=
    FinDimModule.of k (LusztigSpecialisation D ζ) V
  let dual : ∀ {X Y : FinDimModule k (LusztigSpecialisation D ζ)},
      (X →ₗ[LusztigSpecialisation D ζ] Y) →
      ((Yᘁ : FinDimModule k (LusztigSpecialisation D ζ)) →ₗ[LusztigSpecialisation D ζ]
        (Xᘁ : FinDimModule k (LusztigSpecialisation D ζ))) := fun {X Y} f =>
    { toFun := fun φ => (f.restrictScalars k).dualMap φ
      map_add' := fun φ ψ => map_add _ φ ψ
      map_smul' := fun a φ => LinearMap.ext fun x => by
        show DFunLike.coe (F := Module.Dual k Y) φ (HopfAlgebra.antipode k a • f x) =
          DFunLike.coe (F := Module.Dual k Y) φ (f (HopfAlgebra.antipode k a • x))
        rw [map_smul] }
  refine (hasWeylFiltration_rightDual_iff (X := X) hg hfin).1 ?_
  refine ((hasWeylFiltration_rightDual_iff (X := Y) hg hfin).2 hW).of_retraction hD
    (isTypeOne_rightDual (X := Y) hV) (ι := dual (X := Y) (Y := X) π) (π := dual (X := X)
      (Y := Y) ι) ?_
  refine LinearMap.ext fun φ => LinearMap.ext fun x => ?_
  exact congrArg (DFunLike.coe (F := Module.Dual k A) φ) (LinearMap.congr_fun h x)

variable {V : Type u} [AddCommGroup V] [Module k V] [Module (LusztigSpecialisation D ζ) V]
  [IsScalarTower k (LusztigSpecialisation D ζ) V] [FiniteDimensional k V]

/-- A direct summand of a tilting module is tilting. -/
theorem IsTilting.of_retraction {A : Type u} [AddCommGroup A] [Module k A]
    [Module (LusztigSpecialisation D ζ) A] [IsScalarTower k (LusztigSpecialisation D ζ) A]
    [FiniteDimensional k A] (hV : IsTypeOne D ζ V) (hT : IsTilting D ζ V)
    {ι : A →ₗ[LusztigSpecialisation D ζ] V} {π : V →ₗ[LusztigSpecialisation D ζ] A}
    (h : π ∘ₗ ι = LinearMap.id) : IsTilting D ζ A :=
  ⟨hT.1.of_retraction hD hV h, hT.2.of_retraction hD hV h⟩

/-- Complementary submodules of a tilting module are tilting. -/
theorem IsTilting.of_isCompl (hV : IsTypeOne D ζ V) (hT : IsTilting D ζ V)
    {p q : Submodule (LusztigSpecialisation D ζ) V} (h : IsCompl p q) : IsTilting D ζ p :=
  have : FiniteDimensional k p :=
    Module.Finite.of_injective (p.subtype.restrictScalars k) p.injective_subtype
  hT.of_retraction hD hV (ι := p.subtype) (π := p.projectionOnto q h)
    (LinearMap.ext fun x => Submodule.projectionOnto_apply_left h x)

variable {W : Type u} [AddCommGroup W] [Module k W] [Module (LusztigSpecialisation D ζ) W]
  [IsScalarTower k (LusztigSpecialisation D ζ) W] [FiniteDimensional k W]

/-- Indecomposable tilting modules with a common maximal weight are isomorphic. -/
theorem nonempty_linearEquiv_of_isMaximalWeight (hV : IsTypeOne D ζ V) (hW : IsTypeOne D ζ W)
    (hVT : IsTilting D ζ V) (hWT : IsTilting D ζ W)
    (hVi : IsIndecomposableModule (LusztigSpecialisation D ζ) V)
    (hWi : IsIndecomposableModule (LusztigSpecialisation D ζ) W) {n : I → ℕ}
    (hVn : IsMaximalWeight D ζ V fun i => (n i : ℤ))
    (hWn : IsMaximalWeight D ζ W fun i => (n i : ℤ)) :
    Nonempty (V ≃ₗ[LusztigSpecialisation D ζ] W) := by
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hVn.1
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).1 hWn.1
  obtain ⟨f, hfv, hf, hfQ⟩ := exists_weylModuleHom_of_isMaximalWeight hD hV hVT.1 hVn hv hv0
  obtain ⟨g, hgw, hg, hgQ⟩ := exists_weylModuleHom_of_isMaximalWeight hD hW hWT.1 hWn hw hw0
  obtain ⟨α, hα⟩ := exists_extension hD hV hW hf hfQ hWT.2 g
  obtain ⟨β, hβ⟩ := exists_extension hD hW hV hg hgQ hVT.2 f
  have hαv : α v = w := by rw [← hfv, ← hgw, ← hα]; rfl
  have hβw : β w = v := by rw [← hfv, ← hgw, ← hβ]; rfl
  have key : ∀ {U : Type u} [AddCommGroup U] [Module k U] [Module (LusztigSpecialisation D ζ) U]
      [IsScalarTower k (LusztigSpecialisation D ζ) U] [FiniteDimensional k U],
      IsIndecomposableModule (LusztigSpecialisation D ζ) U →
      ∀ (φ : Module.End (LusztigSpecialisation D ζ) U) (u : U), φ u = u → u ≠ 0 →
        Function.Bijective φ := by
    intro U _ _ _ _ _ hU φ u hu hu0
    refine (hU.bijective_or_isNilpotent (k := k) φ).resolve_right fun ⟨m, hm⟩ => hu0 ?_
    have : ∀ j : ℕ, (φ ^ j) u = u := fun j => by
      induction j with
      | zero => rfl
      | succ j ih => rw [pow_succ, Module.End.mul_apply, hu, ih]
    rw [← this m, hm, LinearMap.zero_apply]
  have h1 := key hVi (β ∘ₗ α) v (by simp [hαv, hβw]) hv0
  have h2 := key hWi (α ∘ₗ β) w (by simp [hαv, hβw]) hw0
  exact ⟨LinearEquiv.ofBijective α
    ⟨Function.Injective.of_comp (f := β) h1.1, Function.Surjective.of_comp (g := β) h2.2⟩⟩

/-- There is at most one indecomposable tilting module of highest weight `n` of type 1. -/
theorem IsHighestWeightTilting.nonempty_linearEquiv (hV : IsTypeOne D ζ V) (hW : IsTypeOne D ζ W)
    {n : I → ℕ} (hVn : IsHighestWeightTilting D ζ V n) (hWn : IsHighestWeightTilting D ζ W n) :
    Nonempty (V ≃ₗ[LusztigSpecialisation D ζ] W) :=
  nonempty_linearEquiv_of_isMaximalWeight hD hV hW hVn.1 hWn.1 hVn.2.1 hWn.2.1
    hVn.2.2.isMaximalWeight hWn.2.2.isMaximalWeight

/-- An indecomposable tilting module with maximal weight `n` is isomorphic to any `T(n)`. -/
theorem IsHighestWeightTilting.nonempty_linearEquiv_of_isMaximalWeight {n : I → ℕ}
    (hWn : IsHighestWeightTilting D ζ W n) (hW : IsTypeOne D ζ W) (hV : IsTypeOne D ζ V)
    (hVT : IsTilting D ζ V) (hVi : IsIndecomposableModule (LusztigSpecialisation D ζ) V)
    (hVn : IsMaximalWeight D ζ V fun i => (n i : ℤ)) :
    Nonempty (V ≃ₗ[LusztigSpecialisation D ζ] W) :=
  LusztigSpecialisation.nonempty_linearEquiv_of_isMaximalWeight hD hV hW hVT hWn.1 hVi hWn.2.1
    hVn hWn.2.2.isMaximalWeight

/-- A tilting module with greatest weight `n` has `T(n)` as a direct summand. -/
theorem exists_isHighestWeightTilting_summand (hV : IsTypeOne D ζ V) (hT : IsTilting D ζ V)
    {n : I → ℕ} (hn : IsGreatestWeight D ζ V fun i => (n i : ℤ)) :
    ∃ p q : Submodule (LusztigSpecialisation D ζ) V,
      IsCompl p q ∧ IsHighestWeightTilting D ζ p n := by
  obtain ⟨p, q, hpq, hind, hp⟩ := exists_isCompl_isIndecomposableModule (k := k) hn.2.1
  refine ⟨p, q, hpq, hT.of_isCompl hD hV hpq, hind, hn.1, hp, fun μ hμ => hn.2.2 μ ?_⟩
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 hμ
  exact (Submodule.ne_bot_iff _).2 ⟨x, (mem_weightSpace_submodule p).1 hx,
    fun h => hx0 (Subtype.ext h)⟩

end LusztigSpecialisation

end Canon
