import Canon.AlgebraicGeometry.AlgebraicCycle.KTheory.Sanity
import Canon.RepresentationTheory.Smooth.WeightedOrbitalIntegral.Toric
import Canon.AlgebraicGeometry.AbelianVariety.Basic
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod

noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite AlgebraicGeometry CartesianMonoidalCategory

namespace RootPairing

variable {ι M N : Type} [AddCommGroup M] [AddCommGroup N] (P : RootPairing ι ℤ M N) (L : Set ι)

/-- `Z_A` is trivial: for `M = A` the lattice `X_*(A_M)` is all of `Λ_A = X_*(A)`.
Catalogue: nt-def-the-finite-abelian-group-z-m-sanity-1. -/
theorem dualDerivedCenter_empty_subsingleton : Subsingleton (P.dualDerivedCenter ∅) := by
  refine ⟨fun f g => MonoidHom.ext fun x => ?_⟩
  obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (Multiplicative.toAdd x)
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  have hz : z ∈ P.rootVanishingSubspace ∅ := by
    simp only [RootPairing.rootVanishingSubspace, Set.mem_empty_iff_false, not_false_eq_true,
      iInf_neg, iInf_top, Submodule.mem_top]
  have h0 : Multiplicative.toAdd x = 0 := by
    rw [← hy]
    exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_map_of_mem hz)
  rw [toAdd_eq_zero.1 h0, map_one, map_one]

/-- `Z_M ↪ Z(M̂) = Hom(Λ_M, ℂ^×)`: restriction along `Λ_M ↠ Λ_M/X_*(A_M)` is injective.
Catalogue: nt-def-the-finite-abelian-group-z-m-sanity-2. -/
theorem dualDerivedCenter_comp_injective : Function.Injective fun f : P.dualDerivedCenter L =>
    f.comp (AddMonoidHom.toMultiplicative ((P.rootVanishingSubspace L).map
      (Submodule.span ℤ (P.coroot '' L)).mkQ).mkQ.toAddMonoidHom) := by
  intro f g h
  refine MonoidHom.ext fun x => ?_
  obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (Multiplicative.toAdd x)
  have := DFunLike.congr_fun h (Multiplicative.ofAdd y)
  rw [show x = Multiplicative.ofAdd (Submodule.Quotient.mk y) by rw [hy]; rfl]
  exact this

variable [Module.Free ℤ (P.leviCorootKernel L)] [Module.Finite ℤ (P.leviCorootKernel L)]

/-- The cone of the empty root set is the whole space `X_*(Z(M̂)/Z(Ĝ))_ℝ`.
Catalogue: nt-con-toric-variety-associated-to-the-weyl-fan-sanity-1. -/
theorem leviWeylCone_empty : P.leviWeylCone L ∅ = ⊤ := by
  simp only [RootPairing.leviWeylCone, Set.image_empty, PointedCone.dual_empty]

/-- Larger parabolics have smaller cones (`P = G` gives the vertex, Borels the chambers).
Catalogue: nt-con-toric-variety-associated-to-the-weyl-fan-sanity-2. -/
theorem leviWeylCone_anti {Ψ Ψ' : Set ι} (h : Ψ ⊆ Ψ') :
    P.leviWeylCone L Ψ' ≤ P.leviWeylCone L Ψ := fun _ hv =>
  PointedCone.mem_dual.2 fun _ hx => PointedCone.mem_dual.1 hv (Set.image_mono h hx)

/-- Sign convention: on the cone of `Ψ` every coroot `α^∨`, `α ∈ Ψ`, is non-negative.
Catalogue: nt-con-toric-variety-associated-to-the-weyl-fan-sanity-3. -/
theorem nonneg_of_mem_leviWeylCone {Ψ : Set ι} {v} (hv : v ∈ P.leviWeylCone L Ψ) {i : ι}
    (hi : i ∈ Ψ) : 0 ≤ PointedCone.dualPairing (Module.Dual.eval ℤ _ (P.leviCoroot L i)) v :=
  PointedCone.mem_dual.1 hv ⟨i, hi, rfl⟩

/-- `X^*(Z(M̂)/Z(Ĝ)) → X^*(Z(M̂))` is the inclusion `Λ_M^0 ⊆ Λ_M` (not its negative).
Catalogue: nt-con-the-toric-variety-y-m-for-a-general-split-group-g-via-g0-sanity-1. -/
theorem leviCenterCharacterMap_eval (k : P.leviCorootKernel L) :
    P.leviCenterCharacterMap L (Module.Dual.eval ℤ _ k) = k :=
  congrArg Subtype.val ((Module.evalEquiv ℤ (P.leviCorootKernel L)).symm_apply_apply k)

/-- `Z(M̂) → Z(M̂)/Z(Ĝ)` is surjective: its character map is injective.
Catalogue: nt-con-the-toric-variety-y-m-for-a-general-split-group-g-via-g0-sanity-2. -/
theorem leviCenterCharacterMap_injective : Function.Injective (P.leviCenterCharacterMap L) :=
  Subtype.val_injective.comp (LinearEquiv.injective _)

omit [Module.Free ℤ (P.leviCorootKernel L)] [Module.Finite ℤ (P.leviCorootKernel L)] in
/-- The coroots of `M` vanish in `Λ_M^0`: `α_i^∨ = 0` for `i ∈ L`, so the Weyl cones of `Y_M` are
read in `X_*(Z(M̂)/Z(Ĝ))_ℝ`.
Catalogue: nt-con-the-toric-variety-y-m-for-z-m-z-adjoint-case-sanity-3. -/
theorem leviCoroot_of_mem {i : ι} (hi : i ∈ L) : P.leviCoroot L i = 0 :=
  Subtype.ext ((Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨i, hi, rfl⟩))

/-- Adding the roots of `M` does not change a cone of `Y_M`: `σ_{Ψ ∪ L} = σ_Ψ`.
Catalogue: nt-con-the-toric-variety-y-m-for-z-m-z-adjoint-case-sanity-4. -/
theorem leviWeylCone_union_self (Ψ : Set ι) : P.leviWeylCone L (Ψ ∪ L) = P.leviWeylCone L Ψ := by
  refine le_antisymm (P.leviWeylCone_anti L Set.subset_union_left) fun v hv => ?_
  refine PointedCone.mem_dual.2 ?_
  rintro _ ⟨i, hi | hi, rfl⟩
  · exact PointedCone.mem_dual.1 hv ⟨i, hi, rfl⟩
  · change 0 ≤ PointedCone.dualPairing (Module.Dual.eval ℤ _ (P.leviCoroot L i)) v
    rw [P.leviCoroot_of_mem L hi, map_zero, PointedCone.dualPairing, LinearMap.baseChange_zero,
      LinearMap.comp_zero, LinearMap.zero_apply]

omit [Module.Free ℤ (P.leviCorootKernel L)] [Module.Finite ℤ (P.leviCorootKernel L)] in
/-- Characters are distinct: `n ↦ χ^n` is injective on `Λ_M` (so `x_Ψ` is unique when it exists).
Catalogue: nt-con-fixed-point-characters-of-an-equivariant-line-bundle-on-v-sanity-2. -/
theorem leviCharacter_injective : Function.Injective (P.leviCharacter L) := by
  intro a b h
  have h' := (ConcreteCategory.injective_of_mono_of_preservesPullback (Scheme.ΓSpecIso _).inv) h
  exact AddMonoidAlgebra.single_left_injective (one_ne_zero (α := ℂ)) h'

variable {P L} (F : P.LeviWeylFan L)

/-- Every cone of the fan of `Y_M` is the cone of a parabolic `Q ⊇ M` (`Q ∈ F(M)`).
Catalogue: nt-con-the-toric-variety-y-m-for-z-m-z-adjoint-case-sanity-1. -/
theorem LeviWeylFan.exists_of_mem_cones {σ} (hσ : σ ∈ F.cones) :
    ∃ Ψ, (∃ b : P.Base, b.IsParabolicRootSet Ψ) ∧ L ⊆ Ψ ∧ σ = P.leviWeylCone L Ψ := by
  have h : σ ∈ (F.cones : Set _) := hσ
  rw [F.cones_eq] at h
  obtain ⟨Ψ, ⟨hb, hL⟩, rfl⟩ := h
  exact ⟨Ψ, hb, hL, rfl⟩

/-- Every parabolic `Q ⊇ M` contributes its cone to the fan of `Y_M`.
Catalogue: nt-con-the-toric-variety-y-m-for-z-m-z-adjoint-case-sanity-2. -/
theorem LeviWeylFan.leviWeylCone_mem_cones {Ψ : Set ι} (hb : ∃ b : P.Base, b.IsParabolicRootSet Ψ)
    (hL : L ⊆ Ψ) : P.leviWeylCone L Ψ ∈ F.cones := by
  have h : P.leviWeylCone L Ψ ∈ (F.cones : Set _) := by rw [F.cones_eq]; exact ⟨Ψ, ⟨hb, hL⟩, rfl⟩
  exact h

end RootPairing

namespace RootPairing.LeviWeylFan

variable {ι M N : Type} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  [Module.Free ℤ (P.leviCorootKernel ∅)] [Module.Finite ℤ (P.leviCorootKernel ∅)]
  (F : P.LeviWeylFan ∅) [HasColimit (F.chartDiagram ℂ)]
  [∀ Y : Over (Spec (CommRingCat.of ℂ)), PreservesColimit (F.chartDiagramOver ℂ) (tensorLeft Y)]

/-- Orientation of the `g₂` term: for `g₁ = 1` and `H` trivial on `A ∩ U_{B̄}·K` (so
`H_{B̄}(1) = 0`), `L(1,g₂;µ)` has `x_B = µ_B − H_B(g₂)` (the sign of `H_B(g₂)` is `−`).
Catalogue: nt-con-the-line-bundle-l-g1-g2-on-v-sanity-1. -/
theorem IsWeightLineBundle.hasFixedPointCharacter_one_left
    {E : EquivariantLineBundle (P.leviCenter ∅).X F.toricVariety} {Gp : Type*} [Group Gp]
    {A K : Subgroup Gp} {U : P.Base → Subgroup Gp} {H : A →* Multiplicative N} {μ : N} {g₂ : Gp}
    (hE : F.IsWeightLineBundle E A K U H μ 1 g₂) {b b' : P.Base}
    (hb : ∀ i, b'.IsPos i ↔ ¬ b.IsPos i)
    (hH : ∀ m : A, ∀ u ∈ U b', ∀ k ∈ K, (1 : Gp) = m * u * k → H m = 1) {ν : N}
    (hν : ∃ w ∈ Subgroup.closure (Set.range P.coreflection), w μ = ν)
    (hd : b.IsDominantCocharacter ν) :
    F.HasFixedPointCharacter E {i | b.IsPos i}
      (Submodule.Quotient.mk (ν - Subgroup.harishChandraMap A (U b) K H g₂)) := by
  have h1 : Subgroup.harishChandraMap A (U b') K H 1 = 0 := by
    unfold Subgroup.harishChandraMap
    split_ifs with h
    · obtain ⟨u, hu, k, hk, e⟩ := h.choose_spec
      rw [hH _ u hu k hk e, toAdd_one]
    · rfl
  have := hE b b' hb ν hν hd
  rwa [h1, add_zero] at this

/-- With trivial `H` (all `H_B = 0`) the orthogonal set of `L(g₁,g₂;µ)` is `B ↦ µ_B`.
Catalogue: nt-con-the-line-bundle-l-g1-g2-on-v-sanity-2. -/
theorem isWeightLineBundle_one_iff (E : EquivariantLineBundle (P.leviCenter ∅).X F.toricVariety)
    {Gp : Type*} [Group Gp] (A K : Subgroup Gp) (U : P.Base → Subgroup Gp) (μ : N) (g₁ g₂ : Gp) :
    F.IsWeightLineBundle E A K U 1 μ g₁ g₂ ↔ ∀ b b' : P.Base, (∀ i, b'.IsPos i ↔ ¬ b.IsPos i) →
      ∀ ν : N, (∃ w ∈ Subgroup.closure (Set.range P.coreflection), w μ = ν) →
      b.IsDominantCocharacter ν →
      F.HasFixedPointCharacter E {i | b.IsPos i} (Submodule.Quotient.mk ν) := by
  simp only [RootPairing.LeviWeylFan.IsWeightLineBundle, Subgroup.harishChandraMap, Subtype.exists,
    exists_prop, MonoidHom.one_apply, toAdd_one, dite_eq_ite, ite_self, sub_zero, add_zero,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

end RootPairing.LeviWeylFan

namespace AlgebraicGeometry

variable {S : Scheme.{0}} {G : Over S} [MonObj G] {X : Over S} [ModObj G X]

/-- Uniqueness of the fixed-point character: two characters of `E` at `x` agree once the fibre
has a section `s` with zero annihilator (e.g. a generator of the pulled-back line).
Catalogue: nt-con-fixed-point-characters-of-an-equivariant-line-bundle-on-v-sanity-3. -/
theorem EquivariantLineBundle.HasFixedPointCharacter.unique {E : EquivariantLineBundle G X}
    {x : 𝟙_ (Over S) ⟶ X} {hx : IsFixedPoint G x} {c c' : Γ(G.left, ⊤)}
    (h : E.HasFixedPointCharacter x hx c) (h' : E.HasFixedPointCharacter x hx c')
    (s : Γ((Scheme.Modules.pullback (toUnit G ≫ x).left).obj E.L, ⊤))
    (hs : ∀ d : Γ(G.left, ⊤), d • s = 0 → d = 0) : c = c' :=
  sub_eq_zero.1 (hs _ (by rw [sub_smul, ← h s, ← h' s, sub_self]))

/-- Every equivariant line bundle is isomorphic to itself (identity compatible with `φ`).
Catalogue: nt-def-the-group-e-pic-z-m-y-m-of-equivariant-line-bundles-sanity-1. -/
theorem EquivariantLineBundle.isIsomorphic_refl (E : EquivariantLineBundle G X) :
    E.IsIsomorphic E :=
  ⟨Iso.refl _, by rw [Functor.mapIso_refl, Functor.mapIso_refl, Iso.trans_refl, Iso.refl_trans]⟩

/-- Isomorphism of equivariant line bundles is symmetric (`e⁻¹` is compatible with `φ', φ`).
Catalogue: nt-def-the-group-e-pic-z-m-y-m-of-equivariant-line-bundles-sanity-2. -/
theorem EquivariantLineBundle.isIsomorphic_symm {E E' : EquivariantLineBundle G X}
    (h : E.IsIsomorphic E') : E'.IsIsomorphic E := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, ?_⟩
  have h2 : E'.linearization =
      ((Scheme.Modules.pullback (ModObj.smul (M := G) (X := X)).left).mapIso e).symm ≪≫
        E.linearization ≪≫ (Scheme.Modules.pullback (snd G X).left).mapIso e := by
    rw [he, ← Iso.trans_assoc, Iso.symm_self_id, Iso.refl_trans]
  rw [Functor.mapIso_symm, Functor.mapIso_symm, h2, Iso.trans_assoc, Iso.trans_assoc,
    Iso.self_symm_id, Iso.trans_refl]

/-- Isomorphism of equivariant line bundles is transitive. -/
theorem EquivariantLineBundle.isIsomorphic_trans {E E' E'' : EquivariantLineBundle G X}
    (h : E.IsIsomorphic E') (h' : E'.IsIsomorphic E'') : E.IsIsomorphic E'' := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  refine ⟨e ≪≫ e', ?_⟩
  rw [Functor.mapIso_trans, Functor.mapIso_trans, ← Iso.trans_assoc, he, Iso.trans_assoc, he',
    Iso.trans_assoc]

/-- Two equivariant line bundles have the same class in `Pic_G(X)` iff they are isomorphic.
Catalogue: nt-def-the-group-e-pic-z-m-y-m-of-equivariant-line-bundles-sanity-3. -/
theorem EquivariantPic.mk_eq_mk_iff (E E' : EquivariantLineBundle G X) :
    (Quot.mk _ E : EquivariantPic G X) = Quot.mk _ E' ↔ E.IsIsomorphic E' := by
  refine ⟨fun h => ?_, Quot.sound⟩
  have heq : Equivalence (EquivariantLineBundle.IsIsomorphic (G := G) (X := X)) :=
    ⟨EquivariantLineBundle.isIsomorphic_refl, EquivariantLineBundle.isIsomorphic_symm,
      EquivariantLineBundle.isIsomorphic_trans⟩
  exact heq.eqvGen_iff.mp (Quot.eqvGen_exact h)

/-- Additivity: `[F₂] = [F₁] + [F₃]` in `K(X)` for `0 → F₁ → F₂ → F₃ → 0` exact.
Catalogue: nt-con-pullback-and-pushforward-maps-between-k-v-and-k-y-m-sanity-1. -/
theorem Scheme.CoherentKGroup.mk_shortExact {Y : Scheme.{0}} (T : ShortComplex Y.Modules)
    (hT : T.ShortExact)
    (h₁ : SheafOfModules.IsQuasicoherent T.X₁ ∧ SheafOfModules.IsFiniteType T.X₁)
    (h₂ : SheafOfModules.IsQuasicoherent T.X₂ ∧ SheafOfModules.IsFiniteType T.X₂)
    (h₃ : SheafOfModules.IsQuasicoherent T.X₃ ∧ SheafOfModules.IsFiniteType T.X₃) :
    Scheme.CoherentKGroup.mk T.X₂ h₂ = .mk T.X₁ h₁ + .mk T.X₃ h₃ := by
  rw [← sub_eq_zero, sub_add_eq_sub_sub]
  exact (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure ⟨T, h₁, h₂, h₃, hT, rfl⟩)

/-- Additive maps out of `K(X)` agree once they agree on the classes `[F]`.
Catalogue: nt-con-pullback-and-pushforward-maps-between-k-v-and-k-y-m-sanity-2. -/
theorem Scheme.CoherentKGroup.hom_ext {Y : Scheme.{0}} {B : Type*} [AddCommGroup B]
    (f g : Y.CoherentKGroup →+ B)
    (h : ∀ F hF, f (Scheme.CoherentKGroup.mk F hF) = g (Scheme.CoherentKGroup.mk F hF)) :
    f = g := by
  unfold Scheme.CoherentKGroup at f g
  apply QuotientAddGroup.addMonoidHom_ext
  apply FreeAbelianGroup.lift_ext
  rintro ⟨F, hF⟩
  exact h F hF

/-- `i_*` is unique: two `KTheoryMaps i` have the same `i_* : K(Y) → K(X)` when `i_*` preserves
coherence.
Catalogue: nt-con-pullback-and-pushforward-maps-between-k-v-and-k-y-m-sanity-3. -/
theorem Scheme.KTheoryMaps.pushforward_eq {Y Z : Scheme.{0}} {i : Y ⟶ Z} [IsClosedImmersion i]
    (T T' : Scheme.KTheoryMaps i)
    (hcoh : ∀ F : Y.Modules, SheafOfModules.IsQuasicoherent F ∧ SheafOfModules.IsFiniteType F →
      SheafOfModules.IsQuasicoherent ((Scheme.Modules.pushforward i).obj F) ∧
        SheafOfModules.IsFiniteType ((Scheme.Modules.pushforward i).obj F)) :
    T.pushforward = T'.pushforward :=
  Scheme.CoherentKGroup.hom_ext _ _ fun F hF => by
    rw [T.pushforward_mk F hF (hcoh F hF), T'.pushforward_mk F hF (hcoh F hF)]

/-- Agreement with the Euler characteristic: `E_P[F] = χ(F)`, `χ = Scheme.Modules.eulerChar`
(`Σ_n (-1)^n dim_ℂ Hⁿ(X, F)`, scalars along `Scheme.structureRingHom`).
Catalogue: nt-def-holomorphic-sheaf-euler-characteristic-sanity-1. -/
theorem Scheme.EulerCharHom.toHom_mk_eq_eulerChar (Y : Over (Spec (.of ℂ)))
    [EnoughInjectives (SheafOfModules.{0} Y.left.ringCatSheaf)] (E : Scheme.EulerCharHom Y)
    (F : Y.left.Modules) (hF : SheafOfModules.IsQuasicoherent F ∧ SheafOfModules.IsFiniteType F) :
    E.toHom (.mk F hF) = Scheme.Modules.eulerChar Y F := by
  rw [E.map_mk F hF]
  rfl

/-- `E_P` is unique: two realisations of `E_P` on `X` are the same homomorphism `K(X) → ℤ`.
Catalogue: nt-def-holomorphic-sheaf-euler-characteristic-sanity-2. -/
theorem Scheme.EulerCharHom.toHom_eq (Y : Over (Spec (.of ℂ)))
    [EnoughInjectives (SheafOfModules.{0} Y.left.ringCatSheaf)] (E E' : Scheme.EulerCharHom Y) :
    E.toHom = E'.toHom :=
  Scheme.CoherentKGroup.hom_ext _ _ fun F hF => by rw [E.map_mk F hF, E'.map_mk F hF]

end AlgebraicGeometry

/-- At `s = 1` the Lefschetz number is the Euler characteristic `Σ (-1)^i dim Hⁱ`.
Catalogue: nt-not-equivariant-lefschetz-euler-characteristic-sanity-1. -/
theorem Representation.lefschetzNumber_one {Γ : Type*} [Monoid Γ] {V : ℕ → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] [∀ i, FiniteDimensional ℂ (V i)]
    (ρ : ∀ i, Representation ℂ Γ (V i)) :
    Representation.lefschetzNumber ρ 1 = ∑ᶠ i, (-1 : ℂ) ^ i * (Module.finrank ℂ (V i) : ℂ) := by
  simp only [Representation.lefschetzNumber, map_one, LinearMap.trace_one]

/-- A trivial line in degree `1` has Lefschetz number `-1`.
Catalogue: nt-not-equivariant-lefschetz-euler-characteristic-sanity-2. -/
theorem Representation.lefschetzNumber_trivial_degree_one :
    Representation.lefschetzNumber (Γ := Unit) (V := fun i : ℕ => Fin (if i = 1 then 1 else 0) → ℂ)
      (fun _ => 1) () = -1 := by
  rw [Representation.lefschetzNumber, finsum_eq_single _ 1]
  · simp only [pow_one, ↓dreduceIte, MonoidHom.one_apply, LinearMap.trace_one,
      Module.finrank_fintype_fun_eq_card, Fintype.card_unique, Nat.cast_one, mul_one]
  · intro i hi
    simp only [hi, MonoidHom.one_apply, LinearMap.trace_one, Module.finrank_fintype_fun_eq_card,
      ↓reduceIte, Fintype.card_eq_zero, CharP.cast_eq_zero, mul_zero]

namespace AlgebraicGeometry

/-- The empty scheme `Spec 0` over `ℂ` (helper: the degenerate parameter of `EulerCharHom`). -/
abbrev zeroSchemeOverComplex : Over (Spec (.of ℂ)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ PUnit.{1})))

/-- Every ring of sections of `Spec 0` is the zero ring. -/
theorem subsingleton_sections_zeroScheme (U : (Spec (.of PUnit.{1})).Opens) :
    Subsingleton Γ(Spec (.of PUnit.{1}), U) := by
  have : Subsingleton (Spec (.of PUnit.{1})).Opens :=
    ⟨fun U V => TopologicalSpace.Opens.ext
      (Subsingleton.elim (α := Set (Spec (.of PUnit.{1}))) _ _)⟩
  obtain rfl : U = ⊤ := Subsingleton.elim _ _
  exact (Scheme.ΓSpecIso (.of PUnit.{1})).commRingCatIsoToRingEquiv.toEquiv.subsingleton

/-- A module over the zero ring has `ℂ`-dimension `0`. -/
theorem finrank_restrictScalars_eq_zero {R : Type} [Ring R] (f : ℂ →+* R) (h : Subsingleton R)
    (M : ModuleCat R) : Module.finrank ℂ ((ModuleCat.restrictScalars f).obj M) = 0 := by
  have : Subsingleton ((ModuleCat.restrictScalars f).obj M) := Module.subsingleton R M
  exact Module.finrank_zero_of_subsingleton

/-- Every `𝒪`-module on `Spec 0` is zero. -/
theorem isZero_modules_zeroScheme (M : (Spec (.of PUnit.{1})).Modules) : IsZero M := by
  rw [IsZero.iff_id_eq_zero]
  refine Scheme.Modules.hom_ext _ _ fun U => ?_
  have := subsingleton_sections_zeroScheme U
  have := Module.subsingleton Γ(Spec (.of PUnit.{1}), U) Γ(M, U)
  ext x
  exact Subsingleton.elim _ _

/-- `𝒪`-modules on `Spec 0` have enough injectives (every object is zero). -/
instance enoughInjectives_zeroScheme :
    EnoughInjectives (SheafOfModules.{0} zeroSchemeOverComplex.left.ringCatSheaf) where
  presentation M := ⟨{
    J := M
    injective := ⟨fun g _ _ => ⟨0, (isZero_modules_zeroScheme M).eq_of_tgt _ _⟩⟩
    f := 𝟙 M }⟩

/-- Degenerate witness: `E_P = 0 : K(∅) → ℤ` on the empty scheme `Spec 0` over `ℂ`, where every
cohomology group is zero. -/
def zeroSchemeEulerCharHom : Scheme.EulerCharHom zeroSchemeOverComplex where
  toHom := 0
  map_mk F _ := by
    simp only [GradedObject.eulerChar, AddMonoidHom.zero_apply]
    refine (finsum_eq_zero_of_forall_eq_zero fun i => ?_).symm
    refine mul_eq_zero_of_right _ (Nat.cast_eq_zero.2 ?_)
    exact finrank_restrictScalars_eq_zero _ (subsingleton_sections_zeroScheme ⊤) _

/-- On the empty scheme `Spec 0` every `E_P` is `0` (every cohomology group is zero).
Catalogue: nt-def-holomorphic-sheaf-euler-characteristic-sanity-3. -/
theorem Scheme.EulerCharHom.toHom_zeroScheme (E : Scheme.EulerCharHom zeroSchemeOverComplex) :
    E.toHom = 0 :=
  Scheme.EulerCharHom.toHom_eq _ E zeroSchemeEulerCharHom

end AlgebraicGeometry

namespace AlgebraicGeometry.ToricSanity

variable {X Y Z : Scheme.{0}}

/-- The structure sheaf `𝒪_X` as an `𝒪_X`-module. -/
abbrev structureModule (X : Scheme.{0}) : X.Modules :=
  SheafOfModules.unit X.ringCatSheaf

/-- The canonical morphism `𝒪_Y ⟶ h_*𝒪_X`, `h^#` on sections. -/
def unitToPushforward (h : X ⟶ Y) :
    structureModule Y ⟶ (Scheme.Modules.pushforward h).obj (structureModule X) :=
  SheafOfModules.unitToPushforwardObjUnit h.toRingCatSheafHom

/-- The canonical morphism `h^*𝒪_Y ⟶ 𝒪_X`, adjoint to `h^#`. -/
def pullbackUnit (h : X ⟶ Y) :
    (Scheme.Modules.pullback h).obj (structureModule Y) ⟶ structureModule X :=
  ((Scheme.Modules.pullbackPushforwardAdjunction h).homEquiv _ _).symm (unitToPushforward h)

/-- `pullbackUnit` is adjoint to `unitToPushforward`. -/
theorem homEquiv_pullbackUnit (h : X ⟶ Y) :
    (Scheme.Modules.pullbackPushforwardAdjunction h).homEquiv _ _ (pullbackUnit h) =
      unitToPushforward h :=
  Equiv.apply_symm_apply _ _

/-- The multiplication by `u ∈ Γ(X, 𝒪_X)` on `𝒪_X`. -/
def mulSection (u : Γ(X, ⊤)) : structureModule X ⟶ structureModule X :=
  (structureModule X).unitHomEquiv.symm
    (PresheafOfModules.sectionsMk (fun U => X.presheaf.map (homOfLE le_top).op u) (by
      intro U V f
      change X.presheaf.map f _ = _
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
      rfl))

/-- `mulSection u` multiplies a section over `U` by `u|_U`. -/
theorem mulSection_app (u : Γ(X, ⊤)) (U : X.Opens) (x : Γ(structureModule X, U)) :
    (mulSection u).app U x = X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op u • x := by
  exact mul_comm (G := Γ(X, U)) _ _

/-- `h^*𝒪_Y ⟶ 𝒪_X` is an isomorphism. -/
instance isIso_pullbackUnit (h : X ⟶ Y) : IsIso (pullbackUnit h) := by
  have : (TopologicalSpace.Opens.map h.base).Final :=
    Functor.final_of_exists_of_isFiltered _ (fun _ ↦ ⟨⊤, ⟨homOfLE le_top⟩⟩)
      (fun _ _ ↦ ⟨_, 𝟙 _, Subsingleton.elim _ _⟩)
  have : (SheafOfModules.pushforward h.toRingCatSheafHom).IsRightAdjoint :=
    (Scheme.Modules.pullbackPushforwardAdjunction h).isRightAdjoint
  exact SheafOfModules.instIsIsoPullbackObjUnitToUnitOfFinal h.toRingCatSheafHom

/-- `h^*𝒪_Y ⟶ 𝒪_X` is compatible with pullbacks along equal maps. -/
theorem pullbackCongr_pullbackUnit {h h' : X ⟶ Y} (e : h = h') :
    (Scheme.Modules.pullbackCongr e).hom.app (structureModule Y) ≫
      pullbackUnit h' = pullbackUnit h := by
  subst e
  simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app,
    Category.id_comp]

/-- `h^#` is compatible with composition. -/
theorem unitToPushforward_comp (a : X ⟶ Y) (b : Y ⟶ Z) :
    unitToPushforward b ≫ (Scheme.Modules.pushforward b).map (unitToPushforward a) ≫
        (Scheme.Modules.pushforwardComp a b).hom.app (structureModule X) =
      unitToPushforward (a ≫ b) := by
  apply Scheme.Modules.hom_ext
  intro U
  ext x
  rfl

/-- `h^*𝒪_Y ⟶ 𝒪_X` is compatible with the composition of pullbacks. -/
theorem pullbackComp_pullbackUnit (a : X ⟶ Y) (b : Y ⟶ Z) :
    (Scheme.Modules.pullbackComp a b).inv.app (structureModule Z) ≫
        (Scheme.Modules.pullback a).map (pullbackUnit b) ≫ pullbackUnit a =
      pullbackUnit (a ≫ b) := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction (a ≫ b)).homEquiv _ _).injective
  rw [homEquiv_pullbackUnit, Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc,
    ← unit_conjugateEquiv ((Scheme.Modules.pullbackPushforwardAdjunction b).comp
      (Scheme.Modules.pullbackPushforwardAdjunction a)),
    Scheme.Modules.conjugateEquiv_pullbackComp_inv, Category.assoc,
    ← (Scheme.Modules.pushforwardComp a b).hom.naturality, ← Category.assoc,
    ← Adjunction.homEquiv_unit, Adjunction.comp_homEquiv]
  simp only [Equiv.trans_apply]
  rw [Adjunction.homEquiv_naturality_left, homEquiv_pullbackUnit,
    Adjunction.homEquiv_naturality_right, homEquiv_pullbackUnit, Category.assoc,
    unitToPushforward_comp]

/-- The isomorphism `h^*𝒪_Y ≅ 𝒪_X`. -/
abbrev unitIso (h : X ⟶ Y) : (Scheme.Modules.pullback h).obj (structureModule Y) ≅
    structureModule X :=
  asIso (pullbackUnit h)

/-- `pullbackCongr` on `𝒪` is the canonical isomorphism. -/
theorem pullbackCongr_app_unit {f g : Y ⟶ X} (e : f = g) :
    (Scheme.Modules.pullbackCongr e).app (structureModule X) =
      unitIso f ≪≫ (unitIso g).symm := by
  ext1
  simp only [Iso.app_hom, Iso.trans_hom, asIso_hom, ← pullbackCongr_pullbackUnit e, Iso.symm_hom,
    asIso_inv, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

/-- `h^#` is multiplicative on restricted sections. -/
theorem app_map_mul (h : X ⟶ Y) (u : Γ(Y, ⊤)) (U : Y.Opens) (x : Γ(Y, U)) :
    h.app U (x * Y.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op u) =
      h.app U x * X.presheaf.map (homOfLE (le_top : h ⁻¹ᵁ U ≤ ⊤)).op (h.appTop u) := by
  rw [map_mul, ← ConcreteCategory.comp_apply, h.naturality]
  rfl

/-- `h^*(· u) = (· h^#u)` under `h^*𝒪 ≅ 𝒪`. -/
theorem pullback_mulSection (h : X ⟶ Y) (u : Γ(Y, ⊤)) :
    (Scheme.Modules.pullback h).map (mulSection u) ≫ pullbackUnit h =
      pullbackUnit h ≫ mulSection (h.appTop u) := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction h).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right,
    homEquiv_pullbackUnit]
  ext U x
  exact app_map_mul h u U x

/-- `mulSection u` on sections, as a product of ring elements. -/
theorem mulSection_app' (u : Γ(X, ⊤)) (U : X.Opens) (x : Γ(X, U)) :
    (mulSection u).app U x = x * X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op u := rfl

/-- `(· a) ≫ (· b) = (· ab)`. -/
@[reassoc]
theorem mulSection_comp (a b : Γ(X, ⊤)) : mulSection a ≫ mulSection b = mulSection (a * b) := by
  ext U x
  have key : ∀ y : Γ(X, U), y * X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op a *
      X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op b =
        y * X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (a * b) := fun y => by
    rw [map_mul, mul_assoc]
  exact key x

/-- Multiplication by `1` is the identity. -/
theorem mulSection_one : mulSection (1 : Γ(X, ⊤)) = 𝟙 _ := by
  ext U x
  have key : ∀ y : Γ(X, U), y * X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op 1 = y := fun y => by
    rw [map_one, mul_one]
  exact key x

/-- Multiplication by a unit of `Γ(X, 𝒪_X)`, as an automorphism of `𝒪_X`. -/
def mulIso (u : Γ(X, ⊤)ˣ) : structureModule X ≅ structureModule X where
  hom := mulSection u
  inv := mulSection ↑u⁻¹
  hom_inv_id := by rw [mulSection_comp, Units.mul_inv, mulSection_one]
  inv_hom_id := by rw [mulSection_comp, Units.inv_mul, mulSection_one]

/-- Pulling back `f^*𝒪 ≅ 𝒪 ≅(· u) 𝒪 ≅ g^*𝒪` along `h` multiplies by `h^#u`. -/
theorem pullbackIsoComp_mulIso {f g : Y ⟶ X} (u : Γ(Y, ⊤)ˣ) (h : Z ⟶ Y) :
    Scheme.Modules.pullbackMapIsoComp (L := structureModule X)
        (unitIso f ≪≫ mulIso u ≪≫ (unitIso g).symm) h =
      unitIso (h ≫ f) ≪≫ mulIso (Units.map h.appTop.hom u) ≪≫ (unitIso (h ≫ g)).symm := by
  ext1
  simp only [Scheme.Modules.pullbackMapIsoComp, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv,
    Iso.app_hom, Functor.mapIso_hom, Functor.map_comp, Category.assoc, mulIso, Units.coe_map]
  rw [← Category.assoc (pullbackUnit (h ≫ f)), IsIso.eq_comp_inv, ← pullbackComp_pullbackUnit h f,
    ← pullbackComp_pullbackUnit h g]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc, Functor.map_inv, IsIso.inv_hom_id_assoc,
    pullback_mulSection]
  rfl

section Character

variable {S : Scheme.{0}} (G : Over S) [MonObj G] (X : Over S)

open MonObj

/-- `u ∈ Γ(G, 𝒪)ˣ` is a character: `μ^# u = pr₁^# u · pr₂^# u`. -/
def IsCharacterSection (u : Γ(G.left, ⊤)ˣ) : Prop :=
  μ[G].left.appTop (u : Γ(G.left, ⊤)) = (fst G G).left.appTop u * (snd G G).left.appTop u

variable {G}

/-- `(f ≫ g)^# = f^# ∘ g^#` on global sections, in `Over S`. -/
theorem appTop_left_comp {A B C : Over S} (f : A ⟶ B) (g : B ⟶ C) (x : Γ(C.left, ⊤)) :
    (f ≫ g).left.appTop x = f.left.appTop (g.left.appTop x) := by
  rw [Over.comp_left, Scheme.Hom.comp_appTop]
  rfl

/-- `𝒪_X` for the trivial action of `G`, linearised by the character `u`: `φ = (· pr₁^# u)`. -/
def characterLineBundle (u : Γ(G.left, ⊤)ˣ) (hu : IsCharacterSection G u) :
    @EquivariantLineBundle _ G _ X (ModObj.trivialAction G X) :=
  letI := ModObj.trivialAction G X
  { L := structureModule X.left
    isInvertible := fun _ => ⟨⊤, trivial, ⟨Scheme.Modules.restrictUnitIso _⟩⟩
    linearization := unitIso _ ≪≫ mulIso (Units.map (fst G X).left.appTop.hom u) ≪≫
      (unitIso _).symm
    cocycle := by
      simp only [pullbackIsoComp_mulIso, pullbackCongr_app_unit]
      ext1
      simp only [Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv, Category.assoc,
        IsIso.inv_hom_id_assoc, mulIso]
      rw [mulSection_comp_assoc]
      congr 2
      simp only [Units.coe_map, MonoidHom.coe_coe]
      have e1 : ((α_ G G X).inv ≫ μ ▷ X) ≫ fst G X = ((α_ G G X).inv ≫ fst (G ⊗ G) X) ≫ μ := by
        simp only [Category.assoc, whiskerRight_fst]
      have e2 : (G ◁ ModObj.smul (M := G) (X := X)) ≫ fst G X =
          ((α_ G G X).inv ≫ fst (G ⊗ G) X) ≫ fst G G := by
        simp only [selfLeftAction_actionObj, whiskerLeft_fst, Category.assoc,
          associator_inv_fst_fst]
      have e3 : snd G (G ⊗ X) ≫ fst G X = ((α_ G G X).inv ≫ fst (G ⊗ G) X) ≫ snd G G := by
        simp only [Category.assoc, associator_inv_fst_snd]
      rw [← appTop_left_comp, ← appTop_left_comp, ← appTop_left_comp, e1, e2, e3,
        appTop_left_comp _ μ, hu, map_mul, ← appTop_left_comp, ← appTop_left_comp] }

/-- Every point is fixed by the trivial action. -/
theorem isFixedPoint_trivialAction (x : 𝟙_ (Over S) ⟶ X) :
    letI := ModObj.trivialAction G X; IsFixedPoint G x := by
  let := ModObj.trivialAction G X
  change _ = _
  rw [← Over.comp_left]
  congr 1
  change (ρ_ G).inv ≫ G ◁ x ≫ snd G X = toUnit G ≫ x
  simp only [whiskerLeft_snd, rightUnitor_inv_snd_assoc]

/-- The inverse of the fixed-point automorphism of `characterLineBundle` is `· u⁻¹`. -/
theorem characterLineBundle_fixedPointAut_inv (u : Γ(G.left, ⊤)ˣ) (hu : IsCharacterSection G u)
    (x : 𝟙_ (Over S) ⟶ X) :
    letI := ModObj.trivialAction G X
    ((characterLineBundle X u hu).fixedPointAut x (isFixedPoint_trivialAction X x)).inv =
      pullbackUnit _ ≫ mulSection ↑u⁻¹ ≫ inv (pullbackUnit _) := by
  let := ModObj.trivialAction G X
  simp only [EquivariantLineBundle.fixedPointAut, characterLineBundle, pullbackIsoComp_mulIso,
    pullbackCongr_app_unit]
  simp only [Iso.trans_inv, Iso.symm_inv, asIso_hom, asIso_inv, Category.assoc,
    IsIso.inv_hom_id_assoc, mulIso]
  have hv : Units.map (M := Γ((G ⊗ X).left, ⊤)) (N := Γ(G.left, ⊤))
      ((ρ_ G).inv ≫ G ◁ x).left.appTop.hom
      (Units.map (M := Γ(G.left, ⊤)) (N := Γ((G ⊗ X).left, ⊤)) (fst G X).left.appTop.hom u) =
        u := by
    refine Units.ext ?_
    change ((ρ_ G).inv ≫ G ◁ x).left.appTop ((fst G X).left.appTop (u : Γ(G.left, ⊤))) = u
    rw [← appTop_left_comp, show ((ρ_ G).inv ≫ G ◁ x) ≫ fst G X = 𝟙 G by
      simp only [Category.assoc, whiskerLeft_fst, rightUnitor_inv_fst]]
    rfl
  rw [hv]

/-- `h^*𝒪 ≅ 𝒪 ≅(· v) 𝒪 ≅ h^*𝒪` multiplies global sections by `v`. -/
theorem conj_mulSection_app {Y X : Scheme.{0}} (f : Y ⟶ X) (v : Γ(Y, ⊤))
    (s : Γ((Scheme.Modules.pullback f).obj (structureModule X), ⊤)) :
    (pullbackUnit f ≫ mulSection v ≫ inv (pullbackUnit f)).app ⊤ s = v • s := by
  rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply, mulSection_app, Scheme.Modules.Hom.app_smul,
    ← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, IsIso.hom_inv_id,
    Scheme.Modules.Hom.id_app, show homOfLE (le_top : (⊤ : Y.Opens) ≤ ⊤) = 𝟙 _ from rfl,
    op_id, Y.presheaf.map_id]
  rfl

/-- Sign pin (generic): the linearisation `φ = u` has fixed-point character `u⁻¹`. -/
theorem characterLineBundle_hasFixedPointCharacter (u : Γ(G.left, ⊤)ˣ)
    (hu : IsCharacterSection G u) (x : 𝟙_ (Over S) ⟶ X) :
    letI := ModObj.trivialAction G X
    (characterLineBundle X u hu).HasFixedPointCharacter x (isFixedPoint_trivialAction X x)
      ↑u⁻¹ := by
  let := ModObj.trivialAction G X
  intro s
  rw [characterLineBundle_fixedPointAut_inv]
  exact conj_mulSection_app _ _ s

end Character

section Torus

variable (k : Type) [CommRing k] {A : Type} [AddCommGroup A]

/-- The diagonalisable group `Spec k[A]` over `k` (`Z(M̂)` for `A = Λ_M`, `𝔾_m` for `A = ℤ`;
helper). -/
abbrev diagonalizableGroup (A : Type) [AddCommGroup A] : Over (Spec (CommRingCat.of k)) :=
  ((bialgSpec (CommRingCat.of k)).obj (op (CommBialgCat.of k (AddMonoidAlgebra k A)))).X

/-- The character `χ^n ∈ Γ(Spec k[A], 𝒪) = k[A]`. -/
def diagonalizableCharacter (n : A) : Γ((diagonalizableGroup k A).left, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra k A))).inv.hom (AddMonoidAlgebra.single n 1)

/-- `χ^{m+n} = χ^m χ^n`. -/
theorem diagonalizableCharacter_add (m n : A) :
    diagonalizableCharacter k (m + n) =
      diagonalizableCharacter k m * diagonalizableCharacter k n := by
  show (Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra k A))).inv.hom _ =
    (Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra k A))).inv.hom _ *
      (Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra k A))).inv.hom _
  rw [← map_mul, AddMonoidAlgebra.single_mul_single, mul_one]

/-- `χ^0 = 1`. -/
theorem diagonalizableCharacter_zero : diagonalizableCharacter k (0 : A) = 1 := by
  show (Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra k A))).inv.hom _ = 1
  rw [← AddMonoidAlgebra.one_def, map_one]

/-- `χ^n` as a unit, with inverse `χ^{-n}`. -/
def diagonalizableUnit (n : A) : Γ((diagonalizableGroup k A).left, ⊤)ˣ where
  val := diagonalizableCharacter k n
  inv := diagonalizableCharacter k (-n)
  val_inv := by rw [← diagonalizableCharacter_add, add_neg_cancel, diagonalizableCharacter_zero]
  inv_val := by rw [← diagonalizableCharacter_add, neg_add_cancel, diagonalizableCharacter_zero]

/-- `(Spec f)^#` is `f` on `Γ(Spec R, 𝒪) = R`. -/
theorem spec_map_appTop_ΓSpecIso_inv {R T : CommRingCat.{0}} (f : R ⟶ T) (a : R) :
    (Spec.map f).appTop ((Scheme.ΓSpecIso R).inv.hom a) =
      (Scheme.ΓSpecIso T).inv.hom (f.hom a) := by
  change ((Scheme.ΓSpecIso R).inv ≫ (Spec.map f).appTop).hom a =
    (f ≫ (Scheme.ΓSpecIso T).inv).hom a
  rw [Scheme.ΓSpecIso_inv_naturality]

/-- `Δ(χ^n) = χ^n ⊗ χ^n` on `Γ(Spec (k[A] ⊗ k[A]), 𝒪)`. -/
theorem comul_appTop_single (n : A) :
    (Spec.map (CommRingCat.ofHom
        (Bialgebra.comulAlgHom k (AddMonoidAlgebra k A)).toRingHom)).appTop
      ((Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra k A))).inv.hom
        (AddMonoidAlgebra.single n 1)) =
    (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom (R := k)
        (A := AddMonoidAlgebra k A) (B := AddMonoidAlgebra k A)))).appTop
      ((Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra k A))).inv.hom
        (AddMonoidAlgebra.single n 1)) *
    (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := k)
        (A := AddMonoidAlgebra k A) (B := AddMonoidAlgebra k A)).toRingHom)).appTop
      ((Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra k A))).inv.hom
        (AddMonoidAlgebra.single n 1)) := by
  erw [spec_map_appTop_ΓSpecIso_inv, spec_map_appTop_ΓSpecIso_inv, spec_map_appTop_ΓSpecIso_inv]
  rw [← map_mul]
  congr 1
  simp only [AlgHom.toRingHom_eq_coe, ConcreteCategory.hom_ofHom, RingHom.coe_coe,
    Bialgebra.comulAlgHom_apply, AddMonoidAlgebra.isGroupLikeElem_single_one,
    IsGroupLikeElem.comul_eq_tmul_self, Algebra.TensorProduct.includeLeftRingHom_apply,
    Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-- A product identity of global sections pulls back along `e`. -/
theorem comp_appTop_mul {Y Z W : Scheme.{0}} (e : Y ⟶ Z) (c l r : Z ⟶ W) (a : Γ(W, ⊤))
    (h : c.appTop a = l.appTop a * r.appTop a) :
    (e ≫ c).appTop a = (e ≫ l).appTop a * (e ≫ r).appTop a := by
  simp only [Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply, h, map_mul]

/-- `χ^n` is a character of `Spec k[A]`: `μ^# χ^n = χ^n ⊗ χ^n`. -/
theorem isCharacterSection_diagonalizableUnit (n : A) :
    IsCharacterSection (diagonalizableGroup k A) (diagonalizableUnit k n) := by
  have hf : pullback.fst (diagonalizableGroup k A).hom (diagonalizableGroup k A).hom =
      (pullbackSpecIso k (AddMonoidAlgebra k A) (AddMonoidAlgebra k A)).hom ≫
        Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) :=
    (pullbackSpecIso_hom_fst _ _ _).symm
  have hs : pullback.snd (diagonalizableGroup k A).hom (diagonalizableGroup k A).hom =
      (pullbackSpecIso k (AddMonoidAlgebra k A) (AddMonoidAlgebra k A)).hom ≫
        Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := k)
          (A := AddMonoidAlgebra k A) (B := AddMonoidAlgebra k A)).toRingHom) :=
    (pullbackSpecIso_hom_snd _ _ _).symm
  change ((pullbackSpecIso k (AddMonoidAlgebra k A) (AddMonoidAlgebra k A)).hom ≫
      Spec.map (CommRingCat.ofHom
        (Bialgebra.comulAlgHom k (AddMonoidAlgebra k A)).toRingHom)).appTop
          (diagonalizableCharacter k n) =
    (pullback.fst (diagonalizableGroup k A).hom (diagonalizableGroup k A).hom).appTop
        (diagonalizableCharacter k n) *
      (pullback.snd (diagonalizableGroup k A).hom (diagonalizableGroup k A).hom).appTop
        (diagonalizableCharacter k n)
  rw [hf, hs]
  exact comp_appTop_mul _ _ _ _ _ (comul_appTop_single k n)

end Torus

/-- The pulled-back line `f^*𝒪` has a global section with zero annihilator. -/
theorem exists_section_smul_eq_zero {Y X : Scheme.{0}} (f : Y ⟶ X) :
    ∃ s : Γ((Scheme.Modules.pullback f).obj (structureModule X), ⊤),
      ∀ d : Γ(Y, ⊤), d • s = 0 → d = 0 := by
  refine ⟨(inv (pullbackUnit f)).app ⊤ (1 : Γ(Y, ⊤)), fun d h => ?_⟩
  have e : ∀ y, (pullbackUnit f).app ⊤ ((inv (pullbackUnit f)).app ⊤ y) = y := fun y => by
    rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, IsIso.inv_hom_id,
      Scheme.Modules.Hom.id_app]
    rfl
  have h' := congrArg ((pullbackUnit f).app ⊤) h
  erw [Scheme.Modules.Hom.app_smul, e, map_zero] at h'
  exact (mul_one d).symm.trans h'

section Sign

variable {ι M N : Type} [AddCommGroup M] [AddCommGroup N] (P : RootPairing ι ℤ M N) (L : Set ι)
  (X : Over (Spec (.of ℂ)))

/-- Sign check. `𝒪_X` with the trivial `Z(M̂)`-action and the linearisation `φ = χ^n` has
fixed-point character `χ^{-n}` at every point: `Z(M̂)` acts on the line `L_x → L_{gx}` by
`φ_(g,x)⁻¹ = χ^{-n}(g)` (following Kottwitz), not by `φ` itself.
Catalogue: nt-con-fixed-point-characters-of-an-equivariant-line-bundle-on-v-sanity-1. -/
theorem leviCenter_characterLineBundle_hasFixedPointCharacter
    (n : N ⧸ Submodule.span ℤ (P.coroot '' L)) (x : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) :
    letI := ModObj.trivialAction (P.leviCenter L).X X
    (characterLineBundle X (diagonalizableUnit ℂ n)
        (isCharacterSection_diagonalizableUnit ℂ n)).HasFixedPointCharacter x
      (isFixedPoint_trivialAction X x) (P.leviCharacter L (-n)) :=
  characterLineBundle_hasFixedPointCharacter X _ _ x

/-- The fixed-point character of `𝒪_X` linearised by `φ = χ^n` is exactly `χ^{-n}`: it exists
and is unique.
Catalogue: nt-con-fixed-point-characters-of-an-equivariant-line-bundle-on-v-sanity-4. -/
theorem leviCenter_characterLineBundle_hasFixedPointCharacter_iff
    (n : N ⧸ Submodule.span ℤ (P.coroot '' L)) (x : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X)
    (c : Γ((P.leviCenter L).X.left, ⊤)) :
    letI := ModObj.trivialAction (P.leviCenter L).X X
    (characterLineBundle X (diagonalizableUnit ℂ n)
        (isCharacterSection_diagonalizableUnit ℂ n)).HasFixedPointCharacter x
      (isFixedPoint_trivialAction X x) c ↔ c = P.leviCharacter L (-n) := by
  let := ModObj.trivialAction (P.leviCenter L).X X
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨s, hs⟩ := exists_section_smul_eq_zero (toUnit (P.leviCenter L).X ≫ x).left
    exact h.unique (leviCenter_characterLineBundle_hasFixedPointCharacter P L X n x) s hs
  rintro rfl
  exact leviCenter_characterLineBundle_hasFixedPointCharacter P L X n x

end Sign

/-- Model: `𝒪` on `𝔾_m = Spec ℂ[t, t⁻¹]` with the trivial action of `𝔾_m`, linearised by the
nontrivial character `t = χ^1` (`φ = (· t)`, no identity structure map); its fixed-point
character is `t⁻¹` at every point (`characterLineBundle_hasFixedPointCharacter`). -/
def gmCharacterLineBundle :
    @EquivariantLineBundle _ (diagonalizableGroup ℂ ℤ) _ (diagonalizableGroup ℂ ℤ)
      (ModObj.trivialAction _ _) :=
  characterLineBundle _ (diagonalizableUnit ℂ 1) (isCharacterSection_diagonalizableUnit ℂ 1)

end AlgebraicGeometry.ToricSanity

namespace AlgebraicGeometry.KTheorySanity

open TopologicalSpace Order

open Classical in
/-- `K(X) → ` Toric's `Scheme.CoherentKGroup`, `[M] ↦ [M]` (`0` off coherent `M`). -/
def toCoherentKGroup (X : Scheme.{0}) : X.CoherentSheafKGroup →+ X.CoherentKGroup :=
  QuotientAddGroup.lift _ (FreeAbelianGroup.lift fun M ↦
    if h : X.isCoherent M then Scheme.CoherentKGroup.mk M ((isCoherent_iff M).1 h) else 0) <| by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro r (⟨S, hS, h₁, h₂, h₃, rfl⟩ | ⟨M, hM, rfl⟩)
    · rw [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, map_sub, FreeAbelianGroup.lift_apply_of,
        FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of, dif_pos h₁, dif_pos h₂,
        dif_pos h₃, Scheme.CoherentKGroup.mk, Scheme.CoherentKGroup.mk, Scheme.CoherentKGroup.mk,
        ← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff]
      exact AddSubgroup.subset_closure ⟨S, _, _, _, hS, rfl⟩
    · rw [SetLike.mem_coe, AddMonoidHom.mem_ker, FreeAbelianGroup.lift_apply_of, dif_neg hM]

/-- Toric's `Scheme.CoherentKGroup → K(X)`, `[M] ↦ [M]`. -/
def ofCoherentKGroup (X : Scheme.{0}) : X.CoherentKGroup →+ X.CoherentSheafKGroup :=
  QuotientAddGroup.lift _ (FreeAbelianGroup.lift fun F ↦ X.isCoherent.shortExactClass F.1) <| by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro r ⟨S, h₁, h₂, h₃, hS, rfl⟩
    rw [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, map_sub, FreeAbelianGroup.lift_apply_of,
      FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of,
      shortExactClass_shortExact _ S hS ((isCoherent_iff _).2 h₁) ((isCoherent_iff _).2 h₂)
        ((isCoherent_iff _).2 h₃), add_sub_cancel_left, sub_self]

/-- Agreement with Toric's `Scheme.CoherentKGroup` (for `X : Scheme.{0}`): the two Grothendieck
groups of coherent sheaves are isomorphic, `[M] ↦ [M]`; catches relations or generators that
differ between the two. Catalogue: nt-con-codimension-filtration-on-k-theory. -/
theorem coherentSheafKGroup_agreement (X : Scheme.{0}) :
    ∃ e : X.CoherentSheafKGroup ≃+ X.CoherentKGroup, ∀ (M : X.Modules) (hM : X.isCoherent M),
      e (X.isCoherent.shortExactClass M) =
        Scheme.CoherentKGroup.mk M ((isCoherent_iff M).1 hM) := by
  classical
  refine ⟨AddMonoidHom.toAddEquiv (toCoherentKGroup X) (ofCoherentKGroup X) ?_ ?_, fun M hM ↦ ?_⟩
  · refine QuotientAddGroup.addMonoidHom_ext _ (FreeAbelianGroup.lift_ext _ _ fun M ↦ ?_)
    change ofCoherentKGroup X (FreeAbelianGroup.lift _ (FreeAbelianGroup.of M)) =
      X.isCoherent.shortExactClass M
    rw [FreeAbelianGroup.lift_apply_of]
    by_cases h : X.isCoherent M
    · rw [dif_pos h]
      exact FreeAbelianGroup.lift_apply_of _ _
    · rw [dif_neg h, map_zero, shortExactClass_of_not _ _ h]
  · refine QuotientAddGroup.addMonoidHom_ext _ (FreeAbelianGroup.lift_ext _ _ fun F ↦ ?_)
    change toCoherentKGroup X (FreeAbelianGroup.lift (fun F : {F : X.Modules //
      SheafOfModules.IsQuasicoherent F ∧ SheafOfModules.IsFiniteType F} ↦
        X.isCoherent.shortExactClass F.1) (FreeAbelianGroup.of F)) =
      Scheme.CoherentKGroup.mk F.1 F.2
    rw [FreeAbelianGroup.lift_apply_of]
    change FreeAbelianGroup.lift (fun M ↦ if h : X.isCoherent M then
      Scheme.CoherentKGroup.mk M ((isCoherent_iff M).1 h) else (0 : X.CoherentKGroup))
      (FreeAbelianGroup.of F.1) = _
    rw [FreeAbelianGroup.lift_apply_of, dif_pos ((isCoherent_iff _).2 F.2)]
  · change FreeAbelianGroup.lift (fun M ↦ if h : X.isCoherent M then
      Scheme.CoherentKGroup.mk M ((isCoherent_iff M).1 h) else (0 : X.CoherentKGroup))
      (FreeAbelianGroup.of M) = _
    rw [FreeAbelianGroup.lift_apply_of, dif_pos hM]

end AlgebraicGeometry.KTheorySanity
