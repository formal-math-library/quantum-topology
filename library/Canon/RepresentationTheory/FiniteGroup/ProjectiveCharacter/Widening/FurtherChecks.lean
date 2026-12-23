import Canon.RepresentationTheory.FiniteGroup.ProjectiveCharacter
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.RingTheory.SimpleModule.Isotypic
import Mathlib.LinearAlgebra.Dual.Lemmas

namespace ProjectiveCharacterFurtherChecks

open CategoryTheory

universe u v

variable {k : Type u} {G : Type v} [Field k] [Group G]

/-- The inclusion of a subrepresentation of `V` as a morphism of `FDRep k G`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, p. 179, prose (auxiliary; the printed
notion is `r(G)`).
Catalogue: qt-def-number-of-irreducible-representations-of-a-finite-group. -/
noncomputable def subInclusion (V : FDRep k G) (W : Subrepresentation V.ρ) :
    FDRep.of W.toRepresentation ⟶ V where
  hom := FGModuleCat.ofHom W.toSubmodule.subtype
  comm g := by
    ext w
    rfl

/-- The zero morphism of `FDRep k G` sends every vector to `0`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, p. 179, prose (auxiliary; the printed
notion is `r(G)`).
Catalogue: qt-def-number-of-irreducible-representations-of-a-finite-group. -/
theorem zero_apply' {V W : FDRep k G} (v : V) : (0 : V ⟶ W) v = 0 := rfl

/-- A simple object of `FDRep k G` is a nonzero space.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, p. 179, prose (the printed
notion is `r(G)`).
Catalogue: qt-def-number-of-irreducible-representations-of-a-finite-group. -/
theorem nontrivial_of_simple (V : FDRep k G) [Simple V] : Nontrivial V := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  exact id_nonzero V (ConcreteCategory.hom_ext _ _ fun v => Subsingleton.elim _ _)

/-- A simple object of `FDRep k G` is an irreducible representation, over any field.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, p. 179, prose (the printed
notion is `r(G)`).
Catalogue: qt-def-number-of-irreducible-representations-of-a-finite-group. -/
theorem isIrreducible_of_simple (V : FDRep k G) [Simple V] :
    Representation.IsIrreducible V.ρ := by
  have hV := nontrivial_of_simple V
  refine { exists_pair_ne := ?_, eq_bot_or_eq_top := ?_ }
  · obtain ⟨v, hv⟩ := exists_ne (0 : V)
    refine ⟨⊥, ⊤, fun h => hv ?_⟩
    have : v ∈ (⊤ : Subrepresentation V.ρ) := trivial
    rw [← h] at this
    exact this
  · intro W
    by_cases hW : W = ⊥
    · exact Or.inl hW
    right
    have hm : Mono (subInclusion V W) :=
      ConcreteCategory.mono_of_injective _ fun a b h => Subtype.ext h
    have hne : subInclusion V W ≠ 0 := by
      intro h0
      apply hW
      ext w
      refine ⟨fun hw => ?_, fun hw => ?_⟩
      · have := congrArg (fun φ => φ ⟨w, hw⟩) h0
        exact this
      · rw [show w = 0 from hw]
        exact W.toSubmodule.zero_mem
    have hiso : IsIso (subInclusion V W) := (Simple.mono_isIso_iff_nonzero _).2 hne
    have hsurj := (ConcreteCategory.bijective_of_isIso (subInclusion V W)).2
    ext v
    refine ⟨fun _ => trivial, fun _ => ?_⟩
    obtain ⟨w, hw⟩ := hsurj v
    rw [← hw]
    exact w.2

/-- An isomorphism of `FDRep k G` from a `k[G]`-linear equivalence of the modules.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, p. 179, prose (auxiliary; the printed
notion is `r(G)`).
Catalogue: qt-def-number-of-irreducible-representations-of-a-finite-group. -/
noncomputable def isoOfAsModuleEquiv {V W : FDRep k G}
    (e : Representation.asModule V.ρ ≃ₗ[MonoidAlgebra k G] Representation.asModule W.ρ) :
    V ≅ W :=
  Action.mkIso
    (LinearEquiv.toFGModuleCatIso
      ((Representation.asModuleEquiv V.ρ).symm ≪≫ₗ e.restrictScalars k ≪≫ₗ
        Representation.asModuleEquiv W.ρ))
    fun g => by
      ext v
      have h := e.map_smul (MonoidAlgebra.single g (1 : k))
        ((Representation.asModuleEquiv V.ρ).symm v)
      rw [Representation.single_smul, Representation.single_smul, one_smul, one_smul] at h
      exact h

/-- The `k`-linear map `v ↦ ∑ g, f (g⁻¹ v) g` from `V` into the group algebra.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, p. 179, prose (auxiliary; the printed
notion is `r(G)`).
Catalogue: qt-def-number-of-irreducible-representations-of-a-finite-group. -/
noncomputable def toRegularLin [Fintype G] (V : FDRep k G) (f : V →ₗ[k] k) :
    Representation.asModule V.ρ →ₗ[k] MonoidAlgebra k G :=
  ∑ g : G, MonoidAlgebra.lsingle g ∘ₗ f ∘ₗ V.ρ g⁻¹ ∘ₗ
    (Representation.asModuleEquiv V.ρ).toLinearMap

/-- The value of `toRegularLin` at a vector.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, p. 179, prose (auxiliary; the printed
notion is `r(G)`).
Catalogue: qt-def-number-of-irreducible-representations-of-a-finite-group. -/
theorem toRegularLin_apply [Fintype G] (V : FDRep k G) (f : V →ₗ[k] k)
    (v : Representation.asModule V.ρ) :
    toRegularLin V f v =
      ∑ g : G, MonoidAlgebra.single g (f (V.ρ g⁻¹ (Representation.asModuleEquiv V.ρ v))) := by
  simp only [toRegularLin, LinearMap.coe_sum, LinearMap.coe_comp, LinearEquiv.coe_coe,
    Finset.sum_apply, Function.comp_apply, MonoidAlgebra.lsingle_apply]

/-- The map `v ↦ ∑ g, f (g⁻¹ v) g` is `k[G]`-linear.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, p. 179, prose (auxiliary; the printed
notion is `r(G)`).
Catalogue: qt-def-number-of-irreducible-representations-of-a-finite-group. -/
noncomputable def toRegular [Fintype G] (V : FDRep k G) (f : V →ₗ[k] k) :
    Representation.asModule V.ρ →ₗ[MonoidAlgebra k G] MonoidAlgebra k G :=
  MonoidAlgebra.equivariantOfLinearOfComm (toRegularLin V f) fun g v => by
    rw [Representation.single_smul, one_smul, smul_eq_mul, toRegularLin_apply, Finset.mul_sum]
    refine (toRegularLin_apply V f
      (V.ρ g (Representation.asModuleEquiv V.ρ v) : Representation.asModule V.ρ)).trans ?_
    refine Fintype.sum_equiv (Equiv.mulLeft g⁻¹) _ _ fun h => ?_
    rw [MonoidAlgebra.single_mul_single, one_mul, Equiv.coe_mulLeft, mul_inv_cancel_left,
      mul_inv_rev, inv_inv, map_mul]
    rfl

/-- For simple `V` and a nonzero functional `f`, the map into the group algebra is injective.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, p. 179, prose (auxiliary; the printed
notion is `r(G)`).
Catalogue: qt-def-number-of-irreducible-representations-of-a-finite-group. -/
theorem toRegular_injective [Fintype G] (V : FDRep k G) [Simple V] (f : V →ₗ[k] k)
    (hf : f ≠ 0) : Function.Injective (toRegular V f) := by
  have := (Representation.irreducible_iff_isSimpleModule_asModule V.ρ).1
    (isIrreducible_of_simple V)
  rw [← LinearMap.ker_eq_bot]
  refine (IsSimpleOrder.eq_bot_or_eq_top (LinearMap.ker (toRegular V f))).resolve_right
    fun h => hf ?_
  ext v
  have hv : toRegular V f ((Representation.asModuleEquiv V.ρ).symm v) = 0 := by
    rw [← LinearMap.mem_ker, h]
    trivial
  have := congrArg (fun x : MonoidAlgebra k G => x.coeff 1) hv
  classical
  simp only [toRegular, MonoidAlgebra.equivariantOfLinearOfComm, LinearMap.coe_mk,
    AddHom.coe_mk, toRegularLin_apply, LinearEquiv.apply_symm_apply, MonoidAlgebra.coeff_sum,
    MonoidAlgebra.coeff_single, Finsupp.coe_finsetSum, Finset.sum_apply,
    MonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, Finsupp.single_apply,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, inv_one, map_one, Module.End.one_apply]
    at this
  rw [LinearMap.zero_apply]
  exact this

/-- A simple object of `FDRep k G` carries a nonzero linear functional.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, p. 179, prose (the printed
notion is `r(G)`).
Catalogue: qt-def-number-of-irreducible-representations-of-a-finite-group. -/
theorem exists_dual_ne_zero (V : FDRep k G) [Simple V] : ∃ f : V →ₗ[k] k, f ≠ 0 := by
  have := nontrivial_of_simple V
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero k hv
  exact ⟨f, fun h => hf (by rw [h, LinearMap.zero_apply])⟩

/-- The image of a simple `V` in the group algebra, a `k[G]`-submodule of `k[G]`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, p. 179, prose (auxiliary; the printed
notion is `r(G)`).
Catalogue: qt-def-number-of-irreducible-representations-of-a-finite-group. -/
noncomputable def simpleSub [Fintype G] (V : FDRep k G) [Simple V] :
    Submodule (MonoidAlgebra k G) (MonoidAlgebra k G) :=
  LinearMap.range (toRegular V (Classical.choose (exists_dual_ne_zero V)))

/-- `V` as a `k[G]`-module is isomorphic to its image in the group algebra.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, p. 179, prose (auxiliary; the printed
notion is `r(G)`).
Catalogue: qt-def-number-of-irreducible-representations-of-a-finite-group. -/
noncomputable def equivSimpleSub [Fintype G] (V : FDRep k G) [Simple V] :
    Representation.asModule V.ρ ≃ₗ[MonoidAlgebra k G] simpleSub V :=
  LinearEquiv.ofInjective _
    (toRegular_injective V _ (Classical.choose_spec (exists_dual_ne_zero V)))

/-- The image of a simple `V` in the group algebra is a simple `k[G]`-module.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, p. 179, prose (auxiliary; the printed
notion is `r(G)`).
Catalogue: qt-def-number-of-irreducible-representations-of-a-finite-group. -/
theorem isSimpleModule_simpleSub [Fintype G] (V : FDRep k G) [Simple V] :
    IsSimpleModule (MonoidAlgebra k G) (simpleSub V) := by
  have := (Representation.irreducible_iff_isSimpleModule_asModule V.ρ).1
    (isIrreducible_of_simple V)
  exact IsSimpleModule.congr (equivSimpleSub V).symm

/-- A morphism of `FDRep k G` intertwines the actions, pointwise.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, p. 179, prose (the printed
notion is `r(G)`).
Catalogue: qt-def-number-of-irreducible-representations-of-a-finite-group. -/
theorem hom_comm_apply {Y V : FDRep k G} (f : Y ⟶ V) (g : G) (y : Y) :
    f (Y.ρ g y) = V.ρ g (f y) :=
  ConcreteCategory.congr_hom (f.comm g) y

/-- The image of a morphism of `FDRep k G`, as a subrepresentation.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, p. 179, prose (auxiliary; the printed
notion is `r(G)`).
Catalogue: qt-def-number-of-irreducible-representations-of-a-finite-group. -/
def rangeSub {Y V : FDRep k G} (f : Y ⟶ V) : Subrepresentation V.ρ where
  toSubmodule := LinearMap.range f.hom.hom.hom
  apply_mem_toSubmodule g := by
    rintro _ ⟨y, rfl⟩
    exact ⟨Y.ρ g y, hom_comm_apply f g y⟩

/-- The kernel of a morphism of `FDRep k G`, as a subrepresentation.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, p. 179, prose (auxiliary; the printed
notion is `r(G)`).
Catalogue: qt-def-number-of-irreducible-representations-of-a-finite-group. -/
def kerSub {Y V : FDRep k G} (f : Y ⟶ V) : Subrepresentation Y.ρ where
  toSubmodule := LinearMap.ker f.hom.hom.hom
  apply_mem_toSubmodule g y hy := by
    change f (Y.ρ g y) = 0
    rw [hom_comm_apply, show f y = 0 from hy, map_zero]

/-- An isomorphism of `FDRep k G` from a `k`-linear equivalence intertwining the actions.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, p. 179, prose (auxiliary; the printed
notion is `r(G)`).
Catalogue: qt-def-number-of-irreducible-representations-of-a-finite-group. -/
noncomputable def isoOfLinearEquiv {V W : FDRep k G} (e : V ≃ₗ[k] W)
    (h : ∀ g v, e (V.ρ g v) = W.ρ g (e v)) : V ≅ W :=
  Action.mkIso e.toFGModuleCatIso fun g => by
    ext v
    exact h g v

/-- An irreducible representation is a simple object of `FDRep k G`, over any field.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, p. 179, prose (auxiliary; the printed
notion is `r(G)`).
Catalogue: qt-def-number-of-irreducible-representations-of-a-finite-group. -/
theorem simple_of_isIrreducible (V : FDRep k G) (hV : Representation.IsIrreducible V.ρ) :
    Simple V where
  mono_isIso_iff_nonzero {Y} f _ := by
    constructor
    · intro hiso h0
      rw [h0] at hiso
      have hid : 𝟙 V = 0 := by rw [← IsIso.inv_hom_id (0 : Y ⟶ V), Limits.comp_zero]
      apply (bot_ne_top : (⊥ : Subrepresentation V.ρ) ≠ ⊤)
      ext v
      refine ⟨fun _ => trivial, fun _ => ?_⟩
      have hv := ConcreteCategory.congr_hom hid v
      rw [ConcreteCategory.id_apply, zero_apply'] at hv
      rw [hv]
      exact (⊥ : Subrepresentation V.ρ).toSubmodule.zero_mem
    · intro hf
      have hr : rangeSub f = ⊤ := (hV.eq_bot_or_eq_top (rangeSub f)).resolve_left fun h =>
        hf (ConcreteCategory.hom_ext _ _ fun y => by
          have hy : f y ∈ rangeSub f := ⟨y, rfl⟩
          rw [h] at hy
          exact hy)
      have hsurj : Function.Surjective f.hom.hom.hom := fun v => by
        have hv : v ∈ rangeSub f := by rw [hr]; trivial
        exact hv
      have hj : subInclusion Y (kerSub f) ≫ f = 0 ≫ f :=
        ConcreteCategory.hom_ext _ _ fun y => by
          rw [Limits.zero_comp, ConcreteCategory.comp_apply, zero_apply']
          exact y.2
      have hj0 := (cancel_mono f).1 hj
      have hinj : Function.Injective f.hom.hom.hom := by
        rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
        intro y hy
        have h0 := ConcreteCategory.congr_hom hj0 ⟨y, hy⟩
        rw [zero_apply'] at h0
        exact h0
      let i := isoOfLinearEquiv (LinearEquiv.ofBijective f.hom.hom.hom ⟨hinj, hsurj⟩)
        fun g y => hom_comm_apply f g y
      have hi : i.hom = f := ConcreteCategory.hom_ext _ _ fun y => rfl
      rw [← hi]
      infer_instance

/-- The trivial representation of `G` on `k` is irreducible.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, p. 179, prose (auxiliary; the printed
notion is `r(G)`).
Catalogue: qt-def-number-of-irreducible-representations-of-a-finite-group. -/
theorem isIrreducible_trivial :
    Representation.IsIrreducible (FDRep.of (Representation.trivial k G k)).ρ := by
  refine { exists_pair_ne := ⟨⊥, ⊤, fun h => ?_⟩, eq_bot_or_eq_top := fun W => ?_ }
  · have h1 : (1 : k) ∈ (⊤ : Subrepresentation (FDRep.of (Representation.trivial k G k)).ρ) :=
      trivial
    rw [← h] at h1
    exact one_ne_zero h1
  · rcases eq_bot_or_eq_top W.toSubmodule with h | h
    · exact Or.inl (Subrepresentation.toSubmodule_injective h)
    · exact Or.inr (Subrepresentation.toSubmodule_injective h)

end ProjectiveCharacterFurtherChecks

namespace FDRep

open CategoryTheory ProjectiveCharacterFurtherChecks

universe u v

variable (k : Type u) (G : Type v) [Field k] [Group G]

/-- For a finite group `G` and any field `k`, there are finitely many isomorphism classes of
irreducible representations of `G` over `k`: each one embeds into the group
algebra `k[G]`, and the classes inject into the finite set of isotypic components of `k[G]`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, p. 179, prose.
See more: dijkgraaf-witten-topological-gauge-theories, p. 50, prose.
Catalogue: qt-def-number-of-irreducible-representations-of-a-finite-group. -/
theorem finite_irreducibleClass [Finite G] : Finite (IrreducibleClass k G) := by
  classical
  have := Fintype.ofFinite G
  have : IsNoetherian (MonoidAlgebra k G) (MonoidAlgebra k G) :=
    isNoetherian_of_tower k inferInstance
  let F : IrreducibleClass k G → isotypicComponents (MonoidAlgebra k G) (MonoidAlgebra k G) :=
    fun q =>
      have := (Quot.out q).2
      have := isSimpleModule_simpleSub (Quot.out q).1
      ⟨isotypicComponent _ _ (simpleSub (Quot.out q).1), simpleSub (Quot.out q).1, this, rfl⟩
  refine Finite.of_injective F fun q₁ q₂ h => ?_
  have h₁ := (Quot.out q₁).2
  have h₂ := (Quot.out q₂).2
  have s₁ := isSimpleModule_simpleSub (Quot.out q₁).1
  have s₂ := isSimpleModule_simpleSub (Quot.out q₂).1
  have hc : isotypicComponent (MonoidAlgebra k G) (MonoidAlgebra k G) (simpleSub (Quot.out q₁).1)
      = isotypicComponent _ _ (simpleSub (Quot.out q₂).1) := congrArg Subtype.val h
  have hle : simpleSub (Quot.out q₂).1 ≤
      isotypicComponent (MonoidAlgebra k G) (MonoidAlgebra k G) (simpleSub (Quot.out q₁).1) :=
    hc ▸ Submodule.le_isotypicComponent _
  obtain ⟨e⟩ := isIsotypicOfType_submodule_iff.mp
    (IsIsotypicOfType.isotypicComponent (MonoidAlgebra k G) (MonoidAlgebra k G)
      (simpleSub (Quot.out q₁).1)) _ hle
  have i := isoOfAsModuleEquiv
    (equivSimpleSub (Quot.out q₁).1 ≪≫ₗ e.symm ≪≫ₗ (equivSimpleSub (Quot.out q₂).1).symm)
  rw [← Quot.out_eq q₁, ← Quot.out_eq q₂]
  exact Quot.sound ⟨i⟩

/-- For a finite group `G` and any field `k`, `r(G) = numIrreducible k G` is positive: the class
set is finite, and the trivial representation on `k` is irreducible.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, p. 179, prose.
See more: dijkgraaf-witten-topological-gauge-theories, p. 50, prose.
Catalogue: qt-def-number-of-irreducible-representations-of-a-finite-group. -/
theorem numIrreducible_pos [Finite G] : 0 < numIrreducible k G := by
  have := finite_irreducibleClass k G
  have : Nonempty (IrreducibleClass k G) :=
    ⟨Quot.mk _ ⟨FDRep.of (Representation.trivial k G k),
      simple_of_isIrreducible _ (isIrreducible_trivial (k := k) (G := G))⟩⟩
  exact Nat.card_pos

end FDRep
