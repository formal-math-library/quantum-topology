import Canon.Published3.CharacterStack.EquivariantModule
import Canon.RepresentationTheory.Springer.Exotic.Grading
import Canon.RepresentationTheory.Springer.Exotic.Grading.SheafEquivariance.Sanity
import Mathlib.Algebra.Ring.Aut
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.Analysis.Complex.Basic
import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Matrix.Action
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.RepresentationTheory.Basic
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

section

universe u

open CategoryTheory Limits ZeroObject

attribute [local instance] HasDerivedCategory.standard

namespace AlgebraicGeometry.Scheme.Modules

/-- Over the empty base `S = ∅` the algebra `A_S` is the zero ring (`g̃_∅ = ∅`). Catches `A_S`
defined without the base change to `S` (`A` in place of `A_S`) or as functions on `S`.
Catalogue: rt-con-algebras-s-s-0-attached-exotic-t-structure-equivalences-modu. -/
theorem exoticAlgebra_subsingleton_of_isEmpty {Y Z S : Scheme.{u}} [IsEmpty S] (E : Y.Modules)
    (π : Y ⟶ Z) (s : S ⟶ Z) : Subsingleton (E.exoticAlgebra π s) := by
  have : IsEmpty ↥(Limits.pullback s π) :=
    ⟨fun x => IsEmpty.false ((Limits.pullback.fst s π).base x)⟩
  refine ⟨fun a b => MulOpposite.unop_injective (hom_ext _ _ fun U => ?_)⟩
  have := Module.subsingleton Γ(Limits.pullback s π, U)
    Γ((Scheme.Modules.pullback (Limits.pullback.snd s π)).obj E, U)
  ext x
  exact Subsingleton.elim _ _

/-- The zero bundle has `A_S = 0`: the pull-back `E_S` of `E = 0` is zero. Catches a carrier that
does not depend on `E` (functions `Γ(g̃_S, 𝒪)` in place of `End(E_S)ᵐᵒᵖ`).
Catalogue: rt-con-algebras-s-s-0-attached-exotic-t-structure-equivalences-modu. -/
theorem exoticAlgebra_zero_subsingleton {Y Z S : Scheme.{u}} (π : Y ⟶ Z) (s : S ⟶ Z) :
    Subsingleton ((0 : Y.Modules).exoticAlgebra π s) := by
  have h : IsZero ((Scheme.Modules.pullback (Limits.pullback.snd s π)).obj 0) :=
    Functor.map_isZero _ (isZero_zero _)
  exact ⟨fun a b => MulOpposite.unop_injective (h.eq_of_src _ _)⟩

/-- `A_S` is the opposite of `End(E_S)`: its product `f · g` is the composite `f ≫ g` (so that
`RHom(E_S, -)` lands in left `A_S`-modules). Catches `A_S = End(E_S)`.
Catalogue: rt-con-algebras-s-s-0-attached-exotic-t-structure-equivalences-modu. -/
theorem exoticAlgebra_mul_op {Y Z S : Scheme.{u}} (E : Y.Modules) (π : Y ⟶ Z) (s : S ⟶ Z)
    (f g : End ((Scheme.Modules.pullback (Limits.pullback.snd s π)).obj E)) :
    (MulOpposite.op f * MulOpposite.op g : E.exoticAlgebra π s) = MulOpposite.op (f ≫ g) :=
  rfl

/-- The algebra with the equivalence determines the exotic t-structure: `K` is in the heart of
`T_E` iff `RHom(E, K)` is a module (concentrated in degree `0`). Catches an equivalence whose
functor is not `RHom(E, -)` (shifted, or the inverse direction).
Catalogue: rt-con-algebras-s-s-0-attached-exotic-t-structure-equivalences-modu. -/
theorem IsTiltingGenerator.equivalence_heart_iff {X : Scheme.{u}} [IsLocallyNoetherian X]
    {E : X.Modules} [(homComplex E).HasRightDerivedFunctor
      (HomologicalComplex.quasiIso X.Modules (ComplexShape.up ℤ))]
    (hE : E.IsTiltingGenerator) (K : X.boundedDerivedCoh.FullSubcategory) :
    (E.tiltingLE 0 K.obj ∧ E.tiltingGE 0 K.obj) ↔
      ((hE.equivalence.functor.obj K).obj.IsLE 0 ∧ (hE.equivalence.functor.obj K).obj.IsGE 0) :=
  ⟨fun h => ⟨h.1.2, h.2.2⟩, fun h => ⟨⟨K.property, h.1⟩, ⟨K.property, h.2⟩⟩⟩

/-- An object `K` of the heart of `T_E` goes to a module: `RHom(E, K)` is a single
`(End E)ᵐᵒᵖ`-module placed in degree `0`. Catches an equivalence whose functor is shifted, or
which does not send the heart of `T_E` into the heart of the standard t-structure.
Catalogue: rt-con-algebras-s-s-0-attached-exotic-t-structure-equivalences-modu. -/
theorem IsTiltingGenerator.equivalence_obj_single_of_heart {X : Scheme.{u}}
    [IsLocallyNoetherian X] {E : X.Modules} [(homComplex E).HasRightDerivedFunctor
      (HomologicalComplex.quasiIso X.Modules (ComplexShape.up ℤ))]
    (hE : E.IsTiltingGenerator) (K : X.boundedDerivedCoh.FullSubcategory)
    (hl : E.tiltingLE 0 K.obj) (hg : E.tiltingGE 0 K.obj) :
    ∃ M : ModuleCat (End E)ᵐᵒᵖ, Nonempty ((hE.equivalence.functor.obj K).obj ≅
      (DerivedCategory.singleFunctor (ModuleCat (End E)ᵐᵒᵖ) 0).obj M) := by
  obtain ⟨h₁, h₂⟩ := (equivalence_heart_iff hE K).1 ⟨hl, hg⟩
  exact DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE _ 0

section GradedEndAlgebra

open ComplementaryLemmas MonoidalCategory CartesianMonoidalCategory MonObj
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)

namespace GradedEndAlgebra

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}
  [ModObj (multiplicativeGroup k) X] {I : Type u} [DecidableEq I] {E : I → X.left.Modules}

/-- The identity has weight `0`. -/
theorem one_mem_weight_zero (A : GradedEndAlgebra E) : (1 : End (∐ E)) ∈ A.weight 0 := by
  have := A.gradedRing
  exact SetLike.GradedOne.one_mem

/-- The weights add up under multiplication. -/
theorem mul_mem_weight (A : GradedEndAlgebra E) {m n : ℤ} {f g : End (∐ E)} (hf : f ∈ A.weight m)
    (hg : g ∈ A.weight n) : f * g ∈ A.weight (m + n) := by
  have := A.gradedRing
  exact SetLike.mul_mem_graded hf hg

/-- Every endomorphism is a sum of endomorphisms that have a weight. -/
theorem sum_components (A : GradedEndAlgebra E) (f : End (∐ E)) :
    ∃ s : Finset ℤ, ∃ c : ℤ → End (∐ E), (∀ n, c n ∈ A.weight n) ∧ ∑ n ∈ s, c n = f := by
  have := A.gradedRing
  classical
  exact ⟨(DirectSum.decompose A.weight f).support, fun n => DirectSum.decompose A.weight f n,
    fun n => (DirectSum.decompose A.weight f n).2, DirectSum.sum_support_decompose A.weight f⟩

/-- For the empty family the algebra is zero, so that all its elements have every weight. -/
theorem weight_eq_top_of_isEmpty [IsEmpty I] (A : GradedEndAlgebra E) (n : ℤ) : A.weight n = ⊤ :=
  eq_top_iff.2 fun f _ => by
    rw [show f = 0 from Sigma.hom_ext _ _ fun i => isEmptyElim i]
    exact zero_mem _

/-- The idempotents of the summands have weight `0`. -/
theorem summandIdem_mem (A : GradedEndAlgebra E) (i : I) :
    (show End (∐ E) from Sigma.desc fun l => if l = i then Sigma.ι E l else 0) ∈ A.weight 0 := by
  intro a b
  change Sigma.ι E a ≫ (Sigma.desc fun l => if l = i then Sigma.ι E l else 0) ≫ _ ∈ _
  rw [Sigma.ι_desc_assoc]
  split_ifs with h
  · rw [Sigma.ι_desc]
    by_cases hab : a = b
    · subst hab
      rw [Pi.single_eq_same]
      exact SheafEquivariance.id_mem_weight _
    · rw [Pi.single_eq_of_ne hab]
      exact zero_mem _
  · rw [zero_comp]
    exact zero_mem _

/-- The blocks of an endomorphism of weight `n` have weight `n`. -/
theorem summandIdem_mul_mul_mem (A : GradedEndAlgebra E) (i j : I) {n : ℤ} {f : End (∐ E)}
    (hf : f ∈ A.weight n) :
    (show End (∐ E) from Sigma.desc fun l => if l = i then Sigma.ι E l else 0) * f *
      (show End (∐ E) from Sigma.desc fun l => if l = j then Sigma.ι E l else 0) ∈
        A.weight n := by
  have h := A.mul_mem_weight (A.mul_mem_weight (A.summandIdem_mem i) hf) (A.summandIdem_mem j)
  rwa [zero_add, add_zero] at h

/-- The grading comes from the action of `𝔾ₘ` on `X`: a function `r` on `X` with
`r(t⁻¹ x) = t ^ n r(x)` acts on the sum `⊕ᵢ Eᵢ` with weight `n`. -/
theorem globalSMul_mem_weight {k : Type} [CommRing k] {X : Over (Spec (CommRingCat.of k))}
    [ModObj (multiplicativeGroup k) X] {I : Type} [DecidableEq I] {E : I → X.left.Modules}
    (A : GradedEndAlgebra E) {n : ℤ} {r : Γ(X.left, ⊤)}
    (hr : (snd (multiplicativeGroup k) X).left.appTop r =
      (γ[multiplicativeGroup k, X] : multiplicativeGroup k ⊗ X ⟶ X).left.appTop r *
        gmCharacter X n) : globalSMul (∐ E) r ∈ A.weight n := by
  intro a b
  change Sigma.ι E a ≫ globalSMul (∐ E) r ≫ _ ∈ _
  rw [← Category.assoc, ← globalSMul_naturality, Category.assoc, Sigma.ι_desc]
  by_cases hab : a = b
  · subst hab
    rw [Pi.single_eq_same, Category.comp_id]
    exact SheafEquivariance.globalSMul_mem_weight _ hr
  · rw [Pi.single_eq_of_ne hab, comp_zero]
    exact zero_mem _

section Point

attribute [local instance] ModObj.trivialAction

variable (k) [Fintype I] (w : I → ℤ)

/-- The graded matrix algebra: the scheme is a point, the modules are lines, and `𝔾ₘ` acts on the line
with index `i` through `t ^ w i`. For a regular nilpotent element the fibre of the Springer
resolution is a point, and the algebra of the source is of this form. -/
noncomputable def pointMatrices : GradedEndAlgebra (k := k)
    (X := 𝟙_ (Over (Spec (CommRingCat.of k)))) fun _ : I => SheafOfModules.unit _ where
  equivariant i := SheafEquivariance.line _ (w i)
  gradedRing := SheafEquivariance.gradedRingPoint k w

/-- In the graded matrix algebra the matrix entry from `i` to `j` has weight `w j - w i`. -/
theorem mem_weight_pointMatrices_iff {n : ℤ} {f : End (∐ fun _ : I =>
      (SheafOfModules.unit _ : (𝟙_ (Over (Spec (CommRingCat.of k)))).left.Modules))} :
    f ∈ (pointMatrices k w).weight n ↔ ∀ i j, w j - w i ≠ n →
      Sigma.ι (fun _ : I => (SheafOfModules.unit _ :
        (𝟙_ (Over (Spec (CommRingCat.of k)))).left.Modules)) i ≫ f ≫
          Sigma.desc (Pi.single j (𝟙 _)) = 0 :=
  forall₂_congr fun i j => SheafEquivariance.mem_weight_point_iff k (w i) (w j) n _

end Point

attribute [local instance] ModObj.regular in
/-- The modules must have equivariant structures: for the translations of the multiplicative group there
is no such graded algebra of a skyscraper sheaf. -/
theorem isEmpty_skyscraper :
    IsEmpty (GradedEndAlgebra (k := ℚ) fun _ : Unit => SheafEquivariance.skyscraperTwo) :=
  ⟨fun A => SheafEquivariance.isEmpty_skyscraperTwo.false (A.equivariant ())⟩

end GradedEndAlgebra

end GradedEndAlgebra

end AlgebraicGeometry.Scheme.Modules

namespace CategoryTheory

variable {C : Type*} [Category C] {I : Type*}

/-- Twisting is additive: `Ẽ_{i,λ}(μ) ≅ Ẽ_{i,λ+μ}`. Catches the twist by `-λ`.
Catalogue: rt-con-normalized-gradings-i-i-s-irreducible-exotic-objects-l-i-l-i. -/
theorem characterTwist_shift {Λ : Type*} [AddMonoid Λ] [HasShift C Λ] (E : I → C) (i : I)
    (l m : Λ) : Nonempty ((characterTwist E (i, l))⟦m⟧ ≅ characterTwist E (i, l + m)) :=
  ⟨((shiftFunctorAdd C l m).app (E i)).symm⟩

/-- `Ẽ_{i,0} ≅ Ẽ_i`: the zero character does not twist. Checks `characterTwist` is the twist of the given family at index `i`.
Catalogue: rt-con-normalized-gradings-i-i-s-irreducible-exotic-objects-l-i-l-i. -/
theorem characterTwist_zero {Λ : Type*} [AddMonoid Λ] [HasShift C Λ] (E : I → C) (i : I) :
    Nonempty (characterTwist E (i, (0 : Λ)) ≅ E i) :=
  ⟨(shiftFunctorZero C Λ).app (E i)⟩

/-- A normalized family at `i₀` (`Ẽ_{i₀} ≅ O(d)`) has `Ẽ_{i₀,λ} ≅ O(d + λ)`.
Catalogue: rt-con-normalized-gradings-i-i-s-irreducible-exotic-objects-l-i-l-i. -/
theorem IsTwistNormalized.characterTwist {Λ : Type*} [AddMonoid Λ] [HasShift C Λ] {E : I → C}
    {i₀ : I} {O : C} {d : Λ} (h : IsTwistNormalized E i₀ O d) (l : Λ) :
    Nonempty (CategoryTheory.characterTwist E (i₀, l) ≅ O⟦d + l⟧) := by
  obtain ⟨e⟩ := h
  exact ⟨(shiftFunctor C l).mapIso e ≪≫ ((shiftFunctorAdd C d l).app O).symm⟩

/-- Degenerate normalization: `Ẽ_{i₀}` is normalized against itself with the zero twist. Catches a
normalization twisting by a fixed nonzero amount besides `d`.
Catalogue: rt-con-normalized-gradings-i-i-s-irreducible-exotic-objects-l-i-l-i. -/
theorem isTwistNormalized_self {Λ : Type*} [AddMonoid Λ] [HasShift C Λ] (E : I → C) (i₀ : I) :
    IsTwistNormalized E i₀ (E i₀) (0 : Λ) :=
  ⟨((shiftFunctorZero C Λ).app (E i₀)).symm⟩

variable (k : Type*) [Field k] [Preadditive C] [Linear k C] [HasShift C ℤ] {P L : I → C}

/-- Ext-duality: `Hom(P_i, L_j) = 0` for `i ≠ j`. Catches a duality without the Kronecker `δ_{ij}`.
Catalogue: rt-con-normalized-gradings-i-i-s-irreducible-exotic-objects-l-i-l-i. -/
theorem IsExtDualFamily.subsingleton_of_ne (h : IsExtDualFamily k P L) {i j : I} (hij : i ≠ j)
    (n : ℤ) : Subsingleton (P i ⟶ (L j)⟦n⟧) :=
  rank_zero_iff.1 ((h i j n).2 fun hc => hij hc.1)

/-- Ext-duality: `Hom(P_i, L_i)` is nonzero (it is `k`). Catches the empty-family duality
(`rank = 0` everywhere) and a duality with `L_i` orthogonal to its own projective.
Catalogue: rt-con-normalized-gradings-i-i-s-irreducible-exotic-objects-l-i-l-i. -/
theorem IsExtDualFamily.nontrivial_self (h : IsExtDualFamily k P L) (i : I) :
    Nontrivial (P i ⟶ (L i)⟦(0 : ℤ)⟧) :=
  rank_pos_iff_nontrivial.1 (by rw [(h i i 0).1 ⟨rfl, rfl⟩]; exact zero_lt_one)

/-- Ext-duality kills the higher Ext: `Hom(P_i, L_i[n]) = 0` for `n ≠ 0`. Catches the duality
stated for `Hom` only, not for `Ext^•`.
Catalogue: rt-con-normalized-gradings-i-i-s-irreducible-exotic-objects-l-i-l-i. -/
theorem IsExtDualFamily.subsingleton_shift (h : IsExtDualFamily k P L) (i : I) {n : ℤ}
    (hn : n ≠ 0) : Subsingleton (P i ⟶ (L i)⟦n⟧) :=
  rank_zero_iff.1 ((h i i n).2 fun hc => hn hc.2)

namespace Triangulated.TStructure

variable {D : Type*} [Category D] [HasZeroObject C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Preadditive D] [HasZeroObject D]
  [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- Along the identity, `t` is induced by itself. Catches halves matched crosswise (`le` against
`ge`) or with an index shift.
Catalogue: rt-con-perverse-coherent-t-structure. -/
theorem isInducedAlong_id (t : TStructure C) : t.IsInducedAlong (𝟭 C) t :=
  fun _ _ => ⟨Iff.rfl, Iff.rfl⟩

/-- The induced t-structure is unique. Catches the definition by t-exactness alone, which does
not determine `t`.
Catalogue: rt-con-perverse-coherent-t-structure. -/
theorem IsInducedAlong.le_eq {F : C ⥤ D} {t' : TStructure D} {t₁ t₂ : TStructure C}
    (h₁ : IsInducedAlong F t' t₁) (h₂ : IsInducedAlong F t' t₂) (n : ℤ) : t₁.le n = t₂.le n :=
  funext fun K => propext ((h₁ n K).1.trans (h₂ n K).1.symm)

/-- `F` reflects the heart: if `F K` is perverse coherent, `K` is in the heart of `t`.
Catalogue: rt-con-perverse-coherent-t-structure. -/
theorem IsInducedAlong.mem_heart {F : C ⥤ D} {t' : TStructure D} {t : TStructure C}
    (h : IsInducedAlong F t' t) (K : C) (hl : t'.le 0 (F.obj K)) (hg : t'.ge 0 (F.obj K)) :
    t.le 0 K ∧ t.ge 0 K :=
  ⟨((h 0 K).1).2 hl, ((h 0 K).2).2 hg⟩

end Triangulated.TStructure

end CategoryTheory

namespace Representation

variable {k G A : Type*} [CommRing k] [Monoid G] [Ring A] [MulSemiringAction G A]

/-- `A` with its own `G`-action is a `G`-equivariant `A`-module. Catches the untwisted law
`g(a m) = a (g m)`, false for `A` unless `G` fixes `A`.
Catalogue: rt-con-category-ge-equivariant-a0e-modules-tensor-actions. -/
theorem isEquivariantModule_self [Algebra k A] [SMulCommClass G k A] :
    IsEquivariantModule (A := A) (DistribMulAction.toModuleEnd k A : Representation k G A) :=
  fun g a b => by
    change g • (a * b) = (g • a) * (g • b)
    exact smul_mul' g a b

/-- `Rep(G)` acts: for an equivariant `M` and a representation `V`, `M ⊗ V` with the diagonal
action is equivariant (characterisation of the `Rep(G_e)`-action). Catches a law not preserved by
the diagonal action (e.g. one twisting by `g⁻¹` on one side only).
Catalogue: rt-con-category-ge-equivariant-a0e-modules-tensor-actions. -/
theorem IsEquivariantModule.tprod {M V : Type*} [AddCommGroup M] [Module k M] [Module A M]
    [SMulCommClass k A M] [AddCommGroup V] [Module k V] {ρ : Representation k G M}
    (hρ : IsEquivariantModule (A := A) ρ) (σ : Representation k G V) :
    IsEquivariantModule (A := A) (Representation.tprod ρ σ) := by
  intro g a x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul m v =>
    rw [tprod_apply, TensorProduct.smul_tmul', TensorProduct.map_tmul, TensorProduct.map_tmul,
      hρ, TensorProduct.smul_tmul']
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]

/-- Agreement with Mathlib: for a `G`-action on `M` by `k`-linear maps, `IsEquivariantModule` is
`SMulDistribClass G A M` (`g • a • m = (g • a) • g • m`).
Catalogue: rt-con-category-ge-equivariant-a0e-modules-tensor-actions. -/
theorem isEquivariantModule_toModuleEnd_iff {M : Type*} [AddCommGroup M] [Module k M] [Module A M]
    [DistribMulAction G M] [SMulCommClass G k M] :
    IsEquivariantModule (A := A) (DistribMulAction.toModuleEnd k M : Representation k G M) ↔
      SMulDistribClass G A M :=
  ⟨fun h => ⟨h⟩, fun h => h.1⟩

/-- Degenerate case: every representation on the zero module is equivariant.
Catalogue: rt-con-category-ge-equivariant-a0e-modules-tensor-actions. -/
theorem isEquivariantModule_of_subsingleton {M : Type*} [AddCommGroup M] [Module k M]
    [Module A M] [Subsingleton M] (ρ : Representation k G M) : IsEquivariantModule (A := A) ρ :=
  fun _ _ _ => Subsingleton.elim _ _

/-- Non-instance: the trivial representation of `RingAut (ℤ × ℤ)` on the ring `ℤ × ℤ` is not
equivariant (the swap moves `(1, 0)` but not `(1, 1)`).
Catalogue: rt-con-category-ge-equivariant-a0e-modules-tensor-actions. -/
theorem not_isEquivariantModule_trivial_prod :
    ¬ IsEquivariantModule (k := ℤ) (A := ℤ × ℤ)
      (Representation.trivial ℤ (RingAut (ℤ × ℤ)) (ℤ × ℤ)) := by
  intro h
  have := h (RingEquiv.prodComm : RingAut (ℤ × ℤ)) ((1, 0) : ℤ × ℤ) ((1, 1) : ℤ × ℤ)
  simp [RingAut.smul_def] at this

end Representation

namespace FGEquivariantModuleCat

open scoped TensorProduct Matrix
open LaurentPolynomial (T)

section Tests

variable {k : Type u} {H A : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [Ring A]
  [Algebra k A] {P : RightComodule k H A} {hP : P.IsAlgebraCoaction}

/-- The points of `G` act through the coaction: `g m = ∑ g(hᵢ) mᵢ` if the coaction of `m` is
`∑ mᵢ ⊗ hᵢ`. -/
theorem ρ_apply (M : FGEquivariantModuleCat hP) (g : WithConv (H →ₐ[k] k)) (m : M.carrier) :
    M.ρ g m = M.coaction.reynolds g.ofConv.toLinearMap m :=
  rfl

/-- Morphisms are linear over `k`. -/
theorem Hom.map_smul_of_tower {M N : FGEquivariantModuleCat hP} (f : M ⟶ N) (c : k)
    (m : M.carrier) : f.hom (c • m) = c • f.hom m :=
  f.hom.map_smul_of_tower c m

/-- Morphisms commute with the action of the points of `G`. -/
theorem Hom.map_ρ {M N : FGEquivariantModuleCat hP} (f : M ⟶ N) (g : WithConv (H →ₐ[k] k))
    (m : M.carrier) : f.hom (M.ρ g m) = N.ρ g (f.hom m) := by
  have h : N.coaction.coact (f.hom m) =
      (f.hom.restrictScalars k).rTensor H (M.coaction.coact m) := LinearMap.congr_fun f.comm m
  rw [ρ_apply, ρ_apply, RightComodule.reynolds_apply, RightComodule.reynolds_apply, h,
    RightComodule.rid_lTensor_rTensor]
  rfl

/-- The points of `G` act on modules and on the algebra with `g (a m) = (g a) (g m)`. -/
theorem ρ_smul (M : FGEquivariantModuleCat hP) (g : WithConv (H →ₐ[k] k)) (a : A)
    (m : M.carrier) : M.ρ g (a • m) = P.reynolds g.ofConv.toLinearMap a • M.ρ g m := by
  have key (s : A ⊗[k] H) (t : M.carrier ⊗[k] H) : TensorProduct.rid k M.carrier
      (g.ofConv.toLinearMap.lTensor M.carrier
        (TensorProduct.map₂ (Algebra.lsmul k k M.carrier).toLinearMap (LinearMap.mul k H) s t)) =
      TensorProduct.rid k A (g.ofConv.toLinearMap.lTensor A s) •
        TensorProduct.rid k M.carrier (g.ofConv.toLinearMap.lTensor M.carrier t) := by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb, add_smul]
    | tmul a h =>
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [map_add, ha, hb, smul_add]
      | tmul m c => simp [mul_smul, smul_comm (g.ofConv c)]
  rw [ρ_apply, RightComodule.reynolds_apply, M.coact_smul, key]
  rfl

/-- On `M ⊗ V` the points of `G` act diagonally: `g (m ⊗ v) = g m ⊗ g v`. -/
theorem tensorObj_ρ_tmul (M : FGEquivariantModuleCat hP) (V : FDComod k H)
    (g : WithConv (H →ₐ[k] k)) (m : M.carrier) (v : V) :
    (M.tensorObj V).ρ g (show (M.tensorObj V).carrier from m ⊗ₜ[k] v) =
      (M.ρ g m ⊗ₜ[k] TensorProduct.rid k V (g.ofConv.toLinearMap.lTensor V (V.coact v)) :
        M.carrier ⊗[k] V) := by
  have key (s : M.carrier ⊗[k] H) (t : V ⊗[k] H) : TensorProduct.rid k (M.carrier ⊗[k] V)
      (g.ofConv.toLinearMap.lTensor (M.carrier ⊗[k] V)
        ((LinearMap.mul' k H).lTensor (M.carrier ⊗[k] V)
          (TensorProduct.tensorTensorTensorComm k M.carrier H V H (s ⊗ₜ[k] t)))) =
      TensorProduct.rid k M.carrier (g.ofConv.toLinearMap.lTensor M.carrier s) ⊗ₜ[k]
        TensorProduct.rid k V (g.ofConv.toLinearMap.lTensor V t) := by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, TensorProduct.add_tmul, ha, hb]
    | tmul m h =>
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [map_add, TensorProduct.tmul_add, ha, hb]
      | tmul v c =>
        simp [TensorProduct.smul_tmul', TensorProduct.tmul_smul, mul_smul, smul_comm (g.ofConv h)]
  exact key (M.coaction.coact m) (V.coact v)

/-- The product with the zero representation is zero. -/
theorem tensorObj_subsingleton_of_finrank_eq_zero (M : FGEquivariantModuleCat hP)
    (V : FDComod k H) (hV : Module.finrank k V = 0) : Subsingleton (M.tensorObj V).carrier := by
  have : Subsingleton V := Module.finrank_zero_iff.mp hV
  change Subsingleton (M.carrier ⊗[k] V)
  infer_instance

end Tests

section Regular

variable {k A : Type u} {H : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [Ring A]
  [Algebra k A] {P : RightComodule k H A} (hP : P.IsAlgebraCoaction)

/-- The algebra `A` with its action of `G`, as a module over itself. -/
noncomputable def self : FGEquivariantModuleCat hP where
  carrier := A
  coaction := P
  coact_smul a b := by
    have key (s t : A ⊗[k] H) : s * t =
        TensorProduct.map₂ (Algebra.lsmul k k A).toLinearMap (LinearMap.mul k H) s t := by
      induction s using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [add_mul, map_add, LinearMap.add_apply, ha, hb]
      | tmul a h =>
        induction t using TensorProduct.induction_on with
        | zero => simp
        | add a b ha hb => simp only [mul_add, map_add, ha, hb]
        | tmul m c => simp
    rw [smul_eq_mul, hP.coact_mul, key]

/-- The points of `G` act on the algebra `A` by automorphisms. -/
noncomputable abbrev pointsAction : MulSemiringAction (WithConv (H →ₐ[k] k)) A where
  smul g a := (self hP).ρ g a
  one_smul a := LinearMap.congr_fun (self hP).ρ.map_one a
  mul_smul g h a := LinearMap.congr_fun ((self hP).ρ.map_mul g h) a
  smul_zero g := map_zero ((self hP).ρ g)
  smul_add g a b := map_add ((self hP).ρ g) a b
  smul_one g := by
    change TensorProduct.rid k A (g.ofConv.toLinearMap.lTensor A (P.coact 1)) = 1
    rw [hP.coact_one, Algebra.TensorProduct.one_def, LinearMap.lTensor_tmul]
    simp
  smul_mul g a b := (self hP).ρ_smul g a b

/-- The abstract group of the points of `G` acts on the objects of the category as on equivariant
modules for abstract groups. -/
theorem isEquivariantModule_ρ (M : FGEquivariantModuleCat hP) :
    letI := pointsAction hP
    Representation.IsEquivariantModule (A := A) M.ρ :=
  fun g a m => M.ρ_smul g a m

end Regular

section Commutative

variable {k H A : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing A] [Algebra k A]
  {P : RightComodule k H A} (hP : P.IsAlgebraCoaction)

/-- For a commutative algebra `A` the objects are equivariant modules over `A`, that is equivariant
sheaves on the affine scheme of `A`. -/
noncomputable def toEquivariantModule :
    FGEquivariantModuleCat hP ⥤ Published3.EquivariantModule P where
  obj M :=
    { comod :=
        { carrier := M.carrier
          coact := M.coaction.coact
          coassoc := M.coaction.coassoc
          counit := LinearMap.ext fun m => (TensorProduct.rid k M.carrier).injective
            ((LinearMap.congr_fun M.coaction.coact_counit m).trans (by simp)) }
      coact_smul := M.coact_smul }
  map f := ⟨f.hom, f.comm⟩

/-- The morphisms are the equivariant maps of modules. -/
def fullyFaithfulToEquivariantModule : (toEquivariantModule hP).FullyFaithful where
  preimage f := ⟨f.toLinearMap, f.comm⟩

/-- The objects are the equivariant modules that are finitely generated. -/
theorem essImage_toEquivariantModule_iff (N : Published3.EquivariantModule P) :
    (toEquivariantModule hP).essImage N ↔ Module.Finite A N.comod.carrier := by
  refine ⟨fun ⟨M, ⟨e⟩⟩ => ?_, fun h => ?_⟩
  · have hs : Function.Surjective e.hom.toLinearMap := fun n =>
      ⟨e.inv.toLinearMap n, LinearMap.congr_fun
        (congrArg RightComodule.EquivariantModule.Hom.toLinearMap e.inv_hom_id) n⟩
    have : Module.Finite A ((toEquivariantModule hP).obj M).comod.carrier := M.isFinite
    exact Module.Finite.of_surjective e.hom.toLinearMap hs
  · let M : FGEquivariantModuleCat hP :=
      { carrier := N.comod.carrier
        coaction :=
          { coact := N.comod.coact
            coassoc := N.comod.coassoc
            coact_counit := LinearMap.ext fun m => by simp [N.comod.counit_apply] }
        coact_smul := N.coact_smul }
    have h₁ : N.comod.coact ∘ₗ (LinearMap.id (R := A) (M := N.comod.carrier)).restrictScalars k =
        ((LinearMap.id (R := A) (M := N.comod.carrier)).restrictScalars k).rTensor H ∘ₗ
          N.comod.coact := by
      rw [LinearMap.restrictScalars_id, LinearMap.rTensor_id, LinearMap.comp_id, LinearMap.id_comp]
    exact ⟨M, ⟨⟨⟨LinearMap.id, h₁⟩, ⟨LinearMap.id, h₁⟩, rfl, rfl⟩⟩⟩

end Commutative

section Matrices

variable (k : Type u) [Field k] {I : Type u} [Fintype I] [DecidableEq I] (w : I → ℤ)

/-- The coaction of the vectors. -/
noncomputable def vectorCoact : (I → k) →ₗ[k] (I → k) ⊗[k] LaurentPolynomial k :=
  (Pi.basisFun k I).constr k fun i => Pi.single i (1 : k) ⊗ₜ T (w i)

theorem vectorCoact_single (i : I) (x : k) :
    vectorCoact k w (Pi.single i x) = Pi.single i x ⊗ₜ T (w i) := by
  have h := (Pi.basisFun k I).constr_basis k
    (fun i => (Pi.single i (1 : k) : I → k) ⊗ₜ[k] (T (w i) : LaurentPolynomial k)) i
  rw [Pi.basisFun_apply] at h
  have hx : (Pi.single i x : I → k) = x • Pi.single i 1 := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [hx, map_smul, vectorCoact, h, TensorProduct.smul_tmul']

/-- The representation of `𝔾ₘ` on the space `k ^ I` in which `t` acts on the coordinate with index `i`
through `t ^ w i`. -/
noncomputable def weightVectors : RightComodule k (LaurentPolynomial k) (I → k) where
  coact := vectorCoact k w
  coassoc := (Pi.basisFun k I).ext fun i => by simp [vectorCoact_single]
  coact_counit := (Pi.basisFun k I).ext fun i => by simp [vectorCoact_single]

/-- The coaction of the matrices. -/
noncomputable def matrixCoact : Matrix I I k →ₗ[k] Matrix I I k ⊗[k] LaurentPolynomial k :=
  (Matrix.stdBasis k I I).constr k fun p =>
    Matrix.single p.1 p.2 (1 : k) ⊗ₜ T (w p.1 - w p.2)

theorem matrixCoact_single (i j : I) (x : k) : matrixCoact k w (Matrix.single i j x) =
    Matrix.single i j x ⊗ₜ T (w i - w j) := by
  have h := (Matrix.stdBasis k I I).constr_basis k
    (fun p => Matrix.single p.1 p.2 (1 : k) ⊗ₜ[k] (T (w p.1 - w p.2) : LaurentPolynomial k)) (i, j)
  rw [Matrix.stdBasis_eq_single] at h
  have hx : Matrix.single i j x = x • Matrix.single i j 1 := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [hx, map_smul, matrixCoact, h, TensorProduct.smul_tmul']

/-- The action of `𝔾ₘ` on the algebra of matrices by conjugation. -/
noncomputable def weightMatrices : RightComodule k (LaurentPolynomial k) (Matrix I I k) where
  coact := matrixCoact k w
  coassoc := (Matrix.stdBasis k I I).ext fun ⟨i, j⟩ => by
    simp [Matrix.stdBasis_eq_single, matrixCoact_single]
  coact_counit := (Matrix.stdBasis k I I).ext fun ⟨i, j⟩ => by
    simp [Matrix.stdBasis_eq_single, matrixCoact_single]

theorem isAlgebraCoaction_weightMatrices : (weightMatrices k w).IsAlgebraCoaction where
  coact_one := by
    change matrixCoact k w 1 = 1
    rw [← Matrix.diagonal_one, ← Matrix.sum_single_eq_diagonal, map_sum]
    simp_rw [matrixCoact_single, sub_self, LaurentPolynomial.T_zero]
    rw [← TensorProduct.sum_tmul, Matrix.sum_single_eq_diagonal, Matrix.diagonal_one]
    rfl
  coact_mul a b := by
    change matrixCoact k w (a * b) = matrixCoact k w a * matrixCoact k w b
    induction a using Matrix.induction_on' with
    | h_zero => rw [zero_mul, map_zero, zero_mul]
    | h_add p q hp hq => rw [add_mul, map_add, map_add, hp, hq, add_mul]
    | h_std_basis i j x =>
      induction b using Matrix.induction_on' with
      | h_zero => rw [mul_zero, map_zero, mul_zero]
      | h_add p q hp hq => rw [mul_add, map_add, map_add, hp, hq, mul_add]
      | h_std_basis l m y =>
        rw [matrixCoact_single, matrixCoact_single, Algebra.TensorProduct.tmul_mul_tmul,
          ← LaurentPolynomial.T_add]
        by_cases hjl : j = l
        · subst hjl
          rw [Matrix.single_mul_single_same, matrixCoact_single, sub_add_sub_cancel]
        · rw [Matrix.single_mul_single_of_ne _ _ _ _ hjl, map_zero, TensorProduct.zero_tmul]

instance : Module.Finite (Matrix I I k) (I → k) := .of_restrictScalars_finite k _ _

/-- The natural module of the matrix algebra. -/
noncomputable def naturalModule :
    FGEquivariantModuleCat (isAlgebraCoaction_weightMatrices k w) where
  carrier := I → k
  coaction := weightVectors k w
  coact_smul a m := by
    change vectorCoact k w (a • m) = TensorProduct.map₂ (Algebra.lsmul k k (I → k)).toLinearMap
      (LinearMap.mul k (LaurentPolynomial k)) (matrixCoact k w a) (vectorCoact k w m)
    induction a using Matrix.induction_on' with
    | h_zero => simp only [zero_smul, map_zero, LinearMap.zero_apply]
    | h_add p q hp hq => simp only [add_smul, map_add, LinearMap.add_apply, hp, hq]
    | h_std_basis i j x =>
      rw [← Finset.univ_sum_single m, Finset.smul_sum, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [matrixCoact_single, vectorCoact_single, TensorProduct.map₂_apply_tmul,
        TensorProduct.map_tmul, LinearMap.mul_apply', ← LaurentPolynomial.T_add]
      change vectorCoact k w (Matrix.single i j x *ᵥ Pi.single l (m l)) =
        (Matrix.single i j x *ᵥ Pi.single l (m l)) ⊗ₜ _
      rw [Matrix.single_mulVec_eq]
      by_cases hjl : l = j
      · subst hjl
        rw [map_smul, vectorCoact_single, sub_add_cancel, TensorProduct.smul_tmul']
      · rw [Pi.single_eq_of_ne' hjl, mul_zero, zero_smul, map_zero, TensorProduct.zero_tmul]

/-- If the weights of two coordinates differ, then no nonzero object has the trivial action of `𝔾ₘ`. -/
theorem subsingleton_of_coact_eq {i j : I} (hij : w i ≠ w j)
    (M : FGEquivariantModuleCat (isAlgebraCoaction_weightMatrices k w))
    (h : ∀ m : M.carrier, M.coaction.coact m = m ⊗ₜ 1) : Subsingleton M.carrier := by
  let c : LaurentPolynomial k →ₗ[k] k :=
    Finsupp.lapply 0 ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap
  have hc (n : ℤ) : c (T n) = if n = 0 then 1 else 0 := LaurentPolynomial.T_apply 0 n
  have hc₁ : c 1 = 1 := by rw [← LaurentPolynomial.T_zero, hc, if_pos rfl]
  have h₁ (m : M.carrier) : Matrix.single i j (1 : k) • m = 0 := by
    have h₂ : (Matrix.single i j (1 : k) • m) ⊗ₜ[k] (T 0 : LaurentPolynomial k) =
        (Matrix.single i j (1 : k) • m) ⊗ₜ[k] T (w i - w j) := by
      have h₃ := M.coact_smul (Matrix.single i j 1) m
      rw [h, h] at h₃
      refine h₃.trans ?_
      change TensorProduct.map₂ _ _ (matrixCoact k w (Matrix.single i j 1)) _ = _
      rw [matrixCoact_single, TensorProduct.map₂_apply_tmul, TensorProduct.map_tmul,
        LinearMap.mul_apply', mul_one]
      rfl
    have h₃ := congrArg (fun x => TensorProduct.rid k M.carrier (c.lTensor M.carrier x)) h₂
    simpa [hc, hc₁, sub_eq_zero, hij] using h₃
  have h₂ (m : M.carrier) (l : I) : Matrix.single l l (1 : k) • m = 0 := by
    have h₃ : Matrix.single l l (1 : k) =
        Matrix.single l i 1 * (Matrix.single i j 1 * Matrix.single j l 1) := by
      simp
    rw [h₃, mul_smul, mul_smul, h₁, smul_zero]
  refine ⟨fun a b => ?_⟩
  have h₃ (m : M.carrier) : m = 0 := by
    rw [← one_smul (Matrix I I k) m, ← Matrix.diagonal_one, ← Matrix.sum_single_eq_diagonal,
      Finset.sum_smul]
    exact Finset.sum_eq_zero fun l _ => h₂ m l
  rw [h₃ a, h₃ b]

end Matrices

section Algebraic

/-- The point `t` of the multiplicative group. -/
noncomputable def unitPoint (t : ℂˣ) : LaurentPolynomial ℂ →ₐ[ℂ] ℂ :=
  { LaurentPolynomial.eval₂ (RingHom.id ℂ) t with
    commutes' := fun r => LaurentPolynomial.eval₂_C (RingHom.id ℂ) t r }

theorem unitPoint_T (t : ℂˣ) (n : ℤ) : unitPoint t (T n) = (t ^ n : ℂˣ) :=
  LaurentPolynomial.eval₂_T (RingHom.id ℂ) t n

theorem unitPoint_toLaurent (t : ℂˣ) (p : Polynomial ℂ) :
    unitPoint t (Polynomial.toLaurent p) = p.eval (t : ℂ) :=
  LaurentPolynomial.eval₂_toLaurent (RingHom.id ℂ) t p

/-- Complex conjugation is not a Laurent polynomial. -/
theorem exists_unitPoint_ne_conj (p : LaurentPolynomial ℂ) :
    ∃ t : ℂˣ, unitPoint t p ≠ starRingEnd ℂ t := by
  by_contra! h
  obtain ⟨n, f, hf⟩ := LaurentPolynomial.exists_T_pow (p - T 1)
  have h₁ (t : ℂˣ) : f.eval (t : ℂ) = (starRingEnd ℂ t - t) * (t : ℂ) ^ n := by
    rw [← unitPoint_toLaurent, hf, map_mul, map_sub, h, unitPoint_T, unitPoint_T]
    simp
  have h₂ : f = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot f (Set.infinite_of_injective_forall_mem
      (f := fun m : ℕ => ((m : ℂ) + 1)) (fun a b hab => by simpa using hab) fun m => ?_)
    have hm : (m : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero m
    have h₃ := h₁ (Units.mk0 _ hm)
    simpa using h₃
  have h₄ := h₁ (Units.mk0 Complex.I Complex.I_ne_zero)
  rw [h₂, Polynomial.eval_zero, Units.val_mk0, Complex.conj_I] at h₄
  refine mul_ne_zero ?_ (pow_ne_zero n Complex.I_ne_zero) h₄.symm
  intro h₅
  have h₆ := congrArg Complex.im h₅
  norm_num at h₆

/-- The action of `G` on an object is algebraic: over the complex numbers there is no vector that
every `t` in the multiplicative group multiplies by the conjugate of `t`. -/
theorem eq_zero_of_ρ_eq_conj {A : Type} [Ring A] [Algebra ℂ A]
    {P : RightComodule ℂ (LaurentPolynomial ℂ) A} {hP : P.IsAlgebraCoaction}
    (M : FGEquivariantModuleCat hP) (m : M.carrier)
    (h : ∀ g : WithConv (LaurentPolynomial ℂ →ₐ[ℂ] ℂ),
      M.ρ g m = starRingEnd ℂ (g.ofConv (T 1)) • m) : m = 0 := by
  refine (Module.forall_dual_apply_eq_zero_iff ℂ m).1 fun φ => ?_
  by_contra hφ
  have key (g : LaurentPolynomial ℂ →ₐ[ℂ] ℂ) (x : M.carrier ⊗[ℂ] LaurentPolynomial ℂ) :
      g (TensorProduct.lid ℂ _ (φ.rTensor _ x)) =
        φ (TensorProduct.rid ℂ _ (g.toLinearMap.lTensor M.carrier x)) := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul m c => simp [mul_comm]
  obtain ⟨t, ht⟩ := exists_unitPoint_ne_conj
    ((φ m)⁻¹ • TensorProduct.lid ℂ _ (φ.rTensor _ (M.coaction.coact m)))
  refine ht ?_
  have h₁ : φ (M.ρ (WithConv.toConv (unitPoint t)) m) = starRingEnd ℂ t * φ m := by
    rw [h, map_smul, smul_eq_mul]
    congr 2
    exact (unitPoint_T t 1).trans (by rw [zpow_one])
  rw [map_smul, key, smul_eq_mul]
  refine (congrArg ((φ m)⁻¹ * ·) h₁).trans ?_
  rw [mul_left_comm, inv_mul_cancel₀ hφ, mul_one]

end Algebraic

end FGEquivariantModuleCat

namespace AlgebraicGeometry.Scheme.Hom

variable {X : Scheme.{u}} (q : X ⟶ X) [((Modules.pushforward q).mapHomologicalComplex
  (ComplexShape.up ℤ) ⋙ DerivedCategory.Q).HasRightDerivedFunctor
  (HomologicalComplex.quasiIso X.Modules (ComplexShape.up ℤ))]

/-- Non-instance: a nonzero `F` with `q_* F = 0` has no Weil structure. Catches a Weil structure
defined as a mere morphism `F ⟶ q_* F`, which `0` always provides.
Catalogue: rt-def-weil-structure-perverse-sheaf. -/
theorem WeilStructure.isZero {F : DerivedCategory X.Modules} (w : q.WeilStructure F)
    (h : IsZero (q.derivedPushforward.obj F)) : IsZero F :=
  h.of_iso w

/-- A Weil structure identifies the cohomology sheaves `H^n(F) ≅ H^n(q_* F)`.
Catalogue: rt-def-weil-structure-perverse-sheaf. -/
theorem WeilStructure.homology {F : DerivedCategory X.Modules} (w : q.WeilStructure F) (n : ℤ) :
    Nonempty ((DerivedCategory.homologyFunctor X.Modules n).obj F ≅
      (DerivedCategory.homologyFunctor X.Modules n).obj (q.derivedPushforward.obj F)) :=
  ⟨(DerivedCategory.homologyFunctor X.Modules n).mapIso w⟩

/-- Degenerate case `q = 𝟙`: `R(𝟙)_* ≅ 𝟭`, so every `F` has a Weil structure. Catches a Weil
structure against a functor other than `Rq_*` (`q^*`, a shifted `Rq_*`, or the zero functor).
Catalogue: rt-def-weil-structure-perverse-sheaf. -/
theorem WeilStructure.nonempty_id [((Modules.pushforward (𝟙 X)).mapHomologicalComplex
      (ComplexShape.up ℤ) ⋙ DerivedCategory.Q).HasRightDerivedFunctor
      (HomologicalComplex.quasiIso X.Modules (ComplexShape.up ℤ))]
    (F : DerivedCategory X.Modules) : Nonempty ((𝟙 X : X ⟶ X).WeilStructure F) := by
  let W := HomologicalComplex.quasiIso X.Modules (ComplexShape.up ℤ)
  let Φ := (Modules.pushforward (𝟙 X)).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q
  let e : DerivedCategory.Q ⋙ 𝟭 _ ≅ Φ := Functor.rightUnitor _ ≪≫
    (Functor.leftUnitor _).symm ≪≫ Functor.isoWhiskerRight
      (NatIso.mapHomologicalComplex (Modules.pushforwardId X) (ComplexShape.up ℤ) ≪≫
        Functor.mapHomologicalComplexIdIso _ _).symm DerivedCategory.Q
  have := Functor.isRightDerivedFunctor_of_inverts W (𝟭 _) e
  exact ⟨((Functor.rightDerivedUnique (Φ.totalRightDerived DerivedCategory.Q W) (𝟭 _)
    (Φ.totalRightDerivedUnit DerivedCategory.Q W) e.inv W).app F).symm⟩

end AlgebraicGeometry.Scheme.Hom

end
