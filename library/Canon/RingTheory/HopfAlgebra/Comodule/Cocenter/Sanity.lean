import Canon.RingTheory.HopfAlgebra.Comodule.Cocenter
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.CategoryTheory.Presentable.StrongGenerator
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Limits.Constructions.EpiMono
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.Monoidal.FunctorCategory
import Mathlib.CategoryTheory.Presentable.Presheaf
import Mathlib.CategoryTheory.SingleObj
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra

open Coalgebra TensorProduct

section Comodule

variable {R C M : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [AddCommMonoid M] [Module R M]

/-- The right coaction `m ↦ m ⊗ g` of a group-like element `g`. -/
def rightGroupLikeCoaction (g : GroupLike R C) : RightComodule R C M where
  coact := (TensorProduct.mk R M C).flip (g : C)
  coassoc := by
    ext m
    simp [g.isGroupLikeElem_val.comul_eq_tmul_self]
  coact_counit := by
    ext m
    simp [g.isGroupLikeElem_val.counit_eq_one]

/-- The left coaction `m ↦ g ⊗ m` of a group-like element `g`. -/
def leftGroupLikeCoaction (g : GroupLike R C) : LeftComodule R C M where
  coact := TensorProduct.mk R C M (g : C)
  coassoc := by
    ext m
    simp [g.isGroupLikeElem_val.comul_eq_tmul_self]
  counit_coact := by
    ext m
    simp [g.isGroupLikeElem_val.counit_eq_one]

/-- Characterisation: for the coactions `r ↦ r ⊗ g` on `N = R` and `r ↦ h ⊗ r` on `M = R`
(`g, h` group-like), `1 ⊗ 1 ∈ R □_C R` exactly when `g = h`.
Catalogue: qt-def-cotensor-product-of-comodules. -/
theorem RightComodule.one_tmul_one_mem_cotensor_iff (g h : GroupLike R C) :
    (1 : R) ⊗ₜ[R] (1 : R) ∈
        (rightGroupLikeCoaction (M := R) g).cotensor (leftGroupLikeCoaction (M := R) h) ↔
      (g : C) = h := by
  rw [RightComodule.cotensor, LinearMap.mem_eqLocus]
  constructor
  · intro H
    have := congrArg (fun x => TensorProduct.rid R C (TensorProduct.lid R (C ⊗[R] R) x)) H
    simpa [rightGroupLikeCoaction, leftGroupLikeCoaction] using this
  · intro H
    simp [rightGroupLikeCoaction, leftGroupLikeCoaction, H]

/-- Characterisation: for the regular right comodule `C` and any left comodule `M` with coaction
`λ`, every `λ(m)` lies in `C □_C M` (this is coassociativity of `λ`).
Catalogue: qt-def-cotensor-product-of-comodules. -/
theorem LeftComodule.coact_mem_cotensor_self (Q : LeftComodule R C M) (m : M) :
    Q.coact m ∈ (RightComodule.self R C).cotensor Q := by
  rw [RightComodule.cotensor, LinearMap.mem_eqLocus]
  exact LinearMap.congr_fun Q.coassoc m

/-- Characterisation: for the coactions `r ↦ r ⊗ g` (right) and `r ↦ h ⊗ r` (left) on `R`,
`1 ∈ HH⁰(R)` exactly when `g = h`.
Catalogue: qt-def-0th-hochschild-cohomology-hh-0-v-of-a-bi-comodule. -/
theorem RightComodule.one_mem_hochschildCohomologyZero_iff (g h : GroupLike R C) :
    (1 : R) ∈ (rightGroupLikeCoaction (M := R) g).hochschildCohomologyZero
        (leftGroupLikeCoaction (M := R) h) ↔ (g : C) = h := by
  rw [RightComodule.hochschildCohomologyZero, LinearMap.mem_eqLocus]
  constructor
  · intro H
    have := congrArg (TensorProduct.lid R C) H
    simpa [rightGroupLikeCoaction, leftGroupLikeCoaction] using this
  · intro H
    simp [rightGroupLikeCoaction, leftGroupLikeCoaction, H]

/-- Characterisation: every group-like element of `C` lies in `HH⁰` of the regular bicomodule
`C` (both coactions `Δ`), since `Δ g = g ⊗ g` is flip-invariant.
Catalogue: qt-def-0th-hochschild-cohomology-hh-0-v-of-a-bi-comodule. -/
theorem GroupLike.mem_hochschildCohomologyZero_self (g : GroupLike R C) :
    (g : C) ∈ (RightComodule.self R C).hochschildCohomologyZero (LeftComodule.self R C) := by
  rw [RightComodule.hochschildCohomologyZero, LinearMap.mem_eqLocus]
  simp [RightComodule.self, LeftComodule.self, g.isGroupLikeElem_val.comul_eq_tmul_self]

end Comodule

section Bimodule

/-- Degenerate case: for a commutative algebra `A` as a bimodule over itself no commutator is
nonzero, so `HH₀(A) = A`.
Catalogue: qt-def-hochschild-homology-in-degree-0-module-of-coinvariants. -/
theorem Bimodule.commutatorSubmodule_self_eq_bot (R A : Type*) [CommRing R] [CommRing A]
    [Algebra R A] : Bimodule.commutatorSubmodule R A A = ⊥ := by
  rw [Bimodule.commutatorSubmodule, Submodule.span_eq_bot]
  rintro x ⟨a, v, rfl⟩
  rw [smul_eq_mul, op_smul_eq_mul, mul_comm, sub_self]

/-- Agreement: `HH₀` of an algebra `A` as a bimodule over itself is its cocentre `A/[A, A]`.
Catalogue: qt-def-hochschild-homology-in-degree-0-module-of-coinvariants. -/
theorem Bimodule.commutatorSubmodule_self_eq_commutatorSpan (R A : Type*) [CommRing R] [Ring A]
    [Algebra R A] : Bimodule.commutatorSubmodule R A A = Algebra.commutatorSpan R A := by
  rw [Bimodule.commutatorSubmodule, Algebra.commutatorSpan]
  congr 1

end Bimodule

section Cocenter

/-- Characterisation: in the cocentre of `M₂(ℤ)` the matrix units `E₁₁` and `E₂₂` have the same
class, as `E₁₁ - E₂₂ = E₁₂ E₂₁ - E₂₁ E₁₂`.
Catalogue: qt-def-cocenter-zeroth-hochschild-homology. -/
theorem Algebra.cocenterTrace_e11_eq_e22 :
    Algebra.cocenterTrace ℤ (Matrix (Fin 2) (Fin 2) ℤ) !![1, 0; 0, 0] =
      Algebra.cocenterTrace ℤ (Matrix (Fin 2) (Fin 2) ℤ) !![0, 0; 0, 1] := by
  rw [Algebra.cocenterTrace, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  apply Submodule.subset_span
  refine ⟨!![0, 1; 0, 0], !![0, 0; 1, 0], ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Non-instance: the identity of `M₂(ℤ)` is not zero in the cocentre (the trace vanishes on
`[A, A]` and `tr 1 = 2`); quotienting by the ideal generated by commutators would kill it.
Catalogue: qt-def-cocenter-zeroth-hochschild-homology. -/
theorem Algebra.cocenterTrace_one_ne_zero :
    Algebra.cocenterTrace ℤ (Matrix (Fin 2) (Fin 2) ℤ) 1 ≠ 0 := by
  rw [Algebra.cocenterTrace, Submodule.mkQ_apply, Ne, Submodule.Quotient.mk_eq_zero]
  intro h
  have hle : Algebra.commutatorSpan ℤ (Matrix (Fin 2) (Fin 2) ℤ) ≤
      LinearMap.ker (Matrix.traceLinearMap (n := Fin 2) (α := ℤ) (R := ℤ)) := by
    rw [Algebra.commutatorSpan, Submodule.span_le]
    rintro x ⟨a, b, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.traceLinearMap_apply, Matrix.trace_sub,
      Matrix.trace_mul_comm, sub_self]
  have := hle h
  simp [Matrix.trace_one] at this

end Cocenter

universe w v u v₁ v₂ u₁ u₂

namespace CategoryTheory

open MonoidalCategory

/-- Characterisation: carrying the unit past `X` is the identity, up to the unitors. This is no field
of a trace structure: it is the case `Y = Z = 𝟙` of `cyc_assoc`.
Catalogue: qt-def-categorical-trace-monoidal-hochschild-homology. -/
theorem Functor.TraceStructure.cyc_unit_right {B : Type u₁} [Category.{v₁} B]
    [MonoidalCategory B] {T : Type u₂} [Category.{v₂} T] {F : B ⥤ T} (s : F.TraceStructure)
    (X : B) : (s.cyc X (𝟙_ B)).hom ≫ F.map (λ_ X).hom = F.map (ρ_ X).hom := by
  have h1 : (s.cyc (X ⊗ 𝟙_ B) (𝟙_ B)).hom =
      F.map ((ρ_ X).hom ▷ 𝟙_ B) ≫ (s.cyc X (𝟙_ B)).hom ≫ F.map (𝟙_ B ◁ (ρ_ X).inv) := by
    rw [← Category.assoc, s.cyc_naturality_left, Category.assoc, ← F.map_comp,
      ← MonoidalCategory.whiskerLeft_comp]
    simp
  have h2 : (s.cyc (𝟙_ B ⊗ X) (𝟙_ B)).hom =
      F.map ((λ_ X).hom ▷ 𝟙_ B) ≫ (s.cyc X (𝟙_ B)).hom ≫ F.map (𝟙_ B ◁ (λ_ X).inv) := by
    rw [← Category.assoc, s.cyc_naturality_left, Category.assoc, ← F.map_comp,
      ← MonoidalCategory.whiskerLeft_comp]
    simp
  have h3 : (s.cyc X (𝟙_ B ⊗ 𝟙_ B)).hom =
      F.map (X ◁ (λ_ (𝟙_ B)).hom) ≫ (s.cyc X (𝟙_ B)).hom ≫ F.map ((λ_ (𝟙_ B)).inv ▷ X) := by
    rw [← Category.assoc, s.cyc_naturality_right, Category.assoc, ← F.map_comp,
      ← comp_whiskerRight]
    simp
  have h := s.cyc_assoc X (𝟙_ B) (𝟙_ B)
  rw [h1, h2, h3] at h
  have e1 : F.map (α_ X (𝟙_ B) (𝟙_ B)).hom ≫ F.map (X ◁ (λ_ (𝟙_ B)).hom) =
      F.map ((ρ_ X).hom ▷ 𝟙_ B) := by
    rw [← F.map_comp, MonoidalCategory.triangle]
  have e2 : F.map ((λ_ (𝟙_ B)).inv ▷ X) ≫ F.map (α_ (𝟙_ B) (𝟙_ B) X).hom =
      F.map (𝟙_ B ◁ (λ_ X).inv) := by
    rw [← F.map_comp]
    congr 1
    monoidal
  have e3 : F.map (𝟙_ B ◁ (ρ_ X).inv) ≫ F.map (α_ (𝟙_ B) X (𝟙_ B)).inv ≫
      F.map ((λ_ X).hom ▷ 𝟙_ B) = F.map ((λ_ X).hom ≫ (ρ_ X).inv) := by
    rw [← F.map_comp, ← F.map_comp]
    congr 1
    monoidal
  simp only [Category.assoc] at h
  rw [reassoc_of% e1, e2, cancel_epi, cancel_epi, reassoc_of% e3, ← Category.assoc] at h
  have h4 : F.map ((λ_ X).hom ≫ (ρ_ X).inv) ≫ (s.cyc X (𝟙_ B)).hom = 𝟙 _ := by
    rw [← cancel_mono (F.map (𝟙_ B ◁ (λ_ X).inv)), h, Category.id_comp]
  rw [← cancel_epi (F.map ((λ_ X).hom ≫ (ρ_ X).inv)), reassoc_of% h4, ← F.map_comp]
  simp

/-- Characterisation: carrying `Y` past `X` and then `X` past `Y` is carrying `X ⊗ Y` once round the
circle, up to the unitors.
Catalogue: qt-def-categorical-trace-monoidal-hochschild-homology. -/
theorem Functor.TraceStructure.cyc_hom_comp_cyc_hom {B : Type u₁} [Category.{v₁} B]
    [MonoidalCategory B] {T : Type u₂} [Category.{v₂} T] {F : B ⥤ T} (s : F.TraceStructure)
    (X Y : B) : (s.cyc X Y).hom ≫ (s.cyc Y X).hom =
      F.map (λ_ (X ⊗ Y)).inv ≫ (s.cyc (𝟙_ B) (X ⊗ Y)).hom ≫ F.map (ρ_ (X ⊗ Y)).hom := by
  have h1 : (s.cyc (𝟙_ B ⊗ X) Y).hom =
      F.map ((λ_ X).hom ▷ Y) ≫ (s.cyc X Y).hom ≫ F.map (Y ◁ (λ_ X).inv) := by
    rw [← Category.assoc, s.cyc_naturality_left, Category.assoc, ← F.map_comp,
      ← MonoidalCategory.whiskerLeft_comp]
    simp
  have h2 : (s.cyc (Y ⊗ 𝟙_ B) X).hom =
      F.map ((ρ_ Y).hom ▷ X) ≫ (s.cyc Y X).hom ≫ F.map (X ◁ (ρ_ Y).inv) := by
    rw [← Category.assoc, s.cyc_naturality_left, Category.assoc, ← F.map_comp,
      ← MonoidalCategory.whiskerLeft_comp]
    simp
  have h := s.cyc_assoc (𝟙_ B) X Y
  have e1 : F.map (Y ◁ (λ_ X).inv) ≫ F.map (α_ Y (𝟙_ B) X).inv ≫ F.map ((ρ_ Y).hom ▷ X) =
      𝟙 _ := by
    rw [← F.map_comp, ← F.map_comp, ← F.map_id]
    congr 1
    monoidal
  rw [h1, h2] at h
  simp only [Category.assoc] at h
  rw [reassoc_of% e1] at h
  have e2 : F.map (λ_ (X ⊗ Y)).inv = F.map ((λ_ X).inv ▷ Y) ≫ F.map (α_ (𝟙_ B) X Y).hom := by
    rw [← F.map_comp]
    congr 1
    monoidal
  have e3 : F.map (ρ_ (X ⊗ Y)).hom = F.map (α_ X Y (𝟙_ B)).hom ≫ F.map (X ◁ (ρ_ Y).hom) := by
    rw [← F.map_comp]
    congr 1
    monoidal
  rw [e2, e3, Category.assoc, ← reassoc_of% h, ← F.map_comp, ← F.map_comp_assoc]
  simp

/-- Non-instance: the identity of the discrete monoidal category of the non-commutative group
`S₃ = Equiv.Perm (Fin 3)` carries no trace structure, since `cyc` would force `x y = y x`.
Catalogue: qt-def-categorical-trace-monoidal-hochschild-homology. -/
theorem Functor.TraceStructure.isEmpty_id_discrete_perm :
    IsEmpty (𝟭 (Discrete (Equiv.Perm (Fin 3)))).TraceStructure := by
  refine ⟨fun s => ?_⟩
  have h := Discrete.eq_of_hom (s.cyc ⟨Equiv.swap 0 1⟩ ⟨Equiv.swap 1 2⟩).hom
  change (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) = Equiv.swap 1 2 * Equiv.swap 0 1 at h
  have h' := congrArg (fun σ : Equiv.Perm (Fin 3) => σ 0) h
  simp [Equiv.swap_apply_def] at h'

/-- Instance: for a commutative monoid `M` the identity of `Discrete M` is a trace functor, with
`cyc(X, Y)` the equality `x y = y x`.
Catalogue: qt-def-categorical-trace-monoidal-hochschild-homology. -/
theorem Functor.TraceStructure.nonempty_id_discrete_of_comm (M : Type) [CommMonoid M] :
    Nonempty (𝟭 (Discrete M)).TraceStructure :=
  ⟨{ cyc := fun X Y => Discrete.eqToIso (show X.as * Y.as = Y.as * X.as from mul_comm _ _)
     cyc_naturality_left := fun _ _ => Subsingleton.elim _ _
     cyc_naturality_right := fun _ _ _ _ => Subsingleton.elim _ _
     cyc_assoc := fun _ _ _ => Subsingleton.elim _ _ }⟩

/-- Characterisation (uniqueness half of the universal property): two 1-morphisms
`Tr(B) ⟶ E` whose restrictions along `tr` are isomorphic as trace functors are isomorphic.
Catalogue: qt-def-categorical-trace-monoidal-hochschild-homology. -/
theorem Pr.CategoricalTrace.nonempty_iso_of_isHom {k : Type w} [CommRing k]
    {B : Pr.{w, v, u} k} [MonoidalCategory B] (t : Pr.CategoricalTrace B) {E : Pr.{w, v, u} k}
    (Φ Ψ : t.pt ⟶ E) (e : t.tr.functor ⋙ Φ.functor ≅ t.tr.functor ⋙ Ψ.functor)
    (he : (t.trace.map Φ.functor).IsHom (t.trace.map Ψ.functor) e.hom) :
    Nonempty (Φ.functor ≅ Ψ.functor) := by
  have he' : (t.trace.map Ψ.functor).IsHom (t.trace.map Φ.functor) e.inv := by
    intro X Y
    rw [← cancel_mono (e.hom.app (Y ⊗ X)), Category.assoc, Category.assoc, ← he X Y]
    simp
  have hid : ∀ Χ : t.pt ⟶ E, (t.trace.map Χ.functor).IsHom (t.trace.map Χ.functor) (𝟙 _) :=
    fun _ X Y => by simp
  obtain ⟨θ, hθ, -⟩ := t.existsUnique_lift E Φ Ψ e.hom he
  obtain ⟨θ', hθ', -⟩ := t.existsUnique_lift E Ψ Φ e.inv he'
  obtain ⟨_, _, u₁⟩ := t.existsUnique_lift E Φ Φ (𝟙 _) (hid Φ)
  obtain ⟨_, _, u₂⟩ := t.existsUnique_lift E Ψ Ψ (𝟙 _) (hid Ψ)
  refine ⟨⟨θ, θ', ?_, ?_⟩⟩
  · refine (u₁ _ ?_).trans (u₁ _ (Functor.whiskerLeft_id' _)).symm
    beta_reduce
    rw [Functor.whiskerLeft_comp, hθ, hθ', e.hom_inv_id]
  · refine (u₂ _ ?_).trans (u₂ _ (Functor.whiskerLeft_id' _)).symm
    beta_reduce
    rw [Functor.whiskerLeft_comp, hθ, hθ', e.inv_hom_id]

section ModuleCat

open Limits

variable {k : Type u} [CommRing k]

/-- By density, two natural transformations out of a functor `ModuleCat k ⥤ E` preserving
colimits agree once they agree at `k`, since `⨿_{m ∈ M} k → M` is an epimorphism.
Catalogue: qt-def-categorical-trace-monoidal-hochschild-homology. -/
theorem _root_.ModuleCat.natTrans_ext_of_app_self {E : Type*} [Category E]
    {F F' : ModuleCat.{u} k ⥤ E} [PreservesColimitsOfSize.{u, u} F] {α β : F ⟶ F'}
    (h : α.app (ModuleCat.of k k) = β.app (ModuleCat.of k k)) : α = β := by
  ext M
  let π : ∐ (fun _ : M => ModuleCat.of k k) ⟶ M :=
    Sigma.desc fun m => ModuleCat.ofHom (LinearMap.toSpanSingleton k M m)
  have : Epi π := by
    rw [ModuleCat.epi_iff_surjective]
    intro m
    refine ⟨(Sigma.ι (fun _ : M => ModuleCat.of k k) m).hom 1, ?_⟩
    rw [← ModuleCat.comp_apply, Sigma.ι_desc]
    simp
  have : PreservesColimitsOfShape WalkingSpan F :=
    (preservesColimitsOfSize_shrink.{0, u, 0, u} F).preservesColimitsOfShape
  rw [← cancel_epi (F.map π), α.naturality, β.naturality]
  congr 1
  refine (isColimitOfPreserves F (colimit.isColimit _)).hom_ext fun ⟨m⟩ => ?_
  simp only [Functor.mapCocone_ι_app, colimit.cocone_ι]
  have ha := α.naturality (colimit.ι (Discrete.functor fun _ : M => ModuleCat.of k k) ⟨m⟩)
  have hb := β.naturality (colimit.ι (Discrete.functor fun _ : M => ModuleCat.of k k) ⟨m⟩)
  rw [ha, hb]
  exact congrArg (· ≫ _) h

variable (k) in
/-- `Vect_k = ModuleCat k` as an object of `Pr k`, given the local presentability
instance that Mathlib does not provide (taken as a hypothesis below).
Catalogue: qt-def-categorical-trace-monoidal-hochschild-homology. -/
abbrev Pr.moduleCat [IsLocallyPresentable.{u} (ModuleCat.{u} k)] : Pr.{u, u, u + 1} k :=
  ⟨ModuleCat.{u} k⟩

variable [IsLocallyPresentable.{u} (ModuleCat.{u} k)]

/-- The tensor product of `ModuleCat k` is `k`-linear and cocontinuous in each variable,
so `Vect_k` is a monoidal object of `Pr k`.
Catalogue: qt-def-categorical-trace-monoidal-hochschild-homology. -/
theorem Pr.moduleCat_isBilinearCocontinuous :
    Pr.IsBilinearCocontinuous k (curriedTensor (Pr.moduleCat k)) :=
  ⟨fun X => ⟨inferInstanceAs (tensorLeft X).Additive, inferInstanceAs ((tensorLeft X).Linear k),
      inferInstanceAs (PreservesColimitsOfSize (tensorLeft X))⟩,
    fun Y => ⟨inferInstanceAs (tensorRight Y).Additive, inferInstanceAs ((tensorRight Y).Linear k),
      inferInstanceAs (PreservesColimitsOfSize (tensorRight Y))⟩⟩

/-- Characterisation: every trace structure on a 1-morphism
`G : Vect_k ⟶ E` of `Pr k` is `G` applied to the symmetry. Both are natural in `Y` and agree at
`Y = k` by the unit law, and `Y ↦ G(X ⊗ Y)` is cocontinuous.
Catalogue: qt-def-categorical-trace-monoidal-hochschild-homology. -/
theorem Functor.TraceStructure.cyc_hom_eq_map_braiding {E : Pr.{u, u, u + 1} k}
    (G : Pr.moduleCat k ⟶ E) (s : G.functor.TraceStructure) (X Y : Pr.moduleCat k) :
    (s.cyc X Y).hom = G.functor.map (β_ X Y).hom := by
  let a : tensorLeft X ⋙ G.functor ⟶ tensorRight X ⋙ G.functor :=
    { app Y := (s.cyc X Y).hom
      naturality _ _ g := s.cyc_naturality_right X g }
  let b : tensorLeft X ⋙ G.functor ⟶ tensorRight X ⋙ G.functor :=
    { app Y := G.functor.map (β_ X Y).hom
      naturality _ _ g := by
        simp only [Functor.comp_map, ← G.functor.map_comp]
        exact congrArg _ (BraidedCategory.braiding_naturality_right X g) }
  have : PreservesColimitsOfSize.{u, u} (tensorLeft X) :=
    inferInstanceAs (PreservesColimitsOfSize (tensorLeft X))
  have : PreservesColimitsOfSize.{u, u} G.functor := G.preservesColimits
  have : PreservesColimitsOfSize.{u, u} (tensorLeft X ⋙ G.functor) := comp_preservesColimits _ _
  have hab : a = b := by
    apply ModuleCat.natTrans_ext_of_app_self
    change (s.cyc X (𝟙_ _)).hom = G.functor.map (β_ X (𝟙_ _)).hom
    rw [← cancel_mono (G.functor.map (λ_ X).hom), s.cyc_unit_right, ← G.functor.map_comp,
      braiding_leftUnitor]
  exact congrArg (fun t => NatTrans.app t Y) hab

variable (k) in
/-- `Tr(Vect_k) = Vect_k`, exact form, conditional on `IsLocallyPresentable (ModuleCat k)`:
the identity 1-morphism of `Vect_k` with the symmetry `β` as `cyc` is a categorical trace.
Catalogue: qt-def-categorical-trace-monoidal-hochschild-homology. -/
noncomputable def Pr.CategoricalTrace.moduleCat : Pr.CategoricalTrace (Pr.moduleCat k) :=
  ⟨Pr.moduleCat_isBilinearCocontinuous, Pr.moduleCat k, 𝟙 _,
    { cyc X Y := (𝟙 (Pr.moduleCat k) : Pr.Hom _ _).functor.mapIso (β_ X Y)
      cyc_naturality_left f Y := by
        simp only [Functor.mapIso_hom, ← Functor.map_comp,
          BraidedCategory.braiding_naturality_left]
      cyc_naturality_right X _ _ g := by
        simp only [Functor.mapIso_hom, ← Functor.map_comp,
          BraidedCategory.braiding_naturality_right]
      cyc_assoc X Y Z := by
        simp only [Functor.mapIso_hom, ← Functor.map_comp]
        congr 1
        exact ModuleCat.hom_ext (TensorProduct.ext_threefold fun x y z => rfl) },
    fun E G s => ⟨G, Functor.leftUnitor G.functor, fun X Y => by
      simp only [Functor.leftUnitor_hom_app, Functor.TraceStructure.map, Functor.mapIso_hom]
      exact (Category.id_comp _).trans
        ((Functor.TraceStructure.cyc_hom_eq_map_braiding G s X Y).trans (Category.comp_id _).symm)⟩,
    fun E Φ Ψ η _ => ⟨η, rfl, fun θ hθ => by
      ext X
      exact congrArg (fun t => NatTrans.app t X) hθ⟩⟩

variable (k) in
/-- Instance (conditional on `IsLocallyPresentable (ModuleCat k)`): `Vect_k` has a
categorical trace, namely `Pr.CategoricalTrace.moduleCat` with `Tr(Vect_k) = Vect_k`.
Catalogue: qt-def-categorical-trace-monoidal-hochschild-homology. -/
theorem Pr.CategoricalTrace.nonempty_moduleCat : Nonempty (Pr.CategoricalTrace (Pr.moduleCat k)) :=
  ⟨Pr.CategoricalTrace.moduleCat k⟩

end ModuleCat

section TraceModuleCat

variable (k : Type u) [CommRing k]

/-- Instance: the identity functor of `Vect_k = ModuleCat k` is a trace functor, with `cyc(X, Y)`
the symmetry `β_{X,Y} : X ⊗ Y ≅ Y ⊗ X`. The hexagon `cyc_assoc` uses `β_{Y,Z} ≫ β_{Z,Y} = 𝟙`: in a
braided non-symmetric category the identity with the braiding is NOT a trace functor (on three
simple lines of a pointed category `cyc_assoc` reads `b(y, z) b(z, y) = 1`, i.e. symmetry).
Catalogue: qt-def-categorical-trace-monoidal-hochschild-homology. -/
noncomputable def Functor.TraceStructure.idModuleCat :
    (𝟭 (ModuleCat.{u} k)).TraceStructure where
  cyc X Y := β_ X Y
  cyc_naturality_left f Y :=
    show f ▷ Y ≫ (β_ _ Y).hom = (β_ _ Y).hom ≫ Y ◁ f from
      BraidedCategory.braiding_naturality_left f Y
  cyc_naturality_right X _ _ g :=
    show X ◁ g ≫ (β_ X _).hom = (β_ X _).hom ≫ g ▷ X from
      BraidedCategory.braiding_naturality_right X g
  cyc_assoc X Y Z :=
    show (β_ (X ⊗ Y) Z).hom ≫ (α_ Z X Y).inv ≫ (β_ (Z ⊗ X) Y).hom =
        (α_ X Y Z).hom ≫ (β_ X (Y ⊗ Z)).hom ≫ (α_ Y Z X).hom from
      ModuleCat.hom_ext (TensorProduct.ext_threefold fun _ _ _ => rfl)

/-- Model: the identity of `Vect_ℚ` with the symmetry as cyclicity isomorphism, the trace
functor `Vect_ℚ → Tr(Vect_ℚ) = Vect_ℚ` of the identification `Tr(Vect) = Vect`.
Catalogue: qt-def-categorical-trace-monoidal-hochschild-homology. -/
noncomputable def Functor.TraceStructure.idModuleCatRat : (𝟭 (ModuleCat.{0} ℚ)).TraceStructure :=
  Functor.TraceStructure.idModuleCat ℚ

/-- The cyclicity isomorphism of `idModuleCat` swaps pure tensors, `x ⊗ y ↦ y ⊗ x`; on
`X = Y = k²` it is the flip of the rank-four space `k² ⊗ k²`, not the identity.
Catalogue: qt-def-categorical-trace-monoidal-hochschild-homology. -/
theorem Functor.TraceStructure.idModuleCat_cyc_hom_tmul (X Y : ModuleCat.{u} k) (x : X) (y : Y) :
    ((Functor.TraceStructure.idModuleCat k).cyc X Y).hom (x ⊗ₜ[k] y) = y ⊗ₜ[k] x :=
  ModuleCat.MonoidalCategory.braiding_hom_apply x y

end TraceModuleCat

end CategoryTheory

namespace CategoryTheory.CocenterPrep

open Limits Opposite

section ModuleCat

variable (k : Type u) [CommRing k]

attribute [local instance] Cardinal.fact_isRegular_aleph0

/-- `Hom(k, -) ≅ forget` on `ModuleCat k`, as `Type`-valued functors. -/
def coyonedaUnitIso :
    coyoneda.obj (op (ModuleCat.of k k)) ≅ forget (ModuleCat.{u} k) :=
  NatIso.ofComponents
    (fun M => (ModuleCat.homLinearEquiv.trans (LinearMap.ringLmapEquivSelf k k M)).toEquiv.toIso)
    (by intros; rfl)

/-- `k` is finitely presentable (compact) in `ModuleCat k`: `Hom(k, -) ≅ forget` preserves
filtered colimits. -/
theorem isFinitelyPresentable_self : IsFinitelyPresentable.{u} (ModuleCat.of k k) := by
  rw [isFinitelyPresentable_iff_preservesFilteredColimitsOfSize]
  exact ⟨fun J _ _ => preservesColimitsOfShape_of_natIso (coyonedaUnitIso k).symm⟩

/-- `{k}` is separating in `ModuleCat k` (a map is determined by its values). -/
theorem isSeparating_singleton_self :
    (ObjectProperty.singleton (ModuleCat.of k k)).IsSeparating := by
  intro X Y f g hfg
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  have h1 : f.hom (LinearMap.toSpanSingleton k X x 1) =
      g.hom (LinearMap.toSpanSingleton k X x 1) :=
    congrArg (fun h : ModuleCat.of k k ⟶ Y => h.hom 1)
      (hfg _ ((ObjectProperty.singleton_iff _ _).2 rfl)
        (ModuleCat.ofHom (LinearMap.toSpanSingleton k X x)))
  rwa [LinearMap.toSpanSingleton_apply_one] at h1

/-- `k` is a strong generator of `ModuleCat k`: a monomorphism through which every map out of
`k` factors is surjective, hence an isomorphism. -/
theorem isStrongGenerator_singleton_self :
    (ObjectProperty.singleton (ModuleCat.of k k)).IsStrongGenerator := by
  rw [ObjectProperty.isStrongGenerator_iff]
  refine ⟨isSeparating_singleton_self k, fun X Y i _ hi => ?_⟩
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨(ModuleCat.mono_iff_injective i).1 inferInstance, fun y => ?_⟩
  obtain ⟨f, hf⟩ := hi _ ((ObjectProperty.singleton_iff _ _).2 rfl)
    (ModuleCat.ofHom (LinearMap.toSpanSingleton k Y y))
  refine ⟨f.hom 1, ?_⟩
  show i.hom (f.hom 1) = y
  exact (congrArg (fun g : ModuleCat.of k k ⟶ Y => g.hom 1) hf).trans
    (LinearMap.toSpanSingleton_apply_one k Y y)

/-- `ModuleCat k` is locally finitely presentable: it is cocomplete and `k` is a strong generator
consisting of finitely presentable objects (Adámek–Rosický, Theorem 1.20). -/
theorem moduleCat_isLocallyFinitelyPresentable :
    IsCardinalLocallyPresentable (ModuleCat.{u} k) Cardinal.aleph0.{u} :=
  (IsCardinalLocallyPresentable.iff_exists_isStrongGenerator (ModuleCat.{u} k)
    Cardinal.aleph0.{u}).2
    ⟨ObjectProperty.singleton (ModuleCat.of k k), inferInstance,
      isStrongGenerator_singleton_self k,
      ObjectProperty.singleton_le_iff.2 (isFinitelyPresentable_self k)⟩

/-- `ModuleCat k` is locally presentable (the hypothesis `Pr.moduleCat` carries). -/
theorem moduleCat_isLocallyPresentable : IsLocallyPresentable.{u} (ModuleCat.{u} k) :=
  ⟨⟨_, Cardinal.fact_isRegular_aleph0, moduleCat_isLocallyFinitelyPresentable k⟩⟩

end ModuleCat

end CategoryTheory.CocenterPrep

namespace CategoryTheory

section VectRatTrace

attribute [local instance] CocenterPrep.moduleCat_isLocallyPresentable

/-- Model: `Tr(Vect_ℚ) = Vect_ℚ`. The identity 1-morphism
of `Vect_ℚ = ModuleCat ℚ` in `Pr ℚ`, with the symmetry `β` as cyclicity isomorphism, is a
categorical trace: `Pr.CategoricalTrace.moduleCat ℚ`, closed by the local-presentability proof
`CocenterPrep.moduleCat_isLocallyPresentable ℚ`. Non-degenerate: `Vect_ℚ` is not trivial and its
cyclicity isomorphism on `ℚ² ⊗ ℚ²` is the flip, not the identity.
Catalogue: qt-def-categorical-trace-monoidal-hochschild-homology. -/
noncomputable def Pr.vectRatTrace_prepWitness : Pr.CategoricalTrace (Pr.moduleCat ℚ) :=
  Pr.CategoricalTrace.moduleCat ℚ

end VectRatTrace

end CategoryTheory

namespace AdditionalLemmas.CategoricalTrace

open CategoryTheory MonoidalCategory Limits Opposite

section SignRepresentation

attribute [local instance] CocenterPrep.moduleCat_isLocallyPresentable

/-- The representations of the group `{1, -1}` on rational vector spaces, with the tensor
product of representations, as an object of `Pr ℚ`. -/
abbrev signReps : Pr.{0, 0, 1} ℚ := ⟨(SingleObj ℤˣ)ᵒᵖ ⥤ ModuleCat.{0} ℚ⟩

/-- The tensor product of representations is linear and cocontinuous in each variable, so
they form a monoidal object of `Pr ℚ`. -/
theorem signReps_isBilinearCocontinuous :
    Pr.IsBilinearCocontinuous ℚ (curriedTensor signReps) := by
  refine ⟨fun X => ⟨?_, ?_, ?_⟩, fun Y => ⟨?_, ?_, ?_⟩⟩
  · exact ⟨fun {M N f g} => by ext a : 2; exact MonoidalPreadditive.whiskerLeft_add _ _⟩
  · exact ⟨fun {M N} f r => by ext a : 2; exact MonoidalLinear.whiskerLeft_smul _ _ _⟩
  · refine preservesColimits_of_evaluation _ fun a => ?_
    exact inferInstanceAs (PreservesColimitsOfSize ((evaluation _ _).obj a ⋙ tensorLeft (X.obj a)))
  · exact ⟨fun {M N f g} => by ext a : 2; exact MonoidalPreadditive.add_whiskerRight _ _⟩
  · exact ⟨fun {M N} f r => by ext a : 2; exact MonoidalLinear.smul_whiskerRight _ _ _⟩
  · refine preservesColimits_of_evaluation _ fun a => ?_
    exact inferInstanceAs (PreservesColimitsOfSize ((evaluation _ _).obj a ⋙ tensorRight (Y.obj a)))

/-- The sign representation, `-1` acting on `ℚ` by `-1`. -/
def signRep : signReps where
  obj _ := ModuleCat.of ℚ ℚ
  map g := ((show ℤˣ from g.unop : ℤˣ) : ℤ) • 𝟙 _
  map_id _ := one_smul _ _
  map_comp f g := by
    rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul, Category.comp_id]
    rfl

/-- The vector space of a representation. -/
noncomputable def forgetSign : signReps ⟶ Pr.moduleCat ℚ :=
  { functor := (evaluation _ _).obj (op (SingleObj.star ℤˣ))
    linear := ⟨fun _ _ => rfl⟩ }

/-- The element `-1` of the group, as an automorphism of the only object. -/
def minusOne : op (SingleObj.star ℤˣ) ≅ op (SingleObj.star ℤˣ) where
  hom := Quiver.Hom.op (-1 : ℤˣ)
  inv := Quiver.Hom.op (-1 : ℤˣ)
  hom_inv_id := congrArg Quiver.Hom.op (neg_one_mul (-1 : ℤˣ))
  inv_hom_id := congrArg Quiver.Hom.op (neg_one_mul (-1 : ℤˣ))

/-- Instance: a trace structure on the functor that takes a representation to its vector space, in
which `-1` acts on whatever is carried round the circle: `cyc(X, Y)` is `x ⊗ y ↦ (-1)y ⊗ x`. -/
noncomputable def signTrace : forgetSign.functor.TraceStructure where
  cyc X Y := β_ (X.obj _) (Y.obj _) ≪≫ whiskerRightIso (Y.mapIso minusOne) (X.obj _)
  cyc_naturality_left _ _ := ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)
  cyc_naturality_right _ _ _ g := ModuleCat.hom_ext (TensorProduct.ext' fun x y =>
    congrArg (fun z => z ⊗ₜ[ℚ] x)
      (ConcreteCategory.congr_hom (NatTrans.naturality g minusOne.hom) y).symm)
  cyc_assoc _ _ _ := ModuleCat.hom_ext (TensorProduct.ext_threefold fun _ _ _ => rfl)

/-- Example: in `signTrace` the sign representation is not carried round the circle by the
identity. -/
theorem signTrace_cyc_unit_ne :
    (signTrace.cyc (𝟙_ signReps) signRep).hom ≫ forgetSign.functor.map (ρ_ signRep).hom ≠
      forgetSign.functor.map (λ_ signRep).hom := by
  intro h
  have h1 : (1 : ℚ) • ((-1 : ℤ) • (1 : ℚ)) = (1 : ℚ) • (1 : ℚ) :=
    ConcreteCategory.congr_hom h ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ))
  norm_num at h1

/-- Example inside `Pr ℚ`: there are a monoidal object `B`, a 1-morphism out of it with a trace
structure, and an object of `B` that is not carried round the circle by the identity. -/
theorem exists_cyc_unit_ne : ∃ (B E : Pr.{0, 0, 1} ℚ) (_ : MonoidalCategory B) (F : B ⟶ E)
    (s : F.functor.TraceStructure) (X : B), Pr.IsBilinearCocontinuous ℚ (curriedTensor B) ∧
      (s.cyc (𝟙_ B) X).hom ≫ F.functor.map (ρ_ X).hom ≠ F.functor.map (λ_ X).hom :=
  ⟨signReps, _, inferInstance, forgetSign, signTrace, signRep, signReps_isBilinearCocontinuous,
    signTrace_cyc_unit_ne⟩

/-- Characterisation: in every categorical trace of the representations of `{1, -1}` carrying the
sign representation once round the circle is not the identity. -/
theorem cyc_unit_ne_of_categoricalTrace (t : Pr.CategoricalTrace signReps) :
    (t.trace.cyc (𝟙_ signReps) signRep).hom ≫ t.tr.functor.map (ρ_ signRep).hom ≠
      t.tr.functor.map (λ_ signRep).hom := by
  intro h
  obtain ⟨Φ, e, he⟩ := t.exists_factor _ forgetSign signTrace
  refine signTrace_cyc_unit_ne ?_
  rw [← cancel_epi (e.hom.app (𝟙_ signReps ⊗ signRep)), ← Category.assoc, he, Category.assoc,
    ← e.hom.naturality, ← e.hom.naturality, ← Category.assoc]
  congr 1
  exact (Φ.functor.map_comp _ _).symm.trans (congrArg Φ.functor.map h)

end SignRepresentation

end AdditionalLemmas.CategoricalTrace

section FloorValues

/-- Non-instance: on the coalgebra `ℚ[ℕ]` (group-likes `Xⁿ = single n 1`) with its regular right
coaction `Δ` and the left coaction `c ↦ X¹ ⊗ c`, the group-like `X⁰` is not in `HH⁰`, since
`Δ X⁰ = X⁰ ⊗ X⁰` while `fl(X¹ ⊗ X⁰) = X⁰ ⊗ X¹`. The two coactions commute (they form a
bicomodule), so `HH⁰` is not the locus of the bicomodule axiom `(λ ⊗ id) ρ = (id ⊗ ρ) λ`.
Catalogue: qt-def-0th-hochschild-cohomology-hh-0-v-of-a-bi-comodule. -/
theorem RightComodule.single_zero_not_mem_hochschildCohomologyZero :
    AddMonoidAlgebra.single 0 (1 : ℚ) ∉
      (RightComodule.self ℚ (AddMonoidAlgebra ℚ ℕ)).hochschildCohomologyZero
        { coact := TensorProduct.mk ℚ (AddMonoidAlgebra ℚ ℕ) (AddMonoidAlgebra ℚ ℕ)
            (AddMonoidAlgebra.single 1 1)
          coassoc := LinearMap.ext fun c => by
            simp [(AddMonoidAlgebra.isGroupLikeElem_single_one (R := ℚ) (A := ℚ)
              (1 : ℕ)).comul_eq_tmul_self]
          counit_coact := LinearMap.ext fun c => by simp } := by
  intro h
  rw [RightComodule.hochschildCohomologyZero, LinearMap.mem_eqLocus] at h
  have h' := congrArg (fun x => TensorProduct.lid ℚ (AddMonoidAlgebra ℚ ℕ)
    ((Coalgebra.counit (R := ℚ) (A := AddMonoidAlgebra ℚ ℕ)).rTensor _ x)) h
  simp [RightComodule.self] at h'
  exact absurd ((AddMonoidAlgebra.single_left_inj one_ne_zero).1 h') zero_ne_one

/-- Value: `ℤ` as a bimodule over itself has no nonzero relation `a v - v a`, so `HH₀(ℤ) = ℤ`
(relations `a v + v a` would instead span `2ℤ`).
Catalogue: qt-def-hochschild-homology-in-degree-0-module-of-coinvariants. -/
theorem Bimodule.commutatorSubmodule_int_eq_bot : Bimodule.commutatorSubmodule ℤ ℤ ℤ = ⊥ :=
  Bimodule.commutatorSubmodule_self_eq_bot ℤ ℤ

end FloorValues
