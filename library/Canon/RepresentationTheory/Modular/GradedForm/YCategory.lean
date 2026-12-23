import Canon.RepresentationTheory.Modular.GradedForm.GradedAlgebra
import Canon.CategoryTheory.Triangulated.YCategory
import Canon.RepresentationTheory.Modular.GradedForm.SForm
import Canon.RepresentationTheory.Modular.Graded
import Mathlib.CategoryTheory.Preadditive.Projective.Basic

universe w u v

open CategoryTheory Limits DirectSum

namespace CategoryTheory
variable (Y : Type*) [AddCommGroup Y] {C : Type u} [Category.{v} C] [HasShift C Y]
/-- `M` is a *Y-generator* of `C`: every object is a quotient (the target of an epimorphism) of a
finite direct sum `⊕_i M⟦ν_i⟧`, i.e. of an object of `M_Y`.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §E.3, closing definition.
Catalogue: rt-def-y-generator-abelian-y-category. -/
def IsYGenerator [Preadditive C] [HasFiniteBiproducts C] (M : C) : Prop :=
  ∀ X : C, ∃ (n : ℕ) (ν : Fin n → Y) (f : biproduct (fun i => M⟦ν i⟧) ⟶ X), Epi f

/-- A *projective Y-generator*: a projective object `P` whose shifts `P⟦ν⟧` generate `C`.
See more: Andersen–Jantzen–Soergel, Astérisque 220, Introduction to Sections 14-16, p. 179, prose.
Catalogue: rt-def-projective-y-generator. -/
def IsProjectiveYGenerator [Preadditive C] [HasFiniteBiproducts C] (P : C) : Prop :=
  Projective P ∧ IsYGenerator Y P

variable {Y}
/-- The degree-`ν` piece `Hom_C(M⟦ν⟧, N)` of `Hom^•_C(M, N)`.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §E.3, formulas (1)-(2).
Catalogue: rt-con-graded-hom-group-hom-c-bullet-y-category-composition. -/
abbrev YGradedHom (M N : C) (ν : Y) : Type v := M⟦ν⟧ ⟶ N

/-- The composition of `Hom^•`: `φ ∈ Hom(M₁⟦ν⟧, M₂)`, `ψ ∈ Hom(M₂⟦ν'⟧, M₃)` give
`ψ ∘ φ⟦ν'⟧ ∘ φ_{ν,ν'} ∈ Hom(M₁⟦κ⟧, M₃)`, `κ = ν + ν'`.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §E.3, formulas (1)-(2).
Catalogue: rt-con-graded-hom-group-hom-c-bullet-y-category-composition. -/
def YGradedHom.comp [Preadditive C] {M₁ M₂ M₃ : C} {ν ν' : Y} (φ : YGradedHom M₁ M₂ ν)
    (ψ : YGradedHom M₂ M₃ ν') (κ : Y) (h : ν + ν' = κ) : YGradedHom M₁ M₃ κ :=
  (shiftFunctorAdd' C ν ν' κ h).hom.app M₁ ≫ φ⟦ν'⟧' ≫ ψ

variable (Y) in
/-- The `Y`-graded group `Hom^•_C(M, N) = ⊕_{ν ∈ Y} Hom_C(M⟦ν⟧, N)`.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §E.3, formulas (1)-(2).
Catalogue: rt-con-graded-hom-group-hom-c-bullet-y-category-composition. -/
abbrev YGradedHomSum [Preadditive C] (M N : C) : Type _ := ⨁ ν : Y, YGradedHom M N ν

variable [Preadditive C] [∀ ν : Y, (shiftFunctor C ν).Additive]
/-- The composition `Hom(M₁⟦ν⟧, M₂) × Hom(M₂⟦ν'⟧, M₃) → Hom(M₁⟦ν + ν'⟧, M₃)`, biadditive.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §E.3, formulas (1)-(2).
Catalogue: rt-con-graded-hom-group-hom-c-bullet-y-category-composition. -/
def YGradedHom.compAddHom (M₁ M₂ M₃ : C) (ν ν' : Y) :
    YGradedHom M₁ M₂ ν →+ YGradedHom M₂ M₃ ν' →+ YGradedHom M₁ M₃ (ν + ν') :=
  AddMonoidHom.mk' (fun φ => AddMonoidHom.mk' (fun ψ => φ.comp ψ _ rfl)
    fun ψ ψ' => by simp only [YGradedHom.comp, Preadditive.comp_add]) fun φ φ' => by
      ext ψ; simp only [YGradedHom.comp, Functor.map_add, Preadditive.add_comp,
        Preadditive.comp_add, AddMonoidHom.mk'_apply, AddMonoidHom.add_apply]

/-- The bilinear composition `Hom^•(M₁, M₂) × Hom^•(M₂, M₃) → Hom^•(M₁, M₃)` on direct sums.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §E.3, formulas (1)-(2).
Catalogue: rt-con-graded-hom-group-hom-c-bullet-y-category-composition. -/
def YGradedHomSum.comp [DecidableEq Y] (M₁ M₂ M₃ : C) :
    YGradedHomSum Y M₁ M₂ →+ YGradedHomSum Y M₂ M₃ →+ YGradedHomSum Y M₁ M₃ :=
  toAddMonoid fun ν => AddMonoidHom.flip <| toAddMonoid fun ν' => AddMonoidHom.flip <|
    (of (YGradedHom M₁ M₃) (ν + ν')).compHom.comp (YGradedHom.compAddHom M₁ M₂ M₃ ν ν')

end CategoryTheory

namespace CombinatorialObject
variable {Ω Φ A : Type*} [CommRing A] {h : Φ → A} {up : Φ → Ω → Ω}
/-- Transport of a submodule of `M(a) ⊕ M(b)` along `b = c` (plumbing for `reindex`).
See more: Andersen–Jantzen–Soergel, Astérisque 220, §18.5, equation (2).
Catalogue: rt-con-y-graded-shift-m-tau-graded-combinatorial-category-k. -/
def castSnd (M : CombinatorialObject.{w} A h up) {a b c : Ω} (S : Submodule A (M.obj a × M.obj b))
    (e : b = c) : Submodule A (M.obj a × M.obj c) := e ▸ S

/-- The reindexing `(M ∘ f)(λ) = M(f λ)`, `(M ∘ f)(λ,β) = M(f λ, β)` of `M ∈ K(Ω,A)` (f commutes
with every `β↑`); for `f λ = λ − τ` it is the shift of §9.13(1).
See more: Andersen–Jantzen–Soergel, Astérisque 220, §14.12, unnumbered.
Catalogue: rt-con-category-structure-k-shift-functors-m-m-p. -/
def reindex (M : CombinatorialObject.{w} A h up) (f : Ω → Ω)
    (hf : ∀ β l, up β (f l) = f (up β l)) : CombinatorialObject.{w} A h up where
  obj l := M.obj (f l)
  bijective_smul l γ := M.bijective_smul (f l) γ
  sub l β := M.castSnd (M.sub (f l) β) (hf β l)
  map_smul_sub l β γ hγ := by
    have key : ∀ {b c : Ω} (S : Submodule A (M.obj (f l) × M.obj b)) (e : b = c),
        (M.castSnd S e).map (h γ • LinearMap.id) = M.castSnd (S.map (h γ • LinearMap.id)) e := by
      rintro b c S rfl; rfl
    exact (key _ _).trans (congrArg (M.castSnd · (hf β l)) (M.map_smul_sub (f l) β γ hγ))
  sub_le_ker_snd l β hl := by
    have key : ∀ {b c : Ω} (S : Submodule A (M.obj (f l) × M.obj b)) (e : b = c),
        S ≤ (LinearMap.snd A _ _).ker → M.castSnd S e ≤ (LinearMap.snd A _ _).ker := by
      rintro b c S rfl hS; exact hS
    exact key _ _ (M.sub_le_ker_snd _ β ((hf β l).trans (congrArg f hl)))

/-- Reindexing along `f` as an endofunctor of `K(Ω,A)`: `φ ↦ (φ_{f λ})_λ`.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §14.12, unnumbered.
Catalogue: rt-con-category-structure-k-shift-functors-m-m-p. -/
def reindexFunctor (f : Ω → Ω) (hf : ∀ β l, up β (f l) = f (up β l)) :
    CombinatorialObject.{w} A h up ⥤ CombinatorialObject.{w} A h up where
  obj M := M.reindex f hf
  map {M N} φ := Hom.mk (fun l => φ.app (f l)) fun l β x hx => by
    have key : ∀ {b c : Ω} (e : b = c) (S : Submodule A (M.obj (f l) × M.obj b))
        (T : Submodule A (N.obj (f l) × N.obj b)), (∀ y ∈ S, (φ.app (f l) y.1, φ.app b y.2) ∈ T) →
          ∀ y ∈ M.castSnd S e, (φ.app (f l) y.1, φ.app c y.2) ∈ N.castSnd T e := by
      rintro b c rfl S T hST; exact hST
    exact key (hf β l) _ _ (φ.map_sub (f l) β) x hx

/-- The shift functors `M ↦ M[pν]` that make `K(Ω)` a `(pℤR)`-category: `M[pν](λ) = M(λ − pν)` and
`M[pν](λ,β) = M(λ − pν, β)`. `Ω` is a set of weights and `L` a group of weights such that `λ + pν`
stays in `Ω` and `β↑(λ + pν) = β↑λ + pν` for `λ ∈ Ω`, `ν ∈ L`; in the source `Ω` is an orbit of `W_p`
and `L = ℤR`. Only the translations by `pν` are asked to act on `Ω`: those by `ν` do not.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §14.12, unnumbered.
Catalogue: rt-con-category-structure-k-shift-functors-m-m-p. -/
def pShiftFunctor {X : Type*} [AddCommGroup X] {Ω : Set X} {up : Φ → Ω → Ω} {L : AddSubgroup X}
    {p : ℕ} (hΩ : ∀ ν ∈ L, ∀ l ∈ Ω, l + p • ν ∈ Ω)
    (hup : ∀ β, ∀ ν (hν : ν ∈ L), ∀ l : Ω,
      (up β ⟨l + p • ν, hΩ ν hν l l.2⟩ : X) = up β l + p • ν) (ν : L) :
    CombinatorialObject.{w} A h up ⥤ CombinatorialObject.{w} A h up :=
  reindexFunctor (fun l => ⟨l + p • -(ν : X), hΩ _ (neg_mem ν.2) l l.2⟩) fun β l =>
    Subtype.ext (hup β _ (neg_mem ν.2) l)

end CombinatorialObject

namespace GradedCombinatorialObject
variable {Ω Φ A σA : Type*} [CommRing A] [SetLike σA A] {𝒜 : ℤ → σA} {h : Φ → A} {up : Φ → Ω → Ω}
/-- The reindexing `M ∘ f` of `M ∈ K̃(Ω,A)`, with gradings `(M ∘ f)(λ)_i = M(f λ)_i`.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §18.5, equation (2).
Catalogue: rt-con-y-graded-shift-m-tau-graded-combinatorial-category-k. -/
def reindex (M : GradedCombinatorialObject.{w} 𝒜 h up) (f : Ω → Ω)
    (hf : ∀ β l, up β (f l) = f (up β l)) : GradedCombinatorialObject.{w} 𝒜 h up where
  toCombinatorialObject := M.toCombinatorialObject.reindex f hf
  grading l := M.grading (f l)
  decomposition l := M.decomposition (f l)
  gradedSMul l := M.gradedSMul (f l)
  homogeneous_sub l β x hx i := by
    have key : ∀ {b c : Ω} (e : b = c) (P : ∀ x, Submodule A (M.obj (f l) × M.obj x) → Prop) S,
        P b S → P c (M.toCombinatorialObject.castSnd S e) := by
      rintro b c rfl P S hS; exact hS
    exact key (hf β l) (fun b S => ∀ y ∈ S, ∀ i, ((decompose (M.grading (f l)) y.1 i : M.obj (f l)),
      (decompose (M.grading b) y.2 i : M.obj b)) ∈ S) _ (M.homogeneous_sub (f l) β) x hx i

variable {Y : Type*} [AddCommGroup Y] [AddAction Y Ω] (ℓ : Y →+ ℤ)
  (hup : ∀ β (τ : Y) l, up β (τ +ᵥ l) = τ +ᵥ up β l)
/-- The `Y`-graded shift `M[τ]` on `K(Ω,S_k)`: `M[τ](λ) = M(λ − τ)(−l(τ))`,
`M[τ](λ,β) = M(λ − τ, β)(−l(τ))`, for the character `l = ℓ : Y → ℤ`.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §18.5, equation (2).
Catalogue: rt-con-y-graded-shift-m-tau-graded-combinatorial-category-k. -/
noncomputable def yShift (M : GradedCombinatorialObject.{w} 𝒜 h up) (τ : Y) :
    GradedCombinatorialObject.{w} 𝒜 h up :=
  (M.reindex (fun l => -τ +ᵥ l) fun β l => hup β _ l).shift (-ℓ τ)

/-- The shift `M ↦ M[τ]` as an endofunctor of `K̃(Ω,A)`: on morphisms `φ ↦ (φ_{λ−τ})_λ`, which
preserves the gradings since `M[τ](λ)_j = M(λ − τ)_{j+l(τ)}`.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §18.5, equation (2).
Catalogue: rt-con-y-graded-shift-m-tau-graded-combinatorial-category-k. -/
noncomputable def yShiftFunctor (τ : Y) :
    GradedCombinatorialObject.{w} 𝒜 h up ⥤ GradedCombinatorialObject.{w} 𝒜 h up where
  obj M := M.yShift ℓ hup τ
  map φ := ⟨(CombinatorialObject.reindexFunctor (fun l => -τ +ᵥ l) (fun β l => hup β _ l)).map
    φ.toHom, fun l i x hx => φ.map_grading (-τ +ᵥ l) _ x hx⟩

/-- `Hom^•_L(M,N)_{τ,i} = Hom(M[τ]⟨i⟩, N)`: degree-preserving maps `M[τ]⟨i⟩ → N` of `K(Ω,A)`.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §18.5, equation (5).
Catalogue: rt-con-graded-hom-space-hom-bullet-l-k. -/
def homBulletComponent (M N : GradedCombinatorialObject.{w} 𝒜 h up) (τ : Y) (i : ℤ) :
    AddSubgroup (((M.yShift ℓ hup τ).shift i).toCombinatorialObject ⟶ N.toCombinatorialObject) where
  carrier := {φ | ∀ l j, ∀ x ∈ ((M.yShift ℓ hup τ).shift i).grading l j, φ.app l x ∈ N.grading l j}
  add_mem' hφ hψ l j x hx := (N.grading l j).add_mem (hφ l j x hx) (hψ l j x hx)
  zero_mem' l j _ _ := (N.grading l j).zero_mem
  neg_mem' hφ l j x hx := (N.grading l j).neg_mem (hφ l j x hx)

/-- The `(Y × ℤ)`-graded space `Hom^•_L(M,N) = ⊕_{(τ,i)} Hom_{K(Ω,S_k)}(M[τ]⟨i⟩, N)`.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §18.5, equation (5).
Catalogue: rt-con-graded-hom-space-hom-bullet-l-k. -/
abbrev homBullet (M N : GradedCombinatorialObject.{w} 𝒜 h up) : Type _ :=
  ⨁ p : Y × ℤ, homBulletComponent ℓ hup M N p.1 p.2

end GradedCombinatorialObject

namespace GradedModuleCat
variable {ι k R : Type*} [DecidableEq ι] [AddCommGroup ι] [CommRing k] [Ring R] [Algebra k R]
  {𝒜 : ι → Submodule k R} [GradedAlgebra 𝒜]
/-- The grading shift `M ↦ M(d)` of E.1(1) on graded modules: `(M(d))_j = M_{j−d}`, same maps.
On `C(Ω,S_k)` (`ι = Y × ℤ`): `M(i) = M(0,i)` and `M[τ] = M(τ,0)`.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §18.7, opening paragraph.
Catalogue: rt-not-shifted-objects-m-m-tau-graded-deformation-category-c. -/
noncomputable def gradingShift (d : ι) : GradedModuleCat.{w} 𝒜 ⥤ GradedModuleCat.{w} 𝒜 where
  obj M :=
    { carrier := M.carrier
      grading := fun j => M.grading (j - d)
      decomposition := DirectSum.IsInternal.chooseDecomposition _ <| by
        have h := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top M.grading).1
          (DirectSum.Decomposition.isInternal M.grading)
        exact (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
          ⟨h.1.comp sub_left_injective, ((Equiv.subRight d).iSup_comp (g := M.grading)).trans h.2⟩
      gradedSMul := ⟨fun i j _ _ ha hm => by
        rw [vadd_eq_add, add_sub_assoc]; exact SetLike.GradedSMul.smul_mem (B := M.grading) ha hm⟩ }
  map f := ⟨f.hom, fun j => f.map_grading (j - d)⟩

variable {Y : Type*} [AddCommGroup Y] [DecidableEq Y] {𝒜 : Y × ℤ → Submodule k R} [GradedAlgebra 𝒜]
/-- The internal shift `M ↦ M(i)` on `C(Ω,S_k)`: `M(i)_{(τ,j)} = M_{(τ,j−i)}`.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §18.7, opening paragraph.
Catalogue: rt-not-shifted-objects-m-m-tau-graded-deformation-category-c. -/
noncomputable abbrev degreeShift (i : ℤ) : GradedModuleCat.{w} 𝒜 ⥤ GradedModuleCat.{w} 𝒜 :=
  gradingShift ((0 : Y), i)

/-- The lattice shift `M ↦ M[τ]` on `C(Ω,S_k)`: `M[τ]_{(σ,j)} = M_{(σ−τ,j)}`.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §18.7, opening paragraph.
Catalogue: rt-not-shifted-objects-m-m-tau-graded-deformation-category-c. -/
noncomputable abbrev latticeShift (τ : Y) : GradedModuleCat.{w} 𝒜 ⥤ GradedModuleCat.{w} 𝒜 :=
  gradingShift (τ, (0 : ℤ))

end GradedModuleCat
