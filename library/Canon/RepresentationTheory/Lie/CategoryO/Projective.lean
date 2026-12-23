import Canon.RepresentationTheory.Lie.CategoryO.Basic
import Canon.RingTheory.Bialgebra.TensorModule
import Canon.RingTheory.HopfAlgebra.Drinfeld.Basic
import Mathlib.Algebra.Lie.Subalgebra
import Mathlib.CategoryTheory.Retract
import Mathlib.RingTheory.Ideal.Quotient.Operations

universe u v w

open CategoryTheory TensorProduct

open scoped ModuleCat

namespace UniversalEnvelopingAlgebra

variable {K : Type u} [Field K] {L : Type v} [LieRing L] [LieAlgebra K L]

section Module

variable (M : Type w) [AddCommGroup M] [Module K M] [Module (UniversalEnvelopingAlgebra K L) M]

/-- The maximal locally `U(𝔭)`-finite `U(𝔤)`-submodule `Γ_𝔭 M`: the supremum of the submodules
all of whose vectors are locally `U(𝔭)`-finite.
See more: khovanov-functor-valued-tangles, §6.3, example 2, unnumbered.
Catalogue: qt-def-zuckerman-functor. -/
def finitePart (𝔭 : LieSubalgebra K L) : Submodule (UniversalEnvelopingAlgebra K L) M :=
  sSup {N | ∀ m ∈ N, IsFiniteVector 𝔭 m}

variable [IsScalarTower K (UniversalEnvelopingAlgebra K L) M] in
/-- The kernel of the maximal locally `U(𝔭)`-finite quotient `Q_𝔭 M`: the intersection of the
`U(𝔤)`-submodules `N` with `M ⧸ N` locally `U(𝔭)`-finite. On `O` the quotient by it is locally
`U(𝔭)`-finite; on arbitrary modules it need not be (for `K[X]` over the abelian Lie algebra `K`
and `𝔭 = ⊤` the kernel is `0`).
See more: khovanov-functor-valued-tangles, §6.3, example 2, unnumbered.
Catalogue: qt-def-zuckerman-functor. -/
def finiteQuotientKernel (𝔭 : LieSubalgebra K L) : Submodule (UniversalEnvelopingAlgebra K L) M :=
  sInf {N | IsLocallyFinite (M ⧸ N) 𝔭}

end Module

variable (𝔥 𝔟 𝔭 : LieSubalgebra K L)

/-- The inclusion functor `I_𝔭 : O^𝔭 ⥤ O`.
See more: khovanov-functor-valued-tangles, §6.3, example 2, unnumbered.
Catalogue: qt-def-zuckerman-functor. -/
def parabolicInclusion : ParabolicCategoryO.{u, v, w} 𝔥 𝔟 𝔭 ⥤ CategoryO.{u, v, w} 𝔥 𝔟 :=
  ObjectProperty.ιOfLE fun _ h => h.1

/-- The *Zuckerman functor* `Γ_𝔭`, sending a `U(𝔤)`-module to its maximal locally
`U(𝔭)`-finite submodule (on `O` it is the right adjoint of `I_𝔭`).
The source introduces `Γ_𝔭` in prose (p. 723). The source's `Γ_𝔭` is the right adjoint of
`I_𝔭 : 𝒪_𝔭 → 𝒪`, a functor `𝒪 → 𝒪_𝔭`. This declaration is an endofunctor of all `U(𝔤)`-modules,
given by the maximal locally `U(𝔭)`-finite submodule. That it carries `O` into `O^𝔭` and is there
right adjoint to `parabolicInclusion` is not a declaration of this module, and the derived functor
`RΓ_𝔭` is not declared.
See more: khovanov-functor-valued-tangles, §6.3, example 2, unnumbered.
Catalogue: qt-def-zuckerman-functor. -/
def zuckermanFunctor :
    ModuleCat.{w} (UniversalEnvelopingAlgebra K L) ⥤ ModuleCat.{w} (UniversalEnvelopingAlgebra K L)
    where
  obj M := ModuleCat.of _ (finitePart M 𝔭)
  map {M N} f := ModuleCat.ofHom <| f.hom.restrict fun m hm => by
    refine (sSup_le fun P hP => (Submodule.le_comap_map f.hom P).trans
      (Submodule.comap_mono (le_sSup (show ∀ n ∈ P.map f.hom, IsFiniteVector 𝔭 n from ?_))) :
        finitePart M 𝔭 ≤ (finitePart N 𝔭).comap f.hom) hm
    rintro _ ⟨m, hm, rfl⟩
    obtain ⟨V, hmV, hV, hst⟩ := hP m hm
    refine ⟨V.map (f.hom.restrictScalars K), ⟨m, hmV, rfl⟩, inferInstance, ?_⟩
    rintro x hx _ ⟨v, hv, rfl⟩
    exact ⟨_, hst x hx v hv, f.hom.map_smul _ _⟩

/-- The *Bernstein functor* `Q_𝔭`, sending a `U(𝔤)`-module `M` to `M ⧸ finiteQuotientKernel M 𝔭`,
on `O` its maximal locally `U(𝔭)`-finite quotient (on `O` it is the left adjoint of `I_𝔭`). On an
arbitrary `U(𝔤)`-module this quotient need not be locally `U(𝔭)`-finite, so it is not there a
maximal locally `U(𝔭)`-finite quotient: the example is at `finiteQuotientKernel`.
The source's `Q_𝔭` (p. 723, quoted at `zuckermanFunctor`) is the left adjoint of
`I_𝔭 : 𝒪_𝔭 → 𝒪`, a functor `𝒪 → 𝒪_𝔭`. This declaration is instead an endofunctor of all
`U(𝔤)`-modules. That it carries `O` into `O^𝔭` and is there left adjoint to
`parabolicInclusion` is not a declaration of this module, and the derived functor `LQ_𝔭` is not
declared.
See more: khovanov-functor-valued-tangles, §6.3, example 2, unnumbered.
Catalogue: qt-def-zuckerman-functor. -/
def bernsteinFunctor :
    ModuleCat.{w} (UniversalEnvelopingAlgebra K L) ⥤ ModuleCat.{w} (UniversalEnvelopingAlgebra K L)
    where
  obj M := ModuleCat.of _ (M ⧸ finiteQuotientKernel M 𝔭)
  map {M N} f := ModuleCat.ofHom <| Submodule.mapQ _ _ f.hom fun m hm =>
    Submodule.mem_sInf.mpr fun P hP => Submodule.mem_sInf.mp hm (P.comap f.hom) fun x => by
      let g := (P.comap f.hom).mapQ P f.hom le_rfl
      have hg : Function.Injective g := by
        rw [← LinearMap.ker_eq_bot, Submodule.ker_mapQ, Submodule.mkQ_map_self]
      obtain ⟨V, hxV, hV, hst⟩ := hP (g x)
      refine ⟨V.comap (g.restrictScalars K), hxV,
        FiniteDimensional.of_injective ((g.restrictScalars K).restrict fun _ h => h)
          fun a b hab => Subtype.ext (hg (congrArg Subtype.val hab)), fun y hy v hv => ?_⟩
      change g (ι K y • v) ∈ V
      rw [map_smul]
      exact hst y hy _ hv
  map_id M := ModuleCat.hom_ext <| Submodule.linearMap_qext _ rfl
  map_comp f g := ModuleCat.hom_ext <| Submodule.linearMap_qext _ rfl

section Projective

variable (K L)

/-- Bernstein–Gelfand's category `C`: finitely generated `U(𝔤)`-modules on which the centre `Z`
acts through a finite-dimensional quotient `Z ⧸ I`.
See more: khovanov-functor-valued-tangles, §6.3, example 2, unnumbered.
Catalogue: qt-def-projective-functor. -/
def zFiniteCategory : ObjectProperty (ModuleCat.{w} (UniversalEnvelopingAlgebra K L)) := fun M =>
  Module.Finite (UniversalEnvelopingAlgebra K L) M ∧
    ∃ I : Ideal (Subalgebra.center K (UniversalEnvelopingAlgebra K L)),
      FiniteDimensional K (_ ⧸ I) ∧ ∀ z ∈ I, ∀ m : M, (z : UniversalEnvelopingAlgebra K L) • m = 0

variable {K L}

/-- The `θ`-primary component of a `U(𝔤)`-module: vectors killed by some power `θ ^ n` of an ideal
`θ` of the centre; for `M ∈ C` and `θ` maximal it is the summand `P_θ M ∈ C_θ`.
See more: khovanov-functor-valued-tangles, §6.3, example 2, unnumbered.
Catalogue: qt-def-projective-functor. -/
def primaryComponent (θ : Ideal (Subalgebra.center K (UniversalEnvelopingAlgebra K L)))
    (M : Type w) [AddCommGroup M] [Module (UniversalEnvelopingAlgebra K L) M] :
    Submodule (UniversalEnvelopingAlgebra K L) M where
  carrier := {m | ∃ n : ℕ, ∀ z ∈ θ ^ n, (z : UniversalEnvelopingAlgebra K L) • m = 0}
  add_mem' := by
    rintro a b ⟨i, hi⟩ ⟨j, hj⟩
    refine ⟨max i j, fun z hz => ?_⟩
    rw [smul_add, hi z (Ideal.pow_le_pow_right (le_max_left i j) hz),
      hj z (Ideal.pow_le_pow_right (le_max_right i j) hz), add_zero]
  zero_mem' := ⟨0, fun _ _ => smul_zero _⟩
  smul_mem' := by
    rintro u m ⟨n, hn⟩
    refine ⟨n, fun z hz => ?_⟩
    rw [smul_smul, ← Subalgebra.mem_center_iff.mp z.2 u, ← smul_smul, hn z hz, smul_zero]

/-- The projection functor `P_θ`, sending a module to its `θ`-primary component.
See more: khovanov-functor-valued-tangles, §6.3, example 2, unnumbered.
Catalogue: qt-def-projective-functor. -/
def primaryProjection (θ : Ideal (Subalgebra.center K (UniversalEnvelopingAlgebra K L))) :
    ModuleCat.{w} (UniversalEnvelopingAlgebra K L) ⥤ ModuleCat.{w} (UniversalEnvelopingAlgebra K L)
    where
  obj M := ModuleCat.of _ (primaryComponent θ M)
  map f := ModuleCat.ofHom <| f.hom.restrict fun _ ⟨n, hn⟩ =>
    ⟨n, fun z hz => by rw [← map_smul, hn z hz, map_zero]⟩

end Projective

end UniversalEnvelopingAlgebra

namespace UniversalEnvelopingAlgebra

variable (K : Type u) [Field K] (L : Type v) [LieRing L] [LieAlgebra K L]

/-- A *projective functor*: an endofunctor `F` of Bernstein–Gelfand's category `C` that is a direct
summand (a retract) of `T_V` restricted to `C`, for a finite-dimensional representation `V`.
See more: khovanov-functor-valued-tangles, §6.3, example 2, unnumbered.
Catalogue: qt-def-projective-functor. -/
def IsProjectiveFunctor (F : (zFiniteCategory.{u, v, w} K L).FullSubcategory ⥤
    (zFiniteCategory.{u, v, w} K L).FullSubcategory) : Prop :=
  ∃ V : ModuleCat.{w} (UniversalEnvelopingAlgebra K L), FiniteDimensional K V ∧
    Nonempty (Retract (F ⋙ (zFiniteCategory K L).ι)
      ((zFiniteCategory K L).ι ⋙ Bialgebra.tensoringFunctor K V))

end UniversalEnvelopingAlgebra
