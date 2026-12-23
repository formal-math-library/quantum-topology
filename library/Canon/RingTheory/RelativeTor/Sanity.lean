import Canon.RingTheory.RelativeTor
import Canon.CategoryTheory.Abelian.ProjectiveClass.Sanity
import Mathlib.CategoryTheory.Monoidal.Tor
import Mathlib.RingTheory.Flat.Tensor
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.Basis.VectorSpace

namespace ModuleCat.RelativeTorSanity

open CategoryTheory MonoidalCategory

universe u

section Flat

variable (k : Type u) [CommRing k] {A : Type u} [CommRing A] [Algebra k A]

/-- Flatness half, converse: for every commutative ring `k`, a flat `A`-module is relatively
flat (a `k`-split sequence is short exact, and `(-) ⊗_A F` preserves short exact sequences).
With `flat_of_isRelativelyFlat` this gives relatively flat ⇔ flat over a field. This rules out
a stronger notion of relative flatness, which fails for `k` a field, `A = F = k[x]` and
`0 → k[x] →x k[x] → k → 0`.
Catalogue: ht-def-relative-tor-relative-torsion-product. -/
theorem isRelativelyFlat_of_flat (F : ModuleCat.{u} A) [Module.Flat A F] :
    IsRelativelyFlat k F := by
  intro S ⟨σ⟩
  have h := σ.shortExact
  have hf : Function.Injective S.f := h.moduleCat_injective_f
  have hg : Function.Surjective S.g := h.moduleCat_surjective_g
  have hfg : Function.Exact S.f S.g :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact (S.map _)).mp h.exact
  apply ModuleCat.shortComplex_shortExact
  · exact Module.Flat.rTensor_exact F hfg
  · exact Module.Flat.rTensor_preserves_injective_linearMap _ hf
  · exact LinearMap.rTensor_surjective _ hg

end Flat

section Field

variable (k : Type u) [Field k] {A : Type u} [CommRing A] [Algebra k A]

/-- Over a field `k`, the `k`-split epimorphisms of `A`-modules are exactly the epimorphisms
(the surjections). Catches the split read over `A` rather than over `k`.
Catalogue: ht-def-relative-tor-relative-torsion-product. -/
theorem relativeProjectiveClass_E_iff_epi {X Y : ModuleCat.{u} A} (p : X ⟶ Y) :
    (relativeProjectiveClass k A).E p ↔ Epi p := by
  change IsSplitEpi ((restrictScalars.{u} (algebraMap k A)).map p) ↔ Epi p
  have projV : ∀ V : ModuleCat.{u} k, Projective V := fun _ => inferInstance
  rw [ModuleCat.epi_iff_surjective]
  constructor
  · intro _
    exact (ModuleCat.epi_iff_surjective ((restrictScalars.{u} (algebraMap k A)).map p)).1
      inferInstance
  · intro hp
    have : Epi ((restrictScalars.{u} (algebraMap k A)).map p) :=
      (ModuleCat.epi_iff_surjective _).2 hp
    have := projV ((restrictScalars.{u} (algebraMap k A)).obj Y)
    exact IsSplitEpi.mk' ⟨Projective.factorThru (𝟙 _) _, Projective.factorThru_comp _ _⟩

/-- Over a field `k`, the relatively projective `A`-modules are exactly the projective ones.
Catalogue: ht-def-relative-tor-relative-torsion-product. -/
theorem relativeProjectiveClass_P_iff_projective (U : ModuleCat.{u} A) :
    (relativeProjectiveClass k A).P U ↔ Projective U := by
  rw [(relativeProjectiveClass k A).mem_P_iff]
  constructor
  · intro h
    exact ⟨fun f e he => h e ((relativeProjectiveClass_E_iff_epi k e).2 he) f⟩
  · intro _ X Y p hp g
    have := (relativeProjectiveClass_E_iff_epi k p).1 hp
    exact Projective.factors g p

/-- Test, flatness half: over a field `k`, a relatively flat `A`-module is flat
(every short exact sequence of `A`-modules is `k`-split). Catches a relative flatness that tests
only `A`-split sequences, which every module satisfies.
Catalogue: ht-def-relative-tor-relative-torsion-product. -/
theorem flat_of_isRelativelyFlat {F : ModuleCat.{u} A} (hF : IsRelativelyFlat k F) :
    Module.Flat A F := by
  rw [Module.Flat.iff_rTensor_injective']
  intro N
  have projV : ∀ V : ModuleCat.{u} k, Projective V := fun _ => inferInstance
  let S : ShortComplex (ModuleCat.{u} A) :=
    ShortComplex.mk (ModuleCat.ofHom N.subtype) (ModuleCat.ofHom N.mkQ)
      (ModuleCat.hom_ext (LinearMap.ext fun x => (Submodule.Quotient.mk_eq_zero N).2 x.2))
  have hS : (S.map (restrictScalars.{u} (algebraMap k A))).ShortExact :=
    { exact := (ShortComplex.moduleCat_exact_iff _).2 fun x hx =>
        ⟨⟨x, (Submodule.Quotient.mk_eq_zero N).1 hx⟩, rfl⟩
      mono_f := (ModuleCat.mono_iff_injective _).2 fun a b h => N.injective_subtype h
      epi_g := (ModuleCat.epi_iff_surjective _).2 fun y => by
        obtain ⟨a, rfl⟩ := N.mkQ_surjective y
        exact ⟨a, rfl⟩ }
  have := projV (S.map (restrictScalars.{u} (algebraMap k A))).X₃
  have := (hF S ⟨hS.splittingOfProjective⟩).mono_f
  exact (ModuleCat.mono_iff_injective _).1 this

/-- Test, Tor half: over a field `k`, every relative Tor functor
`Tor^{A;k}_n(-, N)` is isomorphic to Mathlib's absolute `Tor'_n(-, N)`. Catches a degree shift
and a wrong projective class. Catalogue: ht-def-relative-tor-relative-torsion-product. -/
theorem nonempty_iso_tor {N : ModuleCat.{u} A} {n : ℕ} (L : RelativeTor k N n)
    (M : ModuleCat.{u} A) :
    Nonempty (L.functor.obj M ≅ ((Tor' (ModuleCat.{u} A) n).obj M).obj N) := by
  obtain ⟨e⟩ := ProjectiveClass.Sanity.nonempty_iso_leftDerived
    (relativeProjectiveClass_P_iff_projective k)
    (fun _ _ p => relativeProjectiveClass_E_iff_epi k p) L
  exact ⟨e.app M⟩

/-- Over a field `k`, a projective resolution of an `A`-module `X` in Mathlib's sense is a
relatively projective resolution: its terms are projective, hence relatively projective, its
augmented complex is exact, hence `P`-exact, and its augmentation is an epimorphism, hence
`k`-split. -/
noncomputable def resolutionOfProjectiveResolution {X : ModuleCat.{u} A}
    (P : ProjectiveResolution X) : (relativeProjectiveClass k A).Resolution X where
  complex := P.complex
  mem _ := (relativeProjectiveClass_P_iff_projective k _).2 inferInstance
  π := P.π.f 0
  d_comp_π := P.complex_d_comp_π_f_zero
  isPExact n := by
    intro U hU g hg
    have := (relativeProjectiveClass_P_iff_projective k U).1 hU
    rcases n with _ | n
    · exact ⟨P.exact₀.liftFromProjective g hg, P.exact₀.liftFromProjective_comp g hg⟩
    · exact ⟨(P.exact_succ n).liftFromProjective g hg,
        (P.exact_succ n).liftFromProjective_comp g hg⟩
  E_π := (relativeProjectiveClass_E_iff_epi k _).2
    (Limits.epi_of_isColimit_cofork P.isColimitCokernelCofork)

/-- Inhabitant: over a field `k`, for every commutative `k`-algebra `A`, every `A`-module `N`
and every `n`, the relative Tor functor `Tor^{A;k}_n(-, N)` is Mathlib's left derived functor
of `(-) ⊗_A N`, each module resolved by Mathlib's chosen projective resolution; `iso` is
`ProjectiveResolution.isoLeftDerivedObj` and `map_eq` is
`ProjectiveResolution.isoLeftDerivedObj_hom_naturality`. Not degenerate: at `A = k[x]`,
`N = k[x]/(x)` and `n = 1` its value at `k[x]/(x)` is `Tor^{k[x]}_1(k, k) ≅ k ≠ 0`.
Catalogue: ht-def-relative-tor-relative-torsion-product. -/
noncomputable def relativeTorOfField (N : ModuleCat.{u} A) (n : ℕ) : RelativeTor k N n where
  functor := (tensorRight N).leftDerived n
  resolution X := resolutionOfProjectiveResolution k (projectiveResolution X)
  iso X := (projectiveResolution X).isoLeftDerivedObj (tensorRight N) n
  map_eq _ _ f φ hφ := (Iso.eq_comp_inv _).2
    (ProjectiveResolution.isoLeftDerivedObj_hom_naturality f _ _ φ hφ _ n)

/-- Test, Tor half, existence form: over a field `k`, a relative Tor functor
`Tor^{A;k}_n(-, N)` exists and is isomorphic, as a functor, to Mathlib's absolute
`Tor'_n(-, N)`, derived in the first variable. Catches a degree shift, a wrong projective
class and an uninhabitable `map_eq` law. Catalogue: ht-def-relative-tor-relative-torsion-product. -/
theorem exists_relativeTor_iso_tor (N : ModuleCat.{u} A) (n : ℕ) :
    ∃ L : RelativeTor k N n, Nonempty (L.functor ≅ (Tor' (ModuleCat.{u} A) n).flip.obj N) :=
  ⟨relativeTorOfField k N n, ⟨Iso.refl _⟩⟩

end Field

section Self

variable {k : Type u} [CommRing k]

/-- For the algebra `A = k`, every `k`-module is relatively projective (every `k`-split
epimorphism is split). Catches the class read as the absolute projectives.
Catalogue: ht-def-relative-tor-relative-torsion-product. -/
theorem relativeProjectiveClass_self_P (U : ModuleCat.{u} k) :
    (relativeProjectiveClass k k).P U := by
  rw [ProjectiveClass.mem_P_iff]
  intro X Y p hp g
  have : IsSplitEpi ((restrictScalars.{u} (algebraMap k k)).map p) := hp
  let e := restrictScalarsId'.{u} (algebraMap k k) Algebra.algebraMap_self
  refine ⟨g ≫ e.inv.app Y ≫ section_ ((restrictScalars.{u} (algebraMap k k)).map p) ≫
    e.hom.app X, ?_⟩
  have nat : e.hom.app X ≫ p = (restrictScalars.{u} (algebraMap k k)).map p ≫ e.hom.app Y :=
    (e.hom.naturality p).symm
  simp only [Category.assoc, nat, IsSplitEpi.id_assoc, Iso.inv_hom_id_app, Functor.id_obj,
    Category.comp_id]

/-- For the algebra `A = k`, every `k`-module is relatively flat (a `k`-split sequence stays
split after `⊗_k F`); e.g. `ℤ/2` over `ℤ` relative to `ℤ`, which is not flat. Catches
relative flatness read as flatness. Catalogue: ht-def-relative-tor-relative-torsion-product. -/
theorem isRelativelyFlat_self (F : ModuleCat.{u} k) : IsRelativelyFlat k F := by
  intro S ⟨s⟩
  let e := restrictScalarsId'.{u} (algebraMap k k) Algebra.algebraMap_self
  exact ((s.ofIso (S.mapNatIso e)).map (tensorRight F)).shortExact

/-- For the algebra `A = k` and `n > 0`, a relative Tor functor `Tor^{k;k}_n(-, N)` exists
(the zero functor, each module resolved by itself), so the carrier is inhabited.
Catalogue: ht-def-relative-tor-relative-torsion-product. -/
theorem nonempty_relativeTor_self (N : ModuleCat.{u} k) {n : ℕ} (hn : 0 < n) :
    Nonempty (RelativeTor k N n) :=
  ProjectiveClass.Sanity.nonempty_leftDerivedFunctor_of_forall relativeProjectiveClass_self_P hn

end Self

end ModuleCat.RelativeTorSanity
