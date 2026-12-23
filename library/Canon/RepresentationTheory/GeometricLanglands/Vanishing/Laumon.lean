import Canon.AlgebraicGeometry.Perverse.FourierDeligne
import Canon.RepresentationTheory.GeometricLanglands.Laumon
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.CategoryTheory.Limits.HasLimits
import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
import Mathlib.CategoryTheory.SingleObj

noncomputable section

universe u v u₁ v₁ u₂

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

namespace AlgebraicGeometry.Laumon

variable {X S : Scheme.{u}} (p : X ⟶ S) (T : Over S)

/-- `X°^d(T)`: closed subschemes `D ⊂ X_T` finite étale over `T` with `pr_* O_D` of rank `d`, the
degree-`d` divisors étale over `T`: the complement of the diagonal divisor in `X^(d)`.
See more: gaitsgory-vanishing-conjecture, §1.1, prose.
Catalogue: rt-def-x-d-mod-d-n-smooth-map-s-open-embedding-j. -/
def etaleDivisors (d : ℕ) : Set (family p T).IdealSheafData :=
  {D | IsFinite (D.subschemeι ≫ pullback.snd p T.hom) ∧
    Etale (D.subschemeι ≫ pullback.snd p T.hom) ∧
    IsLocallyFreeWithRank (fun _ ↦ d) ((Scheme.Modules.pushforward
      (D.subschemeι ≫ pullback.snd p T.hom)).obj (SheafOfModules.unit D.subscheme.ringCatSheaf))}

/-- `M ∈ Coh^{rss,d}_0(T)`: `M ∈ Coh^d_0(T)` and `M ≅ i_* N` for a line bundle `N` on some
`i : D ↪ X_T` with `D ∈ X°^d(T)`; on geometric points, `M` is a direct sum of length-one
skyscrapers at distinct points. `Coh^{rss,0}_0 = Coh^0_0`.
See more: fgv-whittaker-patterns, §2.1.
See more: gaitsgory-recent-progress-bourbaki, §2.4.2.
See more: gaitsgory-vanishing-conjecture, §1.1, prose.
Catalogue: rt-con-laumon-s-sheaf. -/
def IsRegularSemisimple (d : ℕ) (M : (family p T).Modules) : Prop :=
  IsTorsionFamily p T (fun _ ↦ d) M ∧ ∃ D ∈ etaleDivisors p T d, ∃ N : D.subscheme.Modules,
    IsLocallyFreeWithRank (fun _ ↦ 1) N ∧
      Nonempty ((Scheme.Modules.pushforward D.subschemeι).obj N ≅ M)

/-- `Mod^d_n(T)` (FGV's `Mod^{-d}_n(T)`): `β : M ↪ M'` with `M`, `M'` rank-`n` bundles and `M'/M`
a torsion family of length `d`; `h^← = M` is `sub`, `h^→ = M'` is `sheaf`.
See more: fgv-whittaker-patterns, Proof of Proposition 1.5.
Catalogue: rt-con-stack-lower-modifications-length-i. -/
structure LowerModification (n d : ℕ) : Type (u + 1)
    extends HeckeLaumon p T (IsLocallyFreeWithRank fun _ ↦ n) d where
  sheaf_rank : IsLocallyFreeWithRank (fun _ ↦ n) sheaf

variable {p T} {n d : ℕ}

/-- `Mod^d_n(T)` is the full subgroupoid of `HL^d_n(T)` where `M'` is a rank-`n` bundle.
See more: fgv-whittaker-patterns, Proof of Proposition 1.5.
Catalogue: rt-con-stack-lower-modifications-length-i. -/
instance LowerModification.instGroupoid : Groupoid (LowerModification p T n d) where
  Hom m m' := m.toHeckeLaumon ⟶ m'.toHeckeLaumon
  id m := 𝟙 m.toHeckeLaumon
  comp φ ψ := CategoryStruct.comp (obj := HeckeLaumon p T _ d) φ ψ
  inv φ := Groupoid.inv (obj := HeckeLaumon p T _ d) φ
  id_comp φ := Category.id_comp (obj := HeckeLaumon p T _ d) φ
  comp_id φ := Category.comp_id (obj := HeckeLaumon p T _ d) φ
  assoc φ ψ χ := Category.assoc (obj := HeckeLaumon p T _ d) φ ψ χ
  inv_comp φ := Groupoid.inv_comp (obj := HeckeLaumon p T _ d) φ
  comp_inv φ := Groupoid.comp_inv (obj := HeckeLaumon p T _ d) φ

/-- `H^{d,+}_n(T)`: the `m` with `supp m` on the main diagonal `X → X^(d)`, `x ↦ sym (x, …, x)`,
for `supp : Mod^d_n → X^(d)` (divisor of zeros of `det M → det M'`), invariant under isomorphisms
of `Mod^d_n(T)` (`hsupp`, `supp` is a morphism of stacks), and `sym : X^d → X^(d)`, invariant
under `Σ_d` (`hsym`), as for `IntMod`.
See more: fgv-whittaker-patterns, Proof of Proposition 1.5.
Catalogue: rt-con-stack-lower-modifications-length-i. -/
def LowerModification.overDiagonal {Sym : Type v} (supp : LowerModification p T n d → Sym)
    (_ : ∀ {m m' : LowerModification p T n d}, (m ⟶ m') → supp m = supp m')
    (sym : (Fin d → (T ⟶ Over.mk p)) → Sym)
    (_ : ∀ (σ : Equiv.Perm (Fin d)) x, sym (x ∘ σ) = sym x) :
    ObjectProperty (LowerModification p T n d) :=
  fun m ↦ ∃ x, supp m = sym fun _ ↦ x

variable (p T n d) in
/-- `Mod°^d_n(T) = s⁻¹(X°^d)(T)`: the lower modifications with `M'/M ∈ Coh^{rss,d}_0(T)`.
See more: gaitsgory-vanishing-conjecture, §1.1, prose.
Catalogue: rt-def-x-d-mod-d-n-smooth-map-s-open-embedding-j. -/
abbrev OpenLowerModification : Type (u + 1) :=
  ObjectProperty.FullSubcategory fun m : LowerModification p T n d ↦
    IsRegularSemisimple p T d (cokernel m.emb)

/-- The open embedding `j : Mod°^d_n ↪ Mod^d_n`, a fully faithful inclusion of groupoids.
See more: gaitsgory-vanishing-conjecture, §1.1, prose.
Catalogue: rt-def-x-d-mod-d-n-smooth-map-s-open-embedding-j. -/
abbrev OpenLowerModification.ι : OpenLowerModification p T n d ⥤ LowerModification p T n d :=
  ObjectProperty.ι _

/-- `s° : Mod°^d_n → X°^d`, the support `D` of `M'/M ≅ i_* N` (determined by `M'/M`: its
annihilator).
See more: gaitsgory-vanishing-conjecture, §1.1, prose.
Catalogue: rt-def-x-d-mod-d-n-smooth-map-s-open-embedding-j. -/
def OpenLowerModification.support (m : OpenLowerModification p T n d) : etaleDivisors p T d :=
  ⟨m.property.2.choose, m.property.2.choose_spec.1⟩

/-- `E^(d) = (sym_! E^⊠d)^{Σ_d}`: the `Σ_d`-invariants (the limit) of `sym_!(E^⊠d)` with its
`Σ_d`-equivariant structure `E : SingleObj Σ_d ⥤ Q`.
See more: fgv-whittaker-patterns, §2.1.
Catalogue: rt-con-laumon-s-sheaf. -/
def symmetricPower {Q : Type u₁} [Category.{v₁} Q] (d : ℕ)
    (E : SingleObj (Equiv.Perm (Fin d)) ⥤ Q) [HasLimit E] : Q :=
  limit E

/-- The Goresky–MacPherson extension `j_{!*} L` along `r = j^*`: `F` with `j^* F ≅ L` and no
nonzero subobject or quotient killed by `j^*` (those supported off the open).
See more: fgv-whittaker-patterns, §2.1.
See more: gaitsgory-vanishing-conjecture, §1.1, prose.
Catalogue: rt-con-laumon-s-sheaf. -/
structure IntermediateExtension {P PU : Type*} [Category P] [Category PU] (r : P ⥤ PU)
    (L : PU) where
  /-- `j_{!*} L`. -/ obj : P
  /-- `j^* j_{!*} L ≅ L`. -/ iso : r.obj obj ≅ L
  isZero_of_mono : ∀ {A : P} (f : A ⟶ obj) [Mono f], IsZero (r.obj A) → IsZero A
  isZero_of_epi : ∀ {B : P} (g : obj ⟶ B) [Epi g], IsZero (r.obj B) → IsZero B

/-- Laumon's sheaf `L^d_E ∈ Perv(Coh^d_0)`: a local system `L` on `Coh^{rss,d}_0` with
`π^* L ≅ E^(d)|_{X°^d}` (`π : X°^d → Coh^{rss,d}_0`), and `L^d_E = j_{!*}(L[dim])`. Inputs:
`restrict = j^*`, `shift : Loc ⥤ Perv(Coh^{rss,d}_0)`, `pull = π^*`, `E = sym_!(E^⊠d)` in
`Perv(X^(d))`, `res` = restriction to `X°^d`.
See more: fgv-whittaker-patterns, §2.1.
See more: gaitsgory-recent-progress-bourbaki, §2.4.2.
See more: gaitsgory-vanishing-conjecture, §1.1, prose.
Catalogue: rt-con-laumon-s-sheaf. -/
structure LaumonSheaf {P PU LU LX Q : Type*} [Category P] [Category PU] [Category LU]
    [Category LX] [Category Q] (restrict : P ⥤ PU) (shift : LU ⥤ PU) (pull : LU ⥤ LX) {d : ℕ}
    (E : SingleObj (Equiv.Perm (Fin d)) ⥤ Q) [HasLimit E] (res : Q ⥤ LX) where
  /-- `L^d_E|_{Coh^{rss,d}_0}`, a local system. -/ loc : LU
  /-- `π^* L ≅ E^(d)|_{X°^d}`. -/ descent : pull.obj loc ≅ res.obj (symmetricPower d E)
  /-- `L^d_E = j_{!*}(L[dim])`. -/ ext : IntermediateExtension restrict (shift.obj loc)

/-- `K^d_E = (h^← × h^→)_! s^* L ∈ D(Bun_n × Bun_n)`, for `L = L^d_E ∈ D(Coh^d_0)`,
`h^←, h^→ : Mod^d_n → Bun_n` and `s : Mod^d_n → Coh^d_0`, in a pull/!-push formalism
`F : ShriekSheafFormalism C` on a cartesian monoidal category `C` of stacks.
See more: gaitsgory-vanishing-conjecture, §1.4, prose.
Catalogue: rt-con-kernel-object-k-d-e-bun-n-bun-n. -/
def heckeKernel {C : Type u₁} [Category.{v₁} C] [CartesianMonoidalCategory C]
    (F : ShriekSheafFormalism.{u₂} C) {Mod Coh Bun : C} (hl hr : Mod ⟶ Bun) (s : Mod ⟶ Coh)
    (L : F.D Coh) : F.D (Bun ⊗ Bun) :=
  (F.pushShriek (lift hl hr)).obj ((F.pull s).obj L)

end AlgebraicGeometry.Laumon
