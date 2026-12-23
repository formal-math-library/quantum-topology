/-
Coherent sheaves of algebras and their Azumaya loci.
-/
import Mathlib.Algebra.Azumaya.Defs
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# Coherent and Azumaya sheaves of algebras on a scheme

A sheaf of rings `A` on a scheme `X` with a central map `ι` from the structure sheaf is a sheaf
of `O_X`-algebras.

## Main definitions

* `ShortProofs.AlgebraSheaf.IsCoherent A ι`: it is quasi-coherent and a coherent module over
  every affine open.
* `ShortProofs.AlgebraSheaf.IsAzumayaOn A ι V`: it is quasi-coherent and Azumaya over every affine
  open inside `V`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite

namespace ShortProofs.AlgebraSheaf

variable {X : Scheme.{u}}

/-- The image of `ι` is central in the sections over every open. -/
def IsCentral (A : TopCat.Sheaf RingCat.{u} X) (ι : X.ringCatSheaf ⟶ A) : Prop :=
  ∀ (U : X.Opens) (c : X.ringCatSheaf.presheaf.obj (op U)) (a : A.presheaf.obj (op U)),
    ι.hom.app (op U) c * a = a * ι.hom.app (op U) c

/-- The sections over `U`, as an algebra over `Γ(U, O_X)` by a central `ι`. -/
abbrev sectionsAlgebra (A : TopCat.Sheaf RingCat.{u} X) (ι : X.ringCatSheaf ⟶ A)
    (hc : IsCentral A ι) (U : X.Opens) : Algebra Γ(X, U) (A.presheaf.obj (op U)) :=
  RingHom.toAlgebra' (ι.hom.app (op U)).hom (hc U)

/-- The restriction of `A` from an open `U` to the basic open `D(g)` inverts the image of `g` and
nothing else: it is the localisation at the powers of that central element. -/
def InvertsOn (A : TopCat.Sheaf RingCat.{u} X) (ι : X.ringCatSheaf ⟶ A) (U : X.Opens)
    (g : Γ(X, U)) : Prop :=
  let c : A.presheaf.obj (op U) := ι.hom.app (op U) g
  let res : A.presheaf.obj (op U) →+* A.presheaf.obj (op (X.basicOpen g)) :=
    (A.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom
  IsUnit (res c) ∧ (∀ y, ∃ (a : A.presheaf.obj (op U)) (n : ℕ), res a = res (c ^ n) * y) ∧
    ∀ a, res a = 0 → ∃ n : ℕ, c ^ n * a = 0

/-- A sheaf of rings `A` with a map `ι` from `O_X` is a **coherent sheaf of `O_X`-algebras** if `ι`
is central and `A` is a coherent `O_X`-module: `A` is of finite type, and over every open `U` each
map `O_U^n ⟶ A|_U` has a kernel of finite type.  The definition says this over the affine opens, and
`ShortProofs.AlgebraSheaf.isCoherent_iff_toModules` proves that the two agree.

In detail, `A` is quasi-coherent — its restriction from an affine open `U` to a basic open `D(g)`
inverts `g` and nothing else, which by `ShortProofs.AlgebraSheaf.isQuasicoherent_toModules_iff`
means that `A` is locally a cokernel of a map between free modules — and over every affine open `U`
the module `A(U)` is coherent: it is finite over `Γ(U, O_X)` and every map into it from a finite
free module has finitely generated kernel.

See more: standard notion (Stacks Project, Tag 01BV; Achinger, Fundamental groups in algebraic geometry)
Convention: the kernel clause, which the definition of coherence has on every scheme, is asked over affine opens, where kernels of maps of quasi-coherent sheaves are computed; on a locally Noetherian scheme it follows from finiteness. -/
def IsCoherent (A : TopCat.Sheaf RingCat.{u} X) (ι : X.ringCatSheaf ⟶ A) : Prop :=
  ∃ hc : IsCentral A ι, (∀ (U : X.affineOpens) (g : Γ(X, U)), InvertsOn A ι U g) ∧
    ∀ U : X.affineOpens,
      letI := sectionsAlgebra A ι hc U
      Module.Finite Γ(X, U) (A.presheaf.obj (op (U : X.Opens))) ∧
        ∀ (n : ℕ) (φ : (Fin n → Γ(X, U)) →ₗ[Γ(X, U)] A.presheaf.obj (op (U : X.Opens))),
          (LinearMap.ker φ).FG

/-- A sheaf of `O_X`-algebras, by a central `ι`, is an **Azumaya algebra on the open `V`** if it
is quasi-coherent and for every affine open `U` inside `V` the sections `A(U)` are an Azumaya
algebra over `Γ(U, O_X)`: finitely generated projective and faithful, so locally free of finite
positive rank, with `A(U) ⊗ A(U)ᵒᵖ → End(A(U))` bijective.  For quasi-coherent `A` this says that
étale-locally on `V` it is the algebra of endomorphisms of a vector bundle of positive rank
(`ShortProofs.AlgebraSheaf.isAzumayaOn_iff_etale`), and for coherent `A` on a reduced scheme locally
of finite type over an algebraically closed field that its fibres at the closed points of `V` are
matrix algebras of positive size (`ShortProofs.AlgebraSheaf.isAzumayaOn_iff_fibre`).

See more: standard notion (Milne, Étale Cohomology, IV.2)
See more: ganev-jordan-safronov p.6
Convention: stated for algebras quasi-coherent on all of `X`, of which the restriction to `V` is taken; the affine opens inside `V` cover it. -/
def IsAzumayaOn (A : TopCat.Sheaf RingCat.{u} X) (ι : X.ringCatSheaf ⟶ A) (V : X.Opens) : Prop :=
  ∃ hc : IsCentral A ι, (∀ (U : X.affineOpens) (g : Γ(X, U)), InvertsOn A ι U g) ∧
    ∀ U : X.affineOpens, (U : X.Opens) ≤ V →
      letI := sectionsAlgebra A ι hc U
      IsAzumaya Γ(X, U) (A.presheaf.obj (op (U : X.Opens)))

end ShortProofs.AlgebraSheaf

end
