import Canon.RingTheory.Coalgebra.Comodule
import Canon.CategoryTheory.Linear.LocallyPresentable
import Mathlib.Algebra.Module.Submodule.EqLocus
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.LinearAlgebra.Quotient.Defs

open Coalgebra TensorProduct

section Comodule

variable {R C N M V : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [AddCommMonoid N] [Module R N] [AddCommMonoid M] [Module R M] [AddCommMonoid V] [Module R V]

/-- The cotensor product `N □_C M` of a right `C`-comodule `N` (coaction `ρ`) and a left
`C`-comodule `M` (coaction `λ`): the submodule of `N ⊗ M` on which `(ρ ⊗ id)` and `(id ⊗ λ)`
agree in `N ⊗ (C ⊗ M)`.
See more: costantino-le-stated-skein, §4.4, unnumbered.
See more: freed-quinn-finite-gauge-group, §A, p. 36, prose.
Original citation: May, Ponto (2012), More Concise Algebraic Topology: Localization, Completion, and Model Categories, §20.4.
See more: May, Bialgebras and Hopf algebras (HopfAll notes), Ch. 1, Definition 4.3; Costantino–Lê,
Stated skein algebras of surfaces, arXiv:1907.11400, 4.4; Rognes, Spectral Sequences.
Catalogue: qt-def-cotensor-product-of-comodules. -/
def RightComodule.cotensor (P : RightComodule R C N) (Q : LeftComodule R C M) :
    Submodule R (N ⊗[R] M) :=
  LinearMap.eqLocus (TensorProduct.assoc R N C M ∘ₗ P.coact.rTensor M) (Q.coact.lTensor N)

/-- The zeroth Hochschild cohomology `HH⁰(V) = {x ∈ V | ρ(x) = fl(λ(x))}` of an `R`-module `V`
with a right `C`-coaction `ρ : V → V ⊗ C` and a left `C`-coaction `λ : V → C ⊗ V`, where
`fl : C ⊗ V → V ⊗ C` is the flip. No compatibility between `ρ` and `λ` is assumed.
See more: costantino-le-stated-skein, §4.4, unnumbered.
See more: freed-quinn-finite-gauge-group, p. 19, prose, unnumbered.
See more: freed-quinn-finite-gauge-group, §A, p. 36, prose.
Catalogue: qt-def-0th-hochschild-cohomology-hh-0-v-of-a-bi-comodule. -/
def RightComodule.hochschildCohomologyZero (P : RightComodule R C V) (Q : LeftComodule R C V) :
    Submodule R V :=
  LinearMap.eqLocus P.coact (TensorProduct.comm R C V ∘ₗ Q.coact)

end Comodule

section Bimodule

variable (R A V : Type*) [CommRing R] [Ring A] [Algebra R A] [AddCommGroup V] [Module R V]
  [Module A V] [Module Aᵐᵒᵖ V] [SMulCommClass A Aᵐᵒᵖ V]

/-- The `R`-span of the commutators `a • v - v • a` (`v • a` written `op a • v`, Mathlib's
encoding of a right action) of an `A`-bimodule `V`.
See more: costantino-le-stated-skein, §4.5, unnumbered (recalled before Theorem 4.10).
Catalogue: qt-def-hochschild-homology-in-degree-0-module-of-coinvariants. -/
def Bimodule.commutatorSubmodule : Submodule R V :=
  Submodule.span R {x | ∃ (a : A) (v : V), a • v - MulOpposite.op a • v = x}

/-- The zeroth Hochschild homology (module of coinvariants) `HH₀(V) = V / span⟨a v - v a⟩` of an
`A`-bimodule `V`, `A` an `R`-algebra.
See more: costantino-le-stated-skein, §4.5, unnumbered (recalled before Theorem 4.10).
Catalogue: qt-def-hochschild-homology-in-degree-0-module-of-coinvariants. -/
abbrev Bimodule.hochschildHomologyZero : Type _ :=
  V ⧸ Bimodule.commutatorSubmodule R A V

end Bimodule

section Cocenter

variable (R A : Type*) [CommRing R] [Ring A] [Algebra R A]

/-- The commutator subspace `[A, A]`: the `R`-span of all `a b - b a`, `a, b ∈ A`.
See more: bzbj-integrating-quantum-groups, §1.3.1, unnumbered.
Catalogue: qt-def-cocenter-zeroth-hochschild-homology. -/
def Algebra.commutatorSpan : Submodule R A :=
  Submodule.span R {x | ∃ a b : A, a * b - b * a = x}

/-- The cocentre `A/[A, A]` of an associative `R`-algebra `A`.
See more: bzbj-integrating-quantum-groups, §1.3.1, unnumbered.
Catalogue: qt-def-cocenter-zeroth-hochschild-homology. -/
abbrev Algebra.cocenter : Type _ :=
  A ⧸ Algebra.commutatorSpan R A

/-- The trace map `A → A/[A, A]`, the quotient map onto the cocentre.
See more: bzbj-integrating-quantum-groups, §1.3.1, unnumbered.
Catalogue: qt-def-cocenter-zeroth-hochschild-homology. -/
def Algebra.cocenterTrace : A →ₗ[R] Algebra.cocenter R A :=
  (Algebra.commutatorSpan R A).mkQ

end Cocenter

universe w v u v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory

open MonoidalCategory

section TraceStructure

variable {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B] {T : Type u₂} [Category.{v₂} T]

/-- A trace structure on a functor `F : B ⥤ T` out of a monoidal category: natural isomorphisms
`F(X ⊗ Y) ≅ F(Y ⊗ X)` such that carrying `Y ⊗ Z` past `X` is carrying `Z` and then `Y`. In the
source's terms `F` is a balanced functor on the regular bimodule category `B`; such functors are
those out of the relative tensor product `B ⊗_{B ⊠ B^{mop}} B`. It follows that `cyc(X, 𝟙)` is the
identity, up to the unitors. Nothing is asked of `cyc(𝟙, X)`, which carries `X` once round the
circle and is in general another automorphism of `F(X)`. Ponto–Shulman's shadows are the trace
structures for which this automorphism is the identity too.
See more: bzbj-quantum-character-varieties, §3, p. 18 (before Definition 3.7).
Catalogue: qt-def-categorical-trace-monoidal-hochschild-homology. -/
structure Functor.TraceStructure (F : B ⥤ T) where
  /-- The cyclicity isomorphism `F(X ⊗ Y) ≅ F(Y ⊗ X)`. -/
  cyc (X Y : B) : F.obj (X ⊗ Y) ≅ F.obj (Y ⊗ X)
  cyc_naturality_left {X X' : B} (f : X ⟶ X') (Y : B) :
    F.map (f ▷ Y) ≫ (cyc X' Y).hom = (cyc X Y).hom ≫ F.map (Y ◁ f)
  cyc_naturality_right (X : B) {Y Y' : B} (g : Y ⟶ Y') :
    F.map (X ◁ g) ≫ (cyc X Y').hom = (cyc X Y).hom ≫ F.map (g ▷ X)
  cyc_assoc (X Y Z : B) :
    (cyc (X ⊗ Y) Z).hom ≫ F.map (α_ Z X Y).inv ≫ (cyc (Z ⊗ X) Y).hom =
      F.map (α_ X Y Z).hom ≫ (cyc X (Y ⊗ Z)).hom ≫ F.map (α_ Y Z X).hom

variable {F G : B ⥤ T}

/-- A natural transformation `η : F ⟶ G` of functors with trace structures is a morphism of
trace functors when it commutes with the cyclicity isomorphisms.
See more: bzbj-quantum-character-varieties, §1.1, unnumbered, p. 4 (also used §1.4, pp. 7-8).
Catalogue: qt-def-categorical-trace-monoidal-hochschild-homology. -/
def Functor.TraceStructure.IsHom (s : F.TraceStructure) (t : G.TraceStructure) (η : F ⟶ G) :
    Prop :=
  ∀ X Y : B, η.app (X ⊗ Y) ≫ (t.cyc X Y).hom = (s.cyc X Y).hom ≫ η.app (Y ⊗ X)

/-- The trace structure on `F ⋙ H` obtained by applying `H` to that of `F`.
See more: bzbj-quantum-character-varieties, §1.1, unnumbered, p. 4 (also used §1.4, pp. 7-8).
Catalogue: qt-def-categorical-trace-monoidal-hochschild-homology. -/
def Functor.TraceStructure.map (s : F.TraceStructure) {E : Type u₃} [Category.{v₃} E]
    (H : T ⥤ E) : (F ⋙ H).TraceStructure where
  cyc X Y := H.mapIso (s.cyc X Y)
  cyc_naturality_left f Y := by
    simp only [Functor.comp_map, Functor.mapIso_hom, ← H.map_comp, s.cyc_naturality_left]
  cyc_naturality_right X _ _ g := by
    simp only [Functor.comp_map, Functor.mapIso_hom, ← H.map_comp, s.cyc_naturality_right]
  cyc_assoc X Y Z := by
    simp only [Functor.comp_map, Functor.mapIso_hom, ← H.map_comp, s.cyc_assoc]

end TraceStructure

namespace Pr

variable {k : Type w} [CommRing k]

/-- The categorical trace (monoidal Hochschild homology) `Tr(B) = B ⊗_{B ⊠ B^{mop}} B` of a
monoidal object `B` of `Pr k`, by its universal property. `B` is a monoidal object of `Pr k`: a
monoidal structure on its carrier whose tensor product is `k`-linear and cocontinuous in each
variable (`Pr.IsBilinearCocontinuous`, required by the first field). A categorical trace is an
object `pt` of `Pr k` with a 1-morphism `tr : B ⟶ pt` carrying a trace structure, such that for
every `E` restriction along `tr` is an equivalence from the category of 1-morphisms `pt ⟶ E`
(all 2-morphisms) onto that of 1-morphisms `B ⟶ E` with trace structure and trace-compatible
transformations. The source states this universal property for the finitely cocomplete linear
categories and right exact functors, and for the trace of any bimodule category; here the bimodule
category is `B` itself.
See more: bzbj-quantum-character-varieties, Definition 3.7, p. 18 (also p. 4 and pp. 7-8).
Catalogue: qt-def-categorical-trace-monoidal-hochschild-homology. -/
structure CategoricalTrace (B : Pr.{w, v, u} k) [MonoidalCategory B] where
  /-- The tensor product of `B` is `k`-linear and cocontinuous in each variable. -/
  isBilinearCocontinuous_curriedTensor : IsBilinearCocontinuous k (curriedTensor B)
  /-- The trace category `Tr(B)`. -/
  pt : Pr.{w, v, u} k
  /-- The universal trace functor `B → Tr(B)`. -/
  tr : B ⟶ pt
  /-- Its cyclicity isomorphisms `tr(X ⊗ Y) ≅ tr(Y ⊗ X)`. -/
  trace : tr.functor.TraceStructure
  exists_factor (E : Pr.{w, v, u} k) (G : B ⟶ E) (s : G.functor.TraceStructure) :
    ∃ (Φ : pt ⟶ E) (e : tr.functor ⋙ Φ.functor ≅ G.functor), (trace.map Φ.functor).IsHom s e.hom
  existsUnique_lift (E : Pr.{w, v, u} k) (Φ Ψ : pt ⟶ E)
    (η : tr.functor ⋙ Φ.functor ⟶ tr.functor ⋙ Ψ.functor)
    (_ : (trace.map Φ.functor).IsHom (trace.map Ψ.functor) η) :
    ∃! θ : Φ.functor ⟶ Ψ.functor, Functor.whiskerLeft tr.functor θ = η

end Pr

end CategoryTheory
