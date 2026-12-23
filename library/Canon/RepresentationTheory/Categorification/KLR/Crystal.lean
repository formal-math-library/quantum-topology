import Canon.RingTheory.NilHecke.Idempotent
import Canon.RepresentationTheory.Categorification.KLR.Algebra
import Canon.RepresentationTheory.Categorification.KLR.Module
import Canon.RepresentationTheory.Categorification.KLR.Grothendieck
import Canon.RepresentationTheory.Categorification.KLR.NilHecke
import Canon.RepresentationTheory.FiniteGroup.ModuleSeries
import Mathlib.CategoryTheory.Linear.Yoneda
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Order.PiLex
import Mathlib.RingTheory.Jacobson.Radical

noncomputable section

open CategoryTheory CategoryTheory.Limits QuiverHecke Equiv TensorProduct
open scoped ZeroObject

universe v

namespace NilHeckeAlgebra

variable {R : Type*} [CommSemiring R] {n : ℕ} {S : Type*} [Semiring S] [Algebra R S]

/-- `e_{i,n+1} = φ⁻¹(e_{n+1})`, the idempotent of `S = R((n+1)i)` matching `e_{n+1}` under `φ`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, p. 12.
Catalogue: qt-def-the-indecomposable-projective-pi-m-over-r-mi-and-its-idempot. -/
def idempotentOf (φ : S ≃ₐ[R] NilHeckeAlgebra R n) : S := φ.symm (idempotent R n)

/-- `P_{i,n+1} = S φ⁻¹(ψ(e_{n+1}))`: the left ideal `P_{n+1} = NH_{n+1} ψ(e_{n+1})` moved along `φ`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, p. 12.
Catalogue: qt-def-the-indecomposable-projective-pi-m-over-r-mi-and-its-idempot. -/
def leftProjectiveOf (φ : S ≃ₐ[R] NilHeckeAlgebra R n) : Submodule S S :=
  Submodule.span S {φ.symm (reflectedIdempotent R n)}

/-- The part of degree `d` of `P_{i,n+1}`: the image under `φ⁻¹` of the degree-`d` part of
`P_{n+1}` (the grading of `NH_{n+1} ψ(e_{n+1})` shifted down by `(n+1)n/2`).
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, p. 12.
Catalogue: qt-def-the-indecomposable-projective-pi-m-over-r-mi-and-its-idempot. -/
def leftProjectiveOfGradedPart (φ : S ≃ₐ[R] NilHeckeAlgebra R n) (d : ℤ) : Submodule R S :=
  (leftProjectiveGradedPart R n d).map φ.symm.toLinearMap

/-- `e_{s i,n+1} = s^{(n+1)n/2} y₀ⁿ ⋯ y_{n-1} ψ_{w₀}` from the dots `y` and crossings `ψ` of
`n + 1` strands of orientation `s` in a ring `A` of 2-morphisms (`e_{+i,m}`, and KL III's sign for
`e_{-i,m}`).
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups III*, §3.5.
Catalogue: qt-con-idempotents-e-i-m-and-e-i-m. -/
def orientedIdempotent {A : Type*} [Ring A] (s : ℤˣ) (y : Fin (n + 1) → A) (ψ : Fin n → A) : A :=
  ((s : ℤ) ^ ((n + 1) * n / 2)) • ((List.ofFn fun a : Fin (n + 1) => y a ^ (n - (a : ℕ))).prod *
    ((Perm.reducedWord n (Perm.longestElement n)).map ψ).prod)

end NilHeckeAlgebra

/-- The cosocle (head) `hd(M) = M / rad M`, `rad M` the intersection of the maximal submodules: the
largest semisimple quotient when `M` has finite length (the source's modules).
See more: Webster, *Knot invariants and higher representation theory*, §5.2, unnumbered.
Catalogue: qt-def-cosocle-of-a-module. -/
abbrev Module.cosocle (R M : Type*) [Ring R] [AddCommGroup M] [Module R M] : Type _ :=
  M ⧸ Module.jacobson R M

/-- The Kashiwara operator `L ↦ hd(F L)` of a functor `F` (`f̃_i` for `F_i`, `ẽ_i` for `E_i`).
`hd = M / rad M` is the largest semisimple quotient when `F L` has finite length (not in general:
`hd(ℤ) = ℤ`). The print's `F_i`, `E_i` act on graded right `T^λ`-modules; here `F` is any functor
into ungraded left modules (the dictionary through `Aᵐᵒᵖ` is not claimed), and `L` simple is the
user's hypothesis.
See more: Webster, *Knot invariants and higher representation theory*, Proposition 5.12.
Catalogue: qt-def-kashiwara-crystal-operators-2. -/
def ModuleCat.kashiwaraOperator {C : Type*} [Category C] {A : Type*} [Ring A]
    (F : C ⥤ ModuleCat.{v} A) (L : C) : ModuleCat.{v} A :=
  ModuleCat.of A (Module.cosocle A (F.obj L))

namespace KLR

variable {I B : Type*} {n : ℕ}

/-- `M_r`: `M_0 = b`, `M_{r+1} = ẽ_{i(r)}^{y_r} M_r`, `y_r = ε_{i(r)}(M_r)`,
`i(r) = o(r mod (n+1))`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, p. 43.
Catalogue: qt-con-lexicographic-labeling-of-simple-modules-by-divided-power-se. -/
def crystalStep (ε : I → B → ℕ) (e : I → B → B) (o : Fin (n + 1) ≃ I) (b : B) : ℕ → B
  | 0 => b
  | r + 1 => (e (o ⟨r % (n + 1), r.mod_lt n.succ_pos⟩))^[ε (o ⟨r % (n + 1), r.mod_lt n.succ_pos⟩)
      (crystalStep ε e o b r)] (crystalStep ε e o b r)

/-- `Y_b = y₀ y₁ ⋯`, `y_r = ε_{i(r)}(M_r)`; labels are ordered by `toLex Y_b` (lexicographically).
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, p. 43.
Catalogue: qt-con-lexicographic-labeling-of-simple-modules-by-divided-power-se. -/
def crystalLabelSeq (ε : I → B → ℕ) (e : I → B → B) (o : Fin (n + 1) ≃ I) (b : B) :
    Lex (ℕ → ℕ) :=
  toLex fun r => ε (o ⟨r % (n + 1), r.mod_lt n.succ_pos⟩) (crystalStep ε e o b r)

/-- `Y_b^r = ⋯ i(1)^{(y₁)} i(0)^{(y₀)}`, the nonzero `y_r` with `r < N` in reverse order.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, p. 43.
Catalogue: qt-con-lexicographic-labeling-of-simple-modules-by-divided-power-se. -/
def crystalLabelWord (ε : I → B → ℕ) (e : I → B → B) (o : Fin (n + 1) ≃ I) (b : B) (N : ℕ) :
    List (I × ℕ) :=
  ((List.range N).filterMap fun r =>
    if ofLex (crystalLabelSeq ε e o b) r = 0 then none
    else some (o ⟨r % (n + 1), r.mod_lt n.succ_pos⟩, ofLex (crystalLabelSeq ε e o b) r)).reverse

end KLR

namespace SimpleGraph

variable {I : Type*} (G : SimpleGraph I) (k : Type*) [CommRing k]

/-- `e_i : R(μ)-mod → R(μ - i)-mod`: `Δ_i = Res_{μ-i,i}`, then restriction along `x ↦ x ⊗ 1`;
the zero functor when `i ∉ μ`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, p. 41.
Catalogue: qt-def-restriction-functor-e-i-and-the-invariant-epsilon-i. -/
def klrRestrictE (ι : ∀ ν ν' μ h, G.KlrParabolicInclusion k ν ν' μ h) (i : I) (μ : I →₀ ℕ) :
    ModuleCat.{v} (G.KlrHull k μ.degree) ⥤
      ModuleCat.{v} (G.KlrHull k (μ - Finsupp.single i 1).degree) :=
  if h : Finsupp.single i 1 ≤ μ then (ι _ _ μ (tsub_add_cancel_of_le h)).res ⋙
    ModuleCat.restrictScalars (Algebra.TensorProduct.includeLeft : G.KlrHull k _ →ₐ[k]
      G.KlrHull k _ ⊗[k] G.KlrHull k (Finsupp.single i 1).degree).toRingHom
  else (Functor.const _).obj 0

/-- `e_i^n M`, an `R((· - i)^[n] μ)`-module.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, p. 41.
Catalogue: qt-def-restriction-functor-e-i-and-the-invariant-epsilon-i. -/
def klrRestrictEPow (ι : ∀ ν ν' μ h, G.KlrParabolicInclusion k ν ν' μ h) (i : I) :
    (n : ℕ) → (μ : I →₀ ℕ) → ModuleCat.{v} (G.KlrHull k μ.degree) →
      ModuleCat.{v} (G.KlrHull k ((· - Finsupp.single i 1)^[n] μ).degree)
  | 0, _, M => M
  | n + 1, μ, M => klrRestrictEPow ι i n _ ((G.klrRestrictE k ι i μ).obj M)

/-- `ε_i(M)`: the largest `n` with `e_i^n M ≠ 0` (`0` if `M = 0`). The weight `μ` is tied to `M`
only through `μ.degree`: the printed value needs the unit of `μ` acting as `1` on `M`.
On p. 41 the formula is introduced with ⸢Then⸣: it is a consequence of an earlier definition of
ε_i, which lies before p. 40, and not that definition itself.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, p. 41.
Catalogue: qt-def-restriction-functor-e-i-and-the-invariant-epsilon-i. -/
def klrEpsilon (ι : ∀ ν ν' μ h, G.KlrParabolicInclusion k ν ν' μ h) (i : I) {μ : I →₀ ℕ}
    (M : ModuleCat.{v} (G.KlrHull k μ.degree)) : ℕ :=
  sSup {n | ¬IsZero (G.klrRestrictEPow k ι i n μ M)}

open scoped Classical in
/-- The character of `L(i)`, the simple `R(i)`-module `k`: `1_{(i)} ↦ 1`, other `1_j` and the dot
`↦ 0` (one strand, no crossings).
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, (3.3).
Catalogue: qt-def-kashiwara-crystal-operators. -/
def klrSimpleCharacter (i : I) : G.KlrHull k (Finsupp.single i 1).degree →ₐ[k] k :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k (fun
    | .idem j => if j = fun _ => i then 1 else 0
    | .dot _ _ => 0
    | .cross _ _ => 0), by
    rintro _ _ (h | ⟨⟨⟩, -⟩)
    have h1 := Finsupp.degree_single i 1
    cases h with
    | idem ν ν' =>
      simp only [map_mul, FreeAlgebra.lift_ι_apply, mul_ite, mul_one, mul_zero]
      split_ifs <;> simp_all only [Finsupp.degree_single, FreeAlgebra.lift_ι_apply, ↓reduceIte,
        not_true_eq_false, not_false_eq_true, map_zero]
    | dot a ν =>
      simp only [FreeAlgebra.lift_ι_apply, map_mul, mul_zero, mul_ite, mul_one, ite_self]
    | cross c ν =>
      simp only [FreeAlgebra.lift_ι_apply, map_mul, mul_zero, mul_ite, mul_one, ite_self]
    | dot_comm a b ν => simp only [map_mul, FreeAlgebra.lift_ι_apply, mul_zero]
    | quad c ν => have := c.isLt; omega
    | far c _ ν _ => have := c.isLt; omega
    | braid c _ ν _ => have := c.isLt; omega
    | mixed c a ν => have := c.isLt; omega⟩

/-- `M ⊠ L(i)`: `M` with `R(μ) ⊗ R(i)` acting by `(x ⊗ y) m = χ_{L(i)}(y) x m`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, (3.3).
Catalogue: qt-def-kashiwara-crystal-operators. -/
def klrBoxSimple (i : I) (μ : I →₀ ℕ) : ModuleCat.{v} (G.KlrHull k μ.degree) ⥤
    ModuleCat.{v} (G.KlrHull k μ.degree ⊗[k] G.KlrHull k (Finsupp.single i 1).degree) :=
  ModuleCat.restrictScalars (Algebra.TensorProduct.lift (AlgHom.id k _)
    ((Algebra.ofId k _).comp (G.klrSimpleCharacter k i))
    fun x _ => Algebra.commute_algebraMap_right _ x).toRingHom

/-- KL's `f̃_i M = hd(ind_{μ,i}^{μ+i}(M ⊠ L(i)))`.
Lauda–Vazirani define f̃_i over R(ν) for any symmetrizable Cartan datum; this declaration is
narrower, covering only the simply-laced algebras of Khovanov–Lauda I attached to a simple graph.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, (3.3).
Catalogue: qt-def-kashiwara-crystal-operators. -/
def klrCrystalF (ι : ∀ ν ν' μ h, G.KlrParabolicInclusion k ν ν' μ h) (i : I) {μ : I →₀ ℕ}
    (M : ModuleCat.{v} (G.KlrHull k μ.degree)) :=
  ModuleCat.kashiwaraOperator (G.klrBoxSimple k i μ ⋙ (ι μ (Finsupp.single i 1) _ rfl).ind) M

/-- KL's `ẽ_i M = soc(e_i M)` (`Module.socle`), the sum of the simple submodules of `e_i M`.
Modules are ungraded.
Lauda–Vazirani define ẽ_i over R(ν) for any symmetrizable Cartan datum; this declaration and
klrRestrictE are narrower, covering only the simply-laced algebras of Khovanov–Lauda I attached to
a simple graph.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, (3.3).
Catalogue: qt-def-kashiwara-crystal-operators. -/
def klrCrystalE (ι : ∀ ν ν' μ h, G.KlrParabolicInclusion k ν ν' μ h) (i : I) {μ : I →₀ ℕ}
    (M : ModuleCat.{v} (G.KlrHull k μ.degree)) :
    ModuleCat.{v} (G.KlrHull k (μ - Finsupp.single i 1).degree) :=
  ModuleCat.of _ (Module.socle (G.KlrHull k (μ - Finsupp.single i 1).degree)
    ((G.klrRestrictE k ι i μ).obj M))

/-- KL's involution `σ` on the hull: a `k`-algebra automorphism acting on generators as
`KLR.sigma` (`k`-linear, so at most one: a ring automorphism may also move scalars). It lives on
the `m`-strand hull (all `ν` with `|ν| = m`) and preserves each block `R(ν)`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.1.
Catalogue: qt-con-self-equivalence-of-r-mod-induced-by-the-involution-sigma. -/
def IsKlrSigma (m : ℕ) (σ : G.KlrHull k m ≃ₐ[k] G.KlrHull k m) : Prop :=
  ∀ g, σ (Hull.gen _ m ∅ g) = FreeAlgebra.lift ℤ (Hull.gen (G.klrQ.map
    (MvPolynomial.map (Int.castRingHom k))) m ∅) (KLR.sigma I m (FreeAlgebra.ι ℤ g))

/-- The self-equivalence `M ↦ ^σM` (restriction along `σ`) of `R(ν)`-modules. Ungraded, over the
`m`-strand hull (all `ν` with `|ν| = m` at once; the hull's `1` is not `Σ_ν e(ν)`).
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, p. 44.
Catalogue: qt-con-self-equivalence-of-r-mod-induced-by-the-involution-sigma. -/
def klrSigmaEquivalence {m : ℕ}
    (σ : {σ : G.KlrHull k m ≃ₐ[k] G.KlrHull k m // G.IsKlrSigma k m σ}) :
    ModuleCat.{v} (G.KlrHull k m) ≌ ModuleCat.{v} (G.KlrHull k m) :=
  ModuleCat.restrictScalarsEquivalenceOfRingEquiv σ.1.toRingEquiv

/-- `R^Λ` on `m` strands: the hull modulo `y₁^{Λ(i₁)} e(i)` (cyclotomic relation on the left
strand). The library's `R^λ` (`KLR.Cyclotomic`, Webster Def. 3.3) is a linear category (a quotient
of diagrams between words), not a ring; `ν_j`, `E_j`, `F_j` and `V^Λ_{1/D}` are about modules over
a ring, so `R^Λ_m` is presented here on the KLR hull, with the same relations.
See more: Webster, *Knot invariants and higher representation theory*, Definition 3.15.
Catalogue: qt-def-induction-and-restriction-functors-for-cyclotomic-quiver-hec. -/
abbrev klrCyclotomicHull (Λ : I → ℕ) (m : ℕ) : Type _ :=
  Hull (G.klrQ.map (MvPolynomial.map (Int.castRingHom k))) m {x | ∃ (a : Fin m) (ν : Fin m → I),
    a.1 = 0 ∧ x = FreeAlgebra.ι k (.dot a ν) ^ Λ (ν a) * FreeAlgebra.ι k (.idem ν)}

/-- `ν_j : R^Λ_m → R^Λ_{m+1}`, a strand labelled `j` added on the right, with
`ν_j(1) = Σ_ν e(ν j)` (the hull's `1` is not `Σ_ν e(ν)`, so this unit law is a field).
See more: Webster, *Knot invariants and higher representation theory*, Definition 3.15.
Catalogue: qt-def-induction-and-restriction-functors-for-cyclotomic-quiver-hec. -/
structure KlrCyclotomicStrand [Fintype I] (Λ : I → ℕ) (m : ℕ) (j : I) where
  /-- The map. -/ toHom : G.klrCyclotomicHull k Λ m →ₙ+* G.klrCyclotomicHull k Λ (m + 1)
  map_smul (c : k) (x) : toHom (c • x) = c • toHom x
  map_one : toHom 1 = ∑ ν : Fin m → I,
    (Hull.gen _ _ _ (.idem (Fin.snoc ν j : Fin (m + 1) → I)) : G.klrCyclotomicHull k Λ (m + 1))
  map_gen (g : Gen I m) : toHom (Hull.gen _ _ _ g) = Hull.gen _ _ _ (g.sideLeft rfl fun _ => j)

variable {G k} in
/-- `F_j = R^Λ_{m+1} ⊗_{R^Λ_m} -`, extension of scalars along `ν_j` (induction). Webster's `F_j`
tensors on the right, on right modules; here left modules (the dictionary through the flip
anti-involution is not claimed). Ungraded, indexed by the strand count `m`, not by weight.
See more: Webster, *Knot invariants and higher representation theory*, Definition 3.15.
Catalogue: qt-def-induction-and-restriction-functors-for-cyclotomic-quiver-hec. -/
def KlrCyclotomicStrand.inductionF [Fintype I] {Λ : I → ℕ} {m : ℕ} {j : I}
    (ν : G.KlrCyclotomicStrand k Λ m j) := ModuleCat.nonUnitalInduce.{_, v} ν.toHom

variable {G k} in
/-- `E_j`, restriction of scalars along `ν_j` (ungraded: Webster's shift is not recorded). Left
modules, from height `m + 1` to height `m`, all weights at once.
See more: Webster, *Knot invariants and higher representation theory*, Definition 3.15.
Catalogue: qt-def-induction-and-restriction-functors-for-cyclotomic-quiver-hec. -/
def KlrCyclotomicStrand.restrictionE [Fintype I] {Λ : I → ℕ} {m : ℕ} {j : I}
    (ν : G.KlrCyclotomicStrand k Λ m j) := ModuleCat.nonUnitalRestrict.{_, v} ν.toHom

variable {G k} in
/-- The printed Kashiwara operator `f̃_j L = hd(F_j L)` with the functor computed: the head
`M / rad M` (`ModuleCat.kashiwaraOperator`) of the induction `F_j = ν.inductionF` applied to an
`R^Λ_m`-module `L`. As for `F_j`, modules are ungraded left modules over the `m`-strand
cyclotomic hull, all weights of height `m` at once; `L` simple and finite length (where the head is
the largest semisimple quotient) are the user's hypotheses.
See more: Webster, *Knot invariants and higher representation theory*, Proposition 5.12.
Catalogue: qt-def-kashiwara-crystal-operators-2. -/
def KlrCyclotomicStrand.kashiwaraF [Fintype I] {Λ : I → ℕ} {m : ℕ} {j : I}
    (ν : G.KlrCyclotomicStrand k Λ m j) (L : _) :=
  ModuleCat.kashiwaraOperator ν.inductionF L

variable {G k} in
/-- The printed Kashiwara operator `ẽ_j L = hd(E_j L)` with the functor computed: the head
`M / rad M` (`ModuleCat.kashiwaraOperator`) of the restriction `E_j = ν.restrictionE` applied to
an `R^Λ_{m+1}`-module `L`. As for `E_j`, modules are ungraded left modules over the cyclotomic
hulls, all weights of one height at once; `L` simple and finite length (where the head is the
largest semisimple quotient) are the user's hypotheses.
See more: Webster, *Knot invariants and higher representation theory*, Proposition 5.12.
Catalogue: qt-def-kashiwara-crystal-operators-2. -/
def KlrCyclotomicStrand.kashiwaraE [Fintype I] {Λ : I → ℕ} {m : ℕ} {j : I}
    (ν : G.KlrCyclotomicStrand k Λ m j) (L : _) :=
  ModuleCat.kashiwaraOperator ν.restrictionE L

/-- `V^Λ_{1/D}`, `D = det C` for the Cartan matrix `C = 2 - A(G)` of `G`, `D ≠ 0` (only
`NeZero D` is assumed, not finite type; a nonzero determinant does not force finite type):
`R^Λ`-modules graded by `(1/D)ℤ` (index `d` for `d/D`), each generator raising the degree by
`D · deg`, with `k`-stable pieces and `Σ_ν e(ν)` acting as the identity (the laws of `GradedKlrModule`).
See more: Webster, *Knot invariants and higher representation theory*, §7, p. 70.
Catalogue: qt-con-fractional-grading-categories-v-d-and-v-1-d. -/
structure KlrFracGradedModule [Fintype I] [DecidableEq I] [DecidableRel G.Adj]
    [NeZero ((2 : Matrix I I ℤ) - G.adjMatrix ℤ).det] (Λ : I → ℕ) (m : ℕ) where
  /-- The module. -/ carrier : ModuleCat.{v} (G.klrCyclotomicHull k Λ m)
  /-- The part of degree `d / D`. -/ grading : ℤ → AddSubgroup carrier
  isInternal : DirectSum.IsInternal grading
  gen_smul_mem (g : Gen I m) (d : ℤ) (x : carrier) : x ∈ grading d →
    (Hull.gen _ _ _ g : G.klrCyclotomicHull k Λ m) • x ∈
      grading (d + ((2 : Matrix I I ℤ) - G.adjMatrix ℤ).det * G.klrDegree g)
  algebraMap_smul_mem (c : k) (d : ℤ) (x : carrier) : x ∈ grading d →
    algebraMap k (G.klrCyclotomicHull k Λ m) c • x ∈ grading d
  klrUnit_smul (x : carrier) :
    (∑ ν : Fin m → I, (Hull.gen _ _ _ (.idem ν) : G.klrCyclotomicHull k Λ m)) • x = x

end SimpleGraph

/-- `ℤ[q^{±1}] → ℤ[q^{±1/D}]`, `q ↦ (q^{1/D})^D`, `D = det C ≠ 0` (the target's `T` is `q^{1/D}`).
See more: Webster, *Knot invariants and higher representation theory*, §7, p. 70.
Catalogue: qt-con-fractional-grading-categories-v-d-and-v-1-d. -/
def LaurentPolynomial.fractionalBaseChange {I : Type*} [Fintype I] [DecidableEq I]
    (C : Matrix I I ℤ) [NeZero C.det] : LaurentPolynomial ℤ →+* LaurentPolynomial ℤ :=
  AddMonoidAlgebra.mapDomainRingHom ℤ (AddMonoidHom.mulRight C.det)

/-- `V_{λ/D} = V_ℤ^λ[q^{1/D}]`, `D = det C ≠ 0`, for the integral form `V` (a
`ℤ[q^{±1}]`-module).
See more: Webster, *Knot invariants and higher representation theory*, §7, p. 70.
Catalogue: qt-con-fractional-grading-categories-v-d-and-v-1-d. -/
def ModuleCat.fractionalForm {I : Type*} [Fintype I] [DecidableEq I] (C : Matrix I I ℤ)
    [NeZero C.det] (V : ModuleCat.{v} (LaurentPolynomial ℤ)) :=
  (ModuleCat.extendScalars (LaurentPolynomial.fractionalBaseChange C)).obj V
