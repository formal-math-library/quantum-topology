import Canon.RepresentationTheory.FiniteGroup.ModuleSeries
import Canon.RepresentationTheory.FiniteGroup.Vertex
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.Module.Injective
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.CategoryTheory.IsomorphismClasses
import Mathlib.LinearAlgebra.Matrix.Module
import Mathlib.RingTheory.Ideal.Quotient.Operations

universe u
open CategoryTheory Limits Polynomial ModuleCat
noncomputable section

/-- `B^r ⊗_B N = (Fin r → N)` as an `A`-module, `A` acting on `B^r` through `Φ : A → Mᵣ(B)`.
See more: webb-finite-group-rep-theory, §11.5, unnumbered (prose, pp. 207-208).
Catalogue: rt-def-tame-representation-type, rt-def-wild-representation-type. -/
def ModuleCat.freeTensor {k A B : Type u} [CommRing k] [Ring A] [Ring B] [Algebra k A] [Algebra k B]
    {r : ℕ} (Φ : A →ₐ[k] Matrix (Fin r) (Fin r) B) (N : Type u) [AddCommGroup N] [Module B N] :
    ModuleCat.{u} A :=
  letI : Module (Matrix (Fin r) (Fin r) B) (Fin r → N) := Matrix.Module.matrixModule
  letI : Module A (Fin r → N) := Module.compHom _ Φ.toRingHom
  ModuleCat.of A (Fin r → N)

namespace Algebra
/-- A ring `A` has *finite representation type* if there are only finitely many isomorphism
classes of finitely generated indecomposable `A`-modules; otherwise it has infinite type.
See more: webb-finite-group-rep-theory, §11.4, unnumbered.
Catalogue: rt-def-finite-representation-type. -/
def IsRepresentationFinite (A : Type u) [Ring A] : Prop :=
  ∃ (n : ℕ) (M : Fin n → ModuleCat.{u} A), ∀ N : ModuleCat.{u} A, Module.Finite A N →
    Indecomposable N → ∃ i, Nonempty (N ≅ M i)

variable (k : Type u) {A : Type u} [Field k] [Ring A] [Algebra k A]

/-- All but finitely many `d`-dimensional indecomposable `A`-modules are `Mᵢ ⊗_{k[X]} k[X]/(fᵉ)`,
`f` irreducible, for the free `(A, k[X])`-bimodules `Mᵢ = k[X]^{rᵢ}` given by `Φᵢ`.
See more: webb-finite-group-rep-theory, §11.5, unnumbered (prose, pp. 207-208).
Catalogue: rt-def-tame-representation-type. -/
def IsParametrisedBy {m : ℕ} (r : Fin m → ℕ)
    (Φ : ∀ i, A →ₐ[k] Matrix (Fin (r i)) (Fin (r i)) k[X]) (d : ℕ) : Prop :=
  ∃ (n : ℕ) (E : Fin n → ModuleCat.{u} A), ∀ M : ModuleCat.{u} A, FiniteDimensional k M →
    Module.finrank k M = d → Indecomposable M → (∃ j, Nonempty (M ≅ E j)) ∨
      ∃ (i : Fin m) (f : k[X]) (e : ℕ), Irreducible f ∧
        Nonempty (M ≅ freeTensor (Φ i) (k[X] ⧸ Ideal.span {f ^ e}))

/-- `A` over an infinite `k` is *tame*: of infinite type and, for each `d`, finitely many free
`(A, k[X])`-bimodules parametrise all but finitely many `d`-dimensional indecomposables.
See more: webb-finite-group-rep-theory, §11.5, unnumbered (prose, pp. 207-208).
Catalogue: rt-def-tame-representation-type. -/
def IsTame (A : Type u) [Ring A] [Algebra k A] : Prop :=
  Infinite k ∧ ¬ IsRepresentationFinite A ∧ ∀ d : ℕ, ∃ (m : ℕ) (r : Fin m → ℕ)
    (Φ : ∀ i, A →ₐ[k] Matrix (Fin (r i)) (Fin (r i)) k[X]), IsParametrisedBy k r Φ d

/-- A tame algebra has *domestic representation type* if a single finite family of algebra maps
`Φ i : A →ₐ[k] Matrix (Fin (r i)) (Fin (r i)) k[X]`, `i < m`, parametrises its indecomposables
in every dimension, independently of the dimension `d`; otherwise (tame) it is non-domestic.
See more: webb-finite-group-rep-theory, §11.5, unnumbered (prose, p. 208).
Catalogue: rt-def-domestic-representation-type. -/
def IsDomestic (A : Type u) [Ring A] [Algebra k A] : Prop :=
  IsTame k A ∧ ∃ (m : ℕ) (r : Fin m → ℕ)
    (Φ : ∀ i, A →ₐ[k] Matrix (Fin (r i)) (Fin (r i)) k[X]), ∀ d, IsParametrisedBy k r Φ d

/-- `A` is *wild*: for an `(A, k⟨X,Y⟩)`-bimodule `M` free of finite rank over `k⟨X,Y⟩`, `M ⊗ -`
sends fin.-dim. indecomposables to indecomposables, non-isomorphic ones to non-isomorphic ones.
See more: webb-finite-group-rep-theory, §11.5, unnumbered (prose, p. 208).
Catalogue: rt-def-wild-representation-type. -/
def IsWild (A : Type u) [Ring A] [Algebra k A] : Prop :=
  ∃ (r : ℕ) (Φ : A →ₐ[k] Matrix (Fin r) (Fin r) (FreeAlgebra k (Fin 2))),
    ∀ N N' : ModuleCat.{u} (FreeAlgebra k (Fin 2)), FiniteDimensional k N →
      FiniteDimensional k N' → Indecomposable N → Indecomposable (freeTensor Φ N) ∧
        (Indecomposable N' → Nonempty (freeTensor Φ N ≅ freeTensor Φ N') → Nonempty (N ≅ N'))

/-- `A` is a *Nakayama algebra* if its indecomposable projective and its indecomposable injective
(finitely generated) modules are uniserial: their submodules are totally ordered.
See more: webb-finite-group-rep-theory, §11.2, unnumbered.
Catalogue: rt-def-nakayama-algebra. -/
def IsNakayama (A : Type u) [Ring A] : Prop :=
  ∀ P : ModuleCat.{u} A, Module.Finite A P → Indecomposable P →
    (Module.Projective A P ∨ Module.Injective A P) → Module.IsUniserial A P

end Algebra

namespace ModuleCat
variable (k : Type u) {A : Type u} [Field k] [Ring A] [Algebra k A]

/-- The radical `rad(M, N)`: the maps `f` with `1 - g ∘ f` invertible for every `g : N → M`.
Catalogue: rt-con-auslander-reiten-quiver. -/
def radical (M N : ModuleCat.{u} A) : Submodule k (M ⟶ N) :=
  Submodule.span k {f | ∀ g : N ⟶ M, IsIso (𝟙 M - f ≫ g)}

/-- `rad²(M, N)`: spanned by composites of radical maps through finitely generated modules.
Catalogue: rt-con-auslander-reiten-quiver. -/
def radicalSq (M N : ModuleCat.{u} A) : Submodule k (M ⟶ N) :=
  Submodule.span k {f | ∃ (Z : ModuleCat.{u} A) (_ : Module.Finite A Z) (g : M ⟶ Z) (h : Z ⟶ N),
    g ∈ radical k M Z ∧ h ∈ radical k Z N ∧ g ≫ h = f}

/-- The *Auslander–Reiten quiver*: isomorphism classes of f.g. indecomposable `A`-modules.
Catalogue: rt-con-auslander-reiten-quiver. -/
def AuslanderReitenQuiver (k A : Type u) [Field k] [Ring A] [Algebra k A] : Type (u + 1) :=
  Quotient (Setoid.comap Subtype.val (isIsomorphicSetoid (ModuleCat.{u} A)) :
    Setoid {M : ModuleCat.{u} A // Module.Finite A M ∧ Indecomposable M})

/-- Catalogue: rt-con-auslander-reiten-quiver. -/
instance [IsAlgClosed k] [FiniteDimensional k A] : Quiver (AuslanderReitenQuiver k A) where
  Hom M N := Fin (Module.finrank k (radical k M.out.1 N.out.1 ⧸
    (radicalSq k M.out.1 N.out.1).comap (radical k M.out.1 N.out.1).subtype))

end ModuleCat

/-- An *almost split* sequence `0 → U → V → W → 0` (f.g.): short exact, non-split, `U`, `W`
indecomposable, every non-split-epi map `X → W` (`X` f.g.) factoring through `V → W`; stated
over any ring `A`.
Catalogue: rt-con-auslander-reiten-quiver. -/
def CategoryTheory.ShortComplex.IsAlmostSplit {A : Type u} [Ring A]
    (S : ShortComplex (ModuleCat.{u} A)) : Prop :=
  S.ShortExact ∧ Module.Finite A S.X₂ ∧ Indecomposable S.X₁ ∧ Indecomposable S.X₃ ∧
    ¬ IsSplitEpi S.g ∧ ∀ X : ModuleCat.{u} A, Module.Finite A X → ∀ h : X ⟶ S.X₃,
      ¬ IsSplitEpi h → ∃ t : X ⟶ S.X₂, t ≫ S.g = h

namespace Representation
variable (k : Type u) [Field k] (p : ℕ) [CharP k p]

/-- The `k[Cₚ × Cₚ]`-module `T × S`, `a - 1`, `b - 1` sending `(u, v)` to `(0, α u)`, `(0, β u)`.
See more: webb-finite-group-rep-theory, §11.4, unnumbered.
Catalogue: rt-con-string-modules-m-2n-1-k-cp-cp. -/
def ofTopSocle {T S : Type u} [AddCommGroup T] [Module k T] [AddCommGroup S] [Module k S]
    (α β : T →ₗ[k] S) : Representation k (Multiplicative (ZMod p × ZMod p)) (T × S) where
  toFun g := 1 + LinearMap.inr k T S ∘ₗ (ZMod.castHom (dvd_refl p) k (g.toAdd.1) • α +
    ZMod.castHom (dvd_refl p) k (g.toAdd.2) • β) ∘ₗ LinearMap.fst k T S
  map_one' := by
    ext <;> simp only [toAdd_one, Prod.fst_zero, Prod.snd_zero, ZMod.castHom_apply, ZMod.cast_zero,
      zero_smul, add_zero, LinearMap.zero_comp, LinearMap.comp_zero, LinearMap.coe_comp,
      LinearMap.coe_inl, LinearMap.coe_inr, Function.comp_apply, Module.End.one_apply]
  map_mul' g h := by
    (ext <;> simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, ZMod.castHom_apply, dvd_refl,
      ZMod.cast_add, add_smul, LinearMap.coe_comp, LinearMap.coe_inl, LinearMap.coe_inr,
      LinearMap.coe_fst, Function.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
      Module.End.one_apply, Module.End.mul_apply, Prod.mk_add_mk, map_zero, add_zero,
      zero_add]); abel

/-- The string module `M_{2n+1}`: basis `u₁..uₙ, v₀..vₙ`, `(a - 1)uᵢ = vᵢ₋₁`, `(b - 1)uᵢ = vᵢ`.
See more: webb-finite-group-rep-theory, §11.4, unnumbered.
Catalogue: rt-con-string-modules-m-2n-1-k-cp-cp. -/
def stringModule (n : ℕ) :
    Representation k (Multiplicative (ZMod p × ZMod p)) ((Fin n →₀ k) × (Fin (n + 1) →₀ k)) :=
  ofTopSocle k p (Finsupp.lmapDomain k k Fin.castSucc) (Finsupp.lmapDomain k k Fin.succ)

/-- The string module `W_{2n+1}`: basis `u₀..uₙ, v₁..vₙ`, `(a - 1)uᵢ = vᵢ`, `(b - 1)uᵢ = vᵢ₊₁`.
See more: webb-finite-group-rep-theory, §11.5, unnumbered.
Catalogue: rt-con-diagrammatic-list-indecomposable-k-c2-x-c2-modules-character. -/
def stringModuleW (n : ℕ) :
    Representation k (Multiplicative (ZMod p × ZMod p)) ((Fin (n + 1) →₀ k) × (Fin n →₀ k)) :=
  ofTopSocle k p (Finsupp.lcomapDomain Fin.succ (Fin.succ_injective n))
    (Finsupp.lcomapDomain Fin.castSucc (Fin.castSucc_injective n))

/-- The module `E_{f,n}`: two copies of `k[X]/(fⁿ)`, where `a - 1` carries the first identically to
the second and `b - 1` carries it there as multiplication by `X`. In particular `E_{0,n} = E_{X,n}`,
which is a string module in spite of the name of this definition (`IsStringModule`).
See more: webb-finite-group-rep-theory, §11.5, unnumbered.
Catalogue: rt-con-diagrammatic-list-indecomposable-k-c2-x-c2-modules-character. -/
def bandModule (f : k[X]) (n : ℕ) : Representation k (Multiplicative (ZMod p × ZMod p))
    ((k[X] ⧸ Ideal.span {f ^ n}) × (k[X] ⧸ Ideal.span {f ^ n})) :=
  ofTopSocle k p LinearMap.id (LinearMap.mulLeft k (Ideal.Quotient.mk _ X))

/-- The module `E_{∞,n}`: `E_{0,n}` with the roles of `a` and `b` exchanged. It is a string module,
in spite of the name of this definition (`IsStringModule`).
See more: webb-finite-group-rep-theory, §11.5, unnumbered.
Catalogue: rt-con-diagrammatic-list-indecomposable-k-c2-x-c2-modules-character. -/
def bandModuleInfty (n : ℕ) : Representation k (Multiplicative (ZMod p × ZMod p))
    ((k[X] ⧸ Ideal.span {(X : k[X]) ^ n}) × (k[X] ⧸ Ideal.span {(X : k[X]) ^ n})) :=
  ofTopSocle k p (LinearMap.mulLeft k (Ideal.Quotient.mk _ X)) LinearMap.id

variable {k p} {V : Type u} [AddCommGroup V] [Module k V]

/-- A *string module*: a `k[Cₚ × Cₚ]`-module whose diagram is an open zigzag of arrows `a - 1` and
`b - 1`, that is, one isomorphic to some `M_{2n+1}` or `W_{2n+1}` or, with `n ≥ 1`, to `E_{0,n}` or
`E_{∞,n}`. The source names `M_{2n+1}` and `W_{2n+1}` so after the form of their diagrams, and does
not say where `E_{0,n}` and `E_{∞,n}` belong, whose diagrams are of the same form; they are string
modules here, as is usual. The source has `p = 2`. Here `p` is any characteristic, and `C₀` is
infinite cyclic.
See more: webb-finite-group-rep-theory, §11.5, unnumbered (prose, p. 207).
Catalogue: rt-def-string-module. -/
def IsStringModule (ρ : Representation k (Multiplicative (ZMod p × ZMod p)) V) : Prop :=
  (∃ n, Nonempty (ρ.Equiv (stringModule k p n)) ∨ Nonempty (ρ.Equiv (stringModuleW k p n))) ∨
    ∃ n, 0 < n ∧
      (Nonempty (ρ.Equiv (bandModule k p X n)) ∨ Nonempty (ρ.Equiv (bandModuleInfty k p n)))

/-- A *band module*: a `k[Cₚ × Cₚ]`-module whose diagram closes up to a band, that is, one that is
isomorphic to some `E_{f,n}` with `n ≥ 1` and `f` irreducible and not divisible by `X`. The operator
`X` of `k[X]/(fⁿ)`, which closes the band, is then invertible. For `f = X` the band is broken open:
`E_{0,n} = E_{X,n}` and `E_{∞,n}`, which the source lists apart from the other `E_{f,n}`, are string
modules. The source has `p = 2`. Here `p` is any characteristic, and `C₀` is infinite cyclic.
See more: webb-finite-group-rep-theory, §11.5, unnumbered (prose, p. 207).
Catalogue: rt-def-band-module. -/
def IsBandModule (ρ : Representation k (Multiplicative (ZMod p × ZMod p)) V) : Prop :=
  ∃ (f : k[X]) (n : ℕ), Irreducible f ∧ ¬ X ∣ f ∧ 0 < n ∧ Nonempty (ρ.Equiv (bandModule k p f n))

end Representation
