/-
Supermanifolds as sheaves of supercommutative algebras that are locally the algebras of smooth
functions with values in an exterior algebra.
-/
import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.StdBasis

/-!
# Supermanifolds

A supermanifold of dimension `p|q` is a topological space, Hausdorff and second countable,
with a sheaf of supercommutative algebras over `𝕜` that is locally isomorphic to the sheaf of
algebras `C^∞(ℝ^p) ⊗ Λ[θ₁, …, θ_q]` of smooth functions with values in `𝕜`. The ground field is
`ℂ` in general and `ℝ`, the default, for the field theories of dimension `0|1` and `1|1`.

## Main definitions

* `SuperCommAlgebra`: supercommutative real superalgebras, the grading given by the parity
  involution.
* `Supermanifold.grassmannFunctions p q W 𝕜`: the algebra `C^∞(W) ⊗ Λ[θ₁, …, θ_q]` of an open
  set `W` of `ℝ^p`.
* `Supermanifold 𝕜`: supermanifolds over `𝕜`, with their morphisms `Supermanifold.Hom`.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

universe u

/-- A supercommutative real superalgebra: a real algebra with a grading into an even and an odd
part such that homogeneous elements of degrees `i` and `j` satisfy `a * b = (-1)^(i j) b * a`.
The grading is given by the parity involution, whose fixed vectors are the even and whose negated
vectors are the odd elements; the sign rule says that an even element commutes with every element
and that an odd one passes an element at the cost of the parity involution.

See more: stolz-teichner-supersymmetric-field-theories p.45
See more: stolz-teichner-supersymmetric-field-theories p.48
Convention: the ground field is `ℝ`, as the source allows for dimensions `0|1` and `1|1`. -/
structure SuperCommAlgebra : Type (u + 1) where
  /-- The elements. -/
  carrier : Type u
  [ring : Ring carrier]
  [algebra : Algebra ℝ carrier]
  /-- The parity involution. -/
  parity : carrier ≃ₐ[ℝ] carrier
  parity_parity : ∀ a, parity (parity a) = a
  even_comm : ∀ a b, parity a = a → a * b = b * a
  odd_comm : ∀ a b, parity a = -a → a * b = parity b * a

namespace SuperCommAlgebra

instance (A : SuperCommAlgebra.{u}) : Ring A.carrier := A.ring

instance (A : SuperCommAlgebra.{u}) : Algebra ℝ A.carrier := A.algebra

instance : CoeSort SuperCommAlgebra.{u} (Type u) := ⟨carrier⟩

/-- Homomorphisms of superalgebras over `𝕜`: homomorphisms of algebras over `𝕜` that preserve the
parity.  The ground field is `ℝ` unless another one is named: `Hom A B ℂ` are the homomorphisms of
complex superalgebras, which commute with the multiplication by complex numbers.

See more: stolz-teichner-supersymmetric-field-theories p.45
See more: stolz-teichner-supersymmetric-field-theories p.48
Convention: real linear by default, superalgebras being real in dimension `0|1`, where the Remark on p.48 works throughout with real supermanifolds; between complex ones the source's homomorphisms are those over `ℂ`, or the real ones that keep the square root of `-1`. -/
@[ext]
structure Hom (A B : SuperCommAlgebra.{u}) (𝕜 : Type := ℝ) [CommSemiring 𝕜] [Algebra 𝕜 A]
    [Algebra 𝕜 B] extends A →ₐ[𝕜] B where
  map_parity : ∀ a, toAlgHom (A.parity a) = B.parity (toAlgHom a)

section

variable {A B C : SuperCommAlgebra.{u}} {𝕜 : Type} [CommSemiring 𝕜] [Algebra 𝕜 A] [Algebra 𝕜 B]
  [Algebra 𝕜 C]

instance : CoeFun (Hom A B 𝕜) (fun _ => A → B) :=
  ⟨fun f => f.toAlgHom⟩

/-- The composite of two homomorphisms of superalgebras. -/
def Hom.comp (g : Hom B C 𝕜) (f : Hom A B 𝕜) : Hom A C 𝕜 where
  toAlgHom := g.toAlgHom.comp f.toAlgHom
  map_parity a := (congrArg g.toAlgHom (f.map_parity a)).trans (g.map_parity _)

end

/-- The identity homomorphism. -/
def Hom.id (A : SuperCommAlgebra.{u}) : Hom A A where
  toAlgHom := AlgHom.id ℝ A
  map_parity _ := rfl

/-- Homomorphisms preserve real constants. -/
theorem Hom.map_real {A B C : SuperCommAlgebra.{u}} (f : Hom A C) (g : Hom B C) (a : ℝ →ₐ[ℝ] A)
    (b : ℝ →ₐ[ℝ] B) (r : ℝ) : f (a r) = g (b r) :=
  AlgHom.congr_fun (Subsingleton.elim (f.toAlgHom.comp a) (g.toAlgHom.comp b)) r

end SuperCommAlgebra

namespace Supermanifold

/-- The basis of the exterior algebra of `ℝ^q` by the products of distinct generators. -/
abbrev grassmannBasis (q : ℕ) : Module.Basis (Finset (Fin q)) ℝ (ExteriorAlgebra ℝ (Fin q → ℝ)) :=
  (Pi.basisFun ℝ (Fin q)).ExteriorAlgebra

/-- The algebra `C^∞(W) ⊗ Λ[θ₁, …, θ_q]` of an open set `W` of `ℝ^p`: the maps from `W` to the
exterior algebra of `𝕜^q` whose coefficients in the products of distinct generators are smooth. -/
def grassmannFunctions (p q : ℕ) (W : Opens (EuclideanSpace ℝ (Fin p))) (𝕜 : Type := ℝ)
    [RCLike 𝕜] : Subalgebra 𝕜 (W → ExteriorAlgebra 𝕜 (Fin q → 𝕜)) where
  carrier := {f | ∀ s, ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) 𝓘(ℝ, 𝕜) ∞
    fun x => (Pi.basisFun 𝕜 (Fin q)).ExteriorAlgebra.repr (f x) s}
  mul_mem' {f g} hf hg s := by
    set b := (Pi.basisFun 𝕜 (Fin q)).ExteriorAlgebra
    have h : ∀ x, b.repr ((f * g) x) s =
        ∑ i, ∑ j, b.repr (f x) i * b.repr (g x) j * b.repr (b i * b j) s := fun x => by
      conv_lhs => rw [Pi.mul_apply, ← b.sum_repr (f x), ← b.sum_repr (g x)]
      simp only [Finset.sum_mul, Finset.mul_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply,
        smul_mul_assoc, mul_smul_comm, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    simp only [h]
    exact contMDiff_finsetSum fun i _ => contMDiff_finsetSum fun j _ =>
      contDiff_mul.comp_contMDiff
        ((contDiff_mul.comp_contMDiff ((hf i).prodMk_space (hg j))).prodMk_space contMDiff_const)
  add_mem' {f g} hf hg s := by
    simp only [Pi.add_apply, map_add, Finsupp.coe_add]
    exact (hf s).add (hg s)
  algebraMap_mem' r s := by
    simpa only [Pi.algebraMap_apply] using contMDiff_const

/-- The parity of a function with values in the exterior algebra: the generators change sign. -/
def grassmannParity {𝕜 : Type} [RCLike 𝕜] {p q : ℕ} {W : Opens (EuclideanSpace ℝ (Fin p))}
    (f : W → ExteriorAlgebra 𝕜 (Fin q → 𝕜)) : W → ExteriorAlgebra 𝕜 (Fin q → 𝕜) :=
  fun x => CliffordAlgebra.involute (f x)

/-- The points of a space that a chart `e` on the open set `U` sends into `V`. -/
def chartPreimage {α : Type u} [TopologicalSpace α] {p : ℕ} {U : Opens α}
    {W : Opens (EuclideanSpace ℝ (Fin p))} (e : U ≃ₜ W)
    (V : Opens (EuclideanSpace ℝ (Fin p))) : Opens α :=
  ⟨Subtype.val '' ((fun x => (e x).1) ⁻¹' V),
    U.2.isOpenMap_subtype_val _ (V.2.preimage (continuous_subtype_val.comp e.continuous))⟩

theorem chartPreimage_mono {α : Type u} [TopologicalSpace α] {p : ℕ} {U : Opens α}
    {W : Opens (EuclideanSpace ℝ (Fin p))} (e : U ≃ₜ W)
    {V V' : Opens (EuclideanSpace ℝ (Fin p))} (h : V ≤ V') :
    chartPreimage e V ≤ chartPreimage e V' :=
  Set.image_mono (Set.preimage_mono h)

end Supermanifold

/-- A supermanifold of dimension `p|q` (`p = evenDim`, `q = oddDim`) over `𝕜`, the complex or the
real numbers: a Hausdorff, second countable space, the reduced manifold, with a sheaf of
supercommutative algebras over `𝕜`, the functions, such that every point has an open neighbourhood
`U`, homeomorphic to an open subset `W` of `ℝ^p`, over which the sheaf is isomorphic to
`C^∞ ⊗ Λ[θ₁, …, θ_q]` on `W`, compatibly with constants, parities and restrictions. Here `C^∞` are
the smooth functions with values in `𝕜`.

See more: stolz-teichner-supersymmetric-field-theories p.45
See more: stolz-teichner-supersymmetric-field-theories p.48
Convention: `Supermanifold ℂ` is the notion of p.45, with complex structure sheaves; the default `𝕜 = ℝ` gives the real supermanifolds of the Remark on p.48, which suffice for field theories of dimension `0|1` and `1|1`. The smooth structure of the reduced manifold is the one that the sheaf induces. -/
structure Supermanifold (𝕜 : Type := ℝ) [RCLike 𝕜] : Type (u + 1) where
  /-- The reduced space. -/
  space : Type u
  [topology : TopologicalSpace space]
  [t2Space : T2Space space]
  [secondCountable : SecondCountableTopology space]
  /-- The even dimension `p`. -/
  evenDim : ℕ
  /-- The odd dimension `q`. -/
  oddDim : ℕ
  /-- The functions on an open set. -/
  functions : Opens space → SuperCommAlgebra.{u}
  /-- The constant functions, which make the functions on every open set an algebra over `𝕜`. -/
  constants : 𝕜 →ₐ[ℝ] functions ⊤
  /-- The restriction of functions. -/
  restrict : ∀ {U V : Opens space}, U ≤ V → SuperCommAlgebra.Hom (functions V) (functions U)
  restrict_refl : ∀ (U : Opens space) a, restrict (le_refl U) a = a
  restrict_restrict : ∀ {U V W : Opens space} (h : U ≤ V) (h' : V ≤ W) a,
    restrict h (restrict h' a) = restrict (h.trans h') a
  glue : ∀ {ι : Type u} (U : ι → Opens space) (s : ∀ i, functions (U i)),
    (∀ i j, restrict (inf_le_left : U i ⊓ U j ≤ U i) (s i) =
      restrict (inf_le_right : U i ⊓ U j ≤ U j) (s j)) →
      ∃! a : functions (iSup U), ∀ i, restrict (le_iSup U i) a = s i
  locallyTrivial : ∀ x : space, ∃ (U : Opens space)
    (W : Opens (EuclideanSpace ℝ (Fin evenDim))) (e : U ≃ₜ W), x ∈ U ∧
    ∃ φ : ∀ V : Opens (EuclideanSpace ℝ (Fin evenDim)), V ≤ W →
        (functions (Supermanifold.chartPreimage e V) ≃+*
          Supermanifold.grassmannFunctions evenDim oddDim V 𝕜),
      (∀ V (h : V ≤ W) c, φ V h (restrict le_top (constants c)) = algebraMap 𝕜 _ c) ∧
      (∀ V (h : V ≤ W) a, (φ V h ((functions _).parity a)).1 =
        Supermanifold.grassmannParity (φ V h a).1) ∧
      ∀ V V' (h : V ≤ V') (h' : V' ≤ W) a (x : V),
        (φ V (h.trans h') (restrict (Supermanifold.chartPreimage_mono e h) a)).1 x =
          (φ V' h' a).1 ⟨x.1, h x.2⟩

namespace Supermanifold

variable {𝕜 : Type} [RCLike 𝕜]

instance (M : Supermanifold.{u} 𝕜) : TopologicalSpace M.space := M.topology

instance (M : Supermanifold.{u} 𝕜) : T2Space M.space := M.t2Space

instance (M : Supermanifold.{u} 𝕜) : SecondCountableTopology M.space := M.secondCountable

/-- A morphism of supermanifolds: a morphism of spaces with sheaves of superalgebras over `𝕜`, given
by a continuous map and the pullbacks of functions, natural in the open set.

See more: stolz-teichner-supersymmetric-field-theories p.45 -/
structure Hom (M N : Supermanifold.{u} 𝕜) where
  /-- The map of the reduced spaces. -/
  toContinuousMap : C(M.space, N.space)
  /-- The pullback of functions. -/
  pullback : ∀ V : Opens N.space,
    SuperCommAlgebra.Hom (N.functions V) (M.functions (Opens.comap toContinuousMap V))
  pullback_restrict : ∀ {V V' : Opens N.space} (h : V ≤ V') a,
    pullback V (N.restrict h a) =
      M.restrict (OrderHomClass.mono (Opens.comap toContinuousMap) h) (pullback V' a)
  pullback_constants : ∀ c, pullback ⊤ (N.constants c) = M.restrict le_top (M.constants c) := by
    exact fun _ => SuperCommAlgebra.Hom.map_real _ _ _ _ _

/-- The identity morphism. -/
def Hom.id (M : Supermanifold.{u} 𝕜) : Hom M M where
  toContinuousMap := ContinuousMap.id M.space
  pullback V := SuperCommAlgebra.Hom.id (M.functions V)
  pullback_restrict _ _ := rfl
  pullback_constants c := (M.restrict_refl _ (M.constants c)).symm

/-- The composite of two morphisms. -/
def Hom.comp {L M N : Supermanifold.{u} 𝕜} (g : Hom M N) (f : Hom L M) : Hom L N where
  toContinuousMap := g.toContinuousMap.comp f.toContinuousMap
  pullback V := (f.pullback (Opens.comap g.toContinuousMap V)).comp (g.pullback V)
  pullback_restrict h a := (congrArg _ (g.pullback_restrict h a)).trans (f.pullback_restrict _ _)
  pullback_constants c := by
    refine (congrArg _ (g.pullback_constants c)).trans ((f.pullback_restrict _ _).trans ?_)
    exact (congrArg _ (f.pullback_constants c)).trans (L.restrict_restrict _ _ _)

/-- The pullback of global functions along a morphism. -/
def Hom.onGlobal {M N : Supermanifold.{u} 𝕜} (f : Hom M N) :
    SuperCommAlgebra.Hom (N.functions ⊤) (M.functions ⊤) :=
  (M.restrict (map_top (Opens.comap f.toContinuousMap)).ge).comp (f.pullback ⊤)

end Supermanifold
