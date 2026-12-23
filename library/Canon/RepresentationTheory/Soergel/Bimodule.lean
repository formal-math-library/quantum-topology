import Canon.RepresentationTheory.Coxeter.Realization
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
import Mathlib.RingTheory.Spectrum.Prime.Basic
import Mathlib.RingTheory.TensorProduct.Maps


universe u v

open Module TensorProduct CategoryTheory

namespace CoxeterMatrix.Realization

variable {B : Type u} {M : CoxeterMatrix B} {k h : Type*} [CommRing k] [AddCommGroup h]
  [Module k h] [Module.Free k h] [Module.Finite k h] (P : M.Realization k h) {W : Type*} [Group W]
  (cs : CoxeterSystem M W)

noncomputable def polyAction (w : W) : (SymmetricAlgebra k (Dual k h)) →ₐ[k] (SymmetricAlgebra k
    (Dual k h)) :=
  SymmetricAlgebra.lift (SymmetricAlgebra.ι k (Dual k h) ∘ₗ (P.representation cs w⁻¹).dualMap)

/-- The union `Gr(A)` of the twisted graphs `Gr(x) = {(x v, v)}`, `x ∈ A`, as a subset of
`Spec (R ⊗ R)`: `Gr(x)` is the zero locus of the kernel of `f ⊗ g ↦ f * x(g)`. -/
def graphLocus (A : Set W) : Set (PrimeSpectrum ((SymmetricAlgebra k (Dual k h)) ⊗[k]
    (SymmetricAlgebra k (Dual k h)))) :=
  ⋃ x ∈ A, PrimeSpectrum.zeroLocus (RingHom.ker
    (Algebra.TensorProduct.productMap (AlgHom.id k (SymmetricAlgebra k (Dual k h))) (P.polyAction
        cs x)) : Set ((SymmetricAlgebra k (Dual k h)) ⊗[k] (SymmetricAlgebra k (Dual k h))))

/-- The standard bimodule `R_x` of an element `x` of the Coxeter group: the ring `R = Sym(h*)`
as an `R`-bimodule, that is, as a module over `R ⊗[k] R`, with `R` acting on the left by
multiplication and on the right through `x`, so that `(f ⊗ g) • m = f * x(g) * m`. It is the
bimodule of the regular functions on the twisted graph `Gr(x)`.

See more: elias-williamson-hodge-soergel p.19
See more: soergel-2007-kl-polynomials-bimodules p.12
Convention: an `R`-bimodule is a module over `R ⊗[k] R`, the left action in the first factor; `(x
    g)(v) = g(x⁻¹ v)`, so the right action of `g` on `m` is `m * x(g)`; the grading is not part of
        it. -/
noncomputable def StandardBimodule (x : W) : ModuleCat ((SymmetricAlgebra k (Dual k h)) ⊗[k]
    (SymmetricAlgebra k (Dual k h))) :=
  letI : Module ((SymmetricAlgebra k (Dual k h)) ⊗[k] (SymmetricAlgebra k (Dual k h)))
      (SymmetricAlgebra k (Dual k h)) :=
    (Algebra.TensorProduct.productMap (AlgHom.id k (SymmetricAlgebra k (Dual k h))) (P.polyAction
        cs x)).toRingHom.toModule
  ModuleCat.of ((SymmetricAlgebra k (Dual k h)) ⊗[k] (SymmetricAlgebra k (Dual k h)))
      (SymmetricAlgebra k (Dual k h))

def _root_.CoxeterSystem.BruhatLE (u w : W) : Prop :=
  Relation.ReflTransGen
    (fun a b ↦ ∃ t, cs.IsReflection t ∧ b = a * t ∧ cs.length a < cs.length b) u w

section Gamma

variable (N : Type*) [AddCommGroup N]
  [Module (SymmetricAlgebra k (Dual k h) ⊗[k] SymmetricAlgebra k (Dual k h)) N]

/-- The support subbimodule `Γ_A N` of an `R`-bimodule `N`, for a set `A` of elements of the
Coxeter group: the elements of `N` whose support lies in the union `Gr(A)` of the twisted graphs
`Gr(x) = {(x v, v)}`, `x ∈ A`. Here `R = Sym(h*)`, an `R`-bimodule is a module over `R ⊗[k] R`,
and the support of an element is the zero locus of its annihilator in `Spec (R ⊗[k] R)`.

See more: elias-williamson-hodge-soergel p.19
See more: soergel-2007-kl-polynomials-bimodules p.12; elias-williamson-hodge-soergel p.19
See more: soergel-2007-kl-polynomials-bimodules p.12
Convention: `Gr(x)` is the zero locus of the kernel of `f ⊗ g ↦ f * x(g)`, `(x g)(v) = g(x⁻¹ v)`,
    the functions vanishing on `{(x v, v)}`; the support of `n` is the zero locus of its
        annihilator; `k` is any commutative ring and `h` free of finite rank, the source taking a
            real vector space. -/
def supportSubmodule (A : Set W) : Submodule ((SymmetricAlgebra k (Dual k h)) ⊗[k]
    (SymmetricAlgebra k (Dual k h))) N where
  carrier := {n | PrimeSpectrum.zeroLocus (Ideal.torsionOf ((SymmetricAlgebra k (Dual k h)) ⊗[k]
      (SymmetricAlgebra k (Dual k h))) N n : Set ((SymmetricAlgebra k (Dual k h)) ⊗[k]
          (SymmetricAlgebra k (Dual k h)))) ⊆
    P.graphLocus cs A}
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, Ideal.torsionOf_zero, Submodule.top_coe,
      PrimeSpectrum.zeroLocus_univ, Set.empty_subset]
  add_mem' {a b} ha hb := by
    refine (PrimeSpectrum.zeroLocus_anti_mono fun r hr ↦ ?_).trans
      ((PrimeSpectrum.zeroLocus_inf _ _).subset.trans (Set.union_subset ha hb))
    rw [SetLike.mem_coe, Submodule.mem_inf, Ideal.mem_torsionOf_iff, Ideal.mem_torsionOf_iff] at hr
    rw [SetLike.mem_coe, Ideal.mem_torsionOf_iff, smul_add, hr.1, hr.2, add_zero]
  smul_mem' r n hn := (PrimeSpectrum.zeroLocus_anti_mono fun s hs ↦ by
    rw [SetLike.mem_coe, Ideal.mem_torsionOf_iff] at hs ⊢
    rw [smul_smul, mul_comm, ← smul_smul, hs, smul_zero]).trans hn

def gammaLE (x : W) : Submodule ((SymmetricAlgebra k (Dual k h)) ⊗[k] (SymmetricAlgebra k (Dual k
    h))) N := P.supportSubmodule cs N {y | cs.BruhatLE y x}

def gammaLT (x : W) : Submodule ((SymmetricAlgebra k (Dual k h)) ⊗[k] (SymmetricAlgebra k (Dual k
    h))) N :=
  P.supportSubmodule cs N {y | cs.BruhatLE y x ∧ y ≠ x}

def gammaGE (x : W) : Submodule ((SymmetricAlgebra k (Dual k h)) ⊗[k] (SymmetricAlgebra k (Dual k
    h))) N := P.supportSubmodule cs N {y | cs.BruhatLE x y}

def gammaGT (x : W) : Submodule ((SymmetricAlgebra k (Dual k h)) ⊗[k] (SymmetricAlgebra k (Dual k
    h))) N :=
  P.supportSubmodule cs N {y | cs.BruhatLE x y ∧ y ≠ x}

end Gamma

noncomputable def supportFunctor (A : Set W) :
    ModuleCat.{v} ((SymmetricAlgebra k (Dual k h)) ⊗[k] (SymmetricAlgebra k (Dual k h))) ⥤
        ModuleCat.{v} ((SymmetricAlgebra k (Dual k h)) ⊗[k] (SymmetricAlgebra k (Dual k h))) where
  obj N := ModuleCat.of _ (P.supportSubmodule cs N A)
  map {N N'} f := ModuleCat.ofHom <| f.hom.restrict fun n hn ↦
    (PrimeSpectrum.zeroLocus_anti_mono fun r hr ↦ by
      rw [SetLike.mem_coe, Ideal.mem_torsionOf_iff] at hr ⊢
      rw [← map_smul, hr, map_zero]).trans hn

structure StandardGraph (_P : M.Realization k h) where
  Dart : Type
  [fintypeDart : Fintype Dart]
  opp : Equiv.Perm Dart
  opp_opp (d : Dart) : opp (opp d) = d
  opp_ne (d : Dart) : opp d ≠ d
  next : Equiv.Perm Dart
  bottom : List Dart
  top : List Dart
  boundary_nodup : (bottom ++ top).Nodup
  next_boundary : (bottom ++ top.reverse).map next = (bottom ++ top.reverse).rotate 1
  color : Dart → B
  color_opp (d : Dart) : color (opp d) = color d
  vertex (d : Dart) : d ∉ bottom ++ top → ∃ t, color d ≠ t ∧ M (color d) t ≠ 0 ∧
    Function.minimalPeriod next d = 2 * M (color d) t ∧
    ∀ n : ℕ, color ((next ^ n) d) = if Even n then color d else t
  planar : (Nat.card (MulAction.orbitRel.Quotient (Subgroup.zpowers next) Dart) : ℤ) -
      Nat.card Dart / 2 +
      Nat.card (MulAction.orbitRel.Quotient (Subgroup.zpowers (next * opp)) Dart)
    = 2 * Nat.card (MulAction.orbitRel.Quotient (Subgroup.closure {next, opp}) Dart)
  Comp : Type
  [fintypeComp : Fintype Comp]
  root : Comp → Dart
  root_closed (c : Comp) (d : Dart) :
    d ∈ bottom ++ top → d ∉ MulAction.orbit (Subgroup.closure {next, opp}) (root c)
  root_injective (c c' : Comp) :
    root c' ∈ MulAction.orbit (Subgroup.closure {next, opp}) (root c) → c = c'
  root_surjective (d : Dart) :
    (∀ b ∈ bottom ++ top, b ∉ MulAction.orbit (Subgroup.closure {next, opp}) d) →
      ∃ c, d ∈ MulAction.orbit (Subgroup.closure {next, opp}) (root c)
  Circle : Type
  [fintypeCircle : Fintype Circle]
  circleColor : Circle → B
  place : Comp ⊕ Circle → Option (Dart ⊕ Circle)
  place_wf : WellFounded fun x y : Comp ⊕ Circle ↦ Sum.elim
    (fun c ↦ ∃ d ∈ MulAction.orbit (Subgroup.closure {next, opp}) (root c),
      place y = some (.inl d))
    (fun c ↦ place y = some (.inr c)) x
  Box : Type
  [fintypeBox : Fintype Box]
  face : Box → Option (Dart ⊕ Circle)
  label : Box → (SymmetricAlgebra k (Dual k h))
  polyDegree : Box → ℕ
  label_mem (b : Box) :
    label b ∈ LinearMap.range (SymmetricAlgebra.ι k (Dual k h)) ^ polyDegree b

def StandardGraph.degree {P : M.Realization k h} (G : P.StandardGraph) : ℕ :=
  haveI := G.fintypeBox; ∑ b, 2 * G.polyDegree b

end CoxeterMatrix.Realization
