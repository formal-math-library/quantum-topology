import Canon.AlgebraicGeometry.Adic.ContinuousValuation
import Canon.Topology.Algebra.HuberRing
import Canon.Topology.Algebra.HuberRing.PowerBoundedSubring
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.Linear.Yoneda
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.Valuation.ValuativeRel.Basic
import Mathlib.Topology.Algebra.IsUniformGroup.Defs
import Mathlib.Topology.Algebra.Nonarchimedean.Basic
import Mathlib.Topology.Sets.Closeds
import Mathlib.Topology.Sheaves.Presheaf
import Mathlib.Topology.UniformSpace.Cauchy


universe u v w

open CategoryTheory Opposite TopologicalSpace Topology

namespace ModuleCat

variable {V : Type u} [CommRing V]

noncomputable def almostStar (m : Ideal V) : ModuleCat.{u} V ⥤ ModuleCat.{u} V :=
  (linearCoyoneda V (ModuleCat.{u} V)).obj (op (ModuleCat.of V m))

noncomputable def almostShriek (m : Ideal V) : ModuleCat.{u} V ⥤ ModuleCat.{u} V :=
  almostStar m ⋙ MonoidalCategory.tensorLeft (ModuleCat.of V m)

end ModuleCat

namespace LinearMap

variable {V M N : Type*} [CommRing V] [AddCommGroup M] [Module V M] [AddCommGroup N] [Module V N]

def IsAlmostInjective (m : Ideal V) (f : M →ₗ[V] N) : Prop :=
  ∀ a ∈ m, ∀ x ∈ LinearMap.ker f, a • x = 0

def IsAlmostSurjective (m : Ideal V) (f : M →ₗ[V] N) : Prop :=
  ∀ a ∈ m, ∀ y : N, a • y ∈ LinearMap.range f

end LinearMap

namespace ValuativeRel

variable {R : Type*} [CommRing R]

def IsZariskiClosedIn (X Z : Set (ValuativeRel R)) : Prop :=
  ∃ I : Ideal R, Z = {v ∈ X | ∀ f ∈ I, @vle R _ v f 0}

def adicSpectrum [TopologicalSpace R] (Rp : Subring R) : Set (ValuativeRel R) :=
  {v | v.IsContinuous ∧ ∀ f ∈ Rp, @vle R _ v f 1}

end ValuativeRel

namespace AlgHom

def IsStronglyZariskiClosed {V R S : Type*} [CommRing V] [CommRing R] [CommRing S] [Algebra V R]
    [Algebra V S] (m : Ideal V) (Rp : Subalgebra V R) (Sp : Subalgebra V S) (f : R →ₐ[V] S) :
    Prop :=
  (∀ x ∈ Rp, f x ∈ Sp) ∧ ∀ a ∈ m, ∀ s ∈ Sp, ∃ r ∈ Rp, f r = a • s

structure IsZariskiClosedEmbedding {V R : Type*} {S : Type v} [CommRing V] [CommRing R]
    [TopologicalSpace R] [Algebra V R] [CommRing S] [UniformSpace S] [IsHuberRing S]
    [IsUniformAddGroup S] [CompleteSpace S] [T2Space S] [Algebra V S]
    (I : Ideal R) (Rp : Subring R) (Sp : Subring S) (φ : R →ₐ[V] S) : Prop where
  continuous : Continuous φ
  map_plus : ∀ x ∈ Rp, φ x ∈ Sp
  isRingOfIntegralElements : Sp.IsRingOfIntegralElements
  bounded : TopologicalRing.IsBounded (Sp : Set S)
  vanish : ∀ y ∈ ValuativeRel.adicSpectrum Sp, ∀ f ∈ I, @ValuativeRel.vle S _ y (φ f) 0
  universal : ∀ (T : Type v) [CommRing T] [UniformSpace T] [IsHuberRing T]
    [IsUniformAddGroup T] [CompleteSpace T] [T2Space T] [Algebra V T] (Tp : Subring T),
    Tp.IsRingOfIntegralElements → TopologicalRing.IsBounded (Tp : Set T) →
    ∀ ψ : R →ₐ[V] T, Continuous ψ → (∀ x ∈ Rp, ψ x ∈ Tp) →
    (∀ y ∈ ValuativeRel.adicSpectrum Tp, ∀ f ∈ I, @ValuativeRel.vle T _ y (ψ f) 0) →
    ∃! χ : S →ₐ[V] T, Continuous χ ∧ (∀ s ∈ Sp, χ s ∈ Tp) ∧ χ.comp φ = ψ

end AlgHom

namespace TopCat.Presheaf

structure IsGoodTriple {V : Type u} [CommRing V] {X : TopCat.{w}} (m : Ideal V)
    (F : TopCat.Presheaf (ModuleCat.{u} V) X) (Z : Closeds X) (U : Opens X) : Prop where
  isCompact : IsCompact (U : Set X)
  le_compl : U ≤ Z.compl
  almostInjective_compl : (F.map (homOfLE (le_top : Z.compl ≤ ⊤)).op).hom.IsAlmostInjective m
  almostSurjective_compl : (F.map (homOfLE (le_top : Z.compl ≤ ⊤)).op).hom.IsAlmostSurjective m
  almostInjective_open : (F.map (homOfLE le_compl).op).hom.IsAlmostInjective m

end TopCat.Presheaf
