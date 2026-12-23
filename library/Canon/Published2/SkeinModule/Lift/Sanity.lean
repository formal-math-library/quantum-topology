/-
Tests for linear maps out of the Kauffman bracket skein module.
-/
import Canon.Lemmas.Skein.BallExistence
import Canon.Lemmas.Skein.Bracket.Free
import Canon.Published2.SkeinModule.Lift
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Tests for linear maps out of the Kauffman bracket skein module

The linear map has the given values and is the only one with them; every linear map out of the skein
module arises, from one function; the Kauffman bracket of framed links in Euclidean space gives an
isomorphism; the constant function `1` is respected by the relations over the field with three
elements at `A = -1`, and not over the integers at `A = 1`.
-/

namespace Published2.SkeinModule.Sanity

open Skein
open scoped Manifold ContDiff

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {R : Type*} [CommRing R] {A : Rˣ}
  {N : Type*} [AddCommGroup N] [Module R N] {P : Type*} [AddCommGroup P] [Module R P]

section Function

variable {f : FramedLink I M → N} (hf : ∀ L L' : FramedLink I M, L.IsotopicB L' → f L = f L')
  (hskein : ∀ Lp L0 Li : FramedLink I M, IsSkeinTriple o Lp L0 Li →
    f Lp = (A : R) • f L0 + ((A⁻¹ : Rˣ) : R) • f Li)
  (htrivial : ∀ L L' : FramedLink I M, IsTrivialUnion o L L' →
    f L' = -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • f L))

/-- Value. The linear map sends the class of a framed link to the value of the function. -/
theorem lift_mk (L : FramedLink I M) :
    lift o R A f hf hskein htrivial (Skein.SkeinModule.mk o R A L) = f L :=
  Skein.SkeinModule.lift_mk o R A f hf hskein htrivial L

/-- Uniqueness. A linear map with these values is the one defined by the function. -/
theorem eq_lift {g : SkeinModule o R A →ₗ[R] N} (h : ∀ L, g (Skein.SkeinModule.mk o R A L) = f L) :
    g = lift o R A f hf hskein htrivial :=
  Skein.SkeinModule.hom_ext o R A fun L => (h L).trans (lift_mk hf hskein htrivial L).symm

/-- Property. Followed by a linear map `g` it is the map defined by the function `g ∘ f`. -/
theorem comp_lift (g : N →ₗ[R] P) :
    g ∘ₗ lift o R A f hf hskein htrivial = lift o R A (fun L => g (f L))
      (fun L L' h => congrArg g (hf L L' h))
      (fun Lp L0 Li h => by rw [hskein Lp L0 Li h, map_add, map_smul, map_smul])
      (fun L L' h => by rw [htrivial L L' h, map_neg, map_smul]) :=
  eq_lift _ _ _ fun L => congrArg g (lift_mk hf hskein htrivial L)

end Function

/-- Property. Every linear map out of the skein module is defined by exactly one function of framed
links: the conditions on the function are necessary. -/
theorem existsUnique_eq_lift (g : SkeinModule o R A →ₗ[R] N) :
    ∃! f : FramedLink I M → N, ∃ hf hskein htrivial, lift o R A f hf hskein htrivial = g := by
  refine ⟨fun L => g (Skein.SkeinModule.mk o R A L), ⟨fun L L' h => ?_, fun Lp L0 Li h => ?_,
    fun L L' h => ?_, (eq_lift _ _ _ fun L => rfl).symm⟩, ?_⟩
  · exact congrArg g (Skein.SkeinModule.mk_eq_of_isotopic o R A h)
  · beta_reduce
    rw [Skein.SkeinModule.mk_skeinTriple o R A h, map_add, map_smul, map_smul]
  · beta_reduce
    rw [Skein.SkeinModule.mk_trivialUnion o R A h, map_neg, map_smul]
  · rintro f ⟨hf, hskein, htrivial, rfl⟩
    exact funext fun L => (lift_mk hf hskein htrivial L).symm

end General

section Euclidean

open KauffmanSphere

/-- Example. The Kauffman bracket of framed links in Euclidean 3-space defines an isomorphism of the
skein module with the ring of scalars. -/
theorem bijective_lift_bracket {R : Type*} [CommRing R] (A : Rˣ) :
    ∃ hf hskein htrivial, Function.Bijective (lift (Manifold.Orientation.euclidean 3) R A
      (fun L : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) =>
        (L.bracket A : R)) hf hskein htrivial) := by
  obtain ⟨f, ⟨hf, hskein, htrivial, h⟩, -⟩ := existsUnique_eq_lift (Skein.SkeinModule.bracket A)
  have e : f = fun L => (L.bracket A : R) := funext fun L => by
    rw [← lift_mk hf hskein htrivial L, h, Skein.SkeinModule.bracket_mk]
  subst e
  exact ⟨hf, hskein, htrivial, h ▸ (Skein.SkeinModule.bracketEquiv A).bijective⟩

end Euclidean

section Constant

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] (o : Manifold.Orientation I M)

/-- Example. Over the field with three elements at `A = -1` the constant function `1` satisfies the
conditions, in every oriented manifold. -/
theorem exists_lift_one : ∃ hf hskein htrivial,
    ∀ L, lift o (ZMod 3) (-1) (fun _ : FramedLink I M => (1 : ZMod 3)) hf hskein htrivial
      (Skein.SkeinModule.mk o (ZMod 3) (-1) L) = 1 :=
  ⟨fun _ _ _ => rfl, fun _ _ _ _ => by decide, fun _ _ _ => by decide, fun L => lift_mk _ _ _ L⟩

/-- Non-example. Over the integers at `A = 1` the constant function `1` violates the relation of a
trivial component: in an oriented 3-manifold no linear map has the value `1` on all links. -/
theorem not_exists_linearMap_one [T2Space M] (hE : Module.finrank ℝ E = 3) {x : M}
    (hx : I.IsInteriorPoint x) :
    ¬ ∃ g : SkeinModule o ℤ 1 →ₗ[ℤ] ℤ, ∀ L, g (Skein.SkeinModule.mk o ℤ 1 L) = 1 := by
  rintro ⟨g, hg⟩
  obtain ⟨L, -, h⟩ := Skein.SkeinModule.exists_isTrivialUnion_mk o ℤ 1 hE ∅ hx
  have h1 := congrArg g h
  rw [map_neg, map_smul, hg, hg] at h1
  norm_num at h1

end Constant

end Published2.SkeinModule.Sanity
