/-
The word-tuple setting of the conjugacy problem for mapping classes of closed surfaces.
-/
import Canon.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup.Core
import Canon.Bridge.Proofs.Surface.CurveGraph.MinimalPosition
import Canon.Other.Proofs.Lemmas.CharacterVariety.CharacterRigidity.GenericPoint
import Canon.Other.Proofs.Skein.LoopClass
import Canon.Surface.Basic

/-!
# Automorphisms of a surface group by short words

A mapping class of a closed surface of genus `G` is handled as an automorphism of the group
`SurfaceGroup G` up to inner automorphisms, measured by the lengths of the words which express the
images of the generators.  A multicurve which the classes keep is given by its elements.

## Main definitions

* `NormalSurfaces.Conjugacy.HasLengthLE x N`: the element has a word of length at most `N`.
* `NormalSurfaces.Conjugacy.IsSmallAut`, `IsSmallOuter`: automorphisms and outer classes which
  move the generators to short words, in both directions.
* `NormalSurfaces.Conjugacy.IsSmallClass`: the conjugacy class has a short word.
* `NormalSurfaces.Conjugacy.SameOuter`: two automorphisms differ by an inner one.
* `NormalSurfaces.Conjugacy.IsInvariantMulticurve`: the elements are those of the curves of a
  multicurve and the automorphisms permute them up to conjugation and inverse.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open Canon.CharacterVariety.CharacterRigidity (SurfaceGroup)

namespace NormalSurfaces.Conjugacy

variable {G : ℕ}

/-- The element is the value of a word of length at most `N` in the generators and their
inverses. -/
def HasLengthLE (x : SurfaceGroup G) (N : ℕ) : Prop :=
  ∃ w : List ((Fin G × Fin 2) × Bool), w.length ≤ N ∧
    PresentedGroup.mk {Canon.SurfaceWord.orientableWord G} (FreeGroup.mk w) = x

/-- The automorphism and its inverse send every generator to a word of length at most `N`. -/
def IsSmallAut (N : ℕ) (φ : MulAut (SurfaceGroup G)) : Prop :=
  ∀ s : Fin G × Fin 2,
    HasLengthLE (φ (PresentedGroup.of s)) N ∧ HasLengthLE (φ.symm (PresentedGroup.of s)) N

/-- Up to an inner automorphism the automorphism is small. -/
def IsSmallOuter (N : ℕ) (φ : MulAut (SurfaceGroup G)) : Prop :=
  ∃ z, IsSmallAut N (MulAut.conj z * φ)

/-- Some conjugate of the element has length at most `N`. -/
def IsSmallClass (N : ℕ) (x : SurfaceGroup G) : Prop :=
  ∃ z, HasLengthLE (z * x * z⁻¹) N

/-- The automorphisms differ by an inner one. -/
def SameOuter (φ ψ : MulAut (SurfaceGroup G)) : Prop :=
  ∃ z, ψ = MulAut.conj z * φ

/-- The elements `C` are carried by pairwise disjoint curves of a marked closed surface, none of
them null-homotopic and no two homotopic up to direction. -/
def IsMulticurve {k : ℕ} (C : Fin k → SurfaceGroup G) : Prop :=
  ∃ (S : Type) (_ : TopologicalSpace S) (_ : T2Space S)
    (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) S) (_ : IsManifold (𝓡 2) ∞ S) (x : S)
    (e : SurfaceGroup G ≃* FundamentalGroup.Concat S x)
    (c : Fin k → Canon.SimpleClosedCurve (𝓡 2) S),
    Surface.IsOfType S G 0 0 ∧
      (∀ j, Canon.LoopRepresents (c j).toFun (e (C j)).unop) ∧
      (∀ j, C j ≠ 1) ∧
      Pairwise fun i j =>
        Disjoint (Set.range (c i).toFun) (Set.range (c j).toFun) ∧ ¬ (c i).IsHomotopicTo (c j)

/-- The elements `C` form a multicurve whose curves every automorphism `φ i` permutes up to
direction. -/
def IsInvariantMulticurve {r k : ℕ} (φ : Fin r → MulAut (SurfaceGroup G))
    (C : Fin k → SurfaceGroup G) : Prop :=
  IsMulticurve C ∧ ∀ i j, ∃ j' z, φ i (C j) = z * C j' * z⁻¹ ∨ φ i (C j) = z * (C j')⁻¹ * z⁻¹

/-- A longer bound is still a bound. -/
theorem HasLengthLE.mono {x : SurfaceGroup G} {M N : ℕ} (h : HasLengthLE x M) (hMN : M ≤ N) :
    HasLengthLE x N :=
  h.imp fun _ hw => ⟨hw.1.trans hMN, hw.2⟩

/-- The identity has the empty word. -/
theorem hasLengthLE_one (N : ℕ) : HasLengthLE (1 : SurfaceGroup G) N :=
  ⟨[], Nat.zero_le _, by rw [← FreeGroup.one_eq_mk, map_one]⟩

/-- A generator is a word of length one. -/
theorem hasLengthLE_of (s : Fin G × Fin 2) : HasLengthLE (PresentedGroup.of s) 1 :=
  ⟨[(s, true)], le_rfl, rfl⟩

/-- The inverse word has the same length. -/
theorem HasLengthLE.inv {x : SurfaceGroup G} {N : ℕ} (h : HasLengthLE x N) :
    HasLengthLE x⁻¹ N := by
  obtain ⟨w, hw, rfl⟩ := h
  exact ⟨FreeGroup.invRev w, by rwa [FreeGroup.invRev_length],
    by rw [← FreeGroup.inv_mk, map_inv]⟩

/-- Lengths add under products. -/
theorem HasLengthLE.mul {x y : SurfaceGroup G} {M N : ℕ} (hx : HasLengthLE x M)
    (hy : HasLengthLE y N) : HasLengthLE (x * y) (M + N) := by
  obtain ⟨v, hv, rfl⟩ := hx
  obtain ⟨w, hw, rfl⟩ := hy
  exact ⟨v ++ w, by rw [List.length_append]; omega, by rw [← FreeGroup.mul_mk, map_mul]⟩

/-- Smallness persists under larger bounds. -/
theorem IsSmallAut.mono {M N : ℕ} {φ : MulAut (SurfaceGroup G)} (h : IsSmallAut M φ)
    (hMN : M ≤ N) : IsSmallAut N φ :=
  fun s => ⟨(h s).1.mono hMN, (h s).2.mono hMN⟩

/-- The inverse of a small automorphism is small. -/
theorem IsSmallAut.symm {N : ℕ} {φ : MulAut (SurfaceGroup G)} (h : IsSmallAut N φ) :
    IsSmallAut N φ⁻¹ :=
  fun s => ⟨(h s).2, (h s).1⟩

/-- An automorphism stretches words by at most a bound of the images of the generators. -/
theorem HasLengthLE.map {M N : ℕ} {φ : MulAut (SurfaceGroup G)}
    (h : ∀ s, HasLengthLE (φ (PresentedGroup.of s)) N)
    {x : SurfaceGroup G} (hx : HasLengthLE x M) : HasLengthLE (φ x) (M * N) := by
  obtain ⟨w, hw, rfl⟩ := hx
  refine HasLengthLE.mono ?_ (Nat.mul_le_mul_right N hw)
  clear hw
  induction w with
  | nil => rw [← FreeGroup.one_eq_mk, map_one, map_one]; exact hasLengthLE_one _
  | cons a w ih =>
    have ha : HasLengthLE (φ (PresentedGroup.mk {Canon.SurfaceWord.orientableWord G}
        (FreeGroup.mk [a]))) N := by
      obtain ⟨s, _ | _⟩ := a
      · rw [show FreeGroup.mk [(s, false)] = (FreeGroup.of s)⁻¹ from rfl, map_inv, map_inv]
        exact (h s).inv
      · exact h s
    have := ha.mul ih
    rw [← map_mul, ← map_mul, FreeGroup.mul_mk, List.singleton_append] at this
    exact this.mono (by rw [List.length_cons, Nat.succ_mul, Nat.add_comm])

/-- A small automorphism stretches words by at most its bound. -/
theorem IsSmallAut.apply {M N : ℕ} {φ : MulAut (SurfaceGroup G)} (h : IsSmallAut N φ)
    {x : SurfaceGroup G} (hx : HasLengthLE x M) : HasLengthLE (φ x) (M * N) :=
  HasLengthLE.map (fun s => (h s).1) hx

/-- The bounds multiply under composition. -/
theorem IsSmallAut.mul {M N : ℕ} {φ ψ : MulAut (SurfaceGroup G)} (hφ : IsSmallAut M φ)
    (hψ : IsSmallAut N ψ) : IsSmallAut (M * N) (φ * ψ) :=
  fun s => ⟨(hφ.apply (hψ s).1).mono (Nat.mul_comm M N).ge,
    hψ.symm.apply (hφ s).2⟩

/-- Every automorphism is outer equal to itself. -/
theorem SameOuter.refl (φ : MulAut (SurfaceGroup G)) : SameOuter φ φ :=
  ⟨1, by rw [map_one, one_mul]⟩

/-- Outer equality is symmetric. -/
theorem SameOuter.symm {φ ψ : MulAut (SurfaceGroup G)} (h : SameOuter φ ψ) : SameOuter ψ φ := by
  obtain ⟨z, rfl⟩ := h
  exact ⟨z⁻¹, by rw [map_inv, inv_mul_cancel_left]⟩

/-- Outer equality is transitive. -/
theorem SameOuter.trans {φ ψ χ : MulAut (SurfaceGroup G)} (h : SameOuter φ ψ)
    (h' : SameOuter ψ χ) : SameOuter φ χ := by
  obtain ⟨y, rfl⟩ := h
  obtain ⟨z, rfl⟩ := h'
  exact ⟨z * y, by rw [map_mul, mul_assoc]⟩

end NormalSurfaces.Conjugacy
