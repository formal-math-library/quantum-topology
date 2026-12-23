import Canon.Other.Proofs.Lemmas.Algebra.FiniteTypeInt
import Canon.Other.Proofs.Lemmas.Skein.Coefficients.Change
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.FiniteType

/-!
# Zero divisors of skein algebras over arbitrary domains

If the classes of some links form a basis over every ring and parameter, and the skein algebra
has no zero divisors over algebraically closed fields at roots of unity, then it has none over any
integral domain: a zero product involves finitely many coefficients, and two non-zero ones survive
in a finite field, in which every unit is a root of unity.

## Main results

* `Canon.SkeinAlgebra.noZeroDivisors_of_rootOfUnity`
-/

noncomputable section

open scoped Manifold ContDiff
open Finset

namespace Canon.SkeinAlgebra

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {o : ManifoldOrientation I F}

/-- **No zero divisors over any integral domain**, given it over algebraically closed fields at
roots of unity and bases of classes of links. -/
theorem noZeroDivisors_of_rootOfUnity {ι : Type*}
    (L : ι → FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval))
    (hbasis : ∀ (R : Type u) [CommRing R] (A : Rˣ),
      ∃ b : Module.Basis ι R (SkeinAlgebra o R A), ∀ i, b i = mk o R A (L i))
    (hroot : ∀ (k : Type u) [Field k] [IsAlgClosed k] (A : kˣ), IsOfFinOrder A →
      NoZeroDivisors (SkeinAlgebra o k A))
    (R : Type u) [CommRing R] [IsDomain R] (A : Rˣ) : NoZeroDivisors (SkeinAlgebra o R A) := by
  classical
  refine ⟨fun {x y} hxy => or_iff_not_and_not.2 fun ⟨hx, hy⟩ => ?_⟩
  obtain ⟨b, hb⟩ := hbasis R A
  obtain ⟨i₀, hi₀⟩ : ∃ i, b.repr x i ≠ 0 := by
    by_contra! h
    exact hx (b.ext_elem fun i => by simpa using h i)
  obtain ⟨j₀, hj₀⟩ : ∃ j, b.repr y j ≠ 0 := by
    by_contra! h
    exact hy (b.ext_elem fun i => by simpa using h i)
  -- the ring of the coefficients
  set s : Finset R := insert (A : R) (insert (↑A⁻¹ : R)
    ((b.repr x).support.image (b.repr x) ∪ (b.repr y).support.image (b.repr y)))
  let R₀ : Subalgebra ℤ R := Algebra.adjoin ℤ (s : Set R)
  have : Algebra.FiniteType ℤ R₀ := ⟨(Subalgebra.fg_top R₀).2 ⟨s, rfl⟩⟩
  have hs : ∀ a ∈ s, a ∈ R₀ := fun a ha => Algebra.subset_adjoin ha
  let A₀ : R₀ˣ := ⟨⟨A, hs _ (mem_insert_self ..)⟩,
    ⟨↑A⁻¹, hs _ (mem_insert_of_mem (mem_insert_self ..))⟩, Subtype.ext A.mul_inv,
    Subtype.ext A.inv_mul⟩
  obtain ⟨b₀, hb₀⟩ := hbasis R₀ A₀
  obtain ⟨f, hfmk, hfsmul⟩ := exists_coefficientHom o (R₀.val : R₀ →+* R) (A := A₀) (A' := A) rfl
  have hfinj : Function.Injective f := fun u v h => b₀.ext_elem fun i =>
    Subtype.val_injective (by
      have := repr_coefficientHom hfmk hfsmul b₀ b hb₀ hb u i
      rw [h, repr_coefficientHom hfmk hfsmul b₀ b hb₀ hb v i] at this
      exact this.symm)
  have hlift : ∀ z, (∀ i ∈ (b.repr z).support, b.repr z i ∈ R₀) → ∃ z₀, f z₀ = z := by
    intro z hz
    refine ⟨∑ i ∈ (b.repr z).support.attach, (⟨_, hz i.1 i.2⟩ : R₀) • b₀ i.1, ?_⟩
    simp only [map_sum, hfsmul, hb₀, hfmk, ← hb]
    exact (sum_attach _ fun i => b.repr z i • b i).trans (b.linearCombination_repr z)
  obtain ⟨x₀, hx₀⟩ := hlift x fun i hi => hs _ (mem_insert_of_mem (mem_insert_of_mem
    (mem_union_left _ (mem_image_of_mem _ hi))))
  obtain ⟨y₀, hy₀⟩ := hlift y fun i hi => hs _ (mem_insert_of_mem (mem_insert_of_mem
    (mem_union_right _ (mem_image_of_mem _ hi))))
  have h0 : x₀ * y₀ = 0 := hfinj (by rw [map_mul, hx₀, hy₀, hxy, map_zero])
  have hcoef : ∀ z₀ i, ((b₀.repr z₀ i : R₀) : R) = b.repr (f z₀) i := fun z₀ i =>
    (repr_coefficientHom hfmk hfsmul b₀ b hb₀ hb z₀ i).symm
  -- a finite field keeping both coefficients
  obtain ⟨m, hm, hcm⟩ := exists_isMaximal_notMem (R := R₀)
    (c := b₀.repr x₀ i₀ * b₀.repr y₀ j₀) (mul_ne_zero
      (fun e => hi₀ (by rw [← hx₀, ← hcoef, e]; rfl))
      fun e => hj₀ (by rw [← hy₀, ← hcoef, e]; rfl))
  let := Ideal.Quotient.field m
  have := finite_quotient_of_finiteType_int m
  let ψ : R₀ →+* AlgebraicClosure (R₀ ⧸ m) := (algebraMap _ _).comp (Ideal.Quotient.mk m)
  have hψ : ∀ c, ψ c = 0 → c ∈ m := fun c hc =>
    Ideal.Quotient.eq_zero_iff_mem.1 ((map_eq_zero (algebraMap (R₀ ⧸ m) _)).1 hc)
  have hord : IsOfFinOrder (Units.map (ψ : R₀ →* AlgebraicClosure (R₀ ⧸ m)) A₀) := by
    have h1 := (isOfFinOrder_of_finite (Units.map (Ideal.Quotient.mk m : R₀ →* R₀ ⧸ m) A₀))
    convert MonoidHom.isOfFinOrder (Units.map (algebraMap (R₀ ⧸ m) (AlgebraicClosure (R₀ ⧸ m)) :
        R₀ ⧸ m →* AlgebraicClosure (R₀ ⧸ m))) h1 using 1
    exact Units.ext rfl
  have := hroot _ _ hord
  obtain ⟨g, hgmk, hgsmul⟩ := exists_coefficientHom o ψ (A := A₀)
    (A' := Units.map (ψ : R₀ →* AlgebraicClosure (R₀ ⧸ m)) A₀) rfl
  obtain ⟨b', hb'⟩ := hbasis _ (Units.map (ψ : R₀ →* AlgebraicClosure (R₀ ⧸ m)) A₀)
  have hg : ∀ z₀ i, b₀.repr z₀ i ∉ m → g z₀ ≠ 0 := fun z₀ i hi e => hi (hψ _ (by
    rw [← repr_coefficientHom hgmk hgsmul b₀ b' hb₀ hb' z₀ i, e, map_zero, Finsupp.zero_apply]))
  rcases mul_eq_zero.1 (show g x₀ * g y₀ = 0 by rw [← map_mul, h0, map_zero]) with e | e
  · exact hg x₀ i₀ (fun h => hcm (m.mul_mem_right _ h)) e
  · exact hg y₀ j₀ (fun h => hcm (m.mul_mem_left _ h)) e

end Canon.SkeinAlgebra
