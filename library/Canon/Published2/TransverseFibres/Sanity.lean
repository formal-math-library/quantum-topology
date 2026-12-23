/-
Tests for transverse fibres.
-/
import Canon.Geometry.Manifold.Transversality
import Canon.Lemmas.Links2.HalfSpaceTangent
import Canon.Published2.TransverseFibres
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Tests for transverse fibres

* Without boundary the fibres are transverse if the points are regular values of the two maps and
  their pair is one of the map into the product.  Then the tangent spaces of the fibres span that of
  the manifold where they meet.
* In a half-space a vector is tangent to the boundary if its first coordinate is zero.
* The coordinate lines of the plane are transverse, a line is not transverse to itself, and the
  boundary point of a half-line is not transverse to the boundary.
-/

namespace Published2.TransverseFibresSanity

open Manifold
open scoped ContDiff Topology

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G]
  {K : ModelWithCorners ℝ F G}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {P : Type*} [TopologicalSpace P] [ChartedSpace G P]
  {f : M → N} {g : M → P} {a : N} {b : P}

/-- Transversality is symmetric. -/
theorem symm (h : AreTransverseFibres I J K f g a b) : AreTransverseFibres I K J g f b a :=
  ⟨h.2.1, h.1, fun x v w => by
    obtain ⟨u, hu, hf, hg⟩ := h.2.2 x w v
    exact ⟨u, hu, hg, hf⟩⟩

/-- The point below a transverse fibre is a regular value. -/
theorem isRegularValue (h : AreTransverseFibres I J K f g a b) : IsRegularValue I J f a :=
  fun x hx => ⟨(h.1 x).mdifferentiableAt (by simp), fun v => by
    obtain ⟨u, -, hf, -⟩ := h.2.2 x v 0
    exact ⟨u, hf hx⟩⟩

/-- In a manifold without boundary the fibres are transverse exactly if the points are regular
values, and so is their pair for the map into the product. -/
theorem areTransverseFibres_iff [I.Boundaryless] (hf : ContMDiff I J ∞ f) (hg : ContMDiff I K ∞ g) :
    AreTransverseFibres I J K f g a b ↔ IsRegularValue I J f a ∧ IsRegularValue I K g b ∧
      IsRegularValue I (J.prod K) (fun x => (f x, g x)) (a, b) := by
  have hf' : ∀ x, MDifferentiableAt I J f x := fun x => (hf x).mdifferentiableAt (by simp)
  have hg' : ∀ x, MDifferentiableAt I K g x := fun x => (hg x).mdifferentiableAt (by simp)
  refine ⟨fun h => ⟨isRegularValue h, isRegularValue (symm h), fun x hx =>
    ⟨(hf' x).prodMk (hg' x), fun v => ?_⟩⟩, fun h => ⟨hf, hg, fun x v w => ?_⟩⟩
  · obtain ⟨u, -, hu, hu'⟩ := h.2.2 x v.1 v.2
    refine ⟨u, ?_⟩
    rw [mfderiv_prodMk (hf' x) (hg' x)]
    exact Prod.ext (hu (congrArg Prod.fst hx)) (hu' (congrArg Prod.snd hx))
  · by_cases hx : f x = a
    · by_cases hx' : g x = b
      · obtain ⟨u, hu⟩ := (h.2.2 x (Prod.ext hx hx')).2 (v, w)
        rw [mfderiv_prodMk (hf' x) (hg' x)] at hu
        exact ⟨u, by simp [I.range_eq_univ], fun _ => congrArg Prod.fst hu,
          fun _ => congrArg Prod.snd hu⟩
      · obtain ⟨u, hu⟩ := (h.1 x hx).2 v
        exact ⟨u, by simp [I.range_eq_univ], fun _ => hu, fun h => absurd h hx'⟩
    · by_cases hx' : g x = b
      · obtain ⟨u, hu⟩ := (h.2.1 x hx').2 w
        exact ⟨u, by simp [I.range_eq_univ], fun h => absurd h hx, fun _ => hu⟩
      · exact ⟨0, by simp [I.range_eq_univ], fun h => absurd h hx, fun h => absurd h hx'⟩

/-- Where transverse fibres meet, their tangent spaces span the tangent space of the manifold. -/
theorem ker_sup_ker (h : AreTransverseFibres I J K f g a b) {x : M} (hf : f x = a) (hg : g x = b) :
    LinearMap.ker (mfderiv I J f x).toLinearMap ⊔ LinearMap.ker (mfderiv I K g x).toLinearMap =
      ⊤ := by
  refine eq_top_iff.2 fun (z : E) _ => ?_
  obtain ⟨u, -, hu, hu'⟩ := h.2.2 x 0 (mfderiv I K g x z)
  refine Submodule.mem_sup.2 ⟨u, hu hf, z - u, ?_, add_sub_cancel _ _⟩
  exact (map_sub (mfderiv I K g x) z u).trans (sub_eq_zero.2 (hu' hg).symm)

end General

/-- In a manifold modelled on a half-space the vectors at boundary points have to be tangent to the
boundary, that is, to have first coordinate zero. -/
theorem areTransverseFibres_halfSpace_iff {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] {f g : M → ℝ} {a b : ℝ} :
    AreTransverseFibres (𝓡∂ n) 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f g a b ↔
      ContMDiff (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ f ∧ ContMDiff (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ g ∧
        ∀ (x : M) (v w : ℝ), ∃ u : EuclideanSpace ℝ (Fin n),
          ((𝓡∂ n).IsBoundaryPoint x → u 0 = 0) ∧
            (f x = a → mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f x u = v) ∧
              (g x = b → mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) g x u = w) := by
  simp only [AreTransverseFibres, ModelWithCorners.eventually_add_smul_mem_range_iff]
  rfl

/-- The coordinate lines of the plane are transverse. -/
theorem areTransverseFibres_fst_snd (a b : ℝ) :
    AreTransverseFibres 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Prod.fst : ℝ × ℝ → ℝ) Prod.snd a b := by
  refine ⟨contDiff_fst.contMDiff, contDiff_snd.contMDiff, fun x v w => ⟨(v, w), by simp, ?_, ?_⟩⟩
  · rw [mfderiv_eq_fderiv, fderiv_fst]
    exact fun _ => rfl
  · rw [mfderiv_eq_fderiv, fderiv_snd]
    exact fun _ => rfl

/-- A line in the plane is not transverse to itself. -/
theorem not_areTransverseFibres_fst_fst (a : ℝ) :
    ¬ AreTransverseFibres 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Prod.fst : ℝ × ℝ → ℝ) Prod.fst a a := by
  intro h
  obtain ⟨u, -, h₁, h₂⟩ := h.2.2 (a, 0) (0 : ℝ) (1 : ℝ)
  exact zero_ne_one (α := ℝ) ((h₁ rfl).symm.trans (h₂ rfl))

/-- A point of the half-line is a transverse fibre of the coordinate exactly if it is not the
boundary point. The other fibre is empty. -/
theorem areTransverseFibres_coordinate_iff (a : ℝ) :
    AreTransverseFibres (𝓡∂ 1) 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun x : EuclideanHalfSpace 1 => x.val 0)
      (fun _ => (1 : ℝ)) a 0 ↔ a ≠ 0 := by
  let p : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hp : ∀ x : EuclideanHalfSpace 1, HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ, ℝ)
      (fun x : EuclideanHalfSpace 1 => x.val 0) x p := fun x =>
    p.hasMFDerivAt.comp x (𝓡∂ 1).hasMFDerivAt
  have hb : ∀ x : EuclideanHalfSpace 1, (𝓡∂ 1).IsBoundaryPoint x ↔ x.val 0 = 0 := by
    intro x
    rw [ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace]
    exact eq_comm
  rw [areTransverseFibres_halfSpace_iff]
  refine ⟨?_, fun ha => ⟨?_, contMDiff_const, fun x v w => ?_⟩⟩
  · rintro ⟨-, -, h⟩ rfl
    obtain ⟨u, hu, hu', -⟩ := h ⟨0, le_rfl⟩ 1 0
    have h₁ := hu' rfl
    rw [(hp _).mfderiv] at h₁
    exact zero_ne_one ((hu ((hb _).2 rfl)).symm.trans h₁)
  · exact p.contMDiff.comp (𝓡∂ 1).contMDiff
  · refine ⟨if x.val 0 = a then EuclideanSpace.single 0 v else 0, ?_, ?_, ?_⟩
    · rw [hb]
      intro hx
      rw [if_neg fun h => ha (h.symm.trans hx)]
      rfl
    · intro hx
      rw [if_pos hx, (hp x).mfderiv]
      exact (PiLp.single_apply 2 ℝ 0 v 0).trans (if_pos rfl)
    · exact fun h => absurd h one_ne_zero

end Published2.TransverseFibresSanity
