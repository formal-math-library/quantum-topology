/-
The Roger–Yang map on the algebra of curves.
-/
import Canon.Skein.RogerYang.ClassicalLimit.Proofs.CurveAlgebra
import Canon.Skein.RogerYang.Injectivity.Proofs.AllSurfaces

/-!
# The Roger–Yang map on the algebra of curves

Moon and Wong state the conjecture of Roger and Yang for the algebra of curves, the loops and arcs
on the surface itself modulo four relations.  It is the classical limit of the skein algebra, so
the theorem on the classical limit is the theorem on the algebra of curves.

## Main results

* `FurtherTheory.RogerYang.existsUnique_curveAlgebraMap_injective`.
-/

open scoped Manifold ContDiff
open Set Skein Skein.RogerYang Teichmuller

noncomputable section

universe u

namespace FurtherTheory.RogerYang

variable {Sbar : Type u} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar]

/-- **The Roger–Yang conjecture for the algebra of curves.**  On every punctured surface of negative
Euler characteristic the algebra of curves over `R = ℂ[v^±]` is commutative, and exactly one
`R`-algebra homomorphism from it to the smooth functions on decorated Teichmüller space sends every
curve without crossings to the product of its generalized traces; it is injective. -/
theorem existsUnique_curveAlgebraMap_injective (o : Manifold.Orientation (𝓡 2) Sbar)
    (U : TopologicalSpace.Opens Sbar) (g n : ℕ)
    (hU : Surface.IsPuncturedSurface (Subtype.val : U → Sbar) g n) (hn : 1 ≤ n)
    (hgn : 2 < 2 * g + n) :
    let ι : U → Sbar := Subtype.val
    let V : Set Sbar := (Set.range ι)ᶜ
    ∀ (u : V → (AddMonoidAlgebra ℂ (V →₀ ℤ))ˣ),
      (∀ v, (u v).val = AddMonoidAlgebra.single (Finsupp.single v 1) 1) →
    let R := AddMonoidAlgebra ℂ (V →₀ ℤ)
    let C := CurveAlgebra o R u
    (∀ α β : Link V, CurveAlgebra.mk o R u (α.stack β) =
      CurveAlgebra.mk o R u α * CurveAlgebra.mk o R u β) ∧
    CurveAlgebra.mk o R u (Link.empty V) = 1 ∧
    (∀ a b : C, a * b = b * a) ∧
    ∃ φ : R →ₐ[ℂ] DecoratedSpace ι → ℂ,
      (∀ (v : V) x, φ (u v).val x = ((x.horocycleLength ⟨v.1, v.2⟩).1 : ℂ)) ∧
    letI : Algebra R (DecoratedSpace ι → ℂ) := φ.toRingHom.toAlgebra
    let P : (C →ₐ[R] DecoratedSpace ι → ℂ) → Prop := fun Φ =>
      (∀ a, DecoratedSpace.IsSmooth (Φ a)) ∧
      ∀ (L : Link V) (p q : ℕ) (k : Fin p → ℝ × ℝ → Sbar × ℝ) (w : Fin q → ℝ × ℝ → Sbar × ℝ),
        L.IsCrossingless k w → ∀ x, Φ (CurveAlgebra.mk o R u L) x = classicalValue x k w
    ∃ Φ, P Φ ∧ (∀ Φ', P Φ' → Φ' = Φ) ∧ Function.Injective Φ := by
  intro ι V u hu R C
  obtain ⟨e, he⟩ := exists_algEquiv_projection_eq_curve o hU hn hgn (RingHom.id R) (s := 1)
    (u := u) rfl fun _ => rfl
  obtain ⟨-, hst, h1, hcomm, φ, hφ, Φ, ⟨hs, hv⟩, huniq, hinj⟩ :=
    existsUnique_rogerYangMap_injective_proved Sbar o U g n hU hn hgn u hu
  refine ⟨fun α β => ?_, ?_, fun a b => ?_, φ, hφ, ?_⟩
  · rw [← he, hst, map_mul, he, he]
  · rw [← he, h1, map_one]
  · rw [← e.apply_symm_apply a, ← e.apply_symm_apply b, ← map_mul, hcomm, map_mul]
  let _ : Algebra R (DecoratedSpace ι → ℂ) := φ.toRingHom.toAlgebra
  intro P
  refine ⟨Φ.comp e.symm.toAlgHom, ⟨fun a => hs _, fun L p q k w h x => ?_⟩, fun Φ' hΦ' => ?_,
    hinj.comp e.symm.injective⟩
  · rw [← he]
    exact (congrArg (fun y => Φ y x) (e.symm_apply_apply _)).trans (hv L p q k w h x)
  · have := huniq (Φ'.comp e.toAlgHom) ⟨fun a => hΦ'.1 _, fun L p q k w h x =>
      (congrArg (fun y => Φ' y x) (he L)).trans (hΦ'.2 L p q k w h x)⟩
    refine AlgHom.ext fun a => ?_
    rw [← this]
    exact (congrArg Φ' (e.apply_symm_apply a)).symm

end FurtherTheory.RogerYang
