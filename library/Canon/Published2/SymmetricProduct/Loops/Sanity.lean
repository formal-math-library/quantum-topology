import Canon.Lemmas.FloerAnalysis.CLS.LoopLift
import Canon.Lemmas.Links2.SymmetricProduct.CircleTuple
import Canon.Published2.SymmetricProduct.Loops

/-!
# Tests for loops of symmetric products

The class of a tuple of loops is that of the loop of unordered tuples.  On the circle the product of
the entries of a tuple shows that the winding numbers add up, so that the homomorphism is not
trivial; it does not see the order of the entries, and for a Riemann surface all loops of the
symmetric product arise.
-/

namespace Published2.SymmetricProduct.Test

theorem loopsHom_mk {S : Type*} [TopologicalSpace S] {d : ℕ} {x : Fin d → S}
    (γ : ∀ i, Path (x i) (x i)) :
    loopsHom x (fun i => FundamentalGroup.fromPath (.mk (γ i))) =
      FundamentalGroup.fromPath (.mk ((Path.pi γ).map SymmetricProductSpace.mk.continuous)) := by
  change (Path.Homotopic.pi fun i => Path.Homotopic.Quotient.mk (γ i)).map
    SymmetricProductSpace.mk = _
  rw [show (Path.Homotopic.pi fun i => Path.Homotopic.Quotient.mk (γ i)) = .mk (Path.pi γ) from
    Path.Homotopic.pi_lift γ]
  rfl

/-- Winding numbers add up. -/
theorem fundamentalGroupEquiv_loopsHom {d : ℕ} (x : Fin d → Circle)
    (g : ∀ i, FundamentalGroup Circle (x i)) :
    Circle.fundamentalGroupEquiv _ (FundamentalGroup.map (entryProd d) _ (loopsHom x g)) =
      ∏ i, Circle.fundamentalGroupEquiv (x i) (g i) :=
  fundamentalGroupEquiv_map_entryProd x g

theorem loopsHom_comp_perm {S : Type*} [TopologicalSpace S] {d : ℕ} (o : S)
    (g : Fin d → FundamentalGroup S o) (τ : Equiv.Perm (Fin d)) :
    loopsHom (fun _ => o) (g ∘ τ) = loopsHom (fun _ => o) g :=
  FloerAnalysis.LoopLift.tupleHom_comp_perm o g τ

theorem surjective_loopsHom {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [Nonempty S] (o : S) (d : ℕ) : Function.Surjective (loopsHom fun _ : Fin d => o) :=
  FloerAnalysis.LoopLift.surjective_tupleHom o d

end Published2.SymmetricProduct.Test
