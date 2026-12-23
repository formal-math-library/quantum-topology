import Canon.Other.Proofs.Lemmas.Skein.Torus.Assembly
import Canon.Other.Proofs.Lemmas.Skein.Torus.PeripheralSpanning

/-!
# Spanning on the torus

As the powers of the peripheral loop times the threaded lines span the skein algebra of the
punctured torus and filling the puncture turns the loop into a scalar, the threaded curves span
the skein algebra of the torus.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon.Skein.Torus

variable {R : Type*} [CommRing R]

/-- The threaded curves and the empty link span the skein algebra of the torus. -/
theorem top_le_span_threadedFamily (A : Rˣ) :
    ⊤ ≤ Submodule.span R (Set.range (threadedFamily A)) := by
  rintro x -
  obtain ⟨y, rfl⟩ := capping_surjective R A x
  refine (Submodule.span_le (p := (Submodule.span R (Set.range (threadedFamily A))).comap
    (capping A).toLinearMap)).2 ?_ (top_le_span_peripheralFamily A (Submodule.mem_top : y ∈ _))
  rintro _ ⟨⟨o, k⟩, rfl⟩
  show capping A (puncturedClass A boundaryLoop ^ k * puncturedFamily A o) ∈
      Submodule.span R (Set.range (threadedFamily A))
  rw [map_mul, map_pow, capping_boundaryLoop, capping_puncturedFamily, ← map_pow,
    ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨o, rfl⟩)

end Canon.Skein.Torus
