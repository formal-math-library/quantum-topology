import Canon.Other.Proofs.Lemmas.Skein.Homotopy.CollisionTimes
import Canon.Other.Proofs.Lemmas.Skein.Tubular.Threading

/-!
# Threading along a family of links

Along a smooth family of framed links, threading a polynomial along each component gives a skein
that does not depend on the member: the colours of the components are carried along.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {o : ManifoldOrientation I M} {R : Type*} [CommRing R] {A : Rˣ} {n : ℕ}
  {Φ : Fin n → ℝ × ℝ → TangentBundle I M}

/-- The members of a smooth family have one threaded skein, component by component. -/
theorem FramedLink.IsSmoothFamily.threadEach_eq (hΦ : FramedLink.IsSmoothFamily Φ)
    (P : Fin n → Polynomial R) (a b : ℝ) :
    SkeinModule.threadEach o A (hΦ.member a) P = SkeinModule.threadEach o A (hΦ.member b) P := by
  have h := FramedLink.IsSmoothFamily.comp_time hΦ (σ := fun s => a + s * (b - a)) (by fun_prop)
  refine Finset.sum_congr rfl fun i _ => congrArg _ (SkeinModule.mk_eq_mk_of_isIsotopic ?_)
  exact FramedLink.IsParallelCopies.isIsotopic_of_family (K := hΦ.member a)
    (K' := hΦ.member b) (Equiv.refl _) (fun _ => false) h.1 h.2
    (fun j t => by simp [FramedLink.IsSmoothFamily.member])
    (fun j t => by show Φ j (a + 1 * (b - a), t) = Φ j (b, t); rw [one_mul, add_sub_cancel])
    ((hΦ.member a).isParallelCopies_parallel i) ((hΦ.member b).isParallelCopies_parallel i)

end Canon

end
