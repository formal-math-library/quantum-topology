import Canon.Other.Proofs.Lemmas.Manifold.Surface.DiscPositions
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.ColouredStrand
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.ConnectedSpanning
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.Finger.Composite
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.Finger.Union

/-!
# A finger of colour `V_α` spans a connected surface

A connected surface is spanned by the finger cap over one plane whose arch has the colour `V_α`,
for `α = 1/2`: the states with a strand of this colour in the component of the plane span and
push their strand into the collar, so that they are composites with the cap. The surface under
the arch has a point of no integral degree.

## Main results

* `Canon.DecoratedSurface.exists_isFingerPlanes`
* `Canon.IsStatePairing.exists_isNonIntegralConnected_isSpanningStateFamily`
-/

noncomputable section

open CategoryTheory Set Function
open scoped Manifold ContDiff

namespace Canon

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

variable {r : ℕ} [r.AtLeastTwo]

/-- A surface with a component has a positive plane off its points and base points. -/
theorem DecoratedSurface.exists_isFingerPlanes (S : DecoratedSurface r) (i : Fin S.numComponents) :
    ∃ κ : Fin 1 → E2 → S.surface.carrier, S.IsFingerPlanes κ := by
  have hfin : (S.points ∪ range S.basePoint).Finite :=
    (finite_range _).union (finite_range _)
  have : Infinite E2 := Infinite.of_injective (fun t : ℝ ↦ EuclideanSpace.single (0 : Fin 2) t)
    fun s t h ↦ by simpa using congrArg (fun v : E2 ↦ v 0) h
  obtain ⟨j, -, hj, -⟩ := exists_positive_disc S.surface.orientation isOpen_univ
    (p := S.basePoint i) (mem_univ _) (w := EuclideanSpace.single 0 1) (by simp)
  obtain ⟨p, -, hp⟩ := ((infinite_range_of_injective hj).sdiff hfin).nonempty
  obtain ⟨k, hloc, hinj, hsub, -, hor, -⟩ := exists_positive_disc S.surface.orientation
    hfin.isClosed.isOpen_compl (p := p) hp (w := EuclideanSpace.single 0 1) (by simp)
  refine ⟨fun _ ↦ k, fun _ ↦ hloc, fun _ ↦ hinj, fun _ y ↦ ?_,
    fun _ _ h ↦ absurd (Subsingleton.elim _ _) h,
    fun _ ↦ disjoint_left.2 fun x hx h ↦ hsub hx (Or.inl h),
    fun _ ↦ disjoint_left.2 fun x hx h ↦ hsub hx (Or.inr h)⟩
  exact PreservesOrientationAt.of_isPreconnected isPreconnected_univ
    (fun y _ ↦ (hloc.contMDiff y).of_le (by simp))
    (fun y _ ↦ bijective_differential (hloc y) (by simp)) (mem_univ 0) hor (mem_univ y)

variable {Q : StatePairing r} (hQ : IsStatePairing Q)

open UnrolledQuantumGroup UnrolledWeightModule in
include hQ in
/-- **A connected surface is spanned by a finger cap from a surface with a point of no integral
degree.** -/
theorem IsStatePairing.exists_isNonIntegralConnected_isSpanningStateFamily (hr : ¬ 4 ∣ r)
    (S : DecoratedSurface r) (hS : S.numComponents = 1) :
    ∃ (T : DecoratedSurface r) (G : DecoratedCobordism T S), T.IsNonIntegralConnected ∧
      IsSpanningStateFamily Q fun _ : Unit ↦ G := by
  obtain ⟨κ, hκ⟩ := S.exists_isFingerPlanes ⟨0, hS ▸ one_pos⟩
  let V : UnrolledWeightModule r := highestWeightModule r (1 / 2)
  have hV : weightDegree (QuotientAddGroup.mk ((1 / 2 : ℂ) + r - 1)) V :=
    weightDegree_highestWeightModule_iff.2 rfl
  have hint : ∀ n : ℤ, (1 / 2 : ℂ) ≠ n := fun n h ↦ by
    have h2 : ((2 * n : ℤ) : ℂ) = ((1 : ℤ) : ℂ) := by
      push_cast
      rw [← h]
      norm_num
    have := Int.cast_injective h2
    omega
  have : Projective V := projective_highestWeightModule hint
  have : Nontrivial V.obj := inferInstanceAs (Nontrivial (Fin r → ℂ))
  refine ⟨hκ.fingerSurface hV, hκ.fingerCap hV,
    ⟨hS, finSumFinEquiv (Sum.inr (finProdFinEquiv ((0 : Fin 1), (0 : Fin 2)))),
      fun d hd n hdn ↦ ?_⟩, fun B ↦ ?_⟩
  · -- the degree of the arch is no integer
    simp only [Equiv.symm_apply_apply, Sum.elim_inr] at hd
    rw [weightDegree_highestWeightModule_iff.1 hd, QuotientAddGroup.eq,
      AddSubgroup.mem_zmultiples_iff] at hdn
    obtain ⟨k, hk⟩ := hdn
    refine hint (n - r + 1 - 2 * k) ?_
    push_cast
    rw [zsmul_eq_mul] at hk
    linear_combination hk
  · rw [eq_top_iff, ← universalSpace.span_vector, Submodule.span_le]
    rintro _ ⟨W, rfl⟩
    refine (Submodule.span_le.2 ?_)
      (hQ.vector_mem_span_coloured_strand hr (1 / 2) W (Sum.inl (κ 0 0)))
    rintro _ ⟨Z, ⟨e, hcol, he⟩, rfl⟩
    obtain ⟨W₀, hW₀⟩ := ((hκ.isFingerCap_fingerCap hV).disjointSum B).exists_isComposite Z
      fun i ↦ ⟨e, hcol, by rwa [Subsingleton.elim i 0]⟩
    exact Submodule.subset_span ⟨(), W₀, Z, hW₀, rfl⟩

end Canon

end
