import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.NormalForm
import Canon.Other.Proofs.TQFT.NonSemisimple.CoherenceMaps

/-!
# The unit is bijective

The empty surface beside a sphere is the sphere, so the graded space of the empty surface is
concentrated in degree zero, where the class of the unit ball spans it. The unit map is therefore
onto, and injective as this class is not zero.

Uniqueness of composites, the values, the states of single spheres, and that the class of the
unit ball does not vanish are hypotheses here.

## Main results

* `Canon.IsStatePairing.bijective_unitMap`.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

open DecoratedCobordism DecoratedSurface

variable {r : ℕ} [r.AtLeastTwo] {P : StatePairing r}
  (hU : ∀ {S T U : DecoratedSurface r} (M : DecoratedCobordism S T) (N : DecoratedCobordism T U)
    K K', IsComposite M N K → IsComposite M N K' → K.IsDiffeomorphic K')
  (hP : IsStatePairing P)
  (hZ : ∀ C : DecoratedCobordism (empty r) (empty r), ∃! z, C.IsZValue z)
  (h0 : ∀ n : ℤ, n ≠ 0 → Subsingleton (decoratedStateSpace P (gradingSphere r n)))
  (h1 : ∀ B : DecoratedCobordism (empty r) (gradingSphere r (-0)), B.IsUnitBall →
    Submodule.span ℂ {universalSpace.vector (P (gradingSphere r (-0))) B} = ⊤)
  (hu : ∀ B : DecoratedCobordism (empty r) (gradingSphere r (-0)), B.IsUnitBall →
    universalSpace.vector (P (gradingSphere r (-0))) B ≠ 0)

namespace IsStatePairing

include hU hP hZ h0 h1 hu in
/-- The unit map is an isomorphism. -/
theorem bijective_unitMap {u} (h : IsUnitMap P u) : Function.Bijective u := by
  classical
  obtain ⟨⟨X, hX⟩, hu1⟩ := h
  have key := hu1 X hX
  obtain ⟨B, C, hB, hC, hBC⟩ := hX
  let L := fun m : ℤ ↦ Relabelling.ofEmptyLeft (empty r) (gradingSphere r (-m))
  choose e he using fun m ↦ hP.exists_linearEquiv_relabel hU hZ (L m)
  have hC' : C.IsDiffeomorphic ((gradingSphere r (-0)).identityCylinder.relabel (L 0)) :=
    hC.isDiffeomorphic ((isIdentity_identityCylinder _).relabel (L 0))
  have hXe : universalSpace.vector (P _) X = e 0 (universalSpace.vector (P _) B) := by
    rw [he]
    exact hP.vector_eq_of_isDiffeomorphic hZ (hU _ _ _ _
      (hBC.of_isDiffeomorphic (isDiffeomorphic_refl B) hC' (isDiffeomorphic_refl X))
      (isComposite_relabel_identityCylinder B (L 0)))
  rw [hXe] at key
  refine ⟨(injective_iff_map_eq_zero u).2 fun c hc ↦ ?_,
    LinearMap.range_eq_top.1 (eq_top_of_forall_range_lof_le
      (V := fun m ↦ decoratedStateSpace P ((empty r).disjointUnion (gradingSphere r (-m))))
      fun m ↦ ?_)⟩
  · rw [← mul_one c, ← smul_eq_mul, map_smul, key, smul_eq_zero] at hc
    refine hc.resolve_right fun hz ↦ hu B hB ((e 0).injective ((DirectSum.of_injective
      (β := fun m ↦ decoratedStateSpace P ((empty r).disjointUnion (gradingSphere r (-m)))) 0
      (hz.trans (map_zero _).symm)).trans (map_zero _).symm))
  rintro _ ⟨v, rfl⟩
  by_cases hm : m = 0
  · subst hm
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1
      ((h1 B hB).ge (Submodule.mem_top (x := (e 0).symm v)))
    refine ⟨c, ?_⟩
    rw [← mul_one c, ← smul_eq_mul, map_smul, key, ← map_smul, ← map_smul, hc,
      LinearEquiv.apply_symm_apply]
  · have := h0 (-m) (neg_ne_zero.2 hm)
    rw [show v = 0 from (e m).symm.injective (Subsingleton.elim _ _), map_zero]
    exact zero_mem _

end IsStatePairing

end Canon

end
