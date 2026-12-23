import Canon.Topology.Knot.FiniteType.Order


namespace FramedKnotType

variable {R : Type*} [CommRing R]

theorem isVassilievOfOrder_mono {v : FramedKnotType → R} {m n : ℕ} (hmn : m ≤ n)
    (hv : IsVassilievOfOrder v m) : IsVassilievOfOrder v n :=
  fun K ρ h => hv K ρ (lt_of_le_of_lt hmn h)

theorem vassilievFiltration_mono : Monotone (vassilievFiltration R) :=
  fun _ _ hmn _ hv => isVassilievOfOrder_mono hmn hv

end FramedKnotType

namespace SingularFramedKnot

theorem nonempty_resolutions_of_nonsingular (K : SingularFramedKnot)
    (hd : K.doublePoints = ∅) (hz : ∀ z, K.frame.toFun z ≠ 0) : Nonempty K.Resolutions := by
  classical
  have hinj : Function.Injective K.toFun := by
    intro z w h
    by_contra hzw
    have hp : K.toFun z ∈ K.doublePoints := K.isDoublePoint' z w hzw h
    rw [hd] at hp
    exact hp
  let L : FramedKnot :=
    { toFun := K.toFun
      injective' := hinj
      contDiff' := K.contDiff'
      deriv_ne_zero' := K.deriv_ne_zero'
      frame := K.frame.toFun
      frame_contDiff := K.frame.contDiff'
      frame_normal := K.frame.normal'
      frame_ne_zero := hz }
  have hres : ∀ (N : Set (EuclideanSpace ℝ (Fin 3))) (W : Set Circle), K.IsResolution N W L := by
    intro N W
    refine ⟨fun s _ => ⟨?_, fun t => ?_⟩, fun a b hab h => ?_, fun t h => absurd h (hz _)⟩
    · simpa only [L, sub_self, smul_zero, add_zero] using hinj
    · simp only [L, sub_self, smul_zero, add_zero]
      refine linearIndependent_of_ne_zero_of_inner_eq_zero (𝕜 := ℝ) ?_ ?_
      · intro i
        fin_cases i
        · exact K.deriv_ne_zero' t
        · exact hz _
      · intro i j hij
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · simpa [real_inner_comm] using K.frame.normal' t
        · simpa [real_inner_comm] using K.frame.normal' t
        · exact absurd rfl hij
    · have hp : K.toFun (Circle.exp a) ∈ K.doublePoints := K.isDoublePoint' _ _ hab h
      rw [hd] at hp
      exact absurd hp (Set.notMem_empty _)
  exact ⟨{ doubles := ∅
           zeros := ∅
           coe_doubles := by rw [Finset.coe_empty, hd]
           coe_zeros := by
             ext z
             simp only [Finset.coe_empty, Set.mem_empty_iff_false, Set.mem_ofPred_eq, hz z]
           resolution := fun _ _ => L
           isResolution := fun N _ W _ => hres N W }⟩

end SingularFramedKnot
