import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.SphereStates
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.Products
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.LeftUnit
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SphereCut.UnitCap

/-!
# Cutting at a state of the unit

States with proportional classes act proportionally beside every surface. So when the identity of
`Ŝ₀` acts as a test followed by some state, it acts as a multiple of the same test followed by
the ball of the unit, whose class spans with that state and is not zero. Likewise the test may
then be the cap, as the ball followed by the cap twice has a value other than zero.

## Main results

* `Canon.DecoratedCobordism.actsAs_of_vector_eq_smul`
* `Canon.IsStatePairing.exists_cut_unitBall`, `Canon.IsStatePairing.exists_cut_cap`
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

open DecoratedCobordism DecoratedSurface

variable {r : ℕ} [r.AtLeastTwo] {P : StatePairing r}
  (hC : ∀ {S T U : DecoratedSurface r} (M : DecoratedCobordism S T)
    (N : DecoratedCobordism T U), ∃ K, IsComposite M N K)
  (hU : ∀ {S T U : DecoratedSurface r} (M : DecoratedCobordism S T) (N : DecoratedCobordism T U)
    K K', IsComposite M N K → IsComposite M N K' → K.IsDiffeomorphic K')
  (hA : ∀ {R S T U : DecoratedSurface r} (M : DecoratedCobordism R S) (N : DecoratedCobordism S T)
    (L : DecoratedCobordism T U) MN NL K K', IsComposite M N MN → IsComposite MN L K →
      IsComposite N L NL → IsComposite M NL K' → K.IsDiffeomorphic K')
  (hP : IsStatePairing P)
  (hZ : ∀ C : DecoratedCobordism (empty r) (empty r), ∃! z, C.IsZValue z)

include hC hU hA hP hZ in
/-- States with proportional classes act proportionally beside every surface. -/
theorem DecoratedCobordism.actsAs_of_vector_eq_smul {T : DecoratedSurface r}
    {K K' : DecoratedCobordism (empty r) T} {c : ℂ}
    (e : universalSpace.vector (P T) K = c • universalSpace.vector (P T) K') :
    ActsAs P c K K' := fun B W X X' hX hX' ↦ by
  have : IsEmpty (empty r).surface.carrier :=
    inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty 2).carrier)
  have : IsEmpty (empty r).identityCylinder.Carrier := Prod.isEmpty_left
  let L₀ := Relabelling.sumEmpty B (empty r)
  let W' := W.relabel L₀
  obtain ⟨G, hG⟩ := exists_rightFactor_union hC hU hA W' T
  -- the composite is the union of the state of `B` and the state beside it
  have key : ∀ {M : DecoratedCobordism (empty r) T} {Y},
      IsComposite W (B.identityCylinder.disjointSum M) Y →
        universalSpace.vector (P (B.disjointUnion T)) Y =
          universalSpace.vector (P (B.disjointUnion T)) (W'.disjointSum M).changeEmptyIn := by
    intro M Y hY
    have hM : IsComposite (empty r).identityCylinder M M :=
      (isComposite_changeEmptyIn _ rfl M).of_isDiffeomorphic (isDiffeomorphic_refl _)
        (isDiffeomorphic_refl _) (isDiffeomorphic_changeEmptyIn_self M)
    have h₁ := isDisjointUnion_emptyRight (E := empty r) (A := empty r) (B := empty r) W'
      (empty r).identityCylinder rfl
    have h := isComposite_changeEmptyIn_of_isComposite hC hU hA
      (isDiffeomorphic_changeEmptyIn (W'.relabel L₀.symm))
      ((isComposite_identityCylinder W').disjointUnion hM h₁
        (isDisjointUnion_disjointSum B.identityCylinder M) (isDisjointUnion_disjointSum W' M))
    exact hP.vector_eq hU hZ hY (h.of_isDiffeomorphic (isDiffeomorphic_relabel_symm W L₀).symm
      (isDiffeomorphic_refl _) (isDiffeomorphic_refl _))
  rw [key hX, key hX']
  exact hP.vector_eq_smul_of_isComposite hC hA hZ e (hG K _ (isDisjointUnion_disjointSum W' K))
    (hG K' _ (isDisjointUnion_disjointSum W' K'))

namespace IsStatePairing

variable (hI : ∀ (X Y : ColouredTriple r) (x : ℂ), X.IsDiffeomorphic Y →
  X.IsExtendedCGPInvariant x → Y.IsExtendedCGPInvariant x)

include hC hU hA hP hZ hI in
/-- **Cutting at a ball of the unit.** A cut of the identity of `Ŝ₀` into a test and any state
gives one into the same test and a ball of the unit. -/
theorem exists_cut_unitBall (hr : ¬ 4 ∣ r)
    {Bu : DecoratedCobordism (empty r) (gradingSphere r 0)} (hBu : Bu.IsUnitBall)
    {Bc : DecoratedCobordism (empty r) (gradingSphere r 0)}
    {Bd : DecoratedCobordism (gradingSphere r 0) (empty r)}
    (hcut : ∃ (N : DecoratedCobordism (gradingSphere r 0) (gradingSphere r 0)) (c : ℂ),
      c ≠ 0 ∧ IsComposite Bd Bc N ∧ ActsAs P c (gradingSphere r 0).identityCylinder N) :
    ∃ (N : DecoratedCobordism (gradingSphere r 0) (gradingSphere r 0)) (c : ℂ),
      c ≠ 0 ∧ IsComposite Bd Bu N ∧ ActsAs P c (gradingSphere r 0).identityCylinder N := by
  have hmem := (span_vector_eq_top_of_cut hC hU hA hP hZ hI hcut).ge
    (Submodule.mem_top (x := universalSpace.vector (P (gradingSphere r 0)) Bu))
  obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.1 hmem
  have hk0 : k ≠ 0 := fun h ↦ by
    obtain ⟨C, z, hz, hC', hzv⟩ := DoubledBall.exists_isComposite_cap r hr hBu
    refine hz ((hZ C).unique hzv ?_)
    have hv := (hP _ (DoubledBall.cap r) Bu).2 C hC'
    rwa [← universalSpace.evaluate_vector (Z := P _) (DoubledBall.cap r) Bu, ← hk, h, zero_smul,
      map_zero] at hv
  obtain ⟨N, c, hc, hN, hact⟩ := hcut
  obtain ⟨N', hN'⟩ := hC Bd Bu
  refine ⟨N', c * k⁻¹, mul_ne_zero hc (inv_ne_zero hk0), hN', hact.trans hC ?_⟩
  exact ((actsAs_of_vector_eq_smul hC hU hA hP hZ hk.symm).comp_left hC hU hA hP hZ hN' hN).symm
    hk0

include hC hU hA hP hZ hI in
/-- **Cutting with the cap.** A cut of the identity of `Ŝ₀` into a test and a ball of the unit
gives one into the cap and the ball. -/
theorem exists_cut_cap (hr : ¬ 4 ∣ r)
    {Bu : DecoratedCobordism (empty r) (gradingSphere r 0)} (hBu : Bu.IsUnitBall)
    {Bd : DecoratedCobordism (gradingSphere r 0) (empty r)}
    (hcut : ∃ (N : DecoratedCobordism (gradingSphere r 0) (gradingSphere r 0)) (c : ℂ),
      c ≠ 0 ∧ IsComposite Bd Bu N ∧ ActsAs P c (gradingSphere r 0).identityCylinder N) :
    ∃ (N : DecoratedCobordism (gradingSphere r 0) (gradingSphere r 0)) (c : ℂ),
      c ≠ 0 ∧ IsComposite (DoubledBall.cap r) Bu N ∧
        ActsAs P c (gradingSphere r 0).identityCylinder N := by
  have hmem := span_vector_eq_top_of_cut hC hU hA hP hZ hI hcut
  obtain ⟨N, c, hc, hN, hact⟩ := hcut
  obtain ⟨C, z, hz, hC', hzv⟩ := DoubledBall.exists_isComposite_cap r hr hBu
  obtain ⟨V, hV⟩ := hC C Bu
  obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.1
    (hmem.ge (Submodule.mem_top (x := universalSpace.vector (P (gradingSphere r 0)) V)))
  -- the closed piece twice has a value other than zero
  have hk0 : k ≠ 0 := fun h ↦ by
    obtain ⟨K, hK⟩ := hC V (DoubledBall.cap r)
    have h₁ := (hP _ (DoubledBall.cap r) V).2 K hK
    rw [← universalSpace.evaluate_vector (Z := P _) (DoubledBall.cap r) V, ← hk, h, zero_smul,
      map_zero] at h₁
    exact mul_ne_zero hz hz ((hZ K).unique (IsZValue.mul_of_isComposite hI hzv hzv
      (hV.assoc hC hA hK hC')) h₁)
  -- the cap followed by the ball acts as that multiple of the identity
  obtain ⟨L, hL'⟩ := hC (DoubledBall.cap r) Bu
  obtain ⟨F, hF⟩ := hC N (DoubledBall.cap r)
  have e₁ : ActsAs P c (DoubledBall.cap r) F := hact.comp_right hC hU hA hP hZ
    (isComposite_identityCylinder_left _) hF
  obtain ⟨L₁, hL₁⟩ := hC F Bu
  have e₂ : ActsAs P c L L₁ := e₁.comp_right hC hU hA hP hZ hL' hL₁
  have e₃ : ActsAs P k L₁ N :=
    (actsAs_of_vector_eq_smul hC hU hA hP hZ hk.symm).comp_left hC hU hA hP hZ
      ((hN.assoc hC hA hF hC').assoc hC hA hL₁ hV) hN
  refine ⟨L, k⁻¹, inv_ne_zero hk0, hL', ?_⟩
  have e₄ := ((e₂.trans hC e₃).trans hC (hact.symm hc)).symm
    (mul_ne_zero (mul_ne_zero hc hk0) (inv_ne_zero hc))
  rwa [mul_right_comm, mul_inv_cancel₀ hc, one_mul] at e₄

end IsStatePairing

end Canon

end
