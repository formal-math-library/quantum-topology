import Canon.Other.Proofs.Lemmas.StableHomotopy.CellBoundary
import Canon.Other.Proofs.Lemmas.Topology.ConeCells

/-!
# A cell whose multiple is a combination of loops of the cone

If loops of the cone on a wedge of spheres have, at the centre of each cell, degrees adding up to
`e` at one cell and to zero at the others, then the boundary of the sum of their classes is `e`
times the sphere of that cell, so `e` times the class of its attaching loop vanishes in the stable
homotopy of the target.

## Main statements

* `Canon.StableHomotopy.zsmul_attaching_eq_zero_of_degrees`
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open scoped unitInterval Topology
open CategoryTheory Spectrum Topology.Homotopy
open LinkHomology CubeLoop

variable {R : Type} {q : ℕ}

/-- The sphere of one cell as a loop of the wedge. -/
def wedgeCellLoop (α : R) : Ω^ (Fin q) (sphereWedge q R) SphereWedge.base :=
  ⟨⟨SphereWedge.mk α, SphereWedge.continuous_mk α⟩, fun _ hy => SphereWedge.mk_eq_base hy⟩

/-- The identity of a sphere represents the class of the spheres. -/
theorem mk_identityLoop_eq {j : ℤ} {n : ℕ} (h₁ : (n : ℤ) = n + j)
    (h₂ : ((0 : ℕ) : ℤ) = (0 : ℕ) + j) :
    (StableHomotopyGroup.mk ⟨n, n, h₁, identityLoop n⟩ : sphereSpectrum.StableHomotopyGroup j) =
      StableHomotopyGroup.mk ⟨0, 0, h₂, (sphereRepresentative 0).loop⟩ := by
  obtain rfl : j = 0 := by omega
  have e := StableHomotopyGroup.mk_suspendIter n (sphereRepresentative 0)
  rw [suspendIter_sphereRepresentative, Nat.zero_add] at e
  exact e

open scoped Classical in
/-- The coordinates of the sphere of one cell. -/
theorem wedgeCoordinate_wedgeCellLoop (r α : R) {k : ℤ} (h : (q : ℤ) = k) :
    cellSphereEquiv q k (stableHomotopyMap (CellWedge.cellProjection (fun _ : R => 0) (fun _ => q) r)
        k (wedgeSuspensionEquiv R q k (suspensionClass (wedgeCellLoop α) h))) =
      if α = r then StableHomotopyGroup.mk ⟨0, 0, by omega, (sphereRepresentative 0).loop⟩
      else 0 := by
  let G := CellWedge.cellProjection (fun _ : R => 0) (fun _ => q) r
  have hv : ∀ w : Fin q → I, (cellSphereMap q).app 0 (G.app 0 ((wedgeSuspensionMap R q).app 0
      (levelZero _ _ (SphereWedge.mk α w)))) =
      if α = r then (SphereWedge.mk () w : SphereWedge q Unit) else SphereWedge.base := fun w => by
    show (cellSphereMap q).app 0 (G.app 0 (CellWedge.mk α 0 (Nat.zero_add 0) (joinCube _ w))) = _
    rw [show G.app 0 (CellWedge.mk α 0 (Nat.zero_add 0) (joinCube _ w)) =
      suspendLoopIter (mapLoop G (CellWedge.cellLoop _ _ α)) 0 (joinCube _ w) from
        CellWedge.app_mk G α 0 _]
    have e : ∀ i : Fin 0 → I, joinCube i w = w := fun u => funext fun i => by
      show Fin.append u w (Fin.cast _ i) = w i
      rw [show Fin.cast (Nat.add_comm q 0) i = Fin.natAdd 0 i from Fin.ext (Nat.zero_add _).symm,
        Fin.append_right]
    unfold G
    rw [CellWedge.cellProjection, CellWedge.mapLoop_cellDesc, e]
    by_cases hα : α = r
    · subst hα
      rw [dif_pos rfl, if_pos rfl, CellWedge.suspendLoopIter_cellLoop]
      exact (cellSphereMap_mk q 0 0 (Nat.zero_add 0) w).trans
        (congrArg (SphereWedge.mk ()) (funext fun i => congrArg w (Fin.ext rfl)))
    · rw [dif_neg hα, if_neg hα, Spectrum.suspendLoopIter_const]
      rfl
  have hv' : ∀ w, (cellSphereMap q).app 0 (G.app 0 ((wedgeSuspensionMap R q).app 0
      (levelZero _ _ (SphereWedge.mk α w)))) =
      ((if α = r then identityLoop q else GenLoop.const : Ω^ (Fin q) (SphereWedge q Unit)
        SphereWedge.base) w) := fun w => by
    rw [hv]
    split_ifs <;> rfl
  refine Eq.trans (congrArg (fun l => StableHomotopyGroup.mk (⟨q + 0, q, by omega, l⟩ :
    sphereSpectrum.Representative (k - q))) (GenLoop.ext _ _ hv')) ?_
  split_ifs
  · exact mk_identityLoop_eq _ _
  · exact mk_const_eq _ _

variable {X : TopCat.{0}} {x₀ : X}

/-- A multiple that kills the class of a loop in one form of the degree kills it in every form. -/
theorem zsmul_suspensionClass_eq_zero_congr {m : ℕ} {k k' : ℤ} {g : Ω^ (Fin m) X x₀}
    (h : (m : ℤ) = k) (h' : (m : ℤ) = k') {e : ℤ} (he : e • suspensionClass g h = 0) :
    e • suspensionClass g h' = 0 := by
  subst h
  subst h'
  exact he

/-- Loops of a cone whose degrees at the centres of the cells add up to `e` at the cell `α` and
to zero at the others kill, with the multiple `e`, the attaching loop of `α`. -/
theorem zsmul_attaching_eq_zero_of_degrees {M : ℕ} {φ : C(sphereWedge (M + 1) R, X)}
    (hφ : φ SphereWedge.base = x₀) (α : R) (e : ℤ) {ι : Type} (s : Finset ι) (c : ι → ℤ)
    (G : ι → Ω^ (Fin (M + 2)) (coneSpace φ SphereWedge.base x₀) (coneBase φ SphereWedge.base x₀))
    (hα : IsNullAway {centre (M + 2)}
      ((∑ i ∈ s, c i • loopChain (MappingCone.cellCollapseLoop φ x₀ α (G i))) -
        e • loopChain (identityLoop (M + 2))))
    (hne : ∀ r, r ≠ α → IsNullAway {centre (M + 2)}
      (∑ i ∈ s, c i • loopChain (MappingCone.cellCollapseLoop φ x₀ r (G i)))) :
    e • suspensionClass (k := ((M + 1 : ℕ) : ℤ))
      (⟨φ.comp (wedgeCellLoop α).1,
        fun y hy => (congrArg φ ((wedgeCellLoop α).2 y hy)).trans hφ⟩ : Ω^ (Fin (M + 1)) X x₀)
      rfl = 0 := by
  classical
  let k : ℤ := ((M + 2 : ℕ) : ℤ)
  have hk : ((M + 1 : ℕ) : ℤ) = k - ((1 : ℕ) : ℤ) := by simp only [k]; push_cast; omega
  let H : AddSubgroup (singularChains (SphereWedge (M + 2) Unit) (M + 2)) :=
    { carrier := {z | IsNullAway {centre (M + 2)} z}
      zero_mem' := isNullAway_of_mem (zero_mem _)
      add_mem' := IsNullAway.add
      neg_mem' := IsNullAway.neg }
  let cls := QuotientAddGroup.mk' H
  choose d hd using fun (r : R) (i : ι) =>
    exists_degree (M := M + 1) (MappingCone.cellCollapseLoop φ x₀ r (G i))
  have hsum : ∀ r, (∑ i ∈ s, c i * d r i) = if α = r then e else 0 := fun r => by
    refine sub_eq_zero.1 (eq_zero_of_isNullAway (N := M + 2) ?_)
    have hl : ∀ i, cls (loopChain (MappingCone.cellCollapseLoop φ x₀ r (G i))) =
        d r i • cls (loopChain (identityLoop (M + 2))) := fun i =>
      (QuotientAddGroup.eq_iff_sub_mem.2 (hd r i).2).trans (map_zsmul cls _ _)
    have h0 : cls (∑ i ∈ s, c i • loopChain (MappingCone.cellCollapseLoop φ x₀ r (G i))) =
        (if α = r then e else 0) • cls (loopChain (identityLoop (M + 2))) := by
      by_cases hr : α = r
      · subst hr
        rw [if_pos rfl, ← map_zsmul]
        exact QuotientAddGroup.eq_iff_sub_mem.2 hα
      · rw [if_neg hr, zero_zsmul]
        exact (QuotientAddGroup.eq_zero_iff _).2 (hne r (Ne.symm hr))
    simp only [map_sum, map_zsmul, hl, ← mul_zsmul, ← Finset.sum_smul] at h0
    refine (QuotientAddGroup.eq_zero_iff _).1 (?_ : cls _ = 0)
    rw [map_zsmul, sub_zsmul, h0, add_neg_cancel]
  let g := ∑ i ∈ s, c i • suspensionClass (G i) (k := k) rfl
  let β := e • suspensionClass (wedgeCellLoop (q := M + 1) α) hk
  have hg : coneBoundary φ hφ k g = β := by
    refine sub_eq_zero.1 ((wedgeSuspensionEquiv R (M + 1) _).map_eq_zero_iff.1
      (CellWedge.eq_zero_of_cellProjection fun r =>
        (cellSphereEquiv (M + 1) (k - ((1 : ℕ) : ℤ))).map_eq_zero_iff.1 ?_))
    let P := ((cellSphereEquiv (M + 1) (k - ((1 : ℕ) : ℤ))).toAddMonoidHom.comp
      (stableHomotopyHom (CellWedge.cellProjection (fun _ : R => 0) (fun _ => M + 1) r) _)).comp
        (wedgeSuspensionEquiv R (M + 1) (k - ((1 : ℕ) : ℤ))).toAddMonoidHom
    show P (coneBoundary φ hφ k g - β) = 0
    rw [map_sub]
    have h1 : P (coneBoundary φ hφ k g) = cellCoordinate φ hφ r k g := rfl
    have h2 : P β = e • (if α = r then StableHomotopyGroup.mk
        ⟨0, 0, by omega, (sphereRepresentative 0).loop⟩ else 0) :=
      (map_zsmul P e _).trans (congrArg (e • ·) (wedgeCoordinate_wedgeCellLoop r α hk))
    rw [h1, h2, map_sum]
    simp only [map_zsmul, cellCoordinate_suspensionClass_eq_zsmul hφ r _ _ _ (hd r _).2, ← mul_zsmul,
      ← Finset.sum_smul, hsum]
    split_ifs <;> simp
  have h := (exact_coneBoundary_suspensionMap φ hφ k β).2 ⟨g, hg⟩
  refine zsmul_suspensionClass_eq_zero_congr hk rfl (Eq.trans ?_ h)
  exact (congrArg (e • ·) (stableHomotopyMap_suspensionClass φ hφ (wedgeCellLoop α) hk).symm).trans
    ((stableHomotopyHom (suspensionMap φ hφ) (k - ((1 : ℕ) : ℤ))).map_zsmul
      e (suspensionClass (wedgeCellLoop α) hk)).symm

end StableHomotopy

end Canon

end
