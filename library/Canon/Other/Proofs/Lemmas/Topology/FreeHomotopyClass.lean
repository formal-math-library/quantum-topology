import Canon.Other.Proofs.Lemmas.Knot.TorusClass
import Canon.Other.Proofs.Lemmas.Manifold.BasePointPath
import Canon.Other.Proofs.Lemmas.Topology.SpanClass

/-!
# Based classes of freely homotopic closed curves

Freely homotopic closed curves have conjugate classes at any base point, whatever paths lead to
them, and the span classes of a function do not depend on where in the simply connected set their
base point lies.

## Main results

* `Canon.isConj_equivOfPath`
* `Canon.isConj_equivOfPath_curveClass`
* `Canon.equivOfPath_spanClass`
-/

noncomputable section

open Set FundamentalGroup
open Path.Homotopic.Quotient (mk)

namespace Canon

variable {X : Type*} [TopologicalSpace X]

/-- A change of base point along a path, on the class of a loop. -/
theorem equivOfPath_fromPath {a b : X} (p : Path a b) (l : Path a a) :
    fundamentalGroupMulEquivOfPath p (fromPath (mk l)) =
      fromPath (mk (p.symm.trans (l.trans p))) :=
  rfl

/-- A based copy of a loop is its class moved back along the path to it. -/
theorem fromPath_conj_eq_equivOfPath {x y : X} (c : Path x y) (l : Path y y) :
    fromPath (mk ((c.trans l).trans c.symm)) =
      fundamentalGroupMulEquivOfPath c.symm (fromPath (mk l)) := by
  rw [equivOfPath_fromPath, Path.symm_symm]
  simp [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]

/-- A based copy of a closed curve is its class moved back along the path to it. -/
theorem fromPath_conj_eq_equivOfPath_curveClass {γ : C(Circle, X)} {x y : X} (hy : γ 1 = y)
    (c : Path x y) (l : Path y y) (hl : ∀ t, l t = γ (circlePath t)) :
    fromPath (mk ((c.trans l).trans c.symm)) =
      fundamentalGroupMulEquivOfPath (c.cast rfl hy).symm (curveClass γ) := by
  subst hy
  rw [fromPath_conj_eq_equivOfPath]
  congr 1
  refine congrArg fromPath (congrArg mk (Path.ext (funext fun t => ?_)))
  exact hl t

/-- Changes of base point along two paths give conjugate classes. -/
theorem isConj_equivOfPath {a x : X} (c c' : Path a x) (g : FundamentalGroup X a) :
    IsConj (fundamentalGroupMulEquivOfPath c g) (fundamentalGroupMulEquivOfPath c' g) := by
  set h := fundamentalGroupMulEquivOfPath c g with hh
  have hg : g = fundamentalGroupMulEquivOfPath c.symm h := by
    rw [equivOfPath_symm, hh, MulEquiv.symm_apply_apply]
  rw [hg, ← equivOfPath_trans, equivOfPath_loop]
  exact isConj_iff.2 ⟨_, rfl⟩

/-- Freely homotopic closed curves have conjugate classes at any base point. -/
theorem isConj_equivOfPath_curveClass {γ γ' : C(Circle, X)} (h : γ.Homotopic γ') {x : X}
    (c : Path (γ 1) x) (c' : Path (γ' 1) x) :
    IsConj (fundamentalGroupMulEquivOfPath c (curveClass γ))
      (fundamentalGroupMulEquivOfPath c' (curveClass γ')) := by
  obtain ⟨p, hp⟩ := exists_mulEquiv_of_homotopic h (x := (1 : Circle)) rfl rfl
  have e : ∀ δ : C(Circle, X),
      mapOfEq δ (y := δ 1) rfl (fromPath (mk circlePath)) = curveClass δ := fun δ =>
    (mapOfEq_apply _ _ _).trans (Path.Homotopic.Quotient.cast_rfl_rfl _)
  have hp' := hp (fromPath (mk circlePath))
  rw [e, e] at hp'
  rw [← hp', ← equivOfPath_trans]
  exact isConj_equivOfPath c _ _

/-- The span classes at two base points correspond along a path between them in the simply
connected set. -/
theorem equivOfPath_spanClass {R : Set X} (hR : IsSimplyConnected R) {x y : X} (hx : x ∈ R)
    (hy : y ∈ R) (p : Path y x) (hp : range p ⊆ R) {f : C(ℝ, X)} {a b : ℝ} (ha : f a ∈ R)
    (hb : f b ∈ R) :
    fundamentalGroupMulEquivOfPath p (spanClass f hR hy ha hb) = spanClass f hR hx ha hb := by
  rw [spanClass, spanClass, equivOfPath_fromPath]
  refine congrArg fromPath ?_
  set P := (hR.isPathConnected.joinedIn y hy _ ha).somePath
  set Q := (hR.isPathConnected.joinedIn _ hb y hy).somePath
  have hP : range P ⊆ R := range_subset_iff.2 (JoinedIn.somePath_mem _)
  have hQ : range Q ⊆ R := range_subset_iff.2 (JoinedIn.somePath_mem _)
  have h1 : mk (p.symm.trans P) = mk (hR.isPathConnected.joinedIn x hx _ ha).somePath :=
    Path.Homotopic.Quotient.eq.2 (hR.path_homotopic
      (by rw [Path.trans_range, Path.symm_range]; exact union_subset hp hP)
      (range_subset_iff.2 (JoinedIn.somePath_mem _)))
  have h2 : mk (Q.trans p) = mk (hR.isPathConnected.joinedIn _ hb x hx).somePath :=
    Path.Homotopic.Quotient.eq.2 (hR.path_homotopic
      (by rw [Path.trans_range]; exact union_subset hQ hp)
      (range_subset_iff.2 (JoinedIn.somePath_mem _)))
  simp only [Path.Homotopic.Quotient.mk_trans] at h1 h2 ⊢
  rw [← h1, ← h2]
  simp only [Path.Homotopic.Quotient.trans_assoc]

end Canon

end
