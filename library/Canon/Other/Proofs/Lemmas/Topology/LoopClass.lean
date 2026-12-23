import Canon.Other.Proofs.Lemmas.Topology.HoleSystem
import Canon.Other.Proofs.Lemmas.Topology.Plane.AxisEndLoops

/-!
# Classes of a loop at a base point

The classes at a base point of a loop are conjugate up to inverses, and freely homotopic loops
have the same classes.

## Main results

* `Canon.IsLoopClass.exists_conj`, `Canon.IsLoopClass.conj`
* `Canon.exists_transport_of_periodic`
-/

noncomputable section

open Set
open scoped unitInterval
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient (trans_assoc trans_symm symm_trans refl_trans trans_refl)
open Path.Homotopic.Quotient renaming mk → cls

namespace Canon

variable {X : Type*} [TopologicalSpace X] {x p : X} {z z' : FundamentalGroup X x}
  {m : Quotient p p}

/-- A loop is carried to a loop freely homotopic to it along the track of a point. -/
theorem exists_transport_of_periodic (F : C(ℝ × ℝ, X)) (hF : ∀ u, F (u, 1) = F (u, 0)) {a b : X}
    (ha : F (0, 0) = a) (hb : F (1, 0) = b) (γ : Path a a) (δ : Path b b)
    (hγ : ∀ t : I, γ t = F (0, t)) (hδ : ∀ t : I, δ t = F (1, t)) :
    ∃ s : Quotient a b, cls γ = (s.trans (cls δ)).trans s.symm := by
  let q : Path a b :=
    { toFun := fun u => F ((u : ℝ), 0)
      continuous_toFun := by fun_prop
      source' := by simpa using ha
      target' := by simpa using hb }
  refine ⟨cls q, ?_⟩
  have h := AxisPunctures.square_trans F ha hb ((hF 1).trans hb) ((hF 0).trans ha) q δ γ q
    (fun _ => rfl) hδ hγ (fun t => (hF t).symm)
  rw [h, trans_assoc, trans_symm, trans_refl]

/-- Tying by another path conjugates. -/
theorem exists_fromPath_conj (r r' : Quotient x p) :
    ∃ g : FundamentalGroup X x, FundamentalGroup.fromPath ((r'.trans m).trans r'.symm) =
      g * FundamentalGroup.fromPath ((r.trans m).trans r.symm) * g⁻¹ := by
  induction r using Path.Homotopic.Quotient.ind with | mk r => ?_
  induction r' using Path.Homotopic.Quotient.ind with | mk r' => ?_
  refine ⟨(FundamentalGroup.fromPath ((cls r').trans (cls r).symm))⁻¹, ?_⟩
  rw [inv_inv]
  show _ = ((cls r').trans (cls r).symm).trans
    ((((cls r).trans m).trans (cls r).symm).trans ((cls r').trans (cls r).symm).symm)
  simp only [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans,
    Path.trans_symm, Path.symm_symm]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm, trans_assoc]
  rw [← trans_assoc (cls r).symm (cls r), symm_trans, refl_trans,
    ← trans_assoc (cls r).symm (cls r), symm_trans, refl_trans]

namespace IsLoopClass

/-- Two classes of one loop are conjugate up to inverse. -/
theorem exists_conj (h : IsLoopClass z m) (h' : IsLoopClass z' m) :
    ∃ g, z' = g * z * g⁻¹ ∨ z' = g * z⁻¹ * g⁻¹ := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨r', hr'⟩ := h'
  obtain ⟨g, hg⟩ := exists_fromPath_conj (m := m) r r'
  refine ⟨g, ?_⟩
  rcases hr with hr | hr <;> rcases hr' with hr' | hr'
  · exact .inl (by rw [hr', hg, hr])
  · exact .inr (by rw [← inv_inv z', hr', hg, hr]; group)
  · exact .inr (by rw [hr', hg, hr])
  · exact .inl (by rw [← inv_inv z', hr', hg, ← hr]; group)

/-- A conjugate of a class is a class. -/
theorem conj (h : IsLoopClass z m) (g : FundamentalGroup X x) : IsLoopClass (g * z * g⁻¹) m := by
  obtain ⟨q, rfl⟩ : ∃ q : Path x x, FundamentalGroup.fromPath (cls q) = g := Quotient.exists_rep g
  have e : FundamentalGroup.fundamentalGroupMulEquivOfPath q z =
      FundamentalGroup.fromPath (cls q) * z * (FundamentalGroup.fromPath (cls q))⁻¹ := by
    rw [FundamentalGroup.mul_def, FundamentalGroup.mul_def, FundamentalGroup.inv_def]
    rfl
  exact e ▸ h.base q

/-- A power of a class is a class of the same power of the loop. -/
theorem zpow (h : IsLoopClass z m) (k : ℤ) :
    IsLoopClass (z ^ k) (FundamentalGroup.toPath ((FundamentalGroup.fromPath m) ^ k)) := by
  obtain ⟨r, hr⟩ := h
  induction r using Path.Homotopic.Quotient.ind with | mk r => ?_
  have e : ∀ a : FundamentalGroup X p, FundamentalGroup.fundamentalGroupMulEquivOfPath r.symm a =
      FundamentalGroup.fromPath (((cls r).trans (FundamentalGroup.toPath a)).trans (cls r).symm) :=
    fun a => by
      show (cls r.symm).symm.trans (Quotient.trans a (cls r.symm)) = _
      rw [← Path.Homotopic.Quotient.mk_symm, Path.symm_symm, trans_assoc]
      rfl
  refine ⟨cls r, ?_⟩
  rw [← e, map_zpow, e, show FundamentalGroup.toPath (FundamentalGroup.fromPath m) = m from rfl]
  exact hr.imp (fun hr => by rw [hr]) fun hr => by rw [← inv_zpow, hr]

/-- A class of a loop is one of a loop running the same way or the reverse way. -/
theorem congr {γ : Path p p} {p' : X} {γ' : Path p' p'} (h : IsLoopClass z (cls γ))
    (he : (∀ t, γ' t = γ t) ∨ ∀ t, γ' t = γ (unitInterval.symm t)) : IsLoopClass z (cls γ') := by
  obtain rfl : p' = p := by rcases he with he | he <;> simpa using he 0
  rcases he with he | he
  · rwa [show γ' = γ from Path.ext (funext he)]
  · refine IsLoopClass.of_symm ?_
    rw [← Path.Homotopic.Quotient.mk_symm,
      show γ'.symm = γ from Path.ext (funext fun t => by simp [he])]
    exact h

/-- A conjugate up to inverse of a class is a class. -/
theorem of_conj (h : IsLoopClass z m) {g : FundamentalGroup X x}
    (hz : z' = g * z * g⁻¹ ∨ z' = g * z⁻¹ * g⁻¹) : IsLoopClass z' m :=
  hz.elim (fun e => e ▸ h.conj g) fun e => e ▸ h.inv.conj g

/-- If one element is a class of two loops, each class of the one is a class of the other. -/
theorem trans_of_common {z₀ : FundamentalGroup X x} (h : IsLoopClass z₀ m) {p' : X}
    {m' : Quotient p' p'} (h' : IsLoopClass z₀ m') (hz : IsLoopClass z m) : IsLoopClass z m' :=
  have ⟨_, hg⟩ := h.exists_conj hz
  h'.of_conj hg

end IsLoopClass

/-- In a path connected space every loop has a class at every point. -/
theorem exists_isLoopClass [PathConnectedSpace X] (x : X) (m : Quotient p p) :
    ∃ z : FundamentalGroup X x, IsLoopClass z m :=
  ⟨_, cls (PathConnectedSpace.somePath x p), .inl rfl⟩

end Canon
