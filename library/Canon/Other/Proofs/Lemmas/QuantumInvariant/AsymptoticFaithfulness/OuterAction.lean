import Canon.Other.Proofs.Lemmas.Knot.TorusClass
import Canon.Other.Proofs.Lemmas.Manifold.BasePointPath

/-!
# The action of self-maps on the fundamental group, up to conjugation

A continuous map of a space to itself induces endomorphisms of the fundamental group at a point,
one for each path back to the point; they differ by conjugations, compose, and depend only on
the homotopy class of the map.

## Main definitions

* `Canon.IsLoopInducedBy`: an endomorphism induced by a self-map along some path.
-/

noncomputable section

open FundamentalGroup

namespace Canon

variable {F : Type*} [TopologicalSpace F] {x y : F} {f g : C(F, F)}
  {θ θ' : FundamentalGroup F x →* FundamentalGroup F x}

/-- The endomorphism of the fundamental group is induced by the map along some path back to the
base point. -/
def IsLoopInducedBy (f : C(F, F)) (θ : FundamentalGroup F x →* FundamentalGroup F x) : Prop :=
  ∃ p : Path (f x) x, ∀ a, θ a = fundamentalGroupMulEquivOfPath p (FundamentalGroup.map f x a)

/-- A path back to the base point gives an induced endomorphism. -/
theorem isLoopInducedBy_of_path (f : C(F, F)) (p : Path (f x) x) :
    IsLoopInducedBy f ((fundamentalGroupMulEquivOfPath p).toMonoidHom.comp
      (FundamentalGroup.map f x)) :=
  ⟨p, fun _ => rfl⟩

/-- A map fixing the base point induces its action on the loops at it. -/
theorem isLoopInducedBy_mapOfEq (f : C(F, F)) (h : f x = x) :
    IsLoopInducedBy f (mapOfEq f h) := by
  have key : ∀ (y : F) (h : y = x) (b : FundamentalGroup F y),
      fundamentalGroupMulEquivOfPath ((Path.refl x).cast h rfl) b =
        Path.Homotopic.Quotient.cast b h.symm h.symm := by
    rintro y rfl b
    rw [Path.cast_rfl_rfl, equivOfPath_refl, Path.Homotopic.Quotient.cast_rfl_rfl]
  exact ⟨(Path.refl x).cast h rfl, fun a => by rw [key _ h, mapOfEq_apply]; rfl⟩

/-- The identity is induced by the identity. -/
theorem isLoopInducedBy_id :
    IsLoopInducedBy (ContinuousMap.id F) (MonoidHom.id (FundamentalGroup F x)) :=
  ⟨Path.refl x, fun a => by
    rw [fundamentalGroup_map_id]; exact (equivOfPath_refl a).symm⟩

namespace IsLoopInducedBy

/-- Two induced endomorphisms differ by a conjugation. -/
theorem exists_conj (h : IsLoopInducedBy f θ) (h' : IsLoopInducedBy f θ') :
    ∃ v, ∀ a, θ' a = v * θ a * v⁻¹ := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨p', hp'⟩ := h'
  refine ⟨fromPath ⟦p.symm.trans p'⟧, fun a => ?_⟩
  rw [hp', hp, ← equivOfPath_loop, equivOfPath_trans, equivOfPath_symm, MulEquiv.symm_apply_apply]

/-- A conjugate of an induced endomorphism is induced. -/
theorem conj (h : IsLoopInducedBy f θ) (v : FundamentalGroup F x) :
    IsLoopInducedBy f ((MulAut.conj v).toMonoidHom.comp θ) := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨l, rfl⟩ := exists_loop v
  exact ⟨p.trans l, fun a => by
    rw [MonoidHom.comp_apply, hp, equivOfPath_trans, equivOfPath_loop]
    rfl⟩

/-- An endomorphism induced by a map that acts by a conjugation can be taken to be the identity. -/
theorem id_of_inner (h : IsLoopInducedBy f θ) {v : FundamentalGroup F x}
    (hv : ∀ a, θ a = v * a * v⁻¹) : IsLoopInducedBy f (MonoidHom.id (FundamentalGroup F x)) := by
  obtain ⟨p, hp⟩ := h.conj v⁻¹
  exact ⟨p, fun a => by
    rw [← hp, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, hv,
      MonoidHom.id_apply]
    group⟩

/-- Composites of maps induce composites. -/
theorem comp (h : IsLoopInducedBy f θ) (h' : IsLoopInducedBy g θ') :
    IsLoopInducedBy (f.comp g) (θ.comp θ') := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨q, hq⟩ := h'
  exact ⟨(q.map f.continuous).trans p, fun a => by
    rw [MonoidHom.comp_apply, hp, hq, map_equivOfPath, fundamentalGroup_map_comp,
      equivOfPath_trans]⟩

/-- Homotopic maps induce the same endomorphisms. -/
theorem of_homotopic (h : IsLoopInducedBy g θ) (hfg : f.Homotopic g) : IsLoopInducedBy f θ := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨q, hq⟩ := exists_mulEquiv_of_homotopic hfg (x := x) rfl rfl
  refine ⟨q.trans p, fun a => ?_⟩
  rw [hp, equivOfPath_trans]
  congr 1
  have := hq a
  simp only [mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl] at this
  exact this.symm

/-- Change of the base point along a path. -/
theorem moveBase (h : IsLoopInducedBy f θ) (q : Path x y) :
    IsLoopInducedBy f (((fundamentalGroupMulEquivOfPath q).toMonoidHom.comp θ).comp
      (fundamentalGroupMulEquivOfPath q).symm.toMonoidHom) := by
  obtain ⟨p, hp⟩ := h
  refine ⟨((q.symm.map f.continuous).trans p).trans q, fun a => ?_⟩
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  rw [hp, ← equivOfPath_symm, map_equivOfPath, equivOfPath_trans, equivOfPath_trans]

/-- An endomorphism induced by a homotopy equivalence is bijective. -/
theorem bijective [PathConnectedSpace F] (h : IsLoopInducedBy f θ)
    (hgf : (g.comp f).Homotopic (ContinuousMap.id F))
    (hfg : (f.comp g).Homotopic (ContinuousMap.id F)) : Function.Bijective θ := by
  let η := (fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath (g x) x)).toMonoidHom.comp
    (FundamentalGroup.map g x)
  have hη : IsLoopInducedBy g η := isLoopInducedBy_of_path g _
  obtain ⟨v, hv⟩ := (h.comp hη).exists_conj (isLoopInducedBy_id.of_homotopic hfg)
  obtain ⟨w, hw⟩ := (hη.comp h).exists_conj (isLoopInducedBy_id.of_homotopic hgf)
  constructor
  · intro a b hab
    have ha := hw a
    have hb := hw b
    simp only [MonoidHom.id_apply, MonoidHom.comp_apply] at ha hb
    rw [ha, hb, hab]
  · intro a
    refine ⟨η (v * a * v⁻¹), ?_⟩
    have := hv (v * a * v⁻¹)
    simp only [MonoidHom.id_apply, MonoidHom.comp_apply] at this
    exact mul_left_cancel (mul_right_cancel this).symm

end IsLoopInducedBy

end Canon
