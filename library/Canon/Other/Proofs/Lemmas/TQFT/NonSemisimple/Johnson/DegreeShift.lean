import Canon.Other.Proofs.Lemmas.Manifold.Relative.PathValue
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.PairCylinder
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.RelabelUnion

/-!
# The shift of a relative class by a relabelling of the first part

A relabelling of a union of a connected surface with a second one that is the identity on the
second changes the values of the class on paths from the base points to fixed points by values of
the class of the first surface on loops.

## Main results

* `Canon.DecoratedSurface.exists_pathValue_shift`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.DecoratedSurface

variable {r : ℕ} [r.AtLeastTwo] {S T : DecoratedSurface r}

/-- To a fixed point there is a path from a base point which with its image makes a path of the
value of a loop in the first part. -/
theorem exists_pathValue_shift [ConnectedSpace S.surface.carrier]
    (L : Relabelling (S.disjointUnion T) (S.disjointUnion T))
    (hl : ∀ x, ∃ x', L.toDiffeomorph.symm (Sum.inl x) = Sum.inl x')
    (hr : ∀ y, L.toDiffeomorph.symm (Sum.inr y) = Sum.inr y)
    {x : (S.disjointUnion T).Punctured} (k : L.punctured x = x) :
    ∃ (b : (S.disjointUnion T).Punctured) (hb : b ∈ (S.disjointUnion T).baseSet) (δ : Path b x)
      (z : singularHomology 1 S.Punctured),
      RelativeCohomologyOne.pathValue (((δ.map L.punctured.continuous).cast rfl k.symm).trans
        δ.symm)
          (L.mapsTo_punctured hb) hb (S.disjointUnion T).omega =
        RelativeCohomologyOne.toHomologyHom S.omega z := by
  obtain ⟨x | y, hx⟩ := x
  · let ι : C(S.Punctured, (S.disjointUnion T).Punctured) :=
      ⟨fun u ↦ ⟨Sum.inl u.1, fun h ↦ u.2 ((S.mem_range_sumPoint T (x := Sum.inl u.1)).1 h)⟩,
        (continuous_inl.comp continuous_subtype_val).subtype_mk _⟩
    have hι : MapsTo ι S.baseSet (S.disjointUnion T).baseSet := fun u hu ↦ by
      show Sum.inl u.1 ∈ range (S.sumBasePoint T)
      rw [range_sumBasePoint]
      exact .inl ⟨u.1, hu, rfl⟩
    have hmap : RelativeCohomologyOne.map ι hι (S.disjointUnion T).omega = S.omega := by
      obtain ⟨g', h', hg', e⟩ := exists_map_omega_inl ι hι
        ⟨Subtype.val, continuous_subtype_val⟩ fun _ ↦ rfl
      exact e.trans (map_omega_of_val g' h' hg')
    have hx' : x ∉ S.points := fun h ↦ hx ((S.mem_range_sumPoint T (x := Sum.inl x)).2 h)
    obtain ⟨i, hi⟩ := S.exists_joinedIn_basePoint hx'
    let x₀ : S.Punctured := ⟨x, hx'⟩
    let b : S.Punctured := ⟨S.basePoint i, hi.target_mem⟩
    let δ : Path b x₀ := hi.joined_subtype.somePath.symm
    let g : C(S.Punctured, S.Punctured) :=
      ⟨fun u ↦ ⟨Sum.elim id (fun _ ↦ b.1) (L.punctured (ι u)).1, fun h ↦ by
          obtain ⟨u', e⟩ := hl u.1
          rw [show (L.punctured (ι u)).1 = Sum.inl u' from e] at h
          refine (L.punctured (ι u)).2 ?_
          rw [show (L.punctured (ι u)).1 = Sum.inl u' from e]
          exact (S.mem_range_sumPoint T (x := Sum.inl u')).2 h⟩,
        ((continuous_id.sumElim (continuous_const (y := b.1))).comp
          (Continuous.subtype_val (L.punctured.continuous.comp ι.continuous))).subtype_mk _⟩
    have hg : ∀ u, ι (g u) = L.punctured (ι u) := fun u ↦ Subtype.ext <| by
      obtain ⟨u', e⟩ := hl u.1
      show Sum.inl (Sum.elim id (fun _ ↦ b.1) (L.punctured (ι u)).1) = _
      rw [show (L.punctured (ι u)).1 = Sum.inl u' from e]
      rfl
    have hgb : g b = b := by
      refine Subtype.ext (S.subsingleton_range_basePoint ?_ ⟨i, rfl⟩)
      have h : (ι (g b)).1 ∈ range (S.sumBasePoint T) := by
        rw [hg]
        exact L.mapsTo_punctured (hι (show b ∈ S.baseSet from ⟨i, rfl⟩))
      rw [range_sumBasePoint] at h
      rcases h with ⟨w, hw, e⟩ | ⟨w, -, e⟩
      · exact Sum.inl_injective e ▸ hw
      · exact absurd e (fun e ↦ Sum.inr_ne_inl e)
    have hgx : g x₀ = x₀ := Subtype.ext <| Sum.inl_injective (congrArg Subtype.val
      ((hg x₀).trans k) : Sum.inl (g x₀).1 = Sum.inl x)
    let q : Path b b := ((δ.map g.continuous).cast hgb.symm hgx.symm).trans δ.symm
    have hb : b ∈ S.baseSet := ⟨i, rfl⟩
    refine ⟨ι b, hι hb, δ.map ι.continuous, loopCycleClass q, ?_⟩
    rw [← RelativeCohomologyOne.pathValue_eq_toHomologyHom q hb, ← hmap,
      RelativeCohomologyOne.pathValue_map]
    refine RelativeCohomologyOne.pathValue_congr_apply _ _ _ _ _ _ (fun t ↦ ?_) _
    simp only [q, Path.map_coe, comp_apply, Path.trans_apply]
    split_ifs
    · simp only [Path.cast_coe, Path.map_coe, comp_apply, hg]
    · simp only [Path.symm_apply, comp_apply, Path.map_coe]
  · let ι : C(T.Punctured, (S.disjointUnion T).Punctured) :=
      ⟨fun u ↦ ⟨Sum.inr u.1, fun h ↦ u.2 ((S.mem_range_sumPoint T (x := Sum.inr u.1)).1 h)⟩,
        (continuous_inr.comp continuous_subtype_val).subtype_mk _⟩
    have hy : y ∉ T.points := fun h ↦ hx ((S.mem_range_sumPoint T (x := Sum.inr y)).2 h)
    obtain ⟨i, hi⟩ := T.exists_joinedIn_basePoint hy
    let y₀ : T.Punctured := ⟨y, hy⟩
    let b : T.Punctured := ⟨T.basePoint i, hi.target_mem⟩
    let δ : Path b y₀ := hi.joined_subtype.somePath.symm
    have hb : ι b ∈ (S.disjointUnion T).baseSet := by
      show Sum.inr b.1 ∈ range (S.sumBasePoint T)
      rw [range_sumBasePoint]
      exact .inr ⟨b.1, ⟨i, rfl⟩, rfl⟩
    have hfix : ∀ u, L.punctured (ι u) = ι u := fun u ↦ Subtype.ext (hr u.1)
    refine ⟨ι b, hb, δ.map ι.continuous, 0, ?_⟩
    rw [map_zero, ← RelativeCohomologyOne.pathValue_trans_symm (δ.map ι.continuous) hb
      (S.disjointUnion T).omega]
    refine RelativeCohomologyOne.pathValue_congr_apply _ _ _ _ _ _ (fun t ↦ ?_) _
    simp only [Path.trans_apply]
    split_ifs
    · simp only [Path.cast_coe, Path.map_coe, comp_apply, hfix]
    · rfl

end Canon.DecoratedSurface

end
