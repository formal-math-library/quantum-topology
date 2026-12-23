import Canon.TangleGeneral.Local.Proofs.Basic
import Canon.TangleGeneral.Slices.Proofs.Planes
import Canon.TangleGeneral.Slices.Proofs.SlicedLabels
import Canon.TangleGeneral.Slices.Proofs.Suspension

/-!
# Slices of tangles without critical points of the last time

A tangle of dimension `n + 1` without critical points of the last time is cut by a level of the
last time in a tangle of dimension `n`, in one direction less.  The normal planes of the slice,
seen in the larger space, are joined to the base plane by the framing, so the slices are tangles
labelled in the pairs of a plane of the smaller space and such a path.

## Main definitions

* `TangleGeneral.Slices.IsRegular`, `regularSub`: the tangles without critical points of the last
  time.
* `TangleGeneral.Slices.SlicedLabel`, `labelPlane`, `pointLabel`: the labels of slices of tangles
  in the last time, their planes, and the label of the framed point.
-/

open CategoryTheory Opposite HigherBord HigherTangle

noncomputable section

namespace TangleGeneral.Slices

variable {r e n l m : ℕ}

section Regular

variable {k k' : Fin (e + (n + 1)) → ℕ}

/-- A family of bordisms has no critical point of the last time when it is submersive to the last
time and the parameters at each of its points. -/
def IsRegular (σ : PBordSimplex r (n + 1) (e + (n + 1)) k l) : Prop :=
  ∀ x ∈ σ.M, IsSubmersiveOnAt (n + 1 + l) (Total.toAmbient '' σ.M)
    (cutProj r (e + (n + 1)) l (Fin.last (e + n))) (Submodule.prod ⊤ (simplexDirection l))
    x.toAmbient

/-- Pulling back along a map of simplices keeps families without critical points. -/
theorem IsRegular.spatial {σ : PBordSimplex r (n + 1) (e + (n + 1)) k l} (h : IsRegular σ)
    (f : Fin (m + 1) → Fin (l + 1)) : IsRegular (σ.spatial f) := by
  intro x hx
  change IsSubmersiveOnAt _ (Total.toAmbient '' (Total.map f ⁻¹' σ.M)) _ _ _
  rw [← Ambient.map_preimage_image]
  have h' := h _ (hx : Total.map f x ∈ σ.M)
  rw [Total.toAmbient_map] at h'
  refine h'.preimage_linear (Ambient.map r _ f) ?_ ?_ ?_
    fun e' he' => ⟨trivial, ExtSimplex.mem_simplexDirection_of_pushforward f he'.2⟩
  · rw [finrank_ambient, finrank_ambient]; omega
  · intro K hK y
    refine Ambient.exists_map_add f K (fun g hg => ?_) y
    obtain ⟨v, hvK, hv⟩ := hK (0, g) ⟨Submodule.mem_top, hg⟩
    exact ⟨v, hvK, congrArg Prod.snd hv⟩
  · rintro K hK ⟨u, g⟩ ⟨-, hg⟩
    obtain ⟨v, hvK, hv⟩ := hK (u, ExtSimplex.pushforward f g)
      ⟨Submodule.mem_top, ExtSimplex.pushforward_mem_simplexDirection f hg⟩
    refine ⟨(v.1, v.2.1, g), ?_, ?_⟩
    · have : Ambient.map r _ f (v.1, v.2.1, g) = v := by
        rw [Ambient.map_apply]
        simp [← show v.2.2 = ExtSimplex.pushforward f g from congrArg Prod.snd hv]
      rw [this]
      exact hvK
    · exact Prod.ext (show _ = u from congrArg Prod.fst hv) rfl

/-- Selecting intervals keeps families without critical points. -/
theorem IsRegular.reindex {σ : PBordSimplex r (n + 1) (e + (n + 1)) k l} (h : IsRegular σ)
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) : IsRegular (σ.reindex g) := by
  intro x hx
  obtain ⟨W, hWo, hW⟩ := exists_isOpen_ambient_box r fun i => (σ.I i).reindex (g i)
  change IsSubmersiveOnAt _
    (Total.toAmbient '' (σ.M ∩ Prod.snd ⁻¹' boxFamily fun i => (σ.I i).reindex (g i))) _ _ _
  rw [Total.image_inter_box σ.M _ hW]
  exact (h x hx.1).inter_open hWo ((hW x).2 hx.2)

end Regular

variable (r e n) in
/-- **The tangles without critical points of the last time.** -/
def regularSub : Local.Sub (Tang r e (n + 1)) :=
  Local.Sub.ofMem
    (fun {K l} (σ : TangSimplex r e (n + 1) (fun i => (K.unop i).len) l.unop.len) =>
      IsRegular σ.toPBordSimplex)
    (fun f _ h => h.spatial f.unop.toOrderHom)
    (fun a _ _ h => h.reindex fun i => (a.unop i).toOrderHom)

variable (r e n) in
/-- **The labels of slices in the last time**: a plane of the smaller space with a path of planes
of the larger from it to the base plane. -/
abbrev SlicedLabel : Type :=
  SlicedLabels (inclTime r (e + n)) (basePoint r e (n + 1))

variable (r e n) in
/-- The plane of a label of a slice in the last time. -/
abbrev labelPlane : C(SlicedLabel r e n,
    RealGrassmannian (r + e) (EuclideanSpace ℝ (Fin r ⊕ Fin (e + n)))) :=
  slicedPlane _ _

/-- The base plane of the smaller space is that of the larger. -/
theorem includePlane_basePoint :
    includePlane (inclTime r (e + n)) (basePoint r e n) = basePoint r e (n + 1) := by
  refine Subtype.ext (ContinuousLinearMap.IsStarProjection.ext
    (includePlane (inclTime r (e + n)) (basePoint r e n)).2.1 (basePoint r e (n + 1)).2.1 ?_)
  refine (StarProjection.range_map _ _).trans ?_
  change Submodule.map _ (basePlane r e n).starProjection.range =
    (basePlane r e (n + 1)).starProjection.range
  rw [Submodule.range_starProjection, Submodule.range_starProjection]
  apply le_antisymm
  · rintro _ ⟨v, hv, rfl⟩ j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · change (inclTime r (e + n) v) (Sum.inr (Fin.last (e + n))) = 0
      simp [inclTime]
    · change (inclTime r (e + n) v) (Sum.inr (Fin.natAdd e j).castSucc) = 0
      simp only [inclTime, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inr,
        Fin.snoc_castSucc]
      exact hv j
  · intro w hw
    have hlast : w (Sum.inr (Fin.last (e + n))) = 0 := hw (Fin.last n)
    refine ⟨dropTime w, fun j => ?_, ?_⟩
    · simpa [dropTime] using hw j.castSucc
    · ext i
      rcases i with i | j
      · simp [inclTime, dropTime]
      · refine Fin.lastCases ?_ (fun j => ?_) j
        · simpa [inclTime, dropTime] using hlast.symm
        · simp [inclTime, dropTime]

variable (r e n) in
/-- The label of the framed point: the base plane with the constant path. -/
abbrev pointLabel : SlicedLabel r e n :=
  baseLabel (inclTime r (e + n)) (basePoint r e n) includePlane_basePoint

end TangleGeneral.Slices
