/-
The image of a link cobordism under a diffeomorphism of the slab.
-/
import Canon.Lemmas.Links3.Knot.SurfaceImage

/-!
# The image of a link cobordism under a diffeomorphism

A diffeomorphism `ψ` of `ℝ³ × ℝ` that maps the slab `ℝ³ × [0, 1]` onto itself carries a link
cobordism `S` in the slab to another one, `ψ(S)`.  The links at the two ends of `ψ(S)` are the
images of those of `S`.  If `ψ` fixes every point of the two levels `0` and `1`, then `ψ(S)` has the
ends of `S`.  Cobordisms that are related in this way by a diffeomorphism isotopic to the identity
are the isotopic ones.

## Main definitions

* `Published3.CarriesEnds ψ L₀ L₁ L₀' L₁'`: the diffeomorphism `ψ` of the slab carries the oriented
  links `L₀` and `L₁` at its two ends to `L₀'` and `L₁'`.
* `Published3.SurfaceInFourSpace.image`: the image of a link cobordism.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published3

open Knot SurfaceImage

/-- The map `ψ` of `ℝ³ × ℝ` carries the oriented link `L` at the height `a` to the oriented link
`L'` at the same height: it maps the points of `L` onto those of `L'`, and the direction of `L` to
the direction of `L'`. -/
def CarriesLink {n n' : ℕ} (ψ : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ)
    (a : ℝ) (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n') : Prop :=
  ψ '' (L.carrier ×ˢ {a}) = L'.carrier ×ˢ {a} ∧
    ∀ i s j t, ψ (L i s, a) = (L' j t, a) →
      0 < inner ℝ (fderiv ℝ ψ (L i s, a) (deriv (L i) s, 0)).1 (deriv (L' j) t)

variable {n₀ n₁ n₀' n₁' : ℕ}

/-- The diffeomorphism `ψ` of `ℝ³ × ℝ` maps the slab `ℝ³ × [0, 1]` onto itself, and carries the
oriented link `L₀` at its lower end to `L₀'` and the oriented link `L₁` at its upper end to `L₁'`.
-/
def CarriesEnds (ψ : (EuclideanSpace ℝ (Fin 3) × ℝ) ≃ₘ[ℝ] (EuclideanSpace ℝ (Fin 3) × ℝ))
    (L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀)
    (L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁)
    (L₀' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀')
    (L₁' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁') : Prop :=
  (∀ p, 0 ≤ (ψ p).2 ∧ (ψ p).2 ≤ 1 ↔ 0 ≤ p.2 ∧ p.2 ≤ 1) ∧ CarriesLink ψ 0 L₀ L₀' ∧
    CarriesLink ψ 1 L₁ L₁'

variable {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
  {L₀' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀'}
  {L₁' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁'}

/-- The **image `ψ(S)` of a link cobordism** `S` in `ℝ³ × [0, 1]` under a diffeomorphism `ψ` of `ℝ³
× ℝ` that maps the slab `ℝ³ × [0, 1]` onto itself, with the orientation that `ψ` carries over. If
`S` leads from `L₀` to `L₁`, and `ψ` carries `L₀` at the height `0` to `L₀'` and `L₁` at the height
`1` to `L₁'`, then `ψ(S)` leads from `L₀'` to `L₁'`.  A diffeomorphism that fixes the two ends
pointwise gives a cobordism `ψ(S)` between the same links as `S`.

See more: mww-invariants-4-manifolds p.20
See more: mww-invariants-4-manifolds p.21
Convention: the diffeomorphism of the slab is given as one of `ℝ³ × ℝ` and need not preserve the orientation of space; no framings are recorded. -/
def SurfaceInFourSpace.image (S : SurfaceInFourSpace L₀ L₁)
    (ψ : (EuclideanSpace ℝ (Fin 3) × ℝ) ≃ₘ[ℝ] (EuclideanSpace ℝ (Fin 3) × ℝ))
    (h : CarriesEnds ψ L₀ L₁ L₀' L₁') : SurfaceInFourSpace L₀' L₁' where
  surface := ψ '' S.surface
  coframe p := ((S.coframe (ψ.symm p)).1.comp (fderiv ℝ ψ.symm p),
    (S.coframe (ψ.symm p)).2.comp (fderiv ℝ ψ.symm p))
  isCompact := S.isCompact.image ψ.continuous
  subset_slab := by
    rintro _ ⟨p, hp, rfl⟩
    exact (h.1 p).2 (S.subset_slab hp)
  exists_chart := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨U, φ, hφ, q, hq, h0, rfl⟩ := S.exists_chart p hp
    exact ⟨U, ψ ∘ φ, isHalfPlaneChart_image ψ (height_eq_iff ψ.toHomeomorph h.1) hφ, q, hq, h0,
      rfl⟩
  bottom := mem_image_level_iff zero_ne_one (height_eq_iff ψ.toHomeomorph h.1) S.bottom S.top
    h.2.1.1 h.2.2.1
  top := mem_image_level_iff one_ne_zero
    (fun p => or_comm.trans ((height_eq_iff ψ.toHomeomorph h.1 p).trans or_comm)) S.top S.bottom
    h.2.2.1 h.2.1.1
  bottom_oriented U φ hφ q hq h0 i s hqi := by
    have hl := height_eq_iff ψ.toHomeomorph h.1
    obtain ⟨j, t, hqj, r, hr, he⟩ := exists_edge_of_edge_image L₀ L₀' ψ hl h.2.1.1 h.2.1.2 hφ
      (fun x => (S.bottom x).1) hq h0 hqi
    rw [he]
    exact mul_pos hr (S.bottom_oriented U _ (isHalfPlaneChart_of_image ψ hl hφ) q hq h0 j t hqj)
  top_oriented U φ hφ q hq h0 i s hqi := by
    have hl := height_eq_iff ψ.toHomeomorph h.1
    obtain ⟨j, t, hqj, r, hr, he⟩ := exists_edge_of_edge_image L₁ L₁' ψ hl h.2.2.1 h.2.2.2 hφ
      (fun x => (S.top x).1) hq h0 hqi
    rw [he]
    exact mul_neg_of_pos_of_neg hr
      (S.top_oriented U _ (isHalfPlaneChart_of_image ψ hl hφ) q hq h0 j t hqj)

end Published3
