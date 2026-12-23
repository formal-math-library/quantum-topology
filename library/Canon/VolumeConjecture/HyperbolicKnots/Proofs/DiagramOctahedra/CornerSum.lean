import Canon.VolumeConjecture.HyperbolicKnots.Proofs.CornerCount.Cocycle
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.DiagramOctahedra.Gluing

/-!
# The corners of an octahedron of a diagram

The sum over the corners at the ends of the axis of the octahedron of a crossing is the change of
one coordinate of the point below the diagram along the overcrossing strand.

## Main results

* `KashaevVolumeConjecture.DiagramOctahedra.cornerSum_crossing`
* `KashaevVolumeConjecture.DiagramOctahedra.sum_cornerSum_rot`
-/

noncomputable section

open Diagram Knot

namespace KashaevVolumeConjecture.DiagramOctahedra

open CornerCount

variable {G X R : Type*} [Group G] [MulAction G X] [CommRing R] {F : X} {q : X → R × R}

/-- A tetrahedron whose two corners in the orbit agree has the value zero. -/
theorem cornerSum_eq_zero_of_eq {x y : X} (hx : ∀ δ : G, δ • F ≠ x) (hy : ∀ δ : G, δ • F ≠ y)
    (C : X) : cornerSum G F q ![x, y, C, C] = 0 := by
  have h : ∀ u v, cornerValue G F q C u v C = 0 := fun u v => dif_neg fun h => h.2.2.2 rfl
  show cornerValue G F q x y C C - cornerValue G F q y x C C + cornerValue G F q C x y C -
    cornerValue G F q C x y C = 0
  rw [cornerValue_of_forall_ne hx, cornerValue_of_forall_ne hy, h, sub_self, add_zero, sub_zero]

/-- **The corners of an octahedron.** Let `M` and `N` act at the ends of the axis as translations by
`(1, 0)` and by a multiple of it. -/
theorem cornerSum_crossing (hq : IsTranslated G F q) {α α' M N : G} {a u : X}
    (ha : ∀ δ : G, δ • F ≠ a) (hu : ∀ δ : G, δ • F ≠ u) (hMF : M • α • F = α • F)
    (hM : ∀ y, (∀ δ : G, δ • F ≠ y) → q (α⁻¹ • M • y) = q (α⁻¹ • y) + (1, 0))
    (hN : ∀ y, (∀ δ : G, δ • F ≠ y) → (q (α'⁻¹ • N • y)).2 = (q (α'⁻¹ • y)).2) :
    cornerSum G F q ![a, u, α • F, α' • F] - cornerSum G F q ![a, M⁻¹ • u, α • F, M⁻¹ • α' • F] +
        cornerSum G F q ![a, M⁻¹ • N • u, α • F, M⁻¹ • α' • F] -
        cornerSum G F q ![a, N • u, α • F, α' • F] =
      (q (α⁻¹ • M⁻¹ • N • u)).2 - (q (α⁻¹ • u)).2 := by
  have hmove : ∀ (γ : G) {y : X}, (∀ δ : G, δ • F ≠ y) → ∀ δ : G, δ • F ≠ γ • y :=
    fun γ y h δ e => h (γ⁻¹ * δ) (by rw [mul_smul, e, inv_smul_smul])
  have h1 : ∀ v, cornerSum G F q ![a, M⁻¹ • v, α • F, M⁻¹ • α' • F] =
      cornerSum G F q ![M • a, v, α • F, α' • F] := fun v => by
    rw [← cornerSum_smul hq M ![a, M⁻¹ • v, α • F, M⁻¹ • α' • F]]
    congr 1
    funext i
    fin_cases i <;> simp [hMF]
  have h2 : (q (α⁻¹ • M⁻¹ • N • u)).2 = (q (α⁻¹ • N • u)).2 := by
    have h := hM (M⁻¹ • N • u) (hmove _ (hmove _ hu))
    rw [smul_inv_smul] at h
    rw [h]
    simp
  rw [h1, h1, h2]
  by_cases hC : α • F = α' • F
  · rw [← hC, cornerSum_eq_zero_of_eq ha hu, cornerSum_eq_zero_of_eq (hmove M ha) hu,
      cornerSum_eq_zero_of_eq (hmove M ha) (hmove N hu), cornerSum_eq_zero_of_eq ha (hmove N hu)]
    obtain ⟨p, hp⟩ := hq (α⁻¹ * α') (by rw [mul_smul, ← hC, inv_smul_smul])
    have h3 : ∀ y, (∀ δ : G, δ • F ≠ y) → q (α⁻¹ • y) = q (α'⁻¹ • y) + p := fun y hy => by
      rw [← hp _ fun e => hmove α'⁻¹ hy 1 (by rw [e, one_smul]), mul_smul, smul_inv_smul]
    rw [h3 _ hu, h3 _ (hmove N hu), Prod.snd_add, Prod.snd_add, hN u hu]
    ring
  · rw [cornerSum_smul_smul hq ha hu hC, cornerSum_smul_smul hq (hmove M ha) hu hC,
      cornerSum_smul_smul hq (hmove M ha) (hmove N hu) hC,
      cornerSum_smul_smul hq ha (hmove N hu) hC]
    simp only [triangleForm, hM a ha, hN u hu, Prod.fst_add]
    ring

/-- The four darts of a crossing, from a given one. -/
theorem sum_rot {M : Type*} [AddCommMonoid M] {P : PD} (h : P.Dart → M) (d : P.Dart) :
    ∑ i, h (d.1, i) = h d + h (P.rot d) + h (P.opp d) + h (P.rotPerm.symm d) := by
  obtain ⟨c, i⟩ := d
  have key : ∀ i : ZMod 4, (Finset.univ : Finset (ZMod 4)) = {i, i + 1, i + 2, i - 1} ∧
      i ∉ ({i + 1, i + 2, i - 1} : Finset (ZMod 4)) ∧ i + 1 ∉ ({i + 2, i - 1} : Finset (ZMod 4)) ∧
      i + 2 ∉ ({i - 1} : Finset (ZMod 4)) := by decide
  obtain ⟨h0, h1, h2, h3⟩ := key i
  rw [h0, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3, Finset.sum_singleton,
    ← add_assoc, ← add_assoc]
  rfl

variable {P : PD} {d₀ : P.Dart} {φ : DehnGroup P d₀ →* G} {f : P.Dart → X}

/-- **The corners at a crossing.** Let `d` be an overcrossing dart whose meridian acts at its point
`α • F` as the translation by `(1, 0)`, and let the meridians of the undercrossing strand act at
their points as translations by multiples of it. -/
theorem sum_cornerSum_rot (hq : IsTranslated G F q)
    (hf : ∀ d y, φ (DehnGroup.meridian P d₀ d) • y = y ↔ y = f d) {a b : X}
    (ha : ∀ δ : G, δ • F ≠ a) (hb : ∀ δ : G, δ • F ≠ b) {d : P.Dart} (hd : P.isOver d = true)
    {α α' : G} (hα : α • F = f d) (hα' : α' • F = f (P.rotPerm.symm d))
    (hM : ∀ y, (∀ δ : G, δ • F ≠ y) →
      q (α⁻¹ • φ (DehnGroup.meridian P d₀ d) • y) = q (α⁻¹ • y) + (1, 0))
    (hN : ∀ y, (∀ δ : G, δ • F ≠ y) →
      (q (α'⁻¹ • φ (DehnGroup.meridian P d₀ (P.rotPerm.symm d)) • y)).2 = (q (α'⁻¹ • y)).2) :
    ∑ i, (sign (d.1, i) : R) * cornerSum G F q (vertices φ f a b (d.1, i)) =
      (q (α⁻¹ • φ (DehnGroup.of P d₀ (P.opp d)) • b)).2 -
        (q (α⁻¹ • φ (DehnGroup.of P d₀ d) • b)).2 := by
  have hu : ∀ δ : G, δ • F ≠ φ (DehnGroup.of P d₀ d) • b := fun δ e =>
    hb ((φ (DehnGroup.of P d₀ d))⁻¹ * δ) (by rw [mul_smul, e, inv_smul_smul])
  have h := cornerSum_crossing hq ha hu (by rw [hα, smul_eq hf]) hM hN
  have hp : P.isOver (P.rotPerm.symm d) = false := by rw [isOver_rotPerm_symm, hd]; rfl
  have hr : P.isOver (P.rot d) = false := by rw [PD.isOver_rot_eq_not, hd]; rfl
  have ho : P.isOver (P.opp d) = true := by rw [← P.rot_rot, PD.isOver_rot_eq_not, hr]; rfl
  have hpo : P.rot (P.opp d) = P.rotPerm.symm d := by
    rw [← P.rotPerm.symm_apply_apply (P.rot (P.opp d))]
    exact congrArg _ (by rw [P.rotPerm_apply, P.rot_rot, P.opp_opp])
  have hrp : P.rotPerm.symm (P.opp d) = P.rot d := by rw [← P.rot_rot, rotPerm_symm_rot]
  have hpp : P.rotPerm.symm (P.rotPerm.symm d) = P.opp d := by rw [← hpo, rotPerm_symm_rot]
  -- the regions round the crossing
  have e1 : φ (DehnGroup.of P d₀ (P.rot d)) =
      (φ (DehnGroup.meridian P d₀ d))⁻¹ * φ (DehnGroup.of P d₀ d) := by
    rw [← map_inv, ← map_mul]
    simp [DehnGroup.meridian]
  have e3 : φ (DehnGroup.of P d₀ (P.rotPerm.symm d)) =
      φ (DehnGroup.meridian P d₀ (P.rotPerm.symm d)) * φ (DehnGroup.of P d₀ d) := by
    rw [← map_mul]
    simp [DehnGroup.meridian, rot_rotPerm_symm]
  have e2 : φ (DehnGroup.of P d₀ (P.opp d)) = (φ (DehnGroup.meridian P d₀ d))⁻¹ *
      φ (DehnGroup.of P d₀ (P.rotPerm.symm d)) := by
    rw [← map_inv, ← map_mul, inv_eq_of_mul_eq_one_right (DehnGroup.of_crossing P d₀ hd), P.rot_rot]
    simp [DehnGroup.meridian, hpo]
  have f1 : f (P.rot d) = (φ (DehnGroup.meridian P d₀ d))⁻¹ • f (P.rotPerm.symm d) := by
    have h1 := point_opp_under hf hp
    rwa [← P.rot_rot, rot_rotPerm_symm] at h1
  have v0 : vertices φ f a b d = ![a, φ (DehnGroup.of P d₀ d) • b, α • F, α' • F] := by
    rw [hα, hα']
    simp [vertices, overDart, underDart, hd]
  have v1 : vertices φ f a b (P.rot d) = ![a, (φ (DehnGroup.meridian P d₀ d))⁻¹ •
      φ (DehnGroup.of P d₀ d) • b, α • F, (φ (DehnGroup.meridian P d₀ d))⁻¹ • α' • F] := by
    rw [hα, hα', ← f1, smul_smul, ← e1]
    simp [vertices, overDart, underDart, hr, rotPerm_symm_rot]
  have v2 : vertices φ f a b (P.opp d) = ![a, (φ (DehnGroup.meridian P d₀ d))⁻¹ •
      φ (DehnGroup.meridian P d₀ (P.rotPerm.symm d)) • φ (DehnGroup.of P d₀ d) • b, α • F,
        (φ (DehnGroup.meridian P d₀ d))⁻¹ • α' • F] := by
    rw [hα, hα', ← f1, smul_smul _ (φ (DehnGroup.of P d₀ d)), ← e3, smul_smul, ← e2]
    simp [vertices, overDart, underDart, ho, hrp, point_opp hf hd]
  have v3 : vertices φ f a b (P.rotPerm.symm d) =
      ![a, φ (DehnGroup.meridian P d₀ (P.rotPerm.symm d)) • φ (DehnGroup.of P d₀ d) • b, α • F,
        α' • F] := by
    rw [hα, hα', smul_smul, ← e3]
    simp [vertices, overDart, underDart, hp, hpp, point_opp hf hd]
  rw [sum_rot fun d => (sign d : R) * cornerSum G F q (vertices φ f a b d), v0, v1, v2, v3, e2,
    mul_smul, e3, mul_smul, ← h]
  simp only [sign, hd, hr, ho, hp, cond_true, cond_false, Int.cast_one, Int.cast_neg]
  ring

end KashaevVolumeConjecture.DiagramOctahedra

end
