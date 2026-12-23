import Canon.Bridge.Proofs.HigherBord.Families.Tangent
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.BlendMap
import Canon.TangleGeneral.Continuous.Proofs.Transport.Coordinates

/-!
# Moved compact pieces without heights

The part with times in a closed set of a family of submanifolds without heights is moved by a
fibrewise diffeomorphism and cut to the box of a grid.  When the moved points over the box come
from the interior of the set of times and the moved tangent spaces surject onto the later times,
this is a family over that grid, whose tangent spaces are the moved ones.

## Main definitions

* `TangleGeneral.Segal.movedPiece J Θ A C`: the moved and cut piece.
* `TangleGeneral.Segal.movedBack Θ`: the point behind a point of it.

## Main results

* `TangleGeneral.Segal.isParamFamilyIn_movedPiece`: it is a family.
* `TangleGeneral.Segal.map_fibreDeriv_movedPiece`: its tangent spaces.
-/

open Set Filter Canon.Bordism HigherBord
open TangleGeneral.Continuous
open scoped Topology ContDiff

noncomputable section

namespace TangleGeneral.Segal

variable {n d : ℕ} {K : Fin d → ℕ} {P : Type} [TopologicalSpace P] {J : ParamGrid K P}
  {Θ : OpenPartialHomeomorph (((Fin 0 → ℝ) × (Fin d → ℝ)) × P) (((Fin 0 → ℝ) × (Fin d → ℝ)) × P)}
  {A : Set (((Fin 0 → ℝ) × (Fin d → ℝ)) × P)} {C : Set (Fin d → ℝ)}

/-- The points of `A` with times in `C`, moved by `Θ` and cut to the box of `J`. -/
def movedPiece (J : ParamGrid K P)
    (Θ : OpenPartialHomeomorph (((Fin 0 → ℝ) × (Fin d → ℝ)) × P)
      (((Fin 0 → ℝ) × (Fin d → ℝ)) × P))
    (A : Set (((Fin 0 → ℝ) × (Fin d → ℝ)) × P)) (C : Set (Fin d → ℝ)) :
    Set (Canon.Bordism.Ambient d × P) :=
  paramIncl 0 '' ({q | (q.1.2, q.2) ∈ J.box} ∩ Θ '' {q ∈ A | q.1.2 ∈ C})

/-- The point behind a point of a moved piece. -/
def movedBack (Θ : OpenPartialHomeomorph (((Fin 0 → ℝ) × (Fin d → ℝ)) × P)
    (((Fin 0 → ℝ) × (Fin d → ℝ)) × P)) (p : Canon.Bordism.Ambient d × P) :
    ((Fin 0 → ℝ) × (Fin d → ℝ)) × P :=
  Θ.symm (projLinear d 0 p.1, p.2)

/-- The box of a grid, among points without heights, is open. -/
theorem isOpen_boxPoints :
    IsOpen {q : ((Fin 0 → ℝ) × (Fin d → ℝ)) × P | (q.1.2, q.2) ∈ J.box} := by
  have h : IsOpen J.box := by
    simp only [ParamGrid.box, mem_Ioo, ofPred_forall]
    exact isOpen_iInter_of_finite fun j ↦
      (isOpen_lt (f := fun q : (Fin d → ℝ) × P ↦ J.lo j 0 q.2) (g := fun q ↦ q.1 j)
        (by fun_prop) (by fun_prop)).inter
      (isOpen_lt (f := fun q : (Fin d → ℝ) × P ↦ q.1 j) (g := fun q ↦ J.hi j _ q.2)
        (by fun_prop) (by fun_prop))
  exact h.preimage (by fun_prop)

omit [TopologicalSpace P] in
/-- The inclusion without heights is injective. -/
theorem paramIncl_zero_injective :
    Function.Injective
      (paramIncl 0 : ((Fin 0 → ℝ) × (Fin d → ℝ)) × P → Canon.Bordism.Ambient d × P) :=
  fun q q' h ↦ by
    rw [paramIncl_eq, paramIncl_eq, Prod.ext_iff] at h
    exact Prod.ext ((Function.LeftInverse.injective projLinear_inclLinear) h.1) h.2

/-- The points of a moved piece, without heights. -/
theorem paramIncl_preimage_movedPiece :
    paramIncl 0 ⁻¹' movedPiece J Θ A C =
      {q | (q.1.2, q.2) ∈ J.box} ∩ Θ '' {q ∈ A | q.1.2 ∈ C} :=
  paramIncl_zero_injective.preimage_image _

/-- A moved piece has no heights. -/
theorem eq_zero_of_mem_movedPiece :
    ∀ p ∈ movedPiece J Θ A C, ∀ j, 0 ≤ j → p.1.1 j = 0 := by
  rintro _ ⟨q, -, rfl⟩ j -
  simp [paramIncl]

/-- The point behind a point of a moved piece is in the piece and is moved to it. -/
theorem movedBack_mem (hsrc : {q ∈ A | q.1.2 ∈ C} ⊆ Θ.source) {p : Canon.Bordism.Ambient d × P}
    (hp : p ∈ movedPiece J Θ A C) :
    (movedBack Θ p ∈ A ∧ (movedBack Θ p).1.2 ∈ C) ∧
      ((Θ (movedBack Θ p)).1.2, (Θ (movedBack Θ p)).2) ∈ J.box ∧
      paramIncl 0 (Θ (movedBack Θ p)) = p := by
  obtain ⟨_, ⟨hb, q, hq, rfl⟩, rfl⟩ := hp
  have h : movedBack Θ (paramIncl 0 (Θ q)) = q := by
    rw [movedBack, paramIncl_eq, projLinear_inclLinear, Prod.mk.eta, Θ.left_inv (hsrc hq)]
  rw [h]
  exact ⟨hq, hb, rfl⟩

/-- The point behind depends continuously on the point of a moved piece. -/
theorem continuous_movedBack (hsrc : {q ∈ A | q.1.2 ∈ C} ⊆ Θ.source) :
    ContinuousOn (movedBack Θ) (movedPiece J Θ A C) := by
  refine Θ.continuousOn_symm.comp
    (((projLinear d 0).continuous.comp continuous_fst).prodMk continuous_snd).continuousOn
    fun p hp ↦ ?_
  obtain ⟨_, ⟨-, q, hq, rfl⟩, rfl⟩ := hp
  rw [paramIncl_eq, projLinear_inclLinear, Prod.mk.eta]
  exact Θ.map_source (hsrc hq)

variable (hA : IsFibrewiseSubmanifold n A) (hsnd : ∀ q ∈ Θ.source, (Θ q).2 = q.2)
  (hs : IsSmoothAlongFibres (fun q ↦ (Θ q).1) Θ.source)
  (hs' : IsSmoothAlongFibres (fun q ↦ (Θ.symm q).1) Θ.target)
  (hsrc : {q ∈ A | q.1.2 ∈ C} ⊆ Θ.source)
  (hint : ∀ q ∈ A, q.1.2 ∈ C → ((Θ q).1.2, (Θ q).2) ∈ J.box → q.1.2 ∈ interior C)

include hA hsnd hs hs' hsrc hint in
/-- A moved piece is a fibrewise submanifold. -/
theorem isFibrewiseSubmanifold_movedPiece :
    IsFibrewiseSubmanifold n (paramIncl 0 ⁻¹' movedPiece J Θ A C) := by
  rw [paramIncl_preimage_movedPiece]
  let Θ' := Θ.restrOpen _ ((isOpen_interior (s := C)).preimage (by fun_prop :
    Continuous fun q : ((Fin 0 → ℝ) × (Fin d → ℝ)) × P ↦ q.1.2))
  have himage : IsFibrewiseSubmanifold n (Θ' '' (A ∩ Θ'.source)) :=
    hA.image_inter_source Θ' (fun q hq ↦ hsnd q hq.1) (hs.mono inter_subset_left)
      (hs'.mono inter_subset_left)
  set W : Set (((Fin 0 → ℝ) × (Fin d → ℝ)) × P) := {q | (q.1.2, q.2) ∈ J.box}
  have hloc : ∀ q ∈ W, (q ∈ W ∩ Θ '' {q ∈ A | q.1.2 ∈ C} ↔ q ∈ Θ' '' (A ∩ Θ'.source)) :=
    fun q hq ↦ ⟨fun ⟨_, x, hx, hxq⟩ ↦ ⟨x, ⟨hx.1, hsrc hx, hint x hx.1 hx.2 (hxq ▸ hq)⟩, hxq⟩,
      fun ⟨x, hx, hxq⟩ ↦ ⟨hq, x, ⟨hx.1, interior_subset hx.2.2⟩, hxq⟩⟩
  exact IsFibrewiseSubmanifold.of_local fun q hq ↦
    ⟨_, W, himage, (hloc q hq.1).1 hq, isOpen_boxPoints, hq.1, hloc⟩

include hA hsnd hs hs' hsrc hint in
/-- Over the box the derivative of the move carries the tangent spaces onto those of the moved
piece. -/
theorem map_fibreDeriv_movedPiece {q : ((Fin 0 → ℝ) × (Fin d → ℝ)) × P} (hq : q ∈ A)
    (hqC : q.1.2 ∈ C) (hb : ((Θ q).1.2, (Θ q).2) ∈ J.box)
    (hinj : Function.Injective (fibreDeriv (fun y ↦ (Θ y).1) q)) :
    (Submodule.span ℝ (tangentConeAt ℝ {x | (x, q.2) ∈ A} q.1)).map
        (fibreDeriv (fun y ↦ (Θ y).1) q).toLinearMap =
      Submodule.span ℝ
        (tangentConeAt ℝ {x | (x, q.2) ∈ paramIncl 0 ⁻¹' movedPiece J Θ A C} (Θ q).1) := by
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨u, hu, rfl⟩
    refine Submodule.subset_span ?_
    have hopen : IsOpen (Θ.source ∩ Θ ⁻¹' {z | (z.1.2, z.2) ∈ J.box} ∩
        {z | z.1.2 ∈ interior C}) :=
      (Θ.continuousOn.isOpen_inter_preimage Θ.open_source
        (isOpen_boxPoints)).inter (isOpen_interior.preimage (by fun_prop))
    rw [← tangentConeAt_inter_nhds ((hopen.preimage (Continuous.prodMk_left q.2)).mem_nhds
      ⟨⟨hsrc ⟨hq, hqC⟩, hb⟩, hint q hq hqC hb⟩)] at hu
    refine tangentConeAt_mono ?_
      ((hs.hasFDerivAt (hsrc ⟨hq, hqC⟩)).hasFDerivWithinAt.mapsTo_tangent_cone hu)
    rintro _ ⟨e, ⟨he, ⟨hes, heB⟩, heC⟩, rfl⟩
    change ((Θ (e, q.2)).1, q.2) ∈ paramIncl 0 ⁻¹' movedPiece J Θ A C
    rw [show ((Θ (e, q.2)).1, q.2) = Θ (e, q.2) from Prod.ext rfl (hsnd _ hes).symm,
      paramIncl_preimage_movedPiece]
    exact ⟨heB, (e, q.2), ⟨he, interior_subset heC⟩, rfl⟩
  · rw [← (Submodule.equivMapOfInjective _ hinj _).finrank_eq,
      hA.finrank_span_tangentConeAt (p := q) hq]
    refine ((isFibrewiseSubmanifold_movedPiece hA hsnd hs hs' hsrc hint).finrank_span_tangentConeAt
      (p := ((Θ q).1, q.2)) ?_).symm
    rw [show ((Θ q).1, q.2) = Θ q from Prod.ext rfl (hsnd _ (hsrc ⟨hq, hqC⟩)).symm,
      paramIncl_preimage_movedPiece]
    exact ⟨hb, q, ⟨hq, hqC⟩, rfl⟩

include hA hsnd hs hs' hsrc hint in
/-- A moved compact piece is a family over the grid when the moved tangent spaces surject onto
the later times. -/
theorem isParamFamilyIn_movedPiece [T2Space P] (hK : IsCompact {q ∈ A | q.1.2 ∈ C})
    (hinj : ∀ q ∈ A, q.1.2 ∈ C → Function.Injective (fibreDeriv (fun y ↦ (Θ y).1) q))
    (hsub : ∀ q ∈ A, q.1.2 ∈ C → ((Θ q).1.2, (Θ q).2) ∈ J.box → ∀ j t,
      (Θ q).1.2 j ∈ Icc (J.lo j t q.2) (J.hi j t q.2) → ∀ w : Fin d → ℝ,
        ∃ v ∈ Submodule.span ℝ (tangentConeAt ℝ {x | (x, q.2) ∈ A} q.1),
          ∀ j', j ≤ j' → (fibreDeriv (fun y ↦ (Θ y).1) q v).2 j' = w j') :
    IsParamFamilyIn n 0 J (movedPiece J Θ A C) := by
  refine
    { mem_box := ?_, eq_zero := eq_zero_of_mem_movedPiece
      isFibrewiseSubmanifold := isFibrewiseSubmanifold_movedPiece hA hsnd hs hs' hsrc hint
      isClosed := fun p hp hb ↦ ?_
      bounded := ?_
      submersive := ?_ }
  · rintro _ ⟨q, hq, rfl⟩
    exact hq.1
  · obtain ⟨q, hq, rfl⟩ := closure_minimal (image_mono inter_subset_right)
      ((hK.image_of_continuousOn (Θ.continuousOn.mono hsrc)).image
        (continuous_paramIncl 0)).isClosed hp
    exact ⟨q, ⟨hb, hq⟩, rfl⟩
  · refine (Bornology.isBounded_singleton (x := (0 : ℕ → ℝ))).subset ?_
    rintro _ ⟨p, hp, rfl⟩
    exact funext fun j ↦ eq_zero_of_mem_movedPiece p hp j (Nat.zero_le j)
  · rintro _ ⟨_, ⟨hb, q, hq, rfl⟩, rfl⟩ j t ht w
    have hq2 := hsnd q (hsrc hq)
    obtain ⟨v, hv, hvw⟩ := hsub q hq.1 hq.2 hb j t
      (by simpa [paramIncl, hq2] using ht) w
    refine ⟨inclLinear d 0 (fibreDeriv (fun y ↦ (Θ y).1) q v), ?_, hvw⟩
    rw [paramTangent_paramIncl eq_zero_of_mem_movedPiece, hq2,
      ← map_fibreDeriv_movedPiece hA hsnd hs hs' hsrc hint hq.1 hq.2 hb (hinj q hq.1 hq.2)]
    exact Submodule.mem_map_of_mem (Submodule.mem_map_of_mem hv)

end TangleGeneral.Segal
