import Canon.Other.Proofs.Lemmas.Algebra.CompletedExtend
import Canon.Other.Proofs.Lemmas.Algebra.CompletedCongruence
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.AdjointAction
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.ClaspInvariant
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralDual.SquarePairing
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.TwistedRMatrix
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.UniversalR.Existence

/-!
# The clasp element is invariant under the adjoint action

The monodromy `R₂₁ R` commutes with the comultiplication, so its image `c = (S ⊗ id) (R₂₁ R)`
satisfies `(S (a) ▷ ⊗ id) c = (id ⊗ a ▷) c`, stated here for the pairs of functionals.

## Main definitions

* `Canon.FormalQuantumGroup.IsStandardData.claspElement`: the clasp element of `U_ℏ ⊗̂ U_ℏ`.

## Main statements

* `Canon.FormalQuantumGroup.IsStandardData.claspElement_adjoint`: its invariance.
-/

open scoped TensorProduct
open PowerSeries MulOpposite

noncomputable section

namespace Canon.FormalQuantumGroup

variable {I : Type*} {k : Type*} [CommRing k] [Algebra ℚ k] {d : I → kˣ}

/-- The operator `z ↦ S (u₁) z u₂` of a series of the square commutes with multiplications by the
second leg from the left and by the first from the right. -/
theorem cubeLeft_leg13_sandwich {A : Type*} [Ring A] [Algebra k A]
    {ι : Fin 2 → Free I k →ₐ[k] A} (hι : ∀ x y, Commute (ι 0 x) (ι 1 y))
    (u : PowerSeries (⨂[k] _ : Fin 2, Free I k)) (p q : PowerSeries (Free I k))
    (z : PowerSeries A) :
    (cubeLeft d hι (HAdic.leg13 u)).unop (mapAlgHom (ι 1) q * z * mapAlgHom (ι 0) p) =
      mapAlgHom (ι 1) q * (cubeLeft d hι (HAdic.leg13 u)).unop z * mapAlgHom (ι 0) p := by
  have hX : HAdic.leg13 (PowerSeries.X : PowerSeries (⨂[k] _ : Fin 2, Free I k)) =
      PowerSeries.X := mapAlgHom_X _
  have hc : ∀ s t : PowerSeries (Free I k),
      Commute (mapAlgHom (ι 0) s) (mapAlgHom (ι 1) t) := fun s t ↦
    HAdic.commute_of_coeff fun i j ↦ by simpa [mapAlgHom_apply] using hι _ _
  refine squareSeries_ext
    (L := HAdic.applyOpAt ((cubeLeft d hι).comp HAdic.leg13)
      (mapAlgHom (ι 1) q * z * mapAlgHom (ι 0) p))
    (M := LinearMap.mulRight k (mapAlgHom (ι 0) p) ∘ₗ
      LinearMap.mulLeft k (mapAlgHom (ι 1) q) ∘ₗ
        HAdic.applyOpAt ((cubeLeft d hι).comp HAdic.leg13) z)
    (fun x ↦ ?_) (fun x ↦ ?_) (fun x y ↦ ?_) u
  · simp only [HAdic.applyOpAt_apply, AlgHom.comp_apply]
    rw [map_mul HAdic.leg13, hX, cubeLeft_X_mul]
  · simp only [LinearMap.comp_apply, HAdic.applyOpAt_apply, AlgHom.comp_apply,
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
    rw [map_mul HAdic.leg13, hX, cubeLeft_X_mul, ← mul_assoc, (PowerSeries.commute_X _).eq,
      mul_assoc,
      mul_assoc, mul_assoc]
  · simp only [LinearMap.comp_apply, HAdic.applyOpAt_apply, AlgHom.comp_apply,
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
    rw [cubeLeft_leg13_legs, cubeLeft_leg13_legs]
    simp only [mul_assoc]
    rw [(hc p (PowerSeries.C y)).eq, ← mul_assoc, (hc _ q).eq, mul_assoc]

/-- `S ⊗ id` of a product with legs on the right. -/
theorem antipodeFirst_mul_legs (u : PowerSeries (⨂[k] _ : Fin 2, Free I k))
    (p q : PowerSeries (Free I k)) :
    antipodeFirst d (u * (legSeries 0 p * legSeries 1 q)) =
      legSeries 0 (antipodeSeries d p).unop * antipodeFirst d u * legSeries 1 q := by
  rw [antipodeFirst, antipodeFirst, map_mul, map_mul, unop_mul, Module.End.mul_apply,
    cubeLeft_leg13_legs]
  rfl

/-- `S ⊗ id` of a product with legs on the left. -/
theorem antipodeFirst_legs_mul (u : PowerSeries (⨂[k] _ : Fin 2, Free I k))
    (p q : PowerSeries (Free I k)) :
    antipodeFirst d (legSeries 0 p * legSeries 1 q * u) =
      legSeries 1 q * antipodeFirst d u * legSeries 0 (antipodeSeries d p).unop := by
  have e : ∀ v w, antipodeFirst d (v * w) = (cubeLeft d (commute_inLeg (I := I) (k := k))
      (HAdic.leg13 w)).unop (antipodeFirst d v) := fun v w ↦ by
    rw [antipodeFirst, antipodeFirst, map_mul, map_mul, unop_mul, Module.End.mul_apply]
  rw [e, antipodeFirst_legs, (commute_legSeries _ q).eq]
  have h := cubeLeft_leg13_sandwich (d := d) (commute_inLeg (I := I) (k := k)) u
    (antipodeSeries d p).unop q 1
  rw [mul_one] at h
  exact h

variable [Fintype I] [DecidableEq I] {D : CartanDatum I} {w : List I}

/-- The monodromy commutes with the comultiplication modulo the relations. -/
theorem IsStandardData.monodromy_commute (h : IsStandardData D d w)
    (u : PowerSeries (Free I k)) :
    HAdic.flip (rMatrixSeries D d w h) * rMatrixSeries D d w h * HAdic.extend (comul d) u -
      HAdic.extend (comul d) u * (HAdic.flip (rMatrixSeries D d w h) * rMatrixSeries D d w h) ∈
        relationIdeal d D.a 2 := by
  set R := rMatrixSeries D d w h
  set A := HAdic.extend (comul d) u
  have hflip : HAdic.flip A * R - R * A ∈ relationIdeal d D.a 2 := by
    have := HAdic.extend_mul_sub_mul_extend_mem_closedSpan
      (F := HAdic.flip.comp (comul d)) (G := comul d) (R := R)
      (fun x ↦ ((isStandardRMatrix_rMatrixSeries h).isUniversalRMatrix
        h.isFiniteType).flip_comul_mul x) u
    rwa [show HAdic.extend (HAdic.flip.comp (comul d)) u = HAdic.flip A from
      HAdic.extend_map_left _ _ u] at this
  have hflip' : A * HAdic.flip R - HAdic.flip R * HAdic.flip A ∈ relationIdeal d D.a 2 := by
    have := mapAlgHom_placeLegs_mem (⟨![1, 0], by decide⟩ : Fin 2 ↪ Fin 2) hflip
    change HAdic.flip (HAdic.flip A * R - R * A) ∈ _ at this
    rwa [map_sub, map_mul, map_mul, HAdic.flip_flip] at this
  rw [show HAdic.flip R * R * A - A * (HAdic.flip R * R) =
      -(HAdic.flip R * (HAdic.flip A * R - R * A)) -
        (A * HAdic.flip R - HAdic.flip R * HAdic.flip A) * R by
    simp only [mul_sub, sub_mul, mul_assoc]; abel]
  exact sub_mem (neg_mem (TwoSidedIdeal.mul_mem_left _ _ _ hflip))
    (TwoSidedIdeal.mul_mem_right _ _ _ hflip')

/-- The clasp element `c = (S ⊗ id) (R₂₁ R)` in the completed square of `U_ℏ`. -/
def IsStandardData.claspElement (h : IsStandardData D d w) : TensorPower D.a d 2 :=
  tensorMk D.a d
    (antipodeFirst d (HAdic.flip (rMatrixSeries D d w h) * rMatrixSeries D d w h))

/-- The commutation of the monodromy with `Δ (x) = p ⊗ q + r ⊗ s`, seen in the clasp element. -/
theorem IsStandardData.claspElement_legs (h : IsStandardData D d w)
    {u p q r s : PowerSeries (Free I k)}
    (hu : HAdic.extend (comul d) u =
      legSeries 0 p * legSeries 1 q + legSeries 0 r * legSeries 1 s) :
    tensorLeg D.a d 0 (h.antipode (FormalQuantumGroup.mk D.a d p)).unop * h.claspElement *
          tensorLeg D.a d 1 (FormalQuantumGroup.mk D.a d q) +
        tensorLeg D.a d 0 (h.antipode (FormalQuantumGroup.mk D.a d r)).unop * h.claspElement *
          tensorLeg D.a d 1 (FormalQuantumGroup.mk D.a d s) =
      tensorLeg D.a d 1 (FormalQuantumGroup.mk D.a d q) * h.claspElement *
          tensorLeg D.a d 0 (h.antipode (FormalQuantumGroup.mk D.a d p)).unop +
        tensorLeg D.a d 1 (FormalQuantumGroup.mk D.a d s) * h.claspElement *
          tensorLeg D.a d 0 (h.antipode (FormalQuantumGroup.mk D.a d r)).unop := by
  have hm := cubeLeft_mem d h.symmetric (fun _ _ hij ↦ D.a_nonpos hij)
    (mapAlgHom_placeLegs_mem (⟨![0, 2], by decide⟩ : Fin 2 ↪ Fin 3) (h.monodromy_commute u)) 1
  change (cubeLeft d _ (HAdic.leg13 (_ - _))).unop 1 ∈ _ at hm
  rw [map_sub, map_sub, unop_sub, LinearMap.sub_apply] at hm
  change antipodeFirst d _ - antipodeFirst d _ ∈ _ at hm
  rw [hu, mul_add, add_mul, ← antipodeFirstMap_apply, ← antipodeFirstMap_apply, map_add,
    map_add, antipodeFirstMap_apply, antipodeFirstMap_apply, antipodeFirstMap_apply,
    antipodeFirstMap_apply, antipodeFirst_mul_legs, antipodeFirst_mul_legs,
    antipodeFirst_legs_mul, antipodeFirst_legs_mul] at hm
  have := tensorMk_eq_tensorMk_iff.2 hm
  simp only [map_add, map_mul, ← tensorLeg_mk] at this
  exact this

/-- A group-like series in the clasp element. -/
theorem IsStandardData.claspElement_expSeries_H (h : IsStandardData D d w) (i : I) (c : k) :
    tensorLeg D.a d 0 (FormalQuantumGroup.mk D.a d (expSeries (k := k) ((-c) • freeH i))) *
        h.claspElement *
        tensorLeg D.a d 1 (FormalQuantumGroup.mk D.a d (expSeries (k := k) (c • freeH i))) =
      tensorLeg D.a d 1 (FormalQuantumGroup.mk D.a d (expSeries (k := k) (c • freeH i))) *
        h.claspElement *
        tensorLeg D.a d 0 (FormalQuantumGroup.mk D.a d (expSeries (k := k) ((-c) • freeH i))) := by
  have hS : (h.antipode (FormalQuantumGroup.mk D.a d (expSeries (k := k) (c • freeH i)))).unop =
      FormalQuantumGroup.mk D.a d (expSeries (k := k) ((-c) • freeH i)) :=
    antipodeHom_mk_expSeries _ _ (by
      rw [map_smul, antipode_freeH_eq_C, smul_constant, ← op_smul, smul_neg, neg_smul])
  have := h.claspElement_legs (u := expSeries (k := k) (c • freeH i))
    (p := expSeries (k := k) (c • freeH i)) (q := expSeries (k := k) (c • freeH i)) (r := 0)
    (s := 0) (by rw [extend_comul_expSeries_H]; simp)
  simpa [hS] using this

/-- The values of the clasp element at `(f ∘ S (a) ▷, g)` and at `(f, g ∘ a ▷)` agree: it is
invariant under the adjoint action.

This is Habiro–Lê, Lemma 2.19, read on functionals. -/
theorem IsStandardData.claspElement_adjoint (h : IsStandardData D d w)
    (a : FormalQuantumGroup D.a d)
    (f g : FormalQuantumGroup D.a d →ₗ[PowerSeries k] PowerSeries k) :
    squarePairing (f ∘ₗ h.adjoint (h.antipode a).unop) g h.claspElement =
      squarePairing f (g ∘ₗ h.adjoint a) h.claspElement := by
  set c := h.claspElement with hc
  -- the generators
  have hK : ∀ i, FormalQuantumGroup.mk D.a d (kSeries d i (freeH i)) *
      FormalQuantumGroup.mk D.a d (kSeries d i (-freeH i)) = 1 ∧
      FormalQuantumGroup.mk D.a d (kSeries d i (-freeH i)) *
        FormalQuantumGroup.mk D.a d (kSeries d i (freeH i)) = 1 := fun i ↦ by
    rw [← map_mul, ← map_mul, kSeries, kSeries, smul_neg, expSeries_mul_neg, expSeries_neg_mul,
      map_one]
    exact ⟨rfl, rfl⟩
  have hcomm : ∀ i, tensorLeg D.a d 0 (FormalQuantumGroup.mk D.a d (kSeries d i (-freeH i))) * c *
        tensorLeg D.a d 0 (FormalQuantumGroup.mk D.a d (kSeries d i (freeH i))) =
      tensorLeg D.a d 1 (FormalQuantumGroup.mk D.a d (kSeries d i (freeH i))) * c *
        tensorLeg D.a d 1 (FormalQuantumGroup.mk D.a d (kSeries d i (-freeH i))) := fun i ↦ by
    have e := h.claspElement_expSeries_H i (half d i)
    rw [show expSeries (k := k) ((-half d i) • freeH i) = kSeries d i (-freeH i) by
      rw [kSeries, smul_neg, neg_smul], ← kSeries, ← hc] at e
    set L0 := tensorLeg D.a d (0 : Fin 2)
    set L1 := tensorLeg D.a d (1 : Fin 2)
    set u := FormalQuantumGroup.mk D.a d (kSeries d i (freeH i))
    set v := FormalQuantumGroup.mk D.a d (kSeries d i (-freeH i))
    calc L0 v * c * L0 u = L0 v * c * L1 u * L1 v * L0 u := by
          rw [mul_assoc (L0 v * c) (L1 u), ← map_mul, (hK i).1, map_one, mul_one]
      _ = L1 u * c * (L0 v * (L1 v * L0 u)) := by rw [e]; simp only [mul_assoc]
      _ = L1 u * c * L1 v := by
          rw [← (commute_tensorLeg u v).eq, ← mul_assoc (L0 v), ← map_mul, (hK i).2, map_one,
            one_mul]
  let P : FormalQuantumGroup D.a d → Prop := fun b ↦
    ∀ f g : FormalQuantumGroup D.a d →ₗ[PowerSeries k] PowerSeries k,
      squarePairing (f ∘ₗ h.adjoint (h.antipode b).unop) g c =
        squarePairing f (g ∘ₗ h.adjoint b) c
  have hadd : ∀ b b', P b → P b' → P (b + b') := fun b b' hb hb' f g ↦ by
    rw [map_add h.antipode, unop_add, map_add, map_add, LinearMap.comp_add, LinearMap.comp_add,
      squarePairing_add_left, squarePairing_add_right, hb, hb']
  have hmul : ∀ b b', P b → P b' → P (b * b') := fun b b' hb hb' f g ↦ by
    rw [map_mul h.antipode, unop_mul, map_mul, map_mul, Module.End.mul_eq_comp,
      Module.End.mul_eq_comp, ← LinearMap.comp_assoc, ← LinearMap.comp_assoc, hb, hb']
  have hsmul : ∀ (r : PowerSeries k) b, P b → P (r • b) := fun r b hb f g ↦ by
    rw [map_smul h.antipode, unop_smul, map_smul, map_smul, LinearMap.comp_smul,
      LinearMap.comp_smul, squarePairing_smul_left, squarePairing_smul_right, hb]
  have hone : P 1 := fun f g ↦ by
    rw [map_one h.antipode, unop_one, map_one, Module.End.one_eq_id, LinearMap.comp_id,
      LinearMap.comp_id]
  set L0 := tensorLeg D.a d (0 : Fin 2)
  set L1 := tensorLeg D.a d (1 : Fin 2)
  -- the invariance at an element whose two operators are combinations of multiplications
  have hgen : ∀ (b : FormalQuantumGroup D.a d) {u v u' v' p q p' q' : FormalQuantumGroup D.a d},
      (∀ x, h.adjoint (h.antipode b).unop x = u * x * v - u' * x * v') →
      (∀ x, h.adjoint b x = p * x * q - p' * x * q') →
      L0 u * c * L0 v - L0 u' * c * L0 v' = L1 p * c * L1 q - L1 p' * c * L1 q' → P b := by
    intro b u v u' v' p q p' q' hS hA e f g
    have hS' : h.adjoint (h.antipode b).unop =
        LinearMap.mulLeft (PowerSeries k) u ∘ₗ LinearMap.mulRight (PowerSeries k) v -
          LinearMap.mulLeft (PowerSeries k) u' ∘ₗ LinearMap.mulRight (PowerSeries k) v' :=
      LinearMap.ext fun x ↦ by simp [hS, mul_assoc]
    have hA' : h.adjoint b =
        LinearMap.mulLeft (PowerSeries k) p ∘ₗ LinearMap.mulRight (PowerSeries k) q -
          LinearMap.mulLeft (PowerSeries k) p' ∘ₗ LinearMap.mulRight (PowerSeries k) q' :=
      LinearMap.ext fun x ↦ by simp [hA, mul_assoc]
    rw [hS', hA', LinearMap.comp_sub, LinearMap.comp_sub, squarePairing_sub_left,
      squarePairing_sub_right, squarePairing_sandwich_left, squarePairing_sandwich_left,
      squarePairing_sandwich_right, squarePairing_sandwich_right, ← map_sub, ← map_sub, e]
  have hH : ∀ i, P (H D.a d i) := fun i ↦ by
    have hSH : (h.antipode (H D.a d i)).unop = -H D.a d i := antipodeHom_H _ _ i
    have e := h.claspElement_legs (u := PowerSeries.C (freeH i)) (p := PowerSeries.C (freeH i))
      (q := 1) (r := 1) (s := PowerSeries.C (freeH i))
      (by simp [HAdic.extend_apply_C, comul, freeH])
    change L0 (h.antipode (H D.a d i)).unop * c * L1 (FormalQuantumGroup.mk D.a d 1) +
      L0 (h.antipode (FormalQuantumGroup.mk D.a d 1)).unop * c * L1 (H D.a d i) =
        L1 (FormalQuantumGroup.mk D.a d 1) * c * L0 (h.antipode (H D.a d i)).unop +
          L1 (H D.a d i) * c * L0 (h.antipode (FormalQuantumGroup.mk D.a d 1)).unop at e
    simp only [hSH, map_one, unop_one, mul_one, one_mul, map_neg, neg_mul, mul_neg] at e
    refine hgen _ (u := 1) (v := H D.a d i) (u' := H D.a d i) (v' := 1)
      (p := H D.a d i) (q := 1) (p' := 1) (q' := H D.a d i) (fun x ↦ ?_) (fun x ↦ ?_) ?_
    · rw [hSH, map_neg, LinearMap.neg_apply, h.adjoint_H]
      simp
    · rw [h.adjoint_H]; simp
    · simp only [map_one, one_mul, mul_one]
      linear_combination (norm := abel) e
  have hE : ∀ i, P (E D.a d i) := fun i ↦ by
    set s := (h.antipode (E D.a d i)).unop with hs
    set u := FormalQuantumGroup.mk D.a d (kSeries d i (freeH i))
    set v := FormalQuantumGroup.mk D.a d (kSeries d i (-freeH i))
    have hSv : (h.antipode u).unop = v :=
      congrArg (FormalQuantumGroup.mk D.a d) (antipodeSeries_kSeries d i).1
    have e := h.claspElement_legs (u := PowerSeries.C (freeE i)) (p := PowerSeries.C (freeE i))
      (q := 1) (r := kSeries d i (freeH i)) (s := PowerSeries.C (freeE i))
      (by simp [HAdic.extend_apply_C, comul, freeE])
    change L0 s * c * L1 (FormalQuantumGroup.mk D.a d 1) +
      L0 (h.antipode u).unop * c * L1 (E D.a d i) =
        L1 (FormalQuantumGroup.mk D.a d 1) * c * L0 s +
          L1 (E D.a d i) * c * L0 (h.antipode u).unop at e
    simp only [hSv, map_one, mul_one, one_mul] at e
    refine hgen _ (u := s) (v := u) (u' := 1) (v' := s * u)
      (p := E D.a d i) (q := 1) (p' := u) (q' := -s) (fun x ↦ ?_) (fun x ↦ ?_) ?_
    · rw [← hs, h.adjoint_antipode_E]
      simp [sub_mul, mul_assoc, ← hs, u]
    · rw [h.adjoint_E]
      simp [← hs, u, sub_neg_eq_add]
    · have hEs : s = -(v * E D.a d i) := antipodeHom_E _ _ i
      have e' : L0 s * c - c * L0 s = L1 (E D.a d i) * c * L0 v - L0 v * c * L1 (E D.a d i) := by
        linear_combination (norm := abel) e
      have e1 : L0 v * c * L1 (E D.a d i) * L0 u = L0 v * c * L0 u * L1 (E D.a d i) := by
        rw [mul_assoc, ← (commute_tensorLeg u (E D.a d i)).eq, ← mul_assoc]
      calc L0 s * c * L0 u - L0 1 * c * L0 (s * u) = (L0 s * c - c * L0 s) * L0 u := by
            simp [sub_mul, mul_assoc]
        _ = L1 (E D.a d i) * c - L0 v * c * L0 u * L1 (E D.a d i) := by
            rw [e', sub_mul, mul_assoc _ (L0 v), ← map_mul, (hK i).2, map_one, mul_one, e1]
        _ = _ := by
            rw [hcomm i, hEs]
            simp [mul_assoc, u, v, L1]
  have hF : ∀ i, P (F D.a d i) := fun i ↦ by
    set s := (h.antipode (F D.a d i)).unop with hs
    set u := FormalQuantumGroup.mk D.a d (kSeries d i (freeH i))
    set v := FormalQuantumGroup.mk D.a d (kSeries d i (-freeH i))
    have hSu : (h.antipode v).unop = u :=
      congrArg (FormalQuantumGroup.mk D.a d) (antipodeSeries_kSeries d i).2
    have e := h.claspElement_legs (u := PowerSeries.C (freeF i)) (p := PowerSeries.C (freeF i))
      (q := kSeries d i (-freeH i)) (r := 1) (s := PowerSeries.C (freeF i))
      (by simp [HAdic.extend_apply_C, comul, freeF])
    change L0 s * c * L1 v +
      L0 (h.antipode (FormalQuantumGroup.mk D.a d 1)).unop * c * L1 (F D.a d i) =
        L1 v * c * L0 s +
          L1 (F D.a d i) * c * L0 (h.antipode (FormalQuantumGroup.mk D.a d 1)).unop at e
    simp only [map_one, unop_one, mul_one, one_mul] at e
    refine hgen _ (u := s) (v := 1) (u' := u) (v' := v * s)
      (p := F D.a d i) (q := u) (p' := 1) (q' := -s) (fun x ↦ ?_) (fun x ↦ ?_) ?_
    · rw [← hs, h.adjoint_antipode_F]
      simp [mul_assoc, ← hs, u, v]
    · rw [h.adjoint_F]
      simp [← hs, u, sub_neg_eq_add]
    · have hFs : s = -(F D.a d i * u) := antipodeHom_F _ _ i
      have e' : L1 (F D.a d i) * c - c * L1 (F D.a d i) = L0 s * c * L1 v - L1 v * c * L0 s := by
        linear_combination (norm := abel) -e
      have huv : L1 v * L1 u = 1 := by rw [← map_mul, (hK i).2, map_one]
      have hk : L1 v * c * L1 u = L0 u * c * L0 v := by
        have h' := congrArg (fun z ↦ L1 v * L0 u * z * (L0 v * L1 u)) (hcomm i)
        have hvu : L0 u * L0 v = 1 := by rw [← map_mul, (hK i).1, map_one]
        calc L1 v * c * L1 u = L1 v * L0 u * (L0 v * c * L0 u) * (L0 v * L1 u) := by
              simp only [← mul_assoc]
              rw [mul_assoc (L1 v) (L0 u), hvu, mul_one, mul_assoc (L1 v * c) (L0 u), hvu, mul_one]
          _ = _ := h'.trans (by
              rw [← (commute_tensorLeg u v).eq]
              simp only [← mul_assoc]
              rw [mul_assoc (L0 u) (L1 v), huv, mul_one, mul_assoc _ (L1 v) (L0 v),
                ← (commute_tensorLeg v v).eq, ← mul_assoc, mul_assoc _ (L1 v) (L1 u), huv,
                mul_one])
      calc L0 s * c * L0 1 - L0 u * c * L0 (v * s) = L0 s * c - L1 v * c * L1 u * L0 s := by
            rw [hk]; simp [mul_assoc]
        _ = (L0 s * c * L1 v - L1 v * c * L0 s) * L1 u := by
            rw [sub_mul, mul_assoc _ (L1 v) (L1 u), huv, mul_one, mul_assoc _ (L0 s) (L1 u),
              (commute_tensorLeg s u).eq, ← mul_assoc]
        _ = _ := by
            rw [← e', hFs]
            simp [sub_mul, mul_assoc, u, L1]
  have hmk : ∀ x : Free I k, P (FormalQuantumGroup.mk D.a d (PowerSeries.C x)) := fun x ↦ by
    induction x using FreeAlgebra.induction with
    | grade0 r =>
      have e : FormalQuantumGroup.mk D.a d (PowerSeries.C (algebraMap k (Free I k) r)) =
          PowerSeries.C r • (1 : FormalQuantumGroup D.a d) := by
        rw [Algebra.smul_def, mul_one]
        refine congrArg (FormalQuantumGroup.mk D.a d) ?_
        simp [scalarSeries]
      rw [e]
      exact hsmul _ _ hone
    | grade1 g =>
      rcases g with i | i | i
      exacts [hH i, hE i, hF i]
    | mul x y hx hy => rw [map_mul, map_mul]; exact hmul _ _ hx hy
    | add x y hx hy => rw [map_add, map_add]; exact hadd _ _ hx hy
  obtain ⟨u, rfl⟩ := RingCon.mk'_surjective (c := (definingIdeal D.a d).ringCon) a
  change squarePairing (f ∘ₗ h.adjoint (h.antipode (FormalQuantumGroup.mk D.a d u)).unop) g c =
    squarePairing f (g ∘ₗ h.adjoint (FormalQuantumGroup.mk D.a d u)) c
  rw [← sub_eq_zero]
  refine series_eq_zero _ fun N ↦ ?_
  obtain ⟨v, hv⟩ := CoreClosure.exists_sub_sum_eq u N
  rw [sub_eq_iff_eq_add] at hv
  have hsum : P (FormalQuantumGroup.mk D.a d
      (∑ p ∈ Finset.range N, PowerSeries.X ^ p * PowerSeries.C (coeff p u))) := by
    rw [map_sum]
    refine Finset.sum_induction _ P hadd (fun f g ↦ by simpa using hsmul 0 1 hone f g)
      fun p _ ↦ ?_
    rw [mk_X_pow_mul]
    exact hsmul _ _ (hmk _)
  refine ⟨squarePairing (f ∘ₗ h.adjoint (h.antipode (FormalQuantumGroup.mk D.a d v)).unop) g c -
    squarePairing f (g ∘ₗ h.adjoint (FormalQuantumGroup.mk D.a d v)) c, ?_⟩
  rw [hv, map_add (FormalQuantumGroup.mk D.a d), mk_X_pow_mul, map_add h.antipode,
    map_smul h.antipode, unop_add, unop_smul, map_add, map_add, map_smul, map_smul,
    LinearMap.comp_add, LinearMap.comp_add, LinearMap.comp_smul, LinearMap.comp_smul,
    squarePairing_add_left, squarePairing_add_right, squarePairing_smul_left,
    squarePairing_smul_right, hsum, smul_eq_mul, mul_sub]
  abel

end Canon.FormalQuantumGroup

end
