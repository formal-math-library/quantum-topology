import Canon.Published3.CharacterVariety.DehnTwist
import Canon.Published3.Surface.DehnTwist
import Canon.Published3.Surface.LickorishTwists
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Tactic

/-!
# Tests of Lickorish's twists

Twists about curves that cross once satisfy the braid relation, and twists about disjoint curves
commute. In genus one the sixth power of the product of the two twists is the twist about the
boundary. The braid relation fails if one of the twists turns to the other side. All the maps are
Dehn twists in the sense of `BoundaryAut.IsDehnTwist`, and `twistA k` acts on the representations of
the group of the closed surface as in `dehnTwistRepresentation`.
-/

namespace Published3.LickorishTwistsSanity

open BoundaryAut

open FreeGroup (of)

variable {g : ℕ}

/-- Two elements of the group that agree on the generators are equal. -/
theorem ext {φ ψ : BoundaryAut g} (h : ∀ x, φ.1 (of x) = ψ.1 (of x)) : φ = ψ :=
  Subtype.ext (MulEquiv.toMonoidHom_injective (FreeGroup.ext_hom _ _ h))

/-- The twists about `a_k` and `b_k`, which cross once, satisfy the braid relation. -/
theorem braid_ab (k : Fin g) : twistA k * twistB k * twistA k = twistB k * twistA k * twistB k := by
  refine ext fun x => ?_
  by_cases h0 : x = (k, 0)
  · simp [h0, twistA, twistB, mul_assoc]
  · by_cases h1 : x = (k, 1) <;> simp [h0, h1, twistA, twistB, mul_assoc]

/-- The curve `c_k` crosses `b_k` and `b_{k+1}` once. -/
theorem braid_bc (k : Fin (g - 1)) (l : Fin g) (h : l.val = k ∨ l.val = k + 1) :
    twistC k * twistB l * twistC k = twistB l * twistC k * twistB l := by
  have hk := chain_ne k
  obtain rfl | rfl : l = ⟨k, by omega⟩ ∨ l = ⟨k + 1, by omega⟩ :=
    h.imp (fun h => Fin.ext h) fun h => Fin.ext h
  all_goals
    refine ext fun x => ?_
    by_cases h0 : x = (⟨k, by omega⟩, 0)
    · simp [h0, twistC, twistB, chainImage, chainLoop, mul_assoc, hk, hk.symm]
    by_cases h1 : x = (⟨k, by omega⟩, 1)
    · simp [h1, twistC, twistB, chainImage, chainLoop, mul_assoc, hk, hk.symm]
    by_cases h2 : x = (⟨k + 1, by omega⟩, 0)
    · simp [h2, twistC, twistB, chainImage, chainLoop, mul_assoc, hk, hk.symm]
    by_cases h3 : x = (⟨k + 1, by omega⟩, 1)
    · simp [h3, twistC, twistB, chainImage, chainLoop, mul_assoc, hk, hk.symm]
    · simp [h0, h1, h2, h3, twistC, twistB, chainImage, chainLoop, mul_assoc]

/-- Genus three: the curves `c_0` and `c_1` are disjoint, and both are disjoint from every `a_k`. -/
theorem commute_c :
    Commute (twistC (g := 3) (0 : Fin 2)) (twistC (1 : Fin 2)) ∧
      ∀ (k : Fin 2) (l : Fin 3), Commute (twistC (g := 3) k) (twistA l) :=
  ⟨ext (by decide +kernel), fun k l => ext (by revert k l; decide +kernel)⟩

/-- Curves of different handles are disjoint, and their twists commute. -/
theorem commute_ab {k l : Fin g} (h : k ≠ l) :
    Commute (twistA k) (twistA l) ∧ Commute (twistA k) (twistB l) ∧
      Commute (twistB k) (twistB l) := by
  refine ⟨ext fun x => ?_, ext fun x => ?_, ext fun x => ?_⟩
  · by_cases h1 : x = (k, 1) <;> by_cases h2 : x = (l, 1) <;>
      simp [h1, h2, h, h.symm, twistA]
  · by_cases h1 : x = (k, 1) <;> by_cases h2 : x = (l, 0) <;>
      simp [h1, h2, h, h.symm, twistA, twistB]
  · by_cases h1 : x = (k, 0) <;> by_cases h2 : x = (l, 0) <;>
      simp [h1, h2, h, h.symm, twistB]

/-- The chain relation of genus one: the sixth power of the product of the two twists is the twist
about the boundary, which conjugates every loop by the boundary word. -/
theorem chain_one (x : FreeGroup (Fin 1 × Fin 2)) :
    ((twistA (0 : Fin 1) * twistB 0) ^ 6).1 x =
      MulAut.conj (FreeGroup.mk (FlatConnection.surfaceWord 1)) x := by
  have h : ((twistA (0 : Fin 1) * twistB 0) ^ 6).1.toMonoidHom =
      (MulAut.conj (FreeGroup.mk (FlatConnection.surfaceWord 1))).toMonoidHom := by
    refine FreeGroup.ext_hom _ _ ?_
    decide +kernel
  exact DFunLike.congr_fun h x

/-- `twistB k` is the Dehn twist about `b_k`. -/
theorem isDehnTwist_twistB (k : Fin g) : IsDehnTwist (of (k, 1)) (twistB k).1 :=
  ⟨1, one_mem _, of (k, 1), Or.inl (IsConj.refl _), Or.inl ⟨k, rfl, fun x => by
    by_cases h : x = (k, 0) <;> simp [h, twistB]⟩⟩

/-- A mapping class that satisfies the braid relation with the twist about `b_k` is a Dehn twist. -/
theorem isDehnTwist_of_braid {s : BoundaryAut g} {k : Fin g} {c : FreeGroup (Fin g × Fin 2)}
    (h : s * twistB k * s = twistB k * s * twistB k)
    (hc : IsConj c ((twistB k * s).1 (of (k, 1))) ∨ IsConj c⁻¹ ((twistB k * s).1 (of (k, 1)))) :
    IsDehnTwist c s.1 := by
  refine ⟨_, (twistB k * s).2, of (k, 1), hc, Or.inl ⟨k, rfl, fun x => ?_⟩⟩
  have h1 := DFunLike.congr_fun (congrArg Subtype.val h) (of x)
  refine h1.trans (congrArg (twistB k * s).1 ?_)
  by_cases h : x = (k, 0) <;> simp [h, twistB]

/-- `twistA k` is the Dehn twist about `a_k`. -/
theorem isDehnTwist_twistA (k : Fin g) : IsDehnTwist (of (k, 0)) (twistA k).1 := by
  refine isDehnTwist_of_braid (braid_ab k) (Or.inr (isConj_iff.2 ⟨1, ?_⟩))
  simp [twistA, twistB]

/-- `twistC k` is the Dehn twist about `c_k`. -/
theorem isDehnTwist_twistC (k : Fin (g - 1)) : IsDehnTwist (chainLoop k) (twistC k).1 := by
  refine isDehnTwist_of_braid (braid_bc k ⟨k, by omega⟩ (Or.inl rfl))
    (Or.inl (isConj_iff.2 ⟨(of (⟨k, by omega⟩, 1))⁻¹, ?_⟩))
  simp [twistC, twistB, chainImage, chainLoop, mul_assoc, (chain_ne k).symm]

/-- The homomorphism to the group of the closed surface, in which the boundary bounds a disc. -/
def toClosed (g : ℕ) : FreeGroup (Fin g × Fin 2) →* SurfaceGroup g :=
  FreeGroup.lift fun x => PresentedGroup.of (if x.2 = 0 then .inl x.1 else .inr x.1)

/-- On the representations of the group of the closed surface, `twistA k` acts as the Dehn twist
about `a_k` does. -/
theorem dehnTwistRepresentation_eq {G : Type*} [Group G] (ρ : SurfaceGroup g →* G) (k : Fin g)
    (x : FreeGroup (Fin g × Fin 2)) :
    dehnTwistRepresentation (MulEquiv.refl _) k ρ (toClosed g x) =
      ρ (toClosed g ((twistA k).1 x)) := by
  refine DFunLike.congr_fun (f := (dehnTwistRepresentation (MulEquiv.refl _) k ρ).comp (toClosed g))
    (g := (ρ.comp (toClosed g)).comp (twistA k).1.toMonoidHom) (FreeGroup.ext_hom _ _ ?_) x
  rintro ⟨i, j⟩
  by_cases h : i = k <;> fin_cases j <;>
    simp [h, toClosed, twistA, dehnTwistRepresentation, surfaceRepresentationEquiv]

/-- The curves do not separate: no twist acts trivially on the first homology group. -/
theorem notMem_torelli {φ : BoundaryAut g} (h : φ ∈ lickorishTwists g) : φ.1 ∉ torelli g := by
  rintro ⟨-, h1⟩
  obtain (⟨k, rfl⟩ | ⟨k, rfl⟩) | ⟨k, rfl⟩ := h
  · have h2 := congrArg (Abelianization.lift (FreeGroup.lift fun x : Fin g × Fin 2 =>
      Multiplicative.ofAdd (if x = (k, 0) then (1 : ℤ) else 0))) (h1 (of (k, 1)))
    simp [twistA] at h2
  · have h2 := congrArg (Abelianization.lift (FreeGroup.lift fun x : Fin g × Fin 2 =>
      Multiplicative.ofAdd (if x = (k, 1) then (1 : ℤ) else 0))) (h1 (of (k, 0)))
    simp [twistB] at h2
  · have h2 := congrArg (Abelianization.lift (FreeGroup.lift fun x : Fin g × Fin 2 =>
      Multiplicative.ofAdd (if x = (⟨k, by omega⟩, 0) then (1 : ℤ) else 0)))
      (h1 (of (⟨k, by omega⟩, 1)))
    simp [twistC, chainImage, chainLoop] at h2

/-- In genus three there are `3 * 3 - 1` twists. -/
theorem ncard_lickorishTwists : (lickorishTwists 3).ncard = 8 := by
  let f : Fin 3 ⊕ Fin 3 ⊕ Fin 2 → BoundaryAut 3 :=
    Sum.elim twistA (Sum.elim twistB (twistC (g := 3)))
  have hf : Function.Injective f := by
    have h : Function.Injective fun i x => (f i).1 (of x) := by decide +kernel
    exact fun i j hij => h (by simp only [hij])
  have hr : lickorishTwists 3 = f '' Set.univ := by
    rw [Set.image_univ, Set.Sum.elim_range, Set.Sum.elim_range, ← Set.union_assoc]
    rfl
  rw [hr, Set.ncard_image_of_injective _ hf, Set.ncard_univ, Nat.card_eq_fintype_card]
  rfl

end Published3.LickorishTwistsSanity
