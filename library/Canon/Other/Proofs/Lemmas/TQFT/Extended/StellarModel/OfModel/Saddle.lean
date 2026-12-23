import Canon.Other.Proofs.Lemmas.Category.FrobeniusTriple
import Canon.Other.Proofs.Lemmas.TQFT.Extended.StellarModel.Morse

/-!
# The saddle which makes two elbows

If a saddle and the death of a circle cancel on both elbows, then the pairs of elements the saddle
makes are dual bases for the trace of the death. So the trace has a copairing, and the saddle is
that of the copairing.
-/

universe u

namespace Canon.Alg2

open CategoryTheory Bicategory
open Canon.SymmetricMonoidalBicategoryData Canon.Bord2
open scoped TensorProduct

variable {k : Type u} [CommRing k] {A : Alg2 k} (s : A ≌ opp A)

/-- Two elements of the context as the two elbows made by a saddle. -/
noncomputable def elbowPair : space s.inv →ₗ[k] space s.hom →ₗ[k] space (evMor s ≫ coevMor s) :=
  (cmk (evMor s) (coevMor s)).compl₁₂ (coevElt s).toLinearMap (evElt s).toLinearMap

/-- Every pair of elbows is a finite sum of pairs of elements. -/
lemma exists_sum_elbowPair (x : space (evMor s ≫ coevMor s)) :
    ∃ S : Finset (space s.inv × space s.hom), x = ∑ i ∈ S, elbowPair s i.1 i.2 := by
  obtain ⟨z, rfl⟩ : ∃ z, TensorProduct.lift (elbowPair s) z = x := by
    induction x using cmk_induction with
    | zero => exact ⟨0, map_zero _⟩
    | add x y hx hy =>
      obtain ⟨z, hz⟩ := hx
      obtain ⟨w, hw⟩ := hy
      exact ⟨z + w, (map_add _ z w).trans (congrArg₂ (· + ·) hz hw)⟩
    | tmul n m => exact ⟨(coevElt s).symm n ⊗ₜ[k] (evElt s).symm m, rfl⟩
  obtain ⟨S, rfl⟩ := TensorProduct.exists_finset z
  exact ⟨S, by simp only [map_sum, TensorProduct.lift.tmul]⟩

/-- A finite sum of pairings with value `1`. -/
lemma exists_sum_unitPairing :
    ∃ S : Finset (space s.inv × space s.hom), ∑ i ∈ S, unitPairing s i.1 i.2 = 1 := by
  obtain ⟨z, hz⟩ : ∃ z, TensorProduct.lift (unitPairing s) z = 1 := by
    generalize (1 : A) = a
    induction a using unitPairing_induction s with
    | zero => exact ⟨0, map_zero _⟩
    | pairing n m => exact ⟨n ⊗ₜ[k] m, TensorProduct.lift.tmul n m⟩
    | add x y hx hy =>
      obtain ⟨z, hz⟩ := hx
      obtain ⟨w, hw⟩ := hy
      exact ⟨z + w, (map_add _ z w).trans (congrArg₂ (· + ·) hz hw)⟩
  obtain ⟨S, rfl⟩ := TensorProduct.exists_finset z
  exact ⟨S, by simpa only [map_sum, TensorProduct.lift.tmul] using hz⟩

variable (d : ElbowCells A A (evMor s) (coevMor s) (evMor s) (coevMor s))
  {l : A →ₗ[k] k} (hl : IsSymmetricTrace l) (hc : d.cap = capHom s hl)
  {S : Finset (space s.inv × space s.hom)}
  (hS : app d.saddle.inv (1 : tensorAlg A A) = ∑ i ∈ S, elbowPair s i.1 i.2)
include hc hS

set_option backward.isDefEq.respectTransparency false in
/-- A saddle followed by the death of the circle expands an element of the coevaluation. -/
lemma sum_smul_of_saddleCap (h : d.saddleCap = 𝟙 (coevMor s)) (n : space s.inv) :
    ∑ i ∈ S, l (unitPairing s n i.2) • i.1 = n := by
  apply (coevElt s).injective
  refine Eq.trans ?_ ((congrArg (fun φ => app φ (coevElt s n)) h).trans (app_id _))
  show _ = app ((ρ_ (coevMor s)).inv ≫ (coevMor s ◁ d.saddle.inv) ⊗≫
    (d.cap ▷ coevMor s ≫ (λ_ (coevMor s)).hom)) (coevElt s n)
  rw [app_comp, app_rightUnitor_inv, app_bicategoricalComp, app_whiskerLeft_cmk, app_comp, hc]
  erw [hS]
  simp only [map_sum, LinearMap.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Eq.symm ?_
  refine (congrArg (fun w => app (λ_ (coevMor s)).hom (app (capHom s hl ▷ coevMor s) w))
    (app_coherence_assoc' _ _ _ (coevElt s i.1) (evElt s i.2) (coevElt s n))).trans ?_
  refine (congrArg (app (λ_ (coevMor s)).hom) (app_whiskerRight_cmk _ _ _ _ _)).trans ?_
  refine (app_leftUnitor_hom_cmk _ _ _).trans ?_
  exact (congrArg (ract (coevMor s) (coevElt s i.1)) (app_capHom s hl i.2 n)).trans
    (ract_coevElt s _ _)

set_option backward.isDefEq.respectTransparency false in
/-- A saddle followed by the death of the circle expands an element of the evaluation. -/
lemma sum_smul_of_saddleCapEv (h : d.saddleCapEv = 𝟙 (evMor s)) (m : space s.hom) :
    ∑ i ∈ S, l (unitPairing s i.1 m) • i.2 = m := by
  apply (evElt s).injective
  refine Eq.trans ?_ ((congrArg (fun φ => app φ (evElt s m)) h).trans (app_id _))
  show _ = app ((λ_ (evMor s)).inv ≫ (d.saddle.inv ▷ evMor s) ⊗≫
    (evMor s ◁ d.cap ≫ (ρ_ (evMor s)).hom)) (evElt s m)
  rw [app_comp, app_leftUnitor_inv, app_bicategoricalComp, app_whiskerRight_cmk, app_comp, hc]
  erw [hS]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Eq.symm ?_
  refine (congrArg (fun w => app (ρ_ (evMor s)).hom (app (evMor s ◁ capHom s hl) w))
    (app_coherence_assoc _ _ _ (evElt s m) (coevElt s i.1) (evElt s i.2))).trans ?_
  refine (congrArg (app (ρ_ (evMor s)).hom) (app_whiskerLeft_cmk _ _ _ _ _)).trans ?_
  refine (app_rightUnitor_hom_cmk _ _ _).trans ?_
  exact (congrArg (fun w => lact (evMor s) w (evElt s i.2)) (app_capHom s hl m i.1)).trans
    (lact_evElt s _ _)

omit hc hS

/-- Dual bases for a trace give it a copairing. -/
theorem exists_frobeniusTriple_of_dual
    (h₁ : ∀ n, ∑ i ∈ S, l (unitPairing s n i.2) • i.1 = n)
    (h₂ : ∀ m, ∑ i ∈ S, l (unitPairing s i.1 m) • i.2 = m) :
    ∃ F : FrobeniusTriple k A, F.counit = l := by
  obtain ⟨R, hR⟩ := exists_sum_unitPairing s
  let x : (space s.inv × space s.hom) × (space s.inv × space s.hom) → A :=
    fun p => unitPairing s p.1.1 p.2.2
  let y : (space s.inv × space s.hom) × (space s.inv × space s.hom) → A :=
    fun p => unitPairing s p.2.1 p.1.2
  have hl₁ : ∀ a, ∑ p ∈ R ×ˢ S, l (a * x p) • y p = a := fun a => by
    rw [Finset.sum_product]
    calc ∑ j ∈ R, ∑ i ∈ S, l (a * unitPairing s j.1 i.2) • unitPairing s i.1 j.2
        = ∑ j ∈ R, unitPairing s
            (∑ i ∈ S, l (unitPairing s (lact s.inv a j.1) i.2) • i.1) j.2 := by
          simp only [unitPairing_lact, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
      _ = a := by
          simp only [h₁]
          simp only [unitPairing_lact, ← Finset.mul_sum, hR, mul_one]
  have hl₂ : ∀ b, ∑ p ∈ R ×ˢ S, l (y p * b) • x p = b := fun b => by
    rw [Finset.sum_product]
    calc ∑ j ∈ R, ∑ i ∈ S, l (unitPairing s i.1 j.2 * b) • unitPairing s j.1 i.2
        = ∑ j ∈ R, unitPairing s j.1
            (∑ i ∈ S, l (unitPairing s i.1 (ract s.hom j.2 b)) • i.2) := by
          simp only [unitPairing_ract, map_sum, map_smul]
      _ = b := by
          simp only [h₂]
          simp only [unitPairing_ract, ← Finset.sum_mul, hR, one_mul]
  refine ⟨{ counit := l
            copairing := ∑ p ∈ R ×ˢ S, x p ⊗ₜ[k] y p
            central := (isCentralTensor_sum_iff _ _ _).2 fun w => ?_
            counit_left := ?_
            counit_right := ?_ }, rfl⟩
  · calc ∑ p ∈ R ×ˢ S, (w * x p) ⊗ₜ[k] y p
        = ∑ p ∈ R ×ˢ S, (∑ q ∈ R ×ˢ S, l (y q * (w * x p)) • x q) ⊗ₜ[k] y p := by
          simp only [hl₂]
      _ = ∑ q ∈ R ×ˢ S, x q ⊗ₜ[k] ∑ p ∈ R ×ˢ S, l (y q * w * x p) • y p := by
          simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, TensorProduct.smul_tmul,
            mul_assoc]
          exact Finset.sum_comm
      _ = ∑ q ∈ R ×ˢ S, x q ⊗ₜ[k] (y q * w) := by simp only [hl₁]
  · simpa using hl₁ 1
  · simpa using hl₂ 1

/-- Two pairs of dual bases make the same pair of elbows. -/
theorem sum_elbowPair_eq {S' : Finset (space s.inv × space s.hom)}
    (h₁ : ∀ n, ∑ i ∈ S, l (unitPairing s n i.2) • i.1 = n)
    (h₂ : ∀ m, ∑ i ∈ S', l (unitPairing s i.1 m) • i.2 = m) :
    ∑ i ∈ S, elbowPair s i.1 i.2 = ∑ i ∈ S', elbowPair s i.1 i.2 :=
  calc ∑ i ∈ S, elbowPair s i.1 i.2
      = ∑ i ∈ S, elbowPair s i.1 (∑ j ∈ S', l (unitPairing s j.1 i.2) • j.2) := by simp only [h₂]
    _ = ∑ j ∈ S', elbowPair s (∑ i ∈ S, l (unitPairing s j.1 i.2) • i.1) j.2 := by
        simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
        exact Finset.sum_comm
    _ = ∑ j ∈ S', elbowPair s j.1 j.2 := by simp only [h₁]

omit l hl

set_option backward.isDefEq.respectTransparency false in
/-- A map out of the identity of two strands is determined at the unit. -/
lemma hom₂_ext_one {g : tensorObj A A ⟶ tensorObj A A} {φ ψ : 𝟙 (tensorObj A A) ⟶ g}
    (h : app φ (1 : tensorAlg A A) = app ψ (1 : tensorAlg A A)) : φ = ψ := by
  refine hom₂_ext fun p => ?_
  have hp : p = lact (𝟙 (tensorAlg A A)) (p : tensorAlg A A) (1 : tensorAlg A A) :=
    ((lact_id (A := tensorAlg A A) p 1).trans
      (mul_one (show (tensorAlg A A : Type u) from p))).symm
  rw [hp]
  exact (app_lact φ _ _).trans ((congrArg (lact g _) h).trans (app_lact ψ _ _).symm)

end Canon.Alg2

namespace Canon.Alg2

open CategoryTheory Bicategory
open Canon.SymmetricMonoidalBicategoryData Canon.Bord2

variable {k : Type u} [CommRing k] {A : Alg2 k} (s : A ≌ opp A)
  (d : ElbowCells A A (evMor s) (coevMor s) (evMor s) (coevMor s))

/-- A saddle cancelled on both elbows by a trace compatible with the pairings is the saddle of a
copairing of the trace. -/
theorem exists_saddleInv_eq {l : A →ₗ[k] k} (hl : IsSymmetricTrace l)
    (hinv : ∀ n m, l ((opLin A).symm (counitPairing s m n)) = l (unitPairing s n m))
    (hc : d.cap = capHom s hl) (h : d.saddleCap = 𝟙 (coevMor s))
    (h' : d.saddleCapEv = 𝟙 (evMor s)) :
    ∃ (F : FrobeniusTriple k A) (hF : F.IsSymmetric), F.counit = l ∧
      d.saddle.inv = saddleInv s (F.isBicentralTensor hF) := by
  obtain ⟨S, hS⟩ := exists_sum_elbowPair s (app d.saddle.inv (1 : tensorAlg A A))
  have h₁ := sum_smul_of_saddleCap s d hl hc hS h
  obtain ⟨F, rfl⟩ := exists_frobeniusTriple_of_dual s h₁ (sum_smul_of_saddleCapEv s d hl hc hS h')
  refine ⟨F, fun x y => hl x y, rfl, hom₂_ext_one ?_⟩
  let d' : ElbowCells A A (evMor s) (coevMor s) (evMor s) (coevMor s) :=
    { d with saddle := (d.saddle.hom, saddleInv s (F.isBicentralTensor fun x y => hl x y)) }
  obtain ⟨S', hS'⟩ := exists_sum_elbowPair s (app d'.saddle.inv (1 : tensorAlg A A))
  have h₂ := sum_smul_of_saddleCapEv s d' hl hc hS'
    (saddleCapEv_eq s d' F (fun x y => hl x y) hinv rfl hc)
  rw [hS, sum_elbowPair_eq s h₁ h₂, ← hS']

end Canon.Alg2
