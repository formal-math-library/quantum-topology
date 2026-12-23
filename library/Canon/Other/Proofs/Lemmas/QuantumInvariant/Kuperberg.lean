import Canon.Other.Proofs.QuantumInvariant.Kuperberg.Invariant
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.Basis.Bilinear

/-!
# Kuperberg's contraction: independence of the basis and duality

The contraction does not depend on the basis, and exchanging the two families of circles is the
same as replacing the Hopf algebra by its dual.
-/

open Module Coalgebra

namespace Canon.Kuperberg

noncomputable section

variable {k : Type*} [Field k] {H : Type*} [Ring H] [HopfAlgebra k H]

/-- Changing the argument at one crossing changes the product along one circle, in one place. -/
theorem exists_prod_circles_update {g n : ℕ} {B : Type*} [Ring B] [Algebra k B]
    (c : Fin g → List (Fin n)) (hc : ∀ i, (c i).Nodup) (hu : ∀ p, ∃! i, p ∈ c i) (φ : B →ₗ[k] k)
    (x : Fin n → B) (p : Fin n) :
    ∃ (y z : B) (r : k), ∀ v : B,
      ∏ i, φ ((c i).map (Function.update x p v)).prod = φ (y * (v * z)) * r := by
  obtain ⟨i, hi, huniq⟩ := hu p
  obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hi
  have hnd : p ∉ l₁ ∧ p ∉ l₂ := by
    have h := hc i
    rw [hl, List.nodup_append] at h
    exact ⟨fun hp => h.2.2 p hp p List.mem_cons_self rfl, (List.nodup_cons.1 h.2.1).1⟩
  refine ⟨(l₁.map x).prod, (l₂.map x).prod, ∏ j ∈ ({i} : Finset (Fin g))ᶜ, φ ((c j).map x).prod,
    fun v => ?_⟩
  rw [Fintype.prod_eq_mul_prod_compl i]
  congr 1
  · have h₁ : l₁.map (Function.update x p v) = l₁.map x := List.map_congr_left fun q hq =>
      Function.update_of_ne (ne_of_mem_of_not_mem hq hnd.1) _ _
    have h₂ : l₂.map (Function.update x p v) = l₂.map x := List.map_congr_left fun q hq =>
      Function.update_of_ne (ne_of_mem_of_not_mem hq hnd.2) _ _
    simp [hl, h₁, h₂]
  · refine Finset.prod_congr rfl fun j hj => ?_
    congr 2
    refine List.map_congr_left fun q hq => Function.update_of_ne ?_ _ _
    rintro rfl
    simp [huniq j hq] at hj

/-- The product, over a family of circles, of a functional at the ordered product along each
circle, as a multilinear map in the arguments at the crossings. -/
def circleTensor {g n : ℕ} {B : Type*} [Ring B] [Algebra k B] (c : Fin g → List (Fin n))
    (hc : ∀ i, (c i).Nodup) (hu : ∀ p, ∃! i, p ∈ c i) (φ : B →ₗ[k] k) :
    MultilinearMap k (fun _ : Fin n => B) k :=
  MultilinearMap.mk' (fun x => ∏ i, φ ((c i).map x).prod)
    (fun x p a b => by
      obtain ⟨y, z, r, h⟩ := exists_prod_circles_update c hc hu φ x p
      simp only [h, mul_add, add_mul, map_add])
    (fun x p t a => by
      obtain ⟨y, z, r, h⟩ := exists_prod_circles_update c hc hu φ x p
      simp only [h, smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul, mul_assoc])

@[simp]
theorem circleTensor_apply {g n : ℕ} {B : Type*} [Ring B] [Algebra k B]
    (c : Fin g → List (Fin n)) (hc : ∀ i, (c i).Nodup) (hu : ∀ p, ∃! i, p ∈ c i)
    (φ : B →ₗ[k] k) (x : Fin n → B) :
    circleTensor c hc hu φ x = ∏ i, φ ((c i).map x).prod :=
  rfl

/-- The contraction of two multilinear forms through a basis and its dual basis does not depend
on the basis. -/
theorem sum_contraction_eq {R M N P : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Fintype P] [DecidableEq P] [AddCommGroup N] [Module R N] (e : Dual R M ≃ₗ[R] N)
    {ι κ : Type*} [Fintype ι] [Fintype κ] (b : Basis ι R M) (c : Basis κ R M)
    (F : MultilinearMap R (fun _ : P => M) R) (G : MultilinearMap R (fun _ : P => N) R) :
    ∑ f : P → ι, F (fun p => b (f p)) * G (fun p => e (b.coord (f p))) =
      ∑ h : P → κ, F (fun p => c (h p)) * G (fun p => e (c.coord (h p))) := by
  classical
  have hb : ∀ i, b i = ∑ j, c.coord j (b i) • c j := fun i => (c.sum_repr (b i)).symm
  have hc : ∀ j, c.coord j = ∑ i, c.coord j (b i) • b.coord i := fun j => b.ext fun i => by
    simp [LinearMap.sum_apply, Finsupp.single_apply]
  calc ∑ f : P → ι, F (fun p => b (f p)) * G (fun p => e (b.coord (f p)))
      = ∑ f : P → ι, ∑ h : P → κ, (∏ p, c.coord (h p) (b (f p))) *
          (F (fun p => c (h p)) * G (fun p => e (b.coord (f p)))) := by
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [show (fun p => b (f p)) = fun p => ∑ j, c.coord j (b (f p)) • c j from
          funext fun p => hb _, MultilinearMap.map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [MultilinearMap.map_smul_univ, smul_eq_mul, mul_assoc]
    _ = ∑ h : P → κ, ∑ f : P → ι, (∏ p, c.coord (h p) (b (f p))) *
          (F (fun p => c (h p)) * G (fun p => e (b.coord (f p)))) := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun h _ => ?_
        have hG : (fun p => e (c.coord (h p))) =
            fun p => ∑ i, c.coord (h p) (b i) • e (b.coord i) := funext fun p => by
          simp only [← map_smul, ← map_sum, ← hc]
        rw [hG, MultilinearMap.map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [MultilinearMap.map_smul_univ, smul_eq_mul]
        ring

variable {g n : ℕ} {upper lower : Fin g → List (Fin n)}

theorem kuperbergContraction_eq {ι : Type*} [Fintype ι] (b : Basis ι k H)
    (hu : ∀ i, (upper i).Nodup) (hu' : ∀ p, ∃! i, p ∈ upper i)
    (hl : ∀ i, (lower i).Nodup) (hl' : ∀ p, ∃! i, p ∈ lower i) (s : Fin n → Bool) :
    kuperbergContraction k H b upper lower s = ∑ f : Fin n → ι,
      (circleTensor upper hu hu' (regularTrace k H)).compLinearMap
          (fun p => signedElement k H (s p)) (fun p => b (f p)) *
        circleTensor lower hl hl' (regularTrace k (DualHopf k H))
          (fun p => DualHopf.toDual.symm (b.coord (f p))) := by
  simp only [kuperbergContraction, MultilinearMap.compLinearMap_apply, circleTensor_apply]

/-- The contraction does not depend on the basis. -/
theorem kuperbergContraction_basis {ι κ : Type*} [Fintype ι] [Fintype κ] (b : Basis ι k H)
    (c : Basis κ k H) (hu : ∀ i, (upper i).Nodup) (hu' : ∀ p, ∃! i, p ∈ upper i)
    (hl : ∀ i, (lower i).Nodup) (hl' : ∀ p, ∃! i, p ∈ lower i) (s : Fin n → Bool) :
    kuperbergContraction k H b upper lower s = kuperbergContraction k H c upper lower s := by
  simp only [kuperbergContraction_eq (hu := hu) (hu' := hu') (hl := hl) (hl' := hl')]
  exact sum_contraction_eq (P := Fin n) DualHopf.toDual.symm b c _ _

theorem kuperbergValue_eq [Module.Finite k H] {ι : Type*} [Fintype ι] (b : Basis ι k H)
    (hu : ∀ i, (upper i).Nodup) (hu' : ∀ p, ∃! i, p ∈ upper i)
    (hl : ∀ i, (lower i).Nodup) (hl' : ∀ p, ∃! i, p ∈ lower i) (s : Fin n → Bool) :
    kuperbergValue k H upper lower s =
      ((finrank k H : k) ^ g)⁻¹ * kuperbergContraction k H b upper lower s := by
  rw [kuperbergValue, kuperbergContraction_basis (Module.finBasis k H) b hu hu' hl hl']

section Duality

variable [Module.Finite k H]

/-- The identification of an algebra with the double dual, on the carriers of the dual Hopf
algebras. -/
def bidual : H ≃ₗ[k] DualHopf k (DualHopf k H) :=
  (Module.evalEquiv k H).trans
    ((DualHopf.toDual (R := k) (A := H)).dualMap.trans DualHopf.toDual.symm)

@[simp]
theorem toDual_bidual (a : H) (f : DualHopf k H) :
    DualHopf.toDual (bidual a) f = DualHopf.toDual f a := by
  simp [bidual]

/-- The identification with the double dual respects products. -/
def bidualAlgEquiv : H ≃ₐ[k] DualHopf k (DualHopf k H) :=
  AlgEquiv.ofLinearEquiv bidual
    (DualHopf.toDual_ext fun f => by simp [DualHopf.toDual_one, DualHopf.counit_eq])
    (fun a b => DualHopf.toDual_ext fun f => by
      rw [toDual_bidual, DualHopf.toDual_mul _ _ (ℛ k f).eq]
      simp [DualHopf.sum_comul_apply f (ℛ k f).eq])

theorem regularTrace_algEquiv {B B' : Type*} [Ring B] [Algebra k B] [Ring B'] [Algebra k B']
    (e : B ≃ₐ[k] B') (a : B) : regularTrace k B' (e a) = regularTrace k B a := by
  have : Algebra.lmul k B' (e a) = e.toLinearEquiv.conj (Algebra.lmul k B a) :=
    LinearMap.ext fun x => by simp [LinearEquiv.conj_apply]
  simp only [regularTrace, LinearMap.comp_apply, AlgHom.toLinearMap_apply, this,
    LinearMap.trace_conj']

/-- Exchanging the two families of circles and replacing the Hopf algebra by its dual does not
change the value. -/
theorem kuperbergValue_swap_dual (hu : ∀ i, (upper i).Nodup) (hu' : ∀ p, ∃! i, p ∈ upper i)
    (hl : ∀ i, (lower i).Nodup) (hl' : ∀ p, ∃! i, p ∈ lower i) (s : Fin n → Bool) :
    kuperbergValue k (DualHopf k H) lower upper s = kuperbergValue k H upper lower s := by
  classical
  let b := Module.finBasis k H
  let b' : Basis _ k (DualHopf k H) := b.dualBasis.map DualHopf.toDual.symm
  rw [kuperbergValue_eq b' hl hl' hu hu', kuperbergValue_eq b hu hu' hl hl']
  congr 1
  · rw [LinearEquiv.finrank_eq DualHopf.toDual, Subspace.dual_finrank_eq]
  have hb' : ∀ i, b' i = DualHopf.toDual.symm (b.coord i) := fun i => by simp [b']
  have hcoord : ∀ i, DualHopf.toDual.symm (b'.coord i) = bidualAlgEquiv (b i) := by
    intro i
    refine DualHopf.toDual.injective (b'.ext fun j => ?_)
    simp only [LinearEquiv.apply_symm_apply, Basis.coord_apply, Basis.repr_self, bidualAlgEquiv,
      AlgEquiv.ofLinearEquiv_apply, toDual_bidual, Finsupp.single_apply]
    rw [hb', LinearEquiv.apply_symm_apply, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
    exact if_congr eq_comm rfl rfl
  let G : MultilinearMap k (fun _ : Fin n => H) k := circleTensor upper hu hu' (regularTrace k H)
  let L : MultilinearMap k (fun _ : Fin n => DualHopf k H) k :=
    circleTensor lower hl hl' (regularTrace k (DualHopf k H))
  calc kuperbergContraction k (DualHopf k H) b' lower upper s
      = ∑ f : Fin n → Fin (finrank k H), G (fun p => b (f p)) *
          L.compLinearMap (fun p => signedElement k (DualHopf k H) (s p))
            (fun p => DualHopf.toDual.symm (b.coord (f p))) := by
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [mul_comm]
        simp only [hb', hcoord, G, L, MultilinearMap.compLinearMap_apply, circleTensor_apply]
        congr 1
        refine Finset.prod_congr rfl fun i _ => ?_
        refine Eq.trans ?_ (regularTrace_algEquiv (bidualAlgEquiv (k := k) (H := H))
          ((upper i).map fun p => b (f p)).prod)
        congr 1
        rw [map_list_prod]
        exact congrArg List.prod List.map_map.symm
    _ = _ := by
        rw [kuperbergContraction_eq b hu hu' hl hl']
        exact contraction_slide b s G L
where
  contraction_slide {P : Type} [Fintype P] [DecidableEq P]
      (b : Basis (Fin (finrank k H)) k H) (s : P → Bool)
      (F : MultilinearMap k (fun _ : P => H) k)
      (G : MultilinearMap k (fun _ : P => DualHopf k H) k) :
      ∑ f : P → Fin (finrank k H), F (fun p => b (f p)) *
          G.compLinearMap (fun p => signedElement k (DualHopf k H) (s p))
            (fun p => DualHopf.toDual.symm (b.coord (f p))) =
        ∑ f : P → Fin (finrank k H), F.compLinearMap (fun p => signedElement k H (s p))
            (fun p => b (f p)) * G (fun p => DualHopf.toDual.symm (b.coord (f p))) := by
    have hs : ∀ (t : Bool) (i : Fin (finrank k H)),
        signedElement k (DualHopf k H) t (DualHopf.toDual.symm (b.coord i)) =
          ∑ j, b.coord i (signedElement k H t (b j)) • DualHopf.toDual.symm (b.coord j) := by
      intro t i
      refine DualHopf.toDual.injective (b.ext fun l => ?_)
      simp only [map_sum, map_smul, LinearEquiv.apply_symm_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      cases t <;> simp [signedElement, DualHopf.toDual_antipode]
    simp only [MultilinearMap.compLinearMap_apply, hs]
    calc _ = ∑ f : P → Fin (finrank k H), ∑ h : P → Fin (finrank k H),
          (∏ p, b.coord (f p) (signedElement k H (s p) (b (h p)))) *
            (F (fun p => b (f p)) * G (fun p => DualHopf.toDual.symm (b.coord (h p)))) := by
          refine Finset.sum_congr rfl fun f _ => ?_
          rw [MultilinearMap.map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [MultilinearMap.map_smul_univ, smul_eq_mul]
          ring
      _ = ∑ h : P → Fin (finrank k H), ∑ f : P → Fin (finrank k H),
          (∏ p, b.coord (f p) (signedElement k H (s p) (b (h p)))) *
            (F (fun p => b (f p)) * G (fun p => DualHopf.toDual.symm (b.coord (h p)))) :=
        Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun h _ => ?_
          conv_rhs => rw [show (fun p => signedElement k H (s p) (b (h p))) = fun p =>
            ∑ i, b.coord i (signedElement k H (s p) (b (h p))) • b i from
              funext fun p => (b.sum_repr _).symm, MultilinearMap.map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun f _ => ?_
          rw [MultilinearMap.map_smul_univ, smul_eq_mul]
          ring

end Duality

end

end Canon.Kuperberg
