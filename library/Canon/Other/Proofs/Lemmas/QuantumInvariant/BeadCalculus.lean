import Canon.Other.Proofs.QuantumInvariant.Hennings.BeadCalculus
import Canon.Other.Proofs.Lemmas.HopfAlgebra.AdInvariant
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Decorate

/-!
# Computation rules for the bead calculus
-/

noncomputable section

open scoped TensorProduct

namespace Canon.BeadCalculus

open SlicedTangle SlicedTangle.StrandTrace

variable (k : Type*) {H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]

lemma putLegs_tmul {n : ℕ} (i j : Fin n) (upi upj : Bool) (a b : H)
    (x : ⨂[k] _ : Fin n, TensorAlgebra k H) :
    putLegs k (legBead k) i j upi upj (a ⊗ₜ b) x =
      putBead k i upi (legBead k upi a) (putBead k j upj (legBead k upj b) x) := rfl

lemma putLegs_sum_tprod {n : ℕ} {ι : Type*} (i j : Fin n) (upi upj : Bool) (S : Finset ι)
    (x y : ι → H) (f : Fin n → TensorAlgebra k H) :
    putLegs k (legBead k) i j upi upj (∑ e ∈ S, x e ⊗ₜ y e) (PiTensorProduct.tprod k f) =
      ∑ e ∈ S, PiTensorProduct.tprod k
        (let g := Function.update f j
          (if upj then legBead k upj (y e) * f j else f j * legBead k upj (y e))
        Function.update g i (if upi then legBead k upi (x e) * g i else g i *
            legBead k upi (x e))) :=
  putLegs_sum_elementary (legBead k) i j upi upj S x y f

section Steps

universe u

variable {k}
variable {R : H ⊗[k] H} {v : H} (hv : IsRibbonElement R v) {κ : Type u}
  {s t : List (TangleEnd κ)}

lemma addCup_tprod (l r : List (TangleEnd κ)) (a : TangleEnd κ)
    (p : StrandTrace s (l ++ ([] ++ r))) (f : Fin p.numPieces → TensorAlgebra k H) :
    BeadCalculus.addCup (cupBead hv) l r a p (PiTensorProduct.tprod k f) =
      PiTensorProduct.tprod k (Fin.snoc f (cupBead hv a) : Fin (p.numPieces + 1) → _) :=
  addCup_elementary (cupBead hv) l r a p f

/-- The words after a crossing whose first leg is `x` and second leg `y`. -/
abbrev crossingWords (l r : List (TangleEnd κ)) (a b : TangleEnd κ) (o : Bool) (x y : H)
    (p : StrandTrace s (l ++ ([a, b] ++ r))) (f : Fin p.numPieces → TensorAlgebra k H) :
    Fin p.numPieces → TensorAlgebra k H :=
  legWords (legBead k) l r a b o x y p f

lemma addCrossing_tprod {ι : Type*} (S : Finset ι) (x y : ι → H) (l r : List (TangleEnd κ))
    (a b : TangleEnd κ) (o : Bool) (hxy : crossingElement hv o = ∑ e ∈ S, x e ⊗ₜ[k] y e)
    (p : StrandTrace s (l ++ ([a, b] ++ r))) (f : Fin p.numPieces → TensorAlgebra k H) :
    BeadCalculus.addCrossing (legBead k) (crossingElement hv) l r a b o p
        (PiTensorProduct.tprod k f) =
      ∑ e ∈ S, PiTensorProduct.tprod k (crossingWords l r a b o (x e) (y e) p f) :=
  addCrossing_elementary (legBead k) (crossingElement hv) S x y l r a b o hxy p f

lemma addCap_tprod (l r : List (TangleEnd κ)) (a : TangleEnd κ)
    (p : StrandTrace s (l ++ ([a, a.flip] ++ r))) (f : Fin p.numPieces → TensorAlgebra k H) :
    BeadCalculus.addCap (capBead hv) l r a p (PiTensorProduct.tprod k f) =
      PiTensorProduct.tprod k (capWords l r a (capBead hv a) p f) :=
  addCap_elementary (capBead hv) l r a p f

variable {ι : Type*} (S : Bool → Finset ι) (x y : Bool → ι → H)

/-- The decorations as a sum over the choices of an index at every crossing. -/
abbrev wordSum (hv : IsRibbonElement R v) (S : Bool → Finset ι) (x y : Bool → ι → H)
    {t u : List (TangleEnd κ)} (w : List (Slice κ (NoCoupon κ))) (h : IsPath t w u)
    (p : StrandTrace s t) (f : Fin p.numPieces → TensorAlgebra k H) :
    Words k H (StrandTrace.addWord w h p) :=
  labelSum (legBead k) (cupBead hv) (capBead hv) S x y w h p f

lemma addWord_tprod (hxy : ∀ o, crossingElement hv o = ∑ e ∈ S o, x o e ⊗ₜ[k] y o e)
    {t u : List (TangleEnd κ)} (w : List (Slice κ (NoCoupon κ))) (h : IsPath t w u)
    (p : StrandTrace s t) (f : Fin p.numPieces → TensorAlgebra k H) :
    BeadCalculus.addWord (legBead k) (crossingElement hv)
      (cupBead hv) (capBead hv) w h p (PiTensorProduct.tprod k f) = wordSum hv S x y w h p f :=
  addWord_elementary (legBead k) (crossingElement hv) (cupBead hv) (capBead hv) S x y hxy w h p f

end Steps

section StartingPoint

open HopfAlgebra

variable {k} {R : H ⊗[k] H} {v : H} (hv : IsRibbonElement R v)

omit [Ring H] in
lemma ofFn_finRotate_pow {n : ℕ} (b : ℕ) (x : Fin n → H) :
    (List.ofFn fun i => x (((finRotate n) ^ b) i)) = (List.ofFn x).rotate b := by
  have h : ∀ y : Fin n → H, (List.ofFn fun i => y (finRotate n i)) = (List.ofFn y).rotate 1 :=
    fun y => List.ext_getElem (by simp) fun i h₁ _ => by
      rw [List.getElem_rotate, List.getElem_ofFn, List.getElem_ofFn]
      rw [List.length_ofFn] at h₁
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      exact congrArg y (Fin.ext (by simp [Fin.val_add]))
  induction b generalizing x with
  | zero => simp
  | succ b ih =>
    simp only [pow_succ', Equiv.Perm.mul_apply]
    rw [ih fun i => x (finRotate n i), h, List.rotate_rotate, add_comm]

/-- In the coinvariants, multiplied by `G⁻¹`, a word reads the same from every letter. -/
lemma universalQuantumTrace_readFrom (b : ℕ) :
    universalQuantumTrace k H ∘ₗ LinearMap.mulLeft k (antipode k (balancedElement hv)) ∘ₗ
        readFrom b =
      universalQuantumTrace k H ∘ₗ LinearMap.mulLeft k (antipode k (balancedElement hv)) ∘ₗ
        readFrom 0 := by
  apply LinearMap.ext
  intro w
  rw [← TensorAlgebra.ofDirectSum_toDirectSum w]
  induction (TensorAlgebra.toDirectSum (R := k) (M := H) w) using DirectSum.induction_on with
  | zero => simp
  | add a c ha hc => simp only [map_add, ha, hc]
  | of n t =>
    rw [show TensorAlgebra.ofDirectSum (DirectSum.of _ n t) = TensorPower.toTensorAlgebra t from
      DirectSum.toAddMonoid_of
        (fun _ ↦ LinearMap.toAddMonoidHom TensorPower.toTensorAlgebra) _ _]
    induction t using PiTensorProduct.induction_on with
    | smul_tprod r x =>
      simp only [map_smul, TensorPower.toTensorAlgebra_tprod, LinearMap.comp_apply,
        LinearMap.mulLeft_apply, readFrom_tprod, ofFn_finRotate_pow, List.rotate_zero]
      rw [List.rotate_eq_drop_append_take_mod,
        List.prod_append, universalQuantumTrace_cyclic (isPivotalElement_balancedElement hv),
        ← List.prod_append, List.take_append_drop]
    | add a c ha hc => simp only [map_add, ha, hc]

/-- The bead element of closed components does not depend on where the circles are read from. -/
theorem componentTensor_eq_readFrom {κ : Type*} (d : SlicedTangle κ (NoCoupon κ) [] [])
    (b : Fin d.numComponents → ℕ) :
    componentTensor hv d = PiTensorProduct.map (fun i => universalQuantumTrace k H ∘ₗ
      LinearMap.mulLeft k (antipode k (balancedElement hv)) ∘ₗ readFrom (b i))
        (wordTensor hv d) := by
  simp only [componentTensor, universalQuantumTrace_readFrom hv]

end StartingPoint

end Canon.BeadCalculus
