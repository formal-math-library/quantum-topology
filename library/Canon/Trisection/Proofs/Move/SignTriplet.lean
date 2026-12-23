/-
The contraction of trisection data by character pairings of group algebras.
-/
import Canon.Hopf.Triplet
import Canon.Lemmas.Hopf.GroupSum
import Canon.Lemmas.Trisection.StateSum
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Character pairings

A bimultiplicative function on a commutative group gives a pairing of two copies of the group
algebra, and three of them give a triplet.  With a multiple of the sum of the group on every curve
the contraction of a datum is a sum, over colourings of the curves by group elements, of the
values at the crossings.

## Main definitions and results

* `HandleCalculus.characterPairing`, `HandleCalculus.isTriplet_characterPairing`.
* `HandleCalculus.contraction_characterPairing`.
-/

open Coalgebra WithConv Module

noncomputable section

namespace HandleCalculus

universe u

variable {k : Type u} [Field k] {G : Type u} [CommGroup G]

/-- The bilinear form on group algebras with the values `χ` on group elements. -/
def characterPairing (χ : G → G → k) : MonoidAlgebra k G →ₗ[k] MonoidAlgebra k G →ₗ[k] k :=
  (MonoidAlgebra.basis G k).constr k fun a => (MonoidAlgebra.basis G k).constr k (χ a)

/-- The form on multiples of group elements. -/
theorem characterPairing_single (χ : G → G → k) (a b : G) (r s : k) :
    characterPairing χ (MonoidAlgebra.single a r) (MonoidAlgebra.single b s) = r * s * χ a b := by
  have h : ∀ (x : G) (t : k), MonoidAlgebra.single x t = t • MonoidAlgebra.basis G k x := by
    simp [MonoidAlgebra.basis_apply]
  rw [h a, h b, map_smul, map_smul, LinearMap.smul_apply, characterPairing, Basis.constr_basis,
    Basis.constr_basis, smul_eq_mul, smul_eq_mul]
  ring

/-- A function multiplicative in each argument. -/
structure IsBicharacter (χ : G → G → k) : Prop where
  /-- It is multiplicative in the first argument. -/
  mul_left : ∀ a a' b, χ (a * a') b = χ a b * χ a' b
  /-- It is multiplicative in the second argument. -/
  mul_right : ∀ a b b', χ a (b * b') = χ a b * χ a b'
  /-- It is one at the unit on the left. -/
  one_left : ∀ b, χ 1 b = 1
  /-- It is one at the unit on the right. -/
  one_right : ∀ a, χ a 1 = 1

/-- The constant one is multiplicative in each argument. -/
theorem isBicharacter_one : IsBicharacter fun _ _ : G => (1 : k) :=
  ⟨by simp, by simp, by simp, by simp⟩

/-- A bicharacter gives a doublet. -/
theorem IsBicharacter.isDoubletPairing {χ : G → G → k} (h : IsBicharacter χ) :
    Hopf.IsDoubletPairing (characterPairing χ) where
  mul_left x y b := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add p q hp hq =>
      simp only [add_mul, map_add, LinearMap.add_apply, hp, hq, TensorProduct.map_add_left]
    | single a r =>
      induction y using MonoidAlgebra.induction_linear with
      | zero => simp
      | add p q hp hq =>
        simp only [mul_add, map_add, LinearMap.add_apply, hp, hq, TensorProduct.map_add_right]
      | single a' r' =>
        induction b using MonoidAlgebra.induction_linear with
        | zero => simp
        | add p q hp hq => simp only [map_add, hp, hq]
        | single c t =>
          simp [MonoidAlgebra.comul_single, characterPairing_single, h.mul_left]
          ring
  mul_right x b c := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
    | single a r =>
      induction b using MonoidAlgebra.induction_linear with
      | zero => simp
      | add p q hp hq =>
        simp only [add_mul, map_add, hp, hq, TensorProduct.map_add_right, LinearMap.add_apply]
      | single a' r' =>
        induction c using MonoidAlgebra.induction_linear with
        | zero => simp
        | add p q hp hq =>
          simp only [mul_add, map_add, hp, hq, TensorProduct.map_add_left, LinearMap.add_apply]
        | single c t =>
          simp [MonoidAlgebra.comul_single, characterPairing_single, h.mul_right]
          ring
  one_left b := by
    induction b using MonoidAlgebra.induction_linear with
    | zero => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | single c t => simp [MonoidAlgebra.one_def, characterPairing_single, h.one_left]
  one_right x := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
    | single c t => simp [MonoidAlgebra.one_def, characterPairing_single, h.one_right]

omit [CommGroup G] in
/-- A sum over the two factors of a coproduct may exchange them on a group algebra. -/
theorem sum_right_left_eq [Monoid G]
    (F : MonoidAlgebra k G →ₗ[k] MonoidAlgebra k G →ₗ[k] k) (m : MonoidAlgebra k G) :
    ∑ i ∈ (ℛ k m).index, F ((ℛ k m).right i) ((ℛ k m).left i) =
      ∑ i ∈ (ℛ k m).index, F ((ℛ k m).left i) ((ℛ k m).right i) := by
  have h : ∀ z : MonoidAlgebra k G,
      TensorProduct.lift F.flip (comul z) = TensorProduct.lift F (comul z) := fun z => by
    induction z using MonoidAlgebra.induction_linear with
    | zero => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | single c t =>
      rw [show MonoidAlgebra.single c t = t • MonoidAlgebra.single c (1 : k) by simp, map_smul,
        map_smul, map_smul]
      simp
  have e := h m
  rw [← (ℛ k m).eq, map_sum, map_sum] at e
  simpa using e

/-- Three bicharacters give a triplet. -/
theorem isTriplet_characterPairing {χ₀ χ₁ χ₂ : G → G → k} (h₀ : IsBicharacter χ₀)
    (h₁ : IsBicharacter χ₁) (h₂ : IsBicharacter χ₂) :
    Hopf.IsTriplet (characterPairing χ₀) (characterPairing χ₁) (characterPairing χ₂) := by
  refine ⟨h₀.isDoubletPairing, h₁.isDoubletPairing, h₂.isDoubletPairing, fun a b c => ?_⟩
  set P := characterPairing χ₀
  set Q := characterPairing χ₁
  set R := characterPairing χ₂
  let μ := LinearMap.mul k k
  refine Eq.trans (b := ∑ i ∈ (ℛ k a).index, ∑ j ∈ (ℛ k b).index, ∑ l ∈ (ℛ k c).index,
    P ((ℛ k a).left i) ((ℛ k b).left j) * Q ((ℛ k b).right j) ((ℛ k c).left l) *
      R ((ℛ k c).right l) ((ℛ k a).right i)) ?_
    (Finset.sum_congr rfl fun i _ => Eq.trans (b := ∑ j ∈ (ℛ k b).index, ∑ l ∈ (ℛ k c).index,
      P ((ℛ k a).left i) ((ℛ k b).right j) * Q ((ℛ k b).left j) ((ℛ k c).left l) *
        R ((ℛ k c).right l) ((ℛ k a).right i)) ?_ (Finset.sum_congr rfl fun j _ => ?_))
  · have h := sum_right_left_eq (∑ j ∈ (ℛ k b).index, ∑ l ∈ (ℛ k c).index,
      Q ((ℛ k b).right j) ((ℛ k c).left l) •
        μ.compl₁₂ (P.flip ((ℛ k b).left j)) (R ((ℛ k c).right l))) a
    simpa [μ, mul_comm, mul_left_comm, mul_assoc] using h
  · have h := sum_right_left_eq (∑ l ∈ (ℛ k c).index, R ((ℛ k c).right l) ((ℛ k a).right i) •
      μ.compl₁₂ (P ((ℛ k a).left i)) (Q.flip ((ℛ k c).left l))) b
    simpa [μ, mul_comm, mul_left_comm, mul_assoc] using h.symm
  · have h := sum_right_left_eq (P ((ℛ k a).left i) ((ℛ k b).right j) •
      μ.compl₁₂ (Q ((ℛ k b).left j)) (R.flip ((ℛ k a).right i))) c
    simpa [μ, mul_comm, mul_left_comm, mul_assoc] using h.symm

omit [CommGroup G] in
/-- A convolution product of forms at a group element is the product of their values. -/
theorem prod_toConv_single {X : Type*} (l : List X)
    (F : X → MonoidAlgebra k G →ₗ[k] k) (h : G) :
    (l.map fun x => toConv (F x)).prod (MonoidAlgebra.single h 1) =
      (l.map fun x => F x (MonoidAlgebra.single h 1)).prod := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons,
      LinearMap.convMul_apply, MonoidAlgebra.comul_single, ← ih]
    simp

variable [Fintype G] {g : ℕ} {X : Type*} [Fintype X]

/-- The product over the lists of one colour at multiples of the sum of the group is a sum over
colourings of the curves. -/
theorem prod_curves_smul_groupSum (L : Fin g → List X) (idx : X → Fin g)
    (hnd : ∀ i, (L i).Nodup) (hidx : ∀ i x, x ∈ L i ↔ idx x = i) (s : k)
    (F : X → MonoidAlgebra k G →ₗ[k] k) :
    ∏ i, ((L i).map fun x => toConv (F x)).prod (s • Hopf.groupSum k G) =
      s ^ g * ∑ u : Fin g → G, ∏ x, F x (MonoidAlgebra.single (u (idx x)) 1) := by
  classical
  calc
    _ = ∏ i, s * ∑ h : G, ((L i).map fun x => F x (MonoidAlgebra.single h 1)).prod := by
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul, Hopf.groupSum, map_sum]
      simp only [prod_toConv_single]
    _ = s ^ g * ∑ u : Fin g → G,
        ∏ i, ((L i).map fun x => F x (MonoidAlgebra.single (u i) 1)).prod := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Fintype.prod_sum]
    _ = _ := by
      refine congrArg _ (Finset.sum_congr rfl fun u _ => ?_)
      rw [← Finset.prod_fiberwise Finset.univ idx]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← List.prod_toFinset _ (hnd i)]
      refine Finset.prod_congr ?_ fun x hx => ?_
      · ext x
        simp [hidx]
      · rw [(Finset.mem_filter.1 hx).2]

omit [Fintype G] in
/-- In a group algebra the sign map sends a group element to a power of itself. -/
theorem signMap_single (ε : ℤˣ) (a : G) :
    Trisection.Code.signMap k ε (MonoidAlgebra.single a (1 : k)) =
      MonoidAlgebra.single (a ^ (ε : ℤ)) 1 := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;>
    simp [Trisection.Code.signMap, show ((-1 : ℤˣ) = 1) = False by decide]

omit [CommGroup G] [Fintype G] in
/-- The sum over a basis of the coordinate of one group element times a form in the basis vector
is the form at the element. -/
theorem sum_coord_mul (b : Basis (Fin (finrank k (MonoidAlgebra k G))) k (MonoidAlgebra k G))
    (f : MonoidAlgebra k G →ₗ[k] k) (v : MonoidAlgebra k G) :
    ∑ j, b.coord j v * f (b j) = f v := by
  conv_rhs => rw [← b.sum_repr v, map_sum]
  simp only [map_smul, smul_eq_mul, Basis.coord_apply]

/-- **The contraction by character pairings.**  With a multiple of the sum of the group on every
curve it is the sum over colourings of the curves of the products of the values at crossings. -/
theorem contraction_characterPairing (D : Trisection.Code g) (χ₀ χ₁ χ₂ : G → G → k) (s : k)
    {iA : Fin D.numAB ⊕ Fin D.numCA → Fin g} {iB : Fin D.numAB ⊕ Fin D.numBC → Fin g}
    {iC : Fin D.numBC ⊕ Fin D.numCA → Fin g} (hA : ∀ i x, x ∈ D.curveA i ↔ iA x = i)
    (hB : ∀ i x, x ∈ D.curveB i ↔ iB x = i) (hC : ∀ i x, x ∈ D.curveC i ↔ iC x = i) :
    D.stateSum (characterPairing χ₀) (characterPairing χ₁) (characterPairing χ₂)
        (s • Hopf.groupSum k G) (s • Hopf.groupSum k G) (s • Hopf.groupSum k G) =
      s ^ (3 * g) * ∑ u : Fin g → G, ∑ v : Fin g → G, ∑ w : Fin g → G,
        (∏ x, χ₀ (u (iA (Sum.inl x)) ^ (D.signAB x : ℤ)) (v (iB (Sum.inl x)))) *
        (∏ y, χ₁ (v (iB (Sum.inr y)) ^ (D.signBC y : ℤ)) (w (iC (Sum.inl y)))) *
        ∏ z, χ₂ (w (iC (Sum.inr z)) ^ (D.signCA z : ℤ)) (u (iA (Sum.inr z))) := by
  classical
  have hnd : ∀ {Y : Type} {L : Fin g → List Y}, (List.ofFn L).flatten.Nodup → ∀ i, (L i).Nodup :=
    fun h i => (List.nodup_flatten.1 h).1 _ (List.mem_ofFn.2 ⟨i, rfl⟩)
  set bk := Module.finBasis k (MonoidAlgebra k G) with hbk
  have e : ∀ (f : MonoidAlgebra k G →ₗ[k] MonoidAlgebra k G →ₗ[k] k) (ε : ℤˣ) (a b : G),
      ∑ j, bk.coord j (MonoidAlgebra.single a 1) *
          f (Trisection.Code.signMap k ε (bk j)) (MonoidAlgebra.single b 1) =
        f (MonoidAlgebra.single (a ^ (ε : ℤ)) 1) (MonoidAlgebra.single b 1) := fun f ε a b => by
    rw [← signMap_single ε a]
    exact sum_coord_mul bk ((f.flip (MonoidAlgebra.single b 1)).comp
      (Trisection.Code.signMap k ε)) _
  unfold Trisection.Code.stateSum
  have hsum : ∀ {α β : Type} (p : α → MonoidAlgebra k G →ₗ[k] k)
      (q : β → MonoidAlgebra k G →ₗ[k] k),
      Sum.elim (fun x => toConv (p x)) (fun y => toConv (q y)) = fun z => toConv (Sum.elim p q z) :=
    fun p q => funext fun z => by cases z <;> rfl
  simp only [hsum]
  simp only [prod_curves_smul_groupSum _ _ (hnd D.curveA_once.1) hA,
    prod_curves_smul_groupSum _ _ (hnd D.curveB_once.1) hB,
    prod_curves_smul_groupSum _ _ (hnd D.curveC_once.1) hC, Fintype.prod_sum_type,
    Sum.elim_inl, Sum.elim_inr, ← hbk]
  have e' : ∀ (χ : G → G → k) (ε : ℤˣ) (a b : G), χ (a ^ (ε : ℤ)) b =
      ∑ j, bk.coord j (MonoidAlgebra.single a 1) *
        characterPairing χ (Trisection.Code.signMap k ε (bk j)) (MonoidAlgebra.single b 1) :=
    fun χ ε a b => by rw [e, characterPairing_single, one_mul, one_mul]
  simp only [e', Fintype.prod_sum]
  simp only [Finset.mul_sum, Finset.sum_mul, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv
    { toFun := fun x => (x.2.2.2.2.2, x.2.2.2.2.1, x.2.2.2.1, x.2.2.1, x.2.1, x.1)
      invFun := fun x => (x.2.2.2.2.2, x.2.2.2.2.1, x.2.2.2.1, x.2.2.1, x.2.1, x.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun x => ?_
  simp only [Equiv.coe_fn_mk, Finset.prod_mul_distrib]
  ring

end HandleCalculus

end
