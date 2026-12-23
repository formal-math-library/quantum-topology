import Canon.Other.Proofs.Lemmas.HopfAlgebra.ModuleTrace
import Canon.Other.Proofs.Lemmas.HopfAlgebra.Quasitriangular
import Canon.Other.Proofs.Lemmas.QuantumInvariant.BeadState.Basic
import Canon.Other.Proofs.QuantumInvariant.Evaluation

/-!
# Pure tensors on lines of ends and the evaluation in modules

A line of named points coloured by modules carries a pure tensor once every name has a vector
and a functional in each of the modules. Every elementary tangle takes such a tensor to a sum of
such tensors: a crossing
acts by the legs of the R-matrix or of its inverse, an extremum pairs or inserts a basis and its
dual, with the balanced element on two of the four orientations.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped TensorProduct
open Function

namespace Canon.FinDimModule

open SlicedTangle BeadCalculus

universe u v

variable {k : Type u} [Field k] {H : Type v} [Ring H] [HopfAlgebra k H] {X : FinDimModule k H}
  {κ : Type*} {F : κ → FinDimModule k H}

/-- Of a vector and a functional the one that an end stands for. -/
def endVector : ∀ a : TangleEnd κ, F a.1 × Module.Dual k (F a.1) →
    (endObject F a : FinDimModule k H)
  | (_, true), p => p.1
  | (_, false), p => p.2

/-- The pure tensor on a line whose points have names with a vector and a functional each: of the
colours of a name only that of the point counts. -/
def endsVector (P : ℕ → ∀ c, F c × Module.Dual k (F c)) : ∀ t : List (TangleEnd κ), List ℕ →
    (endsObject F t : FinDimModule k H)
  | [], _ => (1 : k)
  | _ :: _, [] => 0
  | a :: t, n :: N => endVector a (P n a.1) ⊗ₜ[k] endsVector P t N

/-- An element acts on a vector, and through the antipode on a functional. -/
def pairAct (h : H) (p : X × Module.Dual k X) : X × Module.Dual k X :=
  (X.action h p.1, p.2 ∘ₗ X.action (HopfAlgebra.antipode k h))

/-- The action on an end is the action on its vector or functional. -/
theorem action_endVector : ∀ (a : TangleEnd κ) (h : H) (p : F a.1 × Module.Dual k (F a.1)),
    (endObject F a).action h (endVector a p) = endVector a (pairAct h p)
  | (_, true), _, _ => rfl
  | (_, false), _, _ => rfl

/-- Only the vectors and functionals at the names of a line matter. -/
theorem endsVector_congr {P Q : ℕ → ∀ c, F c × Module.Dual k (F c)} : ∀ (t : List (TangleEnd κ))
    {N : List ℕ}, (∀ n ∈ N, P n = Q n) → endsVector P t N = endsVector Q t N
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | a :: t, n :: N, h => by
    simp only [endsVector, h n List.mem_cons_self,
      endsVector_congr t fun m hm => h m (List.mem_cons_of_mem _ hm)]
    rfl

/-- The rebracketing of a concatenation takes a pure tensor to the product of its two parts. -/
theorem appendIso_hom_endsVector (P : ℕ → ∀ c, F c × Module.Dual k (F c)) :
    ∀ (s t : List (TangleEnd κ)) (N M : List ℕ), N.length = s.length →
      (tensorListAppendIso (endObject F) s t).hom.hom.hom.hom
          (endsVector P (s ++ t) (N ++ M)) =
        endsVector P s N ⊗ₜ[k] endsVector P t M
  | [], t, [], M, _ => rfl
  | a :: s, t, n :: N, M, h => by
    show (α_ (endObject F a : FinDimModule k H)
      (endsObject F s) (endsObject F t)).inv.hom.hom.hom
        (endVector a (P n a.1) ⊗ₜ[k]
      (tensorListAppendIso (endObject F) s t).hom.hom.hom.hom
        (endsVector P (s ++ t) (N ++ M))) = _
    rw [appendIso_hom_endsVector P s t N M (by simpa using h)]
    rfl

/-- The inverse rebracketing joins two pure tensors. -/
theorem appendIso_inv_endsVector (P : ℕ → ∀ c, F c × Module.Dual k (F c)) (s t : List (TangleEnd κ))
    (N M : List ℕ) (h : N.length = s.length) :
    (tensorListAppendIso (endObject F) s t).inv.hom.hom.hom
        (endsVector P s N ⊗ₜ[k] endsVector P t M) =
      endsVector P (s ++ t) (N ++ M) := by
  rw [← appendIso_hom_endsVector P s t N M h]
  exact congrArg
    (fun f : endsObject F (s ++ t) ⟶ endsObject F (s ++ t) =>
      f.hom.hom.hom (endsVector P (s ++ t) (N ++ M))) (Iso.hom_inv_id _)

/-- A morphism beside identities acts on the middle of a pure tensor. -/
theorem padEnds_endsVector {ι : Type*} (l r : List (TangleEnd κ))
    {s t : List (TangleEnd κ)}
    (f : endsObject F s ⟶ endsObject F t)
    {A N N' B : List ℕ} {P : ℕ → ∀ c, F c × Module.Dual k (F c)} (hA : A.length = l.length)
    (hN : N.length = s.length) (hN' : N'.length = t.length) (S : Finset ι) (c : ι → k)
    (Q : ι → ℕ → ∀ c, F c × Module.Dual k (F c))
    (hf : f.hom.hom.hom (endsVector P s N) = ∑ i ∈ S, c i • endsVector (Q i) t N')
    (hQ : ∀ i ∈ S, ∀ n ∈ A ++ B, Q i n = P n) :
    (padEnds F l r f).hom.hom.hom
        (endsVector P (l ++ (s ++ r)) (A ++ (N ++ B))) =
      ∑ i ∈ S, c i • endsVector (Q i) (l ++ (t ++ r)) (A ++ (N' ++ B)) := by
  show (tensorListAppendIso (endObject F) l (t ++ r)).inv.hom.hom.hom
    (((tensorListAppendIso (endObject F) s r).hom ≫
        f ▷ endsObject F r ≫
        (tensorListAppendIso (endObject F) t r).inv).hom.hom.hom.lTensor _
      ((tensorListAppendIso (endObject F) l (s ++ r)).hom.hom.hom.hom
        (endsVector P (l ++ (s ++ r)) (A ++ (N ++ B))))) = _
  rw [appendIso_hom_endsVector P l (s ++ r) A _ hA]
  show (tensorListAppendIso (endObject F) l (t ++ r)).inv.hom.hom.hom
    (endsVector P l A ⊗ₜ[k]
    (tensorListAppendIso (endObject F) t r).inv.hom.hom.hom (f.hom.hom.hom.rTensor _
      ((tensorListAppendIso (endObject F) s r).hom.hom.hom.hom
        (endsVector P (s ++ r) (N ++ B))))) = _
  rw [appendIso_hom_endsVector P s r N B hN]
  show (tensorListAppendIso (endObject F) l (t ++ r)).inv.hom.hom.hom
    (endsVector P l A ⊗ₜ[k]
    (tensorListAppendIso (endObject F) t r).inv.hom.hom.hom
      (f.hom.hom.hom (endsVector P s N) ⊗ₜ[k] endsVector P r B)) = _
  rw [hf, TensorProduct.sum_tmul, map_sum, TensorProduct.tmul_sum, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← TensorProduct.smul_tmul', map_smul, TensorProduct.tmul_smul, map_smul,
    endsVector_congr r (fun n hn => (hQ i hi n (List.mem_append_right _ hn)).symm),
    appendIso_inv_endsVector (Q i) t r N' B hN',
    endsVector_congr l (fun n hn => (hQ i hi n (List.mem_append_left _ hn)).symm),
    appendIso_inv_endsVector (Q i) l (t ++ r) A _ hA]

/-- An endomorphism moves across the sum over a basis and its dual. -/
theorem sum_coord_comp_tmul {V ι : Type*} [AddCommGroup V] [Module k V] [Fintype ι]
    (b : Module.Basis ι k V) (A B : Module.End k V) :
    ∑ i, (b.coord i ∘ₗ A) ⊗ₜ[k] B (b i) = ∑ i, b.coord i ⊗ₜ[k] B (A (b i)) := by
  have : Module.Finite k V := Module.Finite.of_basis b
  apply (dualTensorHomEquiv k V V).injective
  refine LinearMap.ext fun x => ?_
  simp only [map_sum, LinearMap.sum_apply]
  show ∑ i, b.coord i (A x) • B (b i) = ∑ i, b.coord i x • B (A (b i))
  simp only [← map_smul, ← map_sum, Module.Basis.coord_apply, b.sum_repr]

variable {R : H ⊗[k] H} {v : H} (hv : IsRibbonElement R v)

/-- The antipode of the balanced element, on a sum for the R-matrix. -/
theorem antipode_balancedElement_eq :
    HopfAlgebra.antipode k (balancedElement hv) =
      ribbonInv hv * ∑ e ∈ crossingLegs hv true, e.1 * HopfAlgebra.antipode k e.2 := by
  have hR : R = ∑ e ∈ crossingLegs hv true, e.1 ⊗ₜ[k] e.2 := crossingElement_eq_sum hv true
  have hu : drinfeldElement R =
      ∑ e ∈ crossingLegs hv true, HopfAlgebra.antipode k e.2 * e.1 := by
    conv_lhs => rw [hR]
    simp [drinfeldElement]
  rw [balancedElement, HopfAlgebra.antipode_mul_antidistrib, hu, map_sum]
  refine congrArg₂ (· * ·) (antipode_ribbonInv hv) ?_
  have h := congrArg (TensorProduct.lift ((LinearMap.mul k H).compl₂ (HopfAlgebra.antipode k)))
    hv.isUniversalRMatrix.map_antipode_antipode
  rw [hR] at h
  simpa [HopfAlgebra.antipode_mul_antidistrib] using h

/-- The vectors and functionals after a crossing whose left strand has the name `n`. -/
def crossPairs (o : Bool) (n m : ℕ) (e : H × H) (P : ℕ → ∀ c, F c × Module.Dual k (F c)) :
    ℕ → ∀ c, F c × Module.Dual k (F c) :=
  update (update P n fun c => pairAct (if o then e.1 else e.2) (P n c)) m
    fun c => pairAct (if o then e.2 else e.1) (P m c)

/-- A crossing acts on a pure tensor by the legs of its element. -/
theorem eval_crossing_endsVector (a b : TangleEnd κ) (o : Bool) {n m : ℕ} (hnm : n ≠ m)
    (P : ℕ → ∀ c, F c × Module.Dual k (F c)) :
    letI := braidedCategory hv.isUniversalRMatrix
    letI := rigidCategory hv.isUniversalRMatrix.antipode_bijective
    letI := ribbonCategory hv
    ((Generator.crossing a b o).eval F (noCouponMap _)).hom.hom.hom
        (endsVector P [a, b] [n, m]) =
      ∑ e ∈ crossingLegs hv o, (1 : k) • endsVector (crossPairs o n m e P) [b, a] [m, n] := by
  let := braidedCategory hv.isUniversalRMatrix
  let := rigidCategory hv.isUniversalRMatrix.antipode_bijective
  let := ribbonCategory hv
  set A : FinDimModule k H := endObject F a with hA
  set B : FinDimModule k H := endObject F b with hB
  have key : (crossingMap F a b o).hom.hom.hom
      (endVector a (P n a.1) ⊗ₜ[k] endVector b (P m b.1)) =
      ∑ e ∈ crossingLegs hv o, endVector b (crossPairs o n m e P m b.1) ⊗ₜ[k]
        endVector a (crossPairs o n m e P n a.1) := by
    cases o
    · rw [show crossingMap F a b false =
          (braiding hv.isUniversalRMatrix.reverse A B).hom by
        rw [braiding_reverse]; rfl]
      show braidingMap A B (tensorFlip k (crossingElement hv false))
        (endVector a (P n a.1) ⊗ₜ[k] endVector b (P m b.1)) = _
      rw [crossingElement_eq_sum]
      simp [crossPairs, hnm, tensorFlip]
      exact Finset.sum_congr rfl fun e _ =>
        congrArg₂ (· ⊗ₜ[k] ·) (action_endVector b e.1 (P m b.1)) (action_endVector a e.2 (P n a.1))
    · show braidingMap A B R (endVector a (P n a.1) ⊗ₜ[k] endVector b (P m b.1)) = _
      conv_lhs => rw [show R = crossingElement hv true from rfl, crossingElement_eq_sum]
      simp only [map_sum, LinearMap.sum_apply, braidingMap_tmul, crossPairs, if_true,
        update_self, update_of_ne hnm]
      exact Finset.sum_congr rfl fun e _ =>
        congrArg₂ (· ⊗ₜ[k] ·) (action_endVector b e.2 (P m b.1)) (action_endVector a e.1 (P n a.1))
  show (endObject F b ◁ (ρ_ A).inv).hom.hom.hom
    ((crossingMap F a b o).hom.hom.hom (endVector a (P n a.1) ⊗ₜ[k]
      ((1 : k) • endVector b (P m b.1)))) = _
  rw [one_smul, key, map_sum]
  simp only [one_smul]
  rfl

/-- A minimum inserts a basis and its dual. -/
theorem eval_cup_endsVector [DecidableEq κ] (a : TangleEnd κ) {p q : ℕ}
    (P : ℕ → ∀ c, F c × Module.Dual k (F c)) :
    letI := braidedCategory hv.isUniversalRMatrix
    letI := rigidCategory hv.isUniversalRMatrix.antipode_bijective
    letI := ribbonCategory hv
    ((Generator.cup a).eval F (noCouponMap _)).hom.hom.hom
        (endsVector P [] []) =
      ∑ i, (1 : k) • endsVector
        (update (update P p (update (P p) a.1
            ((F a.1).action (capValue hv (!a.2)) (Module.Basis.ofVectorSpace k (F a.1) i),
              (Module.Basis.ofVectorSpace k (F a.1)).coord i))) q
          (update (P q) a.1
            ((F a.1).action (capValue hv (!a.2)) (Module.Basis.ofVectorSpace k (F a.1) i),
              (Module.Basis.ofVectorSpace k (F a.1)).coord i))) [a, a.flip] [p, q] := by
  let := braidedCategory hv.isUniversalRMatrix
  let := rigidCategory hv.isUniversalRMatrix.antipode_bijective
  let := ribbonCategory hv
  have hp : ∀ w, update (update P p (update (P p) a.1 w)) q (update (P q) a.1 w) p a.1 = w :=
    fun w => by rcases eq_or_ne p q with rfl | hpq <;> simp [*]
  have hq : ∀ w, update (update P p (update (P p) a.1 w)) q (update (P q) a.1 w) q a.flip.1 = w :=
    fun w => (congrFun (update_self ..) _).trans (update_self ..)
  simp only [endsVector, hp]
  refine Eq.trans ?_ (Finset.sum_congr rfl fun i _ =>
    (congrArg (fun w => (1 : k) • endVector a _ ⊗ₜ[k] (endVector a.flip w ⊗ₜ[k] (1 : k)))
      (hq (_, (Module.Basis.ofVectorSpace k (F a.1)).coord i))).symm)
  clear hp hq
  obtain ⟨c, _ | _⟩ := a
  all_goals
    set X := F c
    set b := Module.Basis.ofVectorSpace k X
  · show (dualModule X ◁ (ρ_ X).inv).hom.hom.hom
      ((X.action (ribbonInv hv)).lTensor (Module.Dual k X)
        (braidingMap X (dualModule X) R (coevaluation k X 1))) = _
    have key : (X.action (ribbonInv hv)).lTensor (Module.Dual k X)
        (braidingMap X (dualModule X) R (coevaluation k X 1)) =
        ∑ i, b.coord i ⊗ₜ[k] X.action (capValue hv true) (b i) := by
      have hR : braidingMap X (dualModule X) R =
          ∑ e ∈ crossingLegs hv true, braidingMap X (dualModule X) (e.1 ⊗ₜ[k] e.2) :=
        (congrArg _ (crossingElement_eq_sum hv true)).trans (map_sum _ _ _)
      refine (congrArg (fun L => (X.action (ribbonInv hv)).lTensor (Module.Dual k X)
        (L (coevaluation k X 1))) hR).trans ?_
      refine (congrArg ((X.action (ribbonInv hv)).lTensor (Module.Dual k X))
        (LinearMap.sum_apply _ _ _)).trans ((map_sum _ _ _).trans ?_)
      have hterm : ∀ e : H × H, (X.action (ribbonInv hv)).lTensor (Module.Dual k X)
          (braidingMap X (dualModule X) (e.1 ⊗ₜ[k] e.2) (coevaluation k X 1)) =
          ∑ i, b.coord i ⊗ₜ[k]
            X.action (ribbonInv hv * (e.1 * HopfAlgebra.antipode k e.2)) (b i) := fun e => by
        rw [coevaluation_apply_one]
        refine ((congrArg ((X.action (ribbonInv hv)).lTensor (Module.Dual k X))
          (map_sum _ _ _)).trans (map_sum _ _ _)).trans ?_
        refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
          ((sum_coord_comp_tmul b (X.action (HopfAlgebra.antipode k e.2))
            (X.action (ribbonInv hv * e.1))).trans (Finset.sum_congr rfl fun i _ => ?_))
        · rw [map_mul]
          rfl
        · rw [← mul_assoc, map_mul (X.action) (ribbonInv hv * e.1)]
          rfl
      refine (Finset.sum_congr rfl fun e _ => hterm e).trans ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← TensorProduct.tmul_sum, show capValue hv true = _ from antipode_balancedElement_eq hv]
      simp [Finset.mul_sum, map_sum]
    refine (congrArg _ key).trans ((map_sum _ _ _).trans (Finset.sum_congr rfl fun i _ => ?_))
    simp [capValue]
    rfl
  · show (X ◁ (ρ_ (dualModule X)).inv).hom.hom.hom (coevaluation k X 1) = _
    rw [coevaluation_apply_one]
    refine (map_sum _ _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
    simp only [capValue, Bool.not_true, Bool.false_eq_true, if_false, map_one,
      Module.End.one_apply]
    refine Eq.symm ((one_smul _ _).trans ?_)
    rfl

/-- A maximum pairs its two ends. -/
theorem eval_cap_endsVector (a : TangleEnd κ) (n m : ℕ) (P : ℕ → ∀ c, F c × Module.Dual k (F c)) :
    letI := braidedCategory hv.isUniversalRMatrix
    letI := rigidCategory hv.isUniversalRMatrix.antipode_bijective
    letI := ribbonCategory hv
    ((Generator.cap a).eval F (noCouponMap _)).hom.hom.hom
        (endsVector P [a, a.flip] [n, m]) =
      (P (if a.2 then m else n) a.1).2
          ((F a.1).action (cupValue hv (!a.2)) (P (if a.2 then n else m) a.1).1) •
        endsVector P [] [] := by
  let := braidedCategory hv.isUniversalRMatrix
  let := rigidCategory hv.isUniversalRMatrix.antipode_bijective
  let := ribbonCategory hv
  rcases a with ⟨c, _ | _⟩
  · show contractLeft k (F c) ((P n c).2 ⊗ₜ[k] ((1 : k) • (P m c).1)) = _
    simp [cupValue, endsVector]
    exact (mul_one _).symm
  · show contractLeft k (F c) (braidingMap (F c) (dualModule (F c)) R
      (((F c).action (ribbonInv hv)).rTensor (Module.Dual k (F c))
        ((P n c).1 ⊗ₜ[k] ((1 : k) • (P m c).2)))) = _
    rw [one_smul, LinearMap.rTensor_tmul]
    refine (contractLeft_braidingMap_dualModule (F c) R _ _).trans ?_
    rw [← Module.End.mul_apply, ← map_mul]
    simp [cupValue, endsVector, balancedElement, ribbonInv]
    exact (mul_one _).symm

end Canon.FinDimModule

end
