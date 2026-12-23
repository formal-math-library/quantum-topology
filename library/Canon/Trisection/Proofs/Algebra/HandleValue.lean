/-
The value of a code in handle form for the triplet of a morphism out of a Drinfeld double.
-/
import Canon.Hopf.DoubleTriplet
import Canon.Lemmas.HandleCalculus.CCC.AlgebraHandleWeights
import Canon.Lemmas.HandleCalculus.TripletBracket.Double
import Canon.Lemmas.Hopf.BialgHomAntipode
import Canon.Trisection.Proofs.Algebra.GaussLegs
import Canon.Trisection.Proofs.Algebra.HandleCodeCount

/-!
# The value of a code in handle form as a bead value

For semisimple `H` and `K` and `φ : D(H) → K` the value of a code in handle form for the triplet
of `φ`, with the cotraces on the curves, is a power of `dim H` times the bead value of the link
of the code: the strands carry the trace form of `K` behind `φ`, the circles that of `D(H)`.

## Main results

* `HandleCalculus.HandleForm.value_doubleTriplet_eq_gaussValue`.
-/

open Coalgebra HopfAlgebra WithConv TensorProduct

noncomputable section

namespace HandleCalculus

universe u

section General

variable {k M N : Type*} [Field k] [AddCommGroup M] [Module k M] [Coalgebra k M] [AddCommGroup N]
  [Module k N]

/-- Forms in coordinates are resolved on the curves of a colour: on one kind of crossing a
linear family at the basis vectors meets the coordinates of the vectors `v`, on the other the
coordinate forms of the colour meet their coefficients `r`. -/
theorem sum_sum_curvesForm_apply {g : ℕ} {X Z κ κ' : Type*} [Fintype X] [DecidableEq X]
    [Fintype Z] [DecidableEq Z] [Fintype κ] [Fintype κ'] (L : Fin g → List (X ⊕ Z))
    (hL : (List.ofFn L).flatten.Nodup ∧ ∀ x, x ∈ (List.ofFn L).flatten) (Λ : M)
    (bN : Module.Basis κ k N) (v : X → N) (P : X → N →ₗ[k] Module.Dual k M)
    (bM : Module.Basis κ' k M) (ζ : Z → Module.Dual k M) :
    ∑ b : X → κ, ∑ c : Z → κ', ((∏ x, bN.coord (b x) (v x)) * ∏ z, ζ z (bM (c z))) *
        curvesValue (k := k) (A := M) L Λ (Sum.elim
          (fun x => (toConv (P x (bN (b x))) : WithConv (M →ₗ[k] k)))
          fun z => toConv (bM.coord (c z))) =
      curvesValue (k := k) (A := M) L Λ (Sum.elim (fun x => toConv (P x (v x))) fun z => toConv (ζ z)) := by
  classical
  let G := (curvesForm (k := k) L hL Λ).currySum
  have hG : ∀ (w : X → Module.Dual k M) (u : Z → Module.Dual k M),
      G w u = curvesValue (k := k) L Λ
        (Sum.elim (fun x => toConv (w x)) fun z => toConv (u z)) := by
    intro w u
    simp only [G, MultilinearMap.currySum_apply', curvesForm_apply]
    refine Finset.prod_congr rfl fun i _ => ?_
    refine congrArg (fun l : List (WithConv (M →ₗ[k] k)) => l.prod.ofConv Λ)
      (List.map_congr_left fun x _ => ?_)
    cases x <;> rfl
  simp only [← hG]
  have hv : (fun x => P x (v x)) = fun x => ∑ i, bN.coord i (v x) • P x (bN i) := funext fun x => by
    conv_lhs => rw [← bN.sum_repr (v x), map_sum]
    simp [map_smul]
  have hζ : ζ = fun z => ∑ i, ζ z (bM i) • bM.coord i :=
    funext fun z => (bM.sum_dual_apply_smul_coord (ζ z)).symm
  conv_rhs => rw [hv, MultilinearMap.map_sum]
  simp only [MultilinearMap.map_smul_univ, sum_apply, smul_apply,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  conv_rhs => rw [hζ, MultilinearMap.map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [MultilinearMap.map_smul_univ, smul_eq_mul]
  ring

/-- Reversed products of images over a concatenation agree if they do on the pieces. -/
theorem prod_reverse_map_flatMap {A V X Y : Type*} [Monoid A] (L : List V) (c : V → List X)
    (d : V → List Y) (f : X → A) (f' : Y → A)
    (h : ∀ v, ((c v).map f).reverse.prod = ((d v).map f').reverse.prod) :
    ((L.flatMap c).map f).reverse.prod = ((L.flatMap d).map f').reverse.prod := by
  induction L with
  | nil => rfl
  | cons v L ih => simp [List.map_append, List.reverse_append, ih, h v]

end General

namespace HandleForm

variable {k H K : Type u} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
  {p q g : ℕ} (F : HandleForm p q g)

/-- The pair of legs at a crossing of the link, for the index `i` of the basis. -/
def legs (c : F.Crossing) (i : Fin (Module.finrank k H)) :
    Hopf.DrinfeldDouble k H × Hopf.DrinfeldDouble k H :=
  let h := Hopf.DrinfeldDouble.inr k H (Module.finBasis k H i)
  let f := Hopf.DrinfeldDouble.inl k H
    ((Hopf.Dual.linearEquiv k H).symm ((Module.finBasis k H).coord i))
  match c with
  | .inl ⟨a, t, _⟩ => if F.signA ⟨a, t⟩ = 1 then (antipode k h, antipode k f) else (h, f)
  | .inr (w, false) => if F.signW w = 1 then (antipode k h, antipode k f) else (h, f)
  | .inr (_, true) => (h, f)

/-- The element of `H` at a crossing with a `β`-curve. -/
private def betaVec (f : F.Crossing → Fin (Module.finrank k H)) : F.CrossB → Hopf.Cop k H
  | .inl ⟨i, j⟩ => ((List.ofFn fun t =>
      antipode k (Module.finBasis k H (f (.inl ⟨i, t, j⟩)))).prod : H)
  | .inr w => (antipode k (Module.finBasis k H (f (.inr (w, true)))) : H)

/-- The form on `H` at a crossing with an `α`-curve. -/
private def alphaVec (f : F.Crossing → Fin (Module.finrank k H)) :
    F.CrossA → Hopf.OpCop k (Hopf.Dual k H)
  | .inl ⟨i, t⟩ => ((List.ofFn fun j => (Hopf.Dual.linearEquiv k H).symm
      ((Module.finBasis k H).coord (f (.inl ⟨i, t, j⟩)))).prod : Hopf.Dual k H)
  | .inr w => ((Hopf.Dual.linearEquiv k H).symm
      ((Module.finBasis k H).coord (f (.inr (w, false)))) : Hopf.Dual k H)

/-- The element of the double that a crossing puts on a `κ`-curve. -/
private def curveBead (f : F.Crossing → Fin (Module.finrank k H)) :
    F.CrossB ⊕ F.CrossA → Hopf.DrinfeldDouble k H :=
  Sum.elim
    (fun y => Trisection.Code.signMap k (F.code.signBC y)
      (Hopf.DrinfeldDouble.inr k H (F.betaVec f y)))
    fun z => Trisection.Code.signMap k (F.code.signCA z)
      (Hopf.DrinfeldDouble.inl k H (F.alphaVec f z))

/-- The trace form of the double at the product round a dotted handle. -/
def circleWeight (f : F.Crossing → Fin (Module.finrank k H)) (i : Fin q) : k :=
  (LinearMap.trace k (Hopf.DrinfeldDouble k H) ∘ₗ LinearMap.mul k (Hopf.DrinfeldDouble k H))
    (Hopf.DrinfeldDouble.inl k H ((List.ofFn fun t => (Hopf.Dual.linearEquiv k H).symm
        ((Module.finBasis k H).coord (f (.inr (⟨i, t⟩, true))))).prod : Hopf.Dual k H) *
      Hopf.DrinfeldDouble.inr k H
        (List.ofFn fun t => Module.finBasis k H (f (.inr (⟨i, t⟩, false)))).reverse.prod)

/-- The beads at the crossings of a link. -/
def linkBead (f : F.Crossing → Fin (Module.finrank k H)) (x : F.Crossing × Bool) :
    Hopf.DrinfeldDouble k H :=
  if x.2 then (if F.positive x.1 then (F.legs x.1 (f x.1)).1
    else antipode k (F.legs x.1 (f x.1)).1)
  else (F.legs x.1 (f x.1)).2

/-- Each pair of legs has the tensor of the canonical R-matrix. -/
theorem sum_legs (c : F.Crossing) :
    ∑ i, (F.legs (k := k) (H := H) c i).1 ⊗ₜ[k] (F.legs c i).2 =
      Hopf.DrinfeldDouble.rMatrix k H := by
  have h0 := Hopf.DrinfeldDouble.rMatrix_eq_sum k H (Module.finBasis k H)
  have h1 := (Hopf.DrinfeldDouble.isUniversalRMatrix_rMatrix k H).map_antipode
  rw [h0, map_sum] at h1
  simp only [TensorProduct.map_tmul] at h1
  rcases c with ⟨a, t, j⟩ | ⟨w, b⟩
  · by_cases h : F.signA ⟨a, t⟩ = 1
    · simp only [legs, if_pos h]
      exact h1.trans h0.symm
    · simp only [legs, if_neg h]
      exact h0.symm
  · cases b
    · by_cases h : F.signW w = 1
      · simp only [legs, if_pos h]
        exact h1.trans h0.symm
      · simp only [legs, if_neg h]
        exact h0.symm
    · exact h0.symm

/-- The inclusion of forms takes products of lists to products. -/
theorem inl_prod (L : List (Hopf.Dual k H)) :
    Hopf.DrinfeldDouble.inl k H L.prod = (L.map (Hopf.DrinfeldDouble.inl k H)).prod := by
  induction L with
  | nil => exact Hopf.DrinfeldDouble.inl_one k H
  | cons x L ih => rw [List.prod_cons, ← Hopf.DrinfeldDouble.inl_mul_inl, List.map_cons,
      List.prod_cons, ih]

/-- The inclusion of the algebra takes products of lists to products. -/
theorem inr_prod (L : List H) :
    Hopf.DrinfeldDouble.inr k H L.prod = (L.map (Hopf.DrinfeldDouble.inr k H)).prod := by
  induction L with
  | nil => exact Hopf.DrinfeldDouble.inr_one k H
  | cons x L ih => rw [List.prod_cons, ← Hopf.DrinfeldDouble.inr_mul_inr, List.map_cons,
      List.prod_cons, ih]

/-- Behind the antipode the crossings of a meeting give the beads of its passages. -/
private theorem antipode_meet (hS : Hopf.IsInvolutory k H)
    (f : F.Crossing → Fin (Module.finrank k H))
    (y : ((Σ i, Fin (F.n i)) ⊕ (Σ i, Fin (F.m i))) ⊕ (Σ i, Fin (F.r i))) :
    ((F.codeMeet y).map fun x => antipode k (F.curveBead f x)).reverse.prod =
      ((F.linkMeet y).map (F.linkBead f)).reverse.prod := by
  have hSS : ∀ x : Hopf.DrinfeldDouble k H, antipode k (antipode k x) = x :=
    Hopf.DrinfeldDouble.isInvolutory k H hS
  have hr : ∀ h : H, Hopf.DrinfeldDouble.inr k H (antipode k h) =
      antipode k (Hopf.DrinfeldDouble.inr k H h) :=
    fun h => (Hopf.DrinfeldDouble.antipode_inr k H h).symm
  rcases y with (⟨i, t⟩ | ⟨i, j⟩) | w
  · rcases Int.units_eq_one_or (F.signA ⟨i, t⟩) with h | h <;>
      simp [codeMeet, linkMeet, signOrder, curveBead, linkBead, alphaVec, legs, code, h,
        Trisection.Code.signMap, show (-1 : ℤˣ) ≠ 1 by decide, inl_prod, antipode_prod,
        List.map_ofFn, Function.comp_def, List.map_reverse, hSS]
  · rcases Int.units_eq_one_or (F.signB ⟨i, j⟩) with h | h
    all_goals
      simp only [codeMeet, linkMeet, signOrder, curveBead, linkBead, betaVec, code, h,
        Trisection.Code.signMap, show (-1 : ℤˣ) ≠ 1 by decide, if_true, if_false, List.map_cons,
        List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append, List.prod_singleton,
        Sum.elim_inl, LinearMap.id_apply, List.map_ofFn, List.map_reverse, List.reverse_reverse,
        Function.comp_def, inr_prod, antipode_prod, hr, hSS]
    · refine congrArg (fun l : List _ => l.reverse.prod) (congrArg List.ofFn (funext fun t => ?_))
      rcases Int.units_eq_one_or (F.signA ⟨i, t⟩) with h' | h' <;>
        simp [positive, legs, h, h', show (-1 : ℤˣ) ≠ 1 by decide,
          show (1 : ℤˣ) ≠ -1 by decide, hSS]
    · refine congrArg List.prod (congrArg List.ofFn (funext fun t => ?_))
      rcases Int.units_eq_one_or (F.signA ⟨i, t⟩) with h' | h' <;>
        simp [positive, legs, h, h', show (-1 : ℤˣ) ≠ 1 by decide]
  · rcases Int.units_eq_one_or (F.signW w) with h | h <;> cases hb : F.alphaBefore w <;>
      simp [codeMeet, linkMeet, curveBead, linkBead, alphaVec, betaVec, legs, positive, code, h,
        hb, Trisection.Code.signMap, show (-1 : ℤˣ) ≠ 1 by decide,
        show (1 : ℤˣ) ≠ -1 by decide, hr, hSS]

/-- The product round a dotted handle is the word of its circle. -/
theorem circleWeight_eq (hS : Hopf.IsInvolutory k H)
    (f : F.Crossing → Fin (Module.finrank k H)) (i : Fin q) :
    F.circleWeight f i = (LinearMap.trace k (Hopf.DrinfeldDouble k H) ∘ₗ
      LinearMap.mul k (Hopf.DrinfeldDouble k H))
        ((F.circle i).map (F.linkBead f)).reverse.prod := by
  have hSS : ∀ x : Hopf.DrinfeldDouble k H, antipode k (antipode k x) = x :=
    Hopf.DrinfeldDouble.isInvolutory k H hS
  unfold circleWeight
  rw [circle, List.map_append, List.reverse_append, List.prod_append, List.map_reverse,
    List.reverse_reverse, List.map_ofFn, List.map_ofFn, inl_prod, inr_prod, List.map_reverse,
    List.map_ofFn, List.map_ofFn]
  refine congrArg _ (congrArg₂ (· * ·) rfl ?_)
  refine congrArg (fun l : List _ => l.reverse.prod) (congrArg List.ofFn (funext fun t => ?_))
  rcases Int.units_eq_one_or (F.signW ⟨i, t⟩) with h | h <;>
    simp [linkBead, legs, positive, h, show (-1 : ℤˣ) ≠ 1 by decide,
      show (1 : ℤˣ) ≠ -1 by decide, hSS]

/-- Choices of indices at the dual and at the dotted handles are choices at the crossings. -/
private def crossingFamily {ι : Type*} :
    (∀ i, Fin (F.n i) × Fin (F.m i) → ι) × (∀ i, (Fin (F.r i) → ι) × (Fin (F.r i) → ι)) ≃
      (F.Crossing → ι) where
  toFun w := Sum.elim (fun c => w.1 c.1 c.2)
    fun c => bif c.2 then (w.2 c.1.1).2 c.1.2 else (w.2 c.1.1).1 c.1.2
  invFun f := (fun i c => f (.inl ⟨i, c⟩),
    fun i => (fun t => f (.inr (⟨i, t⟩, false)), fun t => f (.inr (⟨i, t⟩, true))))
  left_inv w := rfl
  right_inv f := by
    funext c
    rcases c with ⟨i, c⟩ | ⟨⟨i, t⟩, b⟩
    · rfl
    · cases b <;> rfl

variable [CharZero k] [IsAlgClosed k] [IsSemisimpleRing H] [Ring K] [HopfAlgebra k K]
  [FiniteDimensional k K] [IsSemisimpleRing K]

open Module (finBasis finrank)

/-- The curves of the first two colours contracted: a power of the dimension and, for every
choice of indices at the crossings, the coordinates of the two kinds of vectors. -/
private theorem contract_handles {e : H} (hl : Hopf.IsLeftIntegral k e)
    (hr : Hopf.IsRightIntegral k e) (hε : counit (R := k) e = 1)
    (P : F.CrossB → WithConv (Hopf.Cop k H →ₗ[k] k))
    (Q : F.CrossA → WithConv (Hopf.OpCop k (Hopf.Dual k H) →ₗ[k] k)) :
    ∑ a : Fin p → Fin (finrank k (Hopf.OpCop k (Hopf.Dual k H))),
      curvesValue F.code.curveA
        (Hopf.OpCop.of k (Hopf.Dual k H) (toConv (LinearMap.trace k H ∘ₗ LinearMap.mul k H)))
        (Sum.elim (fun x => toConv ((finBasis k (Hopf.OpCop k (Hopf.Dual k H))).coord (a x))) Q) *
      curvesValue (A := Hopf.Cop k H) F.code.curveB ((finrank k H : k) • e : H)
        (Sum.elim (fun x => toConv (Hopf.evalPairing (k := k) (H := H)
          (Trisection.Code.signMap k (F.code.signAB x)
            (finBasis k (Hopf.OpCop k (Hopf.Dual k H)) (a x))))) P) =
      (finrank k H : k) ^ p * ∑ f : F.Crossing → Fin (finrank k H),
        (∏ i, F.circleWeight f i) * ((∏ y, P y (F.betaVec f y)) * ∏ z, Q z (F.alphaVec f z)) := by
  classical
  have hs : Trisection.Code.signMap k (1 : ℤˣ) =
      (LinearMap.id : Hopf.OpCop k (Hopf.Dual k H) →ₗ[k] _) := if_pos rfl
  simp only [curvesValue, code, hs, LinearMap.id_apply, Fin.prod_univ_add, Fin.append_left,
    Fin.append_right, List.map_cons, List.map_ofFn, List.prod_cons, Function.comp_def,
    Sum.elim_inl, Sum.elim_inr]
  rw [Finset.sum_congr rfl fun a _ => mul_mul_mul_comm _ _ _ _, ← Finset.sum_mul]
  simp only [← Finset.prod_mul_distrib]
  refine (congrArg₂ (· * ·) ((Fintype.prod_sum fun (i : Fin p)
      (a : Fin (finrank k (Hopf.OpCop k (Hopf.Dual k H)))) =>
        (toConv ((finBasis k (Hopf.OpCop k (Hopf.Dual k H))).coord a) *
            (List.ofFn fun t => Q (.inl ⟨i, t⟩)).prod)
          (Hopf.OpCop.of k (Hopf.Dual k H) (toConv (LinearMap.trace k H ∘ₗ LinearMap.mul k H))) *
        (toConv (Hopf.evalPairing (finBasis k (Hopf.OpCop k (Hopf.Dual k H)) a)) *
            (List.ofFn fun t => P (.inl ⟨i, t⟩)).prod) ((finrank k H : k) • e : H)).symm.trans
      (Finset.prod_congr rfl fun i _ => dualHandle_weight (finBasis k H) hl hr hε
        (fun t => Q (.inl ⟨i, t⟩)) fun t => P (.inl ⟨i, t⟩)))
    (Finset.prod_congr rfl fun i _ => dottedHandle_weight (finBasis k H) hl hr hε
      (fun t => Q (.inr ⟨i, t⟩)) fun t => P (.inr ⟨i, t⟩))).trans ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp only [← Fintype.sum_prod_type', Fintype.prod_sum]
  rw [mul_assoc, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine congrArg (_ * ·) ?_
  refine Fintype.sum_equiv F.crossingFamily _ _ fun w => ?_
  simp only [Fintype.prod_sum_type, Fintype.prod_sigma, Finset.prod_mul_distrib]
  have h₁ : ∀ i c, F.crossingFamily w (.inl ⟨i, c⟩) = w.1 i c := fun _ _ => rfl
  have h₂ : ∀ i t, F.crossingFamily w (.inr (⟨i, t⟩, false)) = (w.2 i).1 t := fun _ _ => rfl
  have h₃ : ∀ i t, F.crossingFamily w (.inr (⟨i, t⟩, true)) = (w.2 i).2 t := fun _ _ => rfl
  simp only [circleWeight, betaVec, alphaVec, h₁, h₂, h₃]
  ring

variable (φ : Hopf.DrinfeldDouble k H →ₐc[k] K)

omit [FiniteDimensional k H] [IsSemisimpleRing H] in
/-- The trace form of `K` is fixed by the antipode. -/
private theorem mulTrace_antipode (x : K) :
    (LinearMap.trace k K ∘ₗ LinearMap.mul k K) (antipode k x) =
      (LinearMap.trace k K ∘ₗ LinearMap.mul k K) x := by
  have h := (isCotrace_regularElement (Hopf.Dual.isInvolutory
    (Hopf.isInvolutory_of_isSemisimpleRing k K))).antipode_eq
  rw [regularElement_dual] at h
  exact DFunLike.congr_fun h x

/-- **The value of a code in handle form is the bead value of its link.** -/
theorem value_doubleTriplet_eq_gaussValue
    (hF : (List.ofFn F.meets).flatten.Nodup ∧ ∀ x, x ∈ (List.ofFn F.meets).flatten)
    {J : Type*} [Fintype J] (ρ : J → Hopf.DrinfeldDouble k H × Hopf.DrinfeldDouble k H)
    (hρ : ∑ j, (ρ j).1 ⊗ₜ[k] (ρ j).2 = Hopf.DrinfeldDouble.rMatrix k H) :
    F.code.value (Hopf.doubleTriplet φ).pairAB (Hopf.doubleTriplet φ).pairBC
        (Hopf.doubleTriplet φ).pairCA (Hopf.regularElement k (Hopf.doubleTriplet φ).algA)
        (Hopf.regularElement k (Hopf.doubleTriplet φ).algB)
        (Hopf.regularElement k (Hopf.doubleTriplet φ).algC) =
      (finrank k H : k) ^ p * gaussValue ρ F.positive (Sum.elim F.strand F.circle)
        (Sum.elim
          (fun _ => (LinearMap.trace k K ∘ₗ LinearMap.mul k K) ∘ₗ
            (φ : Hopf.DrinfeldDouble k H →ₗ[k] K))
          fun _ => LinearMap.trace k (Hopf.DrinfeldDouble k H) ∘ₗ
            LinearMap.mul k (Hopf.DrinfeldDouble k H)) := by
  classical
  obtain ⟨e, ⟨hl, hr, hε⟩, -⟩ := existsUnique_integral k H
  have hSH := Hopf.isInvolutory_of_isSemisimpleRing k H
  set f₁ : Hopf.Dual k H →ₗ[k] K :=
    (φ : Hopf.DrinfeldDouble k H →ₗ[k] K) ∘ₗ Hopf.DrinfeldDouble.inl k H
  set f₂ : H →ₗ[k] K := (φ : Hopf.DrinfeldDouble k H →ₗ[k] K) ∘ₗ Hopf.DrinfeldDouble.inr k H
  set ΛC : Hopf.Dual k K := toConv (LinearMap.trace k K ∘ₗ LinearMap.mul k K)
  change F.code.value (Hopf.evalPairing (k := k) (H := H)) (Hopf.rightPairing f₂)
    (Hopf.leftPairing f₁) (Hopf.regularElement k _) (Hopf.regularElement k _)
    (Hopf.regularElement k _) = _
  rw [regularElement_opCop_dual, regularElement_dual, regularElement_cop hSH hr hε,
    gaussValue_eq_sum_legs ρ _ _ _ _ (F.passages_once hF) F.legs
      fun c => (F.sum_legs c).trans hρ.symm]
  unfold TripleCode.value
  rw [Finset.sum_comm]
  conv_lhs => enter [2, b]; rw [Finset.sum_comm]
  simp only [← Finset.sum_mul]
  refine (Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => congrArg (· * _)
    (F.contract_handles hl hr hε (fun y => toConv ((finBasis k (Hopf.Cop k H)).coord (b y)))
      fun z => toConv (Hopf.leftPairing f₁ (Trisection.Code.signMap k (F.code.signCA z)
        (finBasis k (Hopf.Dual k K) (c z)))))).trans ?_
  simp only [Finset.mul_sum, Finset.sum_mul]
  conv_lhs => enter [2, b]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  have key := sum_sum_curvesForm_apply F.code.curveC (F.code_curveC_once hF) ΛC
    (finBasis k (Hopf.Cop k H)) (F.betaVec f)
    (fun y => Hopf.rightPairing f₂ ∘ₗ
      (Trisection.Code.signMap k (F.code.signBC y) : Hopf.Cop k H →ₗ[k] Hopf.Cop k H))
    (finBasis k (Hopf.Dual k K))
    (fun z => (Hopf.leftPairing f₁).flip (F.alphaVec f z) ∘ₗ
      Trisection.Code.signMap k (F.code.signCA z))
  simp only [LinearMap.comp_apply, LinearMap.flip_apply] at key
  rw [Fintype.prod_sum_type]
  refine Eq.trans ?_ (Eq.trans (congrArg ((finrank k H : k) ^ p * (∏ i, F.circleWeight f i) * ·)
    key) ?_)
  · simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
    ring!
  rw [mul_assoc, mul_comm (∏ i, F.circleWeight f i)]
  refine congrArg (_ * ·) (congrArg₂ (· * ·) (Finset.prod_congr rfl fun j _ => ?_)
    (Finset.prod_congr rfl fun i _ => (F.circleWeight_eq hSH f i).trans rfl))
  have hbead : Sum.elim
      (fun y => (toConv (Hopf.rightPairing f₂
        (Trisection.Code.signMap k (F.code.signBC y) (F.betaVec f y))) :
          WithConv (Hopf.Dual k K →ₗ[k] k)))
      (fun z => toConv ((Hopf.leftPairing f₁).flip (F.alphaVec f z) ∘ₗ
        Trisection.Code.signMap k (F.code.signCA z))) =
      fun x => toConv (Hopf.Dual.eval k K (φ (F.curveBead f x))) := by
    funext x
    refine congrArg toConv (LinearMap.ext fun P => ?_)
    rcases x with y | z
    · rcases Int.units_eq_one_or (F.code.signBC y) with h | h
      · simp only [curveBead, Sum.elim_inl, Trisection.Code.signMap, h, if_true]
        rfl
      · simp only [curveBead, Sum.elim_inl, Trisection.Code.signMap, h,
          show (-1 : ℤˣ) ≠ 1 by decide, if_false]
        exact congrArg (fun u => P (φ u)) ((congrArg (Hopf.DrinfeldDouble.inr k H)
          (cop_antipode_eq hSH (F.betaVec f y))).trans
            (Hopf.DrinfeldDouble.antipode_inr k H _).symm)
    · rcases Int.units_eq_one_or (F.code.signCA z) with h | h
      · simp only [curveBead, Sum.elim_inr, Trisection.Code.signMap, h, if_true]
        rfl
      · simp only [curveBead, Sum.elim_inr, Trisection.Code.signMap, h,
          show (-1 : ℤˣ) ≠ 1 by decide, if_false]
        change P (antipode k (φ (Hopf.DrinfeldDouble.inl k H (F.alphaVec f z)))) = _
        rw [← Hopf.bialgHom_antipode]
        rfl
  rw [hbead]
  refine (prod_eval_apply _ _ ΛC).trans ?_
  change (LinearMap.trace k K ∘ₗ LinearMap.mul k K) _ = _
  have hm : ((F.code.curveC j).map fun x => φ (F.curveBead f x)).prod =
      φ ((F.code.curveC j).map (F.curveBead f)).prod := by
    rw [map_list_prod, List.map_map]
    rfl
  rw [← mulTrace_antipode, hm, ← Hopf.bialgHom_antipode, antipode_prod, List.map_map]
  exact congrArg (fun u => (LinearMap.trace k K ∘ₗ LinearMap.mul k K) (φ u))
    (prod_reverse_map_flatMap (F.meets j) F.codeMeet F.linkMeet _ (F.linkBead f)
      fun y => F.antipode_meet hSH f y)

end HandleForm

end HandleCalculus

end
