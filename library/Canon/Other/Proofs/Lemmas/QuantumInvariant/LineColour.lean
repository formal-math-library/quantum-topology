import Canon.Other.Proofs.Lemmas.Braid.Word.Invariance
import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedClosure
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.LineBraiding
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ComponentColour

/-!
# A component coloured by a one-dimensional module

A closed word with one label coloured by the module of weight `k r`, the others by modules of one
degree each, has the weighted trace with that label coloured by the trivial line, multiplied by a
power of `q` that adds up over the crossings.

## Main definitions

* `Canon.UnrolledWeightModule.lineWeight`, `Canon.UnrolledWeightModule.gauge`

## Main results

* `Canon.UnrolledWeightModule.closedTrace_lineModule`
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace Canon.UnrolledWeightModule

open ADO UnrolledQuantumGroup BraidWord BraidGroup

variable {r : ℕ} [r.AtLeastTwo] {κ : Type} (V : κ → UnrolledWeightModule r) (g : κ → ℂ) (k : ℤ)

/-- The power of `q` at a positive crossing, the further label having weight `k r`. -/
def lineWeight : Option κ → Option κ → ℂ
  | none, none => ((k : ℂ) * r) * (k * r) / 2
  | none, some j => g j * (k * r) / 2
  | some j, none => g j * (k * r) / 2
  | some _, some _ => 0

omit [r.AtLeastTwo] in
theorem lineWeight_comm : ∀ x y, lineWeight (r := r) g k x y = lineWeight (r := r) g k y x
  | none, none => rfl
  | none, some _ => rfl
  | some _, none => rfl
  | some _, some _ => rfl

/-- The number of times the further label is at a place. -/
def furtherCount : Option κ → ℕ
  | none => 1
  | some _ => 0

/-- The power of the sign operator at one place. -/
def gaugeHead (k₁ k₂ : ℤ) : ∀ (x : Option κ) (_ : ℕ),
    (withColour V (lineModule r k₁) x).obj →ₗ[ℂ] (withColour V (lineModule r k₂) x).obj
  | none, _ => (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
  | some j, e => lineSign (V j) k (g j) ^ e

/-- The sign operators on a line, raised to the number of further labels to the left. -/
def gauge (k₁ k₂ : ℤ) : ∀ {m : ℕ} (c : Fin m → Option κ) (_ : ℕ),
    EndsVec (upEnds (withColour V (lineModule r k₁) ∘ c)) →ₗ[ℂ]
      EndsVec (upEnds (withColour V (lineModule r k₂) ∘ c))
  | 0, _, _ => (LinearMap.id : EndsVec (r := r) [] →ₗ[ℂ] EndsVec [])
  | _ + 1, c, e => TensorProduct.map (gaugeHead V g k k₁ k₂ (c 0) e)
      (gauge k₁ k₂ (Fin.tail c) (e + furtherCount (c 0)))

variable {V g}

theorem gaugeHead_gaugeHead (hV : ∀ j, weightDegree (QuotientAddGroup.mk (g j)) (V j))
    (k₁ k₂ : ℤ) : ∀ (x : Option κ) (e : ℕ) (u : (withColour V (lineModule r k₁) x).obj),
    gaugeHead V g k k₂ k₁ x e (gaugeHead V g k k₁ k₂ x e u) = u
  | none, _, _ => rfl
  | some j, e, (u : (V j).obj) => by
    have h : lineSign (V j) k (g j) ^ e * lineSign (V j) k (g j) ^ e = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, lineSign_pow_two k (g j) (hV j), one_pow]
    exact LinearMap.congr_fun h u

/-- The gauges between two lines undo one another. -/
theorem gauge_gauge (hV : ∀ j, weightDegree (QuotientAddGroup.mk (g j)) (V j)) (k₁ k₂ : ℤ) :
    ∀ {m : ℕ} (c : Fin m → Option κ) (e : ℕ) (x),
      gauge V g k k₂ k₁ c e (gauge V g k k₁ k₂ c e x) = x
  | 0, _, _, _ => rfl
  | _ + 1, c, e, x => by
    induction x using endsVec_cons_induction with
    | h0 => exact (congrArg _ (map_zero _)).trans (map_zero _)
    | hadd x y hx hy =>
      exact ((congrArg _ (map_add _ x y)).trans (map_add _ _ _)).trans (congrArg₂ (· + ·) hx hy)
    | hcons u z =>
      exact congrArg₂ (fun a b => consVec (a := (withColour V (lineModule r k₁) (c 0), true)) a b)
        (gaugeHead_gaugeHead k hV k₁ k₂ (c 0) e u)
        (gauge_gauge hV k₁ k₂ (Fin.tail c) (e + furtherCount (c 0)) z)

/-- The braiding carries the gauge at two places to the gauge at the places exchanged. -/
theorem rMatrixBraiding_gaugeHead (hV : ∀ j, weightDegree (QuotientAddGroup.mk (g j)) (V j)) :
    ∀ (x y : Option κ) (e : ℕ) (u : (withColour V (lineModule r 0) x).obj)
      (v : (withColour V (lineModule r 0) y).obj),
      rMatrixBraiding (withColour V (lineModule r k) x).obj (withColour V (lineModule r k) y).obj
          (gaugeHead V g k 0 k x e u ⊗ₜ[ℂ] gaugeHead V g k 0 k y (e + furtherCount x) v) =
        qPow r (lineWeight (r := r) g k x y) •
          TensorProduct.map (gaugeHead V g k 0 k y e) (gaugeHead V g k 0 k x (e + furtherCount y))
            (rMatrixBraiding (withColour V (lineModule r 0) x).obj
              (withColour V (lineModule r 0) y).obj (u ⊗ₜ[ℂ] v))
  | none, none, e, u, v => by
    refine (rMatrixBraiding_lineModule_right (mem_weightSpace_lineModule k _) k _).trans ?_
    refine Eq.trans ?_ (congrArg (fun z => qPow r _ • TensorProduct.map _ _ z)
      (rMatrixBraiding_lineModule_right (mem_weightSpace_lineModule 0 u) 0 v)).symm
    simp [lineWeight]
    rfl
  | none, some j, e, u, v => by
    refine (rMatrixBraiding_lineModule_lineSign_left k (g j) (hV j) e (show ℂ from u) v).trans
      (congrArg (qPow r (g j * (k * r) / 2) • ·) ?_)
    exact ((congrArg (TensorProduct.map (lineSign (V j) k (g j) ^ e) (LinearMap.id : ℂ →ₗ[ℂ] ℂ))
      (rMatrixBraiding_lineModule_zero_left u v)).trans (TensorProduct.map_tmul _ _ v _)).symm
  | some j, none, e, u, v => by
    rw [show e + furtherCount (some j) = e from Nat.add_zero e]
    refine (rMatrixBraiding_lineModule_lineSign_right (X := V j) k (g j) e u (show ℂ from v)).trans
      (congrArg (qPow r (g j * (k * r) / 2) • ·) ?_)
    exact ((congrArg (TensorProduct.map (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
      (lineSign (V j) k (g j) ^ (e + 1)))
      (rMatrixBraiding_lineModule_zero_right (X := V j) u v)).trans (TensorProduct.map_tmul _ _ _ u)).symm
  | some i, some j, e, u, v => by
    rw [show e + furtherCount (some i) = e from Nat.add_zero e,
      show e + furtherCount (some j) = e from Nat.add_zero e]
    refine (rMatrixBraiding_lineSign (X := V i) (Y := V j) k (g i) (g j) e u v).trans ?_
    rw [show lineWeight (r := r) g k (some i) (some j) = 0 from rfl, qPow_zero, one_smul]
    rfl

section Linear

variable {A B B' D : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  [AddCommGroup B'] [Module ℂ B'] [AddCommGroup D] [Module ℂ D] (f : B →ₗ[ℂ] D) (φ : A →ₗ[ℂ] B)
  (h : B' →ₗ[ℂ] D) (ψ : A →ₗ[ℂ] B') (c : ℂ)

theorem map_zero_smul_both : f (φ 0) = c • h (ψ 0) := by simp

theorem map_add_smul_both {x y : A} (hx : f (φ x) = c • h (ψ x)) (hy : f (φ y) = c • h (ψ y)) :
    f (φ (x + y)) = c • h (ψ (x + y)) := by simp [hx, hy]

theorem map_cons_zero_smul_both {E : Type*} [AddCommGroup E] [Module ℂ E] (j : E →ₗ[ℂ] A) :
    f (φ (j 0)) = c • h (ψ (j 0)) := by simp

theorem map_cons_add_smul_both {E : Type*} [AddCommGroup E] [Module ℂ E] (j : E →ₗ[ℂ] A)
    {x y : E} (hx : f (φ (j x)) = c • h (ψ (j x))) (hy : f (φ (j y)) = c • h (ψ (j y))) :
    f (φ (j (x + y))) = c • h (ψ (j (x + y))) := by simp [hx, hy]

end Linear

/-- A positive crossing commutes with the gauge up to its power of `q`. -/
theorem sliceMap_positive_gauge (hV : ∀ j, weightDegree (QuotientAddGroup.mk (g j)) (V j)) :
    ∀ {n : ℕ} (c : Fin (n + 1) → Option κ) (p : Fin n) (d : Fin (n + 1) → Option κ)
      (_ : coloursAbove c p = d) (e : ℕ)
      (hs : (letterSlice (Coupon := CouponColour (UnrolledWeightModule r))
        (withColour V (lineModule r 0) ∘ c) (p, true)).src =
          upEnds (withColour V (lineModule r 0) ∘ c))
      (ht : (letterSlice (Coupon := CouponColour (UnrolledWeightModule r))
        (withColour V (lineModule r 0) ∘ c) (p, true)).tgt =
          upEnds (withColour V (lineModule r 0) ∘ d))
      (hs' : (letterSlice (Coupon := CouponColour (UnrolledWeightModule r))
        (withColour V (lineModule r k) ∘ c) (p, true)).src =
          upEnds (withColour V (lineModule r k) ∘ c))
      (ht' : (letterSlice (Coupon := CouponColour (UnrolledWeightModule r))
        (withColour V (lineModule r k) ∘ c) (p, true)).tgt =
          upEnds (withColour V (lineModule r k) ∘ d))
      (x : EndsVec (upEnds (withColour V (lineModule r 0) ∘ c))),
      linearMap (sliceMap id couponMap _ hs' ht') (gauge V g k 0 k c e x) =
        qPow r (lineWeight (r := r) g k (c p.castSucc) (c p.succ)) •
          gauge V g k 0 k d e (linearMap (sliceMap id couponMap _ hs ht) x)
  | 0, _, p, _, _, _, _, _, _, _, _ => p.elim0
  | n + 1, c, p, d, hd, e, hs, ht, hs', ht', x => by
    induction p using Fin.cases with
    | zero =>
      obtain rfl : d = Fin.cons (c 1) (Fin.cons (c 0) (Fin.tail (Fin.tail c))) := by
        subst hd
        exact BraidWord.coloursAbove_zero c
      induction x using endsVec_cons_induction with
      | h0 => exact map_zero_smul_both _ _ _ _ _
      | hadd x y hx hy => exact map_add_smul_both _ _ _ _ _ hx hy
      | hcons v x =>
        induction x using endsVec_cons_induction with
        | h0 => exact map_cons_zero_smul_both _ _ _ _ _ _
        | hadd x y hx hy => exact map_cons_add_smul_both _ _ _ _ _ _ hx hy
        | hcons w u =>
          have he : ∀ W : Option κ → UnrolledWeightModule r,
              letterSlice (Coupon := CouponColour (UnrolledWeightModule r)) (W ∘ c) (0, true) =
              ⟨[], .crossing (W (c 0), true) (W (c 1), true) true,
                upEnds (W ∘ Fin.tail (Fin.tail c))⟩ := fun W => rfl
          rw [sliceMap_of_eq id couponMap (he _) hs' ht', sliceMap_of_eq id couponMap (he _) hs ht]
          exact sliceMap_zero_map (gaugeHead V g k 0 k (c 0) e)
            (gaugeHead V g k 0 k (c 0) (e + furtherCount (c 1)))
            (gaugeHead V g k 0 k (c 1) (e + furtherCount (c 0))) (gaugeHead V g k 0 k (c 1) e) _
            (rMatrixBraiding_gaugeHead k hV (c 0) (c 1) e) _ _
            (gauge V g k 0 k (Fin.tail (Fin.tail c))
              (e + furtherCount (c 0) + furtherCount (c 1)))
            (gauge V g k 0 k (Fin.cons (c 1) (Fin.cons (c 0) (Fin.tail (Fin.tail c)))) e)
            (fun x y z => congrArg (fun i =>
              consVec (a := (withColour V (lineModule r k) (c 1), true))
                (gaugeHead V g k 0 k (c 1) e x)
                (consVec (a := (withColour V (lineModule r k) (c 0), true))
                  (gaugeHead V g k 0 k (c 0) (e + furtherCount (c 1)) y)
                  (gauge V g k 0 k (Fin.tail (Fin.tail c)) i z)))
              (Nat.add_right_comm e (furtherCount (c 1)) (furtherCount (c 0)))) v w u
    | succ i =>
      obtain rfl : d = Fin.cons (c 0) (BraidWord.coloursAbove (Fin.tail c) i) := by
        subst hd
        exact BraidWord.coloursAbove_succ c i
      induction x using endsVec_cons_induction with
      | h0 => exact map_zero_smul_both _ _ _ _ _
      | hadd x y hx hy => exact map_add_smul_both _ _ _ _ _ hx hy
      | hcons v x =>
        have he : ∀ W : Option κ → UnrolledWeightModule r,
            letterSlice (Coupon := CouponColour (UnrolledWeightModule r)) (W ∘ c) (i.succ, true) =
            ⟨(W (c 0), true) :: (upEnds (W ∘ Fin.tail c)).take i,
              (letterSlice (Coupon := CouponColour (UnrolledWeightModule r))
                (W ∘ Fin.tail c) (i, true)).gen,
              (letterSlice (Coupon := CouponColour (UnrolledWeightModule r))
                (W ∘ Fin.tail c) (i, true)).right⟩ := fun W => rfl
        have step : ∀ (W : Option κ → UnrolledWeightModule r)
            (hs₀ : (letterSlice (Coupon := CouponColour (UnrolledWeightModule r)) (W ∘ c)
              (i.succ, true)).src = upEnds (W ∘ c))
            (ht₀ : (letterSlice (Coupon := CouponColour (UnrolledWeightModule r)) (W ∘ c)
              (i.succ, true)).tgt =
                upEnds (W ∘ Fin.cons (c 0) (coloursAbove (Fin.tail c) i)))
            (v₀ : (W (c 0)).obj) (x₀ : EndsVec (upEnds (W ∘ Fin.tail c))),
            ∃ hs₁ ht₁, linearMap (sliceMap id couponMap _ hs₀ ht₀)
              (consVec (a := (W (c 0), true)) v₀ x₀) = consVec (a := (W (c 0), true)) v₀
                (linearMap (sliceMap id couponMap (letterSlice
                  (Coupon := CouponColour (UnrolledWeightModule r)) (W ∘ Fin.tail c) (i, true))
                    (s := upEnds (W ∘ Fin.tail c))
                    (t := upEnds (W ∘ coloursAbove (Fin.tail c) i)) hs₁ ht₁) x₀) :=
          fun W hs₀ ht₀ v₀ x₀ => ⟨src_letterSlice _ _, tgt_letterSlice _ _,
            congrArg (fun k => linearMap k (consVec (a := (W (c 0), true)) v₀ x₀))
              ((sliceMap_of_eq id couponMap (he W) hs₀ ht₀).trans (sliceMap_cons id couponMap
                (W (c 0), true) ((upEnds (W ∘ Fin.tail c)).take i) _ _ _ _))⟩
        obtain ⟨hs₁, ht₁, e₁⟩ := step _ hs ht v x
        obtain ⟨hs₂, ht₂, e₂⟩ := step _ hs' ht' (gaugeHead V g k 0 k (c 0) e v)
          (gauge V g k 0 k (Fin.tail c) (e + furtherCount (c 0)) x)
        refine e₂.trans (Eq.trans ?_ (congrArg (fun z => _ • gauge V g k 0 k _ e z) e₁).symm)
        refine (congrArg
          (consVec (a := (withColour V (lineModule r k) (c 0), true))
            (gaugeHead V g k 0 k (c 0) e v))
          (sliceMap_positive_gauge hV (Fin.tail c) i _ rfl _ hs₁ ht₁ hs₂ ht₂ x)).trans ?_
        exact map_smul _ _ _

/-- A letter commutes with the gauge up to its power of `q`. -/
theorem letterMap_gauge (hV : ∀ j, weightDegree (QuotientAddGroup.mk (g j)) (V j)) {n : ℕ}
    (c : Fin (n + 1) → Option κ) (l : Fin n × Bool)
    (x : EndsVec (upEnds (withColour V (lineModule r 0) ∘ c))) :
    letterMap (withColour V (lineModule r k)) c l (gauge V g k 0 k c 0 x) =
      qPow r ((if l.2 then (1 : ℤ) else -1) • lineWeight (r := r) g k (c l.1.castSucc) (c l.1.succ)) •
        gauge V g k 0 k (coloursAbove c l.1) 0
          (letterMap (withColour V (lineModule r 0)) c l x) := by
  obtain ⟨p, _ | _⟩ := l
  swap
  · rw [show (if true = true then (1 : ℤ) else -1) = 1 from rfl, one_smul]
    exact sliceMap_positive_gauge k hV c p _ rfl 0 _ _ _ _ x
  have hc : coloursAbove (coloursAbove c p) p = c := coloursAbove_coloursAbove c p
  have ht : ∀ W : Option κ → UnrolledWeightModule r,
      (letterSlice (Coupon := CouponColour (UnrolledWeightModule r))
        (W ∘ coloursAbove c p) (p, true)).tgt = upEnds (W ∘ c) := fun W => by
    rw [tgt_letterSlice]
    exact congrArg upEnds (congrArg (W ∘ ·) hc)
  have key := sliceMap_positive_gauge k hV (coloursAbove c p) p c hc 0
    (src_letterSlice _ _) (ht (withColour V (lineModule r 0))) (src_letterSlice _ _)
    (ht (withColour V (lineModule r k)))
    (letterMap (withColour V (lineModule r 0)) c (p, false) x)
  rw [(letterMap_false_cancel c p (ht (withColour V (lineModule r 0)))).1 x,
    show coloursAbove c p p.castSucc = c p.succ from congrArg c (Equiv.swap_apply_left _ _),
    show coloursAbove c p p.succ = c p.castSucc from congrArg c (Equiv.swap_apply_right _ _),
    lineWeight_comm] at key
  have key' := congrArg (letterMap (withColour V (lineModule r k)) c (p, false)) key
  rw [(letterMap_false_cancel c p (ht (withColour V (lineModule r k)))).2, map_smul] at key'
  rw [show (if false = true then (1 : ℤ) else -1) = -1 from rfl, neg_smul, one_smul,
    show qPow r (-lineWeight (r := r) g k (c p.castSucc) (c p.succ)) •
      gauge V g k 0 k (coloursAbove c p) 0 (letterMap _ c (p, false) x) = _ from
        congrArg (qPow r (-lineWeight (r := r) g k (c p.castSucc) (c p.succ)) • ·) key',
    smul_smul, mul_comm, qPow_mul_neg, one_smul]

/-- A word read from the other side commutes with the gauge up to its power of `q`. -/
theorem wordMap_gauge (hV : ∀ j, weightDegree (QuotientAddGroup.mk (g j)) (V j)) {n : ℕ} :
    ∀ (w : BraidWord (n + 1)) (v : Fin (n + 1) → Option κ) (c : Fin (n + 1) → Option κ)
      (_ : c = v ∘ Fin.rev) (x : EndsVec (upEnds (withColour V (lineModule r 0) ∘ c))),
      wordMap (withColour V (lineModule r k)) (w.map (Prod.map Fin.rev _root_.id)) c
          (gauge V g k 0 k c 0 x) =
        qPow r (crossingLabelSum (lineWeight (r := r) g k) w v) •
          gauge V g k 0 k (topColours c (w.map (Prod.map Fin.rev _root_.id))) 0
            (wordMap (withColour V (lineModule r 0)) (w.map (Prod.map Fin.rev _root_.id)) c x)
  | [], v, c, _, x => ((congrArg (qPow r · • _) rfl).trans
      ((congrArg (· • _) (qPow_zero r)).trans (one_smul ℂ _))).symm
  | (e, b) :: w, v, c, hc, x => by
    have hl : v (left e) = c (Fin.rev e).succ ∧ v (right e) = c (Fin.rev e).castSucc := by
      subst hc
      have := e.isLt
      constructor <;> refine congrArg v (Fin.ext ?_) <;> simp [left, right] <;> omega
    have hc' : coloursAbove c (Fin.rev e) = labelBelow (e, b) v ∘ Fin.rev := by
      funext q
      subst hc
      rw [← Fin.rev_rev q, coloursAbove_rev]
      simp [labelBelow]
    show wordMap (withColour V (lineModule r k)) (w.map (Prod.map Fin.rev _root_.id))
      (coloursAbove c (Fin.rev e))
        (letterMap _ c (Fin.rev e, b) (gauge V g k 0 k c 0 x)) = _
    rw [letterMap_gauge k hV c (Fin.rev e, b) x, map_smul,
      wordMap_gauge hV w (labelBelow (e, b) v) _ hc', smul_smul, ← qPow_add, crossingLabelSum,
      hl.1, hl.2, lineWeight_comm g k (c (Fin.rev e).succ)]
    rfl

/-- The pivot of the one-dimensional module. -/
theorem pivotMap_lineModule (z : (lineModule r k).obj) :
    pivotMap (lineModule r k) z = qPow r (-((k : ℂ) * r)) ^ (r - 1) • z := by
  show (lineModule r k).obj.action (Kinv ^ (r - 1)) z = _
  rw [lineModule_action, map_pow, lineCharacter, lift_Kinv]

theorem pivotMap_gaugeHead : ∀ (a : Option κ) (e : ℕ)
    (u : (withColour V (lineModule r 0) a).obj),
    pivotMap (withColour V (lineModule r k) a) (gaugeHead V g k 0 k a e u) =
      qPow r (-((k : ℂ) * r)) ^ ((r - 1) * furtherCount a) •
        gaugeHead V g k 0 k a e (pivotMap (withColour V (lineModule r 0) a) u)
  | none, _, u => by
    refine (pivotMap_lineModule k _).trans ?_
    refine Eq.trans ?_ (congrArg (fun z : ℂ => _ • z) (pivotMap_lineModule 0 u).symm)
    simp [furtherCount]
    exact congrArg (qPow r (-((k : ℂ) * r)) ^ (r - 1) • ·) (one_smul ℂ (show ℂ from u)).symm
  | some j, e, (u : (V j).obj) => by
    refine Eq.trans ?_ ((congrArg (· • _) (pow_zero _)).trans (one_smul ℂ _)).symm
    refine LinearMap.congr_fun (f := pivotMap (V j) ∘ₗ (lineSign (V j) k (g j) ^ e))
      (g := (lineSign (V j) k (g j) ^ e) ∘ₗ pivotMap (V j))
      (linearMap_ext_of_iSup (V j).property.1 fun μ x hx => ?_) u
    have hp : pivotMap (V j) x ∈ weightSpace (V j).obj μ := by
      rw [mem_weightSpace, pivotMap, ← Module.End.mul_apply, ← map_mul,
        (show Commute (H : UnrolledQuantumGroup.Carrier r) (Kinv ^ (r - 1)) from
          Commute.pow_right H_mul_Kinv _).eq, map_mul, Module.End.mul_apply,
        mem_weightSpace.1 hx, map_smul]
    simp only [LinearMap.comp_apply, lineSign_pow_apply k (g j) hx, map_smul,
      lineSign_pow_apply k (g j) hp]

/-- The pivot commutes with the gauge up to its value at the further labels. -/
theorem lineMap_pivotMap_gauge : ∀ {m : ℕ} (c : Fin m → Option κ) (e : ℕ)
    (x : EndsVec (upEnds (withColour V (lineModule r 0) ∘ c))),
    lineMap (fun a => pivotMap (withColour V (lineModule r k) a)) c (gauge V g k 0 k c e x) =
      qPow r (-((k : ℂ) * r)) ^ ((r - 1) * ∑ i, furtherCount (c i)) •
        gauge V g k 0 k c e
          (lineMap (fun a => pivotMap (withColour V (lineModule r 0) a)) c x)
  | 0, _, _, x => by simp [lineMap, gauge]
  | m + 1, c, e, x => by
    induction x using endsVec_cons_induction with
    | h0 => exact map_zero_smul_both _ _ _ _ _
    | hadd x y hx hy => exact map_add_smul_both _ _ _ _ _ hx hy
    | hcons u x =>
      have hu := pivotMap_gaugeHead (V := V) (g := g) k (c 0) e u
      refine (congrArg (consVec (a := (withColour V (lineModule r k) (c 0), true))
          (pivotMap _ (gaugeHead V g k 0 k (c 0) e u)))
        (lineMap_pivotMap_gauge (Fin.tail c) (e + furtherCount (c 0)) x)).trans ?_
      refine (map_smul _ _ _).trans ?_
      refine (congrArg (_ • ·) ((congrArg (fun z => consVec z _) hu).trans
        (LinearMap.map_smul₂ _ _ _ _))).trans ?_
      exact (smul_smul _ _ _).trans (congrArg (· • _)
        (by rw [← pow_add, Fin.sum_univ_succ, mul_add, add_comm]; rfl))

/-- **A label coloured by a one-dimensional module scales the weighted trace of a closed word.** -/
theorem closedTrace_lineModule (hV : ∀ j, weightDegree (QuotientAddGroup.mk (g j)) (V j)) {n : ℕ}
    (w : BraidWord (n + 1)) (v : Fin (n + 1) → Option κ)
    (hw : topColours (v ∘ Fin.rev) (w.map (Prod.map Fin.rev _root_.id) : BraidWord (n + 1)) =
      v ∘ Fin.rev) :
    closedTrace (withColour V (lineModule r k)) _ _ hw =
      qPow r (crossingLabelSum (lineWeight (r := r) g k) w v) *
          qPow r (-((k : ℂ) * r)) ^ ((r - 1) * ∑ i, furtherCount (Fin.tail (v ∘ Fin.rev) i)) *
        closedTrace (withColour V (lineModule r 0)) _ _ hw := by
  let c := v ∘ Fin.rev
  let a := qPow r (crossingLabelSum (lineWeight (r := r) g k) w v)
  let b := qPow r (-((k : ℂ) * r)) ^ ((r - 1) * ∑ i, furtherCount (Fin.tail c i))
  let Φ := gauge V g k 0 k c 0
  let Ψ := gauge V g k k 0 c 0
  let T₀ := closedMap (withColour V (lineModule r 0)) _ c hw ∘ₗ
    cutWeight (withColour V (lineModule r 0)) c
  let T := closedMap (withColour V (lineModule r k)) _ c hw ∘ₗ
    cutWeight (withColour V (lineModule r k)) c
  have hcast : ∀ (d : Fin (n + 1) → Option κ) (e : d = c)
      (y : EndsVec (upEnds (withColour V (lineModule r 0) ∘ d))),
      castVec (congrArg upEnds (congrArg (withColour V (lineModule r k) ∘ ·) e))
          (gauge V g k 0 k d 0 y) =
        Φ (castVec (congrArg upEnds (congrArg (withColour V (lineModule r 0) ∘ ·) e)) y) := by
    intro d e y; subst e; rfl
  have hclosed : ∀ x, closedMap (withColour V (lineModule r k)) _ c hw (Φ x) =
      a • Φ (closedMap (withColour V (lineModule r 0)) _ c hw x) := fun x => by
    rw [closedMap, closedMap, LinearMap.comp_apply, LinearMap.comp_apply,
      wordMap_gauge k hV w v c rfl x, map_smul, hcast _ hw]
  have hcut : ∀ x, cutWeight (withColour V (lineModule r k)) c (Φ x) =
      b • Φ (cutWeight (withColour V (lineModule r 0)) c x) := fun x => by
    induction x using endsVec_cons_induction with
    | h0 => exact map_zero_smul_both _ _ _ _ _
    | hadd x y hx hy => exact map_add_smul_both _ _ _ _ _ hx hy
    | hcons u x =>
      exact (congrArg (consVec (a := (withColour V (lineModule r k) (c 0), true))
          (gaugeHead V g k 0 k (c 0) 0 u))
        (lineMap_pivotMap_gauge k (Fin.tail c) _ x)).trans (map_smul _ _ _)
  have hT : T ∘ₗ Φ = (a * b) • (Φ ∘ₗ T₀) := LinearMap.ext fun x => by
    show closedMap _ _ c hw (cutWeight _ c (Φ x)) = _
    rw [hcut, map_smul, hclosed, smul_smul, mul_comm b a]
    rfl
  show LinearMap.trace ℂ _ T = a * b * LinearMap.trace ℂ _ T₀
  have h₁ : Φ ∘ₗ Ψ = LinearMap.id := LinearMap.ext (gauge_gauge k hV k 0 c 0)
  have h₂ : Ψ ∘ₗ Φ = LinearMap.id := LinearMap.ext (gauge_gauge k hV 0 k c 0)
  rw [← LinearMap.comp_id T, ← h₁, ← LinearMap.comp_assoc, hT, LinearMap.smul_comp, map_smul,
    LinearMap.trace_comp_comm', ← LinearMap.comp_assoc, h₂, LinearMap.id_comp, smul_eq_mul]

end Canon.UnrolledWeightModule
