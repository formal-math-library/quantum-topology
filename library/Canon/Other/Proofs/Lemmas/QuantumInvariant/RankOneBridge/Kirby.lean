import Canon.Other.Proofs.Lemmas.Braid.Closure.Realisation
import Canon.Other.Proofs.Lemmas.QuantumGroup.QIntAdd
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RankOneBridge.Colour
import Canon.Other.Proofs.Lemmas.Skein.Slide.ColourPeriodicity
import Canon.Other.Proofs.QuantumInvariant.WRT.KirbyColour

/-!
# The colour `Ω_g` of `sl₂` and the Kirby colour of the Kauffman bracket

At a primitive `4r`-th root of unity `ζ` the colour `Ω_g(ζ)` has the `4r` weights below `4r`.
Weighted by their quantum integers, the coloured values are of period `2r` and even in the
dimension of each component and vanish at the dimensions `0` and `r`, so each component counts
the `r - 1` colours of the Kirby colour four times.

## Main results

* `Canon.RankOneBridge.isColourValue_kirbyCandidate_iff_kirbyJones`
-/

noncomputable section

open Finset

namespace Canon.RankOneBridge

/-- An even function of period `2r` that vanishes at `0` and `r` has over four times `r` steps
four times the sum of its values at `1, …, r - 1`. -/
theorem sum_range_four_mul {M : Type*} [AddCommMonoid M] {r : ℕ} (hr : 1 ≤ r) (g : ℤ → M)
    (hper : ∀ n, g (n + 2 * r) = g n) (heven : ∀ n, g (-n) = g n) (h0 : g 0 = 0) (hmid : g r = 0) :
    ∑ v ∈ range (4 * r), g ((v : ℤ) + 1) = 4 • ∑ v ∈ range (r - 1), g ((v : ℤ) + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  have hhalf : ∑ v ∈ range (2 * (k + 1)), g ((v : ℤ) + 1) =
      2 • ∑ v ∈ range k, g ((v : ℤ) + 1) := by
    rw [show 2 * (k + 1) = k + 1 + (k + 1) by omega, sum_range_add, sum_range_succ,
      sum_range_succ _ k, two_nsmul]
    have e₁ : g (((k + 1 + k : ℕ) : ℤ) + 1) = 0 := by
      rw [show ((k + 1 + k : ℕ) : ℤ) + 1 = 0 + 2 * ((k + 1 : ℕ) : ℤ) by push_cast; ring, hper, h0]
    have e₂ : g ((k : ℤ) + 1) = 0 := by rwa [show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; rfl]
    rw [e₁, e₂, add_zero, add_zero]
    congr 1
    rw [← sum_range_reflect]
    refine sum_congr rfl fun v hv => ?_
    have hv' := mem_range.1 hv
    rw [show ((k + 1 + (k - 1 - v) : ℕ) : ℤ) + 1 = -((v : ℤ) + 1) + 2 * ((k + 1 : ℕ) : ℤ) by
      omega, hper, heven]
  rw [show 4 * (k + 1) = 2 * (k + 1) + 2 * (k + 1) by omega, sum_range_add, hhalf,
    sum_congr rfl fun v _ => show g (((2 * (k + 1) + v : ℕ) : ℤ) + 1) = g ((v : ℤ) + 1) by
      rw [← hper ((v : ℤ) + 1)]; push_cast; ring_nf, hhalf, ← add_nsmul]
  simp

/-- If the sums over `S` in each argument are `a` times those over `T`, the sum over all functions
to `S` is the power of `a` times that over those to `T`. -/
theorem sum_piFinset_eq_pow_mul {X ι M : Type*} [Fintype X] [DecidableEq X] [CommSemiring M]
    (S T : Finset ι) (a : M) (G : (X → ι) → M)
    (h : ∀ n x, ∑ v ∈ S, G (Function.update n x v) = a * ∑ v ∈ T, G (Function.update n x v)) :
    ∑ n ∈ Fintype.piFinset fun _ : X => S, G n =
      a ^ Fintype.card X * ∑ n ∈ Fintype.piFinset fun _ : X => T, G n := by
  classical
  have key : ∀ U : Finset X, ∑ n ∈ Fintype.piFinset (fun x => if x ∈ U then S else T), G n =
      a ^ U.card * ∑ n ∈ Fintype.piFinset fun _ : X => T, G n := fun U => by
    induction U using Finset.induction_on with
    | empty => simp
    | @insert x U hx ih =>
      rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
      · have : IsEmpty (X → ι) := ⟨fun n => hι.false (n x)⟩
        simp only [eq_empty_of_isEmpty, sum_empty, mul_zero]
      have split : ∀ V : Finset ι,
          ∑ n ∈ Fintype.piFinset (Function.update (fun y => if y ∈ U then S else T) x V), G n =
            ∑ m ∈ Fintype.piFinset (Function.update (fun y => if y ∈ U then S else T) x {i₀}),
              ∑ v ∈ V, G (Function.update m x v) := fun V => by
        rw [← sum_product']
        refine sum_nbij' (fun n => (Function.update n x i₀, n x))
          (fun p => Function.update p.1 x p.2) (fun n hn => ?_) (fun p hp => ?_)
          (fun n _ => by simp) (fun p hp => ?_) fun n _ => by simp
        · simp only [mem_product, Fintype.mem_piFinset] at hn ⊢
          refine ⟨fun y => ?_, by simpa using hn x⟩
          rcases eq_or_ne y x with rfl | hy
          · simp
          · simpa [Function.update_of_ne hy] using hn y
        · simp only [mem_product, Fintype.mem_piFinset] at hp ⊢
          intro y
          rcases eq_or_ne y x with rfl | hy
          · simpa using hp.2
          · simpa [Function.update_of_ne hy] using hp.1 y
        · simp only [mem_product, Fintype.mem_piFinset] at hp
          have := hp.1 x
          simp only [Function.update_self, mem_singleton] at this
          rw [Function.update_idem, Function.update_self, ← this, Function.update_eq_self]
      rw [card_insert_of_notMem hx, pow_succ', mul_assoc, ← ih,
        show (fun y => if y ∈ insert x U then S else T) =
          Function.update (fun y => if y ∈ U then S else T) x S from funext fun y => by
            rcases eq_or_ne y x with rfl | hy <;> simp [*],
        show (fun y => if y ∈ U then S else T) =
          Function.update (fun y => if y ∈ U then S else T) x T by simp [hx],
        Function.update_idem, split, split, mul_sum]
      exact sum_congr rfl fun m _ => h m x
  simpa using key univ

section Root

open LaurentPolynomial

variable {r : ℕ} {z : ℂˣ}

/-- At a primitive `4r`-th root `z` the quantum integers in `z²` vanish at `r` and have period
`2r`. -/
theorem qInt_sq_root (hr : 2 ≤ r) (hz : IsPrimitiveRoot (z : ℂ) (4 * r)) :
    qInt (z ^ 2) (r : ℤ) = 0 ∧ ∀ m : ℤ, qInt (z ^ 2) (m + 2 * r) = qInt (z ^ 2) m := by
  have hq : IsPrimitiveRoot ((z ^ 2 : ℂˣ) : ℂ) (2 * r) := by
    rw [Units.val_pow_eq_pow_val]
    exact hz.pow (by omega) (by ring)
  have hqinv : ((z ^ 2 : ℂˣ) : ℂ) - ((z ^ 2 : ℂˣ)⁻¹ : ℂˣ) ≠ 0 := by
    rw [sub_ne_zero, Units.val_inv_eq_inv_val, ne_eq, ← mul_eq_one_iff_eq_inv₀ (Units.ne_zero _),
      ← sq]
    exact hq.pow_ne_one_of_pos_of_lt two_ne_zero (by omega)
  have hq0 : ∀ m : ℕ, ((z ^ 2 : ℂˣ) : ℂ) ^ (2 * m) = 1 → qInt (z ^ 2) (m : ℤ) = 0 := fun m hm => by
    refine (mul_eq_zero.1 ?_).resolve_left hqinv
    rw [qInt_natCast, sub_inv_mul_qNat, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val,
      zpow_neg, zpow_natCast, sub_eq_zero, ← mul_eq_one_iff_eq_inv₀ (pow_ne_zero _ (Units.ne_zero _)),
      ← pow_add, ← two_mul, hm]
  refine ⟨hq0 r hq.pow_eq_one, fun m => ?_⟩
  rw [qInt_add, show (2 : ℤ) * r = ((2 * r : ℕ) : ℤ) by push_cast; rfl,
    hq0 _ (by rw [pow_mul', hq.pow_eq_one, one_pow]), mul_zero, add_zero,
    Units.val_zpow_eq_zpow_val, zpow_natCast, hq.pow_eq_one, one_mul]

/-- The coloured Jones value at `z` weighted by quantum integers, as a function of integers. -/
def weightedValue (D : LinkDiagram) (z : ℂˣ) (m : D.Component → ℤ) : ℂ :=
  (∏ i, qInt (z ^ 2) (m i) * ((((m i - 1) * (D.selfWrithe i + 1)).negOnePow : ℤ) : ℂ)) *
    bracketEval z (D.coloredBracket fun i => m i - 1)

/-- At the natural numbers it is the weighted framed coloured Jones value. -/
theorem weightedValue_natCast (D : LinkDiagram) (z : ℂˣ) (m : D.Component → ℕ) :
    weightedValue D z (fun i => (m i : ℤ) + 1) = (∏ i, qNat (z ^ 2) (m i + 1)) *
      bracketEval z (D.framedColoredJones fun i => m i + 1) := by
  simp only [weightedValue, LinkDiagram.framedColoredJones, map_mul, bracketEval,
    prod_mul_distrib, ← qInt_natCast, eq_intCast, map_prod, map_intCast]
  push_cast
  ring

/-- At a primitive `4r`-th root the weighted sum over the `4r` colours of each component is
`4 ^ m` times the Kirby-coloured bracket, `m` components. -/
theorem sum_range_four_mul_eq_kirbyJones {D : LinkDiagram} {F : SpatialFramedLink}
    (hD : D.RepresentsFramed F) (hr : 2 ≤ r) (hz : IsPrimitiveRoot (z : ℂ) (4 * r)) :
    (∑ m ∈ Fintype.piFinset fun _ : D.Component => range (4 * r), (∏ i, qNat (z ^ 2) (m i + 1)) *
        bracketEval z (D.framedColoredJones fun i => m i + 1)) =
      4 ^ Fintype.card D.Component * bracketEval z (D.kirbyJones r) := by
  classical
  obtain ⟨hrz, hqper⟩ := qInt_sq_root hr hz
  have hA : z ^ (4 * r) = 1 := Units.ext (by simpa using hz.pow_eq_one)
  have hrr : ∀ y : ℂ, (r : ℂ) * y = 0 → y = 0 := fun y hy =>
    (mul_eq_zero.1 hy).resolve_left (by exact_mod_cast (show r ≠ 0 by omega))
  have hreg : ∀ y : ℂ, (((z ^ (2 : ℤ) : ℂˣ) : ℂ) - ((z ^ (-2 : ℤ) : ℂˣ) : ℂ)) * y = 0 → y = 0 := by
    refine fun y hy => (mul_eq_zero.1 hy).resolve_left ?_
    rw [sub_eq_zero, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, zpow_neg, zpow_ofNat,
      ← mul_eq_one_iff_eq_inv₀ (pow_ne_zero _ z.ne_zero), ← pow_add]
    exact hz.pow_ne_one_of_pos_of_lt (by norm_num) (by omega)
  have heval : Skein.SpaceBracket.evalAt z = bracketEval z := rfl
  have hper : ∀ m i, weightedValue D z (Function.update m i (m i + 2 * r)) =
      weightedValue D z m := fun m i => by
    refine congrArg₂ (· * ·) ?_ ?_
    · refine prod_congr rfl fun i' _ => ?_
      rcases eq_or_ne i' i with rfl | hi
      · rw [Function.update_self, hqper, show (m i' + 2 * (r : ℤ) - 1) * (D.selfWrithe i' + 1) =
          (m i' - 1) * (D.selfWrithe i' + 1) + 2 * (r * (D.selfWrithe i' + 1)) by ring,
          Int.negOnePow_add, Int.negOnePow_two_mul, mul_one]
      · rw [Function.update_of_ne hi]
    · have hp := hD.evalAt_coloredBracket_periodic hreg (by omega : 1 ≤ r) hA hrr
        (fun i => m i - 1) i
      rw [heval] at hp
      refine Eq.trans ?_ hp
      refine congrArg (fun c => bracketEval z (D.coloredBracket c)) (funext fun i' => ?_)
      rcases eq_or_ne i' i with rfl | hi
      · simp [add_sub_right_comm]
      · simp [hi]
  have heven : ∀ m i, weightedValue D z (Function.update m i (-m i)) =
      weightedValue D z m := fun m i => by
    simp only [weightedValue]
    have hb : bracketEval z (D.coloredBracket fun i' => Function.update m i (-m i) i' - 1) =
        -bracketEval z (D.coloredBracket fun i' => m i' - 1) := by
      have hp := hD.evalAt_coloredBracket_reflect (A := z) (fun i' => m i' - 1) i
      rw [heval] at hp
      refine Eq.trans ?_ hp
      refine congrArg (fun c => bracketEval z (D.coloredBracket c)) (funext fun i' => ?_)
      rcases eq_or_ne i' i with rfl | hi
      · simp only [Function.update_self]; ring
      · simp [hi]
    rw [hb, ← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ _ (mem_univ i),
      Function.update_self, qInt_neg, show (-m i - 1) * (D.selfWrithe i + 1) =
        (m i - 1) * (D.selfWrithe i + 1) + 2 * (-m i * (D.selfWrithe i + 1)) by ring,
      Int.negOnePow_add, Int.negOnePow_two_mul, mul_one,
      prod_congr rfl fun i' hi => by rw [Function.update_of_ne (ne_of_mem_erase hi)]]
    ring
  have h0 : ∀ m i, qInt (z ^ 2) (m i) = 0 → weightedValue D z m = 0 := fun m i h =>
    mul_eq_zero_of_left (prod_eq_zero (mem_univ i) (by rw [h, zero_mul])) _
  simp only [← weightedValue_natCast]
  rw [sum_piFinset_eq_pow_mul (range (4 * r)) (range (r - 1)) 4 _ fun m i => ?_]
  · rw [LinkDiagram.kirbyJones, map_sum]
    congr 1
    refine (sum_bij (fun (c : D.Component → Fin (r - 1)) _ i => (c i : ℕ)) (fun c _ => by simp)
      (fun c _ c' _ h => funext fun i => Fin.ext (congrFun h i))
      (fun m hm => ⟨fun i => ⟨m i, mem_range.1 (Fintype.mem_piFinset.1 hm i)⟩, mem_univ _, rfl⟩)
      fun c _ => ?_).symm
    rw [map_mul, map_prod, weightedValue_natCast]
    congr 1
    refine prod_congr rfl fun i _ => ?_
    rw [show ((c i : ℕ) : ℤ) + 1 = (((c i : ℕ) + 1 : ℕ) : ℤ) by push_cast; rfl, bracketQInt,
      map_qInt, qInt_natCast]
    congr 1
    ext
    simp [bracketEval]
  · let m' : D.Component → ℤ := fun i' => (m i' : ℤ) + 1
    have hupd : ∀ v : ℕ, (fun i' => ((Function.update m i v i' : ℕ) : ℤ) + 1) =
        Function.update m' i ((v : ℤ) + 1) := fun v => funext fun i' => by
      rcases eq_or_ne i' i with rfl | hi <;> simp [*, m']
    simp only [hupd]
    rw [sum_range_four_mul (by omega : 1 ≤ r) (fun v => weightedValue D z (Function.update m' i v))
      (fun v => by simpa using hper (Function.update m' i v) i)
      (fun v => by simpa using heven (Function.update m' i v) i)
      (h0 (Function.update m' i 0) i (by simp [qInt, qNat]))
      (h0 (Function.update m' i r) i (by simpa using hrz)), nsmul_eq_mul]
    norm_num

end Root

open BraidGroup BraidWord CartanDatum LaurentPolynomial

variable {J : Type*} [Fintype J] {n : ℕ} {component : Fin n → J}

omit [Fintype J] in
/-- A labelling of the positions of an ascending word by the cycles numbers its components. -/
theorem exists_componentEquiv {w : BraidWord n} (hn : 0 < n) {hw : ∀ p, IsTouched w p}
    (hsurj : Function.Surjective component)
    (hiff : ∀ p q, component p = component q ↔ (toPerm (ofWord w)).SameCycle p q) :
    ∃ e : w.closureDiagram.Component ≃ J, ∀ p, e (axisComponent hw p) = component p := by
  have : Nonempty J := ⟨component ⟨0, hn⟩⟩
  obtain ⟨jOf, hj⟩ := exists_componentLabels hw hiff
  have hsurj' : ∀ i : w.closureDiagram.Component, ∃ p, axisComponent hw p = i := by
    rintro (i | k)
    · obtain ⟨v, hv⟩ := w.closureDiagram.exists_componentAt_eq i
      exact ⟨visitTop w v, (componentAt_eq_axisComponent hw v).symm.trans hv⟩
    · exact (Fin.cast (numFreeCircles_closureDiagram hw) k).elim0
  refine ⟨Equiv.ofBijective jOf ⟨fun i i' h => ?_, fun j => ?_⟩, hj⟩
  · obtain ⟨p, rfl⟩ := hsurj' i
    obtain ⟨q, rfl⟩ := hsurj' i'
    rw [hj, hj, hiff] at h
    exact (axisComponent_eq_iff hw).2 h
  · obtain ⟨p, rfl⟩ := hsurj j
    exact ⟨_, hj p⟩

/-- The coefficients of `Ω_g` at a primitive `4r`-th root. -/
theorem kirbyCandidate_apply {r : ℕ} (hr : 2 ≤ r) {z : ℂˣ}
    (hz : IsPrimitiveRoot (z : ℂ) (4 * r)) (v : Fin 1 → ℕ) :
    (typeA 1).kirbyCandidate z v = if v 0 < 4 * r then qNat (z ^ 2) (v 0 + 1) else 0 := by
  classical
  have hN : (typeA 1).connectionIndex = 2 := by
    rw [TypeA.isFiniteType.connectionIndex_eq_natAbs_det]
    simp [typeA, CartanMatrix.A]
  have hord : orderOf (z ^ (2 * (typeA 1).connectionIndex)) = r := by
    rw [hN, ← orderOf_units, Units.val_pow_eq_pow_val]
    exact (hz.pow (by omega) rfl).eq_orderOf.symm
  have hqd : ∀ (q : ℂˣ) (w : Fin 1 → ℕ), (typeA 1).weylQuantumDimension q w = qNat q (w 0 + 1) :=
    fun q w => LusztigSpecialisation.trace_pivotalElement_weylModule_A1 q w
  rw [kirbyCandidate, hord, quantumParameter, hN, Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply, sum_ite_eq', Fintype.mem_piFinset, mem_range,
    Fin.forall_fin_one, hqd]
  exact if_congr (by omega) rfl rfl

/-- At a primitive `4r`-th root of unity the value of a closed braid of `sl₂` with every component
coloured by `Ω_g` is `4 ^ m` times the Kirby-coloured bracket of its diagram, `m` components. -/
theorem isColourValue_kirbyCandidate_iff_kirbyJones {r : ℕ} (hr : 2 ≤ r) {z : ℂˣ}
    (hz : IsPrimitiveRoot (z : ℂ) (4 * r)) {w : BraidWord n} (hn : 0 < n)
    {hw : ∀ p, IsTouched w p} (hasc : IsAscending w) (hsurj : Function.Surjective component)
    (hiff : ∀ p q, component p = component q ↔ (toPerm (ofWord w)).SameCycle p q) (x : ℂ) :
    (typeA 1).IsColourValue z (ofWord w) component (fun _ => (typeA 1).kirbyCandidate z) x ↔
      x = (4 : ℂ) ^ Fintype.card J * bracketEval z (w.closureDiagram.kirbyJones r) := by
  classical
  obtain ⟨e, he⟩ := exists_componentEquiv hn (hw := hw) hsurj hiff
  rw [isColourValue_iff_sum_eval_framedColoredJones z hn hasc hsurj hiff he]
  refine Eq.congr_right ?_
  obtain ⟨L, L', -, hproj⟩ := exists_represents_closureDiagram w hn
  have hrep : w.closureDiagram.RepresentsFramed (L'.blackboard hproj.1.immersed) :=
    ⟨L', hproj, SpatialFramedLink.isIsotopic_refl _⟩
  rw [← Fintype.card_congr e, ← sum_range_four_mul_eq_kirbyJones hrep hr hz]
  rw [sum_subset (s₁ := Fintype.piFinset fun _ : J => ((typeA 1).kirbyCandidate z).support)
    (s₂ := (Fintype.piFinset fun _ : w.closureDiagram.Component => range (4 * r)).image
      fun m j _ => m (e.symm j))]
  · rw [sum_image fun m _ m' _ h => funext fun i => by simpa using congrFun (congrFun h (e i)) 0]
    refine sum_congr rfl fun m hm => ?_
    rw [← e.prod_comp]
    refine congrArg₂ (· * ·) ?_ ?_
    · refine prod_congr rfl fun i _ => ?_
      rw [kirbyCandidate_apply hr hz,
        if_pos (by simpa using mem_range.1 (Fintype.mem_piFinset.1 hm i))]
      simp
    · refine congrArg (fun c => LaurentPolynomial.eval₂ (Int.castRingHom ℂ) z
        (w.closureDiagram.framedColoredJones c)) (funext fun i => ?_)
      simp
  · intro f hf
    refine mem_image.2 ⟨fun i => f (e i) 0, Fintype.mem_piFinset.2 fun i => mem_range.2 ?_, ?_⟩
    · by_contra hlt
      exact (Finsupp.mem_support_iff.1 (Fintype.mem_piFinset.1 hf (e i)))
        ((kirbyCandidate_apply hr hz _).trans (if_neg hlt))
    · funext j k
      simp [Subsingleton.elim k 0]
  · intro f _ hf
    simp only [Fintype.mem_piFinset, not_forall, Finsupp.mem_support_iff, not_not] at hf
    obtain ⟨j, hj'⟩ := hf
    rw [prod_eq_zero (mem_univ j) hj', zero_mul]

end Canon.RankOneBridge

end
