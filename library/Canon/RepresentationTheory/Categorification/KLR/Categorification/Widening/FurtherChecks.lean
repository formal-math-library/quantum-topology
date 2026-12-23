import Canon.RepresentationTheory.Categorification.KLR.Categorification
import Canon.RepresentationTheory.Categorification.KLR.GradedInd.Grading

noncomputable section

open QuiverHecke

namespace SimpleGraph

variable {I : Type*} (G : SimpleGraph I) (k : Type*) [CommRing k]

/-- The strand count of a divided-power word `θ` is the degree of its weight `|θ| = Σ_a n_a i_a`.
Catalogue: qt-con-the-homomorphism-a-f-k-0-r. -/
theorem klrGamma_strands (θ : List (I × ℕ)) :
    (θ.map Prod.snd).sum = ((θ.map fun p => Finsupp.single p.1 p.2).sum).degree := by
  induction θ with
  | nil => simp
  | cons p θ ih => rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, map_add,
      Finsupp.degree_single, ih]

/-- A product of factors, each in a given degree, lies in the sum of the degrees.
Catalogue: qt-con-the-homomorphism-a-f-k-0-r. -/
theorem list_prod_map_mem_klrGradedPart {α : Type*} {m : ℕ} (l : List α)
    (f : α → G.KlrHull k m) (d : α → ℤ) (h : ∀ x ∈ l, f x ∈ G.klrGradedPart k m (d x)) :
    (l.map f).prod ∈ G.klrGradedPart k m (l.map d).sum := by
  induction l with
  | nil => exact one_mem_klrGradedPart
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    exact mul_mem_klrGradedPart (h a List.mem_cons_self)
      (ih fun x hx => h x (List.mem_cons_of_mem a hx))

/-- The `n`-th power of an element of degree `d` lies in degree `n d`.
Catalogue: qt-con-the-homomorphism-a-f-k-0-r. -/
theorem pow_mem_klrGradedPart {m : ℕ} {x : G.KlrHull k m} {d : ℤ}
    (hx : x ∈ G.klrGradedPart k m d) (n : ℕ) : x ^ n ∈ G.klrGradedPart k m (n * d) := by
  induction n with
  | zero => simpa using one_mem_klrGradedPart
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact mul_mem_klrGradedPart ih hx

/-- Each letter `c` of the reduced word of `w₀` for the blocks of `θ` crosses two strands of one
block: `c + 1` is a strand, and `î_c = î_{c+1}`.
Catalogue: qt-con-the-homomorphism-a-f-k-0-r. -/
theorem youngLongestWord_adjacent (θ : List (I × ℕ)) :
    ∀ c ∈ KLR.youngLongestWord (θ.map Prod.snd), c + 1 < (θ.map Prod.snd).sum ∧
      (θ.flatMap fun p => List.replicate p.2 p.1)[c]? =
        (θ.flatMap fun p => List.replicate p.2 p.1)[c + 1]? := by
  induction θ with
  | nil => simp [KLR.youngLongestWord]
  | cons p θ ih =>
    intro c hc
    simp only [List.map_cons, KLR.youngLongestWord, List.mem_append, List.mem_map,
      List.mem_flatMap, List.mem_range, List.mem_reverse] at hc
    rcases hc with ⟨j, hj, hcj⟩ | ⟨c', hc', rfl⟩
    · refine ⟨by simp only [List.map_cons, List.sum_cons]; omega, ?_⟩
      rw [List.flatMap_cons, List.getElem?_append_left (by simp; omega),
        List.getElem?_append_left (by simp; omega)]
      simp [show c < p.2 by omega, show c + 1 < p.2 by omega]
    · obtain ⟨h1, h2⟩ := ih c' hc'
      refine ⟨by simp only [List.map_cons, List.sum_cons]; omega, ?_⟩
      rw [List.flatMap_cons, List.getElem?_append_right (by simp),
        List.getElem?_append_right (by simp; omega)]
      simpa [show p.2 + c' + 1 - p.2 = c' + 1 by omega] using h2

/-- The reduced word of `w₀` for the blocks of `θ` has as many letters as `1_θ` has dots;
the closed form is not stated here.
Catalogue: qt-con-the-homomorphism-a-f-k-0-r. -/
theorem youngLongestWord_length_eq_dotExponentSum (θ : List (I × ℕ)) :
    (KLR.youngLongestWord (θ.map Prod.snd)).length =
      (θ.flatMap fun p => (List.range p.2).reverse).sum := by
  induction θ with
  | nil => rfl
  | cons p θ ih =>
    simp [KLR.youngLongestWord, List.length_flatMap, List.sum_reverse, ih]

/-- `ψ(1_θ)` is homogeneous of degree `0` in the hull.
Catalogue: qt-con-the-homomorphism-a-f-k-0-r. -/
theorem klrDividedIdempotentFlip_mem_klrGradedPart (θ : List (I × ℕ)) :
    G.klrDividedIdempotentFlip k θ ∈ G.klrGradedPart k _ 0 := by
  have hcross : G.klrDividedCrossings k θ (KLR.youngLongestWord (θ.map Prod.snd)).reverse ∈
      G.klrGradedPart k _ (-2 * ((KLR.youngLongestWord (θ.map Prod.snd)).length : ℤ)) := by
    have h := list_prod_map_mem_klrGradedPart G k
      (KLR.youngLongestWord (θ.map Prod.snd)).reverse
      (fun c => if h : c < (θ.map Prod.snd).sum - 1 then
        -(Hull.gen _ _ ∅ (.cross ⟨c, h⟩ (KLR.expand θ)) : G.KlrHull k _) else 1)
      (fun _ => -2) ?_
    · unfold klrDividedCrossings
      simpa [mul_comm] using h
    · intro c hc
      rw [List.mem_reverse] at hc
      obtain ⟨h1, h2⟩ := youngLongestWord_adjacent θ c hc
      have h : c < (θ.map Prod.snd).sum - 1 := by omega
      rw [dif_pos h]
      refine Submodule.neg_mem _ ?_
      have hl : KLR.expand θ (lft ⟨c, h⟩) = KLR.expand θ (rgt ⟨c, h⟩) := by
        simp only [KLR.expand, lft, rgt, List.get_eq_getElem, Fin.val_cast]
        apply Option.some_injective
        rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem]
        exact h2
      have hdeg : G.klrDegree (Gen.cross ⟨c, h⟩ (KLR.expand θ)) = -2 := by
        rw [klrDegree_cross, hl, klrPair_self]
      exact hdeg ▸ gen_mem_klrGradedPart _
  have hdots : G.klrDividedDots k θ ∈ G.klrGradedPart k _
      ((((θ.flatMap fun p => (List.range p.2).reverse).sum : ℕ) : ℤ) * 2) := by
    have hlen : (θ.flatMap fun p => (List.range p.2).reverse).length = (θ.map Prod.snd).sum := by
      simp [List.length_flatMap]
    have hmap : (List.finRange (θ.map Prod.snd).sum).map
        (fun a : Fin (θ.map Prod.snd).sum =>
          (θ.flatMap fun p => (List.range p.2).reverse).getD a.1 0) =
          θ.flatMap fun p => (List.range p.2).reverse := by
      apply List.ext_getElem (by simp [hlen])
      intro n h1 h2
      simp [List.getD_eq_getElem?_getD]
    have h := list_prod_map_mem_klrGradedPart G k (List.finRange (θ.map Prod.snd).sum)
      (fun a => (Hull.gen _ _ ∅ (.dot a (KLR.expand θ)) : G.KlrHull k _) ^
        ((θ.flatMap fun p => (List.range p.2).reverse).getD a 0))
      (fun a => (((θ.flatMap fun p => (List.range p.2).reverse).getD a 0 : ℕ) : ℤ) * 2)
      (fun a _ => pow_mem_klrGradedPart G k (by
        simpa [klrDegree_dot] using gen_mem_klrGradedPart (G := G) (k := k)
          (.dot a (KLR.expand θ))) _)
    rw [List.sum_map_mul_right] at h
    have hs : ((List.finRange (θ.map Prod.snd).sum).map
        (fun a : Fin (θ.map Prod.snd).sum =>
          (((θ.flatMap fun p => (List.range p.2).reverse).getD a.1 0 : ℕ) : ℤ))).sum =
          (((θ.flatMap fun p => (List.range p.2).reverse).sum : ℕ) : ℤ) := by
      conv_rhs => rw [← hmap]
      rw [Nat.cast_list_sum, List.map_map]
      rfl
    rw [hs] at h
    unfold klrDividedDots
    rw [List.ofFn_eq_map]
    exact h
  have h := mul_mem_klrGradedPart (mul_mem_klrGradedPart hcross hdots)
    (gen_mem_klrGradedPart (G := G) (k := k) (.idem (KLR.expand θ)))
  rw [klrDegree_idem, youngLongestWord_length_eq_dotExponentSum] at h
  have h0 : -2 * (((θ.flatMap fun p => (List.range p.2).reverse).sum : ℕ) : ℤ) +
      (((θ.flatMap fun p => (List.range p.2).reverse).sum : ℕ) : ℤ) * 2 + 0 = 0 := by ring
  rw [h0] at h
  exact h

/-- `ψ(1_{i^{(2)}})` is an idempotent. With `δ = -τ`, `ψ(1_{i^{(2)}}) = δ x_0 1_{ii}`; the hull's
relations give `τ x_0 - x_1 τ = -1_{ii}` and `τ² = Q_{ii} = 0`, so `τ x_0 τ = -τ`.
Catalogue: qt-con-the-homomorphism-a-f-k-0-r. -/
theorem klrDividedIdempotentFlip_pair_mul_self (i : I) :
    G.klrDividedIdempotentFlip k [(i, 2)] * G.klrDividedIdempotentFlip k [(i, 2)] =
      G.klrDividedIdempotentFlip k [(i, 2)] := by
  have hc : 0 < ([(i, 2)].map Prod.snd).sum - 1 := by simp
  let c : Fin (([(i, 2)].map Prod.snd).sum - 1) := ⟨0, hc⟩
  have hconst : ∀ a, KLR.expand [(i, 2)] a = i := fun a => by
    simp only [KLR.expand, List.get_eq_getElem, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.getElem_replicate]
  have hν : KLR.expand [(i, 2)] ∘ sw c = KLR.expand [(i, 2)] := by
    funext a
    simp [hconst]
  have hF : G.klrDividedIdempotentFlip k [(i, 2)] =
      -(Hull.gen _ _ ∅ (.cross c (KLR.expand [(i, 2)])) : G.KlrHull k _) *
        Hull.gen _ _ ∅ (.dot (lft c) (KLR.expand [(i, 2)])) *
          Hull.gen _ _ ∅ (.idem (KLR.expand [(i, 2)])) := by
    simp only [klrDividedIdempotentFlip, klrDividedDots, klrDividedCrossings]
    rw [show KLR.youngLongestWord ([(i, 2)].map Prod.snd) = [0] from
      (by decide : KLR.youngLongestWord [2] = [0])]
    simp [List.ofFn_succ]
    rfl
  have rel : ∀ {a b : FreeAlgebra k (Gen I ([(i, 2)].map Prod.snd).sum)},
      Rel (G.klrQ.map (MvPolynomial.map (Int.castRingHom k))) a b →
        (RingQuot.mkAlgHom k _ a : G.KlrHull k _) = RingQuot.mkAlgHom k _ b :=
    fun h => RingQuot.mkAlgHom_rel k (Or.inl h)
  have hg : ∀ g : Gen I ([(i, 2)].map Prod.snd).sum,
      (RingQuot.mkAlgHom k _ (FreeAlgebra.ι k g) : G.KlrHull k ([(i, 2)].map Prod.snd).sum) =
        Hull.gen _ _ ∅ g := fun _ => rfl
  have r1 := rel (Rel.idem (KLR.expand [(i, 2)]) (KLR.expand [(i, 2)]))
  have r2 := rel (Rel.dot (lft c) (KLR.expand [(i, 2)]))
  have r3 := rel (Rel.cross c (KLR.expand [(i, 2)]))
  have r4 := rel (Rel.quad c (KLR.expand [(i, 2)]))
  have r5 := rel (Rel.mixed c (lft c) (KLR.expand [(i, 2)]))
  rw [hν] at r3 r4 r5
  simp only [map_mul, hg, if_true] at r1 r2 r3 r4
  simp only [map_mul, map_sub, map_neg, hg, hconst, if_true, sw, Equiv.swap_apply_left] at r5
  have hQ : (G.klrQ.map (MvPolynomial.map (Int.castRingHom k)))
      (KLR.expand [(i, 2)] (lft c)) (KLR.expand [(i, 2)] (rgt c)) = 0 := by
    simp [hconst, klrQ]
  rw [hQ] at r4
  simp only [evalMul, MvPolynomial.support_zero, Finset.sum_empty, map_zero] at r4
  set ν := KLR.expand [(i, 2)]
  set T := (Hull.gen _ _ ∅ (.cross c ν) : G.KlrHull k _)
  set X0 := (Hull.gen _ _ ∅ (.dot (lft c) ν) : G.KlrHull k _)
  set X1 := (Hull.gen _ _ ∅ (.dot (rgt c) ν) : G.KlrHull k _)
  set E := (Hull.gen _ _ ∅ (.idem ν) : G.KlrHull k _)
  have hXE : X0 * E = X0 := by
    rw [r2, mul_assoc (E * X0), r1]
  have hET : E * T = T := by
    conv_lhs => rw [r3]
    rw [← mul_assoc, ← mul_assoc, r1, ← r3]
  have hTX : T * X0 = X1 * T + -E := by
    rw [← r5]
    abel
  have h3 : T * X0 * T = -T := by
    rw [hTX, add_mul, mul_assoc X1, r4, mul_zero, zero_add]
    exact (neg_mul E T).trans (congrArg Neg.neg hET)
  have key : T * X0 * (T * X0) = -(T * X0) := by
    rw [← mul_assoc, h3]
    exact neg_mul T X0
  have hn : -T * X0 = -(T * X0) := by exact neg_mul T X0
  have hnn : -(T * X0) * -(T * X0) = T * X0 * (T * X0) := by exact neg_mul_neg (T * X0) (T * X0)
  rw [hF, mul_assoc (-T), hXE]
  exact (congrArg₂ (· * ·) hn hn).trans (hnn.trans (key.trans hn.symm))

/-- Over a nontrivial ring, `ψ(1_{i^{(2)}}) ≠ 0`. The hull acts on `k²`, the coinvariants
`k ⊕ k x₀` of two strands labelled `i`: `x₀` by `[[0,0],[1,0]]`, `x₁` by `-x₀`, `τ` by
`[[0,-1],[0,0]]`, `1_{ii}` by `1`, every other sequence by `0`; there `ψ(1_{i^{(2)}})` acts by
`[[1,0],[0,0]]`.
Catalogue: qt-con-the-homomorphism-a-f-k-0-r. -/
theorem klrDividedIdempotentFlip_pair_ne_zero [Nontrivial k] (i : I) :
    G.klrDividedIdempotentFlip k [(i, 2)] ≠ 0 := by
  classical
  let c : Fin ([(i, 2)].map Prod.snd).sum → I := fun _ => i
  let D0 : Matrix (Fin 2) (Fin 2) k := !![0, 0; 1, 0]
  let D1 : Matrix (Fin 2) (Fin 2) k := !![0, 0; -1, 0]
  let T0 : Matrix (Fin 2) (Fin 2) k := !![0, -1; 0, 0]
  let f : Gen I ([(i, 2)].map Prod.snd).sum → Matrix (Fin 2) (Fin 2) k := fun g => match g with
    | .idem j => if j = c then 1 else 0
    | .dot a j => if j = c then (if a.1 = 0 then D0 else D1) else 0
    | .cross _ j => if j = c then T0 else 0
  have hl : ∀ l : Fin (([(i, 2)].map Prod.snd).sum - 1), l.1 = 0 := fun l => by
    have : l.1 < 1 := l.2
    omega
  have hsw : ∀ (l : Fin (([(i, 2)].map Prod.snd).sum - 1)) (ν : Fin _ → I),
      ν ∘ sw l = c ↔ ν = c := by
    intro l ν
    constructor
    · intro h
      funext a
      have := congrFun h (sw l a)
      simpa [c, sw, Equiv.swap_apply_self] using this
    · rintro rfl
      rfl
  have hD : D0 * D1 = D1 * D0 := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [D0, D1, Matrix.mul_apply, Fin.sum_univ_two]
  have hTT : T0 * T0 = 0 := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [T0, Matrix.mul_apply, Fin.sum_univ_two]
  have hM0 : T0 * D0 - D1 * T0 = -1 := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [T0, D0, D1]
  have hM1 : T0 * D1 - D0 * T0 = 1 := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [T0, D0, D1]
  have hrel : ∀ ⦃x y : FreeAlgebra k (Gen I ([(i, 2)].map Prod.snd).sum)⦄,
      (Rel (G.klrQ.map (MvPolynomial.map (Int.castRingHom k))) x y ∨
        x ∈ (∅ : Set (FreeAlgebra k (Gen I ([(i, 2)].map Prod.snd).sum))) ∧ y = 0) →
          FreeAlgebra.lift k f x = FreeAlgebra.lift k f y := by
    rintro x y (h | ⟨h, -⟩)
    swap
    · exact ((Set.mem_empty_iff_false x).1 h).elim
    cases h with
    | idem ν ν' =>
      by_cases h : ν = ν'
      · subst h
        by_cases hν : ν = c <;> simp [f, hν]
      · by_cases hν : ν = c
        · subst hν
          have hν' : ν' ≠ c := fun h' => h h'.symm
          simp [f, hν', Ne.symm hν']
        · simp [f, hν, h]
    | dot a ν =>
      by_cases hν : ν = c <;> simp [f, hν]
    | cross l ν =>
      by_cases hν : ν = c <;> simp [f, hν, hsw]
    | dot_comm a b ν =>
      by_cases hν : ν = c
      · simp only [map_mul, FreeAlgebra.lift_ι_apply, f, hν, if_true]
        split_ifs <;> first | rfl | exact hD | exact hD.symm
      · simp [f, hν]
    | quad l ν =>
      by_cases hν : ν = c
      · subst hν
        simp [f, hsw, hTT, evalMul, c, klrQ]
      · simp [f, hν, hsw, evalMul]
    | far l l' ν h =>
      have := hl l
      have := hl l'
      omega
    | braid l l' ν h =>
      have := hl l
      have := hl l'
      omega
    | mixed l a ν =>
      by_cases hν : ν = c
      · subst hν
        have hl0 := hl l
        have ha : a.1 < 2 := a.2
        have hlv : (lft l).1 = 0 := hl0
        have hrv : (rgt l).1 = 1 := show l.1 + 1 = 1 by omega
        have hswl : sw l (lft l) = rgt l := Equiv.swap_apply_left _ _
        have hswr : sw l (rgt l) = lft l := Equiv.swap_apply_right _ _
        have hcc : c (lft l) = c (rgt l) := rfl
        have hne : rgt l ≠ lft l := Fin.ne_of_val_ne (by rw [hrv, hlv]; decide)
        by_cases ha0 : a.1 = 0
        · have hal : a = lft l := Fin.ext (by rw [ha0, hlv])
          subst hal
          simp [f, hsw, hswl, hcc, hlv, hrv, hM0]
        · have har : a = rgt l := Fin.ext (by rw [hrv]; omega)
          subst har
          simp [f, hsw, hswr, hcc, hlv, hrv, hne, hM1]
      · simp only [map_sub, map_mul, FreeAlgebra.lift_ι_apply, f, hν, hsw, if_false, mul_zero,
          sub_zero]
        split_ifs <;> simp [hν]
  let φ := RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k f, hrel⟩
  have hφ : ∀ g, φ (Hull.gen _ _ ∅ g) = f g := fun g => by
    simp only [φ, Hull.gen, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
  have hc : 0 < ([(i, 2)].map Prod.snd).sum - 1 := by simp
  have hexp : KLR.expand [(i, 2)] = c := funext fun a => by
    simp only [KLR.expand, List.get_eq_getElem, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.getElem_replicate, c]
  have hF : G.klrDividedIdempotentFlip k [(i, 2)] =
      -(Hull.gen _ _ ∅ (.cross ⟨0, hc⟩ (KLR.expand [(i, 2)])) : G.KlrHull k _) *
        Hull.gen _ _ ∅ (.dot (lft ⟨0, hc⟩) (KLR.expand [(i, 2)])) *
          Hull.gen _ _ ∅ (.idem (KLR.expand [(i, 2)])) := by
    simp only [klrDividedIdempotentFlip, klrDividedDots, klrDividedCrossings]
    rw [show KLR.youngLongestWord ([(i, 2)].map Prod.snd) = [0] from
      (by decide : KLR.youngLongestWord [2] = [0])]
    simp [List.ofFn_succ]
    rfl
  intro h0
  have h1 := congrArg φ h0
  rw [hF, map_mul, map_mul, map_neg, hφ, hφ, hφ, map_zero, hexp] at h1
  have h00 : (-(f (.cross ⟨0, hc⟩ c)) * f (.dot (lft ⟨0, hc⟩) c) * f (.idem c)) 0 0 = 1 := by
    simp [f, lft, T0, D0, Matrix.mul_apply, Fin.sum_univ_two]
  rw [h1] at h00
  exact zero_ne_one h00

end SimpleGraph
