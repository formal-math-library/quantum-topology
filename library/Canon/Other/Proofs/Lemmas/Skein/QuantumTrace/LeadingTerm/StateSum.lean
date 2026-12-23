import Canon.Other.Proofs.Skein.QuantumTrace.StatedTrace
import Canon.Other.Proofs.Lemmas.Skein.BasedQuantumTorus.Basis

/-!
# The leading term of a state sum

If every summand of a state sum is a monomial whose exponent at an edge is at most the number of
ends over that edge, with equality only for the state with all signs positive, then this number
is the leading exponent of the sum.
-/

noncomputable section

open scoped TensorProduct Manifold

namespace Canon

namespace BasedQuantumTorus

variable {R : Type*} [CommRing R] {ι n : Type*} [Fintype ι] [Fintype n] {κ : n → Type*}
  [∀ k, Fintype (κ k)] (u : Rˣ) (L : Matrix ι ι ℤ) (L' : ∀ k, Matrix (κ k) (κ k) ℤ)

/-- The product over the factors of the coefficients at given exponents. -/
def piCoeff (b : ∀ k, κ k → ℤ) : (⨂[R] k, BasedQuantumTorus u (L' k)) →ₗ[R] R :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra R n R).compLinearMap fun k =>
    (basis u (L' k)).coord (b k))

/-- The coefficient at given exponents of a tensor of factors is the product of theirs. -/
theorem piCoeff_tprod (b : ∀ k, κ k → ℤ) (v : ∀ k, BasedQuantumTorus u (L' k)) :
    piCoeff u L' b (PiTensorProduct.tprod R v) = ∏ k, (basis u (L' k)).repr (v k) (b k) := by
  simp [piCoeff, Module.Basis.coord_apply]

variable {L} {L'} (π : ∀ k, κ k → ι)

/-- A coefficient is the coefficient of the image in the factors at the pulled back exponents,
when every index lies under one of a factor. -/
theorem repr_eq_piCoeff_gluingMapPi (hπ : ∀ i, ∃ k e, π k e = i) (x : BasedQuantumTorus u L)
    (a : ι → ℤ) :
    (basis u L).repr x a = piCoeff u L' (fun k => a ∘ π k) (gluingMapPi u L u L' π x) := by
  classical
  have h : (basis u L).coord a =
      (piCoeff u L' fun k => a ∘ π k) ∘ₗ gluingMapPi u L u L' π := by
    refine (basis u L).ext fun b => ?_
    rw [LinearMap.comp_apply, basis_apply, gluingMapPi_monomial, piCoeff_tprod,
      Module.Basis.coord_apply]
    simp only [basis_repr_monomial, Finsupp.single_apply]
    by_cases hab : b = a
    · simp [hab]
    · rw [if_neg hab]
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hab
      obtain ⟨k, e, rfl⟩ := hπ i
      exact (Finset.prod_eq_zero (Finset.mem_univ k)
        (if_neg fun hk => hi (congrFun hk e))).symm
  exact LinearMap.congr_fun h x

/-- The coefficients of an element whose image in the factors is a sum over states of tensors of
monomials: at each exponent the sum over the states with that exponent. -/
theorem repr_eq_sum_ite_of_sum (hπ : ∀ i, ∃ k e, π k e = i) {x : BasedQuantumTorus u L}
    {σ : Type*} (S : Finset σ) (v : σ → ∀ k, BasedQuantumTorus u (L' k))
    (hsum : gluingMapPi u L u L' π x = ∑ s ∈ S, PiTensorProduct.tprod R (v s))
    (c : σ → n → R) (ex : σ → ∀ k, κ k → ℤ)
    (hv : ∀ s ∈ S, ∀ k, v s k = c s k • monomial u (L' k) (ex s k)) (a : ι → ℤ)
    [DecidablePred fun s => ∀ k, ex s k = a ∘ π k] :
    (basis u L).repr x a = ∑ s ∈ S, if ∀ k, ex s k = a ∘ π k then ∏ k, c s k else 0 := by
  classical
  rw [repr_eq_piCoeff_gluingMapPi u π hπ, hsum, map_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [piCoeff_tprod]
  simp only [hv s hs, map_smul, basis_repr_monomial, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.single_apply]
  convert Fintype.prod_ite_zero

/-- Each exponent of such an element is that of a state without a vanishing factor. -/
theorem exists_of_repr_ne_zero_of_sum (hπ : ∀ i, ∃ k e, π k e = i) {x : BasedQuantumTorus u L}
    {σ : Type*} (S : Finset σ) (v : σ → ∀ k, BasedQuantumTorus u (L' k))
    (hsum : gluingMapPi u L u L' π x = ∑ s ∈ S, PiTensorProduct.tprod R (v s))
    (c : σ → n → R) (ex : σ → ∀ k, κ k → ℤ)
    (hv : ∀ s ∈ S, ∀ k, v s k = c s k • monomial u (L' k) (ex s k)) {a : ι → ℤ}
    (ha : (basis u L).repr x a ≠ 0) :
    ∃ s ∈ S, (∀ k, c s k ≠ 0) ∧ ∀ k, ex s k = a ∘ π k := by
  classical
  rw [repr_eq_sum_ite_of_sum u π hπ S v hsum c ex hv] at ha
  obtain ⟨s, hs, hs'⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  split_ifs at hs' with h
  · exact ⟨s, hs, fun k hk => hs' (Finset.prod_eq_zero (Finset.mem_univ k) hk), h⟩
  · exact absurd rfl hs'

/-- An element whose image in the factors is a sum over states of tensors of monomials, such that
of the states without a vanishing factor all have exponents at most `m` and only `s₀` reaches
`m`: its coefficient at `m` is that of `s₀`, and all its exponents are at most `m`. -/
theorem repr_eq_prod_and_le_of_sum (hπ : ∀ i, ∃ k e, π k e = i)
    {x : BasedQuantumTorus u L} {σ : Type*} (S : Finset σ)
    (v : σ → ∀ k, BasedQuantumTorus u (L' k))
    (hsum : gluingMapPi u L u L' π x = ∑ s ∈ S, PiTensorProduct.tprod R (v s))
    (c : σ → n → R) (ex : σ → ∀ k, κ k → ℤ)
    (hv : ∀ s ∈ S, ∀ k, v s k = c s k • monomial u (L' k) (ex s k)) (m : ι → ℤ)
    (hle : ∀ s ∈ S, (∀ k, c s k ≠ 0) → ∀ k e, ex s k e ≤ m (π k e)) {s₀ : σ} (hs₀ : s₀ ∈ S)
    (hex₀ : ∀ k e, ex s₀ k e = m (π k e))
    (huniq : ∀ s ∈ S, (∀ k, c s k ≠ 0) → (∀ k e, ex s k e = m (π k e)) → s = s₀) :
    (basis u L).repr x m = ∏ k, c s₀ k ∧
      ∀ a, (basis u L).repr x a ≠ 0 → ∀ i, a i ≤ m i := by
  classical
  have key : ∀ a, (basis u L).repr x a =
      ∑ s ∈ S, if ∀ k, ex s k = a ∘ π k then ∏ k, c s k else 0 := fun a =>
    repr_eq_sum_ite_of_sum u π hπ S v hsum c ex hv a
  have hne : ∀ {s}, (∏ k, c s k) ≠ 0 → ∀ k, c s k ≠ 0 := fun h k hk =>
    h (Finset.prod_eq_zero (Finset.mem_univ k) hk)
  refine ⟨?_, fun a ha i => ?_⟩
  · rw [key, Finset.sum_eq_single_of_mem s₀ hs₀ fun s hs hs' => ?_,
      if_pos (fun k => funext (hex₀ k) : ∀ k, ex s₀ k = m ∘ π k)]
    split_ifs with h
    · by_contra h0
      exact hs' (huniq s hs (hne h0) fun k e => congrFun (h k) e)
    · rfl
  · obtain ⟨k, e, rfl⟩ := hπ i
    obtain ⟨s, hs, hs', h⟩ := exists_of_repr_ne_zero_of_sum u π hπ S v hsum c ex hv ha
    exact (congrFun (h k) e).symm.le.trans (hle s hs hs' k e)

/-- The leading exponent of an element whose image in the factors is a sum over states of tensors
of monomials with exponents at most `m`, only the state `s₀` reaching `m`. -/
theorem repr_le_and_ne_zero_of_sum [NoZeroDivisors R] [Nontrivial R]
    (hπ : ∀ i, ∃ k e, π k e = i)
    {x : BasedQuantumTorus u L} {σ : Type*} (S : Finset σ)
    (v : σ → ∀ k, BasedQuantumTorus u (L' k))
    (hsum : gluingMapPi u L u L' π x = ∑ s ∈ S, PiTensorProduct.tprod R (v s))
    (c : σ → n → R) (ex : σ → ∀ k, κ k → ℤ)
    (hv : ∀ s ∈ S, ∀ k, v s k = c s k • monomial u (L' k) (ex s k)) (m : ι → ℤ)
    (hle : ∀ s ∈ S, ∀ k e, ex s k e ≤ m (π k e)) {s₀ : σ} (hs₀ : s₀ ∈ S)
    (hex₀ : ∀ k e, ex s₀ k e = m (π k e)) (hc₀ : ∀ k, c s₀ k ≠ 0)
    (huniq : ∀ s ∈ S, (∀ k e, ex s k e = m (π k e)) → s = s₀) :
    (basis u L).repr x m ≠ 0 ∧ ∀ a, (basis u L).repr x a ≠ 0 → ∀ i, a i ≤ m i := by
  obtain ⟨h, h'⟩ := repr_eq_prod_and_le_of_sum u π hπ S v hsum c ex hv m (fun s hs _ => hle s hs)
    hs₀ hex₀ fun s hs _ => huniq s hs
  exact ⟨h ▸ Finset.prod_ne_zero_iff.2 fun k _ => hc₀ k, h'⟩

end BasedQuantumTorus

section Count

variable {P K : Type*} [Fintype P] [DecidableEq K]

/-- The sum of the signs of the ends over one edge. -/
def signSum (onEdge : P → K) (s : P → ℤˣ) (e : K) : ℤ :=
  ∑ p ∈ Finset.univ.filter (onEdge · = e), (s p : ℤ)

/-- The sum of signs over an edge is at most the number of ends there. -/
theorem signSum_le_card (onEdge : P → K) (s : P → ℤˣ) (e : K) :
    signSum onEdge s e ≤ (Finset.univ.filter (onEdge · = e)).card := by
  refine (Finset.sum_le_card_nsmul _ _ 1 fun p _ => ?_).trans (by simp)
  rcases Int.units_eq_one_or (s p) with h | h <;> simp [h]

/-- The sums of signs reach the numbers of ends only when all signs are positive. -/
theorem signSum_eq_card_iff (onEdge : P → K) (s : P → ℤˣ) :
    (∀ e, signSum onEdge s e = (Finset.univ.filter (onEdge · = e)).card) ↔ ∀ p, s p = 1 := by
  refine ⟨fun h p => ?_, fun h e => by simp [signSum, h]⟩
  by_contra hp
  have hp' : s p = -1 := (Int.units_eq_one_or (s p)).resolve_left hp
  refine (lt_irrefl (signSum onEdge s (onEdge p))) ?_
  calc signSum onEdge s (onEdge p)
      < ∑ _q ∈ Finset.univ.filter (onEdge · = onEdge p), (1 : ℤ) :=
        Finset.sum_lt_sum (fun q _ => by
          rcases Int.units_eq_one_or (s q) with h | h <;> simp [h])
          ⟨p, by simp, by simp [hp']⟩
    _ = signSum onEdge s (onEdge p) := by rw [h]; simp

end Count

namespace IdealTriangulation

open Skein BasedQuantumTorus MulOpposite

/-- The leading exponent of a state sum over the pieces of a cut surface: if in each piece the
value of a state is a multiple of the monomial of the sums of its signs over the edges, non-zero
when all signs are positive, and every edge `i` has `m i` ends over it in each piece, then `m` is
the leading exponent. The stated tangle has all its signs positive. -/
theorem repr_le_and_ne_zero_of_stateSum {S : MarkedSurface} {R : Type*} [CommRing R]
    [NoZeroDivisors R] [Nontrivial R] (T : IdealTriangulation S) (ω : Rˣ)
    (G : SurfaceGluing S) (Tp : ∀ k, IdealTriangulation (G.piece k))
    (π : ∀ k, Fin (Tp k).numEdges → Fin T.numEdges) (hπ : ∀ i, ∃ k e, π k e = i)
    {x : T.gluing.ChekhovFockAlgebra ω} {α : StatedTangle S.punctured} (hα : α.IsPlus)
    (β : ∀ k, Tangle (G.piece k).punctured)
    (value : ∀ k, StatedTangle (G.piece k).punctured → (Tp k).gluing.ChekhovFockAlgebra ω)
    (hsum : gluingMapPi ω T.gluing.skewAdjacency ω (fun k => (Tp k).gluing.skewAdjacency) π x =
      ∑ s ∈ G.compatibleStates α β, PiTensorProduct.tprod R fun k => value k ⟨β k, s k⟩)
    (onEdge : ∀ k, (β k).End → Fin (Tp k).numEdges) (m : Fin T.numEdges → ℤ)
    (hm : ∀ k e, m (π k e) = (Finset.univ.filter (onEdge k · = e)).card)
    (hvalue : ∀ k (s : (β k).End → ℤˣ), ∃ c : R, value k ⟨β k, s⟩ =
      c • monomial ω (Tp k).gluing.skewAdjacency (signSum (onEdge k) s))
    (hplus : ∀ k, value k ⟨β k, fun _ => 1⟩ ≠ 0) :
    (basis ω T.gluing.skewAdjacency).repr x m ≠ 0 ∧
      ∀ a, (basis ω T.gluing.skewAdjacency).repr x a ≠ 0 → ∀ i, a i ≤ m i := by
  choose c hc using hvalue
  refine repr_le_and_ne_zero_of_sum (u := ω) π hπ (G.compatibleStates α β) _ hsum
    (fun s k => c k (s k)) (fun s k => signSum (onEdge k) (s k)) (fun s _ k => hc k (s k)) m
    (fun s _ k e => (signSum_le_card _ _ _).trans (hm k e).ge)
    (s₀ := fun k _ => 1) ?_ (fun k e => ?_) (fun k h => ?_) fun s _ h => ?_
  · simp only [SurfaceGluing.compatibleStates, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun _ _ _ _ _ => rfl, fun _ _ q _ => (hα q).symm⟩
  · rw [hm]
    exact (signSum_eq_card_iff _ _).2 (fun _ => rfl) e
  · exact hplus k (by rw [hc k, h, zero_smul])
  · exact funext fun k => funext ((signSum_eq_card_iff _ _).1 fun e => (h k e).trans (hm k e))

/-- The leading term of a state sum of a tangle with all signs positive, over any commutative
ring: if in each piece every value is a multiple of the monomial of the sums of signs, a unit one
when all signs are positive, the numbers of ends over the edges are the leading exponent and its
coefficient is a unit. -/
theorem isUnit_repr_and_le_of_stateSum {S : MarkedSurface} {R : Type*} [CommRing R]
    (T : IdealTriangulation S) (ω : Rˣ)
    (G : SurfaceGluing S) (Tp : ∀ k, IdealTriangulation (G.piece k))
    (π : ∀ k, Fin (Tp k).numEdges → Fin T.numEdges) (hπ : ∀ i, ∃ k e, π k e = i)
    {x : T.gluing.ChekhovFockAlgebra ω} {α : StatedTangle S.punctured} (hα : α.IsPlus)
    (β : ∀ k, Tangle (G.piece k).punctured)
    (value : ∀ k, StatedTangle (G.piece k).punctured → (Tp k).gluing.ChekhovFockAlgebra ω)
    (hsum : gluingMapPi ω T.gluing.skewAdjacency ω (fun k => (Tp k).gluing.skewAdjacency) π x =
      ∑ s ∈ G.compatibleStates α β, PiTensorProduct.tprod R fun k => value k ⟨β k, s k⟩)
    (onEdge : ∀ k, (β k).End → Fin (Tp k).numEdges) (m : Fin T.numEdges → ℤ)
    (hm : ∀ k e, m (π k e) = (Finset.univ.filter (onEdge k · = e)).card)
    (hvalue : ∀ k (s : (β k).End → ℤˣ), ∃ c : R, value k ⟨β k, s⟩ =
      c • monomial ω (Tp k).gluing.skewAdjacency (signSum (onEdge k) s))
    (hplus : ∀ k, ∃ c : R, IsUnit c ∧ value k ⟨β k, fun _ => 1⟩ =
      c • monomial ω (Tp k).gluing.skewAdjacency (signSum (onEdge k) fun _ => 1)) :
    IsUnit ((basis ω T.gluing.skewAdjacency).repr x m) ∧
      ∀ a, (basis ω T.gluing.skewAdjacency).repr x a ≠ 0 → ∀ i, a i ≤ m i := by
  classical
  choose c hc using hvalue
  choose d hd hd' using hplus
  let c' : ∀ k, ((β k).End → ℤˣ) → R := fun k => Function.update (c k) (fun _ => 1) (d k)
  have hc' : ∀ k s, value k ⟨β k, s⟩ =
      c' k s • monomial ω (Tp k).gluing.skewAdjacency (signSum (onEdge k) s) := fun k s => by
    rcases eq_or_ne s (fun _ => 1) with rfl | h
    · simpa [c'] using hd' k
    · simpa [c', h] using hc k s
  obtain ⟨h, h'⟩ := repr_eq_prod_and_le_of_sum (u := ω) π hπ (G.compatibleStates α β) _ hsum
    (fun s k => c' k (s k)) (fun s k => signSum (onEdge k) (s k)) (fun s _ k => hc' k (s k)) m
    (fun s _ _ k e => (signSum_le_card _ _ _).trans (hm k e).ge)
    (s₀ := fun k _ => 1)
    (by
      simp only [SurfaceGluing.compatibleStates, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun _ _ _ _ _ => rfl, fun _ _ q _ => (hα q).symm⟩)
    (fun k e => by rw [hm]; exact (signSum_eq_card_iff _ _).2 (fun _ => rfl) e)
    fun s _ _ h => funext fun k =>
      funext ((signSum_eq_card_iff _ _).1 fun e => (h k e).trans (hm k e))
  exact ⟨h ▸ IsUnit.prod_iff.2 fun k _ => by simpa [c'] using hd k, h'⟩

end IdealTriangulation

end Canon
