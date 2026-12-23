import Canon.Algebra.PDG.Suspension
import Canon.Lemmas.Links3.PDG.LineDimension
import Canon.Lemmas.PDG.EulerCharacteristic
import Canon.Published3.PDG.EulerClass
import Canon.Published3.PDG.Ground
import Canon.Published3.PDG.Regular

/-!
# Tests for the Euler classes of p-complexes

* The ring: `T^δ` has the `p`-th power `1`; for a differential of degree two the ring is `O_p`.
* The class has the properties of a class in the Grothendieck group: quasi-isomorphic p-DG modules
  have the same class, the class of a cone is the difference of the two classes, the shift of the
  grading multiplies it by `T`, and the ground field in degree `t` has the class `T^t`.
* The `O_p`-dimension is the class in `O_p`.
* For `p = 2` and a differential of degree one the class is the Euler characteristic.
-/

namespace Published3.PDG.EulerClassSanity

open CategoryTheory LaurentPolynomial Module

universe u

/-- The relation in the quotient ring. -/
theorem mk_sum_eq_zero (p : ℕ) (δ : ℤ) :
    Ideal.Quotient.mk (eulerIdeal p δ) (∑ i ∈ Finset.range p, T (i * δ)) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)

/-- The relation in the quotient ring, shifted and with its last term set apart. -/
theorem mk_one_add_sum_eq_zero {p : ℕ} (hp : 0 < p) (δ : ℤ) :
    Ideal.Quotient.mk (eulerIdeal p δ)
      (1 + ∑ j : Fin (p - 1), T (-(((p : ℤ) - 1 - j) * δ))) = 0 := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  have h : (1 + ∑ j : Fin q, T (-(((q + 1 : ℕ) - 1 - (j : ℕ)) * δ)) : ℤ[T;T⁻¹]) =
      T (-(q * δ)) * ∑ i ∈ Finset.range (q + 1), T (i * δ) := by
    rw [Finset.sum_range_succ, mul_add, ← T_add, neg_add_cancel, T_zero, add_comm, Finset.mul_sum,
      Finset.sum_range]
    refine congrArg (· + 1) (Finset.sum_congr rfl fun j _ => ?_)
    rw [← T_add]
    congr 1
    push_cast
    ring
  refine (congrArg _ h).trans ?_
  rw [map_mul, mk_sum_eq_zero, mul_zero]

/-- The `p`-th power of `T^δ` is `1`. -/
theorem mk_T_mul : ∀ (p : ℕ) (δ : ℤ), Ideal.Quotient.mk (eulerIdeal p δ) (T (p * δ)) = 1 := by
  intro p δ
  have h : (T (p * δ) - 1 : ℤ[T;T⁻¹]) = (∑ i ∈ Finset.range p, T (i * δ)) * (T δ - 1) := by
    simp only [← T_pow]
    exact (geom_sum_mul _ p).symm
  exact Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 ⟨_, h⟩)

section Ring

variable (p : ℕ) [NeZero p]

/-- The value of a polynomial at `q` is its class in `O_p`. -/
theorem eval₂_toLaurent_eq_mk (f : Polynomial ℤ) :
    eval₂ (Int.castRingHom (SmallQuantumRing p)) (SmallQuantumRing.q p) (Polynomial.toLaurent f) =
      (AdjoinRoot.mk (∑ i ∈ Finset.range p, Polynomial.X ^ (2 * i)) f : SmallQuantumRing p) := by
  rw [eval₂_toLaurent]
  exact AdjoinRoot.aeval_eq f

/-- **For a differential of degree two the quotient ring is `O_p`**, with `q` the class of `T`. -/
theorem exists_ringEquiv : ∃ e : (ℤ[T;T⁻¹] ⧸ eulerIdeal p 2) ≃+* SmallQuantumRing p,
    ∀ f, e (Ideal.Quotient.mk _ f) =
      eval₂ (Int.castRingHom (SmallQuantumRing p)) (SmallQuantumRing.q p) f := by
  let F := eval₂ (Int.castRingHom (SmallQuantumRing p)) (SmallQuantumRing.q p)
  have hs : (∑ i ∈ Finset.range p, T ((i : ℤ) * 2) : ℤ[T;T⁻¹]) =
      Polynomial.toLaurent (∑ i ∈ Finset.range p, Polynomial.X ^ (2 * i)) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Polynomial.toLaurent_X_pow, mul_comm]; norm_cast
  have hF : ∀ f ∈ eulerIdeal p 2, F f = 0 := fun f hf => by
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.1 hf
    rw [map_mul, hs, show F _ = _ from eval₂_toLaurent_eq_mk p _]
    exact (congrArg (· * F g) AdjoinRoot.mk_self).trans (zero_mul _)
  refine ⟨RingEquiv.ofBijective (Ideal.Quotient.lift (eulerIdeal p 2) F hF) ⟨?_, fun x => ?_⟩,
    fun f => Ideal.Quotient.lift_mk (eulerIdeal p 2) F hF⟩
  · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.lift_mk] at hx
    obtain ⟨n, g, hg⟩ := exists_T_pow f
    have h₀ : AdjoinRoot.mk (∑ i ∈ Finset.range p, Polynomial.X ^ (2 * i)) g = 0 :=
      (eval₂_toLaurent_eq_mk p g).symm.trans
        ((congrArg F hg).trans (by rw [map_mul, hx, zero_mul]; rfl))
    obtain ⟨r, rfl⟩ := AdjoinRoot.mk_eq_zero.1 h₀
    refine Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2
      ⟨Polynomial.toLaurent r * T (-n), ?_⟩)
    rw [hs, ← mul_assoc, ← map_mul, hg, mul_assoc, ← T_add, add_neg_cancel, T_zero, mul_one]
  · obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective x
    exact ⟨Ideal.Quotient.mk _ (Polynomial.toLaurent f), (Ideal.Quotient.lift_mk _ _ _).trans
      (eval₂_toLaurent_eq_mk p f)⟩

end Ring

section Field

variable {k : Type u} [Field k] {p : ℕ} {δ : ℤ} {A : PDG.Alg k p δ}

/-- A finite-dimensional p-DG module has a homogeneous basis, and its graded dimension is the sum of
the powers of `T` with the degrees of the basis as exponents. -/
theorem exists_basis (M : PDG.Mod A) [FiniteDimensional k M.carrier] :
    ∃ (n : ℕ) (b : Basis (Fin n) k M.carrier) (e : Fin n → ℤ), (∀ i, b i ∈ M.grading (e i)) ∧
      PComplex.gradedDim M.grading = ∑ i, T (e i) := by
  have := M.isInternal.chooseDecomposition
  obtain ⟨b, e, he⟩ := PComplex.exists_homogeneous_basis M.grading
  exact ⟨_, b, e, he, PComplex.gradedDim_eq_sum b e he⟩

/-- A sum over the pairs with sum `p - 1` in the opposite order. -/
theorem sum_reflect {V : Type u} [AddCommMonoid V] (F : ℕ → ℕ → V) (p : ℕ) :
    ∑ i ∈ Finset.range p, F i (p - 1 - i) = ∑ i ∈ Finset.range p, F (p - 1 - i) i := by
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Nat.sub_sub_self (Nat.le_sub_one_of_lt (Finset.mem_range.1 hi))]

/-- **The `O_p`-dimension is the class** of a p-DG module with a differential of degree two, under
the identification of the quotient ring with `O_p`. -/
theorem exists_ringEquiv_cyclotomicClass [NeZero p] :
    ∃ e : (ℤ[T;T⁻¹] ⧸ eulerIdeal p 2) ≃+* SmallQuantumRing p,
      e (Ideal.Quotient.mk _ (T 1)) = SmallQuantumRing.q p ∧
        ∀ {A : PDG.Alg k p 2} (M : PDG.Mod A) [FiniteDimensional k M.carrier],
          e (eulerClass M) = cyclotomicClass M := by
  obtain ⟨e, he⟩ := exists_ringEquiv p
  exact ⟨e, (he _).trans (by rw [eval₂_T, zpow_one]), fun M _ => he _⟩

/-- **The class is an invariant of the derived category**: quasi-isomorphic p-DG modules have the
same class. -/
theorem eulerClass_eq_of_isQuasiIso {M N : PDG.Mod A} [FiniteDimensional k M.carrier]
    [FiniteDimensional k N.carrier] {f : M ⟶ N} (hf : PDG.IsQuasiIso f) :
    eulerClass M = eulerClass N := by
  have := M.isInternal.chooseDecomposition
  have := N.isInternal.chooseDecomposition
  obtain ⟨g, hg, hgd, ⟨h, -, hh⟩, ⟨h', -, hh'⟩⟩ := hf
  refine Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (PComplex.dvd_gradedDim_sub M.grading
    N.grading (f := f.toLinearMap.restrictScalars k) (g := g) (h := h) (h' := h') M.map_mem
    M.pow_eq_zero N.map_mem N.pow_eq_zero f.map_mem (LinearMap.ext fun m => (f.map_d m).symm) hg
    (LinearMap.ext fun n => (hgd n).symm) (fun m => (hh m).trans
      (sum_reflect (fun i j => (M.d ^ i) (h ((M.d ^ j) m))) p)) fun n => (hh' n).trans
        (sum_reflect (fun i j => (N.d ^ i) (h' ((N.d ^ j) n))) p)))

/-- For `p = 2` and a differential of degree one the class is the Euler characteristic: the
homomorphism to the integers with `T ↦ -1` sends it to the alternating sum of the dimensions. -/
theorem exists_eulerCharacteristic : ∃ χ : (ℤ[T;T⁻¹] ⧸ eulerIdeal 2 1) →+* ℤ,
    ∀ {A : PDG.Alg k 2 1} (M : PDG.Mod A) [FiniteDimensional k M.carrier],
      χ (eulerClass M) = ∑ᶠ i : ℤ, (finrank k (M.grading i) : ℤ) * i.negOnePow := by
  let F := eval₂ (RingHom.id ℤ) (-1 : ℤˣ)
  have hF : ∀ f ∈ eulerIdeal 2 1, F f = 0 := fun f hf => by
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.1 hf
    simp [F, Finset.sum_range_succ]
  refine ⟨Ideal.Quotient.lift (eulerIdeal 2 1) F hF, fun {A} M _ => ?_⟩
  have := M.isInternal.chooseDecomposition
  refine (Ideal.Quotient.lift_mk (eulerIdeal 2 1) F hF).trans ?_
  refine (F.toAddMonoidHom.map_finsum ((PComplex.finite_support_finrank M.grading).subset
    fun i hi h => hi (by simp [h]))).trans (finsum_congr fun i => ?_)
  change F (((finrank k (M.grading i) : ℕ) : ℤ) • T i) = _
  rw [map_zsmul, eval₂_T, smul_eq_mul]
  rfl

/-- The shift of the grading multiplies the class by a power of `T`. -/
theorem eulerClass_shift (M : PDG.Mod A) [FiniteDimensional k M.carrier] (t : ℤ) :
    letI : FiniteDimensional k (M.shift t).carrier := ‹FiniteDimensional k M.carrier›
    eulerClass (M.shift t) = Ideal.Quotient.mk _ (T t) * eulerClass M := by
  obtain ⟨n, b, e, hb, he⟩ := exists_basis M
  have := (M.shift t).isInternal.chooseDecomposition
  have h : PComplex.gradedDim (M.shift t).grading = ∑ i, T (e i + t) :=
    PComplex.gradedDim_eq_sum (𝒜 := (M.shift t).grading) b (fun i => e i + t) fun i => by
      change b i ∈ M.grading (e i + t - t)
      rw [add_sub_cancel_right]
      exact hb i
  refine (congrArg _ (h.trans ?_)).trans (map_mul _ _ _)
  rw [he, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [← T_add, add_comm]

/-- The class of the ground field in degree `t` is `T^t`. -/
theorem eulerClass_line : ∀ (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] (δ t : ℤ),
    letI : FiniteDimensional k ((regular (ground k p δ)).shift t).carrier :=
      inferInstanceAs (FiniteDimensional k k)
    eulerClass ((regular (ground k p δ)).shift t) = Ideal.Quotient.mk _ (T t) :=
  fun k _ _ _ _ t => congrArg _ (PComplex.gradedDim_line k t)

/-- The `O_p`-dimension of the ground field in degree `t` is `q^t`. -/
theorem cyclotomicClass_line : ∀ (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] (t : ℤ),
    letI : FiniteDimensional k ((regular (ground k p 2)).shift t).carrier :=
      inferInstanceAs (FiniteDimensional k k)
    cyclotomicClass ((regular (ground k p 2)).shift t) =
      ((SmallQuantumRing.q p ^ t : (SmallQuantumRing p)ˣ) : SmallQuantumRing p) :=
  fun k _ _ _ t => (congrArg _ (PComplex.gradedDim_line k t)).trans (eval₂_T _ _ t)

section Cone

variable [Fact p.Prime] [CharP k p]

/-- **The class is additive on exact triangles**: the class of the cone of `u : M ⟶ N` is that of
`N` minus that of `M`. -/
theorem eulerClass_cone {M N : PDG.Mod A} [FiniteDimensional k M.carrier]
    [FiniteDimensional k N.carrier] (u : M ⟶ N) :
    letI : FiniteDimensional k (PDG.Mod.cone u).carrier :=
      inferInstanceAs (FiniteDimensional k (N.carrier × (Fin (p - 1) → M.carrier)))
    eulerClass (PDG.Mod.cone u) = eulerClass N - eulerClass M := by
  obtain ⟨m, b, e, hb, he⟩ := exists_basis M
  obtain ⟨n, b', e', hb', he'⟩ := exists_basis N
  have := (PDG.Mod.cone u).isInternal.chooseDecomposition
  let B := b'.prod (Pi.basis fun _ : Fin (p - 1) => b)
  let E : Fin n ⊕ (Σ _ : Fin (p - 1), Fin m) → ℤ :=
    Sum.elim e' fun y => e y.2 - ((p : ℤ) - 1 - y.1) * δ
  have hB : ∀ x, B x ∈ PDG.Mod.coneGrading M N (E x) := by
    rintro (i | ⟨j, i⟩)
    · rw [show B (Sum.inl i) = (b' i, 0) by simp [B]]
      exact Submodule.mem_prod.2 ⟨hb' i, zero_mem _⟩
    · rw [show B (Sum.inr ⟨j, i⟩) = (0, Pi.single j (b i)) by simp [B]]
      refine Submodule.mem_prod.2 ⟨zero_mem _, Submodule.mem_pi.2 fun l _ => ?_⟩
      by_cases hl : l = j
      · subst hl
        simpa [E] using hb i
      · simp [Pi.single_eq_of_ne hl]
  have h : PComplex.gradedDim (PDG.Mod.cone u).grading = ∑ x, T (E x) :=
    PComplex.gradedDim_eq_sum (𝒜 := (PDG.Mod.cone u).grading) B E hB
  have hr := mk_one_add_sum_eq_zero (Fact.out : p.Prime).pos δ
  have h' : PComplex.gradedDim (PDG.Mod.cone u).grading = PComplex.gradedDim N.grading +
      (∑ j : Fin (p - 1), T (-(((p : ℤ) - 1 - j) * δ))) * PComplex.gradedDim M.grading := by
    rw [h, he, he', Fintype.sum_sum_type, Fintype.sum_sigma, Finset.sum_mul_sum]
    simp only [E, Sum.elim_inl, Sum.elim_inr, ← T_add, neg_add_eq_sub]
  rw [map_add, map_one] at hr
  refine (congrArg _ h').trans ?_
  rw [map_add, map_mul, eulerClass, eulerClass]
  linear_combination Ideal.Quotient.mk (eulerIdeal p δ) (PComplex.gradedDim M.grading) * hr

end Cone

end Field

end Published3.PDG.EulerClassSanity
