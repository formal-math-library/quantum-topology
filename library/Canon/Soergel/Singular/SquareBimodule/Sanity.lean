import Canon.Lemmas.Soergel.Singular.SquareInvariants
import Canon.Soergel.Singular.SquareBimodule
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Rat.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for the singular Soergel bimodules of a crossing

The bimodule is the tensor product of two rings of partially symmetric polynomials over a third,
and the universal factorization ring of Mathlib over the ring of the left alphabets.  For `i = b`
it is the latter ring, and for two uncoloured strands the dimensions of all degrees are computed.
-/

noncomputable section

namespace Soergel.SquareBimoduleSanity

open Polynomial PartiallySymmetric Singular TensorProduct

variable (k : Type) [CommRing k] (a b i : ℕ)

/-- Algebra maps out of `M_i` are the choices of five monic polynomials of degrees `i`, `a - i`,
`b`, `b - i`, `a` with `A' B = C' D`: the tensor product of the rings of the left and of the right
alphabets over the ring of the common alphabet and of their union. -/
theorem existsUnique_algHom {T : Type} [CommRing T] [Algebra k T] (Y : Fin i → T)
    (A : Fin (a - i) → T) (B : Fin b → T) (C' : Fin (b - i) → T) (D : Fin a → T)
    (h : monicOf A * monicOf B = monicOf C' * monicOf D) :
    ∃! φ : SquareRing k a b i →ₐ[k] T,
      ∀ g, φ (Ideal.Quotient.mk _ (MvPolynomial.X g)) =
        Sum.elim Y (Sum.elim A (Sum.elim B (Sum.elim C' D))) g :=
  SquareRing.existsUnique_algHom k Y A B C' D h

/-- `M_i` is the tensor product `R_{i, a-i, b} ⊗ R_{i, b-i, a}` over `R_{i, a+b-i}` of rings of
partially symmetric polynomials in `a + b` roots.  The generators are the elementary symmetric
polynomials of the blocks, up to sign: those of the left ring for the common alphabet, the rest of
the first left one and the second left one, and those of the right ring for the rest of the first
right alphabet and the second right one. -/
theorem exists_algEquiv_tensorProduct_partiallySymmetric [IsDomain k] (ha : i ≤ a)
    (hb : i ≤ b) :
    letI := (Subalgebra.inclusion (twoSymmetric_le k a b i a)).toAlgebra
    letI := (Subalgebra.inclusion (twoSymmetric_le k a b i b)).toAlgebra
    ∃ e : SquareRing k a b i ≃ₐ[k]
        ThreeSymmetric k a b i a ⊗[TwoSymmetric k a b i] ThreeSymmetric k a b i b,
      (∀ r : Fin i, e (Ideal.Quotient.mk _ (MvPolynomial.X (.common r))) =
        blockSym _ 0 r ⊗ₜ 1) ∧
      (∀ r : Fin (a - i), e (Ideal.Quotient.mk _ (MvPolynomial.X (.leftFirst r))) =
        blockSym _ 1 r ⊗ₜ 1) ∧
      (∀ r : Fin b, e (Ideal.Quotient.mk _ (MvPolynomial.X (.leftSecond r))) =
        blockSym _ 2 r ⊗ₜ 1) ∧
      (∀ r : Fin (b - i), e (Ideal.Quotient.mk _ (MvPolynomial.X (.rightFirst r))) =
        1 ⊗ₜ blockSym _ 1 r) ∧
      ∀ r : Fin a, e (Ideal.Quotient.mk _ (MvPolynomial.X (.rightSecond r))) =
        1 ⊗ₜ blockSym _ 2 r :=
  SquareRing.exists_algEquiv k ha hb

/-- The ring `R^{i, a-i, b}` of the left alphabets: polynomials in the coefficients of the three
left polynomials. -/
abbrev LeftRing : Type := MvPolynomial (Fin i ⊕ Fin (a - i) ⊕ Fin b) k

/-- The polynomial of the left roots outside the common alphabet. -/
def leftProduct : MonicDegreeEq (LeftRing k a b i) (a - i + b) :=
  ⟨monicOf (fun t : Fin (a - i) => MvPolynomial.X (.inr (.inl t))) *
      monicOf (fun t : Fin b => MvPolynomial.X (.inr (.inr t))),
    ((hasTop_monicOf _).mul (hasTop_monicOf _)).2,
    fun _ h => coeff_eq_zero_of_natDegree_lt
      (((hasTop_monicOf _).mul (hasTop_monicOf _)).1.trans_lt h)⟩

/-- `M_i` is the universal ring over that of the left alphabets in which the polynomial of the left
roots outside the common alphabet is a product of monic polynomials of degrees `b - i` and `a`. -/
theorem exists_ringEquiv_universalFactorizationRing (h : a - i + b = b - i + a) :
    ∃ e : SquareRing k a b i ≃+* UniversalFactorizationRing (b - i) a h (leftProduct k a b i),
      ∀ x : Fin i ⊕ Fin (a - i) ⊕ Fin b, e (Ideal.Quotient.mk _ (MvPolynomial.X
          (Sum.elim .common (Sum.elim .leftFirst .leftSecond) x))) =
        algebraMap _ _ (MvPolynomial.X x : LeftRing k a b i) := by
  let U := UniversalFactorizationRing (b - i) a h (leftProduct k a b i)
  let F := UniversalFactorizationRing.factor₁ (b - i) a h (leftProduct k a b i)
  let G := UniversalFactorizationRing.factor₂ (b - i) a h (leftProduct k a b i)
  let : Algebra k U := ((algebraMap (LeftRing k a b i) U).comp (algebraMap k _)).toAlgebra
  have hF : monicOf (fun t : Fin (b - i) => F.1.coeff t) = F.1 :=
    monicOf_coeff ⟨natDegree_le_iff_coeff_eq_zero.mpr fun t ht => F.2.2 t ht, F.2.1⟩
  have hG : monicOf (fun t : Fin a => G.1.coeff t) = G.1 :=
    monicOf_coeff ⟨natDegree_le_iff_coeff_eq_zero.mpr fun t ht => G.2.2 t ht, G.2.1⟩
  let x : Fin i ⊕ Fin (a - i) ⊕ Fin b → U := fun y =>
    algebraMap (LeftRing k a b i) U (MvPolynomial.X y)
  obtain ⟨φ, hφ, -⟩ := existsUnique_algHom k a b i (T := U) (fun t => x (.inl t))
    (fun t => x (.inr (.inl t))) (fun t => x (.inr (.inr t))) (fun t => F.1.coeff t)
    (fun t => G.1.coeff t) (by
      rw [hF, hG, UniversalFactorizationRing.factor₁_mul_factor₂]
      simp only [x, ← map_monicOf, ← Polynomial.map_mul]
      rfl)
  let l : LeftRing k a b i →ₐ[k] SquareRing k a b i := MvPolynomial.aeval fun y =>
    Ideal.Quotient.mk _ (MvPolynomial.X (Sum.elim .common (Sum.elim .leftFirst .leftSecond) y))
  let : Algebra (LeftRing k a b i) (SquareRing k a b i) := l.toRingHom.toAlgebra
  have hsq : ∀ {n : ℕ} (g : Fin n → SquareGen a b i), (squarePoly k a b i g).coeff n = 1 ∧
      ∀ t > n, (squarePoly k a b i g).coeff t = 0 := fun g =>
    ⟨(hasTop_monicOf _).2, fun t ht =>
      coeff_eq_zero_of_natDegree_lt ((hasTop_monicOf _).1.trans_lt ht)⟩
  have hl : ∀ y, l (MvPolynomial.X y) = Ideal.Quotient.mk _ (MvPolynomial.X
      (Sum.elim .common (Sum.elim .leftFirst .leftSecond) y)) := MvPolynomial.aeval_X _
  obtain ⟨ψ, hψ⟩ := (UniversalFactorizationRing.homEquiv (SquareRing k a b i) (b - i) a h
    (leftProduct k a b i)).surjective ⟨(⟨squarePoly k a b i .rightFirst, hsq _⟩,
      ⟨squarePoly k a b i .rightSecond, hsq _⟩), by
      refine (squarePoly_relation k a b i).symm.trans ?_
      change _ = (monicOf _ * monicOf _).map l.toRingHom
      rw [Polynomial.map_mul, map_monicOf, map_monicOf]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hl]
      rfl⟩
  have hψF : F.1.map ψ.toRingHom = squarePoly k a b i .rightFirst :=
    congrArg (fun q => q.1.1.1) hψ
  have hψG : G.1.map ψ.toRingHom = squarePoly k a b i .rightSecond :=
    congrArg (fun q => q.1.2.1) hψ
  have hψl : ∀ y, ψ (algebraMap (LeftRing k a b i) U y) = l y := ψ.commutes
  have hφl : ∀ y, φ (l y) = algebraMap (LeftRing k a b i) U y := RingHom.congr_fun
    (MvPolynomial.ringHom_ext (f := φ.toRingHom.comp l.toRingHom)
      (fun c => (congrArg φ (l.commutes c)).trans (φ.commutes c)) fun y => (congrArg φ (hl y)).trans
        (by rcases y with t | t | t <;> exact hφ _))
  let φ' : SquareRing k a b i →ₐ[LeftRing k a b i] U := { φ.toRingHom with commutes' := hφl }
  have h1 : φ'.comp ψ = AlgHom.id _ U := by
    apply (UniversalFactorizationRing.homEquiv U (b - i) a h (leftProduct k a b i)).injective
    refine Subtype.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
    · change F.1.map (φ.toRingHom.comp ψ.toRingHom) = F.1.map (RingHom.id U)
      rw [← Polynomial.map_map, hψF, squarePoly, map_monicOf, Polynomial.map_id, ← hF]
      congr 1
      funext t
      exact hφ _
    · change G.1.map (φ.toRingHom.comp ψ.toRingHom) = G.1.map (RingHom.id U)
      rw [← Polynomial.map_map, hψG, squarePoly, map_monicOf, Polynomial.map_id, ← hG]
      congr 1
      funext t
      exact hφ _
  have h2 : ∀ z, ψ (φ z) = z := RingHom.congr_fun (Ideal.Quotient.ringHom_ext
    (f := ψ.toRingHom.comp φ.toRingHom) (g := RingHom.id _) (MvPolynomial.ringHom_ext
      (fun c => (congrArg ψ (φ.commutes c)).trans ((hψl _).trans (l.commutes c))) fun g => by
        refine (congrArg ψ (hφ g)).trans ?_
        rcases g with t | t | t | t | t
        · exact (hψl _).trans (hl _)
        · exact (hψl _).trans (hl _)
        · exact (hψl _).trans (hl _)
        · have := congrArg (fun P => P.coeff (t : ℕ)) hψF
          rw [coeff_map, coeff_squarePoly] at this
          exact this
        · have := congrArg (fun P => P.coeff (t : ℕ)) hψG
          rw [coeff_map, coeff_squarePoly] at this
          exact this))
  exact ⟨RingEquiv.ofBijective φ ⟨fun y z hyz => by rw [← h2 y, hyz, h2],
    fun u => ⟨ψ u, AlgHom.congr_fun h1 u⟩⟩, fun y => by
      rcases y with t | t | t <;> exact hφ _⟩

/-- The relation holds in `M_i`: the union of the rest of the left alphabet with the second left
one is the union of the two right ones. -/
theorem left_union_eq_right_union (t : ℕ) :
    (squarePoly k a b i .leftFirst * squarePoly k a b i .leftSecond).coeff t =
      (squarePoly k a b i .rightFirst * squarePoly k a b i .rightSecond).coeff t := by
  rw [squarePoly_relation]

/-- For two uncoloured strands and `i = 0` the sums and the products of the roots agree. -/
theorem relation_one_one_zero :
    (Ideal.Quotient.mk (squareIdeal k 1 1 0)) (MvPolynomial.X (.leftFirst 0) +
          MvPolynomial.X (.leftSecond 0)) =
        (Ideal.Quotient.mk (squareIdeal k 1 1 0)) (MvPolynomial.X (.rightFirst 0) +
          MvPolynomial.X (.rightSecond 0)) ∧
      (Ideal.Quotient.mk (squareIdeal k 1 1 0)) (MvPolynomial.X (.leftFirst 0) *
          MvPolynomial.X (.leftSecond 0)) =
        (Ideal.Quotient.mk (squareIdeal k 1 1 0)) (MvPolynomial.X (.rightFirst 0) *
          MvPolynomial.X (.rightSecond 0)) := by
  have hp : ∀ {n : ℕ} (g : Fin n → SquareGen 1 1 0) (hn : n = 1), squarePoly k 1 1 0 g =
      X + C (Ideal.Quotient.mk _ (MvPolynomial.X (g ⟨0, by omega⟩))) := fun g hn => by
    subst hn
    simp [squarePoly, monicOf]
  have hmul : ∀ u v : SquareRing k 1 1 0,
      (X + C u) * (X + C v) = X ^ 2 + C (u + v) * X + C (u * v) := fun u v => by
    rw [map_add, map_mul]
    ring
  have h1 := left_union_eq_right_union k 1 1 0 1
  have h0 := left_union_eq_right_union k 1 1 0 0
  rw [hp SquareGen.leftFirst rfl, hp SquareGen.leftSecond rfl, hp SquareGen.rightFirst rfl,
    hp SquareGen.rightSecond rfl, hmul, hmul] at h0 h1
  simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C] at h0 h1
  norm_num at h0 h1
  exact ⟨by simpa using h1, by simpa using h0⟩

/-- For two uncoloured strands and `i = 1` the two second alphabets agree: `M_1` is the ring
itself. -/
theorem relation_one_one_one :
    (Ideal.Quotient.mk (squareIdeal k 1 1 1)) (MvPolynomial.X (.leftSecond 0)) =
      (Ideal.Quotient.mk (squareIdeal k 1 1 1)) (MvPolynomial.X (.rightSecond 0)) := by
  have h0 := left_union_eq_right_union k 1 1 1 0
  simpa [squarePoly, monicOf] using h0

/-- For two uncoloured strands and `i = 0` the relation is no larger: the right root differs from
the left one, as `M_0` is not the ring itself. -/
theorem ne_one_one_zero :
    (Ideal.Quotient.mk (squareIdeal ℚ 1 1 0)) (MvPolynomial.X (.leftSecond 0)) ≠
      (Ideal.Quotient.mk (squareIdeal ℚ 1 1 0)) (MvPolynomial.X (.rightSecond 0)) := by
  obtain ⟨φ, hφ, -⟩ := existsUnique_algHom ℚ 1 1 0 (T := ℚ) (fun _ => 0) (fun _ => 0) (fun _ => 1)
    (fun _ => 1) (fun _ => 0) (mul_comm _ _)
  intro h
  have := congrArg φ h
  rw [hφ, hφ] at this
  simp at this

/-- For two uncoloured strands and `i = 1` the common root is free of the other one. -/
theorem ne_one_one_one :
    (Ideal.Quotient.mk (squareIdeal ℚ 1 1 1)) (MvPolynomial.X (.common 0)) ≠
      (Ideal.Quotient.mk (squareIdeal ℚ 1 1 1)) (MvPolynomial.X (.leftSecond 0)) := by
  obtain ⟨φ, hφ, -⟩ := existsUnique_algHom ℚ 1 1 1 (T := ℚ) (fun _ => 1) (fun _ => 0) (fun _ => 0)
    (fun _ => 0) (fun _ => 0) (by simp [monicOf])
  intro h
  have := congrArg φ h
  rw [hφ, hφ] at this
  simp at this

/-- The bimodule is not the zero ring, at every size: all alphabets at the origin give a point. -/
theorem nontrivial_squareRing (ha : i ≤ a) (hb : i ≤ b) : Nontrivial (SquareRing ℚ a b i) := by
  obtain ⟨φ, -, -⟩ := existsUnique_algHom ℚ a b i (T := ℚ) 0 0 0 0 0 (by
    simp only [monicOf, Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero, add_zero,
      ← pow_add]
    congr 1
    omega)
  exact φ.toRingHom.domain_nontrivial

/-- The coefficient of `T ^ r` of an alphabet of size `n` has degree `2 (n - r)`; for instance the
sum of the roots of each alphabet has degree two. -/
theorem degree_two :
    squareWeight 1 1 0 (.leftFirst 0) = 2 ∧ squareWeight 2 3 1 (.rightFirst 1) = 2 ∧
      squareWeight 2 3 1 (.leftSecond 0) = 6 ∧ squareWeight 2 3 1 (.rightSecond 0) = 4 ∧
        squareWeight 2 3 1 (.common 0) = 2 ∧ squareWeight 2 3 2 (.common 1) = 2 := by
  simp [squareWeight]

/-- Every generator is homogeneous of its degree, and one has degree zero. -/
theorem generators_homogeneous (g : SquareGen a b i) :
    Ideal.Quotient.mk _ (MvPolynomial.X g) ∈ squarePiece k a b i (squareWeight a b i g) ∧
      (1 : SquareRing k a b i) ∈ squarePiece k a b i 0 :=
  ⟨gen_mem_squarePiece k a b i g, SetLike.GradedOne.one_mem⟩

/-- A unit is not of degree two: the grading is that of the weights. -/
theorem one_not_mem_degree_two : (1 : SquareRing ℚ 1 1 0) ∉ squarePiece ℚ 1 1 0 2 := fun h => by
  have := nontrivial_squareRing 1 1 0 (Nat.zero_le 1) (Nat.zero_le 1)
  have hI := (isInternal_squarePiece ℚ 1 1 0 (Nat.zero_le 1) (Nat.zero_le 1)
    ).submodule_iSupIndep.pairwiseDisjoint (show (0 : ℤ) ≠ 2 by norm_num)
  exact one_ne_zero (Submodule.disjoint_def.mp hI 1
    (generators_homogeneous ℚ 1 1 0 (.leftFirst 0)).2 h)

/-- A bijective map that keeps the degrees takes each piece onto the piece. -/
theorem map_piece_eq {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    {P : ℤ → Submodule ℚ V} {Q : ℤ → Submodule ℚ W} (hP : DirectSum.IsInternal P)
    (hQ : DirectSum.IsInternal Q) (f : V →ₗ[ℚ] W) (hf : Function.Surjective f)
    (h : ∀ d, ∀ v ∈ P d, f v ∈ Q d) (d : ℤ) : (P d).map f = Q d := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.mpr fun v hv => h d v hv) fun w hw => ?_
  obtain ⟨v, rfl⟩ := hf w
  refine ⟨Internal.proj P hP d v, Internal.proj_mem P hP d v, ?_⟩
  have key : f (Internal.proj P hP d v) = Internal.proj Q hQ d (f v) := by
    refine Internal.induction_of_isInternal P hP
      (motive := fun v => f (Internal.proj P hP d v) = Internal.proj Q hQ d (f v)) (by simp)
      (fun e v hv => ?_) (fun v w hv hw => by simp only [map_add, hv, hw]) v
    by_cases hed : e = d
    · subst hed
      rw [Internal.proj_of_mem P hP hv, Internal.proj_of_mem Q hQ (h e v hv)]
    · rw [Internal.proj_of_mem_ne P hP (Ne.symm hed) hv,
        Internal.proj_of_mem_ne Q hQ (Ne.symm hed) (h e v hv), map_zero]
  rw [key, Internal.proj_of_mem Q hQ hw]

/-- The polynomials of degree `d` in two variables of degree two. -/
abbrev twoPiece (d : ℤ) : Submodule ℚ (MvPolynomial (Fin 2) ℚ) :=
  MvPolynomial.weightedHomogeneousSubmodule ℚ (fun _ => 2) d

/-- There are `m + 1` monomials of degree `2 m` in two variables of degree two. -/
theorem nonempty_twoPiece_equiv (m : ℤ) :
    Nonempty (twoPiece (2 * m) ≃ₗ[ℚ] (Fin (m + 1).toNat →₀ ℚ)) := by
  classical
  rw [twoPiece, MvPolynomial.weightedHomogeneousSubmodule_eq_finsupp_supported]
  have hw : ∀ d : Fin 2 →₀ ℕ, Finsupp.weight (fun _ => (2 : ℤ)) d = 2 * (d 0 + d 1) := fun d => by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp
    ring
  let e : {d : Fin 2 →₀ ℕ | Finsupp.weight (fun _ => (2 : ℤ)) d = 2 * m} ≃ Fin (m + 1).toNat :=
    { toFun := fun d => ⟨d.1 0, by
        have := d.2
        rw [Set.mem_ofPred_eq, hw] at this
        omega⟩
      invFun := fun j => ⟨Finsupp.single 0 (j : ℕ) + Finsupp.single 1 (m.toNat - j), by
        rw [Set.mem_ofPred_eq, hw]
        simp
        omega⟩
      left_inv := fun d => Subtype.ext (Finsupp.ext fun s => by
        have := d.2
        rw [Set.mem_ofPred_eq, hw] at this
        fin_cases s <;> simp
        omega)
      right_inv := fun j => Fin.ext (by simp) }
  exact ⟨(AddMonoidAlgebra.supportedEquivFinsupp (R := ℚ) (S := ℚ) _).trans
    (Finsupp.domLCongr e)⟩

/-- A generator of the bimodule of two uncoloured strands. -/
abbrev root (i : ℕ) (g : SquareGen 1 1 i) : SquareRing ℚ 1 1 i :=
  Ideal.Quotient.mk _ (MvPolynomial.X g)

/-- The polynomials in the two left roots of `M_0`. -/
def leftPoly : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] SquareRing ℚ 1 1 0 :=
  MvPolynomial.aeval ![root 0 (.leftFirst 0), root 0 (.leftSecond 0)]

/-- The sums `p + q c` for polynomials `p`, `q` in the two left roots and a right root `c`. -/
def withRightRoot : MvPolynomial (Fin 2) ℚ × MvPolynomial (Fin 2) ℚ →ₗ[ℚ] SquareRing ℚ 1 1 0 :=
  leftPoly.toLinearMap ∘ₗ LinearMap.fst ℚ _ _ +
    LinearMap.mulRight ℚ (root 0 (.rightFirst 0)) ∘ₗ leftPoly.toLinearMap ∘ₗ LinearMap.snd ℚ _ _

/-- The value of the map. -/
theorem withRightRoot_apply (p q : MvPolynomial (Fin 2) ℚ) :
    withRightRoot (p, q) = leftPoly p + leftPoly q * root 0 (.rightFirst 0) := rfl

/-- The right root is no polynomial in the two left ones, and the left roots are independent. -/
theorem withRightRoot_injective : Function.Injective withRightRoot := by
  let x : Fin 1 → MvPolynomial (Fin 2) ℚ := fun _ => MvPolynomial.X 0
  let y : Fin 1 → MvPolynomial (Fin 2) ℚ := fun _ => MvPolynomial.X 1
  obtain ⟨f, hf, -⟩ := existsUnique_algHom ℚ 1 1 0 Fin.elim0 x y x y rfl
  obtain ⟨g, hg, -⟩ := existsUnique_algHom ℚ 1 1 0 Fin.elim0 x y y x (mul_comm _ _)
  have hfp : f.comp leftPoly = AlgHom.id ℚ _ :=
    MvPolynomial.algHom_ext fun s => by fin_cases s <;> simp [leftPoly, hf, x, y]
  have hgp : g.comp leftPoly = AlgHom.id ℚ _ :=
    MvPolynomial.algHom_ext fun s => by fin_cases s <;> simp [leftPoly, hg, x, y]
  rw [injective_iff_map_eq_zero]
  rintro ⟨p, q⟩ h
  rw [withRightRoot_apply] at h
  have h1 : p + q * MvPolynomial.X 0 = 0 := by
    have := congrArg f h
    rw [map_add, map_mul, map_zero, hf] at this
    rwa [show f (leftPoly p) = p from AlgHom.congr_fun hfp p,
      show f (leftPoly q) = q from AlgHom.congr_fun hfp q] at this
  have h2 : p + q * MvPolynomial.X 1 = 0 := by
    have := congrArg g h
    rw [map_add, map_mul, map_zero, hg] at this
    rwa [show g (leftPoly p) = p from AlgHom.congr_fun hgp p,
      show g (leftPoly q) = q from AlgHom.congr_fun hgp q] at this
  have h3 : q * (MvPolynomial.X 0 - MvPolynomial.X 1) = 0 := by linear_combination h1 - h2
  have h4 : (MvPolynomial.X 0 - MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) ≠ 0 := fun h => by
    simpa using congrArg (MvPolynomial.eval ![1, 0]) h
  have hq : q = 0 := (mul_eq_zero.mp h3).resolve_right h4
  rw [hq, zero_mul, add_zero] at h1
  rw [h1, hq]
  rfl

/-- The right root satisfies a quadratic equation over the polynomials in the left ones. -/
theorem withRightRoot_surjective : Function.Surjective withRightRoot := by
  intro z
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
  have h := relation_one_one_zero ℚ
  simp only [map_add, map_mul] at h
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨(MvPolynomial.C a, 0), by simp [withRightRoot_apply, leftPoly]; rfl⟩
  | add f g hf hg =>
    obtain ⟨u, hu⟩ := hf
    obtain ⟨v, hv⟩ := hg
    exact ⟨u + v, by rw [map_add, map_add, hu, hv]⟩
  | mul_X f g hf =>
    obtain ⟨⟨p, q⟩, hu⟩ := hf
    rw [withRightRoot_apply] at hu
    rw [map_mul, ← hu]
    have h0 : leftPoly (MvPolynomial.X 0) = root 0 (.leftFirst 0) := by simp [leftPoly]
    have h1 : leftPoly (MvPolynomial.X 1) = root 0 (.leftSecond 0) := by simp [leftPoly]
    match g with
    | .common t => exact t.elim0
    | .leftFirst t =>
      obtain rfl : t = 0 := Fin.ext (by omega)
      refine ⟨(p * MvPolynomial.X 0, q * MvPolynomial.X 0), ?_⟩
      rw [withRightRoot_apply, map_mul, map_mul, h0]
      ring
    | .leftSecond t =>
      obtain rfl : t = 0 := Fin.ext (by omega)
      refine ⟨(p * MvPolynomial.X 1, q * MvPolynomial.X 1), ?_⟩
      rw [withRightRoot_apply, map_mul, map_mul, h1]
      ring
    | .rightFirst t =>
      obtain rfl : t = 0 := Fin.ext (by omega)
      refine ⟨(-(q * MvPolynomial.X 0 * MvPolynomial.X 1),
        p + q * (MvPolynomial.X 0 + MvPolynomial.X 1)), ?_⟩
      rw [withRightRoot_apply]
      simp only [map_neg, map_mul, map_add, h0, h1]
      linear_combination leftPoly q * root 0 (.rightFirst 0) * h.1 - leftPoly q * h.2
    | .rightSecond t =>
      obtain rfl : t = 0 := Fin.ext (by omega)
      refine ⟨(p * (MvPolynomial.X 0 + MvPolynomial.X 1) + q * MvPolynomial.X 0 * MvPolynomial.X 1,
        -p), ?_⟩
      rw [withRightRoot_apply]
      simp only [map_neg, map_mul, map_add, h0, h1]
      linear_combination leftPoly p * h.1 + leftPoly q * h.2

/-- The part of degree `d` of `M_0` consists of the `p + q c` with `p` of degree `d` and `q` of
degree `d - 2`. -/
theorem map_withRightRoot (d : ℤ) :
    ((twoPiece d).prod (twoPiece (d - 2))).map withRightRoot = squarePiece ℚ 1 1 0 d := by
  have hW := (MvPolynomial.weightedDecomposition ℚ (fun _ : Fin 2 => (2 : ℤ))).isInternal
  refine map_piece_eq (P := fun d => (twoPiece d).prod (twoPiece (d - 2)))
    (Internal.isInternal_prod _ _ hW
      (Internal.isInternal_comp_equiv _ hW (Equiv.subRight (2 : ℤ))))
    (isInternal_squarePiece ℚ 1 1 0 (Nat.zero_le 1) (Nat.zero_le 1)) _ withRightRoot_surjective
    (fun d v hv => ?_) d
  have hg : ∀ s : Fin 2, ![root 0 (.leftFirst 0), root 0 (.leftSecond 0)] s ∈
      squarePiece ℚ 1 1 0 2 := fun s => by
    fin_cases s
    · exact gen_mem_squarePiece ℚ 1 1 0 (.leftFirst 0)
    · exact gen_mem_squarePiece ℚ 1 1 0 (.leftSecond 0)
  obtain ⟨p, q⟩ := v
  refine add_mem (aeval_mem hg hv.1) ?_
  exact mem_of_eq (SetLike.GradedMul.mul_mem (aeval_mem hg hv.2)
    (gen_mem_squarePiece ℚ 1 1 0 (.rightFirst 0))) (sub_add_cancel d 2)

/-- Value. For two uncoloured strands the part of `M_0` of degree `2 n` has dimension `2 n + 1`:
`M_0` is free of rank two over the polynomials in two variables, with generators in degrees zero
and two. -/
theorem finrank_squarePiece_zero (n : ℕ) :
    Module.finrank ℚ (squarePiece ℚ 1 1 0 (2 * n)) = 2 * n + 1 := by
  let e : ↥((twoPiece (2 * n)).prod (twoPiece (2 * n - 2))) ≃ₗ[ℚ]
      twoPiece (2 * n) × twoPiece (2 * ((n : ℤ) - 1)) :=
    { toFun := fun x => (⟨x.1.1, x.2.1⟩, ⟨x.1.2, mem_of_eq x.2.2 (by ring)⟩)
      invFun := fun y => ⟨(y.1.1, y.2.1), y.1.2, mem_of_eq y.2.2 (by ring)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  obtain ⟨e₁⟩ := nonempty_twoPiece_equiv n
  obtain ⟨e₂⟩ := nonempty_twoPiece_equiv (n - 1)
  rw [← map_withRightRoot,
    ← (Submodule.equivMapOfInjective withRightRoot withRightRoot_injective _).finrank_eq,
    (e.trans (e₁.prodCongr e₂)).finrank_eq, Module.finrank_prod, Module.finrank_finsupp_self,
    Module.finrank_finsupp_self, Fintype.card_fin, Fintype.card_fin]
  omega

/-- For `i = b` the bimodule is the ring `R^{b, a-b, b}` of the left alphabets: the polynomial
ring in the coefficients of the three left polynomials. -/
theorem left_bijective (k : Type) [CommRing k] {a b : ℕ} (hb : b ≤ a) : Function.Bijective
    (MvPolynomial.aeval (R := k) fun x : Fin b ⊕ Fin (a - b) ⊕ Fin b =>
      (Ideal.Quotient.mk (squareIdeal k a b b) (MvPolynomial.X
        (Sum.elim .common (Sum.elim .leftFirst .leftSecond) x)))) := by
  let x : Fin b ⊕ Fin (a - b) ⊕ Fin b → MvPolynomial (Fin b ⊕ Fin (a - b) ⊕ Fin b) k :=
    MvPolynomial.X
  let A : Fin (a - b) → MvPolynomial (Fin b ⊕ Fin (a - b) ⊕ Fin b) k := fun t => x (.inr (.inl t))
  let B : Fin b → MvPolynomial (Fin b ⊕ Fin (a - b) ⊕ Fin b) k := fun t => x (.inr (.inr t))
  have hC : ∀ {T : Type} [CommRing T] {n : ℕ} (c : Fin n → T), n = 0 → monicOf c = 1 :=
    fun c hn => by
      subst hn
      simp [monicOf]
  have hD := monicOf_coeff (Nat.sub_add_cancel hb ▸ (hasTop_monicOf A).mul (hasTop_monicOf B))
  obtain ⟨ψ, hψ, -⟩ := existsUnique_algHom k a b b (fun t => x (.inl t)) A B
    (fun t => absurd t.2 (by omega)) (fun t : Fin a => (monicOf A * monicOf B).coeff t)
    (by rw [hC _ (Nat.sub_self b), one_mul, hD])
  let f := MvPolynomial.aeval (R := k) fun x : Fin b ⊕ Fin (a - b) ⊕ Fin b =>
      (Ideal.Quotient.mk (squareIdeal k a b b) (MvPolynomial.X
        (Sum.elim .common (Sum.elim .leftFirst .leftSecond) x)))
  have h1 : ψ.comp f = AlgHom.id k _ := MvPolynomial.algHom_ext fun y => by
    rcases y with t | t | t <;> simp [f, hψ, x, A, B]
  have h2 : f.comp ψ = AlgHom.id k _ := Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext
    fun g => by
      rcases g with t | t | t | t | t
      · simp [f, hψ, x]
      · simp [f, hψ, x, A]
      · simp [f, hψ, x, B]
      · exact absurd t.2 (by omega)
      · have hr := squarePoly_relation k a b b
        rw [squarePoly, squarePoly, squarePoly, squarePoly, hC _ (Nat.sub_self b), one_mul] at hr
        have hm : (monicOf A * monicOf B).map f.toRingHom =
            monicOf fun t => Ideal.Quotient.mk _ (MvPolynomial.X (SquareGen.rightSecond t)) := by
          rw [Polynomial.map_mul, map_monicOf, map_monicOf, ← hr]
          congr 2 <;> funext t <;> simp [f, x, A, B]
        have := congrArg (fun F => F.coeff (t : ℕ)) hm
        rw [coeff_map, coeff_monicOf_fin] at this
        rw [AlgHom.comp_apply, AlgHom.comp_apply]
        refine (congrArg f (hψ _)).trans ?_
        exact this)
  exact ⟨fun p q h => by
    rw [← show ψ (f p) = p from AlgHom.congr_fun h1 p,
      ← show ψ (f q) = q from AlgHom.congr_fun h1 q]
    exact congrArg ψ h, fun z => ⟨ψ z, AlgHom.congr_fun h2 z⟩⟩

/-- Value. For two uncoloured strands `M_1` is the ring of polynomials in two variables, so its
part of degree `2 n` has dimension `n + 1`. -/
theorem finrank_squarePiece_one (n : ℕ) :
    Module.finrank ℚ (squarePiece ℚ 1 1 1 (2 * n)) = n + 1 := by
  let v : Fin 2 → Fin 1 ⊕ Fin (1 - 1) ⊕ Fin 1 := ![.inl 0, .inr (.inr 0)]
  have hv : Function.Bijective v := by decide
  let g : Fin 2 → SquareRing ℚ 1 1 1 := ![root 1 (.common 0), root 1 (.leftSecond 0)]
  have hg : ∀ s, g s ∈ squarePiece ℚ 1 1 1 2 := fun s => by
    fin_cases s
    · exact gen_mem_squarePiece ℚ 1 1 1 (.common 0)
    · exact gen_mem_squarePiece ℚ 1 1 1 (.leftSecond 0)
  have hb : Function.Bijective (MvPolynomial.aeval (R := ℚ) g) := by
    have h := (left_bijective ℚ (le_refl 1)).comp
      (MvPolynomial.renameEquiv ℚ (Equiv.ofBijective v hv)).bijective
    convert h using 1
    funext p
    exact AlgHom.congr_fun (MvPolynomial.algHom_ext (f := MvPolynomial.aeval (R := ℚ) g)
      (g := AlgHom.comp (MvPolynomial.aeval _) (MvPolynomial.rename v)) fun s => by
        fin_cases s <;> simp [g, v]) p
  obtain ⟨e⟩ := nonempty_twoPiece_equiv n
  rw [← map_piece_eq (MvPolynomial.weightedDecomposition ℚ (fun _ : Fin 2 => (2 : ℤ))).isInternal
      (isInternal_squarePiece ℚ 1 1 1 le_rfl le_rfl) (MvPolynomial.aeval (R := ℚ) g).toLinearMap
      hb.2 (fun d p hp => aeval_mem hg hp) (2 * n),
    ← (Submodule.equivMapOfInjective _ hb.1 _).finrank_eq, e.finrank_eq,
    Module.finrank_finsupp_self, Fintype.card_fin]
  omega

end Soergel.SquareBimoduleSanity

end
