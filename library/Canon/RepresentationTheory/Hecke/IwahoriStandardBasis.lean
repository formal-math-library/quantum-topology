import Canon.RepresentationTheory.Hecke.IwahoriStandardBasis.Operators

noncomputable section

namespace CoxeterSystem

open LaurentPolynomial

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
variable {R : Type*} [CommRing R] (p : M.HeckeParameters R)

open Classical in
/-- Right multiplication by `T_t` on `R[W] = W →₀ R` for any parameters `p`: `δ_w ↦ δ_{wt}` if
`ℓ(wt) > ℓ(w)`, `δ_w ↦ a_t δ_w + b_t δ_{wt}` if `ℓ(wt) < ℓ(w)`; the mirror of
`iwahoriHeckeOperator`. Not Miličić's `heckeRightOperator` (coefficients `q^{±1}` on `δ_w`,
another notion).
This is Lusztig's `Q_s`, which is defined in the proof of his Proposition 3.3. Here `R` is an
arbitrary ring and `p` arbitrary parameters; Lusztig's setting is the case `R = ℤ[v, v⁻¹]`,
`a_s = v_s − v_s⁻¹`, `b_s = 1`, with the weight function `L` unrestricted.

See more: Lusztig, *Hecke algebras with unequal parameters*, proof of Proposition 3.3, p. 23.
Catalogue: rt-con-right-operator-q-s-on-free-module-e. -/
def rightOperator (i : B) : Module.End R (W →₀ R) :=
  Finsupp.linearCombination R fun w ↦
    if cs.IsRightDescent w i then
      p.a i • Finsupp.single w 1 + p.b i • Finsupp.single (w * cs.simple i) 1
    else Finsupp.single (w * cs.simple i) 1

/-- Right multiplication by `T_ω = T_{s_1} ⋯ T_{s_k}`: the right operators composed in REVERSED
word order, `R_{s_k} ∘ ⋯ ∘ R_{s_1}`.
This definition is ours; compare Lusztig, p. 23, proof of 3.3, where the operators attached to
the letters of a word are composed in the same way. -/
def rightWordOperator (ω : List B) : Module.End R (W →₀ R) :=
  (ω.map (cs.rightOperator p)).reverse.prod

/-- Evaluation at `δ_1`, `h ↦ h δ_1`, as an `R`-linear map `H → R[W]`: the coordinates of the
standard basis.
Ours; compare Lusztig p. 23, proof of 3.3: ⸤π ↦ π(e1)⸥. -/
def evalOne : cs.iwahoriHeckeAlgebra p →ₗ[R] (W →₀ R) where
  toFun h := (h : Module.End R (W →₀ R)) (Finsupp.single 1 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `f ↦ Σ_w f(w) T_w`, `T_w` the standing `iwahoriHeckeStandard`: the inverse of `evalOne`.
Ours; compare Lusztig p. 23, proof of 3.3. -/
def standardSum : (W →₀ R) →ₗ[R] cs.iwahoriHeckeAlgebra p :=
  Finsupp.linearCombination R (cs.iwahoriHeckeStandard p)

/-- `δ_w T_t = δ_{wt}` when `ℓ(wt) = ℓ(w) + 1`. -/
theorem rightOperator_single_of_length {w : W} {i : B}
    (h : cs.length (w * cs.simple i) = cs.length w + 1) :
    cs.rightOperator p i (Finsupp.single w 1) = Finsupp.single (w * cs.simple i) 1 := by
  have hd : ¬ cs.IsRightDescent w i := by
    rw [IsRightDescent, h]
    exact Nat.not_lt.mpr (Nat.le_succ _)
  rw [rightOperator, Finsupp.linearCombination_single, one_smul, if_neg hd]

/-- `δ_w T_t = a_t δ_w + b_t δ_{wt}` when `ℓ(wt) + 1 = ℓ(w)`. -/
theorem rightOperator_single_of_length_add {w : W} {i : B}
    (h : cs.length (w * cs.simple i) + 1 = cs.length w) :
    cs.rightOperator p i (Finsupp.single w 1) =
      p.a i • Finsupp.single w 1 + p.b i • Finsupp.single (w * cs.simple i) 1 := by
  have hd : cs.IsRightDescent w i := by
    rw [IsRightDescent, ← h]
    exact Nat.lt_succ_self _
  rw [rightOperator, Finsupp.linearCombination_single, one_smul, if_pos hd]

/-- `T_s (δ_w T_t) = (T_s δ_w) T_t` on each basis vector `δ_w`. -/
theorem iwahoriHeckeOperator_rightOperator_single (i j : B) (w : W) :
    cs.iwahoriHeckeOperator p i (cs.rightOperator p j (Finsupp.single w 1)) =
      cs.rightOperator p j (cs.iwahoriHeckeOperator p i (Finsupp.single w 1)) := by
  have hsw := cs.length_simple_mul (w * cs.simple j) i
  have hws := cs.length_mul_simple (cs.simple i * w) j
  rw [← mul_assoc] at hsw
  rcases cs.length_simple_mul w i with hL | hL <;> rcases cs.length_mul_simple w j with hR | hR
  ·
    rw [cs.rightOperator_single_of_length p hR, cs.iwahoriHeckeOperator_single_of_length p hL]
    rcases hsw with h | h
    · rw [cs.iwahoriHeckeOperator_single_of_length p (by rw [← mul_assoc]; omega),
        cs.rightOperator_single_of_length p (by omega), mul_assoc]
    · have e := cs.simple_mul_eq_mul_simple_of_length hL hR (by omega)
      have hp := cs.params_eq_of_simple_mul_eq p e
      rw [cs.iwahoriHeckeOperator_single_of_length_add p (by rw [← mul_assoc]; omega),
        cs.rightOperator_single_of_length_add p (by omega), hp.1, hp.2, ← mul_assoc, e]
  ·
    rw [cs.rightOperator_single_of_length_add p hR, cs.iwahoriHeckeOperator_single_of_length p hL,
      map_add, map_smul, map_smul, cs.iwahoriHeckeOperator_single_of_length p hL,
      cs.iwahoriHeckeOperator_single_of_length p (by rw [← mul_assoc]; omega),
      cs.rightOperator_single_of_length_add p (by omega), ← mul_assoc]
  ·
    rw [cs.rightOperator_single_of_length p hR, cs.iwahoriHeckeOperator_single_of_length_add p hL,
      map_add, map_smul, map_smul, cs.rightOperator_single_of_length p hR,
      cs.iwahoriHeckeOperator_single_of_length_add p (by rw [← mul_assoc]; omega),
      cs.rightOperator_single_of_length p (by omega), ← mul_assoc]
  ·
    rw [cs.rightOperator_single_of_length_add p hR,
      cs.iwahoriHeckeOperator_single_of_length_add p hL, map_add, map_add, map_smul, map_smul,
      map_smul, map_smul, cs.iwahoriHeckeOperator_single_of_length_add p hL,
      cs.rightOperator_single_of_length_add p hR]
    rcases hsw with h | h
    · have e := cs.simple_mul_eq_mul_simple_of_length_sub hL hR (by omega)
      have hp := cs.params_eq_of_simple_mul_eq p e
      rw [cs.iwahoriHeckeOperator_single_of_length p (by rw [← mul_assoc]; omega),
        cs.rightOperator_single_of_length p (by omega), hp.1, hp.2, ← mul_assoc, e]
    · rw [cs.iwahoriHeckeOperator_single_of_length_add p (by rw [← mul_assoc]; omega),
        cs.rightOperator_single_of_length_add p (by omega), ← mul_assoc]
      module

/-- The left regular operators `T_s` and the right operators `T_t` of `R[W]` commute, for any
parameters `p`.
Original citation: Humphreys, Reflection groups and Coxeter groups.
See more: Schmidt, Generic pro-p Hecke algebras, arXiv:1801.00353, proof of Theorem 1.3.1. -/
theorem iwahoriHeckeOperator_commute_rightOperator (i j : B) :
    Commute (cs.iwahoriHeckeOperator p i) (cs.rightOperator p j) := by
  refine Finsupp.lhom_ext' fun w ↦ LinearMap.ext_ring ?_
  exact cs.iwahoriHeckeOperator_rightOperator_single p i j w

/-- Every `h ∈ H` commutes with every right operator `R_t` (`adjoin` induction over T3).
Original citation: Humphreys, Reflection groups and Coxeter groups.
See more: Schmidt, Generic pro-p Hecke algebras, arXiv:1801.00353, proof of Theorem 1.3.1. -/
theorem commute_rightOperator (h : cs.iwahoriHeckeAlgebra p) (j : B) :
    Commute (h : Module.End R (W →₀ R)) (cs.rightOperator p j) := by
  obtain ⟨x, hx⟩ := h
  change Commute x _
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact cs.iwahoriHeckeOperator_commute_rightOperator p i j
  | algebraMap r => exact Algebra.commute_algebraMap_left r _
  | add x y _ _ hx hy => exact hx.add_left hy
  | mul x y _ _ hx hy => exact hx.mul_left hy

/-- `δ_1 T_{s_1} ⋯ T_{s_k} = δ_{π ω}` for `ω` reduced, the right operators applied in REVERSED
word order `R_{s_k} ∘ ⋯ ∘ R_{s_1}`.
Original citation: Humphreys, Reflection groups and Coxeter groups.
See more: Schmidt, Generic pro-p Hecke algebras, arXiv:1801.00353, proof of Theorem 1.3.1. -/
theorem rightWord_apply_single_one (ω : List B) (hω : cs.IsReduced ω) :
    (ω.map (cs.rightOperator p)).reverse.prod (Finsupp.single 1 1) =
      Finsupp.single (cs.wordProd ω) 1 := by
  induction ω using List.reverseRecOn with
  | nil =>
    rw [List.map_nil, List.reverse_nil, List.prod_nil, Module.End.one_apply, wordProd_nil]
  | append_singleton ω i ih =>
    have hω' : cs.IsReduced ω := by
      have h := hω.take ω.length
      rwa [List.take_left] at h
    have hlen : cs.length (cs.wordProd ω * cs.simple i) = cs.length (cs.wordProd ω) + 1 := by
      have h := hω.eq
      rw [wordProd_append, wordProd_singleton, List.length_append, List.length_singleton] at h
      rw [h, hω'.eq]
    rw [List.map_append, List.reverse_append, List.map_cons, List.map_nil, List.reverse_singleton,
      List.singleton_append, List.prod_cons, Module.End.mul_apply, ih hω',
      cs.rightOperator_single_of_length p hlen, wordProd_append, wordProd_singleton]

/-- `h δ_{π ω} = R_{s_k} ⋯ R_{s_1} (h δ_1)` for `h ∈ H` and `ω` reduced: `h` commutes with the
right operators. -/
theorem apply_single_wordProd (h : cs.iwahoriHeckeAlgebra p) {ω : List B}
    (hω : cs.IsReduced ω) : (h : Module.End R (W →₀ R)) (Finsupp.single (cs.wordProd ω) 1) =
      (ω.map (cs.rightOperator p)).reverse.prod (cs.evalOne p h) := by
  have hc : Commute (h : Module.End R (W →₀ R)) (ω.map (cs.rightOperator p)).reverse.prod :=
    Commute.list_prod_right _ _ fun y hy ↦ by
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hy)
      exact cs.commute_rightOperator p h j
  rw [← cs.rightWord_apply_single_one p ω hω, ← Module.End.mul_apply, hc.eq,
    Module.End.mul_apply]
  rfl

/-- `h ↦ h δ_1` is injective on `H`: `h δ_1` determines every `h δ_w`.
Original citation: Humphreys, Reflection groups and Coxeter groups.
See more: Schmidt, Generic pro-p Hecke algebras, arXiv:1801.00353, proof of Theorem 1.3.1. -/
theorem evalOne_injective : Function.Injective (cs.evalOne p) := by
  intro x y hxy
  apply Subtype.ext
  refine Finsupp.lhom_ext' fun w ↦ LinearMap.ext_ring ?_
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Finsupp.lsingle_apply,
    cs.apply_single_wordProd p x hω, cs.apply_single_wordProd p y hω, hxy]

/-- `δ_1 T_ω = δ_{π ω}` for `ω` reduced, through `rightWordOperator`. -/
theorem rightWordOperator_apply_single_one (ω : List B) (hω : cs.IsReduced ω) :
    cs.rightWordOperator p ω (Finsupp.single 1 1) = Finsupp.single (cs.wordProd ω) 1 :=
  cs.rightWord_apply_single_one p ω hω

/-- `T_w δ_1 = δ_w`, through `evalOne`. -/
theorem evalOne_iwahoriHeckeStandard (w : W) :
    cs.evalOne p (cs.iwahoriHeckeStandard p w) = Finsupp.single w 1 :=
  cs.iwahoriHeckeStandard_apply_single_one p w

/-- `(Σ_w f(w) T_w) δ_1 = f`: `evalOne ∘ standardSum = id`.
Original citation: Humphreys, Reflection groups and Coxeter groups.
See more: Schmidt, Generic pro-p Hecke algebras, arXiv:1801.00353, proof of Theorem 1.3.1. -/
theorem evalOne_standardSum (f : W →₀ R) : cs.evalOne p (cs.standardSum p f) = f := by
  have hid : cs.evalOne p ∘ₗ cs.standardSum p = LinearMap.id := by
    refine Finsupp.lhom_ext' fun w ↦ LinearMap.ext_ring ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.id_apply,
      Finsupp.lsingle_apply, standardSum, Finsupp.linearCombination_single, one_smul,
      evalOne_iwahoriHeckeStandard]
  exact LinearMap.congr_fun hid f

/-- `Σ_w (h δ_1)(w) T_w = h`: `standardSum ∘ evalOne = id`, by injectivity of `evalOne`.
Original citation: Humphreys, Reflection groups and Coxeter groups.
See more: Schmidt, Generic pro-p Hecke algebras, arXiv:1801.00353, proof of Theorem 1.3.1. -/
theorem standardSum_evalOne (h : cs.iwahoriHeckeAlgebra p) :
    cs.standardSum p (cs.evalOne p h) = h :=
  cs.evalOne_injective p (cs.evalOne_standardSum p (cs.evalOne p h))

/-- `h ↦ h δ_1` is a bijection `H → R[W]`.
Original citation: Humphreys, Reflection groups and Coxeter groups.
See more: Schmidt, Generic pro-p Hecke algebras, arXiv:1801.00353, proof of Theorem 1.3.1. -/
theorem evalOne_bijective : Function.Bijective (cs.evalOne p) :=
  ⟨Function.LeftInverse.injective (cs.standardSum_evalOne p),
    Function.RightInverse.surjective (cs.evalOne_standardSum p)⟩

/-- `T_ω = T_{π ω}` for every reduced `ω`: both send `δ_1` to `δ_{π ω}`.
Compare Lusztig, *Hecke algebras with unequal parameters*, §3.2, p. 22, which speaks of the
presented algebra; here the operator algebra. -/
theorem iwahoriHeckeWord_eq_standard (ω : List B) (hω : cs.IsReduced ω) :
    cs.iwahoriHeckeWord p ω = cs.iwahoriHeckeStandard p (cs.wordProd ω) := by
  apply cs.evalOne_injective p
  rw [evalOne_iwahoriHeckeStandard]
  exact cs.word_apply_single_one p ω hω

/-- `T_{s_i}` is the generator `iwahoriHeckeGenerator p i`. -/
theorem iwahoriHeckeStandard_simple (i : B) :
    cs.iwahoriHeckeStandard p (cs.simple i) = cs.iwahoriHeckeGenerator p i :=
  iwahoriHeckeStandard_simple_of_wordIndep (cs.iwahoriHeckeWord_eq_standard p) i

/-- Vectors are `T_w` by `standardBasis_apply`.
Lusztig: `a_s = v_s − v_s⁻¹`, `b_s = 1`; Libedinsky: `a = v⁻¹ − v`, `b = 1`.
The standard basis `{T_w}` of `H`, built directly: `Basis.ofRepr` with coordinates `evalOne`
and inverse `standardSum`, both written out (no `LinearEquiv.ofBijective`).

See more: Lusztig, *Hecke algebras with unequal parameters*, Proposition 3.3, p. 23 (his
`a_s = v_s − v_s⁻¹`, `b_s = 1`; `H` here is his operator algebra).
Catalogue: rt-lem-standard-basis-theorem-iwahori-hecke-algebra. -/
def standardBasis : Module.Basis W R (cs.iwahoriHeckeAlgebra p) :=
  .ofRepr
    { cs.evalOne p with
      invFun := cs.standardSum p
      left_inv := cs.standardSum_evalOne p
      right_inv := cs.evalOne_standardSum p }

/-- The coordinates of the standard basis are `h ↦ h δ_1`. -/
theorem standardBasis_repr (x : cs.iwahoriHeckeAlgebra p) :
    (cs.standardBasis p).repr x = cs.evalOne p x :=
  rfl

/-- The standard basis vector at `w` is `T_w`. -/
theorem standardBasis_apply (w : W) : cs.standardBasis p w = cs.iwahoriHeckeStandard p w := by
  show cs.standardSum p (Finsupp.single w 1) = _
  rw [standardSum, Finsupp.linearCombination_single, one_smul]

/-- The first standard relation, any `p`: `T_w T_{w'} = T_{ww'}` if `ℓ(ww') = ℓ(w) + ℓ(w')`.
See more: Schmidt, Generic pro-p Hecke algebras, arXiv:1801.00353, Theorem 1.3.1; Riche, Lectures on
modular representation theory of reductive algebraic groups, Definition 4.1. -/
theorem iwahoriHeckeStandard_mul_of_length (w w' : W)
    (hl : cs.length (w * w') = cs.length w + cs.length w') :
    cs.iwahoriHeckeStandard p w * cs.iwahoriHeckeStandard p w' =
      cs.iwahoriHeckeStandard p (w * w') :=
  iwahoriHeckeStandard_mul_of_length_of_wordIndep (cs.iwahoriHeckeWord_eq_standard p) w w' hl

/-- The second standard relation, any `p`: `T_s T_w = a_s T_w + b_s T_{sw}` if `ℓ(sw) < ℓ(w)`.
See more: Schmidt, Generic pro-p Hecke algebras, arXiv:1801.00353, Theorem 1.3.1; Riche, Lectures on
modular representation theory of reductive algebraic groups, Definition 4.1. -/
theorem iwahoriHeckeStandard_simple_mul_of_isLeftDescent (i : B) (w : W)
    (hd : cs.IsLeftDescent w i) :
    cs.iwahoriHeckeStandard p (cs.simple i) * cs.iwahoriHeckeStandard p w =
      p.a i • cs.iwahoriHeckeStandard p w + p.b i • cs.iwahoriHeckeStandard p (cs.simple i * w) :=
  iwahoriHeckeStandard_simple_mul_of_wordIndep (cs.iwahoriHeckeWord_eq_standard p) i w hd

/-- The first printed relation at the printed data (`generic`: `ℤ[q^{±1/2}]`, `q = T 2`).
See more: de Cataldo–Migliorini, *The decomposition theorem*, p. 67. -/
theorem genericIwahoriHeckeStandard_mul_of_length (w w' : W)
    (hl : cs.length (w * w') = cs.length w + cs.length w') :
    cs.iwahoriHeckeStandard (.generic M) w * cs.iwahoriHeckeStandard (.generic M) w' =
      cs.iwahoriHeckeStandard (.generic M) (w * w') :=
  cs.iwahoriHeckeStandard_mul_of_length _ w w' hl

/-- The second printed relation at the printed data, to the letter:
`T_s T_w = (q − 1) T_w + q T_{sw}` if `ℓ(sw) < ℓ(w)`, `q = T 2`.
See more: de Cataldo–Migliorini, *The decomposition theorem*, p. 67. -/
theorem genericIwahoriHeckeGenerator_mul_of_isLeftDescent (i : B) (w : W)
    (hd : cs.IsLeftDescent w i) :
    cs.genericIwahoriHeckeGenerator i * cs.iwahoriHeckeStandard (.generic M) w =
      (T 2 - 1 : ℤ[T;T⁻¹]) • cs.iwahoriHeckeStandard (.generic M) w +
        (T 2 : ℤ[T;T⁻¹]) • cs.iwahoriHeckeStandard (.generic M) (cs.simple i * w) := by
  have h := cs.iwahoriHeckeStandard_simple_mul_of_isLeftDescent (.generic M) i w hd
  rw [iwahoriHeckeStandard_simple] at h
  exact h

/-- The quadratic relation at the printed data: `T_s T_s = (q − 1) T_s + q · 1`, `q = T 2`.
See more: de Cataldo–Migliorini, *The decomposition theorem*, p. 67. -/
theorem genericIwahoriHeckeGenerator_mul_self (i : B) :
    cs.genericIwahoriHeckeGenerator i * cs.genericIwahoriHeckeGenerator i =
      (T 2 - 1 : ℤ[T;T⁻¹]) • cs.genericIwahoriHeckeGenerator i + (T 2 : ℤ[T;T⁻¹]) • 1 :=
  IwahoriStandardBasis.iwahoriHeckeGenerator_mul_self cs _ i

end CoxeterSystem

