/-
Tests for the representations of the integral form of the idempotented quantum group and for
integrable representations.
-/
import Canon.QuantumGroup.IdempotentedRep
import Canon.QuantumGroup.IdempotentedCategory
import Canon.Lemmas.QuantumGroup.IdempotentedWeightFunctor

/-!
# Tests for `QuantumGroup.AUdot.Representation` and `IsIntegrable`

* Representations: the idempotents act as the identity and products as composites
  (`map_one_apply`, `map_comp_apply`), so that zero maps on modules that are not zero are no
  representation (`subsingleton_of_map_one_eq_zero`); products of divided powers act by
  composition (`map_divWord_nil`, `map_divWord_append`) and the commutator relation
  `E_i F_i - F_i E_i = [⟨h_i, lam⟩]` holds on the module of `lam` (`map_commutator`), also in
  the form `E_i (F_i x) - F_i (E_i x) = [⟨h_i, lam⟩] x` of a module over the quantum group
  (`map_E_map_F_sub_map_F_map_E`).
* The direct sum of the modules of a representation is a unital module over the ring `AU̇`, the
  direct sum of the modules `1_mu (AU̇) 1_lam` (`totalAction`): products act as composites
  (`totalAction_mul`), the idempotent `1_lam` acts as the projection onto the summand of `lam`
  (`totalAction_idem`), every element is the sum of its images under finitely many idempotents
  (`exists_sum_totalAction_idem`), and the divided powers act through the ring
  (`dividedPower_of_eq_totalAction`).
* The divided powers `E_i^(n)`, `F_i^(n)` on the direct sum of the modules send the summand of
  `lam` to that of `lam ± n α_i` through the action of `E_i^(n) 1_lam`, `F_i^(n) 1_lam`
  (`dividedPower_lof`, `dividedPower_apply`), kill an element exactly when they kill all its
  components (`dividedPower_eq_zero_iff`), and are the identity for `n = 0`
  (`dividedPower_zero`).
* Integrability read on the modules of the weights: `V` is integrable exactly when for every
  weight `lam`, every `x` in the module of `lam` and every `i` the elements `E_i^(n) 1_lam` and
  `F_i^(n) 1_lam` kill `x` for all large `n` (`isIntegrable_iff_forall_weight`).
* Properties: a representation whose modules vanish far out on every root string is integrable
  (`isIntegrable_of_eventually_subsingleton`); outside root data every representation is zero
  and integrable, the stated default (`subsingleton_space_of_not_rootDatum`,
  `isIntegrable_of_not_rootDatum`).
* The regular representation `AU̇ 1_lam₀`, the functor represented by a weight (`regular`): in
  rank one it is not integrable, as `E^(n) 1_lam₀ ≠ 0` for all `n` (`not_isIntegrable_regular`).
* Rank one, weights `ℤ`, simple root `2`: the representation on a truncated ladder module
  (`ladder`), with the values of the divided powers on its basis vectors (`ladder_map_E_vector`,
  `ladder_map_F_vector`).
  - The simple module of highest weight `N` (`simple`) is integrable (`isIntegrable_simple`), and
    in the two-dimensional one `E` does not kill the lowest vector (`simple_one_E_vector_ne_zero`),
    so the bound `n₀` cannot be taken to be `1`.
  - The Verma module of highest weight `Λ` (`verma`): every vector is killed by `E^(n)` for
    large `n` (`verma_E_eventually_zero`), but no `F^(n)` kills the highest weight vector, and the
    module is not integrable (`not_isIntegrable_verma`).
  - The lowest weight Verma module (`lowestVerma`): every vector is killed by `F^(n)` for large
    `n` (`lowestVerma_F_eventually_zero`), no `E^(n)` kills the lowest weight vector, and the
    module is not integrable (`not_isIntegrable_lowestVerma`).
-/

namespace QuantumGroup

namespace AUdot

namespace Representation

section General

variable {I : Type*} {C : CartanDatum I} {X : Type*} [AddCommGroup X] {α : I → X}
  {h : I → X →+ ℤ} (V : Representation C α h)

/-- The idempotent `1_lam` acts as the identity on the module of `lam`. -/
theorem map_one_apply (lam : X) (x : V.space lam) : V.map lam lam (one C α h lam) x = x := by
  rw [V.map_one]
  rfl

/-- A product acts as the composite: `(x y) v = x (y v)`. -/
theorem map_comp_apply (lam mu nu : X) (x : Hom C α h mu nu) (y : Hom C α h lam mu)
    (v : V.space lam) :
    V.map lam nu (comp C α h lam mu nu x y) v = V.map mu nu x (V.map lam mu y v) := by
  rw [V.map_comp]
  rfl

/-- A module on which the idempotent `1_lam` acts by zero is zero: the zero maps on modules
that are not zero are not a representation. -/
theorem subsingleton_of_map_one_eq_zero (lam : X) (h0 : V.map lam lam (one C α h lam) = 0) :
    Subsingleton (V.space lam) := by
  refine ⟨fun x y => ?_⟩
  have hx := V.map_one_apply lam x
  have hy := V.map_one_apply lam y
  rw [h0, LinearMap.zero_apply] at hx hy
  rw [← hx, ← hy]

/-- The empty product of divided powers acts as the identity. -/
theorem map_divWord_nil (lam : X) (hw : lam + Udot.wtDiv α ([] : List (ℤˣ × I × ℕ)) = lam)
    (x : V.space lam) : V.map lam lam (divWord C α h [] lam lam hw) x = x := by
  have h1 : divWord C α h [] lam lam hw = one C α h lam :=
    AUdotOver.divWord_nil C α h (RatFunc ℚ) Udot.indeterminate lam hw
  rw [h1, V.map_one_apply]

/-- Products of divided powers act by composition: the product `E_u E_v 1_lam` of the
sequence `u ++ v` acts as `E_v 1_lam` followed by `E_u 1_mu`. -/
theorem map_divWord_append (lam mu nu : X) (u v : List (ℤˣ × I × ℕ))
    (hu : mu + Udot.wtDiv α u = nu) (hv : lam + Udot.wtDiv α v = mu)
    (huv : lam + Udot.wtDiv α (u ++ v) = nu) (x : V.space lam) :
    V.map lam nu (divWord C α h (u ++ v) lam nu huv) x =
      V.map mu nu (divWord C α h u mu nu hu) (V.map lam mu (divWord C α h v lam mu hv) x) := by
  have h1 : comp C α h lam mu nu (divWord C α h u mu nu hu) (divWord C α h v lam mu hv) =
      divWord C α h (u ++ v) lam nu huv :=
    AUdotOver.comp_divWord' C α h (RatFunc ℚ) Udot.indeterminate lam mu nu u v hu hv huv
  rw [← h1, V.map_comp_apply]

/-- The commutator relation in a representation: `E_i F_i x - F_i E_i x = [⟨h_i, lam⟩]_(q_i) x`
for `x` in the module of the weight `lam`, the quantum integer being the Laurent polynomial
`(T ^ (d_i n) - T ^ (- d_i n)) / (T ^ d_i - T ^ (- d_i))` for `n = ⟨h_i, lam⟩`. -/
theorem map_commutator (i : I) (lam : X)
    (hw : lam + Udot.wtDiv α [((1 : ℤˣ), i, 1), ((-1 : ℤˣ), i, 1)] = lam)
    (hw' : lam + Udot.wtDiv α [((-1 : ℤˣ), i, 1), ((1 : ℤˣ), i, 1)] = lam) (x : V.space lam) :
    V.map lam lam (divWord C α h [(1, i, 1), (-1, i, 1)] lam lam hw) x -
        V.map lam lam (divWord C α h [(-1, i, 1), (1, i, 1)] lam lam hw') x =
      qInt ((LaurentPolynomial.isUnit_T (R := ℤ) 1).unit ^ C.d i) (h i lam) • x := by
  have h1 : divWord C α h [(1, i, 1), (-1, i, 1)] lam lam hw -
      divWord C α h [(-1, i, 1), (1, i, 1)] lam lam hw' =
        qInt ((LaurentPolynomial.isUnit_T (R := ℤ) 1).unit ^ C.d i) (h i lam) • one C α h lam :=
    AUdotOver.commutator_relation C α h (RatFunc ℚ) Udot.indeterminate i lam hw hw'
  rw [← LinearMap.sub_apply, ← map_sub, h1, map_smul, LinearMap.smul_apply, V.map_one_apply]

/-- The commutator relation as it holds in a module over the quantum group: for `x` in the
module of the weight `lam`, `E_i (F_i x) - F_i (E_i x) = [⟨h_i, lam⟩]_(q_i) x`, where `F_i x`
is in the module of `mu = lam - α_i` and `E_i x` in the module of `nu = lam + α_i`. -/
theorem map_E_map_F_sub_map_F_map_E (i : I) (lam mu nu : X)
    (hF : lam + Udot.wtDiv α [((-1 : ℤˣ), i, 1)] = mu)
    (hE' : mu + Udot.wtDiv α [((1 : ℤˣ), i, 1)] = lam)
    (hE : lam + Udot.wtDiv α [((1 : ℤˣ), i, 1)] = nu)
    (hF' : nu + Udot.wtDiv α [((-1 : ℤˣ), i, 1)] = lam) (x : V.space lam) :
    V.map mu lam (divWord C α h [(1, i, 1)] mu lam hE')
        (V.map lam mu (divWord C α h [(-1, i, 1)] lam mu hF) x) -
      V.map nu lam (divWord C α h [(-1, i, 1)] nu lam hF')
        (V.map lam nu (divWord C α h [(1, i, 1)] lam nu hE) x) =
      qInt ((LaurentPolynomial.isUnit_T (R := ℤ) 1).unit ^ C.d i) (h i lam) • x := by
  have hw : lam + Udot.wtDiv α ([((1 : ℤˣ), i, 1)] ++ [((-1 : ℤˣ), i, 1)]) = lam := by
    rw [AUdotOver.wtDiv_append, add_comm (Udot.wtDiv α [((1 : ℤˣ), i, 1)]), ← add_assoc, hF, hE']
  have hw' : lam + Udot.wtDiv α ([((-1 : ℤˣ), i, 1)] ++ [((1 : ℤˣ), i, 1)]) = lam := by
    rw [AUdotOver.wtDiv_append, add_comm (Udot.wtDiv α [((-1 : ℤˣ), i, 1)]), ← add_assoc, hE,
      hF']
  rw [← V.map_divWord_append lam mu lam [(1, i, 1)] [(-1, i, 1)] hE' hF hw x,
    ← V.map_divWord_append lam nu lam [(-1, i, 1)] [(1, i, 1)] hF' hE hw' x]
  exact V.map_commutator i lam hw hw' x

variable [DecidableEq X]

/-- The divided power `E_i^(n)` (`e = 1`) or `F_i^(n)` (`e = -1`) sends an element `x` of the
module of the weight `lam` to the element `E_{e i}^(n) 1_lam x` of the module of the weight
`lam + wtDiv α [(e, i, n)]`. -/
theorem dividedPower_lof (e : ℤˣ) (i : I) (n : ℕ) (lam : X) (x : V.space lam) :
    V.dividedPower e i n (DirectSum.lof (LaurentPolynomial ℤ) X V.space lam x) =
      DirectSum.lof (LaurentPolynomial ℤ) X V.space (lam + Udot.wtDiv α [(e, i, n)])
        (V.map lam (lam + Udot.wtDiv α [(e, i, n)]) (divWord C α h [(e, i, n)] lam _ rfl) x) := by
  rw [dividedPower, DirectSum.toModule_lof]
  rfl

/-- The component of `E_{e i}^(n) x` at the weight `lam + wtDiv α [(e, i, n)]` is the image of
the component of `x` at `lam` under `E_{e i}^(n) 1_lam`. -/
theorem dividedPower_apply (e : ℤˣ) (i : I) (n : ℕ) (x : DirectSum X V.space) (lam : X) :
    V.dividedPower e i n x (lam + Udot.wtDiv α [(e, i, n)]) =
      V.map lam (lam + Udot.wtDiv α [(e, i, n)]) (divWord C α h [(e, i, n)] lam _ rfl) (x lam) :=
  DirectSum.toModule_lof_comp_apply (fun lam : X => lam + Udot.wtDiv α [(e, i, n)])
    (fun lam => V.map lam (lam + Udot.wtDiv α [(e, i, n)]) (divWord C α h [(e, i, n)] lam _ rfl))
    (add_left_injective _) x lam

/-- A divided power kills an element of the direct sum exactly when it kills each of its
components. -/
theorem dividedPower_eq_zero_iff (e : ℤˣ) (i : I) (n : ℕ) (x : DirectSum X V.space) :
    V.dividedPower e i n x = 0 ↔ ∀ lam : X,
      V.map lam (lam + Udot.wtDiv α [(e, i, n)]) (divWord C α h [(e, i, n)] lam _ rfl) (x lam) =
        0 :=
  DirectSum.toModule_lof_comp_eq_zero_iff (fun lam : X => lam + Udot.wtDiv α [(e, i, n)])
    (fun lam => V.map lam (lam + Udot.wtDiv α [(e, i, n)]) (divWord C α h [(e, i, n)] lam _ rfl))
    (add_left_injective _) x

/-- The divided powers `E_i^(0)` and `F_i^(0)` act as the identity on the direct sum of the
modules. -/
theorem dividedPower_zero (e : ℤˣ) (i : I) (x : DirectSum X V.space) :
    V.dividedPower e i 0 x = x := by
  have key : ∀ (lam mu : X) (hw : lam + Udot.wtDiv α [(e, i, 0)] = mu) (y : V.space lam),
      DirectSum.lof (LaurentPolynomial ℤ) X V.space mu
        (V.map lam mu (divWord C α h [(e, i, 0)] lam mu hw) y) =
        DirectSum.lof (LaurentPolynomial ℤ) X V.space lam y := by
    intro lam mu hw y
    have hmu : lam = mu := by
      rw [← hw]
      simp [Udot.wtDiv]
    subst hmu
    have h1 : divWord C α h [(e, i, 0)] lam lam hw = one C α h lam :=
      (AUdotOver.divWord_cons_zero C α h (RatFunc ℚ) Udot.indeterminate e i [] lam lam hw
        (by simp [Udot.wtDiv])).trans
        (AUdotOver.divWord_nil C α h (RatFunc ℚ) Udot.indeterminate lam _)
    rw [h1, V.map_one_apply]
  induction x using DirectSum.induction_on with
  | zero => exact map_zero _
  | of lam y => exact (V.dividedPower_lof e i 0 lam y).trans (key lam _ rfl y)
  | add x y hx hy => rw [map_add, hx, hy]

/-- **Integrability on the modules of the weights.**  A representation is integrable exactly
when, for every weight `lam`, every element `x` of the module of `lam` and every index `i`, the
elements `E_i^(n) 1_lam` and `F_i^(n) 1_lam` kill `x` for all large `n`. -/
theorem isIntegrable_iff_forall_weight :
    V.IsIntegrable ↔ ∀ (lam : X) (x : V.space lam) (i : I), ∃ n₀ : ℕ, ∀ n ≥ n₀,
      V.map lam (lam + Udot.wtDiv α [(1, i, n)]) (divWord C α h [(1, i, n)] lam _ rfl) x = 0 ∧
      V.map lam (lam + Udot.wtDiv α [(-1, i, n)]) (divWord C α h [(-1, i, n)] lam _ rfl) x =
        0 := by
  constructor
  · intro hV lam x i
    obtain ⟨n₀, hn₀⟩ := hV (DirectSum.lof (LaurentPolynomial ℤ) X V.space lam x) i
    refine ⟨n₀, fun n hn => ?_⟩
    obtain ⟨h1, h2⟩ := hn₀ n hn
    have h1' := (V.dividedPower_eq_zero_iff 1 i n _).1 h1 lam
    have h2' := (V.dividedPower_eq_zero_iff (-1) i n _).1 h2 lam
    rw [DirectSum.lof_apply] at h1' h2'
    exact ⟨h1', h2'⟩
  · intro hV x i
    obtain ⟨n₀, hn₀⟩ := DirectSum.exists_forall_ge_forall
      (fun n lam (y : V.space lam) =>
        V.map lam (lam + Udot.wtDiv α [(1, i, n)]) (divWord C α h [(1, i, n)] lam _ rfl) y = 0 ∧
        V.map lam (lam + Udot.wtDiv α [(-1, i, n)]) (divWord C α h [(-1, i, n)] lam _ rfl) y =
          0)
      (fun n lam => ⟨map_zero _, map_zero _⟩) x (fun lam => hV lam (x lam) i)
    refine ⟨n₀, fun n hn => ⟨?_, ?_⟩⟩
    · exact (V.dividedPower_eq_zero_iff 1 i n x).2 fun lam => (hn₀ n hn lam).1
    · exact (V.dividedPower_eq_zero_iff (-1) i n x).2 fun lam => (hn₀ n hn lam).2

/-- A representation whose modules vanish far out on every root string, in both directions, is
integrable.  This holds in particular when only finitely many of its modules are not zero and
no simple root is a torsion element. -/
theorem isIntegrable_of_eventually_subsingleton
    (hV : ∀ (lam : X) (i : I), ∃ n₀ : ℕ, ∀ n ≥ n₀,
      Subsingleton (V.space (lam + Udot.wtDiv α [(1, i, n)])) ∧
      Subsingleton (V.space (lam + Udot.wtDiv α [(-1, i, n)]))) : V.IsIntegrable := by
  rw [isIntegrable_iff_forall_weight]
  intro lam x i
  obtain ⟨n₀, hn₀⟩ := hV lam i
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨h1, h2⟩ := hn₀ n hn
  exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩

omit [DecidableEq X] in
/-- Outside root data, where `h i (α j) ≠ a i j` for some `i`, `j`, every module of a
representation is zero: the idempotents of `AU̇` vanish and act as the identity. -/
theorem subsingleton_space_of_not_rootDatum (hroot : ¬ ∀ i j, h i (α j) = C.cartan i j)
    (lam : X) : Subsingleton (V.space lam) := by
  have h1 : one C α h lam = 0 :=
    Subtype.ext (Subtype.ext (UdotOver.mkFrom_eq_zero_of_not_rootDatum C α h (RatFunc ℚ)
      Udot.indeterminate lam hroot 1))
  refine ⟨fun x y => ?_⟩
  have hx := V.map_one_apply lam x
  have hy := V.map_one_apply lam y
  rw [h1, map_zero, LinearMap.zero_apply] at hx hy
  rw [← hx, ← hy]

/-- Outside root data every representation is integrable: the stated default. -/
theorem isIntegrable_of_not_rootDatum (hroot : ¬ ∀ i j, h i (α j) = C.cartan i j) :
    V.IsIntegrable :=
  V.isIntegrable_of_eventually_subsingleton fun _ _ =>
    ⟨0, fun _ _ => ⟨V.subsingleton_space_of_not_rootDatum hroot _,
      V.subsingleton_space_of_not_rootDatum hroot _⟩⟩

end General

section TotalModule

variable {I : Type*} {C : CartanDatum I} {X : Type*} [AddCommGroup X] [DecidableEq X]
  {α : I → X} {h : I → X →+ ℤ} (V : Representation C α h)


/-- The action of the ring `AU̇` on the direct sum `⊕_λ V(λ)` of the modules of a
representation: an element `x` of the summand `Hom(lam, mu)` maps the summand `V(lam)` to
`V(mu)` by the action of `x`, and the other summands to zero. -/
noncomputable def totalAction :
    Total C α h →ₗ[LaurentPolynomial ℤ]
      DirectSum X V.space →ₗ[LaurentPolynomial ℤ] DirectSum X V.space :=
  DirectSum.toModule (LaurentPolynomial ℤ) (X × X) _ fun p =>
    (LinearMap.lcomp (LaurentPolynomial ℤ) (DirectSum X V.space)
        (DirectSum.component (LaurentPolynomial ℤ) X V.space p.1)).comp
      ((LinearMap.llcomp (LaurentPolynomial ℤ) (V.space p.1) (V.space p.2) (DirectSum X V.space)
        (DirectSum.lof (LaurentPolynomial ℤ) X V.space p.2)).comp (V.map p.1 p.2))

theorem totalAction_of (lam mu : X) (x : Hom C α h lam mu) (v : DirectSum X V.space) :
    V.totalAction (DirectSum.of (fun p : X × X => Hom C α h p.1 p.2) (lam, mu) x) v =
      DirectSum.of V.space mu (V.map lam mu x (v lam)) := by
  rw [totalAction, ← DirectSum.lof_eq_of (LaurentPolynomial ℤ), DirectSum.toModule_lof]
  rfl

/-- The direct sum of the modules of a representation is a module over the ring `AU̇`: a
product acts as the composite. -/
theorem totalAction_mul (x y : Total C α h) (v : DirectSum X V.space) :
    V.totalAction (x * y) v = V.totalAction x (V.totalAction y v) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x x' hx hx' => simp [add_mul, hx, hx']
  | of p x =>
    induction y using DirectSum.induction_on with
    | zero => simp
    | add y y' hy hy' => simp [mul_add, hy, hy']
    | of p' y =>
      obtain ⟨b, c⟩ := p
      obtain ⟨a, b'⟩ := p'
      rw [totalAction_of, totalAction_of]
      by_cases hb : b' = b
      · subst hb
        have h1 : DirectSum.of (fun p : X × X => Hom C α h p.1 p.2) (b', c) x *
            DirectSum.of (fun p : X × X => Hom C α h p.1 p.2) (a, b') y =
            DirectSum.of (fun p : X × X => Hom C α h p.1 p.2) (a, c) (comp C α h a b' c x y) :=
          HomSum.mul_of_of_same (LaurentPolynomial ℤ) (comp C α h) a b' c x y
        rw [h1, totalAction_of, DirectSum.of_eq_same, V.map_comp]
        rfl
      · have h1 : DirectSum.of (fun p : X × X => Hom C α h p.1 p.2) (b, c) x *
            DirectSum.of (fun p : X × X => Hom C α h p.1 p.2) (a, b') y = 0 :=
          HomSum.mul_of_of_ne (LaurentPolynomial ℤ) (comp C α h) a b b' c hb x y
        rw [h1, map_zero, LinearMap.zero_apply, DirectSum.of_eq_of_ne b' b _ (Ne.symm hb), map_zero,
          map_zero]

/-- The idempotent `1_lam` of the ring acts on the direct sum as the projection onto the summand
of the weight `lam`. -/
theorem totalAction_idem (lam : X) (v : DirectSum X V.space) :
    V.totalAction (DirectSum.of (fun p : X × X => Hom C α h p.1 p.2) (lam, lam)
      (one C α h lam)) v = DirectSum.of V.space lam (v lam) := by
  rw [totalAction_of, V.map_one]
  rfl

/-- The module `⊕_λ V(λ)` over the ring `AU̇` is unital: every element is the sum of its images
under finitely many of the idempotents `1_lam`. -/
theorem exists_sum_totalAction_idem (v : DirectSum X V.space) :
    ∃ s : Finset X, ∑ lam ∈ s,
      V.totalAction (DirectSum.of (fun p : X × X => Hom C α h p.1 p.2) (lam, lam)
        (one C α h lam)) v = v := by
  classical
  exact ⟨DFinsupp.support v, (Finset.sum_congr rfl fun lam _ => V.totalAction_idem lam v).trans
    (DirectSum.sum_support_of v)⟩

/-- The divided powers act on the direct sum through the ring `AU̇`: on the summand of the weight
`lam` the operator `E_i^(n)` (or `F_i^(n)`) is the action of the element `E_i^(n) 1_lam` (or
`F_i^(n) 1_lam`) of the ring. -/
theorem dividedPower_of_eq_totalAction (e : ℤˣ) (i : I) (n : ℕ) (lam : X) (x : V.space lam) :
    V.dividedPower e i n (DirectSum.of V.space lam x) =
      V.totalAction (DirectSum.of (fun p : X × X => Hom C α h p.1 p.2)
        (lam, lam + Udot.wtDiv α [(e, i, n)]) (divWord C α h [(e, i, n)] lam _ rfl))
        (DirectSum.of V.space lam x) := by
  rw [totalAction_of, DirectSum.of_eq_same, dividedPower,
    ← DirectSum.lof_eq_of (LaurentPolynomial ℤ), DirectSum.toModule_lof]
  rfl

end TotalModule

section Regular

variable {I : Type*} (C : CartanDatum I) {X : Type*} [AddCommGroup X] (α : I → X)
  (h : I → X →+ ℤ)

/-- The regular representation `AU̇ 1_lam₀` of the integral form: the functor represented by
the weight `lam₀`.  The module of a weight `mu` is `1_mu (AU̇) 1_lam₀`, and `AU̇` acts by its
product. -/
noncomputable def regular (lam₀ : X) : Representation C α h where
  space mu := Hom C α h lam₀ mu
  map mu nu := comp C α h lam₀ mu nu
  map_one mu := LinearMap.ext fun x =>
    AUdotOver.one_comp C α h (RatFunc ℚ) Udot.indeterminate lam₀ mu x
  map_comp mu nu ξ x y := LinearMap.ext fun z =>
    AUdotOver.comp_assoc C α h (RatFunc ℚ) Udot.indeterminate lam₀ mu nu ξ x y z

/-- In the regular representation an element acts on the idempotent `1_lam₀` as itself. -/
theorem regular_map_one (lam₀ mu : X) (x : Hom C α h lam₀ mu) :
    (regular C α h lam₀).map lam₀ mu x (one C α h lam₀) = x :=
  AUdotOver.comp_one C α h (RatFunc ℚ) Udot.indeterminate lam₀ mu x

end Regular

section RankOne

variable (C : CartanDatum (Fin 1))

/-- In rank one the divided powers `E^(a) 1_lam` are not zero. -/
theorem rankOne_divWord_E_ne_zero (a : ℕ) (lam mu : ℤ)
    (hw : lam + Udot.wtDiv (fun _ : Fin 1 => (2 : ℤ)) [((1 : ℤˣ), (0 : Fin 1), a)] = mu) :
    divWord C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) [(1, 0, a)] lam mu hw ≠ 0 := by
  intro h0
  have hw' : lam + Udot.wtDiv (fun _ : Fin 1 => (2 : ℤ))
      (List.replicate a ((1 : ℤˣ), (0 : Fin 1), 1)) = mu := by
    rw [UdotOver.wtDiv_replicate, hw]
  have h1 := AUdotOver.qFactorial_smul_divWord C (fun _ => (2 : ℤ))
    (fun _ => AddMonoidHom.id ℤ) (RatFunc ℚ) Udot.indeterminate 1 0 a lam mu hw hw'
    (qFactorial_ne_zero _ (pow_zpow_eq_one _ ratFuncX_zpow_eq_one (C.d_pos 0).ne') a)
  have h2 : AUdotOver.divWord C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) (RatFunc ℚ)
      Udot.indeterminate [(1, 0, a)] lam mu hw = 0 := h0
  rw [h2, smul_zero] at h1
  exact AUdotOver.sl2_E_pow_ne_zero (RatFunc ℚ) Udot.indeterminate C a lam mu hw' h1.symm

/-- **The regular representation is not integrable** in rank one: no `E^(n)` kills the
idempotent `1_lam₀`. -/
theorem not_isIntegrable_regular (lam₀ : ℤ) :
    ¬ (regular C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) lam₀).IsIntegrable := by
  intro hV
  obtain ⟨n₀, hn₀⟩ := (isIntegrable_iff_forall_weight _).1 hV lam₀
    (one C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) lam₀) 0
  have h1 := (hn₀ n₀ le_rfl).1
  rw [regular_map_one] at h1
  exact rankOne_divWord_E_ne_zero C n₀ lam₀ _ rfl h1

/-- The representation of `AU̇` in rank one, with weights `ℤ`, simple root `2` and simple
coroot the identity, on a truncated ladder module: the functions on the positions `m : ℤ`
supported in a set `S`, with `E δ_m = c m δ_(m - 1)` and `F δ_m = d m δ_(m + 1)`, where
`c (m + 1) d m - d (m - 1) c m = [Λ - 2 m]_(q_0)` and the coefficients vanish where the operators
would leave `S`.  The delta function at `m` has weight `Λ - 2 m`, and the module of a weight
`lam` consists of the functions supported at the position of `S` of weight `lam`, with the
Laurent polynomials acting through their values at `q`. -/
noncomputable def ladder (c d : ℤ → RatFunc ℚ) (Λ : ℤ) (S : Set ℤ)
    (hcd : ∀ m, c (m + 1) * d m - d (m - 1) * c m =
      qInt (Udot.indeterminate ^ C.d 0) (Λ - 2 * m))
    (hc : ∀ m ∈ S, m - 1 ∉ S → c m = 0) (hd : ∀ m ∈ S, m + 1 ∉ S → d m = 0) :
    Representation C (fun _ : Fin 1 => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) where
  space lam := AUdotOver.Restrict (RatFunc ℚ) Udot.indeterminate
    (Ladder.wtSubOn (k := RatFunc ℚ) (fun m : ℤ => Λ - 2 * m) S lam)
  map lam mu := AUdotOver.weightAct (Ladder.rep c d)
    (Ladder.wtSubOn (fun m : ℤ => Λ - 2 * m) S) (AUdotOver.ladder_step c d Λ S hc hd)
    (AUdotOver.ladder_rel Udot.indeterminate C c d Λ S hcd) lam mu
  map_one lam := AUdotOver.weightAct_one (Ladder.rep c d)
    (Ladder.wtSubOn (fun m : ℤ => Λ - 2 * m) S) (AUdotOver.ladder_step c d Λ S hc hd)
    (AUdotOver.ladder_rel Udot.indeterminate C c d Λ S hcd) lam
  map_comp lam mu nu x y := AUdotOver.weightAct_comp (Ladder.rep c d)
    (Ladder.wtSubOn (fun m : ℤ => Λ - 2 * m) S) (AUdotOver.ladder_step c d Λ S hc hd)
    (AUdotOver.ladder_rel Udot.indeterminate C c d Λ S hcd) lam mu nu x y

section LadderTests

variable (c d : ℤ → RatFunc ℚ) (Λ : ℤ) (S : Set ℤ)
  (hcd : ∀ m, c (m + 1) * d m - d (m - 1) * c m = qInt (Udot.indeterminate ^ C.d 0) (Λ - 2 * m))
  (hc : ∀ m ∈ S, m - 1 ∉ S → c m = 0) (hd : ∀ m ∈ S, m + 1 ∉ S → d m = 0)

/-- The basis vector `δ_m` of a truncated ladder module, for a position `m` of `S`: an element
of the module of the weight `Λ - 2 m`. -/
noncomputable def ladderVector (m : ℤ) (hm : m ∈ S) :
    (ladder C c d Λ S hcd hc hd).space (Λ - 2 * m) :=
  AUdotOver.Restrict.mk (k := RatFunc ℚ) (q := Udot.indeterminate)
    ⟨Pi.single m 1, Ladder.single_mem_wtSubOn (fun m : ℤ => Λ - 2 * m) S hm 1⟩

/-- The function on the positions that underlies an element of a module of a truncated ladder
module. -/
noncomputable def ladderFun (mu : ℤ) (x : (ladder C c d Λ S hcd hc hd).space mu) :
    ℤ → RatFunc ℚ :=
  (AUdotOver.Restrict.out (k := RatFunc ℚ) (q := Udot.indeterminate)
    (W := Ladder.wtSubOn (k := RatFunc ℚ) (fun m : ℤ => Λ - 2 * m) S mu) x).1

/-- The function underlying the zero vector is zero. -/
theorem ladderFun_zero (mu : ℤ) : ladderFun C c d Λ S hcd hc hd mu 0 = 0 :=
  rfl

/-- The function underlying the basis vector `δ_m` is the delta function at `m`. -/
theorem ladderFun_ladderVector (m : ℤ) (hm : m ∈ S) :
    ladderFun C c d Λ S hcd hc hd (Λ - 2 * m) (ladderVector C c d Λ S hcd hc hd m hm) =
      Pi.single m 1 :=
  rfl

/-- The module of a weight that no position of `S` has is zero. -/
theorem subsingleton_ladder_space (mu : ℤ) (hS : ∀ m ∈ S, Λ - 2 * m ≠ mu) :
    Subsingleton ((ladder C c d Λ S hcd hc hd).space mu) :=
  AUdotOver.subsingleton_restrict_wtSubOn Udot.indeterminate S (fun m : ℤ => Λ - 2 * m) hS

/-- `E^(n) δ_m = (c m c (m - 1) ⋯ c (m - n + 1) / [n]!) δ_(m - n)` in a truncated ladder
module. -/
theorem ladder_map_E_vector (m : ℤ) (hm : m ∈ S) (n : ℕ) (mu : ℤ)
    (hw : Λ - 2 * m + Udot.wtDiv (fun _ : Fin 1 => (2 : ℤ)) [((1 : ℤˣ), (0 : Fin 1), n)] = mu) :
    ladderFun C c d Λ S hcd hc hd mu ((ladder C c d Λ S hcd hc hd).map (Λ - 2 * m) mu
        (divWord C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) [(1, 0, n)] _ mu hw)
        (ladderVector C c d Λ S hcd hc hd m hm)) =
      Ring.inverse (qFactorial (Udot.indeterminate ^ C.d 0) n) •
        Pi.single (m - n) (∏ j ∈ Finset.range n, c (m - j)) := by
  have key := AUdotOver.coe_weightAct_ladder_E Udot.indeterminate C c d Λ S hcd hc hd n
    (Λ - 2 * m) mu hw m 1 (Ladder.single_mem_wtSubOn (fun m : ℤ => Λ - 2 * m) S hm 1)
  rw [mul_one] at key
  exact key

/-- `F^(n) δ_m = (d m d (m + 1) ⋯ d (m + n - 1) / [n]!) δ_(m + n)` in a truncated ladder
module. -/
theorem ladder_map_F_vector (m : ℤ) (hm : m ∈ S) (n : ℕ) (mu : ℤ)
    (hw : Λ - 2 * m + Udot.wtDiv (fun _ : Fin 1 => (2 : ℤ)) [((-1 : ℤˣ), (0 : Fin 1), n)] = mu) :
    ladderFun C c d Λ S hcd hc hd mu ((ladder C c d Λ S hcd hc hd).map (Λ - 2 * m) mu
        (divWord C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) [(-1, 0, n)] _ mu hw)
        (ladderVector C c d Λ S hcd hc hd m hm)) =
      Ring.inverse (qFactorial (Udot.indeterminate ^ C.d 0) n) •
        Pi.single (m + n) (∏ j ∈ Finset.range n, d (m + j)) := by
  have key := AUdotOver.coe_weightAct_ladder_F Udot.indeterminate C c d Λ S hcd hc hd n
    (Λ - 2 * m) mu hw m 1 (Ladder.single_mem_wtSubOn (fun m : ℤ => Λ - 2 * m) S hm 1)
  rw [mul_one] at key
  exact key

/-- `E^(n) δ_m ≠ 0` in a truncated ladder module when none of the coefficients
`c m, …, c (m - n + 1)` vanishes. -/
theorem ladder_map_E_vector_ne_zero (m : ℤ) (hm : m ∈ S) (n : ℕ) (mu : ℤ)
    (hw : Λ - 2 * m + Udot.wtDiv (fun _ : Fin 1 => (2 : ℤ)) [((1 : ℤˣ), (0 : Fin 1), n)] = mu)
    (hcn : ∀ j ∈ Finset.range n, c (m - j) ≠ 0) :
    (ladder C c d Λ S hcd hc hd).map (Λ - 2 * m) mu
        (divWord C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) [(1, 0, n)] _ mu hw)
        (ladderVector C c d Λ S hcd hc hd m hm) ≠ 0 :=
  AUdotOver.weightAct_ladder_E_ne_zero Udot.indeterminate C c d Λ S ratFuncX_zpow_eq_one hcd hc hd
    n _ mu hw m _ hcn

/-- `F^(n) δ_m ≠ 0` in a truncated ladder module when none of the coefficients
`d m, …, d (m + n - 1)` vanishes. -/
theorem ladder_map_F_vector_ne_zero (m : ℤ) (hm : m ∈ S) (n : ℕ) (mu : ℤ)
    (hw : Λ - 2 * m + Udot.wtDiv (fun _ : Fin 1 => (2 : ℤ)) [((-1 : ℤˣ), (0 : Fin 1), n)] = mu)
    (hdn : ∀ j ∈ Finset.range n, d (m + j) ≠ 0) :
    (ladder C c d Λ S hcd hc hd).map (Λ - 2 * m) mu
        (divWord C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) [(-1, 0, n)] _ mu hw)
        (ladderVector C c d Λ S hcd hc hd m hm) ≠ 0 :=
  AUdotOver.weightAct_ladder_F_ne_zero Udot.indeterminate C c d Λ S ratFuncX_zpow_eq_one hcd hc hd
    n _ mu hw m _ hdn

end LadderTests

/-- The simple module of highest weight `N` in rank one: the ladder on the positions
`0, …, N` with `E δ_m = [m] δ_(m - 1)` and `F δ_m = [N - m] δ_(m + 1)`, of weights
`N, N - 2, …, -N`. -/
noncomputable def simple (N : ℕ) :
    Representation C (fun _ : Fin 1 => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) :=
  ladder C (fun m => qInt (Udot.indeterminate ^ C.d 0) m)
    (fun m => qInt (Udot.indeterminate ^ C.d 0) (N - m)) N (Set.Icc 0 (N : ℤ))
    (fun m => by
      have key := qInt_ladder_identity (Udot.indeterminate ^ C.d 0) (N : ℤ) m
      have e : (N : ℤ) - (m - 1) = N - m + 1 := by ring
      simp only [e]
      linear_combination key)
    (fun m hm hm' => by
      have h0 : m = 0 := by
        rw [Set.mem_Icc] at hm hm'
        omega
      simp [h0])
    (fun m hm hm' => by
      have h0 : (N : ℤ) - m = 0 := by
        rw [Set.mem_Icc] at hm hm'
        omega
      simp [h0])

/-- **The simple modules are integrable**: their weights lie between `-N` and `N`. -/
theorem isIntegrable_simple (N : ℕ) : (simple C N).IsIntegrable := by
  refine isIntegrable_of_eventually_subsingleton _ fun lam i => ⟨lam.natAbs + N + 1, ?_⟩
  intro n hn
  constructor
  · refine subsingleton_ladder_space C _ _ _ _ _ _ _ _ fun m hm hm' => ?_
    rw [AUdotOver.wtDiv_singleton_rankOne, Units.val_one] at hm'
    rw [Set.mem_Icc] at hm
    omega
  · refine subsingleton_ladder_space C _ _ _ _ _ _ _ _ fun m hm hm' => ?_
    rw [AUdotOver.wtDiv_singleton_rankOne, Units.val_neg, Units.val_one] at hm'
    rw [Set.mem_Icc] at hm
    omega

/-- In the two-dimensional simple module `E` does not kill the lowest vector `δ_1`: the bound
`n₀` in the definition of integrability cannot be taken to be `1`. -/
theorem simple_one_E_vector_ne_zero :
    (simple C 1).map (((1 : ℕ) : ℤ) - 2 * 1)
        (((1 : ℕ) : ℤ) - 2 * 1 + Udot.wtDiv (fun _ : Fin 1 => (2 : ℤ)) [(1, 0, 1)])
        (divWord C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) [(1, 0, 1)] _ _ rfl)
        (ladderVector C _ _ _ _ _ _ _ 1 (Set.mem_Icc.2 ⟨by norm_num, by norm_num⟩)) ≠ 0 :=
  ladder_map_E_vector_ne_zero C _ _ _ _ _ _ _ 1 _ 1 _ rfl (by simp)

/-- The Verma module of highest weight `Λ` in rank one: the ladder on the positions `m ≥ 0`
with `E δ_m = [m] [Λ - m + 1] δ_(m - 1)` and `F δ_m = δ_(m + 1)`, of weights
`Λ, Λ - 2, Λ - 4, …`. -/
noncomputable def verma (Λ : ℤ) :
    Representation C (fun _ : Fin 1 => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) :=
  ladder C
    (fun m => qInt (Udot.indeterminate ^ C.d 0) m * qInt (Udot.indeterminate ^ C.d 0) (Λ - m + 1))
    (fun _ => 1) Λ (Set.Ici 0) (verma_ladder (Udot.indeterminate ^ C.d 0) Λ)
    (fun m hm hm' => by
      have h0 : m = 0 := by
        rw [Set.mem_Ici] at hm hm'
        omega
      simp [h0])
    (fun m hm hm' => by
      rw [Set.mem_Ici] at hm hm'
      omega)

/-- In a Verma module every vector is killed by `E^(n)` for large `n`: the weights are bounded
above. -/
theorem verma_E_eventually_zero (Λ lam : ℤ) (x : (verma C Λ).space lam) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      (verma C Λ).map lam (lam + Udot.wtDiv (fun _ : Fin 1 => (2 : ℤ)) [(1, 0, n)])
        (divWord C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) [(1, 0, n)] lam _ rfl) x =
          0 := by
  refine ⟨(Λ - lam).natAbs + 1, fun n hn => ?_⟩
  have hsub : Subsingleton ((verma C Λ).space
      (lam + Udot.wtDiv (fun _ : Fin 1 => (2 : ℤ)) [(1, 0, n)])) :=
    subsingleton_ladder_space C _ _ _ _ _ _ _ _ fun m hm hm' => by
      rw [AUdotOver.wtDiv_singleton_rankOne, Units.val_one] at hm'
      rw [Set.mem_Ici] at hm
      omega
  exact hsub.elim _ _

/-- **The Verma modules are not integrable**: no `F^(n)` kills the highest weight vector. -/
theorem not_isIntegrable_verma (Λ : ℤ) : ¬ (verma C Λ).IsIntegrable := by
  intro hV
  obtain ⟨n₀, hn₀⟩ := (isIntegrable_iff_forall_weight _).1 hV (Λ - 2 * 0)
    (ladderVector C _ _ Λ (Set.Ici 0) (verma_ladder (Udot.indeterminate ^ C.d 0) Λ) _ _ 0
      (Set.mem_Ici.2 le_rfl)) 0
  exact ladder_map_F_vector_ne_zero C _ _ _ _ _ _ _ 0 _ n₀ _ rfl (fun _ _ => one_ne_zero)
    (hn₀ n₀ le_rfl).2

/-- The lowest weight Verma module in rank one: the ladder on the positions `m ≤ -1` with
`E δ_m = δ_(m - 1)` and `F δ_m = [m + 1] [Λ - m] δ_(m + 1)`, of weights
`Λ + 2, Λ + 4, Λ + 6, …`. -/
noncomputable def lowestVerma (Λ : ℤ) :
    Representation C (fun _ : Fin 1 => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) :=
  ladder C (fun _ => 1)
    (fun m => qInt (Udot.indeterminate ^ C.d 0) (m + 1) * qInt (Udot.indeterminate ^ C.d 0) (Λ - m))
    Λ (Set.Iic (-1)) (dual_verma_ladder (Udot.indeterminate ^ C.d 0) Λ)
    (fun m hm hm' => by
      rw [Set.mem_Iic] at hm hm'
      omega)
    (fun m hm hm' => by
      have h0 : m + 1 = 0 := by
        rw [Set.mem_Iic] at hm hm'
        omega
      simp [h0])

/-- In a lowest weight Verma module every vector is killed by `F^(n)` for large `n`: the
weights are bounded below. -/
theorem lowestVerma_F_eventually_zero (Λ lam : ℤ) (x : (lowestVerma C Λ).space lam) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      (lowestVerma C Λ).map lam (lam + Udot.wtDiv (fun _ : Fin 1 => (2 : ℤ)) [(-1, 0, n)])
        (divWord C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) [(-1, 0, n)] lam _ rfl) x =
          0 := by
  refine ⟨(Λ - lam).natAbs + 1, fun n hn => ?_⟩
  have hsub : Subsingleton ((lowestVerma C Λ).space
      (lam + Udot.wtDiv (fun _ : Fin 1 => (2 : ℤ)) [(-1, 0, n)])) :=
    subsingleton_ladder_space C _ _ _ _ _ _ _ _ fun m hm hm' => by
      rw [AUdotOver.wtDiv_singleton_rankOne, Units.val_neg, Units.val_one] at hm'
      rw [Set.mem_Iic] at hm
      omega
  exact hsub.elim _ _

/-- **The lowest weight Verma modules are not integrable**: no `E^(n)` kills the lowest weight
vector. -/
theorem not_isIntegrable_lowestVerma (Λ : ℤ) : ¬ (lowestVerma C Λ).IsIntegrable := by
  intro hV
  obtain ⟨n₀, hn₀⟩ := (isIntegrable_iff_forall_weight _).1 hV (Λ - 2 * (-1))
    (ladderVector C _ _ Λ (Set.Iic (-1)) (dual_verma_ladder (Udot.indeterminate ^ C.d 0) Λ)
      _ _ (-1) (Set.mem_Iic.2 le_rfl)) 0
  exact ladder_map_E_vector_ne_zero C _ _ _ _ _ _ _ (-1) _ n₀ _ rfl (fun _ _ => one_ne_zero)
    (hn₀ n₀ le_rfl).1

end RankOne

end Representation

end AUdot

end QuantumGroup
