/-
Tests for `q`-holonomic operators on the quantum group over the field of rational functions.
-/
import Canon.QuantumGroup.QHolonomicOperator
import Canon.QuantumGroup.PBWElement.Sanity
import Canon.Lemmas.QuantumGroup.QHolonomicMatrix
import Canon.Lemmas.QuantumGroup.PBW.BraidImages

/-!
# `q`-holonomic operators on the quantum group: tests

Throughout `v` is the quantum parameter, a unit of `ℚ(v)`, and `U` is the quantum group of a
Cartan datum over `ℚ(v)` at `v`.

* The action of the `q`-Weyl algebra on the functions of natural and integer variables: `Q`
  multiplies by the power of `q` whose exponent is the variable and `E` raises the variable by
  one (`mixedToEnd_Q_inl_apply`, `mixedToEnd_Q_inr_apply`, `mixedToEnd_E_inl_apply`,
  `mixedToEnd_E_inr_apply`), with a value over `ℚ` at `q = 2` (`mixedToEnd_rat_apply`).
* The link with the `q`-holonomic functions of natural variables: the restriction of a
  `q`-holonomic function to the points with natural coordinates is `q`-holonomic, and without
  integer variables the two notions agree (`isQHolonomic_of_isQHolonomicMixed`,
  `isQHolonomicMixed_iff_isQHolonomic`).
* The coordinates of a pair of triples (`pbwCoordinates_apply`, `pbwCoordinates_bijective`).
* When the `x_σ` are a basis, as for a reduced word of the longest element of the Weyl group, an
  operator is `q`-holonomic exactly when its matrix entries in this basis are the values of a
  `q`-holonomic function at the coordinates (`isQHolonomicOperator_iff_of_basis`), and then the
  entries at the natural coordinates are a `q`-holonomic function of natural variables
  (`isQHolonomic_repr_of_isQHolonomicOperator`).
* Examples: the zero operator and the identity, for every word (`isQHolonomicOperator_zero`,
  `isQHolonomicOperator_id`); on `U_v(𝔰𝔩₂)` with the basis `F^n K_j E^m` the left
  multiplications by `F` and by `K`, whose matrix entries are `1` and `v ^ (-2 n)`
  (`isQHolonomicOperator_mulLeft_F`, `isQHolonomicOperator_mulLeft_K`).
* An operator that is not `q`-holonomic: on `U_v(𝔰𝔩₂)` the diagonal operator that keeps
  `F^n K_j E^m` when `n` is a power of two and kills it otherwise
  (`not_isQHolonomicOperator_of_apply_eq_indicator`,
  `exists_apply_eq_indicator_and_not_isQHolonomicOperator`).
-/

namespace QuantumGroup

namespace QHolonomicOperatorSanity

open QHolonomic QHolonomic.QWeylAlgebra

/-- The quantum parameter `v`, as a unit of the field `ℚ(v)` of rational functions. -/
noncomputable abbrev v : (RatFunc ℚ)ˣ :=
  Units.mk0 RatFunc.X RatFunc.X_ne_zero

/-- The parameter `q = v ^ 2` of `ℚ(v)` is not a root of unity: its powers are pairwise
distinct. -/
theorem injective_pow_val_v_sq :
    Function.Injective fun k : ℕ => ((v ^ 2 : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ k := by
  have h1 : ¬ IsOfFinOrder (v ^ 2) := fun h => by
    obtain ⟨n, hn, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 h
    rw [← pow_mul] at h1
    exact IntegrableModule.mk0_X_pow_ne_one (2 * n) (by omega) h1
  intro a b hab
  exact injective_pow_iff_not_isOfFinOrder.2 h1 (Units.ext (by simpa using hab))

/-- The number `2`, as a unit of `ℚ`. -/
noncomputable abbrev two : ℚˣ :=
  Units.mk0 2 two_ne_zero

section Action

variable {R : Type*} [CommRing R] {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] {M : Type*}
  [AddCommMonoid M] [Module R M]

/-- The generator `Q` of a natural variable `n_i` multiplies the value at a point by
`q ^ n_i`. -/
theorem mixedToEnd_Q_inl_apply (q : Rˣ) (i : ι) (f : (ι → ℕ) × (κ → ℤ) → M)
    (x : (ι → ℕ) × (κ → ℤ)) :
    mixedToEnd M q (Q (q : R) (Sum.inl i)) f x = (q : R) ^ x.1 i • f x := by
  rw [mixedToEnd_Q_apply]
  simp [mixedCoord]

/-- The generator `Q` of an integer variable `k_j` multiplies the value at a point by
`q ^ k_j`, a power of the unit `q` with an integer exponent. -/
theorem mixedToEnd_Q_inr_apply (q : Rˣ) (j : κ) (f : (ι → ℕ) × (κ → ℤ) → M)
    (x : (ι → ℕ) × (κ → ℤ)) :
    mixedToEnd M q (Q (q : R) (Sum.inr j)) f x = ((q ^ x.2 j : Rˣ) : R) • f x := by
  rw [mixedToEnd_Q_apply]
  rfl

/-- The generator `E` of a natural variable raises this variable by one. -/
theorem mixedToEnd_E_inl_apply (q : Rˣ) (i : ι) (f : (ι → ℕ) × (κ → ℤ) → M)
    (x : (ι → ℕ) × (κ → ℤ)) :
    mixedToEnd M q (E (q : R) (Sum.inl i)) f x = f (x.1 + Pi.single i 1, x.2) := by
  rw [mixedToEnd_E_apply]
  rfl

/-- The generator `E` of an integer variable raises this variable by one. -/
theorem mixedToEnd_E_inr_apply (q : Rˣ) (j : κ) (f : (ι → ℕ) × (κ → ℤ) → M)
    (x : (ι → ℕ) × (κ → ℤ)) :
    mixedToEnd M q (E (q : R) (Sum.inr j)) f x = f (x.1, x.2 + Pi.single j 1) := by
  rw [mixedToEnd_E_apply]
  rfl

/-- A value over `ℚ` at `q = 2`, for one natural variable `n` and one integer variable `k`: the
operator `Q_k E_n` sends the function `n + k` to the function `2 ^ k (n + 1 + k)`, which is
`1 / 2` at `n = 3`, `k = -2`. -/
theorem mixedToEnd_rat_apply :
    mixedToEnd ℚ two (Q (two : ℚ) (Sum.inr ()) * E (two : ℚ) (Sum.inl ()))
        (fun x : (Unit → ℕ) × (Unit → ℤ) => (x.1 () : ℚ) + x.2 ()) (fun _ => 3, fun _ => -2) =
      1 / 2 := by
  rw [map_mul, Module.End.mul_apply, mixedToEnd_Q_inr_apply, mixedToEnd_E_inl_apply]
  norm_num [zpow_neg]

end Action

section Restriction

universe u u₁ u₂ u₃

variable {R : Type u} [CommRing R] {ι : Type u₁} {κ : Type u₂} [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ] {M : Type u₃} [AddCommGroup M] [Module R M]

/-- **The link with the `q`-holonomic functions of natural variables.**  The restriction of a
`q`-holonomic function of natural and integer variables to the points all of whose coordinates
are natural numbers is a `q`-holonomic function of natural variables, over a domain and for `q`
not a root of unity. -/
theorem isQHolonomic_of_isQHolonomicMixed [IsDomain R] (q : Rˣ)
    (hq : Function.Injective fun k : ℕ => (q : R) ^ k) (f : (ι → ℕ) × (κ → ℤ) → M)
    (h : IsQHolonomicMixed q f) :
    IsQHolonomic (q : R) fun n : ι ⊕ κ → ℕ =>
      f (fun i => n (Sum.inl i), fun j => (n (Sum.inr j) : ℤ)) :=
  h.isQHolonomic_natRestrictMixed hq

/-- **Without integer variables the two notions agree.**  A function of natural variables alone
is `q`-holonomic in the present sense exactly when it is a `q`-holonomic function of natural
variables, over a domain and for `q` not a root of unity. -/
theorem isQHolonomicMixed_iff_isQHolonomic [IsEmpty κ] [IsDomain R] (q : Rˣ)
    (hq : Function.Injective fun k : ℕ => (q : R) ^ k) (f : (ι → ℕ) × (κ → ℤ) → M) :
    IsQHolonomicMixed q f ↔ IsQHolonomic (q : R) fun n : ι ⊕ κ → ℕ =>
      f (fun i => n (Sum.inl i), fun j => (n (Sum.inr j) : ℤ)) :=
  QHolonomic.isQHolonomicMixed_iff_isQHolonomic hq f

end Restriction

section Coordinates

variable {I : Type*} {t : ℕ}

/-- The coordinates of a pair of triples `(n, j, m)`, `(n', j', m')`: the natural coordinates
are the entries of `n`, `m`, `n'`, `m'` and the integer coordinates those of `j`, `j'`. -/
theorem pbwCoordinates_apply (n m n' m' : Fin t → ℕ) (j j' : I →₀ ℤ) (r : Fin t) (i : I) :
    (Uq.pbwCoordinates (n, j, m) (n', j', m')).1 (Sum.inl (Sum.inl r)) = n r ∧
      (Uq.pbwCoordinates (n, j, m) (n', j', m')).1 (Sum.inl (Sum.inr r)) = m r ∧
      (Uq.pbwCoordinates (n, j, m) (n', j', m')).1 (Sum.inr (Sum.inl r)) = n' r ∧
      (Uq.pbwCoordinates (n, j, m) (n', j', m')).1 (Sum.inr (Sum.inr r)) = m' r ∧
      (Uq.pbwCoordinates (n, j, m) (n', j', m')).2 (Sum.inl i) = j i ∧
      (Uq.pbwCoordinates (n, j, m) (n', j', m')).2 (Sum.inr i) = j' i :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The pairs of triples of `S = ℕ^t × ℤ^ℓ × ℕ^t` correspond to the points of
`ℕ^(4 t) × ℤ^(2 ℓ)` through their coordinates. -/
theorem pbwCoordinates_bijective [Finite I] :
    Function.Bijective fun p : ((Fin t → ℕ) × (I →₀ ℤ) × (Fin t → ℕ)) ×
        ((Fin t → ℕ) × (I →₀ ℤ) × (Fin t → ℕ)) => Uq.pbwCoordinates p.1 p.2 := by
  refine ⟨fun p p' h => ?_, fun x => ?_⟩
  · obtain ⟨h1, h2⟩ := Uq.pbwCoordinates_injective h
    exact Prod.ext h1 h2
  · obtain ⟨σ, σ', h⟩ := Uq.pbwCoordinates_surjective x
    exact ⟨(σ, σ'), h⟩

end Coordinates

section Basis

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) (w : List I)

/-- **The matrix in a basis.**  When the elements `x_σ` of the word are the members of a basis
of `U`, as they are for a reduced word of the longest element of the Weyl group, an operator `A`
is `q`-holonomic exactly when its matrix entries `A_σ^σ'` in this basis are the values at the
coordinates of `(σ, σ')` of a `q`-holonomic function, with `q = v ^ 2`. -/
theorem isQHolonomicOperator_iff_of_basis
    (b : Module.Basis ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)) (RatFunc ℚ)
      (Uq (RatFunc ℚ) v (RootDatum.rootLattice C)))
    (hb : ∀ σ, b σ = Uq.pbwElement C w σ)
    (A : Module.End (RatFunc ℚ) (Uq (RatFunc ℚ) v (RootDatum.rootLattice C))) :
    Uq.IsQHolonomicOperator C w A ↔
      ∃ f : ((Fin w.length ⊕ Fin w.length) ⊕ (Fin w.length ⊕ Fin w.length) → ℕ) × (I ⊕ I → ℤ) →
          RatFunc ℚ,
        IsQHolonomicMixed (v ^ 2) f ∧
          ∀ σ σ', b.repr (A (b σ)) σ' = f (Uq.pbwCoordinates σ σ') := by
  rw [pow_two]
  exact Uq.isQHolonomicOperator_iff_of_basis b hb A

/-- **The entries at the natural coordinates.**  When the elements `x_σ` are the members of a
basis and `A` is `q`-holonomic, the matrix entry of `A` at the pairs of triples with natural
coordinates is a `q`-holonomic function of `4 t + 2 ℓ` natural variables, for `q = v ^ 2`. -/
theorem isQHolonomic_repr_of_isQHolonomicOperator
    (b : Module.Basis ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)) (RatFunc ℚ)
      (Uq (RatFunc ℚ) v (RootDatum.rootLattice C)))
    (hb : ∀ σ, b σ = Uq.pbwElement C w σ)
    (A : Module.End (RatFunc ℚ) (Uq (RatFunc ℚ) v (RootDatum.rootLattice C)))
    (h : Uq.IsQHolonomicOperator C w A) :
    IsQHolonomic (((v ^ 2 : (RatFunc ℚ)ˣ) : RatFunc ℚ))
      fun n : ((Fin w.length ⊕ Fin w.length) ⊕ (Fin w.length ⊕ Fin w.length)) ⊕ (I ⊕ I) → ℕ =>
        b.repr (A (b (fun r => n (Sum.inl (Sum.inl (Sum.inl r))),
            Finsupp.equivFunOnFinite.symm fun i => (n (Sum.inr (Sum.inl i)) : ℤ),
            fun r => n (Sum.inl (Sum.inl (Sum.inr r))))))
          (fun r => n (Sum.inl (Sum.inr (Sum.inl r))),
            Finsupp.equivFunOnFinite.symm fun i => (n (Sum.inr (Sum.inr i)) : ℤ),
            fun r => n (Sum.inl (Sum.inr (Sum.inr r)))) := by
  obtain ⟨f, hf, hrepr⟩ := (isQHolonomicOperator_iff_of_basis C w b hb A).1 h
  have h1 := hf.isQHolonomic_natRestrictMixed injective_pow_val_v_sq
  refine (congrArg (IsQHolonomic _) (funext fun n => ?_)).mp h1
  rw [hrepr]
  refine congrArg f (Prod.ext (funext fun s => ?_) (funext fun s => ?_))
  · rcases s with (r | r) | (r | r) <;> rfl
  · rcases s with i | i <;> rfl

/-- The zero operator is `q`-holonomic, for every word. -/
theorem isQHolonomicOperator_zero : Uq.IsQHolonomicOperator C w 0 :=
  ⟨0, isQHolonomicMixed_zero _ injective_pow_mk0_X_mul_self, fun σ => ⟨by simp, by simp⟩⟩

/-- The identity is `q`-holonomic, for every word: its matrix is `1` at the pairs `(σ, σ)` and
`0` elsewhere. -/
theorem isQHolonomicOperator_id : Uq.IsQHolonomicOperator C w LinearMap.id :=
  Uq.isQHolonomicOperator_of_forall_apply_eq (d := 0) (isAff_const 0) fun σ => by simp

end Basis

section SlTwo

/-- The identity of `U_v(𝔰𝔩₂)` is `q`-holonomic for the basis `F^n K_j E^m`. -/
theorem isQHolonomicOperator_id_typeA_one :
    Uq.IsQHolonomicOperator (CartanDatum.typeA 1) [0] LinearMap.id :=
  isQHolonomicOperator_id _ _

/-- **The left multiplication by `F` on `U_v(𝔰𝔩₂)`.**  It sends `F^n K_j E^m` to
`F^(n + 1) K_j E^m`, and it is `q`-holonomic for the basis `F^n K_j E^m`. -/
theorem isQHolonomicOperator_mulLeft_F :
    Uq.IsQHolonomicOperator (CartanDatum.typeA 1) [0]
      (LinearMap.mulLeft (RatFunc ℚ)
        (Uq.F (RatFunc ℚ) v (RootDatum.rootLattice (CartanDatum.typeA 1)) 0)) := by
  refine Uq.isQHolonomicOperator_of_forall_apply_eq (d := (fun _ => 1, 0, 0)) (isAff_const 0)
    fun σ => ?_
  obtain ⟨n, j, m⟩ := σ
  rw [LinearMap.mulLeft_apply, Prod.mk_add_mk, Prod.mk_add_mk,
    PBWElementSanity.pbwElement_singleton, PBWElementSanity.pbwElement_singleton]
  simp [pow_succ', mul_assoc]

/-- In `U_v(𝔰𝔩₂)` the generator `K` commutes with the powers of `F` up to powers of `v`:
`K F^n = v ^ (-2 n) F^n K`. -/
theorem K_mul_F_pow (n : ℕ) :
    Uq.K (RatFunc ℚ) v (RootDatum.rootLattice (CartanDatum.typeA 1)) (Finsupp.single 0 1) *
        Uq.F (RatFunc ℚ) v (RootDatum.rootLattice (CartanDatum.typeA 1)) 0 ^ n =
      ((v ^ (-2 * (n : ℤ)) : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
        (Uq.F (RatFunc ℚ) v (RootDatum.rootLattice (CartanDatum.typeA 1)) 0 ^ n *
          Uq.K (RatFunc ℚ) v (RootDatum.rootLattice (CartanDatum.typeA 1))
            (Finsupp.single 0 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := Uq.K_single_mul_F (k := RatFunc ℚ) (q := v) (C := CartanDatum.typeA 1) 0 0 1
    rw [(CartanDatum.typeA 1).cartan_diag] at h
    have hd : v ^ (CartanDatum.typeA 1).d 0 = v := pow_one v
    rw [hd] at h
    rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, h, mul_smul_comm, smul_smul,
      ← Units.val_mul, ← zpow_add, ← mul_assoc]
    congr 3
    push_cast
    ring

/-- **The left multiplication by `K` on `U_v(𝔰𝔩₂)`.**  It sends `F^n K_j E^m` to
`v ^ (-2 n) F^n K_(j + α) E^m`, and it is `q`-holonomic for the basis `F^n K_j E^m`. -/
theorem isQHolonomicOperator_mulLeft_K :
    Uq.IsQHolonomicOperator (CartanDatum.typeA 1) [0]
      (LinearMap.mulLeft (RatFunc ℚ)
        (Uq.K (RatFunc ℚ) v (RootDatum.rootLattice (CartanDatum.typeA 1))
          (Finsupp.single 0 1))) := by
  refine Uq.isQHolonomicOperator_of_forall_apply_eq (d := (0, Finsupp.single 0 1, 0))
    (g := fun y => -2 * y (Sum.inl (Sum.inl (Sum.inl 0)))) ((isAff_coord _).const_mul (-2))
    fun σ => ?_
  obtain ⟨n, j, m⟩ := σ
  rw [LinearMap.mulLeft_apply, Prod.mk_add_mk, Prod.mk_add_mk,
    PBWElementSanity.pbwElement_singleton, PBWElementSanity.pbwElement_singleton, ← mul_assoc,
    ← mul_assoc, K_mul_F_pow, smul_mul_assoc, smul_mul_assoc, mul_assoc (Uq.F _ _ _ _ ^ _),
    Uq.K_mul_K, add_comm (Finsupp.single 0 1) j]
  simp [Uq.mixedCoord_pbwCoordinates]

/-- **An operator that is not `q`-holonomic.**  A linear operator of `U_v(𝔰𝔩₂)` that keeps the
basis vector `F^n K_j E^m` when `n` is a power of two and kills it otherwise is not
`q`-holonomic: its matrix is diagonal, with entries the values at `n` of the indicator function
of the powers of two, which satisfies no recursion relation. -/
theorem not_isQHolonomicOperator_of_apply_eq_indicator
    (A : Module.End (RatFunc ℚ)
      (Uq (RatFunc ℚ) v (RootDatum.rootLattice (CartanDatum.typeA 1))))
    (hA : ∀ (n : Fin 1 → ℕ) (j : Fin 1 →₀ ℤ) (m : Fin 1 → ℕ),
      A (Uq.pbwElement (CartanDatum.typeA 1) [0] (n, j, m)) =
        Set.indicator {N : ℕ | ∃ k : ℕ, N = 2 ^ k} (fun _ => (1 : RatFunc ℚ)) (n 0) •
          Uq.pbwElement (CartanDatum.typeA 1) [0] (n, j, m)) :
    ¬ Uq.IsQHolonomicOperator (CartanDatum.typeA 1) [0] A := by
  obtain ⟨b, hb⟩ := Uq.exists_basis_pbwElement_typeA_one
  refine Uq.not_isQHolonomicOperator_of_apply_eq_indicator b hb fun σ => ?_
  rw [hb]
  exact hA σ.1 σ.2.1 σ.2.2

/-- Such an operator exists: there is a linear operator of `U_v(𝔰𝔩₂)` that keeps `F^n K_j E^m`
when `n` is a power of two and kills it otherwise, and it is not `q`-holonomic. -/
theorem exists_apply_eq_indicator_and_not_isQHolonomicOperator :
    ∃ A : Module.End (RatFunc ℚ)
        (Uq (RatFunc ℚ) v (RootDatum.rootLattice (CartanDatum.typeA 1))),
      (∀ (n : Fin 1 → ℕ) (j : Fin 1 →₀ ℤ) (m : Fin 1 → ℕ),
        A (Uq.pbwElement (CartanDatum.typeA 1) [0] (n, j, m)) =
          Set.indicator {N : ℕ | ∃ k : ℕ, N = 2 ^ k} (fun _ => (1 : RatFunc ℚ)) (n 0) •
            Uq.pbwElement (CartanDatum.typeA 1) [0] (n, j, m)) ∧
        ¬ Uq.IsQHolonomicOperator (CartanDatum.typeA 1) [0] A := by
  obtain ⟨b, hb⟩ := Uq.exists_basis_pbwElement_typeA_one
  have hA : ∀ (n : Fin 1 → ℕ) (j : Fin 1 →₀ ℤ) (m : Fin 1 → ℕ),
      b.constr ℚ (fun σ => Set.indicator {N : ℕ | ∃ k : ℕ, N = 2 ^ k}
        (fun _ => (1 : RatFunc ℚ)) (σ.1 0) • b σ)
          (Uq.pbwElement (CartanDatum.typeA 1) [0] (n, j, m)) =
        Set.indicator {N : ℕ | ∃ k : ℕ, N = 2 ^ k} (fun _ => (1 : RatFunc ℚ)) (n 0) •
          Uq.pbwElement (CartanDatum.typeA 1) [0] (n, j, m) := by
    intro n j m
    rw [← hb, Module.Basis.constr_basis]
  exact ⟨_, hA, not_isQHolonomicOperator_of_apply_eq_indicator _ hA⟩

end SlTwo

end QHolonomicOperatorSanity

end QuantumGroup
