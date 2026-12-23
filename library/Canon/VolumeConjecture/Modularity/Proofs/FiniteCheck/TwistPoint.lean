/-
Points modulo a number at which the twist of a cusp is evaluated in kernel arithmetic.
-/
import Canon.VolumeConjecture.Modularity.Proofs.FiniteCheck.TwistTables
import Canon.VolumeConjecture.Modularity.Proofs.Twist.Reduction
import Canon.VolumeConjecture.Modularity.Proofs.Twist.SaddleSimpleRoots
import Mathlib.NumberTheory.Basic
import Mathlib.Algebra.Field.ZMod

/-!
# The twist at a point modulo a number

A point is a level `c`, a modulus `l`, a residue `u` of the saddle, a residue of a primitive root
and residues `θ i` with `θ i ^ c` the fractions in `u`, a simple root modulo the number.  The
factors of the summands of `cuspTwist` are tables at the point, up to non-zero constants; a value
prime to `l` made of them shows that
the twist of level `c` does not vanish at the saddle in `ℂ`.

## Main definitions

* `VolumeConjecture.ModularityAux.TwistCheck.TwistPoint`, `isValidPoint`, `IsPointIn`.
* `VolumeConjecture.ModularityAux.TwistCheck.TwistPoint.chirpTable`, `symbolAt`, `invSymbolAt`: the
  factors.

## Main results

* `VolumeConjecture.ModularityAux.TwistCheck.twistSummand_eq`: a summand by its factors.
* `VolumeConjecture.ModularityAux.TwistCheck.cuspTwist_ne_zero_of_points`: the criterion.
-/

open Finset Polynomial VolumeConjecture.Expansion

namespace VolumeConjecture.ModularityAux.TwistCheck

/-- A point modulo a number. -/
structure TwistPoint where
  /-- The level. -/
  level : ℕ
  /-- The modulus. -/
  modulus : ℕ
  /-- The residue of the root of the saddle polynomial. -/
  root : ℕ
  /-- The residue of the root of unity. -/
  zeta : ℕ
  /-- The residues of the deformation. -/
  theta : List ℕ

/-- Half of `x (x - 1)`. -/
def halfProd (x : ℤ) : ℤ :=
  x * (x - 1) / 2

theorem two_mul_halfProd (x : ℤ) : 2 * halfProd x = x * (x - 1) :=
  Int.mul_ediv_cancel' (Int.even_mul_pred_self x).two_dvd

theorem halfProd_add (x y : ℤ) : halfProd (x + y) = halfProd x + halfProd y + x * y := by
  linarith [two_mul_halfProd (x + y), two_mul_halfProd x, two_mul_halfProd y,
    show (x + y) * (x + y - 1) = x * (x - 1) + y * (y - 1) + 2 * (x * y) by ring]

namespace TwistPoint

variable (t : TwistPoint)

/-- The table of the powers of the root of unity. -/
noncomputable def zetaTable : ℕ :=
  prefixTable t.modulus (fun v => v) t.zeta 1 t.level

/-- The exponent reduced modulo the level. -/
def reduced (e : ℤ) : ℕ :=
  (e % (t.level : ℤ)).toNat

/-- A table of `zetaTable` of the level `c` read at an exponent. -/
noncomputable def zetaPowFrom (c T e : ℕ) : ℕ :=
  place (Nat.sub (Nat.sub c 1) (Nat.mod e c)) T

/-- The residue of a natural power of the root of unity. -/
noncomputable def zetaPowNat (e : ℕ) : ℕ :=
  zetaPowFrom t.level t.zetaTable e

/-- The residue of a power of the root of unity. -/
noncomputable def zetaPow (e : ℤ) : ℕ :=
  t.zetaPowNat (t.reduced e)

/-- The residue of an inverse. -/
noncomputable def invRes (x : ℕ) : ℕ :=
  powRec t.modulus x (t.modulus - 2)

/-- The residue of an integral power. -/
noncomputable def zpowRes (x : ℕ) (e : ℤ) : ℕ :=
  Int.casesOn e (powRec t.modulus x) fun m => powRec t.modulus (t.invRes x) (m + 1)

/-- The residue of a monomial in the deformation. -/
noncomputable def monomialRes (e : List ℤ) : ℕ :=
  List.rec (motive := fun _ => List ℤ → ℕ) (fun _ => 1)
    (fun x _ ih e => List.casesOn e 1 fun k e => t.zpowRes x k * ih e % t.modulus) t.theta e

/-- The residue of a polynomial at the root. -/
noncomputable def evalRes (p : List ℤ) : ℕ :=
  List.rec 0 (fun a _ ih => ((a % (t.modulus : ℤ)).toNat + t.root * ih) % t.modulus) p

/-- The table of `a ^ i ζ ^ (k i (i - 1) / 2)`, for `i` below the level, at the places
`c - 1 - i`. -/
noncomputable def chirpTable (a : ℕ) (k : ℤ) : ℕ :=
  prefixTable t.modulus (fun v => v) a (t.zetaPow k) t.level

/-- The table of `chirpTable` over two periods, at the places `2 c - 1 - i`. -/
noncomputable def gaussTable (a : ℕ) (k : ℤ) : ℕ :=
  prefixTable t.modulus (fun v => v) a (t.zetaPow k) (2 * t.level)

/-- The table of the products of `1 - v` over the residues `v` of `u q ^ s`. -/
noncomputable def oneSubTable (u q n : ℕ) : ℕ :=
  withLit (Nat.add t.modulus 1) fun L => prefixTable t.modulus (fun v => Nat.sub L v) u q n

/-- The table of the symbol at `i - m c` for `i < n c`, up to a constant, at the places
`n c - 1 - i`. -/
noncomputable def symbolTable (w : ℕ) (lo : ℤ) (m n : ℕ) : ℕ :=
  t.oneSubTable (Nat.mul w (t.zetaPow (lo + 1 - m * t.level))) t.zeta (n * t.level)

/-- The table of the inverse symbol at `i - m c` for `i ≤ n c`, up to a constant, at the places
`i`. -/
noncomputable def invSymbolTable (w : ℕ) (lo : ℤ) (m n : ℕ) : ℕ :=
  t.oneSubTable (Nat.mul w (t.zetaPow (lo - m * t.level + n * t.level))) (t.zetaPow (-1))
    (n * t.level + 1)

/-- The predicate holds below `n`. -/
noncomputable def allBelow (f : ℕ → Bool) (n : ℕ) : Bool :=
  Nat.rec true (fun i b => f i && b) n

/-- The number is prime to the modulus. -/
def isUnitRes (x : ℕ) : Bool :=
  Nat.beq (Nat.gcd x t.modulus) 1

/-- The residue of a root of the relation, the values of the fractions and the monomials. -/
noncomputable def isValid (rel : List ℤ) (fracs : List (List ℤ × List ℤ))
    (monomials : List (List ℤ)) : Bool :=
  Nat.ble 1 t.level && Nat.ble 2 t.modulus &&
    Nat.ble (t.level * (t.modulus * t.modulus)) (2 ^ tableWidth) && Nat.ble t.level 4096 &&
    Nat.beq (powRec t.modulus t.zeta t.level) (1 % t.modulus) &&
    allBelow (fun d => bif Nat.beq (Nat.mod t.level d) 0 then
      t.isUnitRes (Nat.add (t.zetaPowNat d) (Nat.sub t.modulus 1)) else true) t.level &&
    Nat.beq (powRec t.modulus t.root rel.length) (t.evalRes rel) &&
    t.isUnitRes (rel.length * powRec t.modulus t.root (rel.length - 1) + t.modulus -
      t.evalRes (listDerivative rel)) &&
    Nat.beq t.theta.length fracs.length &&
    (t.theta.zip fracs).all (fun x => Nat.beq (x.1 * t.invRes x.1 % t.modulus) 1 &&
      t.isUnitRes (t.evalRes x.2.2) &&
      Nat.beq (powRec t.modulus x.1 t.level * t.evalRes x.2.2 % t.modulus) (t.evalRes x.2.1)) &&
    monomials.all fun e =>
      t.isUnitRes (powRec t.modulus (t.monomialRes e) t.level + t.modulus - 1)

/-- The residues of the point in a field where the modulus vanishes. -/
structure IsPointIn (F : Type*) [Field F] (n : ℕ) : Prop where
  modulus_eq_zero : (t.modulus : F) = 0
  modulus_pos : 2 ≤ t.modulus
  level_pos : 0 < t.level
  conv_width : t.level * (t.modulus * t.modulus) ≤ 2 ^ tableWidth
  primitive : IsPrimitiveRoot (t.zeta : F) t.level
  length_theta : t.theta.length = n
  mul_inv : ∀ x ∈ t.theta, x * t.invRes x % t.modulus = 1

/-- The deformation in a field. -/
def thetaIn (F : Type*) [Field F] {n : ℕ} (i : Fin n) : F :=
  (t.theta.getD i 0 : ℕ)

variable {t} {F : Type*} [Field F] {n : ℕ}

namespace IsPointIn

theorem width (h : t.IsPointIn F n) : t.modulus ≤ 2 ^ tableWidth :=
  ((Nat.le_mul_self _).trans (Nat.le_mul_of_pos_left _ h.level_pos)).trans h.conv_width

theorem pos (h : t.IsPointIn F n) : 0 < t.modulus :=
  zero_lt_two.trans_le h.modulus_pos

theorem zeta_ne_zero (h : t.IsPointIn F n) : (t.zeta : F) ≠ 0 :=
  h.primitive.ne_zero h.level_pos.ne'

theorem cast_zetaPowNat (h : t.IsPointIn F n) (e : ℕ) :
    (t.zetaPowNat e : F) = (t.zeta : F) ^ e := by
  rw [zetaPowNat, zetaPowFrom, zetaTable]
  refine (cast_place_prefixTable h.modulus_eq_zero h.pos h.width _ _ _
    (Nat.mod_lt e h.level_pos)).trans ?_
  simp only [cast_stepRes h.modulus_eq_zero, Nat.cast_one, one_pow, mul_one, prod_const, card_range]
  exact (pow_eq_pow_mod _ h.primitive.pow_eq_one).symm

theorem cast_zetaPow (h : t.IsPointIn F n) (e : ℤ) : (t.zetaPow e : F) = (t.zeta : F) ^ e := by
  have hc : (t.level : ℤ) ≠ 0 := Int.natCast_ne_zero.2 h.level_pos.ne'
  have h1 := Int.emod_nonneg e hc
  rw [zetaPow, h.cast_zetaPowNat, reduced, ← zpow_natCast, Int.toNat_of_nonneg h1]
  conv_rhs => rw [← Int.emod_add_mul_ediv e t.level, zpow_add₀ h.zeta_ne_zero, zpow_mul,
    zpow_natCast,
    h.primitive.pow_eq_one, one_zpow, mul_one]

theorem cast_invRes (h : t.IsPointIn F n) {x : ℕ} (hx : x ∈ t.theta) :
    (t.invRes x : F) = (x : F)⁻¹ := by
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← Nat.cast_mul, ← cast_mod h.modulus_eq_zero, h.mul_inv x hx, Nat.cast_one]

theorem cast_zpowRes (h : t.IsPointIn F n) {x : ℕ} (hx : x ∈ t.theta) {e : ℤ}
    (he : e.natAbs < 2 ^ 48) : (t.zpowRes x e : F) = (x : F) ^ e := by
  rcases e with m | m
  · exact (cast_powRec h.modulus_eq_zero x m (by simpa using he)).trans (zpow_natCast _ _).symm
  · refine (cast_powRec h.modulus_eq_zero _ (m + 1) (by simpa using he)).trans ?_
    rw [h.cast_invRes hx, inv_pow, zpow_negSucc]

/-- The residue of a monomial. -/
theorem cast_monomialRes (h : t.IsPointIn F n) (e : Fin n → ℤ) (he : ∀ i, (e i).natAbs < 2 ^ 48) :
    (t.monomialRes (List.ofFn e) : F) = ∏ i, t.thetaIn F i ^ e i := by
  have key : ∀ (l : List ℕ) (m : ℕ) (e : Fin m → ℤ), l.length = m → (∀ x ∈ l, x ∈ t.theta) →
      (∀ i, (e i).natAbs < 2 ^ 48) → ((List.rec (motive := fun _ => List ℤ → ℕ) (fun _ => 1)
        (fun x _ ih e => List.casesOn e 1 fun k e => t.zpowRes x k * ih e % t.modulus) l
          (List.ofFn e) : ℕ) : F) = ∏ i : Fin m, ((l.getD i 0 : ℕ) : F) ^ e i := by
    intro l
    induction l with
    | nil =>
      rintro m e rfl - -
      simp
    | cons x l ih =>
      rintro m e hm hmem hb
      obtain rfl : m = l.length + 1 := hm.symm
      rw [Fin.prod_univ_succ, List.ofFn_succ]
      refine (cast_mod h.modulus_eq_zero _).trans ((Nat.cast_mul _ _).trans ?_)
      rw [ih l.length (fun i => e i.succ) rfl (fun y hy => hmem y (List.mem_cons_of_mem _ hy))
        (fun i => hb _), h.cast_zpowRes (hmem x (List.mem_cons_self ..)) (hb _)]
      simp
  exact key t.theta n e h.length_theta (fun _ hx => hx) he

theorem cast_place_chirp (h : t.IsPointIn F n) (a : ℕ) (k : ℤ) {N i : ℕ} (hi : i < N) :
    (place (N - 1 - i) (prefixTable t.modulus (fun v => v) a (t.zetaPow k) N) : F) =
      (a : F) ^ i * (t.zeta : F) ^ (k * halfProd i) := by
  rw [cast_place_prefixTable h.modulus_eq_zero h.pos h.width _ _ _ hi]
  simp only [cast_stepRes h.modulus_eq_zero, h.cast_zetaPow]
  clear hi
  induction i with
  | zero => simp [halfProd]
  | succ i ih =>
    rw [prod_range_succ, ih, pow_succ, Nat.cast_succ, halfProd_add, show halfProd 1 = 0 from rfl,
      add_zero, mul_one, mul_add, zpow_add₀ h.zeta_ne_zero, zpow_mul (t.zeta : F) k i,
      zpow_natCast ((t.zeta : F) ^ k) i]
    ring

theorem cast_chirpTable (h : t.IsPointIn F n) (a : ℕ) (k : ℤ) {i : ℕ} (hi : i < t.level) :
    (place (t.level - 1 - i) (t.chirpTable a k) : F) =
      (a : F) ^ i * (t.zeta : F) ^ (k * halfProd i) :=
  h.cast_place_chirp a k hi

theorem cast_gaussTable (h : t.IsPointIn F n) (a : ℕ) (k : ℤ) {i : ℕ} (hi : i < 2 * t.level) :
    (place (2 * t.level - 1 - i) (t.gaussTable a k) : F) =
      (a : F) ^ i * (t.zeta : F) ^ (k * halfProd i) :=
  h.cast_place_chirp a k hi

theorem cast_place_oneSubTable (h : t.IsPointIn F n) (u q : ℕ) {N i : ℕ} (hi : i < N) :
    (place (N - 1 - i) (t.oneSubTable u q N) : F) =
      ∏ s ∈ range i, (1 - (u : F) * (q : F) ^ s) := by
  rw [oneSubTable, withLit_eq, cast_place_prefixTable h.modulus_eq_zero h.pos h.width _ _ _ hi]
  refine prod_congr rfl fun s _ => ?_
  change ((t.modulus + 1 - stepRes t.modulus u q s : ℕ) : F) = _
  rw [Nat.cast_sub ((stepRes_lt h.pos u q s).le.trans (Nat.le_add_right _ 1)), Nat.cast_add,
    cast_stepRes h.modulus_eq_zero, h.modulus_eq_zero]
  simp

theorem twistProduct_natCast (ζ w : F) (lo : ℤ) (r : ℕ) :
    twistProduct ζ w lo r = ∏ s ∈ range r, (1 - w * ζ ^ (lo + 1 + s)) := by
  simp [twistProduct]

/-- The table of a symbol. -/
theorem twistProduct_eq_symbolTable (h : t.IsPointIn F n) {w : ℕ} (hw : (w : F) ^ t.level ≠ 1)
    (lo : ℤ) (m n' : ℕ) {k i : ℕ} (hi : i < n' * t.level) :
    twistProduct (t.zeta : F) w lo (i - m * t.level) ^ (k : ℤ) =
      ((1 - (w : F) ^ t.level) ^ (-(m : ℤ))) ^ k *
        (place (n' * t.level - 1 - i) (t.symbolTable w lo m n') : F) ^ k := by
  rw [symbolTable]
  rw [zpow_natCast, ← mul_pow]
  congr 1
  rw [show (i : ℤ) - m * t.level = (t.level : ℤ) * -(m : ℤ) + i by ring,
    twistProduct_add h.primitive hw, twistProduct_mul_order h.primitive h.level_pos hw,
    twistProduct_natCast]
  rw [h.cast_place_oneSubTable _ _ hi]
  congr 1
  refine prod_congr rfl fun s _ => ?_
  rw [Nat.mul_eq, Nat.cast_mul, h.cast_zetaPow,
    mul_assoc, ← zpow_natCast (t.zeta : F) s, ← zpow_add₀ h.zeta_ne_zero]
  ring_nf

/-- The table of an inverse symbol. -/
theorem twistProduct_eq_invSymbolTable (h : t.IsPointIn F n) {w : ℕ} (hw : (w : F) ^ t.level ≠ 1)
    (lo : ℤ) (m m' : ℕ) {k i : ℕ} (hi : i ≤ (m + m') * t.level) :
    twistProduct (t.zeta : F) w lo (i - m * t.level) ^ (-(k : ℤ)) =
      ((1 - (w : F) ^ t.level) ^ (-(m' : ℤ))) ^ k *
        (place i (t.invSymbolTable w lo m (m + m')) : F) ^ k := by
  rw [invSymbolTable]
  rw [zpow_neg, zpow_natCast, ← inv_pow, ← mul_pow]
  congr 1
  have hT := h.cast_place_oneSubTable
    (Nat.mul w (t.zetaPow (lo - m * t.level + (m + m' : ℕ) * t.level))) (t.zetaPow (-1))
    (N := (m + m') * t.level + 1) (i := (m + m') * t.level - i) (by omega)
  rw [show (m + m') * t.level + 1 - 1 - ((m + m') * t.level - i) = i by omega] at hT
  rw [hT]
  have hsplit := twistProduct_add h.primitive hw lo ((i : ℤ) - m * t.level)
    (((m + m') * t.level - i : ℕ) : ℤ)
  rw [show (i : ℤ) - m * t.level + (((m + m') * t.level - i : ℕ) : ℤ) = (t.level : ℤ) * m' by
      rw [Nat.cast_sub hi]; push_cast; ring,
    twistProduct_mul_order h.primitive h.level_pos hw, twistProduct_natCast,
    ← prod_range_reflect] at hsplit
  exact inv_eq_of_mul_eq_one_right (by
      rw [← mul_assoc, mul_comm (twistProduct _ _ _ _), mul_assoc, show
        twistProduct (t.zeta : F) w lo (i - m * t.level) *
          ∏ s ∈ range ((m + m') * t.level - i),
            (1 - (Nat.mul w (t.zetaPow (lo - m * t.level + (m + m' : ℕ) * t.level)) : F) *
              (t.zetaPow (-1) : F) ^ s) =
          (1 - (w : F) ^ t.level) ^ (m' : ℤ) by
        rw [hsplit]
        congr 1
        refine prod_congr rfl fun s hs => ?_
        rw [mem_range] at hs
        rw [Nat.mul_eq, Nat.cast_mul,
          h.cast_zetaPow, h.cast_zetaPow, mul_assoc, ← zpow_natCast ((t.zeta : F) ^ (-1 : ℤ)) s,
          ← zpow_mul, ← zpow_add₀ h.zeta_ne_zero,
          show (((m + m') * t.level - i - 1 - s : ℕ) : ℤ) =
            (((m + m') * t.level : ℕ) : ℤ) - i - 1 - s by omega]
        push_cast
        ring_nf, zpow_neg, inv_mul_cancel₀ (zpow_ne_zero _ (sub_ne_zero.2 hw.symm))])

end IsPointIn

theorem IsPointIn.cast_evalRes (h : t.IsPointIn F n) (p : List ℤ) :
    (t.evalRes p : F) = aeval (t.root : F) (listPolynomial p) := by
  induction p with
  | nil => simp [evalRes, listPolynomial]
  | cons a p ih =>
    refine (cast_mod h.modulus_eq_zero _).trans ?_
    change (((a % (t.modulus : ℤ)).toNat + t.root * t.evalRes p : ℕ) : F) = _
    have ha : (((a % (t.modulus : ℤ)).toNat : ℕ) : F) = a := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _
        (Int.natCast_ne_zero.2 h.pos.ne'))]
      conv_rhs => rw [← Int.emod_add_mul_ediv a t.modulus]
      push_cast [h.modulus_eq_zero]
      simp
    rw [Nat.cast_add, Nat.cast_mul, ha, ih]
    simp [listPolynomial]

theorem allBelow_iff (f : ℕ → Bool) (m : ℕ) : allBelow f m = true ↔ ∀ d < m, f d = true := by
  induction m with
  | zero => simp [allBelow]
  | succ m ih =>
    show (f m && allBelow f m) = true ↔ _
    rw [Bool.and_eq_true, ih]
    exact ⟨fun ⟨h₁, h₂⟩ d hd => (Nat.lt_succ_iff_lt_or_eq.1 hd).elim (h₂ d) (· ▸ h₁),
      fun h => ⟨h m m.lt_succ_self, fun d hd => h d (hd.trans m.lt_succ_self)⟩⟩

theorem cast_ne_one_of_isUnitRes (hl0 : (t.modulus : F) = 0) (hpos : 0 < t.modulus) {x : ℕ}
    (h : t.isUnitRes (x + t.modulus - 1) = true) : (x : F) ≠ 1 := fun hx =>
  cast_ne_zero_of_gcd hl0 (Nat.eq_of_beq_eq_true h) (by
    rw [Nat.cast_sub (by omega), Nat.cast_add, hx, hl0, add_zero, Nat.cast_one, sub_self])

/-- What validity says in a field where the modulus vanishes. -/
theorem isValid_spec {rel : List ℤ} {frac : Fin n → List ℤ × List ℤ} {m : ℕ}
    {coeff : Fin m → Fin n → ℤ} (hcoeff : ∀ j i, (coeff j i).natAbs < 2 ^ 48)
    (hlen : rel.length < 2 ^ 48)
    (h : t.isValid rel (List.ofFn frac) (List.ofFn fun j => List.ofFn (coeff j)) = true)
    (hl0 : (t.modulus : F) = 0) :
    t.IsPointIn F n ∧ aeval (t.root : F) (relPolynomial rel) = 0 ∧
      aeval (t.root : F) (derivative (relPolynomial rel)) ≠ 0 ∧ ∀ i,
      t.thetaIn F i ≠ 0 ∧ aeval (t.root : F) (listPolynomial (frac i).2) ≠ 0 ∧
        t.thetaIn F i ^ t.level * aeval (t.root : F) (listPolynomial (frac i).2) =
          aeval (t.root : F) (listPolynomial (frac i).1) ∧
        ∀ j, (∏ l, t.thetaIn F l ^ coeff j l) ^ t.level ≠ 1 := by
  simp only [isValid, Bool.and_eq_true, allBelow_iff, List.all_eq_true, Nat.ble_eq,
    List.length_ofFn] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h7'⟩, h8⟩, h9⟩, h10⟩ := h
  have hle : t.level < 2 ^ 48 := h4.trans_lt (by norm_num)
  have hcz : (t.zeta : F) ^ t.level = 1 := by
    rw [← cast_powRec hl0 _ _ hle, Nat.eq_of_beq_eq_true h5, cast_mod hl0, Nat.cast_one]
  have hlW : t.modulus ≤ 2 ^ tableWidth :=
    ((Nat.le_mul_self _).trans (Nat.le_mul_of_pos_left _ h1)).trans h3
  have hprim : IsPrimitiveRoot (t.zeta : F) t.level := by
    refine IsPrimitiveRoot.iff_orderOf.2 ?_
    have hdvd := orderOf_dvd_of_pow_eq_one hcz
    refine (Nat.le_of_dvd h1 hdvd).antisymm (le_of_not_gt fun hlt => ?_)
    have h := h6 _ hlt
    rw [show Nat.mod t.level (orderOf (t.zeta : F)) = 0 from Nat.mod_eq_zero_of_dvd hdvd] at h
    have h' : t.isUnitRes (t.zetaPowNat (orderOf (t.zeta : F)) + t.modulus - 1) = true := by
      rw [Nat.add_sub_assoc (by omega)]
      exact h
    refine cast_ne_one_of_isUnitRes hl0 (by omega) h' ?_
    rw [zetaPowNat, zetaPowFrom, zetaTable,
      show Nat.mod (orderOf (t.zeta : F)) t.level = orderOf (t.zeta : F) from Nat.mod_eq_of_lt hlt,
      show (place (Nat.sub (Nat.sub t.level 1) (orderOf (t.zeta : F)))
          (prefixTable t.modulus (fun v => v) t.zeta 1 t.level) : F) = _ from
        cast_place_prefixTable hl0 (by omega) hlW _ _ _ hlt]
    simp [cast_stepRes hl0, pow_orderOf_eq_one]
  have hth : t.theta.length = n := Nat.eq_of_beq_eq_true h8
  have hzip : ∀ i : Fin n, (t.theta.getD i 0, frac i) ∈ t.theta.zip (List.ofFn frac) := fun i => by
    refine List.mem_iff_getElem.2 ⟨i, by simp [hth], ?_⟩
    simp [List.getElem?_eq_getElem (hth.symm ▸ i.2 : (i : ℕ) < t.theta.length)]
  have hp : t.IsPointIn F n := ⟨hl0, h2, h1, h3, hprim, hth, fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
    have h := h9 _ (hzip ⟨i, hth ▸ hi⟩)
    simp only [List.getD_eq_getElem _ _ hi] at h
    exact Nat.eq_of_beq_eq_true h.1.1⟩
  refine ⟨hp, ?_, fun hd => cast_ne_zero_of_gcd hl0 (Nat.eq_of_beq_eq_true h7') ?_, fun i => ?_⟩
  · rw [relPolynomial, map_sub, map_pow, aeval_X, sub_eq_zero, ← hp.cast_evalRes,
      ← cast_powRec hl0 _ _ hlen, Nat.eq_of_beq_eq_true h7]
  · have hle : t.evalRes (listDerivative rel) ≤ t.modulus := by
      cases listDerivative rel with
      | nil => exact Nat.zero_le _
      | cons a l => exact (Nat.mod_lt _ hp.pos).le
    rw [Nat.cast_sub (by omega), Nat.cast_add, hl0, add_zero, Nat.cast_mul,
      cast_powRec hl0 _ _ (by omega), hp.cast_evalRes, listPolynomial_listDerivative]
    simpa [relPolynomial, derivative_X_pow] using hd
  have h := h9 _ (hzip i)
  obtain ⟨⟨ha, hb⟩, hc⟩ := h
  refine ⟨fun h0 => one_ne_zero (α := F) ?_, ?_, ?_, fun j => ?_⟩
  · rw [← Nat.cast_one, ← Nat.eq_of_beq_eq_true ha, cast_mod hl0, Nat.cast_mul]
    exact mul_eq_zero_of_left h0 _
  · rw [← hp.cast_evalRes]
    exact cast_ne_zero_of_gcd hl0 (Nat.eq_of_beq_eq_true hb)
  · rw [← hp.cast_evalRes, ← hp.cast_evalRes, ← Nat.eq_of_beq_eq_true hc, cast_mod hl0,
      Nat.cast_mul, cast_powRec hl0 _ _ hle]
    rfl
  · have h := cast_ne_one_of_isUnitRes hl0 hp.pos (h10 _ (List.mem_ofFn.2 ⟨j, rfl⟩))
    rwa [cast_powRec hl0 _ _ hle, hp.cast_monomialRes _ (hcoeff j)] at h

end TwistPoint

/-! ### The criterion -/

variable {n : ℕ} (D : DilogData n)

/-- The base of the chirp of the index `l` in a summand. -/
noncomputable def nodeBase {F : Type*} [Field F] (ζ : F) (θ : Fin n → F) (l : Fin n) : F :=
  (-1) ^ signExponent D (Pi.single l 1) * ζ ^ powerExponent D (Pi.single l 1) *
    ∏ i, θ i ^ slopeExponent D (Pi.single l 1) i

/-- The part of the exponent of the root that mixes the indices. -/
def mixedExponent (σ : Fin n → ℤ) : ℤ :=
  powerExponent D σ - ∑ l, (powerExponent D (Pi.single l 1) * σ l +
    slopeExponent D (Pi.single l 1) l * halfProd (σ l))

variable {D}

/-- **A summand by its factors.** -/
theorem twistSummand_eq (hD : HasRootPhase D) {F : Type*} [Field F] {ζ : F} (hζ : ζ ≠ 0)
    {θ : Fin n → F} (hθ : ∀ i, θ i ≠ 0) (σ : Fin n → ℕ) :
    twistSummand D ζ θ (fun i => (σ i : ℤ)) = ζ ^ mixedExponent D (fun i => (σ i : ℤ)) *
      (∏ l, nodeBase D ζ θ l ^ σ l *
        ζ ^ (slopeExponent D (Pi.single l 1) l * halfProd (σ l))) *
      ∏ j, twistProduct ζ (∏ i, θ i ^ (D.term j).coeff i) (D.term j).offset
        (∑ i, (D.term j).coeff i * (σ i : ℤ)) ^ (D.term j).sign := by
  have hs : signExponent D (fun i => (σ i : ℤ)) =
      ∑ l, signExponent D (Pi.single l 1) * σ l := by
    apply Int.cast_injective (α := ℚ)
    simp only [Int.cast_sum, Int.cast_mul, (hD _).2, Pi.single_apply, Int.cast_ite, Int.cast_one,
      Int.cast_zero, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true, mul_sum,
      mul_assoc]
  have hm : ∀ i, slopeExponent D (fun i => (σ i : ℤ)) i =
      ∑ l, slopeExponent D (Pi.single l 1) i * σ l := fun i => by
    apply Int.cast_injective (α := ℚ)
    simp [slopeExponent_cast hD, Pi.single_apply]
  have hp : powerExponent D (fun i => (σ i : ℤ)) = mixedExponent D (fun i => (σ i : ℤ)) +
      ∑ l, (powerExponent D (Pi.single l 1) * σ l +
        slopeExponent D (Pi.single l 1) l * halfProd (σ l)) := by
    rw [mixedExponent, sub_add_cancel]
  have hθs : ∀ (i : Fin n) (f : Fin n → ℤ), θ i ^ (∑ l, f l) = ∏ l, θ i ^ f l := fun i f =>
    zpow_finsetSum (hθ i) _ f
  have hnb : ∀ l, nodeBase D ζ θ l ^ σ l = (-1) ^ (signExponent D (Pi.single l 1) * σ l) *
      ζ ^ (powerExponent D (Pi.single l 1) * σ l) *
        ∏ i, θ i ^ (slopeExponent D (Pi.single l 1) i * σ l) := fun l => by
    simp only [nodeBase, zpow_mul, zpow_natCast, prod_pow, mul_pow]
  simp only [twistSummand, hs, hm, hp, zpow_add₀ hζ, zpow_finsetSum hζ, hθs, hnb,
    zpow_finsetSum (neg_ne_zero.2 one_ne_zero : (-1 : F) ≠ 0), prod_mul_distrib]
  rw [prod_comm (f := fun i l => θ i ^ _)]
  ring

/-- A sum over a cube of residues by its first coordinate. -/
theorem sum_piFinset_range_succ {M : Type*} [AddCommMonoid M] (c k : ℕ)
    (f : (Fin (k + 1) → ℕ) → M) :
    ∑ σ ∈ Fintype.piFinset (fun _ : Fin (k + 1) => range c), f σ =
      ∑ a ∈ range c, ∑ σ ∈ Fintype.piFinset (fun _ : Fin k => range c), f (Fin.cons a σ) := by
  rw [← sum_product']
  refine (sum_nbij' (fun x => Fin.cons x.1 x.2) (fun σ => (σ 0, Fin.tail σ)) ?_ ?_ ?_ ?_ ?_).symm
  · intro x hx
    simp only [mem_product, Fintype.mem_piFinset] at hx ⊢
    exact Fin.cases hx.1 hx.2
  · intro σ hσ
    simp only [mem_product, Fintype.mem_piFinset] at hσ ⊢
    exact ⟨hσ 0, fun i => hσ i.succ⟩
  · exact fun x _ => by simp
  · exact fun σ _ => Fin.cons_self_tail σ
  · exact fun x _ => rfl

theorem sum_piFinset_range_zero {M : Type*} [AddCommMonoid M] (c : ℕ) (f : (Fin 0 → ℕ) → M) :
    ∑ σ ∈ Fintype.piFinset (fun _ : Fin 0 => range c), f σ = f ![] := by
  rw [show Fintype.piFinset (fun _ : Fin 0 => range c) = {![]} from
    eq_singleton_iff_unique_mem.2 ⟨Fintype.mem_piFinset.2 fun i => i.elim0, fun σ _ =>
      Subsingleton.elim _ _⟩, sum_singleton]

/-- A check of a list by a check of its first `k` members and one of the others; each then has a
kernel evaluation, and a cache, of its own. -/
theorem all_of_take_drop {α : Type*} {l : List α} {p : α → Bool} (k : ℕ)
    (h₁ : (l.take k).all p = true) (h₂ : (l.drop k).all p = true) : l.all p = true := by
  rw [← List.take_append_drop k l, List.all_append, h₁, h₂, Bool.and_self]

/-- **The criterion.** A value prime to the modulus at a valid point of each level of a range
shows that the twist does not vanish at the cusps of these levels at an algebraic saddle. -/
theorem cuspTwist_ne_zero_of_points {rel : List ℤ} (hlen : rel.length < 2 ^ 48)
    {frac : Fin n → List ℤ × List ℤ} {z : Fin n → ℂ}
    (hz : IsAlgebraicSaddle D (relPolynomial rel) (fun i => listPolynomial (frac i).1)
      (fun i => listPolynomial (frac i).2) z)
    (hcoeff : ∀ j i, ((D.term j).coeff i).natAbs < 2 ^ 48) (value : TwistPoint → ℕ)
    (hvalue : ∀ {F : Type} [Field F] (t : TwistPoint), t.IsPointIn F n →
      (∀ i : Fin n, t.thetaIn F i ≠ 0) →
      (∀ j, (∏ i, t.thetaIn F i ^ (D.term j).coeff i) ^ t.level ≠ 1) →
      ∃ K : F, K ≠ 0 ∧ cuspTwist D t.level (t.zeta : F) (t.thetaIn F) = K * value t)
    {points : List TwistPoint} {a₀ m : ℕ}
    (hlevels : points.map TwistPoint.level = List.range' a₀ m)
    (hcheck : points.all (fun t => t.isValid rel (List.ofFn frac)
        (List.ofFn fun j => List.ofFn (D.term j).coeff) && t.isUnitRes (value t)) = true)
    {a : ℤ} {c : ℕ} (hac : a₀ ≤ c) (hcm : c < a₀ + m) (hcop : IsCoprime a c) :
    cuspTwist D c (Complex.exp (-(2 * Real.pi * Complex.I * a / c)))
      (fun i => Complex.exp (2 * Real.pi * Complex.I * z i / c)) ≠ 0 := by
  have hmem : c ∈ points.map TwistPoint.level := hlevels ▸ List.mem_range'_1.2 ⟨hac, hcm⟩
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hmem
  have h := List.all_eq_true.1 hcheck t ht
  rw [Bool.and_eq_true] at h
  have h2 : 2 ≤ t.modulus := by
    have := h.1
    simp only [TwistPoint.isValid, Bool.and_eq_true, Nat.ble_eq] at this
    omega
  have : Fact t.modulus.minFac.Prime := ⟨Nat.minFac_prime (by omega)⟩
  have hl0 : (t.modulus : ZMod t.modulus.minFac) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).2 t.modulus.minFac_dvd
  obtain ⟨hp, hroot, hsimple, hi⟩ := TwistPoint.isValid_spec hcoeff hlen h.1 hl0
  have hn : ∀ j, (∏ i, t.thetaIn (ZMod t.modulus.minFac) i ^ (D.term j).coeff i) ^ t.level ≠ 1 :=
    fun j h0 => by
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · exact hz.symbol_ne_one j (by rw [exp_two_pi_I_arg]; simp)
    · exact (hi ⟨0, hn0⟩).2.2.2 j h0
  obtain ⟨K, hK, hval⟩ := hvalue t hp (fun i => (hi i).1) hn
  refine cuspTwist_saddle_ne_zero_of_modular hz hp.level_pos hcop
    (r := (t.root : ZMod t.modulus.minFac)) (η := (t.zeta : ZMod t.modulus.minFac))
    (t := t.thetaIn (ZMod t.modulus.minFac)) ⟨hroot, hp.level_pos, hp.primitive,
      fun i => (hi i).2.1,
      fun i => eq_div_of_mul_eq (hi i).2.1 (hi i).2.2.1⟩ hsimple (fun i => (hi i).1)
    (fun j => monomial_pow (D.term j) (t.thetaIn (ZMod t.modulus.minFac)) t.level ▸ hn j) ?_
  rw [hval]
  exact mul_ne_zero hK (cast_ne_zero_of_gcd hl0 (Nat.eq_of_beq_eq_true h.2))

end VolumeConjecture.ModularityAux.TwistCheck
