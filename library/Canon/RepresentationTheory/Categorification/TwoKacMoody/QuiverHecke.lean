import Canon.RepresentationTheory.Categorification.TwoKacMoody.RootDatum
import Canon.RepresentationTheory.Categorification.TwoKacMoody.QuantumGroup

noncomputable section

open MvPolynomial FreeAlgebra

universe v

namespace QuiverHecke

variable {k : Type*} [CommRing k] {I : Type*} {n : ℕ}

/-- The generators of the presentation of `H_n(Q)`: one formal symbol for each idempotent `1_ν`,
each dot `x_{a,ν}` and each crossing `τ_{i,ν}`, where `ν` is a sequence of `n` colours, `a` one of
the `n` strands and `i` one of the `n - 1` pairs of neighbouring strands. The elements they name
are `Hull.gen`; the idempotents at both ends of `x_{a,ν}` and `τ_{i,ν}` are relations in `Rel`.

See more: rouquier-2-kac-moody p.23
See more: webster-knot-invariants-higher-rep p.11
See more: rouquier-2-kac-moody p.23
Convention: strands and crossings are counted from `0`, so `i` stands for the strands `i` and `i + 1`; for `n ≤ 1` there is no crossing. -/
inductive Gen (I : Type*) (n : ℕ)
  | /-- `1_ν`. -/ idem (ν : Fin n → I)
  | /-- `x_{a,ν}`. -/ dot (a : Fin n) (ν : Fin n → I)
  | /-- `τ_{i,ν}`. -/ cross (i : Fin (n - 1)) (ν : Fin n → I)

/-- Left strand `i` of crossing `i`. See more: Rouquier, *2-Kac–Moody algebras*, §3.2.1.
See more: Webster, *Knot invariants*, Def. 2.6. Catalogue: qt-def-khovanov-lauda-rouquier-algebra. -/
def lft (i : Fin (n - 1)) : Fin n := ⟨i, by have := i.2; omega⟩

/-- Right strand `i + 1` of crossing `i`. See more: Rouquier, *2-Kac–Moody algebras*, §3.2.1.
See more: Webster, *Knot invariants*, Def. 2.6. Catalogue: qt-def-khovanov-lauda-rouquier-algebra. -/
def rgt (i : Fin (n - 1)) : Fin n := ⟨i + 1, by have := i.2; omega⟩

/-- The transposition `s_i = (i, i+1)`. See more: Rouquier, *2-Kac–Moody algebras*, §3.2.1.
See more: Webster, *Knot invariants*, Def. 2.6. Catalogue: qt-def-khovanov-lauda-rouquier-algebra. -/
def sw (i : Fin (n - 1)) : Equiv.Perm (Fin n) := Equiv.swap (lft i) (rgt i)

/-- `f(y) e = Σ_s c_s y_0^{s_0} ⋯ y_{m-1}^{s_{m-1}} e`.
See more: Rouquier, *2-Kac–Moody algebras*, §3.2.1. See more: Webster, *Knot invariants*, Def. 2.6.
Catalogue: qt-def-khovanov-lauda-rouquier-algebra. -/
def evalMul {A : Type*} [Ring A] [Algebra k A] {m : ℕ} (f : MvPolynomial (Fin m) k)
    (y : Fin m → A) (e : A) : A :=
  ∑ s ∈ f.support, f.coeff s • ((List.ofFn fun j => y j ^ s j).prod * e)

/-- `(x₂ - x₀)⁻¹ (f(x₂, x₁) - f(x₀, x₁)) e = Σ_s c_s Σ_{p < s₀} x₀^p x₂^{s₀-1-p} x₁^{s₁} e`.
See more: Rouquier, *2-Kac–Moody algebras*, §3.2.1. See more: Webster, *Knot invariants*, Def. 2.6.
Catalogue: qt-def-khovanov-lauda-rouquier-algebra. -/
def braidRHS {A : Type*} [Ring A] [Algebra k A] (f : MvPolynomial (Fin 2) k) (x₀ x₁ x₂ e : A) :
    A :=
  ∑ s ∈ f.support, ∑ p ∈ Finset.range (s 0),
    f.coeff s • (x₀ ^ p * x₂ ^ (s 0 - 1 - p) * x₁ ^ s 1 * e)

open scoped Classical in
/-- The defining relations of `H_n(Q)`. Rouquier states these relations under his assumptions
on `Q` (p. 23). Here `Q` is any matrix, which is more general.
See more: Rouquier, *2-Kac–Moody algebras*, §3.2.1.
See more: Webster, *Knot invariants*, Def. 2.6. Catalogue: qt-def-khovanov-lauda-rouquier-algebra. -/
inductive Rel (Q : Matrix I I (MvPolynomial (Fin 2) k)) :
    FreeAlgebra k (Gen I n) → FreeAlgebra k (Gen I n) → Prop
  | /-- `1_ν 1_ν' = δ 1_ν`. -/ idem (ν ν' : Fin n → I) : Rel Q (ι k (.idem ν) * ι k (.idem ν'))
      (if ν = ν' then ι k (.idem ν) else 0)
  | /-- `x_{a,ν} = 1_ν x_{a,ν} 1_ν`. -/ dot (a ν) : Rel Q (ι k (.dot a ν))
      (ι k (.idem ν) * ι k (.dot a ν) * ι k (.idem ν))
  | /-- `τ_{i,ν} = 1_{s_i ν} τ_{i,ν} 1_ν`. -/ cross (i ν) : Rel Q (ι k (.cross i ν))
      (ι k (.idem (ν ∘ sw i)) * ι k (.cross i ν) * ι k (.idem ν))
  | /-- Dots commute. -/ dot_comm (a b ν) : Rel Q (ι k (.dot a ν) * ι k (.dot b ν))
      (ι k (.dot b ν) * ι k (.dot a ν))
  | /-- `τ_{i,s_i ν} τ_{i,ν} = Q_{ν_i ν_{i+1}}(x_i, x_{i+1}) 1_ν`. -/ quad (i ν) :
      Rel Q (ι k (.cross i (ν ∘ sw i)) * ι k (.cross i ν)) (evalMul (Q (ν (lft i)) (ν (rgt i)))
        ![ι k (.dot (lft i) ν), ι k (.dot (rgt i) ν)] (ι k (.idem ν)))
  | /-- Distant crossings commute. -/ far (i j ν) (h : i.1 + 1 < j.1 ∨ j.1 + 1 < i.1) : Rel Q
      (ι k (.cross i (ν ∘ sw j)) * ι k (.cross j ν)) (ι k (.cross j (ν ∘ sw i)) * ι k (.cross i ν))
  | /-- The deformed braid relation. -/ braid (i j ν) (h : j.1 = i.1 + 1) : Rel Q
      (ι k (.cross j (ν ∘ sw j ∘ sw i)) * ι k (.cross i (ν ∘ sw j)) * ι k (.cross j ν) -
        ι k (.cross i (ν ∘ sw i ∘ sw j)) * ι k (.cross j (ν ∘ sw i)) * ι k (.cross i ν))
      (if ν (lft i) = ν (rgt j) then braidRHS (Q (ν (lft i)) (ν (rgt i))) (ι k (.dot (lft i) ν))
        (ι k (.dot (rgt i) ν)) (ι k (.dot (rgt j) ν)) (ι k (.idem ν)) else 0)
  | /-- `τ_{i,ν} x_{a,ν} - x_{s_i a, s_i ν} τ_{i,ν} = ∓1_ν` (`a = i, i+1`, `ν_i = ν_{i+1}`),
    else `0`. -/
    mixed (i a ν) : Rel Q (ι k (.cross i ν) * ι k (.dot a ν) - ι k (.dot (sw i a) (ν ∘ sw i)) *
      ι k (.cross i ν)) (if ν (lft i) = ν (rgt i) then (if a = lft i then -ι k (.idem ν) else
        if a = rgt i then ι k (.idem ν) else 0) else 0)

/-- The algebra with a unit that has the generators and relations of `H_n(Q)`, divided by the
two-sided ideal of a set `R`. For `R = ∅` it is `H_n(Q)` with a unit adjoined, and `H_n(Q)` is the
subalgebra without unit that the generators generate (`algebra`). A non-empty `R` gives the
quotients of `H_n(Q)`, such as the cyclotomic ones, in the same way.

See more: rouquier-2-kac-moody p.23
See more: webster-knot-invariants-higher-rep p.11
See more: rouquier-2-kac-moody p.23
Convention: a presentation without unit is read inside the presented algebra with a unit; the relations `R = 0` are extra and empty for `H_n(Q)` itself; `Q_ii` is arbitrary. -/
abbrev Hull (Q : Matrix I I (MvPolynomial (Fin 2) k)) (n : ℕ) (R : Set (FreeAlgebra k (Gen I n))) :
    Type _ := RingQuot fun a b => Rel Q a b ∨ a ∈ R ∧ b = 0

/-- The element `1_ν`, `x_{a,ν}` or `τ_{i,ν}` named by a generator. For `R = ∅` it lies in
`H_n(Q)` (`algebra Q n`); for other `R` it is its image in the quotient by `R`.

See more: rouquier-2-kac-moody p.23
See more: webster-knot-invariants-higher-rep p.11
See more: rouquier-2-kac-moody p.23
Convention: the element is taken in the algebra with a unit that contains `H_n(Q)`; `R` is empty for `H_n(Q)` itself. -/
def Hull.gen (Q : Matrix I I (MvPolynomial (Fin 2) k)) (n : ℕ) (R : Set (FreeAlgebra k (Gen I n)))
    (g : Gen I n) : Hull Q n R := RingQuot.mkAlgHom k _ (ι k g)

/-- The quiver Hecke algebra `H_n(Q)`: the algebra, in general without unit, presented by the
generators `Gen I n` and the relations `Rel Q`, as the subalgebra that the generators generate in
`Hull Q n ∅`. It is isomorphic to `QuiverHeckeAlgebra Q n` by a map that exchanges the generators.

See more: rouquier-2-kac-moody p.23
See more: webster-knot-invariants-higher-rep p.11
See more: rouquier-2-kac-moody p.23
Convention: `Q` is any matrix and its diagonal, zero in the source, is not ignored; `n` may be `0`, where the only generator is `1_∅`; strands and crossings are counted from `0`. -/
def algebra (Q : Matrix I I (MvPolynomial (Fin 2) k)) (n : ℕ) :
    NonUnitalSubalgebra k (Hull Q n ∅) :=
  NonUnitalAlgebra.adjoin k (Set.range (Hull.gen Q n ∅))

variable (C : Matrix I I ℤ)

/-- The units `t_ij` (`i ≠ j`), `t_ij = t_ji` if `a_ij = 0`.
`C` is any integer matrix here, where the print has a Cartan matrix (p. 27; see `DefVar`).
See more: Rouquier, *2-Kac–Moody algebras*, §3.2.3.
Catalogue: qt-def-the-universal-deformed-quiver-hecke-algebra-h-n-c-of-a-carta. -/
abbrev UnitVar : Type _ :=
  Quot fun p q : {p : I × I // p.1 ≠ p.2} => C p.1.1 p.1.2 = 0 ∧ q.1 = p.1.swap

/-- `t_{i,j,r,s} = t_{j,i,s,r}` (`r < m_ij`, `s < m_ji`) as `{(i,r),(j,s)}`.
The source works with a Cartan matrix `C` (p. 27).
Here `C` is any integer matrix and `m_ij` is `(-C i j).toNat`. At a positive entry `a_ij` the
bound is `0`, which is a convention of this library, and there is no variable `t_{i,j,r,s}`.
For a `C` outside the source's range the object is not the source's.
See more: Rouquier, *2-Kac–Moody algebras*, §3.2.3.
Catalogue: qt-def-the-universal-deformed-quiver-hecke-algebra-h-n-c-of-a-carta. -/
abbrev DefVar : Type _ := {z : Sym2 (I × ℕ) // ∃ i j p q, i ≠ j ∧ p < (-C i j).toNat ∧
  q < (-C j i).toNat ∧ z = s((i, p), (j, q))}

/-- `k_C = ℤ[{t_{i,j,r,s}} ∪ {t_ij^{±1}}]`. `C` is any integer matrix here, where the print has
a Cartan matrix (p. 27; see `DefVar`). See more: Rouquier, *2-Kac–Moody algebras*, §3.2.3.
Catalogue: qt-def-the-universal-deformed-quiver-hecke-algebra-h-n-c-of-a-carta. -/
abbrev UnivBase : Type _ := MvPolynomial (DefVar C) (AddMonoidAlgebra ℤ (UnitVar C →₀ ℤ))

open scoped Classical in
/-- `Q_ii = 0`; `Q_ij = t_ij` if `a_ij = 0`, else
`t_ij u^{m_ij} + Σ t_{i,j,r,s} u^r v^s + t_ji v^{m_ji}`.
`C` is any integer matrix here, where the print has a Cartan matrix, with `a_ij ∈ Z_{≤0}` for
`i ≠ j` (p. 27; see `DefVar`). The exponents are `m_ij = (-C i j).toNat`: at a positive entry
the exponent is `0`, a convention of this library, and `Q_ij` is then not the print's.
Where `a_ij = 0` but `a_ji ≠ 0`, `Q_ij(u, v) = Q_ji(v, u)` fails: at `C = !![2,0;-1,2]`,
`Q_01 = t_01` but `Q_10 = t_10 u + t_01`.
See more: Rouquier, *2-Kac–Moody algebras*, §3.2.3.
Catalogue: qt-def-the-universal-deformed-quiver-hecke-algebra-h-n-c-of-a-carta. -/
def univQ : Matrix I I (MvPolynomial (Fin 2) (UnivBase C)) := fun i j =>
  if h : i = j then 0 else
    let t : ∀ i j : I, i ≠ j → MvPolynomial (Fin 2) (UnivBase C) := fun i j h =>
      .C (.C (AddMonoidAlgebra.single (Finsupp.single (Quot.mk _ ⟨(i, j), h⟩) 1) 1))
    if C i j = 0 then t i j h else t i j h * X 0 ^ (-C i j).toNat + X 1 ^ (-C j i).toNat *
      t j i (Ne.symm h) + ∑ r : Fin (-C i j).toNat, ∑ s : Fin (-C j i).toNat,
        .C (X ⟨s((i, r.1), (j, s.1)), i, j, r, s, h, r.2, s.2, rfl⟩) * X 0 ^ r.1 * X 1 ^ s.1

/-- `H_n(C) = H_n(Q_C)` over `k_C`. `C` is any integer matrix here, where the print has a Cartan
matrix (p. 27; see `DefVar`). See more: Rouquier, *2-Kac–Moody algebras*, §3.2.3.
Catalogue: qt-def-the-universal-deformed-quiver-hecke-algebra-h-n-c-of-a-carta. -/
def universal (n : ℕ) : NonUnitalSubalgebra (UnivBase C) (Hull (univQ C) n ∅) :=
  algebra (univQ C) n

/-- `M ∈ kH_n(Q)-Mod0`: `M = ⊕_ν 1_ν M` and each `x_{a,ν}` acts locally nilpotently.
See more: Rouquier, *2-Kac–Moody algebras*, §3.2.6.
Catalogue: qt-def-the-category-of-locally-nilpotent-h-n-modules. -/
def IsLocallyNilpotent (Q : Matrix I I (MvPolynomial (Fin 2) k)) (n : ℕ) (M : Type*)
    [AddCommGroup M] [Module (Hull Q n ∅) M] : Prop :=
  (∀ m : M,
      m ∈ AddSubmonoid.closure (⋃ ν, Set.range fun m' : M => Hull.gen Q n ∅ (.idem ν) • m')) ∧
    ∀ (a : Fin n) (ν : Fin n → I) (m : M), ∃ N : ℕ, Hull.gen Q n ∅ (.dot a ν) ^ N • m = 0

/-- The category `kH_n(Q)-Mod0` (full subcategory).
See more: Rouquier, *2-Kac–Moody algebras*, §3.2.6.
Catalogue: qt-def-the-category-of-locally-nilpotent-h-n-modules. -/
abbrev LocNilMod (Q : Matrix I I (MvPolynomial (Fin 2) k)) (n : ℕ) : Type _ :=
  CategoryTheory.ObjectProperty.FullSubcategory fun M : ModuleCat.{v} (Hull Q n ∅) =>
    IsLocallyNilpotent Q n M

/-- `0H_n`: one colour, `Q = 0`, `1_ν = 1`. The source defines the nil affine Hecke algebra in
§3.1.6 (p. 21), over `ℤ`, as `ℤ[X_1, …, X_n] ⊗ ⁰H_n^f` together with three relations between
the two factors, and uses it on p. 58. Here it is the algebra presented by the relations of
`H_n(Q)` at one colour, over any commutative ring `k`. Its relation `Rel.mixed` gives the
source's three relations. That the two algebras agree over `ℤ` is not proved here.
See more: Rouquier, *2-Kac–Moody algebras*, §3.1.6 (p. 21); used on p. 58.
Catalogue: qt-def-the-idempotent-like-element-c-n-in-the-nil-affine-hecke-sett. -/
abbrev NilAffineHecke (k : Type*) [CommRing k] (n : ℕ) : Type _ :=
  Hull (0 : Matrix Unit Unit (MvPolynomial (Fin 2) k)) n {ι k (.idem fun _ => ()) - 1}

namespace NilAffineHecke

variable (k) (n)

/-- `T_{i+1}` (`1` out of range). The source defines the crossings only for indices in range
(p. 23). The value `1` at the other indices is a convention of this library. At `n ≤ 1` every
index is out of range (`n - 1` is truncated at `n = 0`), and the value is `1` at every `i`.
See more: Rouquier, *2-Kac–Moody algebras*, p. 58, prose.
Catalogue: qt-def-the-idempotent-like-element-c-n-in-the-nil-affine-hecke-sett. -/
def T (i : ℕ) : NilAffineHecke k n :=
  if h : i < n - 1 then Hull.gen _ n _ (.cross ⟨i, h⟩ fun _ => ()) else 1

/-- `c_n = T_{w[1,n]}` via the reduced word `(s_1)(s_2 s_1) ⋯ (s_{n-1} ⋯ s_1)`.
At `n = 0` and `n = 1` the word is empty and the value is `1`. The source gives no range for `n`
in its definition of `c_n` (p. 58) and does not name the case `n = 0`, where `n - 1` is
truncated. So `c_0 = 1` is what the formula gives, not a value the source states.
See more: Rouquier, *2-Kac–Moody algebras*, p. 58.
Catalogue: qt-def-the-idempotent-like-element-c-n-in-the-nil-affine-hecke-sett. -/
def longest : NilAffineHecke k n :=
  ((List.range (n - 1)).map fun j => ((List.range (j + 1)).reverse.map (T k n)).prod).prod

/-- `f(X_1, …, X_n) ∈ 0H_n`. See more: Rouquier, *2-Kac–Moody algebras*, §5.2.1.
Catalogue: qt-def-the-subalgebra-hi-n-of-the-finite-hecke-algebra-0hn-and-its. -/
def poly (f : MvPolynomial (Fin n) k) : NilAffineHecke k n :=
  evalMul f (fun a => Hull.gen _ n _ (.dot a fun _ => ())) 1

/-- `H_{i,n} = ⟨T_1, …, T_{i-1}, P_n^{S[i+1,n]}⟩ ⊆ 0H_n`.
See more: Rouquier, *2-Kac–Moody algebras*, §5.2.1.
Catalogue: qt-def-the-subalgebra-hi-n-of-the-finite-hecke-algebra-0hn-and-its. -/
def parabolic (i : ℕ) : Subalgebra k (NilAffineHecke k n) := Algebra.adjoin k
  (T k n '' Set.Iio (i - 1) ∪
    poly k n '' {f | ∀ σ : Equiv.Perm (Fin n), (∀ a, a.1 < i → σ a = a) → rename σ f = f})

end NilAffineHecke

end QuiverHecke

open scoped Classical in
/-- `Q` of a quiver (`a = id`): `Q_ii = 0`, `Q_ij = (-1)^{d_ij} (u - v)^{d_ij + d_ji}`,
`d_ij = #(i ⟶ j)`. The count is `Nat.card (i ⟶ j)`, which is `0` for an infinite set of arrows.
This is a convention of this library, and there is no finiteness hypothesis here. The source
assumes finitely many edges between two vertices (p. 28).
See more: Rouquier, *2-Kac–Moody algebras*, p. 28.
Catalogue: qt-def-khovanov-lauda-rouquier-algebra-of-a-quiver. -/
def Quiver.klrQ (R V : Type*) [CommRing R] [Quiver V] : Matrix V V (MvPolynomial (Fin 2) R) :=
  fun i j => if i = j then 0 else
    (-1) ^ Nat.card (i ⟶ j) * (X 0 - X 1) ^ (Nat.card (i ⟶ j) + Nat.card (j ⟶ i))

open scoped Classical in
/-- `Q_ij = (-1)^{d_ij} (u^{l/i·i} - v^{l/j·j})^{-2 i·j/l}`, `l = lcm(i·i, j·j)`, `Q_ii = 0`.
`d_ij` is `Γ.arrowOrbitCount i j`, a `Nat.card`, which is `0` for an infinite set of orbits of
arrows: a convention of this library. The hypothesis `hΓ` makes the orbits of vertices finite;
there is no hypothesis that the edges between two vertices are finitely many (compare the
source's own hypotheses, p. 28).
See more: Rouquier, *2-Kac–Moody algebras*, p. 28.
Catalogue: qt-def-khovanov-lauda-rouquier-algebra-of-a-quiver. -/
def Quiver.WithAutomorphism.klrQ {V : Type*} [Quiver V] (Γ : WithAutomorphism V)
    (hΓ : ∀ i : Γ.Orbit, {x : V | Quotient.mk'' x = i}.Finite) :
    Matrix Γ.Orbit Γ.Orbit (MvPolynomial (Fin 2) ℤ) := fun i j => if i = j then 0 else
  let a := (Γ.cartanPairing hΓ i i).toNat; let b := (Γ.cartanPairing hΓ j j).toNat
  (-1) ^ Γ.arrowOrbitCount i j * (X 0 ^ (a.lcm b / a) - X 1 ^ (a.lcm b / b)) ^
    (-2 * Γ.cartanPairing hΓ i j / (a.lcm b : ℤ)).toNat

/-- `H_n(Γ) = H_n(Q_Γ)` over `ℤ`. See more: Rouquier,
*2-Kac–Moody algebras*, p. 28. Catalogue: qt-def-khovanov-lauda-rouquier-algebra-of-a-quiver. -/
def Quiver.WithAutomorphism.quiverHecke {V : Type*} [Quiver V] (Γ : WithAutomorphism V)
    (hΓ : ∀ i : Γ.Orbit, {x : V | Quotient.mk'' x = i}.Finite) (n : ℕ) :
    NonUnitalSubalgebra ℤ (QuiverHecke.Hull (Γ.klrQ hΓ) n ∅) :=
  QuiverHecke.algebra (Γ.klrQ hΓ) n

namespace QuiverHecke

variable (F : Type*) [Field F] (n : ℕ)

open scoped Classical in
/-- `⊕_ν F[X_1, …, X_n][S_ν⁻¹]` (non-unitary): the finitely supported part of the product.
See more: Rouquier, *2-Kac–Moody algebras*, §3.2.6. Catalogue: qt-def-the-localized-ring. -/
def locSum {L : Type*} (S : L → Set (MvPolynomial (Fin n) F)) :
    NonUnitalSubring (∀ ν, Localization (Submonoid.closure (S ν))) :=
  NonUnitalSubring.closure (⋃ ν, Set.range (Pi.single ν))

/-- `Ō'`: invert `X_i - X_j` (`ν_i ≠ ν_j`), `X_i - X_j + 1` (`ν_i + 1 ≠ ν_j`), `i ≠ j`.
See more: Rouquier, *2-Kac–Moody algebras*, §3.2.6. Catalogue: qt-def-the-localized-ring. -/
def localizedRing (I : Set F) : NonUnitalSubring (∀ ν : Fin n → I, Localization
    (Submonoid.closure {f : MvPolynomial (Fin n) F | ∃ i j, i ≠ j ∧
      ((ν i ≠ ν j ∧ f = X i - X j) ∨ ((ν i : F) + 1 ≠ ν j ∧ f = X i - X j + 1))})) :=
  locSum F n _

/-- `Õ'`: invert `ν_i - ν_j + x_i - x_j` (`ν_i ≠ ν_j`),
`ν_i - ν_j + 1 + x_i - x_j` (`ν_i + 1 ≠ ν_j`).
See more: Rouquier, *2-Kac–Moody algebras*, p. 30, prose. Catalogue: qt-def-the-localized-ring-2. -/
def shiftedLocalizedRing (I : Set F) : NonUnitalSubring (∀ ν : Fin n → I, Localization
    (Submonoid.closure {f : MvPolynomial (Fin n) F | ∃ i j, i ≠ j ∧
      ((ν i ≠ ν j ∧ f = C ((ν i : F) - ν j) + X i - X j) ∨
        ((ν i : F) + 1 ≠ ν j ∧ f = C ((ν i : F) - ν j + 1) + X i - X j))})) :=
  locSum F n _

/-- `O'`: invert the `X_i`, `X_i - X_j` (`ν_i ≠ ν_j`), `q X_i - X_j` (`q ν_i ≠ ν_j`).
See more: Rouquier, *2-Kac–Moody algebras*, p. 30.
Catalogue: qt-def-the-localized-ring-o-for-the-q-deformed-type-a-quiver-i-q. -/
def qLocalizedRing (q : {q : Fˣ // q ≠ 1}) (I : Set Fˣ) :
    NonUnitalSubring (∀ ν : Fin n → I, Localization (Submonoid.closure
      {f : MvPolynomial (Fin n) F | (∃ i, f = X i) ∨ ∃ i j, i ≠ j ∧
        ((ν i ≠ ν j ∧ f = X i - X j) ∨ (q.1 * ν i ≠ ν j ∧ f = C (q.1 : F) * X i - X j))})) :=
  locSum F n _

/-- `H_n(I_1, d)`: `H_n(I_1)` over `R` modulo `x_{1,ν}^{d(ν_1)} 1_ν`. See more: Rouquier, *2-Kac–Moody
algebras*, p. 30, prose. Catalogue: qt-def-cyclotomic-quiver-hecke-algebra. -/
def cyclotomic (R : Type*) [CommRing R] (I : Set F) (d : I → ℕ) :
    NonUnitalSubalgebra R (Hull (Quiver.klrQ R (AddShiftQuiver I)) n
      {x | ∃ (a : Fin n) (ν : Fin n → AddShiftQuiver I), a.1 = 0 ∧
        x = ι R (.dot a ν) ^ d (ν a) * ι R (.idem ν)}) :=
  NonUnitalAlgebra.adjoin R (Set.range (Hull.gen _ n _))

end QuiverHecke
