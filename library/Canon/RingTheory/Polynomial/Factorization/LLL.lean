import Canon.Algebra.Module.ZLattice.Reduction
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Polynomial.Resultant.Basic

noncomputable section
open UniqueFactorizationMonoid Classical

namespace Polynomial

/-- The length `‖f‖ = (Σᵢ ‖aᵢ‖²)^{1/2}` of `f = Σ aᵢ Xⁱ`, the Euclidean length of its coefficient
vector; `‖0‖ = 0`. The source has real coefficients; any normed ring is allowed (for `ℤ`, `|aᵢ|`).
See more: Lenstra–Lenstra–Lovász 1982 (lll-1982), Introduction, unnumbered display, p. 515.
Catalogue: nt-def-length-euclidean-norm-of-a-polynomial. -/
def l2Norm {R : Type*} [Semiring R] [Norm R] (f : R[X]) : ℝ :=
  √(∑ i ∈ f.support, ‖f.coeff i‖ ^ 2)

/-- `h ∈ ℤ[X]` is an admissible lift for `f`, `p`, `k`: (2.1) `h` is monic; (2.2) `(h mod pᵏ)`
divides `(f mod pᵏ)`; (2.3) `(h mod p)` is irreducible in `𝔽_p[X]`; (2.4) `(h mod p)²` does not
divide `(f mod p)`. The standing assumptions (`p` prime, `k ≥ 1`, `deg f > 0`) are hypotheses of
the theorems, not part of the predicate.
See more: Lenstra–Lenstra–Lovász 1982 (lll-1982), (2.1)-(2.4), p. 526.
Catalogue: nt-def-hensel-lift-of-an-irreducible-factor-mod-p-k. -/
def IsAdmissibleLift (f : ℤ[X]) (p k : ℕ) (h : ℤ[X]) : Prop :=
  h.Monic ∧ h.map (Int.castRingHom (ZMod (p ^ k))) ∣ f.map (Int.castRingHom (ZMod (p ^ k))) ∧
    Irreducible (h.map (Int.castRingHom (ZMod p))) ∧
    ¬ h.map (Int.castRingHom (ZMod p)) ^ 2 ∣ f.map (Int.castRingHom (ZMod p))

/-- The identification of `ℝ + ℝX + ⋯ + ℝXᵐ` with `ℝ^{m+1}` on integer polynomials:
`g ↦ (a₀, …, aₘ)`, truncating above degree `m` (isometric for `‖·‖` when `deg g ≤ m`).
See more: Lenstra–Lenstra–Lovász 1982 (lll-1982), (2.6), p. 526.
Catalogue: nt-con-lattice-of-degree-m-polynomials-divisible-by-h-mod-p-k. -/
def toEuclidean (m : ℕ) : ℤ[X] →ₗ[ℤ] EuclideanSpace ℝ (Fin (m + 1)) where
  toFun g := WithLp.toLp 2 fun i ↦ (g.coeff i : ℝ)
  map_add' g g' := by ext i; simp only [coeff_add, Int.cast_add, PiLp.add_apply]
  map_smul' c g := by
    ext i; simp only [zsmul_eq_mul, coeff_intCast_mul, Int.cast_mul, eq_intCast, PiLp.smul_apply]

/-- The integer polynomial `Σᵢ round(vᵢ) Xⁱ` of `v ∈ ℝ^{m+1}`; it inverts `toEuclidean m` on
lattice vectors.
See more: Lenstra–Lenstra–Lovász 1982 (lll-1982), (2.6), p. 526.
Catalogue: nt-con-lattice-of-degree-m-polynomials-divisible-by-h-mod-p-k. -/
def ofEuclidean {m : ℕ} (v : EuclideanSpace ℝ (Fin (m + 1))) : ℤ[X] :=
  ∑ i, C (round (v i)) * X ^ (i : ℕ)

/-- The lattice `L ⊆ ℝ^{m+1}` of (2.6): the image under `toEuclidean m` of the integer polynomials
of degree `≤ m` whose reduction mod `pᵏ` is divisible by `(h mod pᵏ)`. For `h` admissible and
`m ≥ deg h` it has rank `m + 1`, basis `factorLatticeBasis` and determinant `p^{k deg h}`.
See more: Lenstra–Lenstra–Lovász 1982 (lll-1982), (2.6), p. 526.
Catalogue: nt-con-lattice-of-degree-m-polynomials-divisible-by-h-mod-p-k. -/
def factorLattice (p k : ℕ) (h : ℤ[X]) (m : ℕ) : Submodule ℤ (EuclideanSpace ℝ (Fin (m + 1))) :=
  (degreeLE ℤ m ⊓ ((Ideal.span {h.map (Int.castRingHom (ZMod (p ^ k)))}).restrictScalars ℤ).comap
    (mapRingHom (Int.castRingHom (ZMod (p ^ k)))).toIntAlgHom.toLinearMap).map (toEuclidean m)

/-- The basis of (2.6), in the source's order: `b_{i+1} = pᵏ Xⁱ` for `i < l = deg h`, then
`b_{l+j+1} = h Xʲ` for `0 ≤ j ≤ m - l`, as vectors of `ℝ^{m+1}`.
See more: Lenstra–Lenstra–Lovász 1982 (lll-1982), (2.6), p. 526.
Catalogue: nt-con-lattice-of-degree-m-polynomials-divisible-by-h-mod-p-k. -/
def factorLatticeBasis (p k : ℕ) (h : ℤ[X]) (m : ℕ) (i : Fin (m + 1)) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  toEuclidean m (if (i : ℕ) < h.natDegree then C ((p : ℤ) ^ k) * X ^ (i : ℕ)
    else h * X ^ ((i : ℕ) - h.natDegree))

namespace LLL

/-- The last step of algorithm (3.1) on a reduced basis `b₁, …, b_{m+1}` of `L`: with
`B = (p^{kl}/‖f‖ᵐ)^{1/n}`, `l = deg h`, `n = deg f`: if `|b₁| ≥ B` answer `none` (`deg h₀ > m`);
otherwise `h₀ = gcd(b₁, …, b_t)` with `t` the largest index with `|b_t| < B` (2.16), strict as in
Prop. 2.7, the gcd normalised in `ℤ[X]` (positive leading coefficient).
See more: Lenstra–Lenstra–Lovász 1982 (lll-1982), (3.1), p. 529.
Catalogue: nt-con-algorithm-3-1-deciding-deg-h-0-m-and-computing-h-0. -/
def shortVectorGcd (f : ℤ[X]) (p k : ℕ) (h : ℤ[X]) {m : ℕ}
    (b : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1))) : Option ℤ[X] :=
  let B := ((p : ℝ) ^ (k * h.natDegree) / f.l2Norm ^ m) ^ (1 / (f.natDegree : ℝ))
  if B ≤ ‖b 0‖ then none
  else some ((Finset.univ.filter fun j ↦ ∃ j', j ≤ j' ∧ ‖b j'‖ < B).gcd fun j ↦ ofEuclidean (b j))

/-- Algorithm (3.1): LLL-reduce the basis (2.6) of `L` and apply `shortVectorGcd`: `none` when
`deg h₀ > m`, `some h₀` when `deg h₀ ≤ m` (under (2.1)–(2.4), (2.14) and `m ≥ l`).
See more: Lenstra–Lenstra–Lovász 1982 (lll-1982), (3.1), p. 529.
Catalogue: nt-con-algorithm-3-1-deciding-deg-h-0-m-and-computing-h-0. -/
def findFactorBelow (f : ℤ[X]) (p k : ℕ) (h : ℤ[X]) (m : ℕ) : Part (Option ℤ[X]) :=
  (_root_.LLL.reduce (3 / 4) (factorLatticeBasis p k h m)).map (shortVectorGcd f p k h)

/-- The right side of (2.14), `2^{mn/2} C(2m, m)^{n/2} ‖f‖^{m+n}`, `n = deg f`.
See more: Lenstra–Lenstra–Lovász 1982 (lll-1982), (3.3), p. 530.
Catalogue: nt-con-algorithm-3-3-determining-h-0-from-a-factor-of-f-mod-p. -/
def liftingBound (f : ℤ[X]) (m : ℕ) : ℝ :=
  2 ^ ((m * f.natDegree : ℝ) / 2) * ((2 * m).choose m : ℝ) ^ ((f.natDegree : ℝ) / 2) *
    f.l2Norm ^ (m + f.natDegree)

/-- The Hensel lift of `h` to `pᵏ`: the admissible lift `g` for `f, p, k` with `g ≡ h (mod p)` and
coefficients in `[0, pᵏ)`, unique when it exists (Hensel's lemma); `h` itself if there is none.
See more: Lenstra–Lenstra–Lovász 1982 (lll-1982), (3.3), p. 530.
Catalogue: nt-con-algorithm-3-3-determining-h-0-from-a-factor-of-f-mod-p. -/
def henselLift (f : ℤ[X]) (p k : ℕ) (h : ℤ[X]) : ℤ[X] :=
  if H : ∃ g : ℤ[X], IsAdmissibleLift f p k g ∧
      g.map (Int.castRingHom (ZMod p)) = h.map (Int.castRingHom (ZMod p)) ∧
      ∀ i, 0 ≤ g.coeff i ∧ g.coeff i < (p : ℤ) ^ k then H.choose else h

/-- The degrees tried by (3.3), in order: `m = ⌊(n-1)/2ᵘ⌋, ⌊(n-1)/2^{u-1}⌋, …, ⌊(n-1)/2⌋, n - 1`
with `u = ⌊log₂ ⌊(n-1)/l⌋⌋`, the greatest `u` with `l ≤ (n-1)/2ᵘ` (`u = 0` if there is none).
See more: Lenstra–Lenstra–Lovász 1982 (lll-1982), (3.3), p. 530.
Catalogue: nt-con-algorithm-3-3-determining-h-0-from-a-factor-of-f-mod-p. -/
def degreeSchedule (n l : ℕ) : List ℕ :=
  (List.range (Nat.log 2 ((n - 1) / l))).reverse.map (fun i ↦ (n - 1) / 2 ^ (i + 1)) ++ [n - 1]

/-- Algorithm (3.3) on `f` and `h` (`(h mod p)` irreducible, (2.4)): if `l = deg h = n = deg f`
then `h₀ = f`; otherwise take the least `k` with (2.14) for `m = n - 1`, Hensel-lift `h` to
`pᵏ`, and run (3.1) for the `m` of `degreeSchedule n l` (`⌊(n-1)/2ᵘ⌋, …, ⌊(n-1)/2⌋, n - 1`),
stopping at the first success; if none succeeds, `deg h₀ > n - 1` and `h₀ = f`.
See more: Lenstra–Lenstra–Lovász 1982 (lll-1982), (3.3), p. 530.
Catalogue: nt-con-algorithm-3-3-determining-h-0-from-a-factor-of-f-mod-p. -/
def findFactor (f : ℤ[X]) (p : ℕ) (h : ℤ[X]) : Part ℤ[X] :=
  if h.natDegree = f.natDegree then Part.some f else
    let n := f.natDegree; let l := h.natDegree
    let k := if H : ∃ k : ℕ, liftingBound f (n - 1) < (p : ℝ) ^ (k * l) then Nat.find H else 0
    (degreeSchedule n l).foldr (fun m r ↦ (findFactorBelow f p k (henselLift f p k h) m).bind
      fun o ↦ o.elim r Part.some) (Part.some f)

/-- The integer polynomial with coefficients in `[0, p)` representing `q ∈ (ℤ/pℤ)[X]`.
See more: Lenstra–Lenstra–Lovász 1982 (lll-1982), (3.5), p. 531.
Catalogue: nt-con-lll-polynomial-factorization-algorithm. -/
def liftZMod {p : ℕ} (q : (ZMod p)[X]) : ℤ[X] := q.sum fun i a ↦ C (a.val : ℤ) * X ^ i

/-- One round of (3.5) on `(factors found, f₂, factors of (f₂ mod p))`: take the first factor
`(h mod p)`, find `h₀` by (3.3) with `f₂` for `f`, record `h₀`, replace `f₂` by `f₂ / h₀` and
delete the factors dividing `(h₀ mod p)`. A state with no factors left is final.
See more: Lenstra–Lenstra–Lovász 1982 (lll-1982), (3.5), p. 531.
Catalogue: nt-con-lll-polynomial-factorization-algorithm. -/
def factorStep (p : ℕ) : List ℤ[X] × ℤ[X] × List (ZMod p)[X] →
    Part (List ℤ[X] × ℤ[X] × List (ZMod p)[X])
  | (acc, f₂, []) => Part.some (acc, f₂, [])
  | (acc, f₂, q :: qs) => (findFactor f₂ p (liftZMod q)).map fun h₀ ↦
      (acc ++ [h₀], Classical.epsilon (fun c ↦ f₂ = h₀ * c),
        (q :: qs).filter fun r ↦ ¬ r ∣ h₀.map (Int.castRingHom (ZMod p)))

/-- The main loop of (3.5) at a prime `p`: factor `(f mod p)` into monic irreducibles, run `deg f`
rounds of `factorStep` (each removes at least one factor) and output the `h₀` found.
See more: Lenstra–Lenstra–Lovász 1982 (lll-1982), (3.5), p. 531.
Catalogue: nt-con-lll-polynomial-factorization-algorithm. -/
def factorModP (f : ℤ[X]) (p : ℕ) [Fact p.Prime] : Part (List ℤ[X]) :=
  ((fun s ↦ s.bind (factorStep p))^[f.natDegree]
    (Part.some ([], f, (normalizedFactors (f.map (Int.castRingHom (ZMod p)))).toList))).map (·.1)

/-- (3.5) for `R(f, f') ≠ 0`: the main loop at the least prime `p ∤ R(f, f')` (undefined if none).
See more: Lenstra–Lenstra–Lovász 1982 (lll-1982), (3.5), p. 531.
Catalogue: nt-con-lll-polynomial-factorization-algorithm. -/
def factorSquarefree (f : ℤ[X]) : Part (List ℤ[X]) :=
  if H : ∃ p : ℕ, p.Prime ∧ ¬ (p : ℤ) ∣ resultant f (derivative f) then
    haveI : Fact (Nat.find H).Prime := ⟨(Nat.find_spec H).1⟩
    factorModP f (Nat.find H)
  else Part.none

/-- Algorithm (3.5), LLL factorization of a primitive `f ∈ ℤ[X]`, `deg f > 0`: if `R(f, f') = 0`,
factor `f₀ = f / gcd(f, f')` and recover those of `f` by trial division (each irreducible `q` of
`f₀` repeated to its multiplicity in `f`); else factor `f` directly. Output: irreducibles, `∏ = ±f`.
See more: Lenstra–Lenstra–Lovász 1982 (lll-1982), (3.5), p. 531.
Catalogue: nt-con-lll-polynomial-factorization-algorithm. -/
def factor (f : ℤ[X]) : Part (List ℤ[X]) :=
  if resultant f (derivative f) = 0 then
    (factorSquarefree (Classical.epsilon fun c ↦ f = gcd f (derivative f) * c)).map
      fun qs ↦ qs.flatMap fun q ↦ List.replicate (multiplicity q f) q
  else factorSquarefree f

end LLL
end Polynomial

namespace IntegerRelation
variable {n : ℕ}

/-- The embedding `ℤⁿ → ℝ^{n+1}`, `(m₁, …, mₙ) ↦ (m₁, …, mₙ, c Σᵢ mᵢ α'ᵢ)`, for rational
approximations `α'ᵢ` of the given reals and a large constant `c`.
See more: Lenstra–Lenstra–Lovász 1982 (lll-1982), p. 525, prose (unnumbered, following (1.39)).
Catalogue: nt-con-integer-relation-detection-via-lattice-reduction. -/
def embedding (c : ℝ) (α : Fin n → ℚ) : (Fin n → ℤ) →ₗ[ℤ] EuclideanSpace ℝ (Fin (n + 1)) where
  toFun m := WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) (fun i ↦ (m i : ℝ))
    (c * ∑ i, (m i : ℝ) * (α i : ℝ)))
  map_add' m m' := by
    ext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j <;>
      simp only [Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib, mul_add,
        Fin.snoc_last, Fin.snoc_castSucc, PiLp.add_apply]
  map_smul' a m := by
    ext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j <;>
      simp only [Pi.smul_apply, Int.cast_mul, mul_assoc, Finset.mul_sum, Fin.snoc_last,
        Fin.snoc_castSucc, eq_intCast, Int.cast_eq, PiLp.smul_apply, zsmul_eq_mul, mul_left_comm]

/-- The integer-relation lattice: the image of `ℤⁿ` under `embedding c α`.
See more: Lenstra–Lenstra–Lovász 1982 (lll-1982), p. 525, prose (unnumbered, following (1.39)).
Catalogue: nt-con-integer-relation-detection-via-lattice-reduction. -/
def lattice (c : ℝ) (α : Fin n → ℚ) : Submodule ℤ (EuclideanSpace ℝ (Fin (n + 1))) :=
  LinearMap.range (embedding c α)

/-- The integer relation found by lattice reduction: LLL-reduce the images of the standard basis of
`ℤⁿ`; `(m₁, …, mₙ)` are the first coordinates of the first reduced vector.
See more: Lenstra–Lenstra–Lovász 1982 (lll-1982), p. 525, prose (unnumbered, following (1.39)).
Catalogue: nt-con-integer-relation-detection-via-lattice-reduction. -/
def find [NeZero n] (c : ℝ) (α : Fin n → ℚ) : Part (Fin n → ℤ) :=
  (_root_.LLL.reduce (3 / 4) fun i ↦ embedding c α (Pi.single i 1)).map
    fun b i ↦ round (b 0 i.castSucc)

end IntegerRelation
