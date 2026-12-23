import Mathlib.Algebra.Ring.Center
import Mathlib.Algebra.Ring.Opposite
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.RingTheory.TwoSidedIdeal.Basic
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.RingQuot
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.DirectSum.Ring
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.LinearAlgebra.Quotient.Bilinear
import Mathlib.Order.Lattice.Nat

open scoped TensorProduct

namespace Canon.Skein

universe u v w

/-- [FKL unicity §2.1, prose] A ring `R` is prime if it is nontrivial and `a * r * b = 0` for
every `r` forces `a = 0` or `b = 0`. For commutative rings this is the notion of an integral
domain; nontriviality is required, so the zero ring is not prime (standard convention).
`Mathlib` has no such class (`Ideal.IsPrime` is one-sided and only the right notion
commutatively), so this is a new definition from primitives.
See more: fkl-unicity, §2.1, unnumbered.
Catalogue: qt-def-prime-ring--skein-flat. -/
class IsPrimeRing (R : Type u) [Ring R] : Prop extends Nontrivial R where
  eq_zero_or_eq_zero_of_mul_mem : ∀ a b : R, (∀ r : R, a * r * b = 0) → a = 0 ∨ b = 0

/-- [FKL unicity §2.1, prose] A two-sided ideal `I` of `R` is prime if the quotient ring
`R ⧸ I` is prime, where the quotient is `TwoSidedIdeal.ringCon`'s `RingCon.Quotient`. Since a
prime ring is nontrivial, `⊤` is not prime. Declared as `Canon.Skein.TwoSidedIdeal.IsPrime`, so
as not to clash with the library's root `TwoSidedIdeal.IsPrime`; write `TwoSidedIdeal.IsPrime I`.
See more: fkl-unicity, §2.1, unnumbered.
Catalogue: qt-def-prime-ideal-noncommutative--skein-flat. -/
def TwoSidedIdeal.IsPrime {R : Type u} [Ring R] (I : TwoSidedIdeal R) : Prop :=
  IsPrimeRing I.ringCon.Quotient

/-- [FKL unicity §2.1, prose] `R` is an affine `C`-algebra if `C` is a subring of the centre of
`R`, i.e. the structure map `algebraMap C R` (which by `Algebra` lands in the centre) is
injective, and `R` is finitely generated as a `C`-algebra (`Algebra.FiniteType`). Rings are
assumed associative and unital throughout (standing convention, §2.1).
See more: fkl-unicity, §2.1, unnumbered.
Catalogue: qt-def-affine-algebra-over-a-subring--skein-flat.
See more: fkl-unicity p.5 -/
abbrev IsAffineAlgebra (C : Type u) (R : Type v) [CommRing C] [Ring R] [Algebra C R] : Prop :=
  Algebra.FiniteType C R ∧ Function.Injective (algebraMap C R)

/-- [FKL unicity §2.1, prose] The localisation of `R` at a multiplicatively closed subset `S`
of its centre is the ring `S⁻¹Z(R) ⊗_{Z(R)} R`, where `S⁻¹Z(R)` is the usual commutative
localisation of the centre; `R` is a `Z(R)`-algebra through Mathlib's instance. The source asks
`0 ∉ S`; this is not imposed (when `0 ∈ S` the localisation is the zero ring). An `abbrev`, so
that it carries `Algebra.TensorProduct`'s ring and `Localization S`-algebra structures.
See more: fkl-unicity, §2.1, unnumbered.
Catalogue: qt-def-localization-of-a-ring-at-a-central-multiplicative-set--skein-flat. -/
abbrev centralLocalization {R : Type u} [Ring R] (S : Submonoid (Subring.center R)) : Type u :=
  Localization S ⊗[Subring.center R] R

/-- [FKL unicity §2.1, prose] The localisation map `R → S⁻¹R`, `r ↦ 1 ⊗ r`, a ring
homomorphism: Mathlib's `Algebra.TensorProduct.includeRight`, the `Z(R)`-algebra map
`R → S⁻¹Z(R) ⊗_{Z(R)} R`, as a ring homomorphism.
See more: fkl-unicity, §2.1, unnumbered.
Catalogue: qt-def-localization-of-a-ring-at-a-central-multiplicative-set--skein-flat. -/
def centralLocalizationMap {R : Type u} [Ring R] (S : Submonoid (Subring.center R)) :
    R →+* centralLocalization S :=
  (Algebra.TensorProduct.includeRight : R →ₐ[Subring.center R] centralLocalization S).toRingHom

/-- [FKL unicity §2.1, prose] `R_c`, the localisation of `R` at the powers of a single central
element `c`. Used throughout, e.g. in the definition of almost Azumaya algebras. Its
localisation map is `centralLocalizationMap (Submonoid.powers c)`.
See more: fkl-unicity, §2.1, unnumbered.
Catalogue: qt-def-localization-of-a-ring-at-a-central-multiplicative-set--skein-flat. -/
abbrev centralLocalizationPowers {R : Type u} [Ring R] (c : Subring.center R) : Type u :=
  centralLocalization (Submonoid.powers c)

/-- [FKL dimension-trace §2.5, prose; FKL unicity §4.4, (4.11)] A filtration of a `C`-algebra
`A` indexed by `ℕ`: an increasing family of `C`-submodules, multiplicative in the sense
`F_n F_k ⊆ F_{n+k}`, that exhausts `A`. `1 ∈ F_0` is not required, since the source does not
impose it.
See more: fkl-dimension-trace, §2.5, prose.
See more: fkl-unicity, §4.4, (4.11).
Catalogue: qt-def-algebra-filtration--skein-flat. -/
structure Filtration (C : Type u) (A : Type v) [CommRing C] [Ring A] [Algebra C A] where
  /-- The `n`-th piece of the filtration. -/
  pieces : ℕ → Submodule C A
  /-- `F_n ⊆ F_m` whenever `n ≤ m`. -/
  mono : Monotone pieces
  /-- `F_n F_k ⊆ F_{n+k}`. -/
  mul_mem : ∀ n k : ℕ, ∀ x ∈ pieces n, ∀ y ∈ pieces k, x * y ∈ pieces (n + k)
  /-- `⋃_n F_n = A`. -/
  exhaustive : ∀ x : A, ∃ n, x ∈ pieces n

namespace Filtration

variable {C : Type u} {A : Type v} [CommRing C] [Ring A] [Algebra C A] (F : Filtration C A)

/-- [FKL unicity §4.4, unnumbered (after (4.11))] The degree `gr(x)`, the least `n` with
`x ∈ F_n`.
See more: fkl-unicity, §4.4, unnumbered (after (4.11)).
Catalogue: qt-def-leading-term-symbol-map-of-a-filtered-algebra--skein-flat. -/
noncomputable def degree (x : A) : ℕ :=
  sInf {n | x ∈ F.pieces n}

/-- [FKL unicity §4.4, (4.12)] The `(n-1)`-th piece, or `⊥` when `n = 0`; the submodule `F_n` is
quotiented by this one to form the `n`-th graded piece `Gr_n A`.
See more: fkl-unicity, §4.4, (4.12).
Catalogue: qt-def-associated-graded-algebra--skein-flat. -/
def prev (n : ℕ) : Submodule C A :=
  match n with
  | 0 => ⊥
  | n + 1 => F.pieces n

/-- [FKL unicity §4.4, (4.12)] `Gr_n A := F_n / F_{n-1}`.
See more: fkl-unicity, §4.4, (4.12).
Catalogue: qt-def-associated-graded-algebra--skein-flat. -/
def piece (n : ℕ) : Type v :=
  F.pieces n ⧸ Submodule.comap (F.pieces n).subtype (F.prev n)

/-- [FKL unicity §4.4, (4.12)] `Gr_n A` is an abelian group: the quotient group of `F_n` by
`F_{n-1}`.
See more: fkl-unicity, §4.4, (4.12).
Catalogue: qt-def-associated-graded-algebra--skein-flat. -/
noncomputable instance (n : ℕ) : AddCommGroup (F.piece n) := by unfold piece; infer_instance

/-- [FKL unicity §4.4, (4.12)] `Gr_n A` is a `C`-module: the quotient module of `F_n` by
`F_{n-1}`.
See more: fkl-unicity, §4.4, (4.12).
Catalogue: qt-def-associated-graded-algebra--skein-flat. -/
noncomputable instance (n : ℕ) : Module C (F.piece n) := by unfold piece; infer_instance

/-- [FKL unicity §4.4, (4.13)] The product `Gr_k A × Gr_l A → Gr_{k+l} A`,
`τ_k(x) τ_l(y) = τ_{k+l}(xy)`, a `C`-bilinear map. It is well defined because `F_{k-1} F_l` and
`F_k F_{l-1}` lie in `F_{k+l-1}` (`mul_mem` and the shape of `prev`); it is Mathlib's
`LinearMap.liftQ₂` of the multiplication `F_k × F_l → F_{k+l} → Gr_{k+l} A`.
See more: fkl-unicity, §4.4, (4.13).
Catalogue: qt-def-associated-graded-algebra--skein-flat. -/
noncomputable def pieceMul (k l : ℕ) : F.piece k →ₗ[C] F.piece l →ₗ[C] F.piece (k + l) :=
  LinearMap.liftQ₂ _ _
    ((LinearMap.mk₂ C (fun (x : F.pieces k) (y : F.pieces l) =>
        (⟨x * y, F.mul_mem k l x x.2 y y.2⟩ : F.pieces (k + l)))
      (fun _ _ _ => Subtype.ext (add_mul _ _ _)) (fun _ _ _ => Subtype.ext (smul_mul_assoc _ _ _))
      (fun _ _ _ => Subtype.ext (mul_add _ _ _))
      (fun _ _ _ => Subtype.ext (mul_smul_comm _ _ _))).compr₂ (Submodule.mkQ _))
    (fun x hx => LinearMap.ext fun y => (Submodule.Quotient.mk_eq_zero _).2 <| by
      change (x : A) * y ∈ F.prev (k + l)
      rcases k with _ | k
      · rw [show (x : A) = 0 from (Submodule.mem_bot C).1 hx, zero_mul]; exact zero_mem _
      · rw [Nat.add_right_comm]; exact F.mono (by omega) (F.mul_mem _ _ _ hx _ y.2))
    (fun y hy => LinearMap.ext fun x => (Submodule.Quotient.mk_eq_zero _).2 <| by
      change (x : A) * y ∈ F.prev (k + l)
      rcases l with _ | l
      · rw [show (y : A) = 0 from (Submodule.mem_bot C).1 hy, mul_zero]; exact zero_mem _
      · exact F.mul_mem _ _ _ x.2 _ hy)

/-- [FKL unicity §4.4, (4.13)] The graded multiplication `τ_k(x) τ_l(y) = τ_{k+l}(xy)` on the
pieces, through which `DirectSum` multiplies `GrA`; distributivity is the bilinearity of
`pieceMul`.
See more: fkl-unicity, §4.4, (4.13).
Catalogue: qt-def-associated-graded-algebra--skein-flat. -/
noncomputable instance : DirectSum.GNonUnitalNonAssocSemiring F.piece where
  mul a b := F.pieceMul _ _ a b
  mul_zero a := map_zero (F.pieceMul _ _ a)
  zero_mul b := LinearMap.map_zero₂ (F.pieceMul _ _) b
  mul_add a b c := map_add (F.pieceMul _ _ a) b c
  add_mul a b c := LinearMap.map_add₂ (F.pieceMul _ _) a b c

/-- [FKL unicity §4.4, (4.12), (4.13)] The associated graded algebra `GrA = ⊕_n Gr_n A`, with the
product (4.13) extended from the pieces by `DirectSum`. It is a non-unital associative
`C`-algebra (the instances below). It is not unital in general: `τ_0(1)` is a unit only when
`1 ∈ F_0`, which a `Filtration` does not require, and for the shift filtration of `ℚ`
(`F_0 = 0`, `F_{n+1} = ℚ`) `GrA = ℚ` in degree one with the zero product. An `abbrev`, so that
it carries the `AddCommGroup`, `C`-module and `NonUnitalNonAssocRing` structures of `DirectSum`.
See more: fkl-unicity, §4.4, (4.12), (4.13).
Catalogue: qt-def-associated-graded-algebra--skein-flat. -/
abbrev graded : Type v :=
  DirectSum ℕ F.piece

/-- [FKL unicity §4.4, (4.13)] `GrA` is associative, so a non-unital ring: on homogeneous classes
both bracketings give `τ_{k+l+m}(xyz)`.
See more: fkl-unicity, §4.4, (4.13).
Catalogue: qt-def-associated-graded-algebra--skein-flat. -/
noncomputable instance : NonUnitalRing F.graded where
  mul_assoc a b c := by
    have key : ∀ (n m : ℕ) (h : n = m) (x y : A) (hx : x ∈ F.pieces n) (hy : y ∈ F.pieces m),
        x = y → (GradedMonoid.mk n (Submodule.Quotient.mk ⟨x, hx⟩ : F.piece n) :
          GradedMonoid F.piece) = GradedMonoid.mk m (Submodule.Quotient.mk ⟨y, hy⟩) := by
      rintro n _ rfl x _ hx hy rfl; rfl
    change DirectSum.mulHom F.piece (DirectSum.mulHom F.piece a b) c =
      DirectSum.mulHom F.piece a (DirectSum.mulHom F.piece b c)
    induction a using DirectSum.induction_on with
    | zero => simp only [map_zero, AddMonoidHom.zero_apply]
    | add a a' ha ha' => simp only [map_add, AddMonoidHom.add_apply, ha, ha']
    | of i x =>
    induction b using DirectSum.induction_on with
    | zero => simp only [map_zero, AddMonoidHom.zero_apply]
    | add b b' hb hb' => simp only [map_add, AddMonoidHom.add_apply, hb, hb']
    | of j y =>
    induction c using DirectSum.induction_on with
    | zero => simp only [map_zero]
    | add c c' hc hc' => simp only [map_add, hc, hc']
    | of m z =>
    simp only [DirectSum.mulHom_of_of]
    refine DirectSum.of_eq_of_gradedMonoid_eq ?_
    induction x using Submodule.Quotient.induction_on
    induction y using Submodule.Quotient.induction_on
    induction z using Submodule.Quotient.induction_on
    exact key _ _ (add_assoc i j m) _ _ _ _ (by simp only [LinearMap.mk₂_apply, mul_assoc])

/-- [FKL unicity §4.4, (4.13)] The product of `GrA` is `C`-bilinear: `(c • a) b = c • (ab)`.
See more: fkl-unicity, §4.4, (4.13).
Catalogue: qt-def-associated-graded-algebra--skein-flat. -/
instance : IsScalarTower C F.graded F.graded where
  smul_assoc c a b := by
    change (c • a) * b = c • (a * b)
    induction a using DirectSum.induction_on with
    | zero => simp only [smul_zero, zero_mul]
    | add a a' ha ha' => simp only [smul_add, add_mul, ha, ha']
    | of i x =>
    induction b using DirectSum.induction_on with
    | zero => simp only [mul_zero, smul_zero]
    | add b b' hb hb' => simp only [mul_add, smul_add, hb, hb']
    | of j y =>
    rw [← DirectSum.of_smul, DirectSum.of_mul_of, DirectSum.of_mul_of, ← DirectSum.of_smul]
    exact congrArg _ (LinearMap.map_smul₂ (F.pieceMul i j) c x y)

/-- [FKL unicity §4.4, (4.13)] The product of `GrA` is `C`-bilinear: `a (c • b) = c • (ab)`.
See more: fkl-unicity, §4.4, (4.13).
Catalogue: qt-def-associated-graded-algebra--skein-flat. -/
instance : SMulCommClass C F.graded F.graded where
  smul_comm c a b := by
    change c • (a * b) = a * (c • b)
    induction a using DirectSum.induction_on with
    | zero => simp only [zero_mul, smul_zero]
    | add a a' ha ha' => simp only [add_mul, smul_add, ha, ha']
    | of i x =>
    induction b using DirectSum.induction_on with
    | zero => simp only [mul_zero, smul_zero]
    | add b b' hb hb' => simp only [mul_add, smul_add, hb, hb']
    | of j y =>
    rw [← DirectSum.of_smul, DirectSum.of_mul_of, DirectSum.of_mul_of, ← DirectSum.of_smul]
    exact congrArg _ (map_smul (F.pieceMul i j x) c y).symm

/-- [FKL unicity §4.4, (4.14)] The lead-term map `lt : A → GrA`, sending `x` to its class in
`Gr_{gr(x)} A`.
See more: fkl-unicity, §4.4, (4.14).
Catalogue: qt-def-leading-term-symbol-map-of-a-filtered-algebra--skein-flat. -/
noncomputable def leadTerm (x : A) : F.graded :=
  DirectSum.of F.piece (F.degree x)
    (Submodule.Quotient.mk ⟨x, Nat.sInf_mem (F.exhaustive x)⟩)

end Filtration

/-- [Bullock–Przytycki §2, unnumbered] `R⟨{g} | {r}⟩`, the free `R`-algebra on generators `G`
modulo the two-sided ideal generated by a family of relations between words in the generators;
`RingQuot` of `FreeAlgebra` quotients exactly by the two-sided congruence generated by a
relation, so a relation is recorded as a family `lhs i = rhs i` indexed by `Rel`. The generators
and the relation index live in universes of their own, as for `FreeAlgebra` and `RingQuot`. An
`abbrev`, so that it carries `RingQuot`'s ring and `R`-algebra structures, with the quotient map
`RingQuot.mkAlgHom R _ : FreeAlgebra R G →ₐ[R] PresentedAlgebra R G Rel lhs rhs` and the
universal property `RingQuot.liftAlgHom`.
See more: bullock-przytycki-multiplicative, §2, unnumbered.
Catalogue: qt-not-presentation-of-an-algebra-by-generators-and-relations--skein-flat. -/
abbrev PresentedAlgebra (R : Type u) [CommRing R] (G : Type v) (Rel : Type w)
    (lhs rhs : Rel → FreeAlgebra R G) : Type (max u v) :=
  RingQuot (fun x y => ∃ i : Rel, x = lhs i ∧ y = rhs i)

/-- [Bullock–Przytycki §2, unnumbered] The deformed commutator `[a, b]_u := u·ab − u⁻¹·ba` for a
unit `u` of a ring `A` and `a b : A`. Used throughout to write the presentation relations of the
skein algebras of the once-punctured torus, the torus, the four-punctured sphere and the
twice-punctured torus.
See more: bullock-przytycki-multiplicative, §2, unnumbered, prose.
Catalogue: qt-not-quantum-commutator-deformed-commutator--skein-flat. -/
def deformedCommutator {A : Type u} [Ring A] (u : Aˣ) (a b : A) : A :=
  (u : A) * a * b - (↑u⁻¹ : A) * b * a

end Canon.Skein
