import Canon.RingTheory.DeltaRing.Distinguished
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.DividedPowers.RatAlgebra

open Nat

universe u

namespace DeltaStructure

variable (p : ℕ) [hp : Fact p.Prime]

private theorem mul_binomialCorrection' {R : Type*} [CommRing R] (x y : R) :
    (p : R) * binomialCorrection p x y = x ^ p + y ^ p - (x + y) ^ p := by
  rw [add_pow_prime_eq' hp.out x y, binomialCorrection]; ring

omit hp in
private theorem exists_delta_of_lift' {R : Type*} [CommRing R] (ψ : R →+* R)
    (hψ : ∀ x, ∃ r, ψ x = x ^ p + p * r) : ∃ d : R → R, ∀ x, ψ x = x ^ p + p * d x :=
  ⟨fun x => (hψ x).choose, fun x => (hψ x).choose_spec⟩

/-- The δ-structure `δ(x) = (ψ(x) - x^p)/p` of a Frobenius lift on a `p`-torsionfree ring. -/
private noncomputable def ofLift {R : Type*} [CommRing R]
    (hR : ∀ r : R, (p : R) * r = 0 → r = 0) (ψ : R →+* R)
    (hψ : ∀ x, ∃ r, ψ x = x ^ p + p * r) : DeltaStructure p R :=
  have cancel : ∀ a b : R, (p : R) * a = p * b → a = b := fun a b h =>
    sub_eq_zero.1 (hR _ (by rw [mul_sub, h, sub_self]))
  have hs := (exists_delta_of_lift' p ψ hψ).choose_spec
  { delta := (exists_delta_of_lift' p ψ hψ).choose
    delta_zero := cancel _ _ (by
      have h := hs 0; rw [map_zero, zero_pow hp.out.ne_zero] at h; linear_combination -h)
    delta_one := cancel _ _ (by have h := hs 1; rw [map_one, one_pow] at h; linear_combination -h)
    delta_mul := fun x y => cancel _ _ (by
      have h := hs (x * y); rw [map_mul] at h
      linear_combination ψ y * hs x + (x ^ p + p * (exists_delta_of_lift' p ψ hψ).choose x) * hs y - h)
    delta_add := fun x y => cancel _ _ (by
      have h := hs (x + y); rw [map_add] at h
      linear_combination hs x + hs y - h - mul_binomialCorrection' p x y) }

private theorem frobenius_ofLift {R : Type*} [CommRing R] (hR : ∀ r : R, (p : R) * r = 0 → r = 0)
    (ψ : R →+* R) (hψ : ∀ x, ∃ r, ψ x = x ^ p + p * r) (x : R) :
    (ofLift p hR ψ hψ).frobenius x = ψ x :=
  ((exists_delta_of_lift' p ψ hψ).choose_spec x).symm

private theorem int_torsionFree' : ∀ r : ℤ, (p : ℤ) * r = 0 → r = 0 :=
  fun _ h => (mul_eq_zero.1 h).resolve_left (by exact_mod_cast hp.out.ne_zero)

private theorem int_lift' (x : ℤ) : ∃ r, RingHom.id ℤ x = x ^ p + p * r := by
  have hd : (p : ℤ) ∣ x - x ^ p := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [ZMod.pow_card, sub_self]
  obtain ⟨r, hr⟩ := hd
  exact ⟨r, by rw [RingHom.id_apply]; linear_combination hr⟩

/-- The δ-structure on `ℤ` with Frobenius `id`. -/
private noncomputable def intDelta' : DeltaStructure p ℤ :=
  ofLift p (int_torsionFree' p) (RingHom.id ℤ) (int_lift' p)

omit hp in
private theorem intCast_binomialCorrection' {T : Type*} [CommRing T] (a b : ℤ) :
    ((binomialCorrection p a b : ℤ) : T) = binomialCorrection p (a : T) (b : T) := by
  have h : Int.castRingHom T (binomialCorrection p a b) =
      binomialCorrection p (Int.castRingHom T a) (Int.castRingHom T b) := by
    simp only [binomialCorrection, map_neg, map_sum, map_mul, map_pow, map_natCast]
  simpa only [eq_intCast] using h

omit hp in
private theorem delta_intCast' {T : Type*} [CommRing T] (D : DeltaStructure p ℤ)
    (E : DeltaStructure p T) (m : ℤ) : E.delta (m : T) = ((D.delta m : ℤ) : T) := by
  refine Int.induction_on m ?_ ?_ ?_
  · simp [E.delta_zero, D.delta_zero]
  · intro i ih
    rw [Int.cast_add, Int.cast_one, E.delta_add, D.delta_add, ih, E.delta_one, D.delta_one,
      Int.cast_add, Int.cast_add, Int.cast_zero, intCast_binomialCorrection', Int.cast_one]
  · intro i ih
    have e1 := E.delta_add ((-(i : ℤ) - 1 : ℤ) : T) 1
    have d1 := D.delta_add (-(i : ℤ) - 1) 1
    rw [E.delta_one] at e1
    rw [D.delta_one] at d1
    rw [show ((-(i : ℤ) - 1 : ℤ) : T) + 1 = ((-(i : ℤ) : ℤ) : T) by push_cast; ring, ih] at e1
    rw [show -(i : ℤ) - 1 + 1 = -(i : ℤ) by ring] at d1
    rw [d1, Int.cast_add, Int.cast_add, Int.cast_zero, intCast_binomialCorrection',
      Int.cast_one] at e1
    linear_combination -e1

/-- In every δ-ring, `δ(p) = 1 - p^(p-1)` (computed in `ℤ` and mapped). -/
private theorem delta_natCast_p {T : Type*} [CommRing T] (E : DeltaStructure p T) :
    E.delta (p : T) = 1 - (p : T) ^ (p - 1) := by
  have h := delta_intCast' p (intDelta' p) E p
  have hs := frobenius_ofLift p (int_torsionFree' p) (RingHom.id ℤ) (int_lift' p) (p : ℤ)
  rw [RingHom.id_apply] at hs
  have hpp : (p : ℤ) ^ p = p * p ^ (p - 1) := (mul_pow_sub_one hp.out.ne_zero _).symm
  have hs' : (p : ℤ) ^ p + p * (intDelta' p).delta p = p := hs
  have key : (intDelta' p).delta (p : ℤ) = 1 - (p : ℤ) ^ (p - 1) :=
    sub_eq_zero.1 (int_torsionFree' p _ (by linear_combination hs' - hpp))
  rw [Int.cast_natCast] at h
  rw [h, key]; push_cast; ring

private theorem padic_isUnit_int (k : ℤ) (hk : ¬ (p : ℤ) ∣ k) : IsUnit (k : ℤ_[p]) :=
  PadicInt.isUnit_iff.2 (le_antisymm (PadicInt.norm_le_one _)
    (not_lt.1 fun h => hk ((PadicInt.norm_int_lt_one_iff_dvd k).1 h)))

private theorem padic_not_isUnit_p : ¬ IsUnit (p : ℤ_[p]) := by
  have h : (p : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
    rw [PadicInt.maximalIdeal_eq_span_p]; exact Ideal.subset_span rfl
  exact (IsLocalRing.mem_maximalIdeal _).1 h

private theorem padic_zpAlg : ∀ n : ℕ, n.Coprime p → IsUnit (n : ℤ_[p]) := fun n hn => by
  have h := padic_isUnit_int p n fun hd =>
    (Nat.Prime.coprime_iff_not_dvd hp.out).1 hn.symm (Int.natCast_dvd_natCast.1 hd)
  simpa using h

private theorem padic_torsionFree : ∀ r : ℤ_[p], (p : ℤ_[p]) * r = 0 → r = 0 :=
  fun _ h => (mul_eq_zero.1 h).resolve_left (by exact_mod_cast hp.out.ne_zero)

private theorem padic_lift (x : ℤ_[p]) : ∃ r, RingHom.id ℤ_[p] x = x ^ p + p * r := by
  have hmem : x - x ^ p ∈ RingHom.ker (PadicInt.toZMod : ℤ_[p] →+* ZMod p) := by
    rw [RingHom.mem_ker, map_sub, map_pow, ZMod.pow_card, sub_self]
  rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hmem
  obtain ⟨r, hr⟩ := hmem
  exact ⟨r, by rw [RingHom.id_apply]; linear_combination hr⟩

/-- The δ-structure on `ℤ_p` with Frobenius `id`, `δ(x) = (x - x^p)/p`. -/
private noncomputable def padicDelta : DeltaStructure p ℤ_[p] :=
  ofLift p (padic_torsionFree p) (RingHom.id ℤ_[p]) (padic_lift p)

private theorem poly_torsionFree' : ∀ r : Polynomial ℤ, (p : Polynomial ℤ) * r = 0 → r = 0 :=
  fun _ h => (mul_eq_zero.1 h).resolve_left (by exact_mod_cast hp.out.ne_zero)

private theorem poly_lift' (f : Polynomial ℤ) :
    ∃ r, (Polynomial.expand ℤ p).toRingHom f = f ^ p + p * r := by
  have hdvd : Polynomial.C (p : ℤ) ∣ Polynomial.expand ℤ p f - f ^ p := by
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro i
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h : Polynomial.map (Int.castRingHom (ZMod p)) (Polynomial.expand ℤ p f - f ^ p) = 0 := by
      rw [Polynomial.map_sub, Polynomial.map_expand, Polynomial.map_pow, ZMod.expand_card,
        sub_self]
    simpa only [Polynomial.coeff_map, Polynomial.coeff_zero, eq_intCast] using
      congrArg (fun g => Polynomial.coeff g i) h
  obtain ⟨r, hr⟩ := hdvd
  refine ⟨r, ?_⟩
  rw [← map_natCast Polynomial.C p]
  show Polynomial.expand ℤ p f = _
  linear_combination hr

/-- The δ-structure on `ℤ[X]` with Frobenius `f ↦ f(X^p)`. -/
private noncomputable def polyDelta' : DeltaStructure p (Polynomial ℤ) :=
  ofLift p (poly_torsionFree' p) (Polynomial.expand ℤ p).toRingHom (poly_lift' p)

/-- The zero δ-structure on the zero ring. -/
private def unitDelta' : DeltaStructure p Unit where
  delta _ := 0
  delta_zero := rfl
  delta_one := rfl
  delta_mul _ _ := Subsingleton.elim _ _
  delta_add _ _ := Subsingleton.elim _ _

omit hp in
/-- The identity δ-map. -/
private def homId {R : Type*} [CommRing R] (D : DeltaStructure p R) : D.Hom D :=
  ⟨RingHom.id R, fun _ => rfl⟩

omit hp in
/-- The composite of δ-maps. -/
private def homComp {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    {D : DeltaStructure p R} {E : DeltaStructure p S} {F : DeltaStructure p T} (g : E.Hom F)
    (f : D.Hom E) : D.Hom F :=
  ⟨g.toRingHom.comp f.toRingHom, fun x => by
    have e1 : f.toRingHom (D.delta x) = E.delta (f.toRingHom x) := f.map_delta' x
    have e2 : g.toRingHom (E.delta (f.toRingHom x)) = F.delta (g.toRingHom (f.toRingHom x)) :=
      g.map_delta' _
    show g.toRingHom (f.toRingHom (D.delta x)) = F.delta (g.toRingHom (f.toRingHom x))
    rw [e1, e2]⟩

omit hp in
private theorem hom_ext' {R S : Type*} [CommRing R] [CommRing S] {D : DeltaStructure p R}
    {E : DeltaStructure p S} (f g : D.Hom E) (h : ∀ x, f.toRingHom x = g.toRingHom x) : f = g := by
  obtain ⟨f, hf⟩ := f
  obtain ⟨g, hg⟩ := g
  have : f = g := RingHom.ext h
  subst this; rfl

/-- Test (Example 2.20(1)): `p ∈ ℤ_p` is distinguished, for every δ-structure on `ℤ_p`, since
`δ(p) = 1 - p^(p-1)` is a unit.

See more: Bhatt–Scholze, Prisms and prismatic cohomology, §2.3, Definition 2.19.
Catalogue: nt-def-distinguished-element. -/
theorem isDistinguished_p_padicInt (D : DeltaStructure p ℤ_[p]) :
    D.IsDistinguished (p : ℤ_[p]) := by
  rw [IsDistinguished, delta_natCast_p]
  have h := padic_isUnit_int p (1 - (p : ℤ) ^ (p - 1)) fun hd => by
    have hn : p - 1 ≠ 0 := by have := hp.out.two_le; omega
    have h1 : (p : ℤ) ∣ 1 := by simpa using dvd_add hd (dvd_pow_self (p : ℤ) hn)
    exact hp.out.not_dvd_one (Int.natCast_dvd_natCast.1 (by simpa using h1))
  simpa using h

/-- Non-instance: `p^2 ∈ ℤ_p` is not distinguished (`δ(p^2)` is divisible by `p`).

See more: Bhatt–Scholze, Prisms and prismatic cohomology, §2.3, Definition 2.19.
Catalogue: nt-def-distinguished-element. -/
theorem not_isDistinguished_p_sq (D : DeltaStructure p ℤ_[p]) :
    ¬ D.IsDistinguished ((p : ℤ_[p]) ^ 2) := by
  intro h
  have hpp : (p : ℤ_[p]) ^ p = p * p ^ (p - 1) := (mul_pow_sub_one hp.out.ne_zero _).symm
  have hd : (p : ℤ_[p]) ∣ D.delta ((p : ℤ_[p]) ^ 2) := by
    rw [sq, D.delta_mul, hpp]
    exact ⟨p ^ (p - 1) * D.delta p + p ^ (p - 1) * D.delta p + D.delta p * D.delta p, by ring⟩
  exact padic_not_isUnit_p p (isUnit_of_dvd_unit hd h)

omit hp in
/-- Characterisation: the universal δ-ring with a distinguished element is unique up to unique
isomorphism matching the distinguished elements.

See more: Bhatt–Scholze, Prisms and prismatic cohomology, §2.3, Example 2.21.
Catalogue: nt-con-universal-ring-equipped-with-a-distinguished-element. -/
theorem isUniversalDistinguished_unique {A B : Type u} [CommRing A] [CommRing B]
    {D : DeltaStructure p A} {E : DeltaStructure p B} {a : A} {b : B}
    (hA : D.IsUniversalDistinguished a) (hB : E.IsUniversalDistinguished b) :
    ∃ (f : D.Hom E) (g : E.Hom D), f.toRingHom a = b ∧ g.toRingHom b = a ∧
      (∀ x, g.toRingHom (f.toRingHom x) = x) ∧ ∀ y, f.toRingHom (g.toRingHom y) = y := by
  obtain ⟨f, hf, -⟩ := hA.2.2 B E b hB.1 hB.2.1
  obtain ⟨g, hg, -⟩ := hB.2.2 A D a hA.1 hA.2.1
  obtain ⟨k, -, hk⟩ := hA.2.2 A D a hA.1 hA.2.1
  obtain ⟨l, -, hl⟩ := hB.2.2 B E b hB.1 hB.2.1
  have e1 : homComp p g f = homId p D :=
    (hk _ (by show g.toRingHom (f.toRingHom a) = a; rw [hf, hg])).trans (hk _ rfl).symm
  have e2 : homComp p f g = homId p E :=
    (hl _ (by show f.toRingHom (g.toRingHom b) = b; rw [hg, hf])).trans (hl _ rfl).symm
  exact ⟨f, g, hf, hg, fun x => congrArg (fun h : D.Hom D => h.toRingHom x) e1,
    fun y => congrArg (fun h : E.Hom E => h.toRingHom y) e2⟩

/-- Non-instance: the zero ring with `d = 0` (where `δ(0) = 0` is a unit) is not the universal
δ-ring with a distinguished element, since it maps to no nonzero ring such as `(ℤ_p, p)`.

See more: Bhatt–Scholze, Prisms and prismatic cohomology, §2.3, Example 2.21.
Catalogue: nt-con-universal-ring-equipped-with-a-distinguished-element. -/
theorem not_isUniversalDistinguished_zero :
    ¬ (unitDelta' p).IsUniversalDistinguished (0 : Unit) := by
  intro h
  obtain ⟨g, -, -⟩ := h.2.2 ℤ_[p] (padicDelta p) p (padic_zpAlg p)
    (isDistinguished_p_padicInt p _)
  have h1 := g.toRingHom.map_one
  rw [show (1 : Unit) = 0 from Subsingleton.elim _ _, map_zero] at h1
  exact zero_ne_one h1

/-- `ℤ` (with its unique δ-structure, `φ = id`) is a perfect δ-ring, although `n ↦ n^p` is
not bijective on `ℤ`.

See more: Bhatt–Scholze, Prisms and prismatic cohomology, §2.4, Definition 2.26.
Catalogue: nt-def-perfect-ring. -/
theorem isPerfect_int (D : DeltaStructure p ℤ) : D.IsPerfect := by
  have hφ : D.frobenius = id := funext fun x => by
    have h := delta_intCast' p (intDelta' p) D x
    have hs := frobenius_ofLift p (int_torsionFree' p) (RingHom.id ℤ) (int_lift' p) x
    rw [Int.cast_id, Int.cast_id] at h
    show x ^ p + p * D.delta x = x
    rw [h]; exact hs
  rw [IsPerfect, hφ]; exact Function.bijective_id

/-- `ℤ_p` with `φ = id` is a perfect δ-ring.

See more: Bhatt–Scholze, Prisms and prismatic cohomology, §2.4, Definition 2.26.
Catalogue: nt-def-perfect-ring. -/
theorem isPerfect_padicInt : (padicDelta p).IsPerfect := by
  have hφ : (padicDelta p).frobenius = id :=
    funext (frobenius_ofLift p (padic_torsionFree p) (RingHom.id ℤ_[p]) (padic_lift p))
  rw [IsPerfect, hφ]; exact Function.bijective_id

/-- Non-instance: `ℤ[X]` with `φ(f) = f(X^p)` is not perfect: `φ` is injective but `X` is not in its
image.

See more: Bhatt–Scholze, Prisms and prismatic cohomology, §2.4, Definition 2.26.
Catalogue: nt-def-perfect-ring. -/
theorem not_isPerfect_poly : ¬ (polyDelta' p).IsPerfect := by
  intro h
  obtain ⟨f, hf⟩ := h.2 Polynomial.X
  rw [polyDelta', frobenius_ofLift] at hf
  have hdeg := congrArg Polynomial.natDegree hf
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.natDegree_expand,
    Polynomial.natDegree_X] at hdeg
  exact hp.out.not_dvd_one (Dvd.intro_left _ hdeg)

omit hp in
/-- A perfect δ-ring is its own colimit perfection (`A^perf = A`) via the identity.

See more: Bhatt–Scholze, Prisms and prismatic cohomology, §2.4, Remark 2.27.
Catalogue: nt-con-perfection-of-a-ring. -/
theorem isColimitPerfection_id {A : Type u} [CommRing A] (D : DeltaStructure p A)
    (hD : D.IsPerfect) : IsColimitPerfection (homId p D) :=
  ⟨hD, fun _ _ _ _ g => ⟨g, fun _ => rfl, fun h hh => hom_ext' p h g hh⟩⟩

/-- Non-instance: the identity of `ℤ[X]` (`φ(X) = X^p`) is not its colimit perfection.

See more: Bhatt–Scholze, Prisms and prismatic cohomology, §2.4, Remark 2.27.
Catalogue: nt-con-perfection-of-a-ring. -/
theorem not_isColimitPerfection_id_poly : ¬ IsColimitPerfection (homId p (polyDelta' p)) :=
  fun h => not_isPerfect_poly p h.1

omit hp in
/-- Characterisation: two colimit perfections of the same δ-ring are isomorphic under it.

See more: Bhatt–Scholze, Prisms and prismatic cohomology, §2.4, Remark 2.27.
Catalogue: nt-con-perfection-of-a-ring. -/
theorem isColimitPerfection_unique {A : Type*} {B C : Type u} [CommRing A] [CommRing B]
    [CommRing C] {D : DeltaStructure p A} {E : DeltaStructure p B} {F : DeltaStructure p C}
    (f : D.Hom E) (f' : D.Hom F) (hf : IsColimitPerfection f) (hf' : IsColimitPerfection f') :
    ∃ (u : E.Hom F) (v : F.Hom E), (∀ a, u.toRingHom (f.toRingHom a) = f'.toRingHom a) ∧
      (∀ b, v.toRingHom (u.toRingHom b) = b) ∧ ∀ c, u.toRingHom (v.toRingHom c) = c := by
  obtain ⟨u, hu, -⟩ := hf.2 C F hf'.1 f'
  obtain ⟨v, hv, -⟩ := hf'.2 B E hf.1 f
  obtain ⟨k, -, hk⟩ := hf.2 B E hf.1 f
  obtain ⟨l, -, hl⟩ := hf'.2 C F hf'.1 f'
  have e1 : homComp p v u = homId p E :=
    (hk _ fun a => by
      show v.toRingHom (u.toRingHom (f.toRingHom a)) = f.toRingHom a; rw [hu, hv]).trans
      (hk _ fun _ => rfl).symm
  have e2 : homComp p u v = homId p F :=
    (hl _ fun a => by
      show u.toRingHom (v.toRingHom (f'.toRingHom a)) = f'.toRingHom a; rw [hv, hu]).trans
      (hl _ fun _ => rfl).symm
  exact ⟨u, v, hu, fun b => congrArg (fun h : E.Hom E => h.toRingHom b) e1,
    fun c => congrArg (fun h : F.Hom F => h.toRingHom c) e2⟩

omit hp in
/-- A perfect δ-ring is its own limit perfection (`A_perf = A`) via the identity.

See more: Bhatt–Scholze, Prisms and prismatic cohomology, §2.4, Remark 2.27.
Catalogue: nt-con-perfection-of-a-ring. -/
theorem isLimitPerfection_id {A : Type u} [CommRing A] (D : DeltaStructure p A)
    (hD : D.IsPerfect) : IsLimitPerfection (homId p D) :=
  ⟨hD, fun _ _ _ _ g => ⟨g, fun _ => rfl, fun h hh => hom_ext' p h g hh⟩⟩

/-- Non-instance: the identity of `ℤ[X]` (`φ(X) = X^p`) is not its limit perfection.

See more: Bhatt–Scholze, Prisms and prismatic cohomology, §2.4, Remark 2.27.
Catalogue: nt-con-perfection-of-a-ring. -/
theorem not_isLimitPerfection_id_poly : ¬ IsLimitPerfection (homId p (polyDelta' p)) :=
  fun h => not_isPerfect_poly p h.1

omit hp in
/-- Characterisation: two limit perfections of the same δ-ring are isomorphic over it.

See more: Bhatt–Scholze, Prisms and prismatic cohomology, §2.4, Remark 2.27.
Catalogue: nt-con-perfection-of-a-ring. -/
theorem isLimitPerfection_unique {A : Type*} {B C : Type u} [CommRing A] [CommRing B]
    [CommRing C] {D : DeltaStructure p A} {E : DeltaStructure p B} {F : DeltaStructure p C}
    (f : E.Hom D) (f' : F.Hom D) (hf : IsLimitPerfection f) (hf' : IsLimitPerfection f') :
    ∃ (u : F.Hom E) (v : E.Hom F), (∀ c, f.toRingHom (u.toRingHom c) = f'.toRingHom c) ∧
      (∀ c, v.toRingHom (u.toRingHom c) = c) ∧ ∀ b, u.toRingHom (v.toRingHom b) = b := by
  obtain ⟨u, hu, -⟩ := hf.2 C F hf'.1 f'
  obtain ⟨v, hv, -⟩ := hf'.2 B E hf.1 f
  obtain ⟨k, -, hk⟩ := hf.2 B E hf.1 f
  obtain ⟨l, -, hl⟩ := hf'.2 C F hf'.1 f'
  have e1 : homComp p u v = homId p E :=
    (hk _ fun b => by
      show f.toRingHom (u.toRingHom (v.toRingHom b)) = f.toRingHom b; rw [hu, hv]).trans
      (hk _ fun _ => rfl).symm
  have e2 : homComp p v u = homId p F :=
    (hl _ fun c => by
      show f'.toRingHom (v.toRingHom (u.toRingHom c)) = f'.toRingHom c; rw [hv, hu]).trans
      (hl _ fun _ => rfl).symm
  exact ⟨u, v, hu, fun c => congrArg (fun h : F.Hom F => h.toRingHom c) e2,
    fun b => congrArg (fun h : E.Hom E => h.toRingHom b) e1⟩

end DeltaStructure

section DividedPower

variable (p : ℕ) {A : Type*} [CommRing A]

/-- `γ_0(x) = 1` and `γ_1(x) = x`.

See more: Bhatt–Scholze, Prisms and prismatic cohomology, §2.5, unnumbered.
Catalogue: nt-def-divided-power. -/
theorem dividedPower_zero_one (x : A) :
    dividedPower p 0 x = 1 ∧ dividedPower p 1 x = algebraMap A (Localization.Away (p : A)) x := by
  simp [dividedPower, Ring.inverse_one]

/-- Characterisation: for a `ℤ_(p)`-algebra `A`, `n! γ_n(x) = x^n` in `A[1/p]`.

See more: Bhatt–Scholze, Prisms and prismatic cohomology, §2.5, unnumbered.
Catalogue: nt-def-divided-power. -/
theorem factorial_mul_dividedPower [hp : Fact p.Prime]
    (hA : ∀ n : ℕ, n.Coprime p → IsUnit (n : A)) (n : ℕ) (x : A) :
    (n ! : Localization.Away (p : A)) * dividedPower p n x =
      algebraMap A (Localization.Away (p : A)) x ^ n := by
  have hpu : IsUnit (p : Localization.Away (p : A)) := by
    simpa using IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (p : A)) (p : A)
  have hmu : IsUnit ((ordCompl[p] n !) : Localization.Away (p : A)) := by
    have h := (hA _ (coprime_ordCompl hp.out (factorial_ne_zero n)).symm).map
      (algebraMap A (Localization.Away (p : A)))
    simpa using h
  have hu : IsUnit (n ! : Localization.Away (p : A)) := by
    rw [← ordProj_mul_ordCompl_eq_self (n !) p, Nat.cast_mul, Nat.cast_pow]
    exact (hpu.pow _).mul hmu
  rw [dividedPower, ← mul_assoc, Ring.mul_inverse_cancel _ hu, one_mul]

open Classical in
/-- Agreement: `γ_n` is Mathlib's `x^n/n!` family `DividedPowers.OfInvertibleFactorial.dpow` on the
unit ideal of `A[1/p]`, evaluated at the image of `x`.

See more: Bhatt–Scholze, Prisms and prismatic cohomology, §2.5, unnumbered.
Catalogue: nt-def-divided-power. -/
theorem dividedPower_eq_dpow (n : ℕ) (x : A) :
    dividedPower p n x = DividedPowers.OfInvertibleFactorial.dpow ⊤ n
      (algebraMap A (Localization.Away (p : A)) x) := by
  rw [DividedPowers.OfInvertibleFactorial.dpow_eq_of_mem Submodule.mem_top]; rfl

end DividedPower

