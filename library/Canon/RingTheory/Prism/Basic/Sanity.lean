import Canon.RingTheory.Prism.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Padics.RingHoms

open CategoryTheory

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

/-- The δ-structure `δ(x) = (ψ(x) - x^p)/p` of a Frobenius lift on a `p`-torsionfree
ring. -/
noncomputable def ofLift {R : Type*} [CommRing R]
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
      linear_combination
        ψ y * hs x + (x ^ p + p * (exists_delta_of_lift' p ψ hψ).choose x) * hs y - h)
    delta_add := fun x y => cancel _ _ (by
      have h := hs (x + y); rw [map_add] at h
      linear_combination hs x + hs y - h - mul_binomialCorrection' p x y) }

theorem frobenius_ofLift {R : Type*} [CommRing R] (hR : ∀ r : R, (p : R) * r = 0 → r = 0)
    (ψ : R →+* R) (hψ : ∀ x, ∃ r, ψ x = x ^ p + p * r) (x : R) :
    (ofLift p hR ψ hψ).frobenius x = ψ x :=
  ((exists_delta_of_lift' p ψ hψ).choose_spec x).symm

theorem padic_not_isUnit_p : ¬ IsUnit (p : ℤ_[p]) := by
  have h : (p : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
    rw [PadicInt.maximalIdeal_eq_span_p]; exact Ideal.subset_span rfl
  exact (IsLocalRing.mem_maximalIdeal _).1 h

theorem padic_torsionFree : ∀ r : ℤ_[p], (p : ℤ_[p]) * r = 0 → r = 0 :=
  fun _ h => (mul_eq_zero.1 h).resolve_left (by exact_mod_cast hp.out.ne_zero)

theorem padic_lift (x : ℤ_[p]) : ∃ r, RingHom.id ℤ_[p] x = x ^ p + p * r := by
  have hmem : x - x ^ p ∈ RingHom.ker (PadicInt.toZMod : ℤ_[p] →+* ZMod p) := by
    rw [RingHom.mem_ker, map_sub, map_pow, ZMod.pow_card, sub_self]
  rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hmem
  obtain ⟨r, hr⟩ := hmem
  exact ⟨r, by rw [RingHom.id_apply]; linear_combination hr⟩

/-- The δ-structure on `ℤ_p` with Frobenius `id`, `δ(x) = (x - x^p)/p`. -/
noncomputable def padicDelta : DeltaStructure p ℤ_[p] :=
  ofLift p (padic_torsionFree p) (RingHom.id ℤ_[p]) (padic_lift p)

theorem rat_torsionFree : ∀ r : ℚ, (p : ℚ) * r = 0 → r = 0 :=
  fun _ h => (mul_eq_zero.1 h).resolve_left (by exact_mod_cast hp.out.ne_zero)

theorem rat_lift (x : ℚ) : ∃ r, RingHom.id ℚ x = x ^ p + p * r := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  exact ⟨(x - x ^ p) * (p : ℚ)⁻¹, by
    rw [RingHom.id_apply, mul_left_comm, mul_inv_cancel₀ hp0, mul_one]; ring⟩

/-- The δ-structure on `ℚ` with Frobenius `id`. -/
noncomputable def ratDelta : DeltaStructure p ℚ :=
  ofLift p (rat_torsionFree p) (RingHom.id ℚ) (rat_lift p)

theorem prism_int_torsionFree : ∀ r : ℤ, (p : ℤ) * r = 0 → r = 0 :=
  fun _ h => (mul_eq_zero.1 h).resolve_left (by exact_mod_cast hp.out.ne_zero)

theorem prism_int_lift (x : ℤ) : ∃ r, RingHom.id ℤ x = x ^ p + p * r := by
  have h : ((x - x ^ p : ℤ) : ZMod p) = 0 := by push_cast; rw [ZMod.pow_card, sub_self]
  obtain ⟨r, hr⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 h
  exact ⟨r, by rw [RingHom.id_apply]; linear_combination hr⟩

/-- The δ-structure on `ℤ` with Frobenius `id` (Fermat), `δ(x) = (x - x^p)/p`. -/
noncomputable def prismIntDelta : DeltaStructure p ℤ :=
  ofLift p (prism_int_torsionFree p) (RingHom.id ℤ) (prism_int_lift p)

omit hp in
/-- The zero δ-ring. -/
def prismUnitDelta : DeltaStructure p Unit where
  delta _ := 0
  delta_zero := rfl
  delta_one := rfl
  delta_mul _ _ := Subsingleton.elim _ _
  delta_add _ _ := Subsingleton.elim _ _

end DeltaStructure

open DeltaStructure

/-- Classical `J`-adic completeness gives the derived completeness clause of a prism: for `f ∈ J`,
`(x_n) ↦ (x_n - f x_{n+1})` is bijective on `∏_ℕ A`. -/
theorem bijective_of_isAdicComplete {A : Type*} [CommRing A] (J : Ideal A) [IsAdicComplete J A]
    {f : A} (hf : f ∈ J) : Function.Bijective fun x : ℕ → A => fun n => x n - f * x (n + 1) := by
  have mem : ∀ (k : ℕ) (a : A), a ∈ (J ^ k • ⊤ : Submodule A A) ↔ a ∈ J ^ k := fun k a =>
    ⟨fun h => Submodule.smul_le.2 (fun r hr n _ => (J ^ k).mul_mem_right n hr) h,
      fun h => by simpa using Submodule.smul_mem_smul h (Submodule.mem_top (x := (1 : A)))⟩
  have haus : ∀ a : A, (∀ k, a ∈ J ^ k) → a = 0 := fun a h =>
    IsHausdorff.haus' (I := J) a fun k => SModEq.zero.2 ((mem k a).2 (h k))
  constructor
  · intro x y hxy
    have hz : ∀ n, x n - y n = f * (x (n + 1) - y (n + 1)) := fun n => by
      have h := congrFun hxy n; simp only at h; linear_combination h
    have key : ∀ k n, x n - y n ∈ J ^ k := by
      intro k; induction k with
      | zero => intro n; simp
      | succ k ih => intro n; rw [hz n, pow_succ']; exact Ideal.mul_mem_mul hf (ih (n + 1))
    funext n; exact sub_eq_zero.1 (haus _ (fun k => key k n))
  · intro y
    let t : ℕ → ℕ → A := fun m =>
      Nat.rec (motive := fun _ => ℕ → A) (fun _ => 0) (fun _ g n => y n + f * g (n + 1)) m
    have t_succ : ∀ m n, t (m + 1) n = y n + f * t m (n + 1) := fun _ _ => rfl
    have cauchy : ∀ m d n, t (m + d) n - t m n ∈ J ^ m := by
      intro m d; induction m with
      | zero => intro n; simp
      | succ m ih =>
        intro n
        rw [show m + 1 + d = (m + d) + 1 by omega, t_succ, t_succ,
          show y n + f * t (m + d) (n + 1) - (y n + f * t m (n + 1)) =
            f * (t (m + d) (n + 1) - t m (n + 1)) by ring, pow_succ']
        exact Ideal.mul_mem_mul hf (ih (n + 1))
    have lim : ∀ n, ∃ L : A, ∀ m, t m n ≡ L [SMOD (J ^ m • ⊤ : Submodule A A)] := fun n =>
      IsPrecomplete.prec' (I := J) (fun m => t m n) fun {m m'} h => by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
        refine SModEq.sub_mem.2 ((mem _ _).2 ?_)
        rw [← neg_sub]; exact neg_mem (cauchy m d n)
    choose z hz using lim
    refine ⟨z, funext fun n => sub_eq_zero.1 (haus _ fun k => ?_)⟩
    have ha : z n - t (k + 1) n ∈ J ^ k := by
      have h := (mem _ _).1 (SModEq.sub_mem.1 (hz n (k + 1)))
      rw [← neg_sub] at h
      exact Ideal.pow_le_pow_right (Nat.le_succ k) (by simpa using neg_mem h)
    have hb : z (n + 1) - t k (n + 1) ∈ J ^ k := by
      have h := (mem _ _).1 (SModEq.sub_mem.1 (hz (n + 1) k))
      rw [← neg_sub] at h
      simpa using neg_mem h
    have e : z n - f * z (n + 1) - y n = (z n - t (k + 1) n) - f * (z (n + 1) - t k (n + 1)) := by
      rw [t_succ]; ring
    rw [e]; exact sub_mem ha (Ideal.mul_mem_left _ f hb)

/-- A principal ideal `(a)` generated by a non-zero-divisor is an invertible module. -/
theorem invertible_span_singleton {A : Type u} [CommRing A] (a : A)
    (ha : ∀ r : A, a * r = 0 → r = 0) : Module.Invertible A (Ideal.span {a}) := by
  have hinj : Function.Injective (LinearMap.toSpanSingleton A A a) := by
    intro x y h
    have h' : x * a = y * a := by simpa using h
    exact sub_eq_zero.1 (ha _ (by linear_combination h'))
  exact Module.Invertible.congr ((LinearEquiv.ofInjective _ hinj).trans
    (LinearEquiv.ofEq _ _ (LinearMap.span_singleton_eq_range A A a).symm))

namespace DeltaPair

variable (p : ℕ) [hp : Fact p.Prime]

/-- The δ-pair `(ℤ_p, J)`, Frobenius `id`. -/
noncomputable abbrev padicPair (J : Ideal ℤ_[p]) : DeltaPair.{0} p where
  carrier := ℤ_[p]
  delta := padicDelta p
  ideal := J

omit hp in
/-- Test (Example 3.3): `(A, (p))` is a prism for every `p`-torsionfree, `p`-adically complete
δ-ring `A`.
Catalogue: nt-def-prism. -/
theorem isPrism_span_natCast {A : Type u} [CommRing A] (D : DeltaStructure p A)
    (htf : ∀ r : A, (p : A) * r = 0 → r = 0) [IsAdicComplete (Ideal.span {(p : A)}) A] :
    ({ carrier := A, delta := D, ideal := Ideal.span {(p : A)} } : DeltaPair.{u} p).IsPrism where
  invertible := invertible_span_singleton _ htf
  derivedComplete f hf := by
    have hf' : f ∈ Ideal.span {(p : A)} ⊔ Ideal.span {(p : A)} := hf
    rw [sup_idem] at hf'
    exact bijective_of_isAdicComplete _ hf'
  mem_sup_frobenius := Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)

/-- Non-instance: `(ℤ_p, (p²))` is not a prism, since `p ∉ (p²) + φ((p²)) = (p²)`.
Catalogue: nt-def-prism. -/
theorem not_isPrism_padic_sq : ¬ (padicPair p (Ideal.span {(p : ℤ_[p]) ^ 2})).IsPrism := by
  intro h
  have hle : Ideal.span ((padicDelta p).frobenius '' Ideal.span {(p : ℤ_[p]) ^ 2}) ≤
      Ideal.span {(p : ℤ_[p]) ^ 2} := by
    rw [Ideal.span_le]; rintro _ ⟨x, hx, rfl⟩
    rw [padicDelta, frobenius_ofLift]; exact hx
  have h2 : (p : ℤ_[p]) ∈ Ideal.span {(p : ℤ_[p]) ^ 2} := sup_le le_rfl hle h.mem_sup_frobenius
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 h2
  apply padic_not_isUnit_p p
  have h3 := padic_torsionFree p (c * p - 1) (by linear_combination hc)
  exact IsUnit.of_mul_eq_one c (by linear_combination h3)

/-- Non-instance: `(ℚ, (p))` is not a prism: `ℚ` is not derived `p`-complete, since
`(p^{-n})_n` lies in `lim(⋯ →p ℚ →p ℚ)`.
Catalogue: nt-def-prism. -/
theorem not_isPrism_rat :
    ¬ ({ carrier := ℚ, delta := ratDelta p, ideal := Ideal.span {(p : ℚ)} } :
      DeltaPair.{0} p).IsPrism := by
  intro h
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have key : ∀ n : ℕ, ((p : ℚ)⁻¹) ^ n - p * ((p : ℚ)⁻¹) ^ (n + 1) = 0 := fun n => by
    rw [pow_succ, mul_left_comm, mul_inv_cancel₀ hp0, mul_one, sub_self]
  have h0 := (h.derivedComplete (p : ℚ) (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))).1
    (a₁ := fun n : ℕ => ((p : ℚ)⁻¹) ^ n) (a₂ := 0)
    (funext fun n => by simp only [Pi.zero_apply, mul_zero, sub_zero]; exact key n)
  have h1 := congrFun h0 0
  simp at h1

omit hp in
/-- Degenerate: the zero ring with its unique ideal is a prism.
Catalogue: nt-def-prism. -/
theorem isPrism_zero :
    ({ carrier := Unit, delta := prismUnitDelta p, ideal := ⊤ } : DeltaPair.{0} p).IsPrism where
  invertible := Module.Invertible.congr (M := Unit) (LinearEquiv.ofSubsingleton _ _)
  derivedComplete _ _ :=
    ⟨Function.injective_of_subsingleton _, fun y => ⟨y, Subsingleton.elim _ _⟩⟩
  mem_sup_frobenius := Ideal.mem_sup_left Submodule.mem_top

/-- Maps of δ-pairs: the identity of `ℤ_p` is a map `(ℤ_p, 0) → (ℤ_p, ℤ_p)`.
Catalogue: nt-def-pair. -/
theorem nonempty_hom_bot_top : Nonempty ((padicPair p ⊥).Hom (padicPair p ⊤)) :=
  ⟨{ toRingHom := RingHom.id _, map_delta' := fun _ => rfl, map_ideal := le_top }⟩

/-- Non-instance: there is no map of δ-pairs `(ℤ_p, ℤ_p) → (ℤ_p, 0)`, since `1 ∈ ℤ_p` must go
into `0`.
Catalogue: nt-def-pair. -/
theorem isEmpty_hom_top_bot : IsEmpty ((padicPair p ⊤).Hom (padicPair p ⊥)) := by
  refine ⟨fun g => ?_⟩
  have h := g.map_ideal (Ideal.mem_map_of_mem g.toRingHom (Submodule.mem_top (x := (1 : ℤ_[p]))))
  rw [map_one] at h
  exact one_ne_zero (α := ℤ_[p]) (Ideal.mem_bot.1 h)

end DeltaPair

namespace Prism

variable (p : ℕ) [hp : Fact p.Prime]

/-- The crystalline prism `(ℤ_p, (p))`. -/
noncomputable abbrev padicPrism : Prism.{0} p where
  toDeltaPair := DeltaPair.padicPair p (Ideal.span {(p : ℤ_[p])})
  isPrism := by
    have : IsAdicComplete (Ideal.span {(p : ℤ_[p])}) ℤ_[p] := by
      rw [← PadicInt.maximalIdeal_eq_span_p]; infer_instance
    exact DeltaPair.isPrism_span_natCast p (padicDelta p) (padic_torsionFree p)

omit hp in
/-- The zero prism. -/
abbrev zeroPrism : Prism.{0} p where
  toDeltaPair := { carrier := Unit, delta := prismUnitDelta p, ideal := ⊤ }
  isPrism := DeltaPair.isPrism_zero p

/-- Test (Example 3.3): `(ℤ_p, (p))` is a crystalline prism.
Catalogue: nt-def-crystalline-prism. -/
theorem isCrystalline_padic : (padicPrism p).IsCrystalline := rfl

omit hp in
/-- Test, the other direction: the ring of a crystalline prism is `p`-torsionfree (because `(p)`
is an invertible ideal).
Catalogue: nt-def-crystalline-prism. -/
theorem torsionFree_of_isCrystalline (P : Prism.{u} p) (h : P.IsCrystalline) :
    ∀ a : P.carrier, (p : P.carrier) * a = 0 → a = 0 := by
  have := P.isPrism.invertible
  intro a ha
  refine FaithfulSMul.eq_of_smul_eq_smul (α := P.ideal) fun x => ?_
  obtain ⟨x, hx⟩ := x
  have hx' : x ∈ Ideal.span {(p : P.carrier)} := h ▸ hx
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hx'
  refine Subtype.ext ?_
  show a * (c * p) = 0 * (c * p)
  linear_combination c * ha

omit hp in
/-- Source (Definition 3.2(2)): a crystalline prism is orientable, with orientation `p`.
Catalogue: nt-def-crystalline-prism. -/
theorem isOrientable_of_isCrystalline (P : Prism.{u} p) (h : P.IsCrystalline) : P.IsOrientable :=
  ⟨⟨p, h⟩⟩

omit hp in
/-- Source (Definition 3.2(2)): a crystalline prism is bounded, with `p¹` killing `A/I`.
Catalogue: nt-def-bounded-prism. -/
theorem isBounded_of_isCrystalline (P : Prism.{u} p) (h : P.IsCrystalline) : P.IsBounded := by
  refine ⟨1, fun x _ => ?_⟩
  have h0 : (p : P.carrier ⧸ P.ideal) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk P.ideal), Ideal.Quotient.eq_zero_iff_mem, h]
    exact Ideal.mem_span_singleton_self _
  rw [h0, pow_one, zero_mul]

omit hp in
/-- Degenerate: the zero prism is bounded.
Catalogue: nt-def-bounded-prism. -/
theorem isBounded_zero : (zeroPrism p).IsBounded :=
  ⟨0, fun x _ => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [pow_zero, one_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact Submodule.mem_top⟩

omit hp in
/-- Agreement: a prism admits an orientation iff it is orientable (its ideal is principal).
Catalogue: nt-def-orientable-prism. -/
theorem nonempty_orientation_iff (P : Prism.{u} p) : Nonempty P.Orientation ↔ P.IsOrientable :=
  ⟨fun ⟨o⟩ => ⟨⟨o.1, o.2⟩⟩, fun ⟨⟨d, hd⟩⟩ => ⟨⟨d, hd⟩⟩⟩

omit hp in
/-- Degenerate: the zero prism is crystalline.
Catalogue: nt-def-crystalline-prism. -/
theorem isCrystalline_zero : (zeroPrism p).IsCrystalline :=
  Subsingleton.elim _ _

omit hp in
/-- Degenerate: the zero prism is orientable, with orientation `0`.
Catalogue: nt-def-orientable-prism. -/
theorem isOrientable_zero : (zeroPrism p).IsOrientable :=
  ⟨⟨0, Subsingleton.elim _ _⟩⟩

/-- Non-instance: `0` is not an orientation of `(ℤ_p, (p))`; an orientation generates `I`, it is not
merely an element of `I`.
Catalogue: nt-def-orientable-prism. -/
theorem orientation_padic_ne_zero (o : (padicPrism p).Orientation) : o.1 ≠ 0 := by
  obtain ⟨d, hd⟩ := o
  rintro (h0 : d = 0)
  subst h0
  have h1 : (p : ℤ_[p]) ∈ (padicPrism p).ideal := Ideal.mem_span_singleton_self _
  rw [hd, Ideal.mem_span_singleton'] at h1
  obtain ⟨c, hc⟩ := h1
  exact (show (p : ℤ_[p]) ≠ 0 by exact_mod_cast hp.out.ne_zero) (hc.symm.trans (mul_zero c))

/-- The map of prisms `(ℤ_p, (p)) → 0`. -/
noncomputable def toZero : (padicPrism p).Hom (zeroPrism p) where
  toRingHom :=
    { toFun := fun _ => (), map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl }
  map_delta' _ := rfl
  map_ideal := le_top

omit hp in
/-- Degenerate: the identity map of a prism is flat (`A` is a projective `A`-module).
Catalogue: nt-def-faithfully-flat-map-of-prisms. -/
theorem Hom.isFlat_id (P : Prism.{u} p) :
    Prism.Hom.IsFlat (P := P) (Q := P) (DeltaPair.Hom.id P.toDeltaPair) := by
  intro N _ n
  refine @isZero_Tor'_succ_of_projective (ModuleCat.{u} P.carrier) _ _ _ _ _ _ N ?_ n
  exact ModuleCat.projective_of_free (Module.Basis.singleton Unit P.carrier)

/-- The map `(ℤ_p, (p)) → 0` is flat (the zero module is projective).
Catalogue: nt-def-faithfully-flat-map-of-prisms. -/
theorem Hom.isFlat_toZero : (toZero p).IsFlat := by
  intro N _ n
  refine @isZero_Tor'_succ_of_projective (ModuleCat.{0} ℤ_[p]) _ _ _ _ _ _ N ?_ n
  exact ModuleCat.projective_of_free (Module.Basis.empty (ι := Empty) (R := ℤ_[p]) (M := Unit))

/-- Non-instance: the map `(ℤ_p, (p)) → 0` is not faithfully flat, although it is flat
(`Hom.isFlat_toZero`): `𝔽_p → 0` is not faithfully flat.
Catalogue: nt-def-faithfully-flat-map-of-prisms. -/
theorem Hom.not_isFaithfullyFlat_toZero : ¬ (toZero p).IsFaithfullyFlat := by
  rintro ⟨-, h⟩
  have hsub : ∀ x y : Unit ⧸ (padicPrism p).adicIdeal.map (toZero p).toRingHom, x = y := by
    intro x y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact congrArg _ (Subsingleton.elim a b)
  have h1 : Ideal.Quotient.mk (padicPrism p).adicIdeal (1 : ℤ_[p]) = 0 := h.injective (hsub _ _)
  rw [Ideal.Quotient.eq_zero_iff_mem] at h1
  have h2 : (1 : ℤ_[p]) ∈ Ideal.span {(p : ℤ_[p])} ⊔ Ideal.span {(p : ℤ_[p])} := h1
  rw [sup_idem, Ideal.mem_span_singleton'] at h2
  obtain ⟨c, hc⟩ := h2
  exact padic_not_isUnit_p p (IsUnit.of_mul_eq_one c (by rw [mul_comm]; exact hc))

end Prism

namespace DeltaPair

/-- Model (Example 3.3): the δ-pair `(ℤ_3, (3))`, Frobenius `id`, `δ(x) = (x - x³)/3`.
Catalogue: nt-def-pair. -/
noncomputable abbrev padicThreePair : DeltaPair.{0} 3 :=
  padicPair 3 (Ideal.span {((3 : ℕ) : ℤ_[3])})

/-- Model: the identity δ-map of `ℤ_3`, a map of δ-pairs `(ℤ_3, (3)) → (ℤ_3, (3))`.
Catalogue: nt-def-pair. -/
noncomputable def padicThreePairHom : padicThreePair.Hom padicThreePair where
  toRingHom := RingHom.id ℤ_[3]
  map_delta' _ := rfl
  map_ideal := by rw [Ideal.map_id]

/-- Model: the δ-pair `(ℤ, (3))`, Frobenius `id` (Fermat), `δ(x) = (x - x³)/3`.
Catalogue: nt-def-pair. -/
noncomputable abbrev intThreePair : DeltaPair.{0} 3 where
  carrier := ℤ
  delta := prismIntDelta 3
  ideal := Ideal.span {((3 : ℕ) : ℤ)}

/-- Model: the canonical ring map `ℤ → ℤ_3`, a map of δ-pairs `(ℤ, (3)) → (ℤ_3, (3))`. Both
Frobenius lifts are `id`, so `3 δ(x) = x - x³` on both sides, and `ℤ_3` is `3`-torsionfree.
Catalogue: nt-def-pair. -/
noncomputable def intToPadicThreeHom : intThreePair.Hom padicThreePair where
  toRingHom := Int.castRingHom ℤ_[3]
  map_delta' x := by
    have h1 : (prismIntDelta 3).frobenius x = x :=
      frobenius_ofLift 3 (prism_int_torsionFree 3) (RingHom.id ℤ) (prism_int_lift 3) x
    have h2 : (padicDelta 3).frobenius (x : ℤ_[3]) = x :=
      frobenius_ofLift 3 (padic_torsionFree 3) (RingHom.id ℤ_[3]) (padic_lift 3) x
    unfold DeltaStructure.frobenius at h1 h2
    have h1' := congrArg (Int.cast : ℤ → ℤ_[3]) h1
    push_cast at h1' h2
    refine sub_eq_zero.1 (padic_torsionFree 3 _ ?_)
    change ((3 : ℕ) : ℤ_[3]) * (((prismIntDelta 3).delta x : ℤ) - (padicDelta 3).delta (x : ℤ_[3])) = 0
    push_cast
    linear_combination h1' - h2
  map_ideal := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]

/-- Model (Example 3.3): `(ℤ_3, (3))` is a prism (`ℤ_3` is `3`-torsionfree and `3`-adically
complete).
Catalogue: nt-def-prism. -/
theorem isPrism_padicThreePair : padicThreePair.IsPrism := by
  have : IsAdicComplete (Ideal.span {((3 : ℕ) : ℤ_[3])}) ℤ_[3] := by
    rw [← PadicInt.maximalIdeal_eq_span_p]; infer_instance
  exact isPrism_span_natCast 3 (padicDelta 3) (padic_torsionFree 3)

end DeltaPair

/-- Model (Example 3.3): the crystalline prism `(ℤ_3, (3))`.
Catalogue: nt-def-prism. -/
noncomputable def Prism.padicThreePrism : Prism.{0} 3 where
  toDeltaPair := DeltaPair.padicThreePair
  isPrism := DeltaPair.isPrism_padicThreePair

