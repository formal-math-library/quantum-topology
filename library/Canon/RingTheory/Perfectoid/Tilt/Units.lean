import Canon.RingTheory.Perfectoid.Tilt.Sequence
import Mathlib.RingTheory.Teichmuller

universe u v w

namespace PreTilt

variable {O : Type u} [CommRing O] (p : ℕ) [Fact p.Prime] [Fact (¬IsUnit (p : O))]

/-- The coordinate `x ↦ x⁽ⁿ⁾ ∈ O` of `x ∈ R = R(O/pO)` in the description of `R` by `p`-power
compatible sequences `(x⁽ⁿ⁾)_{n ∈ ℕ}` of `O` (Fontaine–Ouyang, Proposition 4.3), for `O` separated
and complete for the `p`-adic topology: the `n`-th term of the preimage of `x` under Mathlib's
bijection `R(O) ≃* R(O/pO)`, `(x⁽ⁿ⁾)_n ↦ (x⁽ⁿ⁾ mod p)_n`. It is multiplicative,
`(xy)⁽ⁿ⁾ = x⁽ⁿ⁾y⁽ⁿ⁾`, and `x⁽⁰⁾` is Mathlib's `PreTilt.untilt x`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Remark 4.4.
Catalogue: nt-not-componentwise-notation-x-x-n-x-n-and-ring-operations-via-the. -/
noncomputable def untiltCoeff [IsAdicComplete (Ideal.span {(p : O)}) O] (n : ℕ) :
    PreTilt O p →* O :=
  (Perfection.coeffMonoidHom O p n).comp
    (Perfection.quotientMulEquiv p (Ideal.span {(p : O)})).symm.toMonoidHom

/-- The ring map `R(O/pO) → R(O'/pO')` induced by a ring map `f : O → O'`, componentwise on the
sequences `x = (x_n)`: `f` maps `pO` into `pO'`, hence induces `O/pO → O'/pO'`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §4.2.1, p. 73, prose.
Catalogue: nt-con-galois-action-on-the-tilt. -/
def map {O' : Type v} [CommRing O'] [Fact (¬IsUnit (p : O'))] (f : O →+* O') :
    PreTilt O p →+* PreTilt O' p :=
  Perfection.map p (Ideal.quotientMap _ f ((Ideal.span_singleton_le_iff_mem _).2 (by
    rw [Ideal.mem_comap, map_natCast]; exact Ideal.mem_span_singleton_self _)))

/-- The natural action on `R = R(O/pO)` of a monoid `G` acting on `O` by ring maps, componentwise
on the sequences `x = (x_n)`: `(g • x)_n = g • x_n`. For `G = G_{K_0} = Gal(K̄/K_0)` acting on
`O = O_C` this is the Galois action on `R`; its action on `Fr R` is Mathlib's
`IsFractionRing.mulSemiringAction`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §4.2.1, p. 73, prose.
Catalogue: nt-con-galois-action-on-the-tilt. -/
instance instMulSemiringAction (G : Type w) [Monoid G] [MulSemiringAction G O] :
    MulSemiringAction G (PreTilt O p) where
  smul g x := map p (MulSemiringAction.toRingHom G O g) x
  one_smul x := Perfection.ext fun n => by
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (Perfection.coeff (ModP O p) p n x)
    have hI : Ideal.span {(p : O)} ≤
        (Ideal.span {(p : O)}).comap (MulSemiringAction.toRingHom G O 1) :=
      (Ideal.span_singleton_le_iff_mem _).2 (by
        rw [Ideal.mem_comap, map_natCast]; exact Ideal.mem_span_singleton_self _)
    change Ideal.quotientMap _ (MulSemiringAction.toRingHom G O 1) hI
      (Perfection.coeff (ModP O p) p n x) = _
    rw [← ha, Ideal.quotientMap_mk, MulSemiringAction.toRingHom_apply, one_smul]
  mul_smul g h x := Perfection.ext fun n => by
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (Perfection.coeff (ModP O p) p n x)
    have hI (σ : O →+* O) : Ideal.span {(p : O)} ≤ (Ideal.span {(p : O)}).comap σ :=
      (Ideal.span_singleton_le_iff_mem _).2 (by
        rw [Ideal.mem_comap, map_natCast]; exact Ideal.mem_span_singleton_self _)
    change Ideal.quotientMap _ (MulSemiringAction.toRingHom G O (g * h)) (hI _)
        (Perfection.coeff (ModP O p) p n x) =
      Ideal.quotientMap _ (MulSemiringAction.toRingHom G O g) (hI _)
        (Ideal.quotientMap _ (MulSemiringAction.toRingHom G O h) (hI _)
          (Perfection.coeff (ModP O p) p n x))
    rw [← ha, Ideal.quotientMap_mk, Ideal.quotientMap_mk, Ideal.quotientMap_mk]
    simp only [MulSemiringAction.toRingHom_apply, mul_smul]
  smul_zero g := map_zero (map p (MulSemiringAction.toRingHom G O g))
  smul_add g := map_add (map p (MulSemiringAction.toRingHom G O g))
  smul_one g := map_one (map p (MulSemiringAction.toRingHom G O g))
  smul_mul g := map_mul (map p (MulSemiringAction.toRingHom G O g))

end PreTilt

namespace AddValuation

variable {A : Type u} [CommRing A] (v : AddValuation A (WithTop ℝ))

/-- The subgroup `{u ∈ Aˣ | v(u − 1) > 0 and v(u − 1) ≥ r}` of the units of a ring `A` with a
valuation `v : A → ℝ ∪ {+∞}`: the principal units of level `≥ r`. For `r ≤ 0` it is the group
`1 + m_v` of principal units; for `r = +∞` it is trivial when `v(a) = +∞` only at `a = 0` (for
`A` a field, or `A = R` with `v_R`), but not in general: for a valuation with nonzero support every
`1 + ε` with `ε` in the support lies in it. The source's `U_R^1` is the case `A = R`, `v = v_R`,
`r = v(p) = 1`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §4.1.3, p. 72, prose.
Catalogue: nt-def-the-subgroup-u-r-1-x-r-v-x-1-1-and-its-pro-p-structure. -/
def unitsFiltration (r : WithTop ℝ) : Subgroup Aˣ where
  carrier := {u | 0 < v ((u : A) - 1) ∧ r ≤ v ((u : A) - 1)}
  one_mem' := by
    change 0 < v ((1 : Aˣ) - 1 : A) ∧ r ≤ v ((1 : Aˣ) - 1 : A)
    rw [Units.val_one, sub_self, map_zero]
    exact ⟨WithTop.coe_lt_top 0, le_top⟩
  mul_mem' := by
    intro x y hx hy
    have hx0 : v (x : A) = 0 := by
      rw [← sub_add_cancel (x : A) 1, map_add_eq_of_lt_right v (by rw [map_one]; exact hx.1),
        map_one]
    have key : min (v ((y : A) - 1)) (v ((x : A) - 1)) ≤ v (((x * y : Aˣ) : A) - 1) := by
      have := v.map_add ((x : A) * ((y : A) - 1)) ((x : A) - 1)
      rwa [map_mul, hx0, zero_add, mul_sub, mul_one, sub_add_sub_cancel, ← Units.val_mul] at this
    exact ⟨lt_of_lt_of_le (lt_min hy.1 hx.1) key, le_trans (le_min hy.2 hx.2) key⟩
  inv_mem' := by
    intro x hx
    have hx0 : v (x : A) = 0 := by
      rw [← sub_add_cancel (x : A) 1, map_add_eq_of_lt_right v (by rw [map_one]; exact hx.1),
        map_one]
    have hxi : v ((x⁻¹ : Aˣ) : A) = 0 := by
      have h1 := v.map_mul (x : A) ((x⁻¹ : Aˣ) : A)
      rwa [Units.mul_inv, map_one, hx0, zero_add, eq_comm] at h1
    have key : v (((x⁻¹ : Aˣ) : A) - 1) = v ((x : A) - 1) := by
      rw [show ((x⁻¹ : Aˣ) : A) - 1 = ((x⁻¹ : Aˣ) : A) * (1 - (x : A)) by
          rw [mul_sub, mul_one, Units.inv_mul], map_mul, hxi, zero_add, map_sub_swap]
    exact ⟨key ▸ hx.1, key ▸ hx.2⟩

/-- The group of principal units `U^+ = 1 + m_v = {u ∈ Aˣ | v(u − 1) > 0}` of a ring `A` with a
valuation `v : A → ℝ ∪ {+∞}`. For `A = O_C` with the valuation of `C` it is `U_C^+ = 1 + m_C`;
for `A = R` with Fontaine's `v_R` it is `U_R^+ = 1 + m_R`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §4.1.3, p. 72, prose.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §4.1.3, p. 72, prose.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, p. 117, prose.
See more: Fontaine, *Le corps des périodes p-adiques*, n° 3.1.2.
Catalogue: nt-not-principal-units-1-units. -/
def principalUnits : Subgroup Aˣ :=
  v.unitsFiltration 0

end AddValuation

namespace PreTilt

variable {K : Type u} [Field K] (v : AddValuation K (WithTop ℝ)) {O : Type v} [CommRing O]
  [Algebra O K] (hv : v.expNeg.Integers O) (p : ℕ) [Fact p.Prime] [Fact (¬IsUnit (p : O))]

/-- The subgroup `U_R^1 = {x ∈ R | v_R(x − 1) ≥ v(p)}` of the units of `R = R(O/pO)`, for
Fontaine's valuation `v_R = PreTilt.addVal`; the source normalises `v(p) = 1`, so that
`U_R^1 = {x ∈ R | v(x − 1) ≥ 1}`. Every such `x` is a unit of `R` (`v_R(x − 1) > 0`).
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §4.1.3, p. 72, prose.
Catalogue: nt-def-the-subgroup-u-r-1-x-r-v-x-1-1-and-its-pro-p-structure. -/
noncomputable def principalUnitsOne : Subgroup (PreTilt O p)ˣ :=
  (addVal v hv p).unitsFiltration (v (p : K))

end PreTilt
