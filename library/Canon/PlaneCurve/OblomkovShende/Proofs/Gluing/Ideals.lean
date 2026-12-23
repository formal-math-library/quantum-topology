/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Ideals of a germ with one smooth branch added

Let `p` be a germ and `b` a smooth branch, both read in a ring `A`, the branch through a
parameter `T`.  The ideals of the union `p b` whose image modulo `p` is a given `J` and which meet
the multiples of `p` in order `t'` on the branch are the kernels of gluing maps from `J` to the
series modulo `T ^ (n + t')` that lift the restriction modulo `T ^ n`, where `n` is the
intersection number; they have colength `t'` more than `J`.

## Main results

* `SkeinStructure.PlaneCurve.Gluing.glued`: the ideal of a gluing map.
* `SkeinStructure.PlaneCurve.Gluing.exists_isGluing`: every such ideal is glued.
* `SkeinStructure.PlaneCurve.Gluing.glued_eq_iff`: and its map is unique modulo `T ^ (n + t')`.
* `SkeinStructure.PlaneCurve.Gluing.finrank_quotient_glued`: its colength.
-/

open PowerSeries

noncomputable section

namespace SkeinStructure.PlaneCurve.Gluing

variable (k A : Type*) [Field k] [CommRing A] [Algebra k A]

/-- A smooth branch `b` with parameter `y`, of contact `N` with the line `x = 0`, and a germ `p`
meeting it with multiplicity `n`. -/
structure Branch where
  /-- The restriction to the branch. -/
  res : A →ₐ[k] k⟦X⟧
  /-- The coordinate with the line as zero set. -/
  x : A
  /-- The coordinate that is the parameter of the branch. -/
  y : A
  /-- The germ. -/
  p : A
  /-- The equation of the branch. -/
  b : A
  /-- The intersection number of the germ and the branch. -/
  n : ℕ
  /-- The contact of the branch with the line. -/
  N : ℕ
  /-- The leading factor of the coordinate on the branch. -/
  u : k⟦X⟧ˣ
  /-- The leading factor of the germ on the branch. -/
  v : k⟦X⟧ˣ
  res_surjective : Function.Surjective res
  res_eq_zero : ∀ a, res a = 0 ↔ b ∣ a
  res_y : res y = X
  res_x : res x = X ^ N * (u : k⟦X⟧)
  res_p : res p = X ^ n * (v : k⟦X⟧)
  regular : ∀ a, p ∣ x * a → p ∣ a

variable {k A}
variable (B : Branch k A) (J : Ideal A) (hp : B.p ∈ J) (t' : ℕ)

/-- A map on `J` that agrees with the restriction modulo `T ^ n`, is linear over the ring modulo
`T ^ (n + t')` and kills the germ. -/
structure IsGluing (Φ : J →ₗ[k] k⟦X⟧) : Prop where
  smul_sub_dvd : ∀ (r : A) (a : J), X ^ (B.n + t') ∣ Φ (r • a) - B.res r * Φ a
  sub_res_dvd : ∀ a : J, X ^ B.n ∣ Φ a - B.res (a : A)
  germ_dvd : X ^ (B.n + t') ∣ Φ ⟨B.p, hp⟩

variable {B J hp t'} {Φ : J →ₗ[k] k⟦X⟧}

/-- A multiple of the germ is killed. -/
theorem IsGluing.mul_germ_dvd (h : IsGluing B J hp t' Φ) (z : A) :
    X ^ (B.n + t') ∣ Φ (z • ⟨B.p, hp⟩) := by
  simpa using dvd_add (h.smul_sub_dvd z ⟨B.p, hp⟩) (h.germ_dvd.mul_left (B.res z))

/-- Divisibility of the restriction of a multiple of the germ. -/
theorem dvd_res_germ_mul_iff (m : ℕ) (z : A) :
    X ^ (B.n + m) ∣ B.res (B.p * z) ↔ X ^ m ∣ B.res z := by
  rw [map_mul, B.res_p, pow_add, mul_assoc,
    mul_dvd_mul_iff_left (pow_ne_zero _ (PowerSeries.X_ne_zero (R := k))), Units.dvd_mul_left]

/-- The glued ideal: the members of `J` whose restriction is the value of the gluing map. -/
def glued (h : IsGluing B J hp t' Φ) : Ideal A :=
  Submodule.map J.subtype
    { carrier := {a : J | X ^ (B.n + t') ∣ B.res (a : A) - Φ a}
      add_mem' := fun {a c} ha hc => by
        simpa [add_sub_add_comm] using dvd_add ha hc
      zero_mem' := by simp
      smul_mem' := fun r a ha => by
        have e : B.res ((r • a : J) : A) - Φ (r • a) =
            B.res r * (B.res (a : A) - Φ a) - (Φ (r • a) - B.res r * Φ a) := by
          simp [mul_sub]
        change X ^ (B.n + t') ∣ B.res ((r • a : J) : A) - Φ (r • a)
        rw [e]
        exact dvd_sub (ha.mul_left _) (h.smul_sub_dvd r a) }

variable (h : IsGluing B J hp t' Φ)

/-- Membership in the glued ideal for an element of `J`. -/
theorem mem_glued {a : J} : (a : A) ∈ glued h ↔ X ^ (B.n + t') ∣ B.res (a : A) - Φ a := by
  refine ⟨fun ⟨c, hc, e⟩ => ?_, fun ha => ⟨a, ha, rfl⟩⟩
  obtain rfl : c = a := Subtype.ext e
  exact hc

/-- The glued ideal lies in `J`. -/
theorem glued_le : glued h ≤ J := fun _ ⟨c, _, e⟩ => e ▸ c.2

/-- The multiples of the germ in the glued ideal. -/
theorem germ_mul_mem_glued_iff (z : A) : B.p * z ∈ glued h ↔ X ^ t' ∣ B.res z := by
  have e : ((z • ⟨B.p, hp⟩ : J) : A) = B.p * z := mul_comm _ _
  rw [← e, mem_glued, e, ← dvd_res_germ_mul_iff t' z]
  exact dvd_sub_left (h.mul_germ_dvd z)

/-- The equation of the union lies in the glued ideal. -/
theorem union_mem_glued : B.p * B.b ∈ glued h := by
  rw [germ_mul_mem_glued_iff, (B.res_eq_zero B.b).2 dvd_rfl]
  exact dvd_zero _

/-- Modulo the germ, the glued ideal is `J`. -/
theorem exists_sub_germ_mem_glued (a : J) : ∃ z : A, (a : A) - B.p * z ∈ glued h := by
  obtain ⟨c, hc⟩ := h.sub_res_dvd a
  obtain ⟨z, hz⟩ := B.res_surjective (-(↑B.v⁻¹ : k⟦X⟧) * c)
  refine ⟨z, ?_⟩
  have e : ((a - z • ⟨B.p, hp⟩ : J) : A) = (a : A) - B.p * z := by simp [mul_comm]
  rw [← e, mem_glued, e, map_sub Φ]
  have hr : B.res (B.p * z) = -(Φ a - B.res (a : A)) := by
    rw [map_mul, B.res_p, hz, hc, mul_assoc, ← mul_assoc (B.v : k⟦X⟧), mul_neg, Units.mul_inv,
      neg_one_mul, mul_neg]
  rw [map_sub B.res, hr]
  convert h.mul_germ_dvd z using 1
  ring

/-- The gluing map is determined by its ideal. -/
theorem glued_eq_iff {Φ' : J →ₗ[k] k⟦X⟧} (h' : IsGluing B J hp t' Φ') :
    glued h = glued h' ↔ ∀ a : J, X ^ (B.n + t') ∣ Φ a - Φ' a := by
  refine ⟨fun e a => ?_, fun e => Ideal.ext fun c => ?_⟩
  · obtain ⟨z, hz⟩ := exists_sub_germ_mem_glued h a
    have hz' : (a : A) - B.p * z ∈ glued h' := e ▸ hz
    have ec : ((a - z • ⟨B.p, hp⟩ : J) : A) = (a : A) - B.p * z := by simp [mul_comm]
    rw [← ec, mem_glued] at hz hz'
    have := dvd_sub (dvd_sub hz' hz) (dvd_sub (h'.mul_germ_dvd z) (h.mul_germ_dvd z))
    convert this using 1
    simp only [map_sub]
    ring
  · by_cases hc : c ∈ J
    · lift c to J using hc
      rw [mem_glued, mem_glued]
      refine ⟨fun hc => ?_, fun hc => ?_⟩
      · simpa using dvd_add hc (e c)
      · simpa using dvd_sub hc (e c)
    · exact ⟨fun hm => absurd (glued_le h hm) hc, fun hm => absurd (glued_le h' hm) hc⟩

/-- Every ideal of the union with image `J` modulo the germ and order `t'` on the branch is
glued. -/
theorem exists_isGluing {I : Ideal A} (hI : I ⊔ Ideal.span {B.p} = J)
    (hcolon : ∀ z, B.p * z ∈ I ↔ X ^ t' ∣ B.res z) :
    ∃ (Φ : J →ₗ[k] k⟦X⟧) (h : IsGluing B J hp t' Φ), glued h = I := by
  have hIJ : I ≤ J := hI ▸ le_sup_left
  let P : J := ⟨B.p, hp⟩
  let g : I × A →ₗ[k] J := (Submodule.inclusion hIJ).restrictScalars k ∘ₗ LinearMap.fst k I A +
    (LinearMap.toSpanSingleton A J P).restrictScalars k ∘ₗ LinearMap.snd k I A
  have hg : ∀ q : I × A, (g q : A) = (q.1 : A) + B.p * q.2 := fun q => by
    simp [g, P, mul_comm]
  have hgs : LinearMap.range g = ⊤ := LinearMap.range_eq_top.2 fun a => by
    have ha : (a : A) ∈ I ⊔ Ideal.span {B.p} := by rw [hI]; exact a.2
    obtain ⟨i, hi, c, hc, e⟩ := Submodule.mem_sup.1 ha
    obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.1 hc
    exact ⟨(⟨i, hi⟩, z), Subtype.ext ((hg _).trans e)⟩
  obtain ⟨s, hs⟩ := g.exists_rightInverse_of_surjective hgs
  let Φ : J →ₗ[k] k⟦X⟧ :=
    B.res.toLinearMap ∘ₗ (I.subtype.restrictScalars k) ∘ₗ LinearMap.fst k I A ∘ₗ s
  have hΦ : ∀ a : J, Φ a = B.res ((s a).1 : A) := fun _ => rfl
  have hdec : ∀ a : J, (a : A) = ((s a).1 : A) + B.p * (s a).2 := fun a => by
    rw [← hg]
    exact congrArg Subtype.val (LinearMap.congr_fun hs a).symm
  have hmeet : ∀ c ∈ I, B.p ∣ c → X ^ (B.n + t') ∣ B.res c := by
    rintro c hc ⟨z, rfl⟩
    exact (dvd_res_germ_mul_iff t' z).2 ((hcolon z).1 hc)
  have hglue : IsGluing B J hp t' Φ := by
    refine ⟨fun r a => ?_, fun a => ?_, ?_⟩
    · rw [hΦ, hΦ, ← map_mul, ← map_sub]
      refine hmeet _ (I.sub_mem (s (r • a)).1.2 (I.mul_mem_left r (s a).1.2))
        ⟨r * (s a).2 - (s (r • a)).2, ?_⟩
      have e := hdec (r • a)
      rw [show ((r • a : J) : A) = r * (a : A) from rfl, hdec a] at e
      linear_combination -e
    · refine ⟨-((B.v : k⟦X⟧) * B.res (s a).2), ?_⟩
      rw [hΦ, hdec a, map_add, map_mul, B.res_p]
      ring
    · rw [hΦ]
      refine hmeet _ (s _).1.2 ⟨1 - (s ⟨B.p, hp⟩).2, ?_⟩
      linear_combination -(hdec ⟨B.p, hp⟩)
  refine ⟨Φ, hglue, Ideal.ext fun c => ?_⟩
  by_cases hc : c ∈ J
  · lift c to J using hc
    rw [mem_glued, hΦ]
    conv_rhs => rw [hdec c, I.add_mem_iff_right (s c).1.2, hcolon, ← dvd_res_germ_mul_iff]
    rw [hdec c]
    simp
  · exact ⟨fun hm => absurd (glued_le hglue hm) hc, fun hm => absurd (hIJ hm) hc⟩

/-- A glued ideal has colength `t'` more than `J`. -/
theorem finrank_quotient_glued [Module.Finite k (A ⧸ J)] :
    Module.Finite k (A ⧸ glued h) ∧
      Module.finrank k (A ⧸ glued h) = Module.finrank k (A ⧸ J) + t' := by
  let π : (A ⧸ glued h) →ₗ[k] A ⧸ J := (Submodule.factor (glued_le h)).restrictScalars k
  have hπ : Function.Surjective π := Submodule.factor_surjective (glued_le h)
  let γ : A →ₗ[k] A ⧸ glued h :=
    ((glued h).mkQ.restrictScalars k) ∘ₗ LinearMap.mulLeft k B.p
  have hγ : LinearMap.range γ = LinearMap.ker π := by
    refine le_antisymm ?_ fun q hq => ?_
    · rintro _ ⟨z, rfl⟩
      exact (Submodule.Quotient.mk_eq_zero J).2 (J.mul_mem_right z hp)
    · obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ q
      have ha : a ∈ J := (Submodule.Quotient.mk_eq_zero J).1 hq
      obtain ⟨z, hz⟩ := exists_sub_germ_mem_glued h ⟨a, ha⟩
      exact ⟨z, ((Submodule.Quotient.eq _).2 hz).symm⟩
  let δ : A →ₗ[k] Fin t' → k :=
    LinearMap.pi fun i => (PowerSeries.coeff (i : ℕ)).restrictScalars k ∘ₗ B.res.toLinearMap
  have hδ : Function.Surjective δ := fun c => by
    obtain ⟨z, hz⟩ := B.res_surjective
      (PowerSeries.mk fun i => if hi : i < t' then c ⟨i, hi⟩ else 0)
    exact ⟨z, funext fun i => by simp [δ, hz]⟩
  have hker : LinearMap.ker γ = LinearMap.ker δ := by
    ext z
    simp only [LinearMap.mem_ker, γ, δ]
    refine (Submodule.Quotient.mk_eq_zero _).trans ?_
    rw [LinearMap.mulLeft_apply, germ_mul_mem_glued_iff, X_pow_dvd_iff]
    exact ⟨fun e => funext fun i => e _ i.2, fun e i hi => congrFun e ⟨i, hi⟩⟩
  let e : LinearMap.ker π ≃ₗ[k] Fin t' → k :=
    (LinearEquiv.ofEq _ _ hγ).symm ≪≫ₗ γ.quotKerEquivRange.symm ≪≫ₗ
      Submodule.quotEquivOfEq _ _ hker ≪≫ₗ δ.quotKerEquivOfSurjective hδ
  have : Module.Finite k (LinearMap.ker π) := Module.Finite.equiv e.symm
  have : Module.Finite k ((A ⧸ glued h) ⧸ LinearMap.ker π) :=
    Module.Finite.equiv (π.quotKerEquivOfSurjective hπ).symm
  have hfin : Module.Finite k (A ⧸ glued h) :=
    Module.Finite.of_submodule_quotient (LinearMap.ker π)
  refine ⟨hfin, ?_⟩
  rw [← Submodule.finrank_quotient_add_finrank (LinearMap.ker π),
    (π.quotKerEquivOfSurjective hπ).finrank_eq, e.finrank_eq, Module.finrank_fin_fun]

end SkeinStructure.PlaneCurve.Gluing
