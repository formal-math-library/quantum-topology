/-
Tests for the Hamiltonian derivations of the centre of a specialised algebra.
-/
import Canon.Published2.PoissonCentre
import Canon.Lemmas.QuantumTrace.BaseChange.Torus
import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.Derivation.Basic

/-!
# Tests for the Hamiltonian derivations of the centre of a specialised algebra

* For a flat algebra, every element with central reduction has exactly one Hamiltonian derivation.
  It preserves the centre, and the reduction determines it up to an inner derivation.
* On the centre it depends only on the reduction, and it is skew-symmetric.
* Values: on the quantum torus at a root of unity of order `N` the Poisson bracket of the `N`-th
  powers is log-canonical, with coefficient `2 N² ω`.
-/

namespace Published2.PoissonCentre.Sanity

section Flat

variable {R B A Z : Type*} [CommRing R] [Ring B] [Algebra R B] [Ring A] [Ring Z]
  {π : B →+* A} {h : R} {f : Z →+* A} {z z' : B} {δ δ' : Z → Z}

/-- For a flat algebra the value of the derivation at the reduction of an element depends only on
the reduction. -/
theorem map_eq_map (hker : ∀ x, π x = 0 ↔ ∃ y, x = h • y) (hflat : ∀ y, h • y = 0 → π y = 0)
    (hz : ∀ a, Commute (π z) a) {x x' c c' : B} (hx : π x = π x') (hc : z * x - x * z = h • c)
    (hc' : z * x' - x' * z = h • c') : π c = π c' := by
  obtain ⟨y, hy⟩ := (hker (x - x')).1 (by rw [map_sub, hx, sub_self])
  obtain ⟨d, hd⟩ := (hker (z * y - y * z)).1
    (by rw [map_sub, map_mul, map_mul, (hz (π y)).eq, sub_self])
  have h₀ : h • (c - c' - h • d) = 0 := by
    rw [smul_sub, smul_sub, ← hc, ← hc', ← hd, smul_sub, ← mul_smul_comm, ← smul_mul_assoc, ← hy]
    noncomm_ring
  have h₁ := hflat _ h₀
  rwa [map_sub, map_sub, (hker _).2 ⟨d, rfl⟩, sub_zero, sub_eq_zero] at h₁

/-- On the reduction of a flat algebra an element with central reduction has exactly one Hamiltonian
derivation. -/
theorem existsUnique_id (hπ : Function.Surjective π) (hker : ∀ x, π x = 0 ↔ ∃ y, x = h • y)
    (hflat : ∀ y, h • y = 0 → π y = 0) (hz : ∀ a, Commute (π z) a) :
    ∃! δ, IsHamiltonianDerivation π h (.id A) z δ := by
  choose x hx using hπ
  choose c hc using fun a => (hker (z * x a - x a * z)).1
    (by rw [map_sub, map_mul, map_mul, (hz _).eq, sub_self])
  refine ⟨fun a => π (c a), fun a y hy => ?_, fun δ' h' => funext fun a => ?_⟩
  · obtain ⟨d, hd⟩ := (hker (z * y - y * z)).1
      (by rw [map_sub, map_mul, map_mul, (hz _).eq, sub_self])
    exact ⟨d, hd, map_eq_map hker hflat hz (hy.trans (hx a).symm) hd (hc a)⟩
  · obtain ⟨d, hd, e⟩ := h' a (x a) (hx a)
    exact e.symm.trans (map_eq_map hker hflat hz rfl hd (hc a))

/-- For a flat algebra the Hamiltonian derivation is a derivation. -/
theorem map_add_and_map_mul (hπ : Function.Surjective π) (hflat : ∀ y, h • y = 0 → π y = 0)
    (hf : Function.Injective f) (hδ : IsHamiltonianDerivation π h f z δ) (b b' : Z) :
    δ (b + b') = δ b + δ b' ∧ δ (b * b') = δ b * b' + b * δ b' := by
  obtain ⟨x, hx⟩ := hπ (f b)
  obtain ⟨x', hx'⟩ := hπ (f b')
  obtain ⟨c, hc, e⟩ := hδ b x hx
  obtain ⟨c', hc', e'⟩ := hδ b' x' hx'
  obtain ⟨d, hd, he⟩ := hδ (b + b') (x + x') (by rw [map_add, map_add, hx, hx'])
  obtain ⟨p, hp, hq⟩ := hδ (b * b') (x * x') (by rw [map_mul, map_mul, hx, hx'])
  have h₀ : h • (d - (c + c')) = 0 := by
    rw [smul_sub, smul_add, ← hd, ← hc, ← hc']
    noncomm_ring
  have h₁ : h • (p - (c * x' + x * c')) = 0 := by
    rw [smul_sub, smul_add, ← smul_mul_assoc, ← mul_smul_comm, ← hp, ← hc, ← hc']
    noncomm_ring
  have h₂ := hflat _ h₀
  have h₃ := hflat _ h₁
  rw [map_sub, map_add, he, e, e', sub_eq_zero] at h₂
  rw [map_sub, map_add, map_mul, map_mul, hq, e, e', hx, hx', sub_eq_zero] at h₃
  exact ⟨hf (by rw [h₂, map_add]), hf (by rw [h₃, map_add, map_mul, map_mul])⟩

/-- The centre of the reduction of a flat algebra is preserved, so that an element with central
reduction has exactly one Hamiltonian derivation on the centre. -/
theorem existsUnique_centre (hπ : Function.Surjective π) (hker : ∀ x, π x = 0 ↔ ∃ y, x = h • y)
    (hflat : ∀ y, h • y = 0 → π y = 0) (hf : Function.Injective f)
    (hfc : ∀ a, (∃ b, f b = a) ↔ ∀ a', Commute a a') (hz : ∀ a, Commute (π z) a) :
    ∃! δ, IsHamiltonianDerivation π h f z δ := by
  obtain ⟨D, hD, -⟩ := existsUnique_id hπ hker hflat hz
  have hmul := fun a a' => (map_add_and_map_mul hπ hflat (fun _ _ e => e) hD a a').2
  have hcentre : ∀ b, ∃ d, f d = D (f b) := fun b => (hfc _).2 fun a => by
    have h₁ := fun a => ((hfc (f b)).1 ⟨b, rfl⟩ a).eq
    have h₂ := congrArg D (h₁ a)
    rw [hmul, hmul, h₁ (D a), add_comm] at h₂
    exact add_left_cancel h₂
  choose δ hδ using hcentre
  refine ⟨δ, fun b x hx => ?_, fun δ' h' => funext fun b => hf ?_⟩
  · obtain ⟨c, hc, e⟩ := hD (f b) x hx
    exact ⟨c, hc, e.trans (hδ b).symm⟩
  · obtain ⟨x, hx⟩ := hπ (f b)
    obtain ⟨c, hc, e⟩ := hD (f b) x hx
    obtain ⟨d, hd, e'⟩ := h' b x hx
    rw [← e', hδ]
    exact (map_eq_map hker hflat hz rfl hd hc).trans e

/-- Another element with the same reduction has a Hamiltonian derivation that differs by an inner
derivation. -/
theorem add_smul {D : A → A} (hD : IsHamiltonianDerivation π h (.id A) z D) (w : B) :
    IsHamiltonianDerivation π h (.id A) (z + h • w) fun a => D a + (π w * a - a * π w) := by
  intro a x hx
  obtain ⟨c, hc, e⟩ := hD a x hx
  refine ⟨c + (w * x - x * w), ?_, ?_⟩
  · rw [smul_add, ← hc, smul_sub, ← smul_mul_assoc, ← mul_smul_comm]
    noncomm_ring
  · rw [map_add, map_sub, map_mul, map_mul, e, hx]
    rfl

/-- For a flat algebra the Hamiltonian derivation on a central subring depends only on the reduction
of the element, and the bracket that it defines is skew-symmetric. -/
theorem eq_of_map_eq_and_skew (hπ : Function.Surjective π) (hker : ∀ x, π x = 0 ↔ ∃ y, x = h • y)
    (hflat : ∀ y, h • y = 0 → π y = 0) (hf : Function.Injective f) (hcomm : ∀ b a, Commute (f b) a)
    (hδ : IsHamiltonianDerivation π h f z δ) (hδ' : IsHamiltonianDerivation π h f z' δ') :
    (π z = π z' → δ = δ') ∧ ∀ b b', π z = f b → π z' = f b' → δ b' = -δ' b := by
  refine ⟨fun hz => funext fun b => hf ?_, fun b b' hb hb' => hf ?_⟩
  · obtain ⟨x, hx⟩ := hπ (f b)
    obtain ⟨c, hc, e⟩ := hδ b x hx
    obtain ⟨c', hc', e'⟩ := hδ' b x hx
    obtain ⟨w, hw⟩ := (hker (z - z')).1 (by rw [map_sub, hz, sub_self])
    have h₀ : h • (c - c' - (w * x - x * w)) = 0 := by
      rw [smul_sub, smul_sub, ← hc, ← hc', smul_sub, ← smul_mul_assoc, ← mul_smul_comm, ← hw]
      noncomm_ring
    have h₁ := hflat _ h₀
    rw [map_sub, map_sub, map_sub, map_mul, map_mul, hx, (hcomm b (π w)).eq, sub_self, sub_zero,
      sub_eq_zero] at h₁
    rw [← e, ← e', h₁]
  · obtain ⟨c, hc, e⟩ := hδ b' z' hb'
    obtain ⟨c', hc', e'⟩ := hδ' b z hb
    have h₀ : h • (c + c') = 0 := by
      rw [smul_add, ← hc, ← hc']
      noncomm_ring
    have h₁ := hflat _ h₀
    rw [map_add, e, e'] at h₁
    rw [map_neg, eq_neg_of_add_eq_zero_left h₁]

end Flat

section QuantumTorus

open Skein Skein.QuantumTorus DualNumber TrivSqZeroExt

variable {k Λ Z : Type*} [CommRing k] [AddCommGroup Λ] [CommRing Z] {ω : Λ →+ Λ →+ ℤ} {ζ : kˣ}

/-- The integral powers of a unit `1 + r ε` of the dual numbers. -/
theorem coe_zpow_eq {u : (k[ε])ˣ} {r : k} (hu : (u : k[ε]) = 1 + r • ε) (m : ℤ) :
    ((u ^ m : (k[ε])ˣ) : k[ε]) = 1 + (m * r) • ε := by
  have hu' : ((u⁻¹ : (k[ε])ˣ) : k[ε]) = 1 - r • ε := by
    rw [Units.inv_eq_of_mul_eq_one_right]
    rw [hu]
    ext <;> simp
  induction m using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, Units.val_mul, ih, hu]
    ext <;> simp
    ring
  | pred n ih =>
    rw [zpow_sub_one, Units.val_mul, ih, hu']
    ext <;> simp
    ring

/-- The difference of two multiples of a vector over the dual numbers. -/
theorem smul_sub_smul_sub_smul {M : Type*} [AddCommGroup M] [Module k[ε] M] (v : M) {N : ℕ}
    (w : ℤ) :
    (1 + ((N ^ 2 * w : ℤ) : k) • ε : k[ε]) • v - (1 + ((N ^ 2 * -w : ℤ) : k) • ε : k[ε]) • v -
      (ε : k[ε]) • (2 * N ^ 2 * w : ℤ) • v = 0 := by
  rw [← Int.cast_smul_eq_zsmul k[ε], smul_smul, ← sub_smul, ← sub_smul]
  refine (congrArg (· • v) ?_).trans (zero_smul _ v)
  rw [← inl_intCast]
  ext <;> simp
  ring

/-- The quantum torus over the dual numbers is flat: the multiples of `ε` that vanish come from
elements with reduction zero. -/
theorem baseChange_eq_zero {q : (k[ε])ˣ} (hq : (fstHom k k k : k[ε] →+* k) q = ζ)
    {y : QuantumTorus k[ε] q ω} (hy : (ε : k[ε]) • y = 0) :
    baseChange (ω := ω) (fstHom k k k : k[ε] →+* k) hq y = 0 := by
  refine coeff_injective (Finsupp.ext fun a => ?_)
  have h₁ := congrArg (fun z => (coeff q ω z) a) hy
  rw [coeff_baseChange, map_zero, Finsupp.mapRange_apply]
  simpa using congrArg snd h₁

/-- **The quantum torus at a root of unity.** Let `ζ ^ N = 1`, and let a ring `Z` have elements
`x b` which go to the central elements `e (N b)` of the quantum torus at `ζ`. For the deformation
`q = ζ (1 + ε)` the Hamiltonian derivation of `e (N a)` sends `x b` to `2 N² ω(a, b) x (a + b)`. -/
theorem apply_quantumTorus {N : ℕ} (hω : ∀ a b, ω a b = -ω b a) (hζ : ζ ^ N = 1) {q : (k[ε])ˣ}
    (hq : (q : k[ε]) = (ζ : k) • (1 + ε)) (hq' : (fstHom k k k : k[ε] →+* k) q = ζ)
    {f : Z →+* QuantumTorus k ζ ω} {x : Λ → Z} (hx : ∀ b, f (x b) = e ζ ω (N • b)) {a : Λ}
    {δ : Z → Z} (h : IsHamiltonianDerivation (baseChange (ω := ω) (fstHom k k k : k[ε] →+* k) hq')
      (ε : k[ε]) f (e q ω (N • a)) δ) (b : Λ) :
    f (δ (x b)) = f ((2 * N ^ 2 * ω a b : ℤ) • x (a + b)) := by
  obtain ⟨c, hc, hc'⟩ := h (x b) (e q ω (N • b)) (by rw [baseChange_e, hx])
  have hN : ∀ n : ℕ, (1 + ε : k[ε]) ^ n = 1 + (n : k) • ε := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ih]
      ext <;> simp [add_comm]
  have hqN : ((q ^ N : (k[ε])ˣ) : k[ε]) = 1 + (N : k) • ε := by
    rw [Units.val_pow_eq_pow_val, hq, smul_pow, ← Units.val_pow_eq_pow_val, hζ, Units.val_one,
      one_smul, hN]
  have hpow : ∀ a b : Λ, ((q ^ ω (N • a) (N • b) : (k[ε])ˣ) : k[ε]) =
      1 + ((N ^ 2 * ω a b : ℤ) : k) • ε := fun a b => by
    have h₁ : ω (N • a) (N • b) = N * (N * ω a b) := by simp
    rw [h₁, zpow_mul, zpow_natCast, coe_zpow_eq hqN]
    congr 2
    push_cast
    ring
  have h₀ : (ε : k[ε]) • (c - (2 * N ^ 2 * ω a b : ℤ) • e q ω (N • (a + b))) = 0 := by
    refine (smul_sub (ε : k[ε]) c _).trans ?_
    rw [← hc, e_mul_e, e_mul_e, hpow, hpow, hω b a, add_comm (N • b), ← smul_add]
    exact smul_sub_smul_sub_smul (k := k) (e q ω (N • (a + b))) (ω a b)
  have h₁ := baseChange_eq_zero hq' h₀
  rw [map_sub, hc', sub_eq_zero] at h₁
  rw [h₁, map_zsmul, map_zsmul, baseChange_e, hx]

end QuantumTorus

end Published2.PoissonCentre.Sanity
