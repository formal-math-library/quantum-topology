import Canon.Lemmas.ComplementaryLemmas.KillingFormSpecialLinear
import Canon.RepresentationTheory.Lie.RelativeCohomology
import Mathlib.Algebra.Lie.Cochain
import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Lie.Killing
import Mathlib.Data.Complex.BigOperators

open LieModule LieModule.Cohomology LieAlgebra

section Cochains

variable {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [AddCommGroup M] [Module R M]
  [LieRingModule L M] [LieModule R L M]

/-- Degree 0: `(d f)(x) = x · f()`. -/
theorem differential_zero_apply (f : cochain R L M 0) (x : L) :
    differential R L M 0 f ![x] = ⁅x, f ![]⁆ := by
  simp [differential, differentialAction, AlternatingMap.alternatizeUncurryFin_apply]

/-- Degree 1 agrees with Mathlib's `d₁₂`: `(d f)(x, y) = x · f(y) - y · f(x) - f([x, y])`. -/
theorem differential_one_eq_d₁₂ (g : L →ₗ[R] M) (x y : L) :
    differential R L M 1 (AlternatingMap.ofSubsingleton R L M (0 : Fin 1) g) ![x, y] =
      Cohomology.d₁₂ R L M g x y := by
  simp [differential, differentialAction, differentialBracket,
    AlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_succ, Fin.removeNth]
  abel

/-- `d ∘ d = 0` from degree 0: the coboundary `x ↦ x · m` of a 0-cochain is a 1-cocycle. -/
theorem differential_one_differential_zero (m : M) (x y : L) :
    differential R L M 1 (AlternatingMap.ofSubsingleton R L M (0 : Fin 1)
      ((toEnd R L M : L →ₗ[R] Module.End R M).flip m)) ![x, y] = 0 := by
  rw [differential_one_eq_d₁₂, Cohomology.d₁₂_apply_apply]
  show ⁅x, ⁅y, m⁆⁆ - ⁅y, ⁅x, m⁆⁆ - ⁅⁅x, y⁆, m⁆ = 0
  rw [leibniz_lie x y m]
  abel

/-- Degree 2: the source's formula (the expression of Mathlib's `d₂₃`). -/
theorem differential_two_apply (f : cochain R L M 2) (x y z : L) :
    differential R L M 2 f ![x, y, z] = ⁅x, f ![y, z]⁆ - ⁅y, f ![x, z]⁆ + ⁅z, f ![x, y]⁆ -
      f ![⁅x, y⁆, z] + f ![⁅x, z⁆, y] - f ![⁅y, z⁆, x] := by
  have r0 : Fin.removeNth 0 ![x, y, z] = ![y, z] :=
    funext (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))
  have r1 : Fin.removeNth 1 ![x, y, z] = ![x, z] :=
    funext (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))
  have r2 : Fin.removeNth 2 ![x, y, z] = ![x, y] :=
    funext (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))
  have s0 : Fin.removeNth 0 ![y, z] = ![z] := funext (Fin.cases rfl fun i => i.elim0)
  have s1 : Fin.removeNth 1 ![y, z] = ![y] := funext (Fin.cases rfl fun i => i.elim0)
  have s2 : Fin.removeNth 1 ![x, z] = ![x] := funext (Fin.cases rfl fun i => i.elim0)
  simp [differential, differentialAction, differentialBracket,
    AlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_succ, r0, r1, r2, s0, s1, s2]
  abel

/-- `H^0`: a 0-cochain is a cocycle iff its value is `𝔤`-invariant. -/
theorem mem_cocycles_zero_iff (f : cochain R L M 0) :
    f ∈ cocycles R L M (fun _ => ⊤) 0 ↔ ∀ x : L, ⁅x, f ![]⁆ = 0 := by
  simp only [cocycles, Submodule.mem_inf, Submodule.mem_top, true_and, LinearMap.mem_ker]
  constructor
  · intro h x
    exact (differential_zero_apply f x).symm.trans (congrArg (fun g => g ![x]) h)
  · intro h
    ext v
    rw [show v = ![v 0] from funext fun i => by fin_cases i; rfl, differential_zero_apply, h]
    rfl

/-- The 1-cochain `x ↦ x · m` is a coboundary (of the 0-cochain `m`). -/
theorem ofSubsingleton_flip_toEnd_mem_coboundaries_one (m : M) :
    AlternatingMap.ofSubsingleton R L M (0 : Fin 1)
      ((toEnd R L M : L →ₗ[R] Module.End R M).flip m) ∈ coboundaries R L M (fun _ => ⊤) 1 := by
  show _ ∈ (⊤ : Submodule R (cochain R L M 1)) ⊓
    ((⊤ : Submodule R (cochain R L M 0)).map (differential R L M 0)).comap
      (AlternatingMap.toMultilinearMapLM (S := R))
  refine Submodule.mem_inf.2 ⟨Submodule.mem_top, Submodule.mem_comap.2 (Submodule.mem_map.2
    ⟨AlternatingMap.constOfIsEmpty R L (Fin 0) m, Submodule.mem_top, ?_⟩)⟩
  ext v
  rw [show v = ![v 0] from funext fun i => by fin_cases i; rfl, differential_zero_apply]
  rfl

/-- Degree 1 relative cochains are `Hom_𝔨(𝔤/𝔨, A)`: they vanish on `𝔨` and are `𝔨`-equivariant. -/
theorem mem_relCochain_one_iff (𝔨 : LieSubalgebra R L) (f : cochain R L M 1) :
    f ∈ relCochain R L M 𝔨 1 ↔
      (∀ x ∈ 𝔨, f ![x] = 0) ∧ ∀ x ∈ 𝔨, ∀ y : L, ⁅x, f ![y]⁆ = f ![⁅x, y⁆] := by
  have hv : ∀ z : Fin 1 → L, z = ![z 0] := fun z => funext fun i => by fin_cases i; rfl
  have hu : ∀ (z : Fin 1 → L) (w : L), Function.update z 0 w = ![w] :=
    fun z w => funext fun i => by fin_cases i; rfl
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun x hx => h1 ![x] 0 hx, fun x hx y => by simpa [hu] using h2 x hx ![y]⟩
  · rintro ⟨h1, h2⟩
    refine show _ ∧ _ from ⟨fun z i hz => ?_, fun x hx z => ?_⟩
    · rw [hv z]; fin_cases i; exact h1 _ hz
    · rw [Fin.sum_univ_one, hu, hv z]; exact h2 x hx (z 0)

/-- For `𝔨 = 0` the relative complex is the whole Chevalley–Eilenberg complex. -/
theorem relCochain_bot (q : ℕ) : relCochain R L M (⊥ : LieSubalgebra R L) q = ⊤ := by
  refine eq_top_iff.2 fun f _ => show _ ∧ _ from ⟨fun z i hz => ?_, fun x hx z => ?_⟩
  · rw [LieSubalgebra.mem_bot] at hz
    exact f.map_coord_zero i hz
  · rw [LieSubalgebra.mem_bot] at hx
    subst hx
    simp

/-- For `𝔨 = 𝔤` the relative cohomology vanishes in positive degree. -/
theorem subsingleton_relativeCohomology_top (n : ℕ) :
    Subsingleton (relativeCohomology R L M (⊤ : LieSubalgebra R L) (n + 1)) := by
  have h : ∀ f ∈ relCochain R L M (⊤ : LieSubalgebra R L) (n + 1), f = 0 := fun f hf =>
    AlternatingMap.ext fun z => hf.1 z 0 (LieSubalgebra.mem_top _)
  refine ⟨fun a b => ?_⟩
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  congr 1
  exact Subtype.ext ((h _ a.2.1).trans (h _ b.2.1).symm)

/-- For `𝔨 = 0` relative cohomology is absolute Lie algebra cohomology. -/
theorem relativeCohomology_bot (q : ℕ) :
    relativeCohomology R L M (⊥ : LieSubalgebra R L) q = cohomology R L M q := by
  unfold relativeCohomology cohomology
  rw [show relCochain R L M (⊥ : LieSubalgebra R L) = fun _ => ⊤ from funext relCochain_bot]

/-- Degree 0 `(𝔤, K)`-cochains are the `𝔨`-invariant, `K`-fixed vectors. -/
theorem mem_gKCochain_zero_iff (𝔨 : LieSubalgebra R L) {K : Type*} [Group K]
    (Ad : K →* Module.End R L) (ρ : Representation R K M) (f : cochain R L M 0) :
    f ∈ gKCochain R L M 𝔨 Ad ρ 0 ↔ (∀ x ∈ 𝔨, ⁅x, f ![]⁆ = 0) ∧ ∀ k, ρ k (f ![]) = f ![] := by
  constructor
  · rintro ⟨⟨-, h2⟩, h3⟩
    exact ⟨fun x hx => by simpa using h2 x hx ![],
      fun k => (h3 k ![]).symm.trans (congrArg f (Subsingleton.elim _ _))⟩
  · rintro ⟨h2, h3⟩
    refine show _ ∧ _ from ⟨show _ ∧ _ from ⟨fun z i _ => i.elim0, fun x hx z => ?_⟩,
      fun k z => ?_⟩
    · rw [show z = ![] from Subsingleton.elim _ _]; simpa using h2 x hx
    · exact (congrArg f (Subsingleton.elim _ _)).trans
        ((h3 k).symm.trans (congrArg (fun v => ρ k (f v)) (Subsingleton.elim _ _)))

/-- Degree 1 `(𝔤, K)`-cochains are the relative 1-cochains intertwining `Ad` and `ρ`:
`f(Ad k y) = ρ k (f y)`. -/
theorem mem_gKCochain_one_iff (𝔨 : LieSubalgebra R L) {K : Type*} [Group K]
    (Ad : K →* Module.End R L) (ρ : Representation R K M) (f : cochain R L M 1) :
    f ∈ gKCochain R L M 𝔨 Ad ρ 1 ↔
      f ∈ relCochain R L M 𝔨 1 ∧ ∀ (k : K) (y : L), f ![Ad k y] = ρ k (f ![y]) := by
  have hv : ∀ z : Fin 1 → L, z = ![z 0] := fun z => funext fun i => by fin_cases i; rfl
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun k y => (congrArg f (hv _)).symm.trans (h2 k ![y])⟩
  · rintro ⟨h1, h2⟩
    refine show _ ∧ _ from ⟨h1, fun k z => ?_⟩
    calc f (fun i => Ad k (z i)) = f ![Ad k (z 0)] := congrArg f (hv _)
      _ = ρ k (f ![z 0]) := h2 k (z 0)
      _ = ρ k (f z) := by rw [← hv z]

/-- For a group acting trivially on `𝔤` and on `A` the `(𝔤, K)`-cochains are the relative
cochains. -/
theorem gKCochain_trivial (𝔨 : LieSubalgebra R L) (K : Type*) [Group K] (q : ℕ) :
    gKCochain R L M 𝔨 (1 : K →* Module.End R L) (Representation.trivial R K M) q =
      relCochain R L M 𝔨 q :=
  le_antisymm (fun _ h => h.1) fun _ h => show _ ∧ _ from ⟨h, fun _ _ => rfl⟩

/-- For a group acting trivially, `(𝔤, K)`-cohomology is relative Lie algebra cohomology. -/
theorem gKCohomology_trivial (𝔨 : LieSubalgebra R L) (K : Type*) [Group K] (q : ℕ) :
    gKCohomology R L M 𝔨 (1 : K →* Module.End R L) (Representation.trivial R K M) q =
      relativeCohomology R L M 𝔨 q := by
  unfold gKCohomology relativeCohomology
  rw [show gKCochain R L M 𝔨 (1 : K →* Module.End R L) (Representation.trivial R K M) =
    relCochain R L M 𝔨 from funext (gKCochain_trivial 𝔨 K)]

end Cochains

section Involution

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- `x - θ x` lies in the `-1` eigenspace `P` of an involution `θ`. -/
theorem sub_mem_cartanComplement {θ : L ≃ₗ⁅R⁆ L} (hθ : ∀ x, θ (θ x) = x) (x : L) :
    x - θ x ∈ cartanComplement θ := by
  rw [cartanComplement, Module.End.mem_eigenspace_iff]
  simp [hθ]

end Involution

namespace ComplementaryLemmas.CartanInvolution

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] {𝔤₀ : Submodule ℝ L} {𝔨 : LieSubalgebra ℂ L}
  {θ : L ≃ₗ⁅ℂ⁆ L}

/-- The identity is not a Cartan involution for `𝔨 = 0` when `𝔤 ≠ 0`. -/
theorem not_isCartanInvolution_refl_bot [Nontrivial L] :
    ¬ IsCartanInvolution 𝔤₀ (⊥ : LieSubalgebra ℂ L) (LieEquiv.refl : L ≃ₗ⁅ℂ⁆ L) := fun h => by
  obtain ⟨x, hx⟩ := exists_ne (0 : L)
  exact hx ((LieSubalgebra.mem_bot x).1 ((h.mem_iff x).2 rfl))

/-- A Cartan involution for `𝔨 = 𝔤` is the identity. -/
theorem apply_eq_of_top (h : IsCartanInvolution 𝔤₀ ⊤ θ) (x : L) : θ x = x :=
  (h.mem_iff x).1 (LieSubalgebra.mem_top x)

/-- The Killing form is negative definite on the compact part `𝔨 ∩ 𝔤₀`. -/
theorem re_killingForm_self_neg (h : IsCartanInvolution 𝔤₀ 𝔨 θ) {x : L}
    (hx : x ∈ 𝔨) (hx₀ : x ∈ 𝔤₀) (h0 : x ≠ 0) : (killingForm ℂ L x x).re < 0 := by
  simpa only [(h.mem_iff x).1 hx] using h.re_killingForm_neg x hx₀ h0

/-- The Killing form is positive definite on `P ∩ 𝔤₀`, `P` the `-1` eigenspace of `θ`. -/
theorem re_killingForm_self_pos (h : IsCartanInvolution 𝔤₀ 𝔨 θ) {x : L}
    (hx : x ∈ cartanComplement θ) (hx₀ : x ∈ 𝔤₀) (h0 : x ≠ 0) : 0 < (killingForm ℂ L x x).re := by
  rw [cartanComplement, Module.End.mem_eigenspace_iff] at hx
  have hθ : θ x = -x := by simpa using hx
  simpa only [hθ, map_neg, Complex.neg_re, Left.neg_neg_iff] using h.re_killingForm_neg x hx₀ h0

/-- `B(a + ib, θ(a - ib)) = B(a, θ a) + B(b, θ b)`. -/
theorem killingForm_add_sub (h : IsCartanInvolution 𝔤₀ 𝔨 θ) (a b : L) :
    killingForm ℂ L (a + Complex.I • b) (θ (a - Complex.I • b)) =
      killingForm ℂ L a (θ a) + killingForm ℂ L b (θ b) := by
  have hab : killingForm ℂ L a (θ b) = killingForm ℂ L b (θ a) := by
    rw [← killingForm_of_equiv_apply θ a, h.involutive, LieModule.traceForm_comm]
  simp only [map_sub, map_smul, map_add, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    hab]
  linear_combination -(killingForm ℂ L b (θ b)) * Complex.I_mul_I

/-- Every element of `𝔤` is `a + ib` with `a`, `b` in the real form. -/
theorem exists_add_eq (h : IsCartanInvolution 𝔤₀ 𝔨 θ) (x : L) :
    ∃ a ∈ 𝔤₀, ∃ b ∈ 𝔤₀, a + Complex.I • b = x := by
  have hx : x ∈ Submodule.span ℂ (𝔤₀ : Set L) := h.span_eq_top ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx => exact ⟨x, hx, 0, zero_mem _, by rw [smul_zero, add_zero]⟩
  | zero => exact ⟨0, zero_mem _, 0, zero_mem _, by rw [smul_zero, add_zero]⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    obtain ⟨c, hc, d, hd, rfl⟩ := hy
    exact ⟨a + c, add_mem ha hc, b + d, add_mem hb hd, by rw [smul_add]; abel⟩
  | smul z x _ hx =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    refine ⟨z.re • a - z.im • b, sub_mem (𝔤₀.smul_mem _ ha) (𝔤₀.smul_mem _ hb),
      z.im • a + z.re • b, add_mem (𝔤₀.smul_mem _ ha) (𝔤₀.smul_mem _ hb), ?_⟩
    have hz : z = z.re + z.im * Complex.I := (Complex.re_add_im z).symm
    have hz' : z * Complex.I = -z.im + z.re * Complex.I := by
      apply Complex.ext <;> simp
    have hza : z • a = (z.re + z.im * Complex.I) • a := congrArg (· • a) hz
    rw [smul_add z, smul_smul z, hz', hza]
    simp only [← Complex.coe_smul]
    module

/-- `𝔤 = 𝔤₀ ⊕ i 𝔤₀`: the subspaces `𝔤₀` and `i 𝔤₀` meet in `0`. -/
theorem eq_zero_of_add_eq_zero (h : IsCartanInvolution 𝔤₀ 𝔨 θ) {a b : L}
    (ha : a ∈ 𝔤₀) (hb : b ∈ 𝔤₀)
    (hab : (killingForm ℂ L (a + Complex.I • b) (θ (a - Complex.I • b))).re = 0) :
    a = 0 ∧ b = 0 := by
  rw [killingForm_add_sub h, Complex.add_re] at hab
  have ha' := h.re_killingForm_neg a ha
  have hb' := h.re_killingForm_neg b hb
  by_cases ha0 : a = 0 <;> by_cases hb0 : b = 0
  · exact ⟨ha0, hb0⟩
  · simp only [ha0, map_zero, Complex.zero_re] at hab
    linarith [hb' hb0]
  · simp only [hb0, map_zero, Complex.zero_re] at hab
    linarith [ha' ha0]
  · linarith [ha' ha0, hb' hb0]

/-- The Killing form of `𝔤` is nondegenerate. -/
theorem eq_zero_of_killingForm (h : IsCartanInvolution 𝔤₀ 𝔨 θ) {x : L}
    (hx : ∀ y, killingForm ℂ L x y = 0) : x = 0 := by
  obtain ⟨a, ha, b, hb, rfl⟩ := exists_add_eq h x
  obtain ⟨rfl, rfl⟩ := eq_zero_of_add_eq_zero h ha hb (by rw [hx, Complex.zero_re])
  rw [smul_zero, add_zero]

/-- A Cartan involution is determined by its fixed points `𝔨`. -/
theorem eq_of_eq {θ' : L ≃ₗ⁅ℂ⁆ L} {𝔤₁ : Submodule ℝ L}
    (h : IsCartanInvolution 𝔤₀ 𝔨 θ) (h' : IsCartanInvolution 𝔤₁ 𝔨 θ') : θ = θ' := by
  have hfix : ∀ x, θ x = x ↔ θ' x = x := fun x => (h.mem_iff x).symm.trans (h'.mem_iff x)
  have hP : ∀ y, θ y = -y → θ' y = -y := fun y hy => by
    refine eq_neg_of_add_eq_zero_right (eq_zero_of_killingForm h fun w => ?_)
    have h1 : θ' (y + θ' y) = y + θ' y := by rw [map_add, h'.involutive, add_comm]
    have h2 : θ' (w + θ' w) = w + θ' w := by rw [map_add, h'.involutive, add_comm]
    have h3 := killingForm_of_equiv_apply θ' (y + θ' y) w
    have h4 := killingForm_of_equiv_apply θ' y (w + θ' w)
    have h5 := killingForm_of_equiv_apply θ y (w + θ' w)
    rw [h1] at h3
    rw [h2] at h4
    rw [hy, (hfix _).2 h2] at h5
    simp only [map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply] at h3 h4 h5 ⊢
    linear_combination -h3 / 2 + h4 / 2 - h5 / 2
  ext x
  have h1 : θ' (x + θ x) = x + θ x :=
    (hfix _).1 (by rw [map_add, h.involutive, add_comm])
  have h2 : θ' (x - θ x) = -(x - θ x) := hP _ (by rw [map_sub, h.involutive, neg_sub])
  rw [map_add] at h1
  rw [map_sub] at h2
  have h3 : (2 : ℂ) • θ' x = (2 : ℂ) • θ x :=
    calc (2 : ℂ) • θ' x = (θ' x + θ' (θ x)) + (θ' x - θ' (θ x)) := by module
      _ = (x + θ x) + -(x - θ x) := by rw [h1, h2]
      _ = (2 : ℂ) • θ x := by module
  exact (smul_right_injective L (two_ne_zero' ℂ) h3).symm

/-- For `h ∈ 𝔨` the parabolic subalgebra `q(h)` is stable under the Cartan involution. -/
theorem apply_mem_thetaStableParabolic (h : IsCartanInvolution 𝔤₀ 𝔨 θ) {x y : L} (hx : x ∈ 𝔨)
    (hy : y ∈ thetaStableParabolic x) : θ y ∈ thetaStableParabolic x := by
  have hle : (thetaStableParabolic x).toSubmodule ≤
      (thetaStableParabolic x).toSubmodule.comap θ.toLinearEquiv.toLinearMap :=
    iSup₂_le fun μ hμ z hz => Submodule.mem_iSup_of_mem μ (Submodule.mem_iSup_of_mem hμ <| by
      rw [Module.End.mem_eigenspace_iff, ad_apply] at hz ⊢
      change ⁅x, θ z⁆ = _ • θ z
      nth_rewrite 1 [← (h.mem_iff x).1 hx]
      rw [← LieEquiv.map_lie, hz, map_smul])
  exact hle hy

end ComplementaryLemmas.CartanInvolution

section Parabolic

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L]

/-- For `θ = id` (so `𝔨 = 𝔤`) the Cartan complement `P` is `0`. -/
theorem cartanComplement_refl : cartanComplement (LieEquiv.refl : L ≃ₗ⁅ℂ⁆ L) = ⊥ := by
  refine eq_bot_iff.2 fun x hx => ?_
  rw [cartanComplement, Module.End.mem_eigenspace_iff] at hx
  have hx' : x = -x := by simpa using hx
  have h2 : (2 : ℂ) • x = 0 := by
    rw [two_smul]; nth_rewrite 1 [hx']; exact neg_add_cancel x
  exact (Submodule.mem_bot ℂ).2 ((smul_eq_zero.1 h2).resolve_left two_ne_zero)

/-- `h ∈ q(h)`. -/
theorem self_mem_thetaStableParabolic (h : L) : h ∈ thetaStableParabolic h :=
  Submodule.mem_iSup_of_mem (0 : ℝ) (Submodule.mem_iSup_of_mem (le_refl (0 : ℝ))
    (Module.End.mem_eigenspace_iff.2 (by simp)))

/-- `q(0) = 𝔤`. -/
theorem thetaStableParabolic_zero : thetaStableParabolic (0 : L) = ⊤ :=
  eq_top_iff.2 fun _ _ => Submodule.mem_iSup_of_mem (0 : ℝ)
    (Submodule.mem_iSup_of_mem (le_refl (0 : ℝ)) (Module.End.mem_eigenspace_iff.2 (by simp)))

/-- `u(0) = 0`. -/
theorem thetaStableNilradical_zero : thetaStableNilradical (0 : L) = ⊥ := by
  refine eq_bot_iff.2 fun x hx => (LieSubalgebra.mem_bot x).2 ?_
  have hle : (thetaStableNilradical (0 : L)).toSubmodule ≤ ⊥ :=
    iSup_le fun (μ : ℝ) => iSup_le fun (hμ : 0 < μ) y hy => by
      rw [Module.End.mem_eigenspace_iff] at hy
      have h : (μ : ℂ) • y = 0 := by simpa using hy.symm
      exact (Submodule.mem_bot ℂ).2
        ((smul_eq_zero.1 h).resolve_left (Complex.ofReal_ne_zero.2 hμ.ne'))
  exact (Submodule.mem_bot ℂ).1 (hle hx)

/-- Sign test: an eigenvector of `ad h` with eigenvalue `1` lies in `u(h)`. -/
theorem mem_thetaStableNilradical_of_lie_eq_self {h x : L} (hx : ⁅h, x⁆ = x) :
    x ∈ thetaStableNilradical h :=
  Submodule.mem_iSup_of_mem (1 : ℝ) (Submodule.mem_iSup_of_mem (show (0 : ℝ) < 1 from one_pos)
    (Module.End.mem_eigenspace_iff.2 (by rw [ad_apply, hx, Complex.ofReal_one, one_smul])))

/-- Sign test, non-membership: a nonzero eigenvector of `ad h` with eigenvalue `-1` is not in
`q(h)`. -/
theorem not_mem_thetaStableParabolic_of_lie_eq_neg {h x : L} (hx : ⁅h, x⁆ = -x) (hx0 : x ≠ 0) :
    x ∉ thetaStableParabolic h := by
  intro hq
  have h1 : x ∈ Module.End.eigenspace (ad ℂ L h) (-1) := by
    rw [Module.End.mem_eigenspace_iff, ad_apply, hx, neg_one_smul]
  have hle : (thetaStableParabolic h).toSubmodule ≤
      ⨆ (μ : ℂ) (_ : μ ≠ -1), Module.End.eigenspace (ad ℂ L h) μ :=
    iSup_le fun (μ : ℝ) => iSup_le fun (_ : 0 ≤ μ) => le_iSup₂_of_le (μ : ℂ) (fun hμ1 => by
      have := congrArg Complex.re hμ1
      simp only [Complex.ofReal_re, Complex.neg_re, Complex.one_re] at this
      linarith) le_rfl
  exact hx0 ((Submodule.disjoint_def.1 (Module.End.eigenspaces_iSupIndep (ad ℂ L h) (-1)))
    x h1 (hle hq))

/-- `l(h)` is the centraliser of `h`. -/
theorem mem_thetaStableLevi_iff (h x : L) : x ∈ thetaStableLevi h ↔ ⁅h, x⁆ = 0 := by
  simp [thetaStableLevi]

end Parabolic

namespace RelCohomPrep

open ComplementaryLemmas LieAlgebra.SpecialLinear LieAlgebra.Orthogonal Matrix

section

attribute [local instance 100] LieRing.ofAssociativeRing

variable (n R : Type*) [DecidableEq n] [Fintype n] [CommRing R]

/-- The negative transpose `X ↦ -Xᵀ` as a Lie algebra automorphism of `𝔤𝔩_n(R)`. -/
def negTranspose : Matrix n n R ≃ₗ⁅R⁆ Matrix n n R where
  toFun A := -Aᵀ
  invFun A := -Aᵀ
  map_add' A B := by simp [add_comm]
  map_smul' c A := by simp
  map_lie' {A B} := by
    simp only [Ring.lie_def, transpose_sub, transpose_mul, neg_sub, neg_mul_neg]
  left_inv A := by simp
  right_inv A := by simp

theorem negTranspose_apply (A : Matrix n n R) : negTranspose n R A = -Aᵀ := rfl

theorem mem_sl_iff (A : Matrix n n R) : A ∈ sl n R ↔ Matrix.trace A = 0 := LinearMap.mem_ker

/-- `θ(X) = -Xᵀ` restricted to `𝔰𝔩_n(R)`, which it preserves since `tr (-Xᵀ) = -tr X`. -/
def slNegTranspose : sl n R ≃ₗ⁅R⁆ sl n R :=
  have hmem : ∀ A : sl n R, -(A : Matrix n n R)ᵀ ∈ sl n R := fun A => by
    have := (mem_sl_iff n R (A : Matrix n n R)).1 A.2
    exact (mem_sl_iff n R _).2 (by simp [trace_neg, this])
  { toFun A := ⟨-(A : Matrix n n R)ᵀ, hmem A⟩
    invFun A := ⟨-(A : Matrix n n R)ᵀ, hmem A⟩
    map_add' A B := Subtype.ext ((negTranspose n R).map_add A B)
    map_smul' c A := Subtype.ext ((negTranspose n R).map_smul c A)
    map_lie' {A B} := Subtype.ext ((negTranspose n R).map_lie A B)
    left_inv A := Subtype.ext (show -(-(A : Matrix n n R)ᵀ)ᵀ = A by simp)
    right_inv A := Subtype.ext (show -(-(A : Matrix n n R)ᵀ)ᵀ = A by simp) }

theorem slNegTranspose_coe (A : sl n R) :
    ((slNegTranspose n R A : sl n R) : Matrix n n R) = -(A : Matrix n n R)ᵀ := rfl

/-- The orthogonal Lie algebra `𝔰𝔬_n(R) ∩ 𝔰𝔩_n(R)` as a Lie subalgebra of `𝔰𝔩_n(R)`. -/
def slSo : LieSubalgebra R (sl n R) := (so n R).comap (sl n R).incl

end

section

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : Type*} [DecidableEq n] [Fintype n]

/-- `θ(X) = -Xᵀ` is the Cartan involution of `𝔰𝔩_n(ℂ)`, the complexified Lie algebra of `SL_n(ℝ)`,
whose fixed points are `𝔰𝔬_n(ℂ)`, the complexified Lie algebra of `SO(n)`. -/
theorem isCartanInvolution_sl :
    IsCartanInvolution (slReal n) (slSo n ℂ) (slNegTranspose n ℂ) where
  lie_mem _ hA _ hB := lie_mem_slReal hA hB
  span_eq_top := span_slReal_eq_top
  involutive A := Subtype.ext (by simp [slNegTranspose_coe])
  mem_iff A := by
    rw [slSo, LieSubalgebra.mem_comap, LieSubalgebra.coe_incl, mem_so, Subtype.ext_iff]
    rw [slNegTranspose_coe]
    rw [neg_eq_iff_eq_neg]
  map_mem A hA i j := by
    rw [slNegTranspose_coe, Matrix.neg_apply, Matrix.transpose_apply, Complex.neg_im, hA, neg_zero]
  re_killingForm_neg A hA h0 := by
    rw [mem_slReal_iff] at hA
    have hne : ∃ i j, (A : Matrix n n ℂ) i j ≠ 0 := by
      by_contra! h
      exact h0 (Subtype.ext (Matrix.ext h))
    obtain ⟨i, j, hij⟩ := hne
    have hn : 0 < Fintype.card n := Fintype.card_pos_iff.2 ⟨i⟩
    have h : killingForm ℂ (sl n ℂ) A (slNegTranspose n ℂ A) =
        ((-(2 * Fintype.card n * ∑ i, ∑ j, ((A : Matrix n n ℂ) i j).re ^ 2) : ℝ) : ℂ) := by
      rw [killingForm_sl, slNegTranspose_coe, mul_neg, trace_neg, Matrix.trace]
      push_cast
      rw [mul_neg]
      congr 2
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [diag_apply, mul_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [transpose_apply, sq]
      have : (A : Matrix n n ℂ) i j = (((A : Matrix n n ℂ) i j).re : ℂ) :=
        Complex.ext rfl (hA i j)
      rw [← this]
    rw [h, Complex.ofReal_re, Left.neg_neg_iff]
    refine mul_pos (mul_pos two_pos (Nat.cast_pos.2 hn)) ?_
    refine Finset.sum_pos' (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      ⟨i, Finset.mem_univ _, Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨j, Finset.mem_univ _, ?_⟩⟩
    exact sq_pos_of_ne_zero fun h => hij (Complex.ext h (hA i j))

/-- The identity is not a Cartan involution of `𝔰𝔩₂(ℂ)` for the real form `𝔰𝔩₂(ℝ)`: the Killing
form is positive on `diag(1, -1)`. -/
theorem not_isCartanInvolution_refl_sl2 :
    ¬ IsCartanInvolution (slReal (Fin 2)) ⊤ (LieEquiv.refl : sl (Fin 2) ℂ ≃ₗ⁅ℂ⁆ sl (Fin 2) ℂ) := by
  intro h
  have hmem : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) ∈ sl (Fin 2) ℂ := by
    rw [mem_sl_iff]
    simp [trace_fin_two]
  have h0 : (⟨_, hmem⟩ : sl (Fin 2) ℂ) ≠ 0 := fun h0 => by
    have := congrFun (congrFun (congrArg Subtype.val h0) 0) 0
    simp at this
  have := h.re_killingForm_neg ⟨_, hmem⟩ (by
    intro i j; fin_cases i <;> fin_cases j <;> simp) h0
  rw [LieEquiv.refl_apply, killingForm_sl] at this
  norm_num [trace_fin_two] at this

/-- The identity is the Cartan involution of `𝔰𝔩_n(ℂ)` for the compact real form `𝔰𝔲(n)`. -/
theorem isCartanInvolution_refl_slSkew :
    IsCartanInvolution (slSkew n) ⊤ (LieEquiv.refl : sl n ℂ ≃ₗ⁅ℂ⁆ sl n ℂ) where
  lie_mem _ hA _ hB := lie_mem_slSkew hA hB
  span_eq_top := span_slSkew_eq_top
  involutive _ := rfl
  mem_iff A := iff_of_true (LieSubalgebra.mem_top A) rfl
  map_mem _ hA := hA
  re_killingForm_neg A hA h0 := by
    have hne : ∃ i j, (A : Matrix n n ℂ) i j ≠ 0 := by
      by_contra! h
      exact h0 (Subtype.ext (Matrix.ext h))
    obtain ⟨i, j, hij⟩ := hne
    have hn : 0 < Fintype.card n := Fintype.card_pos_iff.2 ⟨i⟩
    have h : killingForm ℂ (sl n ℂ) A A =
        ((-(2 * Fintype.card n * ∑ i, ∑ j, Complex.normSq ((A : Matrix n n ℂ) i j)) : ℝ) : ℂ) := by
      have hA' : (A : Matrix n n ℂ) = -(A : Matrix n n ℂ)ᴴ := by rw [hA, neg_neg]
      rw [killingForm_sl]
      nth_rewrite 2 [hA']
      rw [mul_neg, trace_neg, Matrix.trace]
      push_cast
      rw [mul_neg]
      congr 2
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [diag_apply, mul_apply]
      exact Finset.sum_congr rfl fun j _ => Complex.mul_conj _
    rw [LieEquiv.refl_apply, h, Complex.ofReal_re, Left.neg_neg_iff]
    refine mul_pos (mul_pos two_pos (Nat.cast_pos.2 hn)) ?_
    exact Finset.sum_pos' (fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
      ⟨i, Finset.mem_univ _, Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _)
        ⟨j, Finset.mem_univ _, Complex.normSq_pos.2 hij⟩⟩

end

end RelCohomPrep

