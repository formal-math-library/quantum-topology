import Canon.RingTheory.Perfectoid.Integral
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Padics.PadicIntegers

open WittVector

namespace PerfectoidIntegralSanity

/-- `p` is not a unit in `ZMod p` (it is `0`). -/
instance factNotIsUnitZMod (p : ℕ) [Fact p.Prime] : Fact ¬IsUnit (p : ZMod p) :=
  ⟨by rw [ZMod.natCast_self]; exact not_isUnit_zero⟩

/-- The identification `ZMod p / (p) → ZMod p` (`p = 0` in `ZMod p`). -/
def modPToZMod (p : ℕ) : ModP (ZMod p) p →+* ZMod p :=
  Ideal.Quotient.lift _ (RingHom.id _) fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    simp

/-- `modPToZMod` is a section of the quotient map. -/
theorem mk_modPToZMod (p : ℕ) (z : ModP (ZMod p) p) :
    Ideal.Quotient.mk _ (modPToZMod p z) = z := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [modPToZMod, Ideal.Quotient.lift_mk, RingHom.id_apply]

/-- A perfect `𝔽_p`-algebra is perfectoid (`π = 0`): `ZMod p` is, with `ker θ = (p)`.
Catalogue: nt-def-integral-perfectoid-ring. -/
theorem isPerfectoidRing_zmod (p : ℕ) [Fact p.Prime] : IsPerfectoidRing (ZMod p) p := by
  have hp0 : (p : ZMod p) = 0 := ZMod.natCast_self p
  have hbot : Ideal.span {(p : ZMod p)} = ⊥ := by rw [hp0, Ideal.span_singleton_eq_bot]
  have hc : IsAdicComplete (Ideal.span {(p : ZMod p)}) (ZMod p) := by
    rw [hbot]; infer_instance
  unfold IsPerfectoidRing
  refine ⟨⟨0, ?_, by rw [hp0]; exact dvd_zero _⟩,
    fun x => ⟨x, 0, by rw [ZMod.pow_card, mul_zero, add_zero]⟩, hc,
    fun _ => ⟨⟨(p : WittVector p (PreTilt (ZMod p) p)), ?_⟩⟩⟩
  · rw [Ideal.span_singleton_eq_bot.2 rfl]; infer_instance
  have : (Ideal.span {(p : ZMod p)}).IsPrime := by rw [hbot]; exact Ideal.isPrime_bot
  ext x
  rw [RingHom.mem_ker, Submodule.mem_span_singleton]
  constructor
  · intro hx
    have h0 : PreTilt.coeff 0 (x.coeff 0) = 0 := by
      rw [← WittVector.mk_fontaineTheta, hx, map_zero]
    have hn : ∀ n, PreTilt.coeff n (x.coeff 0) = 0 := fun n => by
      induction n with
      | zero => exact h0
      | succ n ih => exact IsReduced.eq_zero _ ⟨p, by rw [PreTilt.coeff_pow_p]; exact ih⟩
    have hx0 : x.coeff 0 = 0 := Perfection.ext fun n => by
      show PreTilt.coeff n (x.coeff 0) = PreTilt.coeff n 0
      rw [map_zero]; exact hn n
    obtain ⟨z, hz⟩ := WittVector.map_surjective (f := frobenius (PreTilt (ZMod p) p) p)
      (hf := fun a => ⟨(frobeniusEquiv (PreTilt (ZMod p) p) p).symm a,
        frobenius_apply_frobeniusEquiv_symm _ p a⟩) (x.shift 1)
    rw [← WittVector.frobenius_eq_map_frobenius] at hz
    have hx1 : x = verschiebung (x.shift 1) := by
      simpa using WittVector.eq_iterate_verschiebung (n := 1) (x := x)
        fun i hi => by rw [Nat.lt_one_iff.1 hi]; exact hx0
    refine ⟨z, ?_⟩
    rw [smul_eq_mul, hx1, ← hz, WittVector.verschiebung_frobenius]
  · rintro ⟨b, rfl⟩
    rw [smul_eq_mul, map_mul, map_natCast, hp0, mul_zero]

/-- `ℤ_p` is not perfectoid: no `π` with `ℤ_p` `π`-adically complete and `πᵖ ∣ p` (a unit `π` makes
the `π`-adic topology non-Hausdorff; otherwise `p ∣ π` and `pᵖ ∣ p`).
Catalogue: nt-def-integral-perfectoid-ring. -/
theorem not_isPerfectoidRing_padicInt (p : ℕ) [Fact p.Prime] : ¬IsPerfectoidRing ℤ_[p] p := by
  intro h
  unfold IsPerfectoidRing at h
  obtain ⟨⟨π, hc, hdvd⟩, -, -⟩ := h
  by_cases hπ : IsUnit π
  · have htop : Ideal.span {π} = ⊤ := Ideal.span_singleton_eq_top.2 hπ
    refine one_ne_zero (IsHausdorff.haus hc.toIsHausdorff (1 : ℤ_[p]) fun n => ?_)
    rw [htop, Ideal.top_pow, Submodule.top_smul]
    exact SModEq.top
  · have hpπ : (p : ℤ_[p]) ∣ π := (PadicInt.norm_lt_one_iff_dvd π).1 (PadicInt.not_isUnit_iff.1 hπ)
    have hpnu : ¬IsUnit (p : ℤ_[p]) :=
      PadicInt.not_isUnit_iff.2 ((PadicInt.norm_lt_one_iff_dvd _).2 dvd_rfl)
    have hp0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
    have h : (p : ℤ_[p]) ^ p ∣ (p : ℤ_[p]) ^ 1 := by
      rw [pow_one]; exact (pow_dvd_pow_of_dvd hpπ p).trans hdvd
    have := (pow_dvd_pow_iff hp0 hpnu).1 h
    have := (Fact.out : p.Prime).two_le
    omega

/-- Degenerate case: the zero ring is perfectoid (`π = 0`; the kernel clause is vacuous since `p`
is a unit).
Catalogue: nt-def-integral-perfectoid-ring. -/
theorem isPerfectoidRing_punit (p : ℕ) [Fact p.Prime] : IsPerfectoidRing PUnit p := by
  unfold IsPerfectoidRing
  refine ⟨⟨0, inferInstance, ⟨0, Subsingleton.elim _ _⟩⟩,
    fun _ => ⟨0, 0, Subsingleton.elim _ _⟩, inferInstance, fun h => ?_⟩
  exact (h.out (isUnit_of_subsingleton _)).elim

/-- Degenerate case: a perfectoid ring in which `p` is a unit is the zero ring (`π` is then a
unit, and the `π`-adic topology is Hausdorff).
Catalogue: nt-def-integral-perfectoid-ring. -/
theorem subsingleton_of_isPerfectoidRing_of_isUnit {S : Type*} [CommRing S] (p : ℕ)
    [hp : Fact p.Prime] (h : IsPerfectoidRing S p) (hu : IsUnit (p : S)) : Subsingleton S := by
  unfold IsPerfectoidRing at h
  obtain ⟨⟨π, hc, c, hπ⟩, -, -⟩ := h
  have hπu : IsUnit π := by
    rw [hπ] at hu
    exact (isUnit_pow_iff hp.out.ne_zero).mp (isUnit_of_mul_isUnit_left hu)
  rw [Ideal.span_singleton_eq_top.mpr hπu] at hc
  exact hc.subsingleton

section Xi

variable {O : Type*} [CommRing O] {p : ℕ} [Fact p.Prime] [Fact ¬IsUnit (p : O)]

/-- `ξ · φ⁻¹(μ) = μ`: `ξ · ([ε^{1/p}] - 1) = [ε] - 1`.
Catalogue: nt-def-the-element-generating-ker. -/
theorem xi_mul_teichmuller_sub_one (ε : PreTilt O p) :
    Ainf.xi ε * (teichmuller p ((frobeniusEquiv (PreTilt O p) p).symm ε) - 1) = Ainf.mu ε := by
  rw [Ainf.mu, Ainf.xi, geom_sum_mul, ← map_pow (teichmuller p), frobeniusEquiv_symm_pow_p]

/-- Degenerate case: for `ε = 1`, `ξ = 1 + 1 + ⋯ + 1 = p`.
Catalogue: nt-def-the-element-generating-ker. -/
theorem xi_one : Ainf.xi (1 : PreTilt O p) = (p : Ainf O p) := by
  simp [Ainf.xi]

/-- For `ε = (1, ζ_p, …)` (`ε♯ = 1`, `(ε^{1/p})♯ ≠ 1`) in a domain,
`θ(ξ) = 1 + ζ_p + ⋯ + ζ_p^{p-1} = 0`.
Catalogue: nt-def-the-element-generating-ker. -/
theorem fontaineTheta_xi [IsDomain O] [IsAdicComplete (Ideal.span {(p : O)}) O]
    (ε : PreTilt O p) (h1 : ε.untilt = 1)
    (h2 : ((frobeniusEquiv (PreTilt O p) p).symm ε).untilt ≠ 1) :
    fontaineTheta O p (Ainf.xi ε) = 0 := by
  have hsum : fontaineTheta O p (Ainf.xi ε) =
      ∑ i ∈ Finset.range p, ((frobeniusEquiv (PreTilt O p) p).symm ε).untilt ^ i := by
    simp only [Ainf.xi, map_sum, map_pow, fontaineTheta_teichmuller]
  have hζp : ((frobeniusEquiv (PreTilt O p) p).symm ε).untilt ^ p = 1 := by
    rw [← map_pow (PreTilt.untilt (O := O) (p := p)), frobeniusEquiv_symm_pow_p, h1]
  have h := mul_geom_sum (((frobeniusEquiv (PreTilt O p) p).symm ε).untilt) p
  rw [hζp, sub_self] at h
  rw [hsum]
  exact (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 h2)

/-- The reduction of `ξ` to `O♭` is `(ε^{1/p} - 1)^{p-1}` (so `v♭(ξ̄) = (p-1) v♭(ε^{1/p} - 1) = 1`
for `O = O_C`), when `O♭` is a domain and `ε^{1/p} ≠ 1`.
Catalogue: nt-def-the-element-generating-ker. -/
theorem constantCoeff_xi [IsDomain (PreTilt O p)] (ε : PreTilt O p)
    (h : (frobeniusEquiv (PreTilt O p) p).symm ε ≠ 1) :
    constantCoeff (Ainf.xi ε) = ((frobeniusEquiv (PreTilt O p) p).symm ε - 1) ^ (p - 1) := by
  have hsum : constantCoeff (Ainf.xi ε) =
      ∑ i ∈ Finset.range p, ((frobeniusEquiv (PreTilt O p) p).symm ε) ^ i := by
    simp only [Ainf.xi, map_sum, map_pow, constantCoeff_apply, teichmuller_coeff_zero]
  rw [hsum]
  apply mul_left_cancel₀ (sub_ne_zero.2 h)
  rw [mul_geom_sum, ← pow_succ', Nat.sub_add_cancel (Fact.out : p.Prime).one_le, sub_pow_char,
    one_pow]

end Xi

/-- `F` on truncations is the truncated Witt vector Frobenius (not the restriction).
Catalogue: nt-def-alternative-witt-vector-description-of-a-inf. -/
theorem frobenius_truncate {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] (r : ℕ)
    (x : WittVector p R) :
    TruncatedWittVector.frobenius r (truncate (r + 1) x) = truncate r (frobenius x) :=
  RingHom.liftOfSurjective_comp_apply _ _ _ x

/-- Over `ℤ`, `F([2]) ∈ W_1(ℤ) = ℤ` is `2ᵖ` (the first ghost component of `[2]`).
Catalogue: nt-def-alternative-witt-vector-description-of-a-inf. -/
theorem coeff_frobenius_truncate_teichmuller_two (p : ℕ) [Fact p.Prime] :
    (TruncatedWittVector.frobenius 1 (truncate 2 (teichmuller p (2 : ℤ)))).coeff 0 = 2 ^ p := by
  have hg : ∀ y : WittVector p ℤ, ghostComponent 0 y = y.coeff 0 := fun y => by
    simp [ghostComponent_apply, wittPolynomial_zero]
  rw [frobenius_truncate, coeff_truncate, Fin.val_zero, ← hg, ghostComponent_frobenius,
    ghostComponent_teichmuller, pow_one]

/-- The Teichmüller family `([2])_r` is restriction-compatible but not `F`-compatible over `ℤ`:
it is not in `lim_F W_r(ℤ)`.
Catalogue: nt-def-alternative-witt-vector-description-of-a-inf. -/
theorem teichmuller_two_not_mem_frobeniusLimit (p : ℕ) [Fact p.Prime] :
    (fun r => truncate r (teichmuller p (2 : ℤ))) ∉ TruncatedWittVector.frobeniusLimit p ℤ := by
  intro h
  have h1 : TruncatedWittVector.frobenius 1 (truncate 2 (teichmuller p (2 : ℤ))) =
      truncate 1 (teichmuller p (2 : ℤ)) := h 1
  have h2 := congrArg (TruncatedWittVector.coeff 0) h1
  rw [coeff_frobenius_truncate_teichmuller_two, coeff_truncate, Fin.val_zero,
    teichmuller_coeff_zero] at h2
  have h4 : (2 : ℤ) ^ 2 ≤ 2 ^ p := pow_le_pow_right₀ (by norm_num) (Fact.out : p.Prime).two_le
  rw [h2] at h4
  norm_num at h4

/-- Over `ZMod p` (Frobenius the identity), every Teichmüller family `([a])_r` lies in `lim_F W_r`.
Catalogue: nt-def-alternative-witt-vector-description-of-a-inf. -/
theorem teichmuller_mem_frobeniusLimit_zmod (p : ℕ) [Fact p.Prime] (a : ZMod p) :
    (fun r => truncate r (teichmuller p a)) ∈ TruncatedWittVector.frobeniusLimit p (ZMod p) := by
  show ∀ r : ℕ, TruncatedWittVector.frobenius r (truncate (r + 1) (teichmuller p a)) =
    truncate r (teichmuller p a)
  intro r
  rw [frobenius_truncate, WittVector.frobenius_eq_map_frobenius, WittVector.map_teichmuller,
    frobenius_def, ZMod.pow_card]

section Theta

variable {O : Type*} [CommRing O] {p : ℕ} [Fact p.Prime] [Fact ¬IsUnit (p : O)]

/-- `θ_r` reduces modulo `p` to `W(pr_0)`: `θ_r(x)ᵢ ≡ (xᵢ)⁽⁰⁾ mod p`; e.g. `θ_r([x]) ≡ [x♯]`.
Catalogue: nt-def-the-maps-r-and-r-a-inf-w-r-o. -/
theorem mk_theta_coeff (T : Ainf.ThetaFamily O p) (r : ℕ) (a : Ainf O p) (i : Fin r) :
    Ideal.Quotient.mk (Ideal.span {(p : O)}) ((T.theta r a).coeff i) =
      PreTilt.coeff 0 (a.coeff i) := by
  rw [Ainf.ThetaFamily.theta, RingHom.comp_apply, T.mk_coeff, WittVector.map_coeff,
    iterateFrobenius_def, ← iterate_frobenius]
  have := PreTilt.coeff_iterate_frobenius (O := O) (p := p) 0 r (a.coeff i)
  rwa [zero_add] at this

/-- `F ∘ θ_{r+1} = θ_r ∘ φ`.
Catalogue: nt-def-the-maps-r-and-r-a-inf-w-r-o. -/
theorem frobenius_comp_theta (T : Ainf.ThetaFamily O p) (r : ℕ) :
    (TruncatedWittVector.frobenius r).comp (T.theta (r + 1)) =
      (T.theta r).comp (WittVector.map (frobenius (PreTilt O p) p)) := by
  refine RingHom.ext fun a => ?_
  simp only [Ainf.ThetaFamily.theta, RingHom.comp_apply]
  rw [← RingHom.comp_apply (TruncatedWittVector.frobenius r) (T.thetaTilde (r + 1)),
    T.frobenius_comp]
  congr 1
  ext n
  simp only [WittVector.map_coeff]
  rw [iterateFrobenius_def, iterateFrobenius_def, frobenius_def, ← pow_mul, ← pow_succ']

end Theta

/-- The `θ̃`-family of the perfectoid ring `O = ZMod p` (perfectoid by `isPerfectoidRing_zmod`):
`θ̃_r = W_r(pr_r) : W(O♭) → W_r(O/p) = W_r(O)`. For `S` perfect of characteristic `p`, `θ_r` is the
restriction `W(S) → W_r(S)` (BMS Example 3.15); here `O♭ ≅ 𝔽_p` and `A_inf(O) = W(𝔽_p) = ℤ_p`.
See more: bms-integral-padic-hodge, Example 3.15.
Catalogue: nt-def-the-maps-r-and-r-a-inf-w-r-o. -/
noncomputable def thetaFamilyZMod (p : ℕ) [Fact p.Prime] : Ainf.ThetaFamily (ZMod p) p where
  thetaTilde r := (truncate r).comp (WittVector.map ((modPToZMod p).comp (PreTilt.coeff r)))
  frobenius_comp r := RingHom.ext fun a => by
    simp only [RingHom.comp_apply]
    rw [frobenius_truncate]
    congr 1
    ext n
    rw [WittVector.coeff_frobenius_charP, WittVector.map_coeff, WittVector.map_coeff,
      RingHom.comp_apply, RingHom.comp_apply, ← map_pow (modPToZMod p), PreTilt.coeff_pow_p]
  mk_coeff r x i := by
    simp only [RingHom.comp_apply, WittVector.coeff_truncate, WittVector.map_coeff]
    exact mk_modPToZMod p _

/-- The laws of `θ̃` are satisfiable: for the perfect ring `ZMod p`, `θ̃_r = W_r(pr_r)`.
Catalogue: nt-def-the-maps-r-and-r-a-inf-w-r-o. -/
theorem nonempty_thetaFamily_zmod (p : ℕ) [Fact p.Prime] :
    Nonempty (Ainf.ThetaFamily (ZMod p) p) :=
  ⟨thetaFamilyZMod p⟩

/-- The laws of `θ̃` pin the family: over `ZMod p` (`(p) = 0`, so reduction mod `p` is injective)
the law `θ̃_r(x)ᵢ ≡ (xᵢ)⁽ʳ⁾ mod p` determines every coordinate, and there is at most one family.
Catalogue: nt-def-the-maps-r-and-r-a-inf-w-r-o. -/
theorem subsingleton_thetaFamily_zmod (p : ℕ) [Fact p.Prime] :
    Subsingleton (Ainf.ThetaFamily (ZMod p) p) := by
  have hbot : Ideal.span {(p : ZMod p)} = ⊥ := by
    rw [ZMod.natCast_self, Ideal.span_singleton_eq_bot]
  have hinj : Function.Injective (Ideal.Quotient.mk (Ideal.span {(p : ZMod p)})) :=
    (RingHom.injective_iff_ker_eq_bot _).2 (by rw [Ideal.mk_ker, hbot])
  constructor
  rintro ⟨T, hT, mT⟩ ⟨T', hT', mT'⟩
  have : T = T' := funext fun r => RingHom.ext fun x => TruncatedWittVector.ext fun i =>
    hinj ((mT r x i).trans (mT' r x i).symm)
  subst this
  rfl

end PerfectoidIntegralSanity
