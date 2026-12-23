import Canon.AlgebraicGeometry.FarguesFontaine.Ainf
import Mathlib.RingTheory.Perfectoid.FontaineTheta
import Mathlib.RingTheory.WittVector.Domain
import Mathlib.RingTheory.WittVector.Identities

universe u

noncomputable section

variable (S : Type u) [CommRing S] (p : ℕ) [Fact p.Prime] in
/-- A ring `S` is perfectoid (an integral perfectoid ring) if it is `π`-adically complete for some
`π ∈ S` with `πᵖ ∣ p`, the Frobenius `S/pS → S/pS` is surjective (every `x` is `yᵖ + p c`), and the
kernel of Fontaine's `θ : A_inf(S) = W(S♭) → S` is principal (`S` being `p`-adically complete).
See more: bms-integral-padic-hodge, Definition 3.5.
See more: scholze-weinstein-berkeley, Definition 17.5.1.
See more: hesselholt-nikolaus-tc, Definition 1.3.1.
Catalogue: nt-def-integral-perfectoid-ring. -/
def IsPerfectoidRing : Prop :=
  (∃ π : S, IsAdicComplete (Ideal.span {π}) S ∧ π ^ p ∣ (p : S)) ∧
    (∀ x : S, ∃ y c : S, x = y ^ p + p * c) ∧
    ∃ _ : IsAdicComplete (Ideal.span {(p : S)}) S, ∀ _ : Fact ¬IsUnit (p : S),
      (RingHom.ker (WittVector.fontaineTheta S p)).IsPrincipal

namespace Ainf

variable {O : Type u} [CommRing O] {p : ℕ} [Fact p.Prime] [Fact ¬IsUnit (p : O)]

/-- The element `ξ = 1 + [ε^{1/p}] + ⋯ + [ε^{1/p}]^{p-1} = μ/φ⁻¹(μ) ∈ A_inf(O)` attached to
`ε ∈ O♭` (`μ = [ε] - 1`, `[·]` the Teichmüller lift, `ε^{1/p} = φ⁻¹(ε)`); for
`ε = (1, ζ_p, ζ_{p²}, …)` it generates `ker θ`.
See more: bms-integral-padic-hodge, p. 4, prose.
See more: fontaine-ouyang, p. 123, prose.
Catalogue: nt-def-the-element-generating-ker. -/
def xi (ε : PreTilt O p) : Ainf O p :=
  ∑ i ∈ Finset.range p, WittVector.teichmuller p ((frobeniusEquiv (PreTilt O p) p).symm ε) ^ i

end Ainf

namespace TruncatedWittVector

variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]

/-- The Witt vector Frobenius `F : W_{r+1}(R) → W_r(R)` on truncated Witt vectors:
`WittVector.frobenius` followed by truncation, which factors through `W_{r+1}(R)` since
`F(V^{r+1} y) = p V^r y`.
See more: bms-integral-padic-hodge, p. 10, prose.
Catalogue: nt-def-alternative-witt-vector-description-of-a-inf. -/
def frobenius (r : ℕ) : TruncatedWittVector p (r + 1) R →+* TruncatedWittVector p r R :=
  RingHom.liftOfSurjective (WittVector.truncate (r + 1))
    (WittVector.truncate_surjective p (r + 1) R)
    ⟨(WittVector.truncate r).comp WittVector.frobenius, fun x hx => by
      have hx' := WittVector.eq_iterate_verschiebung ((WittVector.mem_ker_truncate _ x).1 hx)
      rw [RingHom.mem_ker, RingHom.comp_apply, hx', Function.iterate_succ_apply',
        WittVector.frobenius_verschiebung, map_mul,
        RingHom.mem_ker.1 ((WittVector.mem_ker_truncate r _).2 fun i hi =>
          WittVector.iterate_verschiebung_coeff_eq_zero _ hi), zero_mul]⟩

variable (R p) in
/-- The inverse limit `lim_F W_r(R)` of the truncated Witt vector rings along the Frobenius
`F : W_{r+1}(R) → W_r(R)`, as the subring of `∏_r W_r(R)` of families with `F(x_{r+1}) = x_r`;
for `R = O` perfectoid it is `A_inf(O)`.
See more: bms-integral-padic-hodge, p. 10, prose.
Catalogue: nt-def-alternative-witt-vector-description-of-a-inf. -/
def frobeniusLimit : Subring (∀ r : ℕ, TruncatedWittVector p r R) where
  carrier := {x | ∀ r, frobenius r (x (r + 1)) = x r}
  mul_mem' {x y} hx hy r := by
    show frobenius r (x (r + 1) * y (r + 1)) = x r * y r
    rw [map_mul, hx r, hy r]
  one_mem' r := map_one (frobenius r)
  add_mem' {x y} hx hy r := by
    show frobenius r (x (r + 1) + y (r + 1)) = x r + y r
    rw [map_add, hx r, hy r]
  zero_mem' r := map_zero (frobenius r)
  neg_mem' {x} hx r := by
    show frobenius r (-x (r + 1)) = -x r
    rw [map_neg, hx r]

end TruncatedWittVector

namespace Ainf

variable (O : Type u) [CommRing O] (p : ℕ) [Fact p.Prime] [Fact ¬IsUnit (p : O)]

/-- The maps `θ̃_r : A_inf(O) → W_r(O)` of the description `A_inf = lim_F W_r(O)`: ring maps with
`F ∘ θ̃_{r+1} = θ̃_r`, reducing modulo `p` to `W(O♭) → W_r(O♭) → W_r(O/p)`, induced by the `r`-th
projection `x ↦ x⁽ʳ⁾ : O♭ → O/p`.
See more: bms-integral-padic-hodge, p. 10, prose.
Catalogue: nt-def-the-maps-r-and-r-a-inf-w-r-o. -/
structure ThetaFamily where
  /-- `θ̃_r : A_inf(O) → W_r(O)`. -/
  thetaTilde : ∀ r : ℕ, Ainf O p →+* TruncatedWittVector p r O
  frobenius_comp : ∀ r, (TruncatedWittVector.frobenius r).comp (thetaTilde (r + 1)) = thetaTilde r
  mk_coeff : ∀ (r : ℕ) (x : Ainf O p) (i : Fin r),
    Ideal.Quotient.mk (Ideal.span {(p : O)}) ((thetaTilde r x).coeff i) =
      PreTilt.coeff r (x.coeff i)

variable {O p}

/-- The twisted maps `θ_r := θ̃_r ∘ φ^r : A_inf(O) → W_r(O)`, `φ = W(Frobenius of O♭)`; `θ_1` is
Fontaine's `θ` and `θ_r([x]) = [x♯]`.
See more: bms-integral-padic-hodge, p. 10, prose.
Catalogue: nt-def-the-maps-r-and-r-a-inf-w-r-o. -/
def ThetaFamily.theta (T : ThetaFamily O p) (r : ℕ) : Ainf O p →+* TruncatedWittVector p r O :=
  (T.thetaTilde r).comp (WittVector.map (iterateFrobenius (PreTilt O p) p r))

end Ainf
