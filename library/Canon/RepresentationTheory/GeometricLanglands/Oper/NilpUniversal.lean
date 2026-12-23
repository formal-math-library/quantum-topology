import Canon.AlgebraicGeometry.Stack.BunG.VectorBundle
import Canon.RepresentationTheory.GeometricLanglands.GenericReduction
import Canon.RepresentationTheory.GeometricLanglands.Oper.Nilpotent
import Canon.RepresentationTheory.GeometricLanglands.Oper.Singularity
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.RepresentationTheory.Basic

noncomputable section

universe u

open PowerSeries CategoryTheory Limits MonoidalCategory

namespace BorelGaugeDatum

open ComplementaryLemmas TensorProduct

variable {ι k 𝔤 : Type*} [Fintype ι] [Field k] [CharZero k] [LieRing 𝔤] [LieAlgebra k 𝔤]
  {H : LieSubalgebra k 𝔤} (D : BorelGaugeDatum ι H) {R : Type*} [CommRing R] [Algebra k R]
  {d : ι → ℕ} {F : Type*} (A : F → OperForm D R d) {K : Type*} [Group K]
  (ev : D.arcBorel R⟦X⟧ →* K)

/-- The universal `K`-bundle of a family `A` of connections (2.9), `Op = F/B(R⟦t⟧)`, as the set of
its frames: the bundle induced along `ev : B(R⟦t⟧) → K`, that is, the pairs `(A, g)`, `g ∈ K`,
modulo `(A, g) ~ (h·A, ev(h) g)` for `h ∈ B(R⟦t⟧)`. For `ev = id` and for `B(R⟦t⟧) → G(R⟦t⟧)` these
are the universal bundles `F_B` and `F_G` on `Op × D̂`, for `ev = (t ↦ 0)` their fibres `P_B` and
`P_G` at `x`. As `B` is the Borel subgroup of the group of adjoint type, it acts freely on the
connections (2.9), so `K` acts freely on the frames.
See more: frenkel-gaitsgory-local-geometric-langlands, section 2.8, unnumbered.
See more: frenkel-gaitsgory-local-geometric-langlands, §3.5, p. 31, unnumbered.
Catalogue: rt-con-universal-bundle-classifying-map-op-nilp-g.
Catalogue: rt-con-universal-g-bundle-connection-op-rs-g-b-b-reductions. -/
def OperFrame : Type _ :=
  Quot fun p p' : F × K => ∃ h : D.arcBorel R⟦X⟧,
    (∀ x, h.1.1 (eulerConnection (operMatrix (A p.1)) x) =
      eulerConnection (operMatrix (A p'.1)) (h.1.1 x)) ∧ p'.2 = ev h * p.2

variable (R) in
/-- The map `B(R⟦t⟧) → B(R)`, `t ↦ 0`: the structure group of `P_B` is `B(R)`.
See more: frenkel-gaitsgory-local-geometric-langlands, section 2.8, unnumbered.
Catalogue: rt-con-universal-bundle-classifying-map-op-nilp-g. -/
def borelAtZero : D.arcBorel R⟦X⟧ →* D.arcBorel R :=
  ((autMap 𝔤 (atZero k R)).comp (Subgroup.subtype _)).codRestrict _ fun h => D.autMap_mem _ h.2

variable (R) in
/-- The forms of `Op^{RS,ϖ(λ̌)}_𝔤`: `t∇_{∂_t} = t∂_t + Σ φ_i f_i + q`, `φ_i(0)` units, `q ∈ 𝔟⟦t⟧`,
whose residue `A(0)` has image `c = ϖ(λ̌)` under `χ : 𝔤 → 𝔥//W` (supplied).
See more: frenkel-gaitsgory-local-geometric-langlands, §3.5, p. 31, unnumbered.
Catalogue: rt-con-universal-g-bundle-connection-op-rs-g-b-b-reductions. -/
def regSingForms {Q : Type*} (χ : R ⊗[k] 𝔤 → Q) (c : Q) : Set (OperForm D R 0) :=
  {A | χ ((atZero k R).toLinearMap.rTensor 𝔤 (operMatrix A)) = c}

namespace OperFrame

variable {D A ev}

/-- The projection of the universal bundle to the oper space, `[(A, g)] ↦ [A]`.
See more: frenkel-gaitsgory-local-geometric-langlands, section 2.8, unnumbered.
Catalogue: rt-con-universal-bundle-classifying-map-op-nilp-g. -/
def proj : D.OperFrame A ev →
    Quot fun a a' : F => D.GaugeRel (operMatrix (A a)) (operMatrix (A a')) :=
  Quot.map Prod.fst fun _ _ ⟨h, e, _⟩ => ⟨h, h.2, e⟩

/-- The right action of the structure group `K`, `[(A, g)] · c = [(A, g c)]`.
See more: frenkel-gaitsgory-local-geometric-langlands, section 2.8, unnumbered.
Catalogue: rt-con-universal-bundle-classifying-map-op-nilp-g. -/
def act (c : K) : D.OperFrame A ev → D.OperFrame A ev :=
  Quot.map (fun p => (p.1, p.2 * c)) fun _ _ ⟨h, e, e'⟩ => ⟨h, e, by rw [e', mul_assoc]⟩

/-- The reduction `F_K → F_{K'}` (`K ≤ K'`, e.g. `F_B → F_G`): `[(A, g)] ↦ [(A, g)]`.
See more: frenkel-gaitsgory-local-geometric-langlands, §3.5, p. 31, unnumbered.
Catalogue: rt-con-universal-g-bundle-connection-op-rs-g-b-b-reductions. -/
def ofLE {G : Type*} [Group G] {K K' : Subgroup G} {ev : D.arcBorel R⟦X⟧ →* K} (hK : K ≤ K') :
    D.OperFrame A ev → D.OperFrame A ((Subgroup.inclusion hK).comp ev) :=
  Quot.map (fun p => (p.1, Subgroup.inclusion hK p.2)) fun _ _ ⟨h, e, e'⟩ => ⟨h, e, by
    rw [e', map_mul, MonoidHom.comp_apply]⟩

/-- The universal connection on the bundle of Lie algebras `𝔤_F` over `Op × D̂`: in the frame `g` it
is `g⁻¹ (t∂_t + A) g`.
See more: frenkel-gaitsgory-local-geometric-langlands, §3.5, p. 31, unnumbered.
Catalogue: rt-con-universal-g-bundle-connection-op-rs-g-b-b-reductions. -/
def connection {K : Subgroup (LinearMap.GeneralLinearGroup R⟦X⟧ (R⟦X⟧ ⊗[k] 𝔤))}
    (hK : D.arcBorel R⟦X⟧ ≤ K) :
    D.OperFrame A (Subgroup.inclusion hK) → Module.End k (R⟦X⟧ ⊗[k] 𝔤) :=
  Quot.lift (fun p => p.2.1⁻¹.1.restrictScalars k ∘ₗ eulerConnection (operMatrix (A p.1)) ∘ₗ
    p.2.1.1.restrictScalars k) fun p p' ⟨h, e, e'⟩ => LinearMap.ext fun x => by
      have h₁ (y) : (h.1 * p.2.1)⁻¹.1 (h.1.1 y) = p.2.1⁻¹.1 y := by
        rw [mul_inv_rev, Units.val_mul, Module.End.mul_apply, ← Module.End.mul_apply (h.1⁻¹).1,
          Units.inv_mul, Module.End.one_apply]
      rw [e']
      exact (h₁ _).symm.trans (congrArg _ (e _))

end OperFrame

/-- The classifying map `Op^nilp_𝔤 → pt/B`: the `B(R)`-torsor `P_{B,Op^nilp}` (frames at `x` of
the universal nilpotent oper, `d = 1`) with its projection; `P_{G,Op^nilp}` is its image under
`OperFrame.ofLE` for `B(R) → G(R)`.
See more: frenkel-gaitsgory-local-geometric-langlands, section 2.8, unnumbered.
Catalogue: rt-con-universal-bundle-classifying-map-op-nilp-g. -/
def nilpClassifyingMap [IsReduced R] : D.OperFrame (fun F : D.LambdaNilpForm R 1 => F.toOperForm)
    (D.borelAtZero R) → D.NilpOper R :=
  OperFrame.proj

end BorelGaugeDatum

/-- `J^1_{≥0}(X)' = (T*X × ℝ_{≥0}) ∖ 0` on one fibre `V` of `T*X`: the total space of `O(-1)`.
See more: nadler-zaslow-constructible-fukaya, §5.1.1, unnumbered.
Catalogue: rt-con-tautological-r-bundle-o-t-x-identification-divisor-infinity-. -/
def SphericalCotangent.tautological (V : Type*) [AddCommGroup V] [Module ℝ V] : Set (V × ℝ) :=
  {p | 0 ≤ p.2 ∧ p ≠ 0}

/-- `T̄*X = J^1_{≥0}(X)'/ℝ_{>0}` on one fibre `V`; `O(-1)` is the quotient map `Quot.mk`.
See more: nadler-zaslow-constructible-fukaya, §5.1.1, unnumbered.
Catalogue: rt-con-tautological-r-bundle-o-t-x-identification-divisor-infinity-. -/
abbrev SphericalCotangent (V : Type*) [AddCommGroup V] [Module ℝ V] : Type _ :=
  Quot fun p q : SphericalCotangent.tautological V =>
    ∃ c : ℝ, 0 < c ∧ (q : V × ℝ) = c • (p : V × ℝ)

namespace SphericalCotangent

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The point `(ξ, 1)` of `J^1_{≥0}(X)'` over `ξ ∈ T*X`: the canonical section of `O(-1)` over
`T*X`, read in the coordinate `finiteCoord`.
See more: nadler-zaslow-constructible-fukaya, §5.1.1, unnumbered.
Catalogue: rt-con-tautological-r-bundle-o-t-x-identification-divisor-infinity-. -/
def cotangentSection (ξ : V) : tautological V :=
  ⟨(ξ, 1), zero_le_one, fun h => one_ne_zero (congrArg Prod.snd h)⟩

/-- `T*X ⊂ T̄*X`, `ξ ↦ [ξ, 1]`, the class of `cotangentSection ξ`.
See more: nadler-zaslow-constructible-fukaya, §5.1.1, unnumbered.
Catalogue: rt-con-tautological-r-bundle-o-t-x-identification-divisor-infinity-. -/
def ofCotangent (ξ : V) : SphericalCotangent V :=
  Quot.mk _ (cotangentSection ξ)

/-- The finite coordinate `[ξ, r] ↦ ξ/r` of `T̄*X`; over `T*X` the canonical trivialization
`[ξ, r] ↦ (ξ/r, 1)` of `O(-1)` is `cotangentSection ∘ finiteCoord`. On `T^∞X` (`r = 0`) it is `0`
(Mathlib's `0⁻¹ = 0`), a value no statement about the trivialization reads.
See more: nadler-zaslow-constructible-fukaya, §5.1.1, unnumbered.
Catalogue: rt-con-tautological-r-bundle-o-t-x-identification-divisor-infinity-. -/
def finiteCoord : SphericalCotangent V → V :=
  Quot.lift (fun p : tautological V => (p : V × ℝ).2⁻¹ • (p : V × ℝ).1)
    fun p q ⟨c, hc, hq⟩ => by
      simp only [hq, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_inv, smul_smul]
      congr 1
      rw [mul_comm c⁻¹, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]

/-- The divisor at infinity `T^∞X`, the classes `[ξ, 0]`, `ξ ≠ 0`.
See more: nadler-zaslow-constructible-fukaya, §5.1.1, unnumbered.
Catalogue: rt-con-tautological-r-bundle-o-t-x-identification-divisor-infinity-. -/
def infinity : Set (SphericalCotangent V) :=
  {x | ∃ p : tautological V, (p : V × ℝ).2 = 0 ∧ Quot.mk _ p = x}

variable [TopologicalSpace V]

/-- A trivialization of `O(-1)_∞`: a continuous section `x ↦ (sec x, 0)` of `O(-1)` over `T^∞X`.
See more: nadler-zaslow-constructible-fukaya, §5.1.1, unnumbered.
Catalogue: rt-con-tautological-r-bundle-o-t-x-identification-divisor-infinity-. -/
structure InfinityTrivialization where
  /-- The covector `sec x` with `(sec x, 0) ∈ O(-1)_x`. -/
  sec : infinity (V := V) → V
  sec_ne_zero (x : infinity (V := V)) : sec x ≠ 0
  mk_sec (x : infinity (V := V)) : Quot.mk _ (⟨(sec x, 0), le_rfl,
    fun h => sec_ne_zero x (congrArg Prod.fst h)⟩ : tautological V) = (x : SphericalCotangent V)
  continuous_sec : Continuous sec

/-- The (co-)sphere subbundle `S*X ⊂ T*X` of a trivialization of `O(-1)_∞`.
See more: nadler-zaslow-constructible-fukaya, §5.1.1, unnumbered.
Catalogue: rt-con-tautological-r-bundle-o-t-x-identification-divisor-infinity-. -/
def InfinityTrivialization.sphere (s : InfinityTrivialization (V := V)) : Set V :=
  Set.range s.sec

/-- The identification `T^∞X ≃ S*X` given by a trivialization of `O(-1)_∞`.
See more: nadler-zaslow-constructible-fukaya, §5.1.1, unnumbered.
Catalogue: rt-con-tautological-r-bundle-o-t-x-identification-divisor-infinity-. -/
def InfinityTrivialization.toSphere (s : InfinityTrivialization (V := V)) :
    infinity (V := V) ≃ s.sphere :=
  Equiv.ofInjective s.sec fun x y h => Subtype.ext <| by
    rw [← s.mk_sec x, ← s.mk_sec y]
    congr 3

end SphericalCotangent

/-- `Hecke(Ǧ,spec)^loc_x = (pt ×_ǧ pt)/Ǧ` by its functions: `Λ(ǧ^∨) = Sym(ǧ^∨[1])` (`ǧ^∨` in degree
`-1`) with `Ǧ` acting through the dual `ρ^∨` of the adjoint representation `ρ`.
See more: gaitsgory-outline-gl2, §4.6.1, eq. (4.4).
Catalogue: rt-def-local-spectral-hecke-stack-hecke-loc-x. -/
def Representation.localSpectralHecke {k G 𝔤 : Type*} [Field k] [Group G] [AddCommGroup 𝔤]
    [Module k 𝔤] (ρ : Representation k G 𝔤) :
    Representation k G (ExteriorAlgebra k (Module.Dual k 𝔤)) where
  toFun g := (ExteriorAlgebra.map (ρ.dual g)).toLinearMap
  map_one' := by
    rw [map_one, Module.End.one_eq_id, ExteriorAlgebra.map_id, AlgHom.toLinearMap_id]; rfl
  map_mul' g h := by
    rw [map_mul, Module.End.mul_eq_comp, ← ExteriorAlgebra.map_comp_map,
      AlgHom.comp_toLinearMap]; rfl

namespace AlgebraicGeometry

/-- `Q_G`, by its groupoid of `k`-points `B(K)\(G(A)/G(O) × T(K))`, `q : B(K) → T(K)` the
projection: `γ` identifies `P_T` with `2ρ̌(ω_X^{1/2})` generically. For `q` onto: `N(K)\G(A)/G(O)`.
See more: gaitsgory-outline-gl2, §1.3.1, unnumbered.
Catalogue: rt-con-prestack-q-g. -/
abbrev WhittakerPrestack {GA : Type*} [Group GA] (Y : Type*) [MulAction GA Y] {TK : Type*}
    [CommGroup TK] (BK : Subgroup GA) (q : BK →* TK) : Type _ :=
  ParabolicWhittakerPrestack Y BK q

/-- A triple `(P_G, U, α)` on `X ×_S T`, `U` meeting every fibre over `T`, with `P_{B,U}` (the
`B`-bundle `α`, mapping equivariantly to `P_G|_U`) and `P_{T,U}` (induced along `B → T`).
See more: gaitsgory-outline-gl2, §5.1.1.
Catalogue: rt-not-induced-borel-torus-bundles-generic-reduction. -/
structure GenericBorelReduction {X S : Scheme.{u}} (p : X ⟶ S) {𝒢 𝓑 𝒯 : Over X} [GrpObj 𝒢]
    [GrpObj 𝓑] [GrpObj 𝒯] (iB : 𝓑 ⟶ 𝒢) [IsMonHom iB] (qT : 𝓑 ⟶ 𝒯) [IsMonHom qT] where
  /-- The test scheme `T`. -/
  base : Over S
  /-- `P_G`. -/
  bundle : Scheme.Torsor 𝒢 ((Over.pullback p).obj base)
  /-- The open `U ⊆ X ×_S T`. -/
  U : ((Over.pullback p).obj base).left.Opens
  meets_fibres (t : base.left) : ∃ y ∈ U, (pullback.fst base.hom p).base y = t
  /-- `P_{B,U}`. -/
  borel : Scheme.Torsor 𝓑 (Over.mk (U.ι ≫ ((Over.pullback p).obj base).hom))
  /-- `α : P_{B,U} → P_G|_U`. -/
  toBundle : borel.tot ⟶ bundle.tot
  toBundle_proj : toBundle ≫ bundle.proj = borel.proj ≫ Over.homMk U.ι
  smul_toBundle : ModObj.smul (M := 𝓑) (X := borel.tot) ≫ toBundle =
    (iB ⊗ₘ toBundle) ≫ ModObj.smul (M := 𝒢) (X := bundle.tot)
  /-- `P_{T,U}`. -/
  torus : Scheme.Torsor 𝒯 (Over.mk (U.ι ≫ ((Over.pullback p).obj base).hom))
  /-- `P_{B,U} → P_{T,U}`. -/
  toTorus : borel.tot ⟶ torus.tot
  toTorus_proj : toTorus ≫ torus.proj = borel.proj
  smul_toTorus : ModObj.smul (M := 𝓑) (X := borel.tot) ≫ toTorus =
    (qT ⊗ₘ toTorus) ≫ ModObj.smul (M := 𝒯) (X := torus.tot)

variable {MA : Type*} [Group MA] (MO NA : Subgroup MA) (NK : Subgroup NA)

/-- `Bun_{N(M),P_T}` by its `k`-points: `N(K)\(N(A) t M(O)/M(O))`, `t` an adelic representative of
`P_T` (`ρ_M(ω_X)` or `ρ(ω_X)`), `M(A) ⊇ N(A), M(O)`.
See more: glc-iii-parabolic-induction, §10.6.7.
Catalogue: rt-con-translation-map-transl-p-bunn-m-z-bunn-z. -/
abbrev TwistedUnipotentBun (t : MA) : Type _ :=
  ActionCategory NK (MulAction.orbit NA (t : MA ⧸ MO))

/-- `transl_{ρ_P(ω_X)} : Bun_{N(M),t} → Bun_{N(M),z t}`, `y ↦ y z = z y` for `z` (representing
`ρ_P(ω_X)`) central in `M(A)`.
See more: glc-iii-parabolic-induction, §10.6.7.
Catalogue: rt-con-translation-map-transl-p-bunn-m-z-bunn-z. -/
def centralTranslation (z : Subgroup.center MA) (t : MA) :
    TwistedUnipotentBun MO NA NK t ⥤ TwistedUnipotentBun MO NA NK (z * t) :=
  ActionCategory.mapOfMonoidHom (MonoidHom.id NK)
    ⟨fun x => ⟨(z : MA) • (x : MA ⧸ MO), by
      obtain ⟨m, hm⟩ := x.2
      refine ⟨m, ?_⟩
      rw [← hm]
      change ((m : MA) • (QuotientGroup.mk (↑z * t) : MA ⧸ MO)) =
        (z : MA) • ((m : MA) • (QuotientGroup.mk t : MA ⧸ MO))
      rw [MulAction.Quotient.smul_mk, MulAction.Quotient.smul_mk, MulAction.Quotient.smul_mk,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_assoc,
        Subgroup.mem_center_iff.1 z.2]⟩, fun m x => Subtype.ext <| by
      change (z : MA) • ((m : NA) : MA) • (x : MA ⧸ MO) = ((m : NA) : MA) • (z : MA) • (x : MA ⧸ MO)
      rw [smul_smul, smul_smul, Subgroup.mem_center_iff.1 z.2]⟩

end AlgebraicGeometry
