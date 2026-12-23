import Canon.Lemmas.ComplementaryLemmas.KacMoodyModules.DegreeZero
import Canon.RepresentationTheory.Lie.CategoryO.Verma
import Canon.RepresentationTheory.GeometricLanglands.Oper.FeiginFrenkel

universe u v

open Module

namespace LieAlgebra

variable (k : Type u) [Field k] [CharZero k] (g : Type v) [LieRing g] [LieAlgebra k g]
  [FiniteDimensional k g]

variable {k g} in
/-- The dual (reflected) level `κ' = -κ + 2·crit` of a level `κ`: its reflection about
`crit = -½ κ_Kil`. In particular `crit' = crit`.
See more: Gaitsgory et al., *Proof of the geometric Langlands conjecture II*, §2.2.1, unnumbered.
See more: Gaitsgory et al., *Proof of the geometric Langlands conjecture II*, §10.5.1, unnumbered.
Catalogue: rt-def-dual-level, rt-def-reflected-level. -/
noncomputable def dualLevel (κ : LinearMap.BilinForm k g) : LinearMap.BilinForm k g :=
  -κ + (2 : k) • kacMoodyForm k g

/-- `Z`, the centre of the completed enveloping algebra of `𝔤((t))`, twisted by the critical form
`c = -½ κ_Kil`: the centre of the category of smooth `U(ĝ_c)/(1 - 1)`-modules.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system, §2.9.3, unnumbered.
Catalogue: rt-def-center-z-completed-twisted-enveloping-algebra. -/
abbrev criticalCompletedCenter : Type _ :=
  FormalAffineKacMoody.CompletedCenter k g (kacMoodyForm k g)
    (fun x y z ↦ by simp only [kacMoodyForm, LinearMap.smul_apply, neg_smul, LinearMap.neg_apply,
      LieModule.traceForm_lieInvariant k g g x y z, smul_eq_mul, mul_neg, neg_neg])
    ⟨fun x y ↦ by simp only [kacMoodyForm, LinearMap.smul_apply, neg_smul, LinearMap.neg_apply,
      LieModule.traceForm_comm k g g x y, smul_eq_mul]⟩

end LieAlgebra

namespace LinearMap.BilinForm

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- The Kac–Kazhdan set `H_{β,m} = {λ | 2(λ + ρ, β) = m(β, β)}` of a form and a Weyl vector `ρ`:
a hyperplane for real `β`; for imaginary `β` (`(β, β) = 0`), the weights `λ` with
`(λ + ρ, β) = 0`, the critical level for the affine algebra, whatever `m`.
See more: Frenkel, Langlands correspondence for loop groups, §6.4, unnumbered, p. 194.
Catalogue: rt-def-hyperplane-h-m. -/
def kacKazhdanSet (F : LinearMap.BilinForm k V) (ρ β : V) (m : ℕ) : Set V :=
  {wt | 2 * F (wt + ρ) β = m * F β β}

end LinearMap.BilinForm

namespace RootPairing

variable {ι k M N : Type*} [Fintype ι] [Field k] [CharZero k] [AddCommGroup M] [Module k M]
  [AddCommGroup N] [Module k N] (P : RootPairing ι k M N)

/-- The critical level `-½ κ_Kil` restricted to `𝔱 = N`, `-½ Σ_α α ⊗ α`. For `ǧ`
(`P.flip`) it is `-½ P.RootForm` on `ť = M`.
See more: Raskin, W-algebras and Whittaker categories, §7.6, unnumbered.
Catalogue: rt-def-feigin-frenkel-dual-level. -/
noncomputable def criticalCoweightForm : LinearMap.BilinForm k N :=
  -(2 : k)⁻¹ • P.CorootForm

/-- The isomorphism `e : 𝔱 ≅ 𝔱* = ť` of a nondegenerate `κ` on `𝔱`, `⟨e n, n'⟩ = κ(n, n')`.
See more: Raskin, W-algebras and Whittaker categories, §7.6, unnumbered.
Catalogue: rt-def-feigin-frenkel-dual-level. -/
noncomputable def levelEquiv [FiniteDimensional k N] (κ : LinearMap.BilinForm k N)
    (hκ : κ.Nondegenerate) : N ≃ₗ[k] M :=
  (κ.toDual hκ).trans P.toLinearMap.toPerfPair.symm

/-- The Feigin–Frenkel dual level `κ̌ = 1/(κ - κ_crit) + κ_crit` of `ǧ`: the form on `ť = 𝔱*`
inverse to `κ - κ_crit` under `𝔱 ≅ ť`, plus the critical level of `ǧ`.
See more: Raskin, W-algebras and Whittaker categories, §7.6, unnumbered.
Catalogue: rt-def-feigin-frenkel-dual-level. -/
noncomputable def feiginFrenkelDualLevel [FiniteDimensional k N] (κ : LinearMap.BilinForm k N)
    (hκ : (κ - P.criticalCoweightForm).Nondegenerate) : LinearMap.BilinForm k M :=
  (κ - P.criticalCoweightForm).compl₁₂ (P.levelEquiv _ hκ).symm.toLinearMap
    (P.levelEquiv _ hκ).symm.toLinearMap + P.flip.criticalCoweightForm

/-- The real roots `α + nδ` (`α` a root, `n ∈ ℤ`) of the extended affine algebra in `𝔥̂*`.
See more: Frenkel, Langlands correspondence for loop groups, §6.3, unnumbered, p. 190.
Catalogue: rt-def-real-imaginary-roots-affine-kac-moody-algebra. -/
def affineRealRoots : Set (M × k × k) := {β | ∃ (i : ι) (n : ℤ), β = (P.root i, 0, (n : k))}

variable (k M) in
/-- The imaginary roots `nδ`, `n ∈ ℤ ∖ {0}`, of the extended affine algebra.
See more: Frenkel, Langlands correspondence for loop groups, §6.3, unnumbered, p. 190.
Catalogue: rt-def-real-imaginary-roots-affine-kac-moody-algebra. -/
def affineImaginaryRoots : Set (M × k × k) := {β | ∃ n : ℤ, n ≠ 0 ∧ β = (0, 0, (n : k))}

/-- The positive affine roots `Δ̂₊`: `α + nδ` with `α ∈ Δ₊, n ≥ 0` or `α` any root and `n > 0`,
and `nδ` with `n > 0`; `Δ₊` is the additive span of the simple roots of `b` met by the roots.
See more: Frenkel, Langlands correspondence for loop groups, §6.3, unnumbered, p. 190.
Catalogue: rt-def-real-imaginary-roots-affine-kac-moody-algebra. -/
def affinePositiveRoots (b : P.Base) : Set (M × k × k) :=
  {β | ∃ (i : ι) (n : ℕ), (0 < n ∨ P.root i ∈ AddSubmonoid.closure (P.root '' b.support)) ∧
    β = (P.root i, 0, (n : k))} ∪ {β | ∃ n : ℕ, 0 < n ∧ β = (0, 0, (n : k))}

open scoped Classical in
/-- The root multiplicity of `β ∈ 𝔥̂*`: `1` if real, `ℓ = dim 𝔥` if imaginary, `0` for non-roots.
See more: Frenkel, Langlands correspondence for loop groups, §6.3, unnumbered, p. 190.
Catalogue: rt-def-real-imaginary-roots-affine-kac-moody-algebra. -/
noncomputable def affineRootMultiplicity (β : M × k × k) : ℕ :=
  if β ∈ P.affineRealRoots then 1 else if β ∈ affineImaginaryRoots k M then finrank k M else 0

/-- The dominance order on `𝔥̂*`: `μ̂ ≥ λ̂` when `μ̂ - λ̂` is a finite sum of positive roots.
See more: Frenkel, Langlands correspondence for loop groups, §6.3, unnumbered, p. 190.
Catalogue: rt-def-real-imaginary-roots-affine-kac-moody-algebra. -/
def AffineDominates (b : P.Base) (μ wt : M × k × k) : Prop :=
  μ - wt ∈ AddSubmonoid.closure (P.affinePositiveRoots b)

variable (k) in
/-- The form on `𝔥̂* = 𝔥* ⊕ kΛ₀ ⊕ kδ` extending `B`, `(Λ₀, δ) = 1`, `Λ₀, δ` isotropic.
See more: Frenkel, Langlands correspondence for loop groups, §6.4, unnumbered, p. 194.
Catalogue: rt-def-hyperplane-h-m. -/
def affineForm (B : LinearMap.BilinForm k M) : LinearMap.BilinForm k (M × k × k) :=
  LinearMap.mk₂ k (fun x y ↦ B x.1 y.1 + x.2.1 * y.2.2 + y.2.1 * x.2.2)
    (fun x x' y ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; ring)
    (fun c x y ↦ by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply,
      smul_eq_mul]; ring)
    (fun x y y' ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add]; ring)
    (fun c x y ↦ by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul]; ring)

end RootPairing

namespace ComplementaryLemmas

open LieAlgebra FormalAffineKacMoody KacMoodyModules
open scoped IsMulCommutative

variable (k : Type u) [Field k] [CharZero k] (g : Type v) [LieRing g] [LieAlgebra k g]
  (κ : LinearMap.BilinForm k g) (hκ : κ.lieInvariant g) (hκs : κ.IsSymm)

/-- The part `Z(ĝ)_0` of degree zero of the centre, for the degrees given by `L₀ = -t∂_t`.
See more: Frenkel, Langlands correspondence for loop groups, §9.4.1, unnumbered (formula (9.4-1)).
Catalogue: rt-def-degree-zero-reduced-center-z-0-map-weyl-invariant-functions-. -/
def degreeZeroPart : Subalgebra k (CompletedCenter k g κ hκ hκs) where
  carrier := {z | HasDegree 0 z}
  mul_mem' hz hw := hz.mul hw
  add_mem' hz hw := hz.add hw
  algebraMap_mem' := hasDegree_algebraMap

/-- The neighbourhoods of `0` in the complete algebra `Z(ĝ)`: the elements that kill, in
every smooth module, the vectors that `t^N 𝔤[[t]]` kills.
See more: Frenkel, Langlands correspondence for loop groups, §9.4.1, unnumbered (formula (9.4-1)).
Catalogue: rt-def-degree-zero-reduced-center-z-0-map-weyl-invariant-functions-. -/
def centerNhd (N : ℕ) : Ideal (CompletedCenter k g κ hκ hκs) where
  carrier := {z | ∀ (M : SmoothModule k g κ hκ hκs) (m : M.obj),
    (∀ u ∈ FormalLoopAlgebra.congruence k g N, loop k g κ hκ hκs u • m = 0) → (z.app M).hom m = 0}
  add_mem' hz hw M m hm := (congrArg₂ (· + ·) (hz M m hm) (hw M m hm)).trans (add_zero 0)
  zero_mem' _ _ _ := rfl
  smul_mem' w _ hz M m hm := (congrArg (w.app M).hom (hz M m hm)).trans (map_zero _)

/-- The ideal `Z(ĝ)·Z(ĝ)_{<0}` that the elements of negative degree generate. As `Z(ĝ)` is a
complete algebra, it is the closed ideal.
See more: Frenkel, Langlands correspondence for loop groups, §9.4.1, unnumbered (formula (9.4-1)).
Catalogue: rt-def-degree-zero-reduced-center-z-0-map-weyl-invariant-functions-. -/
noncomputable def negativeIdeal : Ideal (CompletedCenter k g κ hκ hκs) :=
  ⨅ N : ℕ, Ideal.span {z | ∃ n < 0, HasDegree n z} ⊔ centerNhd k g κ hκ hκs N

/-- The elements of `Z(ĝ)·Z(ĝ)_{<0}` kill the vectors that `t 𝔤[[t]]` kills. -/
theorem negativeIdeal_le_centerNhd : negativeIdeal k g κ hκ hκs ≤ centerNhd k g κ hκ hκs 1 :=
  (iInf_le _ 1).trans (sup_le (Ideal.span_le.2 fun _ ⟨_, hn, hz⟩ M _ hm ↦ hz.app_eq_zero hn M hm)
    le_rfl)

/-- The algebra map `Z(ĝ)_0 → Z(𝔤)` through which the elements of degree zero act on the
vectors of smooth modules that `t 𝔤[[t]]` kills. There is exactly one.
See more: Frenkel, Langlands correspondence for loop groups, §9.4.1, unnumbered (formula (9.4-1)).
Catalogue: rt-def-degree-zero-reduced-center-z-0-map-weyl-invariant-functions-. -/
noncomputable def degreeZeroMap :
    degreeZeroPart k g κ hκ hκs →ₐ[k] Subalgebra.center k (UniversalEnvelopingAlgebra k g) :=
  (exists_center_algHom (S := degreeZeroPart k g κ hκ hκs) fun _ h ↦ h).choose

/-- The elements of degree zero act through `degreeZeroMap`. -/
theorem app_eq_degreeZeroMap_smul (z : degreeZeroPart k g κ hκ hκs) (M : SmoothModule k g κ hκ hκs)
    (m : M.obj) (hm : ∀ u ∈ FormalLoopAlgebra.congruence k g 1, loop k g κ hκ hκs u • m = 0) :
    (z.1.app M).hom m = constantLoops κ hκ hκs (degreeZeroMap k g κ hκ hκs z) • m :=
  (exists_center_algHom (S := degreeZeroPart k g κ hκ hκs) fun _ h ↦ h).choose_spec.1 z M m hm

/-- The elements of `Z(ĝ)·Z(ĝ)_{<0}` of degree zero go to zero. -/
theorem degreeZeroMap_eq_zero (z : degreeZeroPart k g κ hκ hκs)
    (hz : z.1 ∈ negativeIdeal k g κ hκ hκs) : degreeZeroMap k g κ hκ hκs z = 0 :=
  (exists_center_smul z.2).unique (app_eq_degreeZeroMap_smul k g κ hκ hκs z) fun M m hm ↦
    (negativeIdeal_le_centerNhd k g κ hκ hκs hz M m hm).trans
      ((congrArg (· • m) (map_zero (constantLoops κ hκ hκs))).trans (zero_smul _ m)).symm

end ComplementaryLemmas

namespace LieAlgebra.IsKilling

open ComplementaryLemmas LieModule
open scoped IsMulCommutative

variable (K : Type u) [Field K] [CharZero K] (L : Type v) [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L]

/-- The algebra `Z₀ = Z(ĝ)_0 / (Z(ĝ)·Z(ĝ)_{<0})_0`, where `Z(ĝ)` is the centre of critical level
with the degrees given by `L₀ = -t∂_t`.
See more: Frenkel, Langlands correspondence for loop groups, §9.4.1, unnumbered (formula (9.4-1)).
Catalogue: rt-def-degree-zero-reduced-center-z-0-map-weyl-invariant-functions-. -/
def DegreeZeroCenter : Type _ :=
  (degreeZeroPart K L (kacMoodyForm K L) _ _ : Subalgebra K (criticalCompletedCenter K L)) ⧸
    (negativeIdeal K L (kacMoodyForm K L) _ _).comap (degreeZeroPart K L (kacMoodyForm K L) _ _).val

noncomputable instance : CommRing (DegreeZeroCenter K L) := Ideal.Quotient.commRing _

noncomputable instance : Algebra K (DegreeZeroCenter K L) := Ideal.instAlgebraQuotient _ _

variable {K L}

/-- The map `Z₀ → Z(𝔤)` through which `Z₀` acts on the part of degree zero of the Wakimoto modules
`W_{μ/t}`, the contragredient Verma modules `M_μ^*`. It is given by the action on all vectors of
smooth modules that `t 𝔤[[t]]` kills (`ComplementaryLemmas.degreeZeroMap`), which include that part.
See more: Frenkel, Langlands correspondence for loop groups, §9.4.1, unnumbered (formula (9.4-1)).
Catalogue: rt-def-degree-zero-reduced-center-z-0-map-weyl-invariant-functions-. -/
noncomputable def DegreeZeroCenter.toCenter :
    DegreeZeroCenter K L →ₐ[K] Subalgebra.center K (UniversalEnvelopingAlgebra K L) :=
  Ideal.Quotient.liftₐ _ (degreeZeroMap K L (kacMoodyForm K L) _ _)
    (degreeZeroMap_eq_zero K L (kacMoodyForm K L) _ _)

variable [IsKilling K L] (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  (b : (rootSystem H).Base)

/-- The map `Z₀ → (Fun 𝔥*)^W` of (9.4-1), through the Harish-Chandra homomorphism. The value at `λ`
is the scalar by which `z` acts on the contragredient Verma module of highest weight `λ - ρ`, the
infinitesimal character of `λ`, which depends only on the `W`-orbit of `λ`.
See more: Frenkel, Langlands correspondence for loop groups, §9.4.1, unnumbered (formula (9.4-1)).
Catalogue: rt-def-degree-zero-reduced-center-z-0-map-weyl-invariant-functions-. -/
noncomputable def DegreeZeroCenter.toFunctions (z : DegreeZeroCenter K L) (l : Dual K H) : K :=
  infinitesimalCharacter H b l (toCenter z)

end LieAlgebra.IsKilling
