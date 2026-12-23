import Canon.RepresentationTheory.Smooth.Contragredient
import Canon.Topology.Sheaves.LSpace
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Defs

open MeasureTheory Pointwise

variable {G : Type*} [Group G]

/-- `H_ω(G, K)`: functions `f : G → ℂ` with `L_z f = ω(z) f` (i.e. `f(z⁻¹g) = ω(z) f(g)`) for
`z ∈ Z`, bi-invariant under `K`, with compact support modulo the centre `Z`.
See more: casselman-admissible-representations, §2.2, unnumbered, p. 23.
Catalogue: nt-def-hecke-algebra-with-central-character. -/
def heckeAlgebraCentral [TopologicalSpace G] (ω : Subgroup.center G →* ℂˣ) (K : Subgroup G) :
    Submodule ℂ (G → ℂ) where
  carrier := {f | (∀ (z : Subgroup.center G) (g : G), f ((z : G)⁻¹ * g) = (ω z : ℂ) * f g) ∧
    (∀ k₁ ∈ K, ∀ k₂ ∈ K, ∀ g, f (k₁ * g * k₂) = f g) ∧
    ∃ C : Set G, IsCompact C ∧ Function.support f ⊆ (Subgroup.center G : Set G) * C}
  zero_mem' := ⟨fun _ _ => by simp only [Pi.zero_apply, mul_zero], fun _ _ _ _ _ => rfl, ∅,
    isCompact_empty, by simp only [Function.support_zero, Set.empty_subset]⟩
  add_mem' := fun ⟨hf, hfK, C, hC, hfC⟩ ⟨hf', hfK', C', hC', hfC'⟩ => ⟨fun z g => by
    simp only [Pi.add_apply, hf, hf', mul_add], fun k₁ h₁ k₂ h₂ g => by
    simp only [Pi.add_apply, hfK k₁ h₁ k₂ h₂, hfK' k₁ h₁ k₂ h₂], C ∪ C', hC.union hC',
    Set.mul_union (s := (Subgroup.center G : Set G)) ▸ (Function.support_add _ _).trans
      (Set.union_subset_union hfC hfC')⟩
  smul_mem' c f := fun ⟨hf, hfK, C, hC, hfC⟩ => ⟨fun z g => by
    simp only [Pi.smul_apply, smul_eq_mul, hf]; ring, fun k₁ h₁ k₂ h₂ g => by
    simp only [Pi.smul_apply, hfK k₁ h₁ k₂ h₂], C, hC,
    (Function.support_const_smul_subset c f).trans hfC⟩

/-- `H_ω(G) = ⋃_K H_ω(G, K)` over the compact open subgroups `K`, as their supremum.
See more: casselman-admissible-representations, §2.2, unnumbered, p. 23.
Catalogue: nt-def-hecke-algebra-with-central-character. -/
def heckeAlgebraCentralUnion [TopologicalSpace G] (ω : Subgroup.center G →* ℂˣ) :
    Submodule ℂ (G → ℂ) :=
  ⨆ K : {K : Subgroup G // IsCompact (K : Set G) ∧ IsOpen (K : Set G)}, heckeAlgebraCentral ω K.1

/-- The product of `H_ω(G, K)`: `(f₁ * f₂)(g) = ∫_{G/Z} f₁(g g₀⁻¹) f₂(g₀) dg₀` against a measure
`μ` on `G/Z`; the integrand is `Z`-invariant by the `ω`-equivariance of `f₁` and `f₂`.
See more: casselman-admissible-representations, §2.2, unnumbered, p. 23.
Catalogue: nt-def-hecke-algebra-with-central-character. -/
noncomputable def centralHeckeConvolution [TopologicalSpace G] [MeasurableSpace G]
    {ω : Subgroup.center G →* ℂˣ} {K : Subgroup G} (μ : Measure (G ⧸ Subgroup.center G))
    (f₁ f₂ : heckeAlgebraCentral ω K) (g : G) : ℂ :=
  ∫ x, Quotient.liftOn' x (fun g₀ => f₁.1 (g * g₀⁻¹) * f₂.1 g₀) (fun a b h => by
        obtain ⟨z, rfl⟩ : ∃ z : Subgroup.center G, a * z = b :=
          ⟨⟨_, QuotientGroup.leftRel_apply.mp h⟩, mul_inv_cancel_left a b⟩
        obtain ⟨⟨h₁, -⟩, ⟨h₂, -⟩⟩ := And.intro f₁.2 f₂.2
        have e₁ : g * (a * z)⁻¹ = (z : G)⁻¹ * (g * a⁻¹) := by
          rw [mul_inv_rev, ← mul_assoc, Subgroup.mem_center_iff.mp (inv_mem z.2) g, mul_assoc]
        have e₂ : a * z = ((z⁻¹ : Subgroup.center G) : G)⁻¹ * a := by
          rw [InvMemClass.coe_inv, inv_inv, Subgroup.mem_center_iff.mp z.2 a]
        rw [e₁, e₂, h₁, h₂, map_inv, Units.val_inv_eq_inv_val, mul_mul_mul_comm,
          mul_inv_cancel₀ (ω z).ne_zero, one_mul]) ∂μ

namespace Representation

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The smoothing operator `π(f) v = ∫_G f(g) π(g) v dg`, as `Σ_w μ{g : f(g) π(g) v = w} · w`.
See more: casselman-admissible-representations, §2.2, unnumbered, p. 23.
See more: clay-harmonic-analysis-trace-formula, Introduction, (0.0.1).
Catalogue: nt-def-g-rding-smoothing-operator. -/
noncomputable def smoothingOperator [MeasurableSpace G] (μ : Measure G) (ρ : Representation ℂ G V)
    (f : G → ℂ) (v : V) : V :=
  ∑ᶠ w : V, (μ.real ((fun g => f g • ρ g v) ⁻¹' {w}) : ℂ) • w

/-- `π(S) := π(ch_S)`, the operator of the characteristic function of `S ⊆ G`.
See more: casselman-admissible-representations, footnote 3, p. 23.
Catalogue: nt-not-notation-s-for-a-bi-invariant-subset-s. -/
noncomputable def heckeSetOperator [MeasurableSpace G] (μ : Measure G) (ρ : Representation ℂ G V)
    (S : Set G) (v : V) : V :=
  ρ.smoothingOperator μ (S.indicator 1) v

/-- The action of `H_ω(G)` on an `ω`-representation: `π(f) v = ∫_{G/Z} f(g) π(g) v dg`, as the
finite sum over the values `w` of `μ(image in G/Z of {g : f(g) π(g) v = w}) · w`.
See more: casselman-admissible-representations, §2.2, unnumbered, p. 23.
Catalogue: nt-def-g-rding-smoothing-operator. -/
noncomputable def centralHeckeOperator [MeasurableSpace G] (μ : Measure (G ⧸ Subgroup.center G))
    (ρ : Representation ℂ G V) (f : G → ℂ) (v : V) : V :=
  ∑ᶠ w : V, (μ.real (QuotientGroup.mk '' ((fun g => f g • ρ g v) ⁻¹' {w})) : ℂ) • w

variable {F W : Type*} [CommRing F] [AddCommGroup W] [Module F W]

/-- `V_{ω,n} = {v : (π(z) - ω(z))ⁿ v = 0 for all z ∈ Z}`.
See more: casselman-admissible-representations, §2.1, unnumbered, p. 21.
Catalogue: nt-def-generalized-central-character-eigenspace. -/
def centralGenEigenspace (ρ : Representation F G W) (ω : Subgroup.center G →* Fˣ) (n : ℕ) :
    Submodule F W :=
  ⨅ z : Subgroup.center G, Module.End.genEigenspace (ρ z) (ω z : F) n

/-- `V_{ω,∞} = ⋃_n V_{ω,n}`, as the supremum of the increasing family `V_{ω,n}`.
See more: casselman-admissible-representations, §2.1, unnumbered, p. 21.
Catalogue: nt-def-generalized-central-character-eigenspace. -/
def centralMaxGenEigenspace (ρ : Representation F G W) (ω : Subgroup.center G →* Fˣ) :
    Submodule F W :=
  ⨆ n : ℕ, ρ.centralGenEigenspace ω n

/-- `ρ` is an `ω`-representation: `V = V_ω = V_{ω,1}`, i.e. `Z` acts by the scalar character `ω`.
See more: casselman-admissible-representations, §2.1, unnumbered, p. 21.
Catalogue: nt-def-generalized-central-character-eigenspace. -/
def IsCentralCharRep (ρ : Representation F G W) (ω : Subgroup.center G →* Fˣ) : Prop :=
  ρ.centralGenEigenspace ω 1 = ⊤

/-- `ρ` is square-integrable modulo `Z`: an admissible `ω`-representation with `|ω| = 1` such that
for all `v ∈ V`, `ṽ ∈ V~` the function `|c_{v,ṽ}|` descends to `G/Z` and is in `L²(G/Z, μ)`.
See more: casselman-admissible-representations, §2.5, unnumbered, p. 28.
See more: clay-harmonic-analysis-trace-formula, p. 663, condition (iv) of the Harris-Taylor theorem.
Catalogue: nt-def-square-integrable-modulo-centre-representation. -/
def IsSquareIntegrableModCenter [TopologicalSpace G] [MeasurableSpace G] (ρ : Representation ℂ G V)
    (ω : Subgroup.center G →* ℂˣ) (μ : Measure (G ⧸ Subgroup.center G)) : Prop :=
  ρ.IsAdmissible ∧ ρ.IsCentralCharRep ω ∧ (∀ z, ‖(ω z : ℂ)‖ = 1) ∧
    ∀ (v : V) (l : ρ.smoothDual), ∃ φ : G ⧸ Subgroup.center G → ℝ,
      (∀ g : G, φ (QuotientGroup.mk g) = ‖ρ.smoothMatrixCoeff v l g‖) ∧ MemLp φ 2 μ

end Representation

namespace Subgroup

variable [TopologicalSpace G]

/-- `Ind_H^G σ`: functions `f : G → U` with `f(hg) = σ(h) f(g)` and `f(gk) = f(g)` for `k` in some
compact open subgroup `K`, as the supremum over `K` of these spaces.
See more: casselman-admissible-representations, §2.4, unnumbered, p. 26.
Catalogue: nt-def-smooth-induction. -/
def smoothInductionSpace {F U : Type*} [CommRing F] [AddCommGroup U] [Module F U] (H : Subgroup G)
    (σ : Representation F H U) : Submodule F (G → U) :=
  ⨆ K : {K : Subgroup G // IsCompact (K : Set G) ∧ IsOpen (K : Set G)},
    { carrier := {f | (∀ (h : H) (g : G), f (h * g) = σ h (f g)) ∧ ∀ g, ∀ k ∈ K.1, f (g * k) = f g}
      zero_mem' := ⟨fun _ _ => by simp only [Pi.zero_apply, map_zero], fun _ _ _ => rfl⟩
      add_mem' := fun ⟨ha, ha'⟩ ⟨hb, hb'⟩ => ⟨fun h g => by
        simp only [Pi.add_apply, ha, hb, map_add], fun g k hk => by
        simp only [Pi.add_apply, ha' g k hk, hb' g k hk]⟩
      smul_mem' := fun c f ⟨hf, hf'⟩ => ⟨fun h g => by
        simp only [Pi.smul_apply, hf, map_smul], fun g k hk => by
        simp only [Pi.smul_apply, hf' g k hk]⟩ }

variable [IsTopologicalGroup G]

/-- The right regular representation `(R_g f)(x) = f(xg)` of `G` on `Ind_H^G σ`.
See more: casselman-admissible-representations, §2.4, unnumbered, p. 26.
Catalogue: nt-def-smooth-induction. -/
def smoothInducedRep {F U : Type*} [CommRing F] [AddCommGroup U] [Module F U] (H : Subgroup G)
    (σ : Representation F H U) : Representation F G (H.smoothInductionSpace σ) where
  toFun g := (LinearMap.funLeft F U (· * g)).restrict fun _ hf => by
    refine Submodule.iSup_induction _ (motive := fun f => LinearMap.funLeft F U (· * g) f ∈
      H.smoothInductionSpace σ) hf (fun K f hf => ?_) (by rw [map_zero]; exact zero_mem _)
      fun _ _ h₁ h₂ => by rw [map_add]; exact add_mem h₁ h₂
    let L := K.1.comap (MulAut.conj g⁻¹).toMonoidHom
    have hL : (L : Set G) = (Homeomorph.mulLeft g⁻¹).trans (Homeomorph.mulRight g) ⁻¹' K.1 := by
      ext
      simp only [map_inv, MulEquiv.toMonoidHom_eq_coe, coe_comap, MonoidHom.coe_coe, MulAut.coe_inv,
        Set.mem_preimage, MulAut.conj_symm_apply, mul_assoc, SetLike.mem_coe,
        Homeomorph.trans_apply, Homeomorph.coe_mulLeft, Homeomorph.coe_mulRight, L]
    have hLo : IsOpen (L : Set G) := hL ▸ K.2.2.preimage (Homeomorph.continuous _)
    refine Submodule.mem_iSup_of_mem ⟨K.1 ⊓ L, ?_, ?_⟩ (And.intro (fun h x => ?_) fun x k hk => ?_)
    · rw [Subgroup.coe_inf]; exact K.2.1.inter_right (L.isClosed_of_isOpen hLo)
    · rw [Subgroup.coe_inf]; exact K.2.2.inter hLo
    · simp only [LinearMap.funLeft_apply, mul_assoc]; exact hf.1 h (x * g)
    · have hk' : g⁻¹ * k * g ∈ K.1 := by
        simpa only [map_inv, MulEquiv.toMonoidHom_eq_coe, comap_toSubmonoid, Submonoid.coe_comap,
          MonoidHom.coe_coe, MulAut.coe_inv, coe_toSubmonoid, Set.mem_preimage,
          MulAut.conj_symm_apply, SetLike.mem_coe, L] using hk.2
      simp only [LinearMap.funLeft_apply]
      rw [← hf.2 (x * g) _ hk']; congr 1; group
  map_one' := by
    ext
    simp only [mul_one, LinearMap.coe_restrict_apply, LinearMap.funLeft_apply, Module.End.one_apply]
  map_mul' a b := by ext f x; exact congrArg f.1 (mul_assoc x a b).symm

/-- The right regular representation `(R_g f)(x) = f(xg)` of `G` on `c-Ind_P^G σ`, the space
`P.inducedSpace σ` of `Canon.Topology.Sheaves.LSpace`.
See more: casselman-admissible-representations, §2.4, unnumbered, p. 26.
Catalogue: nt-def-compact-induction. -/
def compactInducedRep (P : Subgroup G) {L : Type*} [AddCommGroup L] [Module ℂ L]
    (σ : Representation ℂ P L) : Representation ℂ G (P.inducedSpace σ) where
  toFun g := (LinearMap.funLeft ℂ L (· * g)).restrict fun f hf => by
    obtain ⟨hf, ⟨K, hK, hfK⟩, C, hC, hfC⟩ := hf
    let K' := K.comap (MulAut.conj g⁻¹).toMonoidHom
    have hK' : (K' : Set G) = (Homeomorph.mulLeft g⁻¹).trans (Homeomorph.mulRight g) ⁻¹' K := by
      ext
      simp only [map_inv, MulEquiv.toMonoidHom_eq_coe, coe_comap, MonoidHom.coe_coe, MulAut.coe_inv,
        Set.mem_preimage, MulAut.conj_symm_apply, mul_assoc, SetLike.mem_coe,
        Homeomorph.trans_apply, Homeomorph.coe_mulLeft, Homeomorph.coe_mulRight, K']
    refine ⟨fun p x => ?_, ⟨K', hK' ▸ hK.preimage (Homeomorph.continuous _), fun x k hk => ?_⟩,
      C * {g⁻¹}, hC.mul isCompact_singleton, fun x hx => ?_⟩
    · simp only [LinearMap.funLeft_apply, mul_assoc]; exact hf p (x * g)
    · have hk' : g⁻¹ * k * g ∈ K := by
        simpa only [map_inv, MulEquiv.toMonoidHom_eq_coe, mem_comap, MonoidHom.coe_coe,
          MulAut.inv_apply, MulAut.conj_symm_apply, K'] using hk
      simp only [LinearMap.funLeft_apply]
      rw [← hfK (x * g) _ hk']; congr 1; group
    · obtain ⟨p, hp, c, hc, e⟩ := hfC hx
      exact ⟨p, hp, c * g⁻¹, ⟨c, hc, g⁻¹, rfl, rfl⟩, (mul_assoc p c g⁻¹).symm.trans
        (by rw [show p * c = x * g from e, mul_inv_cancel_right])⟩
  map_one' := by
    ext
    simp only [mul_one, LinearMap.coe_restrict_apply, LinearMap.funLeft_apply, Module.End.one_apply]
  map_mul' a b := by ext f x; exact congrArg f.1 (mul_assoc x a b).symm

end Subgroup
