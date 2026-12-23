import Canon.RepresentationTheory.Smooth.ParabolicLevi.BernsteinZelevinsky
import Mathlib.LinearAlgebra.PiTensorProduct.Basic

universe u

noncomputable section

open Matrix MeasureTheory.Measure

namespace Matrix.GeneralLinearGroup

variable (F : Type*) [Field F]

/-- The mirabolic subgroup `P` of `GL ι F`: the `g` whose row `i₀` is `(0, …, 0, 1)`; for
`G_n = GL(n, F)`, `i₀ = Fin.last`, the matrices with last row `(0, …, 0, 1)`.
See more: bernstein-zelevinsky-induced, 3.1.
See more: fgkv-geometric-whittaker, formula (2.1), §2.1.
Catalogue: nt-def-mirabolic-subgroup. -/
def mirabolic {ι : Type*} [Fintype ι] [DecidableEq ι] (i₀ : ι) : Subgroup (GL ι F) where
  carrier := {g | (g : Matrix ι ι F) i₀ = Pi.single i₀ 1}
  mul_mem' {g h} hg hh := by
    simp only [Set.mem_ofPred_eq] at hg hh ⊢
    funext j
    simp only [Units.val_mul, mul_apply, hg, Pi.single_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hh]
  one_mem' := funext fun j => one_eq_pi_single
  inv_mem' {g} hg := by
    simp only [Set.mem_ofPred_eq] at hg ⊢
    funext j
    have h1 := congrFun (congrFun (Units.mul_inv g) i₀) j
    rw [mul_apply] at h1
    simpa only [coe_units_inv, Pi.single_apply, hg, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, one_eq_pi_single] using h1

/-- Membership in the mirabolic subgroup: row `i₀` of `g` is `e_{i₀} = (0, …, 0, 1)`.
See more: bernstein-zelevinsky-induced, 3.1.
Catalogue: nt-def-mirabolic-subgroup. -/
@[simp]
theorem mem_mirabolic {ι : Type*} [Fintype ι] [DecidableEq ι] {i₀ : ι} {g : GL ι F} :
    g ∈ mirabolic F i₀ ↔ (g : Matrix ι ι F) i₀ = Pi.single i₀ 1 :=
  Iff.rfl

/-- The standard embedding `G_p → P_{p+1}`, `g ↦ diag(g, 1)` (upper-left block, fixing `e_{p+1}`).
See more: bernstein-zelevinsky-induced, 3.1.
See more: fgkv-geometric-whittaker, formula (2.1), §2.1.
Catalogue: nt-def-mirabolic-subgroup. -/
def mirabolicEmbedding (p : ℕ) : GL (Fin p) F →* mirabolic F (Fin.last p) :=
  (Units.map
    { toFun := fun A => (fromBlocks A 0 0 (1 : Matrix (Fin 1) (Fin 1) F)).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm
      map_one' := by simp only [fromBlocks_one, submatrix_one_equiv]
      map_mul' := fun A B => by
        rw [submatrix_mul_equiv, fromBlocks_multiply]
        simp only [Matrix.mul_zero, add_zero, Matrix.mul_one, Matrix.zero_mul, mul_one,
          zero_add] }).codRestrict
    _ fun g => (mem_mirabolic F).2 <| funext fun j => by
      cases j using Fin.lastCases <;>
        simp only [Units.coe_map, MonoidHom.coe_mk, OneHom.coe_mk, submatrix_apply,
          finSumFinEquiv_symm_last, Fin.isValue, finSumFinEquiv_symm_apply_castSucc,
          fromBlocks_apply₂₂, fromBlocks_apply₂₁, one_apply_eq, zero_apply, Pi.single_eq_same,
          ne_eq, Fin.castSucc_ne_last, not_false_eq_true, Pi.single_eq_of_ne]

/-- The Levi projection `π : P_{p+1} → G_p`, `g ↦` its upper-left `p × p` block; `π ∘ ι = id`.
See more: bernstein-zelevinsky-induced, 3.1.
Catalogue: nt-def-unipotent-radical-of-the-mirabolic-subgroup. -/
def mirabolicProjection (p : ℕ) : mirabolic F (Fin.last p) →* GL (Fin p) F :=
  MonoidHom.toHomUnits
    { toFun := fun g => (g.1 : Matrix (Fin (p + 1)) (Fin (p + 1)) F).submatrix Fin.castSucc
        Fin.castSucc
      map_one' := submatrix_one _ (Fin.castSucc_injective p)
      map_mul' := fun g h => by
        ext i j
        have hh := (mem_mirabolic F).1 h.2
        simp only [Subgroup.coe_mul, Units.val_mul, submatrix_apply, mul_apply,
          Fin.sum_univ_castSucc, hh, ne_eq, Fin.castSucc_ne_last, not_false_eq_true,
          Pi.single_eq_of_ne, mul_zero, add_zero] }

/-- The unipotent radical `V_{p+1} = {g ∈ P_{p+1} | g_{ij} = δ_{ij} for j ≤ p} = ker π`, normal in
`P_{p+1}` with `P_{p+1} = G_p ⋉ V_{p+1}`.
See more: bernstein-zelevinsky-induced, 3.1.
Catalogue: nt-def-unipotent-radical-of-the-mirabolic-subgroup. -/
abbrev mirabolicUnipotent (p : ℕ) : Subgroup (mirabolic F (Fin.last p)) :=
  (mirabolicProjection F p).ker

/-- `H = π⁻¹(P_{p+1}) = P_{p+1} V_{p+2} ⊂ P_{p+2}`, the domain of the extended character `θ`.
See more: bernstein-zelevinsky-induced, 3.1.
See more: bernstein-zelevinsky-induced, 3.2.
Catalogue: nt-def-character-of-v-n-attached-to-an-additive-character-of-f. -/
abbrev mirabolicThetaDomain (p : ℕ) : Subgroup (mirabolic F (Fin.last (p + 1))) :=
  (mirabolic F (Fin.last p)).comap (mirabolicProjection F (p + 1))

/-- `θ` extended to `H = P_{p+1}V_{p+2}`: `h ↦ ψ(h_{p+1,p+2})`, trivial on `P_{p+1}`.
See more: bernstein-zelevinsky-induced, 3.1.
Catalogue: nt-def-character-of-v-n-attached-to-an-additive-character-of-f. -/
def mirabolicThetaExt (ψ : AddChar F ℂ) (p : ℕ) : mirabolicThetaDomain F p →* ℂˣ :=
  ψ.toMonoidHom.toHomUnits.comp
    { toFun := fun h => Multiplicative.ofAdd
        ((h.1.1 : Matrix (Fin (p + 1 + 1)) (Fin (p + 1 + 1)) F) (Fin.last p).castSucc
          (Fin.last (p + 1)))
      map_one' := by
        simp only [OneMemClass.coe_one, Units.val_one, ne_eq, Fin.castSucc_ne_last,
          not_false_eq_true, one_apply_ne, ofAdd_zero]
      map_mul' := fun g h => by
        have hg : ∀ k, (g.1.1 : Matrix (Fin (p + 1 + 1)) (Fin (p + 1 + 1)) F)
            (Fin.last p).castSucc k.castSucc =
              (Pi.single (Fin.last p) (1 : F) : Fin (p + 1) → F) k :=
          fun k => congrFun ((mem_mirabolic F).1 g.2) k
        have hh := (mem_mirabolic F).1 h.1.2
        rw [← ofAdd_add]
        congr 1
        simp only [Subgroup.coe_mul, Units.val_mul, mul_apply, Fin.sum_univ_castSucc, hg,
          Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte, hh, mul_one, add_comm] }

/-- The character `θ((v_{ij})) = ψ(v_{n-1,n})` of `V_n`, `n = p + 2`, for an additive character `ψ`.
See more: bernstein-zelevinsky-induced, 3.1.
Catalogue: nt-def-character-of-v-n-attached-to-an-additive-character-of-f. -/
def mirabolicCharacter (ψ : AddChar F ℂ) (p : ℕ) : mirabolicUnipotent F (p + 1) →* ℂˣ :=
  (mirabolicThetaExt F ψ p).comp (Subgroup.inclusion fun v hv => by
    rw [Subgroup.mem_comap, MonoidHom.mem_ker.1 hv]; exact one_mem _)

/-- `P_{p+1} → H`, `m ↦ diag(m, 1)`.
See more: bernstein-zelevinsky-induced, 3.2.
Catalogue: nt-con-bernstein-zelevinsky-derivative-functors. -/
def mirabolicThetaDomainEmbedding (p : ℕ) : mirabolic F (Fin.last p) →* mirabolicThetaDomain F p :=
  ((mirabolicEmbedding F (p + 1)).comp (mirabolic F (Fin.last p)).subtype).codRestrict _
    fun m => by
      change mirabolicProjection F (p + 1) _ ∈ mirabolic F (Fin.last p)
      convert m.2 using 1
      exact ext fun i j => by
        simp only [mirabolicProjection, mirabolicEmbedding, MonoidHom.coe_comp,
          Subgroup.coe_subtype, Function.comp_apply, MonoidHom.codRestrict_apply,
          MonoidHom.coe_toHomUnits, MonoidHom.coe_mk, OneHom.coe_mk, Units.coe_map, submatrix_apply,
          finSumFinEquiv_symm_apply_castSucc, fromBlocks_apply₁₁]

/-- The block upper-triangular parabolic `P` of `G_n`, `n = Σ n_i`, of the partition `(n_i)`.
See more: bernstein-zelevinsky-induced, 4.1.
Catalogue: nt-con-parabolic-induction-bernstein-zelevinsky-product. -/
def blockUpperParabolic {r : ℕ} (n : Fin r → ℕ) : Subgroup (GL (Fin (∑ i, n i)) F) where
  carrier := {g | (g : Matrix (Fin (∑ i, n i)) (Fin (∑ i, n i)) F).BlockTriangular
    fun k => (finSigmaFinEquiv.symm k).1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Units.val_mul] at ha hb ⊢
    exact ha.mul hb
  one_mem' := blockTriangular_one
  inv_mem' {g} hg := by
    have := g.invertible
    simp only [Set.mem_ofPred_eq, coe_units_inv] at hg ⊢
    exact blockTriangular_inv_of_blockTriangular hg

/-- The Levi projection `P → M = G_{n_1} × ⋯ × G_{n_r}` onto the diagonal blocks.
See more: bernstein-zelevinsky-induced, 4.1.
Catalogue: nt-con-parabolic-induction-bernstein-zelevinsky-product. -/
def blockLeviProjection {r : ℕ} (n : Fin r → ℕ) :
    blockUpperParabolic F n →* ∀ i, GL (Fin (n i)) F :=
  MonoidHom.pi fun i => MonoidHom.toHomUnits
    { toFun := fun g => (g.1 : Matrix (Fin (∑ i, n i)) (Fin (∑ i, n i)) F).submatrix
        (fun a => finSigmaFinEquiv (n := n) ⟨i, a⟩) (fun a => finSigmaFinEquiv (n := n) ⟨i, a⟩)
      map_one' := submatrix_one _ (finSigmaFinEquiv.injective.comp sigma_mk_injective)
      map_mul' := fun g h => by
        ext a c
        have hg : BlockTriangular (g.1 : Matrix (Fin (∑ i, n i)) (Fin (∑ i, n i)) F)
          fun k => (finSigmaFinEquiv.symm k).1 := g.2
        have hh : BlockTriangular (h.1 : Matrix (Fin (∑ i, n i)) (Fin (∑ i, n i)) F)
          fun k => (finSigmaFinEquiv.symm k).1 := h.2
        simp only [Subgroup.coe_mul, Units.val_mul, submatrix_apply, mul_apply]
        rw [show ∀ f : Fin (∑ i, n i) → F, ∑ x, f x = ∑ y : (j : Fin r) × Fin (n j),
          f (finSigmaFinEquiv y) from fun f => (finSigmaFinEquiv.sum_comp f).symm,
          Fintype.sum_sigma]
        rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
        intro l _ hl
        refine Finset.sum_eq_zero fun c' _ => ?_
        rcases hl.lt_or_gt with hl | hl
        · rw [hg (i := finSigmaFinEquiv ⟨i, a⟩) (j := finSigmaFinEquiv ⟨l, c'⟩)
            (by simpa only [Equiv.symm_apply_apply] using hl), zero_mul]
        · rw [hh (i := finSigmaFinEquiv ⟨l, c'⟩) (j := finSigmaFinEquiv ⟨i, c⟩)
            (by simpa only [Equiv.symm_apply_apply] using hl), mul_zero] }

end Matrix.GeneralLinearGroup

namespace Representation

open Matrix.GeneralLinearGroup

variable {F : Type*} [Field F] [TopologicalSpace F] [IsTopologicalRing F]
  {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- `Ψ⁻ = r_{V,1} : Alg P_{p+1} → Alg G_p`, `τ ↦ mod^{-1/2} τ_V` on `V/V(V_{p+1})`.
See more: bernstein-zelevinsky-induced, 3.2.
Catalogue: nt-con-bernstein-zelevinsky-derivative-functors. -/
def mirabolicPsiMinus (p : ℕ) [LocallyCompactSpace (mirabolic F (Fin.last p))]
    (τ : Representation ℂ (mirabolic F (Fin.last p)) V) :=
  normalizedJacquet (mirabolicUnipotent F p) (mirabolicEmbedding F p) τ

/-- `Φ⁻ = r_{V,θ} : Alg P_{p+2} → Alg P_{p+1}`: `mod^{-1/2} τ` on `V/V(V_{p+2}, θ)`,
`V(V,θ) = span{τ(v)x - θ(v)x}` (as `V(V)` of `τ ⊗ θ⁻¹` on `H`, then twisted back by `θ`).
See more: bernstein-zelevinsky-induced, 3.2.
Catalogue: nt-con-bernstein-zelevinsky-derivative-functors. -/
def mirabolicPhiMinus (ψ : AddChar F ℂ) (p : ℕ)
    [LocallyCompactSpace (mirabolic F (Fin.last (p + 1)))]
    (τ : Representation ℂ (mirabolic F (Fin.last (p + 1))) V) :=
  ((jacquetRep (twist (τ.comp (mirabolicThetaDomain F p).subtype) (mirabolicThetaExt F ψ p)⁻¹)
    ((mirabolicUnipotent F (p + 1)).subgroupOf (mirabolicThetaDomain F p))).twist
    (mirabolicThetaExt F ψ p *
      ((sqrtModularCharacter _).comp (mirabolicThetaDomain F p).subtype)⁻¹)).comp
    (mirabolicThetaDomainEmbedding F p)

/-- `Ψ⁺ = i_{V,1} : Alg G_p → Alg P_{p+1}`, `ρ ↦ mod^{1/2} (ρ ∘ π)`.
See more: bernstein-zelevinsky-induced, 3.2.
Catalogue: nt-con-bernstein-zelevinsky-derivative-functors. -/
def mirabolicPsiPlus (p : ℕ) [LocallyCompactSpace (mirabolic F (Fin.last p))]
    (ρ : Representation ℂ (GL (Fin p) F) V) : Representation ℂ (mirabolic F (Fin.last p)) V :=
  twist (ρ.comp (mirabolicProjection F p)) (sqrtModularCharacter _)

/-- `Φ⁺ = i_{V,θ} : Alg P_{p+1} → Alg P_{p+2}`, `c-Ind_{P_{p+1}V}^{P_{p+2}}(mod^{1/2} ρ θ)`.
See more: bernstein-zelevinsky-induced, 3.2.
Catalogue: nt-con-bernstein-zelevinsky-derivative-functors. -/
def mirabolicPhiPlus (ψ : AddChar F ℂ) (p : ℕ)
    [LocallyCompactSpace (mirabolic F (Fin.last (p + 1)))]
    (ρ : Representation ℂ (mirabolic F (Fin.last p)) V) :=
  (mirabolicThetaDomain F p).compactInducedRep
    (twist (ρ.comp (((mirabolicProjection F (p + 1)).comp
      (mirabolicThetaDomain F p).subtype).codRestrict _ fun h => h.2))
      (mirabolicThetaExt F ψ p * (sqrtModularCharacter _).comp (mirabolicThetaDomain F p).subtype))

variable {V' : Type*} [AddCommGroup V'] [Module ℂ V']

/-- `Ψ⁻` on intertwining maps: `T : τ → τ'` induces `Ψ⁻T : Ψ⁻τ → Ψ⁻τ'`, the map `T` induces on the
`V_{p+1}`-coinvariants (`T` maps `V(V_{p+1})` into `V'(V_{p+1})`).
See more: bernstein-zelevinsky-induced, 3.2.
Catalogue: nt-con-bernstein-zelevinsky-derivative-functors. -/
def mirabolicPsiMinusMap (p : ℕ) [LocallyCompactSpace (mirabolic F (Fin.last p))]
    {τ : Representation ℂ (mirabolic F (Fin.last p)) V}
    {τ' : Representation ℂ (mirabolic F (Fin.last p)) V'} (T : τ.IntertwiningMap τ') :
    IntertwiningMap (mirabolicPsiMinus p τ) (mirabolicPsiMinus p τ') where
  toLinearMap := Submodule.mapQ _ _ T.toLinearMap (iSup_le fun K => Submodule.span_le.2 <| by
    rintro _ ⟨k, hk, v, rfl⟩
    exact Submodule.mem_iSup_of_mem K (Submodule.subset_span
      ⟨k, hk, T v, by
        simp only [MonoidHom.coe_comp, Subgroup.coe_subtype, Function.comp_apply,
          IntertwiningMap.coe_toLinearMap, map_sub, T.isIntertwining]⟩))
  isIntertwining' g := Submodule.linearMap_qext _ (LinearMap.ext fun v => by
    simp only [mirabolicPsiMinus, normalizedJacquet, LinearMap.comp_apply, Submodule.mkQ_apply,
      MonoidHom.comp_apply, twist_apply, LinearMap.smul_apply, jacquetRep, map_smul]
    exact congrArg _ (congrArg Submodule.Quotient.mk (IntertwiningMap.isIntertwining _ _ T _ v)))

/-- `Φ⁻` on intertwining maps: `T : τ → τ'` induces `Φ⁻T : Φ⁻τ → Φ⁻τ'`, the map `T` induces on
`V/V(V_{p+2}, θ)` (`T` maps `V(V_{p+2}, θ)` into `V'(V_{p+2}, θ)`).
See more: bernstein-zelevinsky-induced, 3.2.
Catalogue: nt-con-bernstein-zelevinsky-derivative-functors. -/
def mirabolicPhiMinusMap (ψ : AddChar F ℂ) (p : ℕ)
    [LocallyCompactSpace (mirabolic F (Fin.last (p + 1)))]
    {τ : Representation ℂ (mirabolic F (Fin.last (p + 1))) V}
    {τ' : Representation ℂ (mirabolic F (Fin.last (p + 1))) V'} (T : τ.IntertwiningMap τ') :
    IntertwiningMap (mirabolicPhiMinus ψ p τ) (mirabolicPhiMinus ψ p τ') where
  toLinearMap := Submodule.mapQ _ _ T.toLinearMap (iSup_le fun K => Submodule.span_le.2 <| by
    rintro _ ⟨k, hk, v, rfl⟩
    exact Submodule.mem_iSup_of_mem K (Submodule.subset_span
      ⟨k, hk, T v, by
        simp only [MonoidHom.coe_comp, Subgroup.coe_subtype, Function.comp_apply, twist_apply,
          LinearMap.smul_apply, IntertwiningMap.coe_toLinearMap, map_sub, map_smul,
          T.isIntertwining]⟩))
  isIntertwining' m := Submodule.linearMap_qext _ (LinearMap.ext fun v => by
    simp only [mirabolicPhiMinus, LinearMap.comp_apply, Submodule.mkQ_apply, MonoidHom.comp_apply,
      twist_apply, LinearMap.smul_apply, jacquetRep, map_smul]
    refine congrArg _ (congrArg Submodule.Quotient.mk ?_)
    simp only [twist_apply, LinearMap.smul_apply, map_smul]
    exact congrArg _ (IntertwiningMap.isIntertwining _ _ T _ v))

/-- `Ψ⁺` on intertwining maps: `T : ρ → ρ'` is itself an intertwining map `Ψ⁺ρ → Ψ⁺ρ'`.
See more: bernstein-zelevinsky-induced, 3.2.
Catalogue: nt-con-bernstein-zelevinsky-derivative-functors. -/
def mirabolicPsiPlusMap (p : ℕ) [LocallyCompactSpace (mirabolic F (Fin.last p))]
    {ρ : Representation ℂ (GL (Fin p) F) V} {ρ' : Representation ℂ (GL (Fin p) F) V'}
    (T : ρ.IntertwiningMap ρ') :
    IntertwiningMap (mirabolicPsiPlus p ρ) (mirabolicPsiPlus p ρ') where
  toLinearMap := T.toLinearMap
  isIntertwining' g := LinearMap.ext fun v => by
    simp only [mirabolicPsiPlus, LinearMap.comp_apply, twist_apply, LinearMap.smul_apply,
      MonoidHom.coe_comp, Function.comp_apply, map_smul, IntertwiningMap.coe_toLinearMap,
      T.isIntertwining]

/-- `Φ⁺` on intertwining maps: `T : ρ → ρ'` induces `Φ⁺T : Φ⁺ρ → Φ⁺ρ'`, `f ↦ T ∘ f`.
See more: bernstein-zelevinsky-induced, 3.2.
Catalogue: nt-con-bernstein-zelevinsky-derivative-functors. -/
def mirabolicPhiPlusMap (ψ : AddChar F ℂ) (p : ℕ)
    [LocallyCompactSpace (mirabolic F (Fin.last (p + 1)))]
    {ρ : Representation ℂ (mirabolic F (Fin.last p)) V}
    {ρ' : Representation ℂ (mirabolic F (Fin.last p)) V'} (T : ρ.IntertwiningMap ρ') :
    IntertwiningMap (mirabolicPhiPlus ψ p ρ) (mirabolicPhiPlus ψ p ρ') where
  toLinearMap := (LinearMap.compLeft T.toLinearMap _).restrict fun f hf => by
    obtain ⟨hf, ⟨K, hK, hfK⟩, C, hC, hfC⟩ := hf
    refine ⟨fun h x => ?_, ⟨K, hK, fun x k hk => ?_⟩, C, hC, ?_⟩
    · simp only [LinearMap.compLeft_apply, Function.comp_apply, hf h x, twist_apply,
        LinearMap.smul_apply, map_smul, MonoidHom.coe_comp, IntertwiningMap.coe_toLinearMap,
        T.isIntertwining]
    · simp only [LinearMap.compLeft_apply, Function.comp_apply, hfK x k hk]
    · refine subset_trans (fun x hx => ?_) hfC
      simp only [LinearMap.compLeft_apply, Function.mem_support, Function.comp_apply] at hx ⊢
      exact fun h => hx (by rw [h, map_zero])
  isIntertwining' _ := rfl

/-- The external tensor product `ρ₁ ⊗ ⋯ ⊗ ρ_r` of representations `ρ_i` of groups `G_i`, a
representation of `∏ G_i`.
See more: bernstein-zelevinsky-induced, 4.1.
Catalogue: nt-con-parabolic-induction-bernstein-zelevinsky-product. -/
def externalPiTensor {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] {W : ι → Type*}
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)] (ρ : ∀ i, Representation ℂ (G i) (W i)) :
    Representation ℂ (∀ i, G i) (PiTensorProduct ℂ W) :=
  PiTensorProduct.mapMonoidHom.comp (MonoidHom.pi fun i => (ρ i).comp (Pi.evalMonoidHom G i))

/-- The product `ρ₁ × ⋯ × ρ_r = i_M(ρ₁ ⊗ ⋯ ⊗ ρ_r) ∈ Alg G_n`, `n = Σ n_i`: normalised induction
from the block upper-triangular parabolic of the partition `(n_i)`.
See more: bernstein-zelevinsky-induced, 4.1.
Catalogue: nt-con-parabolic-induction-bernstein-zelevinsky-product. -/
def bernsteinZelevinskyProduct {r : ℕ} (n : Fin r → ℕ) {W : Fin r → Type*}
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    (ρ : ∀ i, Representation ℂ (GL (Fin (n i)) F) (W i))
    [LocallyCompactSpace (blockUpperParabolic F n)] :=
  (blockUpperParabolic F n).normalizedInduction (blockLeviProjection F n).ker
    ((externalPiTensor ρ).comp (QuotientGroup.lift _ (blockLeviProjection F n) le_rfl))

end Representation

namespace Rep

open Matrix.GeneralLinearGroup Representation

variable {F : Type*} [Field F] [TopologicalSpace F] [IsTopologicalRing F]
  [∀ p, LocallyCompactSpace (mirabolic F (Fin.last p))]

/-- `(Φ⁻)^j : Alg P_{m+j+1} → Alg P_{m+1}`, `Φ⁻` composed with itself `j` times.
See more: bernstein-zelevinsky-induced, 3.5.
Catalogue: nt-def-bernstein-zelevinsky-derivative. -/
def mirabolicPhiMinusIter (ψ : AddChar F ℂ) (m : ℕ) :
    (j : ℕ) → Rep.{u} ℂ (mirabolic F (Fin.last (m + j))) → Rep.{u} ℂ (mirabolic F (Fin.last m))
  | 0, τ => τ
  | j + 1, τ => mirabolicPhiMinusIter ψ m j (Rep.of (mirabolicPhiMinus ψ (m + j) τ.ρ))

/-- The `k`-th derivative `τ^{(k)} = Ψ⁻(Φ⁻)^{k-1} τ ∈ Alg G_m` of `τ ∈ Alg P_{m+k}`, `k = j + 1`.
See more: bernstein-zelevinsky-induced, 3.5.
Catalogue: nt-def-bernstein-zelevinsky-derivative. -/
def bernsteinZelevinskyDerivative (ψ : AddChar F ℂ) (m j : ℕ)
    (τ : Rep.{u} ℂ (mirabolic F (Fin.last (m + j)))) :
    Rep.{u} ℂ (GL (Fin m) F) :=
  Rep.of (mirabolicPsiMinus m (mirabolicPhiMinusIter ψ m j τ).ρ)

/-- `τ^{(k)}`, `k = j + 1 ≤ p + 1`, is the highest derivative of `τ ∈ Alg P_{p+1}`: `τ^{(k)} ≠ 0`
and `τ^{(k')} = 0` for `k < k' ≤ p + 1`; `τ^{(j'+1)} ∈ Alg G_{p-j'}` is taken of `τ` transported to
`Alg P_{(p-j')+j'+1}` along `p - j' + j' = p`.
See more: bernstein-zelevinsky-induced, 3.5.
Catalogue: nt-def-bernstein-zelevinsky-derivative. -/
def IsHighestDerivative (ψ : AddChar F ℂ) (p : ℕ) (τ : Rep.{u} ℂ (mirabolic F (Fin.last p)))
    (j : ℕ) : Prop :=
  ∃ h : j ≤ p, Nontrivial (bernsteinZelevinskyDerivative ψ (p - j) j
      ((Nat.sub_add_cancel h).symm ▸ τ)) ∧
    ∀ j' (h' : j' ≤ p), j < j' →
      Subsingleton (bernsteinZelevinskyDerivative ψ (p - j') j' ((Nat.sub_add_cancel h').symm ▸ τ))

/-- The `k`-th derivative `π^{(k)} ∈ Alg G_m` of `π ∈ Alg G_{m+k}`: `π^{(0)} = π`, and
`π^{(k)} = (π|_{P_{m+k}})^{(k)}` for `k ≥ 1`.
See more: bernstein-zelevinsky-induced, 4.3.
Catalogue: nt-def-bernstein-zelevinsky-derivative-for-gl-n-f. -/
def bernsteinZelevinskyDerivativeGL (ψ : AddChar F ℂ) (m : ℕ) :
    (k : ℕ) → Rep.{u} ℂ (GL (Fin (m + k)) F) → Rep.{u} ℂ (GL (Fin m) F)
  | 0, π => π
  | j + 1, π => bernsteinZelevinskyDerivative ψ m j
      (Rep.of (π.ρ.comp (mirabolic F (Fin.last (m + j))).subtype))

end Rep
