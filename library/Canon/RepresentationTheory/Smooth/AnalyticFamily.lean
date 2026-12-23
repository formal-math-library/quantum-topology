import Canon.RepresentationTheory.Smooth.IntertwiningOperator
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import Mathlib.Analysis.Analytic.Constructions

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

noncomputable section

namespace SheafOfModules

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}

/-- `V^K`: the subsheaf of `K`-fixed sections of `V`, the kernel of `∏_{k ∈ K}(π(k) - 1)`.
See more: casselman-admissible-representations, §2.7, unnumbered.
Catalogue: nt-def-holomorphic-sheaf-of-admissible-representations-analytic-fam. -/
def fixedSubsheaf {G : Type u} [Group G] {V : SheafOfModules.{u} R} (act : G →* End V)
    (K : Subgroup G) : SheafOfModules.{u} R :=
  kernel (Pi.lift fun k : K => End.asHom (act k) - 𝟙 V)

/-- The inclusion `V^K ⟶ V` of the subsheaf of `K`-fixed sections.
See more: casselman-admissible-representations, §2.7, unnumbered.
Catalogue: nt-def-holomorphic-sheaf-of-admissible-representations-analytic-fam. -/
def fixedSubsheafι {G : Type u} [Group G] {V : SheafOfModules.{u} R} (act : G →* End V)
    (K : Subgroup G) : fixedSubsheaf act K ⟶ V :=
  kernel.ι _

variable (R) in
/-- A holomorphic sheaf of admissible representations of `G` over `(X, 𝒪_X)`: an analytic sheaf
`V` with `G` acting by analytic endomorphisms, such that (a) `V = lim→_K V^K`, and
(b) each `V^K` is coherent.
See more: casselman-admissible-representations, §2.7, unnumbered.
Catalogue: nt-def-holomorphic-sheaf-of-admissible-representations-analytic-fam. -/
structure HolomorphicAdmissibleSheaf (G : Type u) [Group G] [TopologicalSpace G] where
  /-- The analytic sheaf `V`. -/
  sheaf : SheafOfModules.{u} R
  /-- The representation `π` of `G` by analytic (`𝒪_X`-linear) endomorphisms of `V`. -/
  act : G →* End sheaf
  /-- `G` is in Casselman's regime: compact open subgroups form a basis at `1`. -/
  compactOpenBasis : Subgroup.CompactOpenBasis G
  /-- (a) `V = lim→ V^K`: near each point, each section is fixed by a compact open subgroup. -/
  locallyFixed : ∀ (U : Opens X) (s : sheaf.val.obj (op U)) (x : X), x ∈ U →
    ∃ (W : Opens X) (hWU : W ≤ U), x ∈ W ∧ ∃ K : Subgroup G, IsCompact (K : Set G) ∧
      IsOpen (K : Set G) ∧ ∀ k ∈ K,
        (Hom.val (act k)).app (op W) (sheaf.val.map (homOfLE hWU).op s) =
          sheaf.val.map (homOfLE hWU).op s
  /-- (b) every `V^K`, `K` compact open, is coherent (of finite presentation). -/
  isFinitePresentation : ∀ K : Subgroup G, IsCompact (K : Set G) → IsOpen (K : Set G) →
    (fixedSubsheaf act K).IsFinitePresentation

variable {P : Type u} [Group P] [TopologicalSpace P] {V : SheafOfModules.{u} R}

/-- The map `⊕_{(N₀, n)} V → V` that is `π(n) - 1` on the summand of `(N₀, n)`, `N₀` compact open in
`N`, `n ∈ N₀`. Its image is the subsheaf `V(N)` spanned by the `π(n)s - s`.
See more: casselman-admissible-representations, §3.4, unnumbered (p.37).
Catalogue: nt-con-the-jacquet-module-sheaf-v-n-of-a-holomorphic-sheaf-of-admis. -/
def degenerateMap (act : P →* End V) (N : Subgroup P) :
    ∐ (fun _ : Σ N₀ : {N₀ : Subgroup N // IsCompact (N₀ : Set N) ∧ IsOpen (N₀ : Set N)}, N₀.1 =>
      V) ⟶ V :=
  Sigma.desc fun n => End.asHom (act ((n.2 : N) : P)) - 𝟙 V

/-- The Jacquet sheaf `V^N = V / V(N)`, the sheafification of `U ↦ Γ(U, V)_N`.
See more: casselman-admissible-representations, §3.4, unnumbered (p.37).
Catalogue: nt-con-the-jacquet-module-sheaf-v-n-of-a-holomorphic-sheaf-of-admis. -/
abbrev jacquetSheaf (act : P →* End V) (N : Subgroup P) : SheafOfModules.{u} R :=
  cokernel (degenerateMap act N)

/-- The action of `M = P/N` on `V^N` induced by `π`, when every `n ∈ N` lies in a compact open
subgroup of `N`.
See more: casselman-admissible-representations, §3.4, unnumbered (p.37).
Catalogue: nt-con-the-jacquet-module-sheaf-v-n-of-a-holomorphic-sheaf-of-admis. -/
def jacquetSheafAction (act : P →* End V) (N : Subgroup P) [N.Normal]
    (hN : ∀ n : N, ∃ N₀ : Subgroup N, IsCompact (N₀ : Set N) ∧ IsOpen (N₀ : Set N) ∧ n ∈ N₀) :
    P ⧸ N →* End (jacquetSheaf act N) :=
  have hmul (a b : P) : (act a : V ⟶ V) ≫ act b = act (b * a) := by rw [map_mul]; rfl
  have key (j) : Sigma.ι _ j ≫ degenerateMap act N = End.asHom (act ((j.2 : N) : P)) - 𝟙 V :=
    Sigma.ι_desc _ j
  have hπ (n : P) (hn : n ∈ N) :
      (act n : V ⟶ V) ≫ cokernel.π (degenerateMap act N) = cokernel.π (degenerateMap act N) := by
    obtain ⟨N₀, hc, ho, hn₀⟩ := hN ⟨n, hn⟩
    have h := congrArg (· ≫ cokernel.π (degenerateMap act N)) (key ⟨⟨N₀, hc, ho⟩, ⟨⟨n, hn⟩, hn₀⟩⟩)
    simp only [Category.assoc, cokernel.condition, comp_zero, Preadditive.sub_comp,
      Category.id_comp] at h
    exact (sub_eq_zero.1 h.symm)
  QuotientGroup.lift N
    { toFun := fun p => cokernel.desc _ ((act p : V ⟶ V) ≫ cokernel.π _) (by
        refine Sigma.hom_ext _ _ fun j => ?_
        rw [← Category.assoc, key j, comp_zero, Preadditive.sub_comp, Category.id_comp, sub_eq_zero,
          ← Category.assoc, hmul, show p * ((j.2 : N) : P) = p * (j.2 : N) * p⁻¹ * p by group,
          ← hmul, Category.assoc, hπ _ (‹N.Normal›.conj_mem _ (j.2 : N).2 p)])
      map_one' := coequalizer.hom_ext (by
        rw [cokernel.π_desc, map_one, End.one_def, End.one_def, Category.id_comp, Category.comp_id])
      map_mul' := fun p q => coequalizer.hom_ext (by
        rw [End.mul_def, cokernel.π_desc, cokernel.π_desc_assoc, Category.assoc, cokernel.π_desc,
          ← Category.assoc, hmul]) }
    fun n hn => MonoidHom.mem_ker.2 (coequalizer.hom_ext (by
      rw [MonoidHom.coe_mk, OneHom.coe_mk, cokernel.π_desc, hπ n hn, End.one_def,
        Category.comp_id]))

end SheafOfModules

namespace MonoidHom

/-- The unramified character `χ_z(m) = ∏_i z_i^{ord(m)_i}` of `M` with coordinates `z ∈ (ℂˣ)^ι`,
for `ord : M → ℤ^ι` (the source's `M → M/M⁰ ≅ ℤ^r`); `z ↦ χ_z` identifies `(ℂˣ)^ι` with `X_nr(M)`.
See more: casselman-admissible-representations, §3.4, unnumbered.
Catalogue: nt-con-universal-unramified-principal-series-sheaf. -/
def unramifiedCharacter {M ι : Type*} [Group M] [Fintype ι] (ord : M →* Multiplicative (ι → ℤ))
    (z : ι → ℂˣ) : M →* ℂˣ where
  toFun m := ∏ i, z i ^ (Multiplicative.toAdd (ord m) i)
  map_one' := by simp only [map_one, toAdd_one, Pi.zero_apply, zpow_zero, Finset.prod_const_one]
  map_mul' a b := by simp only [map_mul, toAdd_mul, Pi.add_apply, zpow_add, Finset.prod_mul_distrib]

end MonoidHom

namespace TopologicalSpace.Opens

variable {ι : Type*} [Fintype ι]

/-- `𝒪(X)`, `X ⊆ (ℂˣ)^ι ≅ X_nr(M)` open: the analytic functions on `X`, i.e. the restrictions to
`X` of functions analytic near the image of `X` in `ℂ^ι`.
See more: casselman-admissible-representations, §3.4, unnumbered.
Catalogue: nt-con-universal-unramified-principal-series-sheaf. -/
def analyticFunctions (X : Opens (ι → ℂˣ)) : Subalgebra ℂ (X → ℂ) where
  carrier := {c | ∃ F : (ι → ℂ) → ℂ,
    AnalyticOnNhd ℂ F ((fun z i => (z i : ℂ)) '' (X : Set (ι → ℂˣ))) ∧
      ∀ z : X, c z = F fun i => (z.1 i : ℂ)}
  mul_mem' := fun ⟨F, hF, hFc⟩ ⟨F', hF', hFc'⟩ =>
    ⟨F * F', hF.mul hF', fun z => by simp only [Pi.mul_apply, hFc, hFc']⟩
  add_mem' := fun ⟨F, hF, hFc⟩ ⟨F', hF', hFc'⟩ =>
    ⟨F + F', hF.add hF', fun z => by simp only [Pi.add_apply, hFc, hFc']⟩
  algebraMap_mem' r := ⟨fun _ => r, analyticOnNhd_const, fun _ => rfl⟩

/-- `𝒪(X)` acting on itself and on `X → G → U` is a scalar tower.
See more: casselman-admissible-representations, §3.4, unnumbered.
Catalogue: nt-con-universal-unramified-principal-series-sheaf. -/
instance instIsScalarTowerAnalyticFunctions (X : Opens (ι → ℂˣ)) {G U : Type*} [AddCommGroup U]
    [Module ℂ U] : IsScalarTower X.analyticFunctions X.analyticFunctions (X → G → U) :=
  IsScalarTower.left _

variable (ι) in
/-- The presheaf of rings `X ↦ 𝒪(X)` of analytic functions on `(ℂˣ)^ι`, with restriction maps.
See more: casselman-admissible-representations, §3.4, unnumbered.
Catalogue: nt-con-universal-unramified-principal-series-sheaf. -/
def analyticPresheaf : (Opens (ι → ℂˣ))ᵒᵖ ⥤ RingCat where
  obj X := RingCat.of X.unop.analyticFunctions
  map f := RingCat.ofHom
    { toFun := fun c => ⟨fun z => c.1 ⟨z, f.unop.le z.2⟩, by
        obtain ⟨F, hF, hFc⟩ := c.2
        exact ⟨F, hF.mono (Set.image_mono f.unop.le), fun z => hFc _⟩⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

end TopologicalSpace.Opens

namespace Subgroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {U : Type*} [AddCommGroup U] [Module ℂ U]

/-- `Γ(X, I_σ)`, `X ⊆ (ℂˣ)^ι ≅ X_nr(M)` open, as a module over `𝒪(X)` by
`(c • f)(χ, g) = c(χ) f(χ, g)`: the `f : X × G → U` with (a) `f(χ, pg) = σχδ_P^{1/2}(p) f(χ, g)`,
(b) `f(χ, gk) = f(χ, g)` for `k` in an open subgroup `K` independent of `χ`, (c) `χ ↦ f(χ, g)`
analytic.
See more: casselman-admissible-representations, §3.4, unnumbered.
Catalogue: nt-con-universal-unramified-principal-series-sheaf. -/
def unramifiedPrincipalSeriesSections (P : Subgroup G) [LocallyCompactSpace P] (N : Subgroup P)
    [N.Normal] (σ : Representation ℂ (P ⧸ N) U) {ι : Type*} [Fintype ι]
    (ord : P ⧸ N →* Multiplicative (ι → ℤ)) (X : Opens (ι → ℂˣ)) :
    Submodule X.analyticFunctions (X → G → U) where
  carrier := {f | (∀ (z : X) (p : P) (g : G),
      f z (p * g) = P.normalizedInducingRep N (σ.twist (ord.unramifiedCharacter z)) p (f z g)) ∧
    (∃ K : Subgroup G, IsOpen (K : Set G) ∧ ∀ (z : X) (g : G), ∀ k ∈ K, f z (g * k) = f z g) ∧
    ∀ (g : G) (ℓ : Module.Dual ℂ U), ∃ F : (ι → ℂ) → ℂ,
      AnalyticOnNhd ℂ F ((fun z i => (z i : ℂ)) '' (X : Set (ι → ℂˣ))) ∧
      ∀ z : X, ℓ (f z g) = F fun i => (z.1 i : ℂ)}
  zero_mem' := ⟨fun _ _ _ => by simp only [Pi.zero_apply, map_zero],
    ⟨⊤, isOpen_univ, fun _ _ _ _ => rfl⟩,
    fun _ _ => ⟨fun _ => 0, analyticOnNhd_const, fun _ => by simp only [Pi.zero_apply, map_zero]⟩⟩
  add_mem' := fun ⟨ha, ⟨K, hK, hb⟩, hc⟩ ⟨ha', ⟨K', hK', hb'⟩, hc'⟩ =>
    ⟨fun z p g => by simp only [Pi.add_apply, ha, ha', map_add],
      ⟨K ⊓ K', by rw [coe_inf]; exact hK.inter hK', fun z g k hk => by
        simp only [Pi.add_apply, hb z g k (mem_inf.1 hk).1, hb' z g k (mem_inf.1 hk).2]⟩,
      fun g ℓ => by
        obtain ⟨F, hF, hFf⟩ := hc g ℓ
        obtain ⟨F', hF', hFf'⟩ := hc' g ℓ
        exact ⟨F + F', hF.add hF', fun z => by simp only [Pi.add_apply, map_add, hFf, hFf']⟩⟩
  smul_mem' := fun c f ⟨ha, ⟨K, hK, hb⟩, hc⟩ =>
    ⟨fun z p g => by simp only [Subalgebra.smul_def, Pi.smul_apply', Pi.smul_apply, ha, map_smul],
      ⟨K, hK, fun z g k hk => by
        simp only [Subalgebra.smul_def, Pi.smul_apply', Pi.smul_apply, hb z g k hk]⟩,
      fun g ℓ => by
        obtain ⟨C, hC, hCc⟩ := c.2
        obtain ⟨F, hF, hFf⟩ := hc g ℓ
        exact ⟨C * F, hC.mul hF, fun z => by
          simp only [Subalgebra.smul_def, Pi.smul_apply', Pi.smul_apply, map_smul, smul_eq_mul,
            hFf, hCc, Pi.mul_apply]⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- The sheaf `I_σ` over `(ℂˣ)^ι ≅ X_nr(M)`, as a presheaf of modules over the analytic functions:
`X ↦ Γ(X, I_σ)` with the restriction maps `f ↦ f|_{X' × G}` along `X' ≤ X`.
See more: casselman-admissible-representations, §3.4, unnumbered.
Catalogue: nt-con-universal-unramified-principal-series-sheaf. -/
def unramifiedPrincipalSeriesPresheaf (P : Subgroup G) [LocallyCompactSpace P] (N : Subgroup P)
    [N.Normal] (σ : Representation ℂ (P ⧸ N) U) {ι : Type*} [Fintype ι]
    (ord : P ⧸ N →* Multiplicative (ι → ℤ)) : PresheafOfModules (Opens.analyticPresheaf ι) where
  obj X :=
    ModuleCat.of X.unop.analyticFunctions (P.unramifiedPrincipalSeriesSections N σ ord X.unop)
  map {X Y} f := ModuleCat.ofHom
      (Y := (ModuleCat.restrictScalars ((Opens.analyticPresheaf ι).map f).hom).obj
        (ModuleCat.of _ (P.unramifiedPrincipalSeriesSections N σ ord Y.unop)))
    { toFun := fun s => ⟨fun z => s.1 ⟨z, f.unop.le z.2⟩, by
        obtain ⟨ha, ⟨K, hK, hb⟩, hc⟩ := s.2
        refine ⟨fun z => ha _, ⟨K, hK, fun z => hb _⟩, fun g ℓ => ?_⟩
        obtain ⟨F, hF, hFf⟩ := hc g ℓ
        exact ⟨F, hF.mono (Set.image_mono f.unop.le), fun z => hFf _⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The right regular action `R_g f(χ, x) = f(χ, xg)` of `G` on `Γ(X, I_σ)`.
See more: casselman-admissible-representations, §3.4, unnumbered.
Catalogue: nt-con-universal-unramified-principal-series-sheaf. -/
def unramifiedPrincipalSeriesAction (P : Subgroup G) [LocallyCompactSpace P] (N : Subgroup P)
    [N.Normal] (σ : Representation ℂ (P ⧸ N) U) {ι : Type*} [Fintype ι]
    (ord : P ⧸ N →* Multiplicative (ι → ℤ)) (X : Opens (ι → ℂˣ)) :
    Representation ℂ G (P.unramifiedPrincipalSeriesSections N σ ord X) where
  toFun g :=
    { toFun := fun f => ⟨fun z x => f.1 z (x * g), by
        obtain ⟨ha, ⟨K, hK, hb⟩, hc⟩ := f.2
        let L := K.comap (MulAut.conj g⁻¹).toMonoidHom
        have hL : (L : Set G) = (Homeomorph.mulLeft g⁻¹).trans (Homeomorph.mulRight g) ⁻¹' K := by
          ext
          simp only [map_inv, MulEquiv.toMonoidHom_eq_coe, coe_comap, MonoidHom.coe_coe,
            MulAut.coe_inv, Set.mem_preimage, MulAut.conj_symm_apply, mul_assoc, SetLike.mem_coe,
            Homeomorph.trans_apply, Homeomorph.coe_mulLeft, Homeomorph.coe_mulRight, L]
        refine ⟨fun z p x => by simp only [mul_assoc]; exact ha z p (x * g),
          ⟨L, hL ▸ hK.preimage (Homeomorph.continuous _), fun z x k hk => ?_⟩,
          fun x ℓ => hc (x * g) ℓ⟩
        have hk' : g⁻¹ * (k * g) ∈ K := by
          have h : k ∈ (L : Set G) := hk
          rw [hL] at h
          simpa only [Set.mem_preimage, Homeomorph.trans_apply, Homeomorph.coe_mulLeft,
            Homeomorph.coe_mulRight, SetLike.mem_coe, mul_assoc] using h
        show f.1 z (x * k * g) = f.1 z (x * g)
        rw [← hb z (x * g) _ hk']
        group⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := LinearMap.ext fun f => Subtype.ext <| funext fun z => funext fun x =>
    congrArg (f.1 z) (mul_one x)
  map_mul' g h := LinearMap.ext fun f => Subtype.ext <| funext fun z => funext fun x =>
    congrArg (f.1 z) (mul_assoc x g h).symm

end Subgroup
