import Canon.ClassicalLanglands.BorelTorus
import Canon.RepresentationTheory.FiniteReductive.Frobenius
import Canon.RepresentationTheory.Hecke.Cells.Constructible
import Canon.RepresentationTheory.Hecke.Periodic.LatticeChain
import Canon.RepresentationTheory.Hecke.UnequalParameters
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Algebra.Module.Lattice
import Mathlib.Algebra.Module.Submodule.Pointwise
import Mathlib.LinearAlgebra.BilinearForm.DualLattice
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Quotient.Bilinear
import Mathlib.RingTheory.LaurentSeries

noncomputable section

open LaurentSeries PowerSeries Pointwise

universe u

namespace Submodule

variable {O Kf V : Type*} [CommRing O] [Field Kf] [Algebra O Kf] [AddCommGroup V] [Module Kf V]
  [Module O V] [IsScalarTower O Kf V] {n : ℕ}

/-- `vol(L) = r` for the volume form `ω`: the values of `ω` on `Lⁿ` span `O ϖ^{-r}`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §0.7.
Catalogue: rt-def-lattice-volume. -/
def HasVolume (ω : V [⋀^Fin n]→ₗ[Kf] Kf) (ϖ : Kf) (L : Submodule O V) (r : ℤ) : Prop :=
  span O (Set.range fun x : Fin n → L ↦ ω fun i ↦ x i) = span O {ϖ ^ (-r)}

end Submodule

/-- A complete flag `V_0 ⊂ V_1 ⊂ ⋯` in `V`, `dim V_i = i` for `i ≤ dim V` (so `V_i = V`
beyond). For infinite-dimensional `V` this is junk: `finrank K V = 0` leaves `V_0` unconstrained.
See more: Lusztig, *Hecke algebras with unequal parameters*, §0.4.
Catalogue: rt-con-relative-position-two-flags. -/
structure NatCompleteFlag (K V : Type*) [Field K] [AddCommGroup V] [Module K V] where
  /-- The subspace `V_i`. -/
  subspace : ℕ → Submodule K V
  monotone : Monotone subspace
  finrank_subspace : ∀ i ≤ Module.finrank K V, Module.finrank K (subspace i) = i

/-- The relative position `i ↦ a_i` of `(V_*, V'_*)`, via
`d_{ij} = dim(V'_i ∩ V_j / V'_i ∩ V_{j-1})`, the flags extended by `V_j = V_0` for `j < 0`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §0.4.
Catalogue: rt-con-relative-position-two-flags. -/
def NatCompleteFlag.relativePosition {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (F F' : NatCompleteFlag K V) (i : ℤ) : ℤ :=
  Submodule.latticeChainRelPos (fun j ↦ F.subspace j.toNat) (fun j ↦ F'.subspace j.toNat) i

section LatticeChain

variable {O Kf V : Type*} [CommRing O] [Field Kf] [Algebra O Kf] [AddCommGroup V] [Module Kf V]
  [Module O V] [IsScalarTower O Kf V] {n : ℕ}

/-- A periodic lattice chain for `SL_n`: lattices `L_{j-1} ⊆ L_j`, `vol(L_j) = j`,
`ϖ L_j = L_{j-n}`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §0.7.
Catalogue: rt-con-periodic-lattice-chain-affine-flag-sl-n. -/
structure PeriodicLatticeChain (ω : V [⋀^Fin n]→ₗ[Kf] Kf) (ϖ : Kf) where
  /-- The lattice `L_j`. -/
  lattice : ℤ → Submodule O V
  isLattice : ∀ j, (lattice j).IsLattice Kf
  mono : ∀ j, lattice (j - 1) ≤ lattice j
  hasVolume : ∀ j, (lattice j).HasVolume ω ϖ j
  periodic : ∀ j, ϖ • lattice j = lattice (j - n)

/-- The index set `N = {a + 2mt | c ≤ a ≤ c + r or -(c + r) ≤ a ≤ -c}`, `c = k² + k`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §0.8.
Catalogue: rt-con-periodic-self-dual-lattice-chain-sp-2m. -/
def symplecticChainIndex (m k r : ℕ) : Set ℤ :=
  {j | ∃ a t : ℤ, ((k ^ 2 + k ≤ a ∧ a ≤ k ^ 2 + k + r) ∨
    (-(k ^ 2 + k + r : ℤ) ≤ a ∧ a ≤ -(k ^ 2 + k : ℤ))) ∧ j = a + 2 * m * t}

/-- A periodic self-dual lattice chain for `Sp_{2m}` (`ω` the volume form of `B`, `ω² = det`):
`L_j ⊆ L_{j'}` for `j ≤ j'`, `L_j^# = L_{-j}`, `ϖ L_j = L_{j-2m}`, `vol(L_j) = j`, `j ∈ N`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §0.8.
Catalogue: rt-con-periodic-self-dual-lattice-chain-sp-2m. -/
@[ext]
structure PeriodicSelfDualLatticeChain (B : LinearMap.BilinForm Kf V) (m k r : ℕ)
    (ω : V [⋀^Fin (2 * m)]→ₗ[Kf] Kf)
    (_hω : ∀ x, ω x ^ 2 = (Matrix.of fun i j ↦ B (x i) (x j)).det) (ϖ : Kf) where
  /-- The lattice `L_j`, `j ∈ N`. -/
  lattice : symplecticChainIndex m k r → Submodule O V
  isLattice : ∀ j, (lattice j).IsLattice Kf
  mono : ∀ j j' : symplecticChainIndex m k r, j.1 ≤ j'.1 → lattice j ≤ lattice j'
  dual : ∀ j, B.dualSubmodule (lattice j) = lattice ⟨-j.1, by
    obtain ⟨a, t, h, e⟩ := j.2; exact ⟨-a, -t, by omega, by rw [e]; ring⟩⟩
  periodic : ∀ j, ϖ • lattice j = lattice ⟨j.1 - 2 * m, by
    obtain ⟨a, t, h, e⟩ := j.2; exact ⟨a, t - 1, h, by rw [e]; ring⟩⟩
  hasVolume : ∀ j, (lattice j).HasVolume ω ϖ j.1

namespace PeriodicSelfDualLatticeChain

/-- `Sp(V)` acting on the chains: the `g ∈ GL(V)` with `⟨g x, g y⟩ = ⟨x, y⟩` and
`ω ∘ g = ω` (an isometry of a nondegenerate alternating form has determinant `1`, a result, so
for such `B` the second condition is implied).
See more: Lusztig, *Hecke algebras with unequal parameters*, §0.8.
Catalogue: rt-con-cuspidal-vector-bundle-periodic-self-dual-lattice-chain-para. -/
def symplecticGroup (B : LinearMap.BilinForm Kf V) {m : ℕ}
    (ω : V [⋀^Fin (2 * m)]→ₗ[Kf] Kf) :
    Subgroup (V ≃ₗ[Kf] V) where
  carrier := {g | (∀ x y, B (g x) (g y) = B x y) ∧ ∀ x, ω (fun i ↦ g (x i)) = ω x}
  one_mem' := ⟨fun _ _ ↦ rfl, fun _ ↦ rfl⟩
  mul_mem' := fun {g h} hg hh ↦ ⟨fun x y ↦ (hg.1 (h x) (h y)).trans (hh.1 x y),
    fun x ↦ (hg.2 fun i ↦ h (x i)).trans (hh.2 x)⟩
  inv_mem' := fun {g} hg ↦ ⟨fun x y ↦ by
      simpa only [LinearEquiv.coe_inv, LinearEquiv.apply_symm_apply] using
        (hg.1 (g⁻¹ x) (g⁻¹ y)).symm,
    fun x ↦ by
      simpa only [LinearEquiv.coe_inv, LinearEquiv.apply_symm_apply] using
        (hg.2 fun i ↦ g⁻¹ (x i)).symm⟩

variable {B : LinearMap.BilinForm Kf V} {m k r : ℕ} {ω : V [⋀^Fin (2 * m)]→ₗ[Kf] Kf}
  {hω : ∀ x, ω x ^ 2 = (Matrix.of fun i j ↦ B (x i) (x j)).det} {ϖ : Kf}

/-- `Sp(V)` acts on periodic self-dual lattice chains: `g • L_* = (g L_j)_j`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §0.8.
Catalogue: rt-con-cuspidal-vector-bundle-periodic-self-dual-lattice-chain-para. -/
instance : MulAction (symplecticGroup B ω)
    (PeriodicSelfDualLatticeChain (O := O) B m k r ω hω ϖ) where
  smul g Λ :=
    { lattice j := (Λ.lattice j).map ((g : V ≃ₗ[Kf] V).restrictScalars O).toLinearMap
      isLattice j := ⟨(Λ.isLattice j).1.map
          ((g : V ≃ₗ[Kf] V).restrictScalars O).toLinearMap, by
        rw [Submodule.map_coe]
        change Submodule.span Kf ((g : V ≃ₗ[Kf] V) '' (Λ.lattice j : Set V)) = ⊤
        rw [show ((g : V ≃ₗ[Kf] V) : V → V) =
            ((g : V ≃ₗ[Kf] V) : V →ₗ[Kf] V) from rfl,
          Submodule.span_image, (Λ.isLattice j).2, Submodule.map_top, LinearEquiv.range]⟩
      mono j j' h := Submodule.map_mono (Λ.mono j j' h)
      dual j := by
        rw [← Λ.dual j]
        ext x
        simp only [Submodule.mem_map_equiv, LinearMap.BilinForm.mem_dualSubmodule]
        have hB : ∀ x y, B ((g : V ≃ₗ[Kf] V).symm x) y = B x ((g : V ≃ₗ[Kf] V) y) :=
          fun x y ↦ by
            simpa only [LinearEquiv.apply_symm_apply] using
              (g.2.1 ((g : V ≃ₗ[Kf] V).symm x) y).symm
        constructor
        · intro h y hy
          change B ((g : V ≃ₗ[Kf] V).symm x) y ∈ _
          rw [hB]
          exact h _ (by simpa only [LinearEquiv.restrictScalars_symm_apply,
            LinearEquiv.symm_apply_apply] using hy)
        · intro h y hy
          have := h _ hy
          change B ((g : V ≃ₗ[Kf] V).symm x) ((g : V ≃ₗ[Kf] V).symm y) ∈ _ at this
          rw [hB, LinearEquiv.apply_symm_apply] at this
          exact this
      periodic j := by
        rw [← Λ.periodic j]
        ext x
        simp only [Submodule.mem_map_equiv, Submodule.mem_smul_pointwise_iff_exists]
        constructor
        · rintro ⟨b, hb, rfl⟩
          exact ⟨_, hb, (map_smul (g : V ≃ₗ[Kf] V).symm ϖ b).symm⟩
        · rintro ⟨b, hb, e⟩
          refine ⟨(g : V ≃ₗ[Kf] V) b, ?_, ?_⟩
          · simpa only [LinearEquiv.restrictScalars_symm_apply, LinearEquiv.symm_apply_apply]
              using hb
          · change ϖ • (g : V ≃ₗ[Kf] V) b = x
            rw [← map_smul, e, LinearEquiv.restrictScalars_symm_apply,
              LinearEquiv.apply_symm_apply]
      hasVolume j := by
        refine Eq.trans ?_ (Λ.hasVolume j)
        congr 1
        ext v
        constructor
        · rintro ⟨x, rfl⟩
          refine ⟨fun i ↦ ⟨(g : V ≃ₗ[Kf] V).symm (x i),
            (Submodule.mem_map_equiv _).1 (x i).2⟩, ?_⟩
          have := g.2.2 fun i ↦ (g : V ≃ₗ[Kf] V).symm (x i)
          simp only [LinearEquiv.apply_symm_apply] at this
          exact this.symm
        · rintro ⟨y, rfl⟩
          exact ⟨fun i ↦ ⟨(g : V ≃ₗ[Kf] V) (y i), Submodule.mem_map_of_mem (y i).2⟩,
            g.2.2 fun i ↦ (y i : V)⟩ }
  one_smul Λ := by
    ext j x
    show x ∈ (Λ.lattice j).map
      (((1 : symplecticGroup B ω) : V ≃ₗ[Kf] V).restrictScalars O).toLinearMap ↔ _
    exact Submodule.mem_map_equiv _
  mul_smul g h Λ := by
    ext j x
    show x ∈ (Λ.lattice j).map
        (((g * h : symplecticGroup B ω) : V ≃ₗ[Kf] V).restrictScalars O).toLinearMap ↔
      x ∈ ((Λ.lattice j).map ((h : V ≃ₗ[Kf] V).restrictScalars O).toLinearMap).map
        ((g : V ≃ₗ[Kf] V).restrictScalars O).toLinearMap
    rw [Submodule.mem_map_equiv, Submodule.mem_map_equiv, Submodule.mem_map_equiv]
    rfl

end PeriodicSelfDualLatticeChain

end LatticeChain

namespace LinearMap.BilinForm

section Symplectic

variable {K W : Type u} [Field K] [AddCommGroup W] [Module K W]

/-- The hypotheses under which `(W, β)` is a symplectic space of rank `n`: `W` is
finite-dimensional of dimension `2n` and `β` is alternating and nondegenerate.
See more: Lusztig, *Hecke algebras with unequal parameters*, §0.5.
Catalogue: rt-con-cuspidal-vector-bundle-isotropic-flag-parabolic-class-symple. -/
structure IsSymplecticOfRank (β : LinearMap.BilinForm K W) (n : ℕ) : Prop where
  finiteDimensional : FiniteDimensional K W
  isAlt : β.IsAlt
  nondegenerate : β.Nondegenerate
  finrank_eq : Module.finrank K W = 2 * n

/-- `(W, β)` as a symplectic space of rank `n`, under `IsSymplecticOfRank`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §0.5.
Catalogue: rt-con-cuspidal-vector-bundle-isotropic-flag-parabolic-class-symple. -/
def IsSymplecticOfRank.toSymplecticSpaceOfRank {β : LinearMap.BilinForm K W} {n : ℕ}
    (h : β.IsSymplecticOfRank n) : SymplecticSpaceOfRank.{u} K n :=
  haveI := h.finiteDimensional
  ⟨W, β, h.isAlt, h.nondegenerate, h.finrank_eq⟩

end Symplectic

section Isometry

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- `Sp(V)` for the form `β`: the linear automorphisms `g` of `V` with `β(g x, g y) = β(x, y)`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §0.5.
Catalogue: rt-con-cuspidal-vector-bundle-isotropic-flag-parabolic-class-symple. -/
def isometryGroup (β : LinearMap.BilinForm K V) : Subgroup (V ≃ₗ[K] V) where
  carrier := {g | ∀ x y, β (g x) (g y) = β x y}
  one_mem' := fun _ _ ↦ rfl
  mul_mem' := fun {g h} hg hh x y ↦ (hg (h x) (h y)).trans (hh x y)
  inv_mem' := fun {g} hg x y ↦ by
    simpa only [LinearEquiv.coe_inv, LinearEquiv.apply_symm_apply] using
      (hg (g⁻¹ x) (g⁻¹ y)).symm

end Isometry

variable {K V : Type u} [Field K] [AddCommGroup V] [Module K⸨X⸩ V] [Module K⟦X⟧ V]
  [IsScalarTower K⟦X⟧ K⸨X⸩ V] [Module K V] [IsScalarTower K K⟦X⟧ V]
  [IsScalarTower K K⸨X⸩ V]

/-- The form `(x, y) ↦ Res ⟨x, t y⟩` on `M / M'` (`Res` the coefficient of `ε⁻¹`), for
`M'` in both radicals (`hl`, `hr`).
See more: Lusztig, *Hecke algebras with unequal parameters*, §0.8.
Catalogue: rt-con-induced-symplectic-forms-quotients-periodic-self-dual-lattic. -/
def residueForm (B : LinearMap.BilinForm K⸨X⸩ V) (t : K⸨X⸩) (M M' : Submodule K⟦X⟧ V)
    (hl : ∀ y ∈ M', ∀ x ∈ M, (B y (t • x)).coeff (-1) = 0)
    (hr : ∀ y ∈ M', ∀ x ∈ M, (B x (t • y)).coeff (-1) = 0) :
    LinearMap.BilinForm K ((M.restrictScalars K) ⧸
      (M'.restrictScalars K).comap (M.restrictScalars K).subtype) :=
  haveI : IsScalarTower K K⸨X⸩ K⸨X⸩ := ⟨fun c f g ↦ by
    simp only [smul_eq_mul, ← HahnSeries.C_mul_eq_smul, mul_assoc]⟩
  LinearMap.liftQ₂ _ _ ((((B.compl₂ (t • LinearMap.id)).restrictScalars₁₂ K K).compr₂
      (HahnSeries.coeff.linearMap (-1))).compl₁₂ (M.restrictScalars K).subtype
      (M.restrictScalars K).subtype)
    (fun y hy ↦ LinearMap.mem_ker.2 (LinearMap.ext fun x ↦ by
      simpa only [Int.reduceNeg, compl₁₂_apply, Submodule.subtype_apply,
        compr₂_apply, restrictScalars₁₂_apply_apply, compl₂_apply, smul_apply, id_coe,
        id_eq,
        map_smul, smul_eq_mul, HahnSeries.coeff.linearMap_apply, ZeroHom.toFun_eq_coe,
        AddMonoidHom.toZeroHom_coe, HahnSeries.coeff.addMonoidHom_apply,
        LinearMap.zero_apply] using hl y hy x x.2))
    (fun y hy ↦ LinearMap.mem_ker.2 (LinearMap.ext fun x ↦ by
      simpa only [LinearMap.flip_apply, Int.reduceNeg, compl₁₂_apply, Submodule.subtype_apply,
        compr₂_apply, restrictScalars₁₂_apply_apply, compl₂_apply, smul_apply, id_coe,
        id_eq,
        map_smul, smul_eq_mul, HahnSeries.coeff.linearMap_apply, ZeroHom.toFun_eq_coe,
        AddMonoidHom.toZeroHom_coe, HahnSeries.coeff.addMonoidHom_apply,
        LinearMap.zero_apply] using hr y hy x x.2))

/-- For `g ∈ GL(V)` preserving `⟨,⟩` and carrying `M, M'` to `N, N'`, the isometry
`M / M' → N / N'`, `x ↦ g x`, of the residue forms.
See more: Lusztig, *Hecke algebras with unequal parameters*, §0.8.
Catalogue: rt-con-cuspidal-vector-bundle-periodic-self-dual-lattice-chain-para. -/
def residueFormIsometry {B : LinearMap.BilinForm K⸨X⸩ V} {t : K⸨X⸩}
    {M M' N N' : Submodule K⟦X⟧ V} {hl hr hl' hr'} (g : V ≃ₗ[K⸨X⸩] V)
    (hg : ∀ x y, B (g x) (g y) = B x y)
    (hM : M.map (g.restrictScalars K⟦X⟧).toLinearMap = N)
    (hM' : M'.map (g.restrictScalars K⟦X⟧).toLinearMap = N') :
    (B.residueForm t M M' hl hr).IsometryEquiv (B.residueForm t N N' hl' hr') where
  toLinearEquiv := Submodule.Quotient.equiv _ _ ((g.restrictScalars K).ofSubmodules _ _ (by
      rw [← hM]
      ext x
      simp only [Submodule.mem_map_equiv, Submodule.restrictScalars_mem]
      exact Iff.rfl)) (by
      rw [← hM']
      ext y
      simp only [Submodule.mem_map_equiv, Submodule.mem_comap, Submodule.subtype_apply,
        Submodule.restrictScalars_mem, LinearEquiv.ofSubmodules_symm_apply]
      exact Iff.rfl)
  map_app' a b := by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    change (B (g x) (t • g y)).coeff (-1) = (B x (t • y)).coeff (-1)
    rw [← map_smul, hg]

end LinearMap.BilinForm

namespace PeriodicSelfDualLatticeChain

variable {K V : Type u} [Field K] [AddCommGroup V] [Module K⸨X⸩ V] [Module K⟦X⟧ V]
  [IsScalarTower K⟦X⟧ K⸨X⸩ V] [Module K V] [IsScalarTower K K⟦X⟧ V]
  [IsScalarTower K K⸨X⸩ V] {B : LinearMap.BilinForm K⸨X⸩ V} {m k r : ℕ}
  {ω : V [⋀^Fin (2 * m)]→ₗ[K⸨X⸩] K⸨X⸩}
  {hω : ∀ x, ω x ^ 2 = (Matrix.of fun i j ↦ B (x i) (x j)).det} {ϖ : K⸨X⸩}
  (Λ : PeriodicSelfDualLatticeChain (O := K⟦X⟧) B m k r ω hω ϖ)

/-- The form `Res ⟨x, y⟩` on `L_c / L_{-c}`, `c = k² + k`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §0.8.
Catalogue: rt-con-induced-symplectic-forms-quotients-periodic-self-dual-lattic. -/
def innerForm : LinearMap.BilinForm K
    (((Λ.lattice ⟨k ^ 2 + k, k ^ 2 + k, 0, by omega, by ring⟩).restrictScalars K) ⧸
      ((Λ.lattice ⟨-(k ^ 2 + k), -(k ^ 2 + k), 0, by omega, by ring⟩).restrictScalars K).comap
        ((Λ.lattice ⟨k ^ 2 + k, k ^ 2 + k, 0, by omega, by ring⟩).restrictScalars
          K).subtype) :=
  B.residueForm 1 (Λ.lattice ⟨k ^ 2 + k, k ^ 2 + k, 0, by omega, by ring⟩)
    (Λ.lattice ⟨-(k ^ 2 + k), -(k ^ 2 + k), 0, by omega, by ring⟩)
    (fun y hy x hx ↦ by
      obtain ⟨a, ha⟩ := Submodule.mem_one.1 ((Λ.dual _ ▸ hy : y ∈ B.dualSubmodule _) x hx)
      simp only [one_smul, ← ha, coe_algebraMap, Int.reduceNeg, coeff_coe, Int.neg_neg_iff_pos,
        zero_lt_one, ↓reduceIte])
    (fun y hy x hx ↦ by
      have hx' : x ∈ B.dualSubmodule
          (Λ.lattice ⟨-(k ^ 2 + k), -(k ^ 2 + k), 0, by omega, by ring⟩) := by
        rw [Λ.dual]; exact (congrArg Λ.lattice (Subtype.ext (by dsimp only; ring))).le hx
      obtain ⟨a, ha⟩ := Submodule.mem_one.1 (hx' y hy)
      simp only [one_smul, ← ha, coe_algebraMap, Int.reduceNeg, coeff_coe, Int.neg_neg_iff_pos,
        zero_lt_one, ↓reduceIte])

/-- The form `Res ⟨x, ε y⟩` on `L_{2m-c-r} / L_{c+r}`, `c = k² + k`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §0.8.
Catalogue: rt-con-induced-symplectic-forms-quotients-periodic-self-dual-lattic. -/
def outerForm : LinearMap.BilinForm K
    (((Λ.lattice ⟨2 * m - (k ^ 2 + k + r), -(k ^ 2 + k + r), 1, by omega,
        by ring⟩).restrictScalars K) ⧸
      ((Λ.lattice ⟨k ^ 2 + k + r, k ^ 2 + k + r, 0, by omega, by ring⟩).restrictScalars
        K).comap
        ((Λ.lattice ⟨2 * m - (k ^ 2 + k + r), -(k ^ 2 + k + r), 1, by omega,
          by ring⟩).restrictScalars K).subtype) :=
  B.residueForm ϖ
    (Λ.lattice ⟨2 * m - (k ^ 2 + k + r), -(k ^ 2 + k + r), 1, by omega, by ring⟩)
    (Λ.lattice ⟨k ^ 2 + k + r, k ^ 2 + k + r, 0, by omega, by ring⟩)
    (fun y hy x hx ↦ by
      have h₁ := Λ.periodic _ ▸ Submodule.smul_mem_pointwise_smul x ϖ _ hx
      have h₂ : y ∈ B.dualSubmodule (Λ.lattice ⟨-(k ^ 2 + k + r), -(k ^ 2 + k + r), 0,
          by omega, by ring⟩) := by
        rw [Λ.dual]; exact (congrArg Λ.lattice (Subtype.ext (by dsimp only; ring))).le hy
      obtain ⟨a, ha⟩ := Submodule.mem_one.1
        (h₂ _ ((congrArg Λ.lattice (Subtype.ext (by dsimp only; ring))).le h₁))
      simp only [← ha, coe_algebraMap, Int.reduceNeg, coeff_coe, Int.neg_neg_iff_pos,
        zero_lt_one, ↓reduceIte])
    (fun y hy x hx ↦ by
      have h₁ := Λ.periodic _ ▸ Submodule.smul_mem_pointwise_smul y ϖ _ hy
      have h₂ : x ∈ B.dualSubmodule (Λ.lattice ⟨-(2 * m - (k ^ 2 + k + r)), k ^ 2 + k + r,
          -1, by omega, by ring⟩) := by
        rw [Λ.dual]; exact (congrArg Λ.lattice (Subtype.ext (by dsimp only; ring))).le hx
      obtain ⟨a, ha⟩ := Submodule.mem_one.1
        (h₂ _ ((congrArg Λ.lattice (Subtype.ext (by dsimp only; ring))).le h₁))
      simp only [← ha, coe_algebraMap, Int.reduceNeg, coeff_coe, Int.neg_neg_iff_pos,
        zero_lt_one, ↓reduceIte])

/-- The fibre at `Λ` of the cuspidal bundle, `D_k(L_c/L_{-c}) ⊗ D_l(L_{2m-c-r}/L_{c+r})`, for the
two quotients symplectic of ranks `k² + k` and `l² + l` (`h`, `h'`: results of the source).
See more: Lusztig, *Hecke algebras with unequal parameters*, §0.8.
Catalogue: rt-con-cuspidal-vector-bundle-periodic-self-dual-lattice-chain-para. -/
abbrev cuspidalFibre [Finite K] {l : ℕ} (Dk : FunctorialUnipotentCuspidalModule.{u} K k)
    (Dl : FunctorialUnipotentCuspidalModule.{u} K l)
    (h : Λ.innerForm.IsSymplecticOfRank (k ^ 2 + k))
    (h' : Λ.outerForm.IsSymplecticOfRank (l ^ 2 + l)) : Type u :=
  TensorProduct ℂ (Dk.toFunctor.obj h.toSymplecticSpaceOfRank)
    (Dl.toFunctor.obj h'.toSymplecticSpaceOfRank)

/-- The `G^F`-equivariant structure of the bundle: for `g ∈ Sp(V)` with `g L_j = L'_j` for all
`j`, the map `D_k(g) ⊗ D_l(g)` from the fibre at `Λ` to the fibre at `Λ'`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §0.8.
Catalogue: rt-con-cuspidal-vector-bundle-periodic-self-dual-lattice-chain-para. -/
def cuspidalFibreMap [Finite K] {l : ℕ} (Dk : FunctorialUnipotentCuspidalModule.{u} K k)
    (Dl : FunctorialUnipotentCuspidalModule.{u} K l) (g : symplecticGroup B ω)
    {Λ' : PeriodicSelfDualLatticeChain (O := K⟦X⟧) B m k r ω hω ϖ}
    (hΛ : ∀ j,
      (Λ.lattice j).map ((g : V ≃ₗ[K⸨X⸩] V).restrictScalars K⟦X⟧).toLinearMap =
        Λ'.lattice j)
    (h : Λ.innerForm.IsSymplecticOfRank (k ^ 2 + k))
    (h' : Λ.outerForm.IsSymplecticOfRank (l ^ 2 + l))
    (h₂ : Λ'.innerForm.IsSymplecticOfRank (k ^ 2 + k))
    (h₂' : Λ'.outerForm.IsSymplecticOfRank (l ^ 2 + l)) :
    Λ.cuspidalFibre Dk Dl h h' ≃ₗ[ℂ] Λ'.cuspidalFibre Dk Dl h₂ h₂' :=
  TensorProduct.congr
    (Dk.toFunctor.map (LinearMap.BilinForm.residueFormIsometry g g.2.1 (hΛ _) (hΛ _) :
      Λ.innerForm.IsometryEquiv Λ'.innerForm))
    (Dl.toFunctor.map (LinearMap.BilinForm.residueFormIsometry g g.2.1 (hΛ _) (hΛ _) :
      Λ.outerForm.IsometryEquiv Λ'.outerForm))

/-- The fibre transport `E_Λ ≃ E_{g • Λ}` along `g ∈ Sp(V)`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §0.8.
Catalogue: rt-con-cuspidal-vector-bundle-periodic-self-dual-lattice-chain-para. -/
abbrev cuspidalFibreTransport [Finite K] {l : ℕ} (Dk : FunctorialUnipotentCuspidalModule.{u} K k)
    (Dl : FunctorialUnipotentCuspidalModule.{u} K l) (g : symplecticGroup B ω)
    (h : Λ.innerForm.IsSymplecticOfRank (k ^ 2 + k))
    (h' : Λ.outerForm.IsSymplecticOfRank (l ^ 2 + l))
    (h₂ : (g • Λ).innerForm.IsSymplecticOfRank (k ^ 2 + k))
    (h₂' : (g • Λ).outerForm.IsSymplecticOfRank (l ^ 2 + l)) :
    Λ.cuspidalFibre Dk Dl h h' ≃ₗ[ℂ] (g • Λ).cuspidalFibre Dk Dl h₂ h₂' :=
  Λ.cuspidalFibreMap Dk Dl g (fun _ ↦ rfl) h h' h₂ h₂'

end PeriodicSelfDualLatticeChain

/-- An isotropic flag `V_0 ⊂ ⋯ ⊂ V_r`, `dim V_i = i`, `⟨V_r, V_r⟩ = 0`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §0.5.
Catalogue: rt-con-cuspidal-vector-bundle-isotropic-flag-parabolic-class-symple. -/
@[ext]
structure IsotropicFlag {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : LinearMap.BilinForm K V) (r : ℕ) where
  /-- The subspace `V_i`. -/
  subspace : Fin (r + 1) → Submodule K V
  monotone : Monotone subspace
  finrank_subspace : ∀ i, Module.finrank K (subspace i) = i
  isotropic : ∀ x ∈ subspace (Fin.last r), ∀ y ∈ subspace (Fin.last r), B x y = 0

namespace IsotropicFlag

variable {K V : Type u} [Field K] [AddCommGroup V] [Module K V] {B : LinearMap.BilinForm K V}
  {r : ℕ}

/-- `Sp(V)` acts on isotropic flags: `g • V_* = (g V_i)_i`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §0.5.
Catalogue: rt-con-cuspidal-vector-bundle-isotropic-flag-parabolic-class-symple. -/
instance : MulAction B.isometryGroup (IsotropicFlag B r) where
  smul g F :=
    { subspace i := (F.subspace i).map (g : V ≃ₗ[K] V).toLinearMap
      monotone _ _ h := Submodule.map_mono (F.monotone h)
      finrank_subspace i := ((g : V ≃ₗ[K] V).finrank_map_eq _).trans (F.finrank_subspace i)
      isotropic := by
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
        exact (g.2 x y).trans (F.isotropic x hx y hy) }
  one_smul F := by
    ext i x
    show x ∈ (F.subspace i).map ((1 : B.isometryGroup) : V ≃ₗ[K] V).toLinearMap ↔ _
    exact Submodule.mem_map_equiv _
  mul_smul g h F := by
    ext i x
    show x ∈ (F.subspace i).map ((g * h : B.isometryGroup) : V ≃ₗ[K] V).toLinearMap ↔
      x ∈ ((F.subspace i).map (h : V ≃ₗ[K] V).toLinearMap).map (g : V ≃ₗ[K] V).toLinearMap
    rw [Submodule.mem_map_equiv, Submodule.mem_map_equiv, Submodule.mem_map_equiv]
    rfl

variable (hB : B.IsAlt)

/-- The form induced by `⟨,⟩` on `V_r^⊥ / V_r`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §0.5.
Catalogue: rt-con-cuspidal-vector-bundle-isotropic-flag-parabolic-class-symple. -/
def perpQuotientForm (F : IsotropicFlag B r) : LinearMap.BilinForm K
    (B.orthogonal (F.subspace (Fin.last r)) ⧸
      (F.subspace (Fin.last r)).comap (B.orthogonal (F.subspace (Fin.last r))).subtype) :=
  LinearMap.liftQ₂ _ _ (B.compl₁₂ (Submodule.subtype _) (Submodule.subtype _))
    (fun y hy ↦ LinearMap.mem_ker.2 (LinearMap.ext fun x ↦ x.2 y hy))
    (fun y hy ↦ LinearMap.mem_ker.2 (LinearMap.ext fun x ↦ hB.isRefl _ _ (x.2 y hy)))

/-- For `g ∈ Sp(V)` with `g V_r = V'_r`, the isometry `V_r^⊥/V_r → V'^⊥_r/V'_r`,
`x ↦ g x`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §0.5.
Catalogue: rt-con-cuspidal-vector-bundle-isotropic-flag-parabolic-class-symple. -/
def perpQuotientIsometry (g : B.isometryGroup) {F F' : IsotropicFlag B r}
    (hg : (F.subspace (Fin.last r)).map (g : V ≃ₗ[K] V).toLinearMap =
      F'.subspace (Fin.last r)) :
    (F.perpQuotientForm hB).IsometryEquiv (F'.perpQuotientForm hB) where
  toLinearEquiv := Submodule.Quotient.equiv _ _ ((g : V ≃ₗ[K] V).ofSubmodules _ _ (by
      rw [← hg]
      ext x
      simp only [Submodule.mem_map_equiv, LinearMap.BilinForm.mem_orthogonal_iff]
      constructor
      · intro h n hn
        rw [← LinearEquiv.apply_symm_apply (g : V ≃ₗ[K] V) x,
          ← LinearEquiv.apply_symm_apply (g : V ≃ₗ[K] V) n, g.2]
        exact h _ hn
      · intro h n hn
        rw [← g.2, LinearEquiv.apply_symm_apply]
        exact h _ (by simpa only [LinearEquiv.symm_apply_apply] using hn))) (by
      have key : ∀ v, v ∈ F'.subspace (Fin.last r) ↔
          (g : V ≃ₗ[K] V).symm v ∈ F.subspace (Fin.last r) := fun v ↦ by
        rw [← hg]
        exact Submodule.mem_map_equiv _
      ext y
      simp only [Submodule.mem_map_equiv, Submodule.mem_comap, Submodule.subtype_apply,
        LinearEquiv.ofSubmodules_symm_apply]
      exact (key _).symm)
  map_app' a b := by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    exact g.2 x y

/-- The fibre at `F` of the cuspidal bundle, `D_k(V_r^⊥/V_r)`, for `V_r^⊥/V_r` symplectic of
rank `k² + k` (`h`: nondegeneracy and the dimension are results of the source).
See more: Lusztig, *Hecke algebras with unequal parameters*, §0.5.
Catalogue: rt-con-cuspidal-vector-bundle-isotropic-flag-parabolic-class-symple. -/
abbrev cuspidalFibre [Finite K] {k : ℕ} (D : FunctorialUnipotentCuspidalModule.{u} K k)
    (F : IsotropicFlag B r) (h : (F.perpQuotientForm hB).IsSymplecticOfRank (k ^ 2 + k)) :
    Type u :=
  D.toFunctor.obj h.toSymplecticSpaceOfRank

/-- The `G^F`-equivariant structure of the bundle: for `g ∈ Sp(V)` with `g V_r = V'_r`, the map
`D_k(g)` from the fibre at `F` to the fibre at `F'`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §0.5.
Catalogue: rt-con-cuspidal-vector-bundle-isotropic-flag-parabolic-class-symple. -/
def cuspidalFibreMap [Finite K] {k : ℕ} (D : FunctorialUnipotentCuspidalModule.{u} K k)
    (g : B.isometryGroup) {F F' : IsotropicFlag B r}
    (hg : (F.subspace (Fin.last r)).map (g : V ≃ₗ[K] V).toLinearMap = F'.subspace (Fin.last r))
    (h : (F.perpQuotientForm hB).IsSymplecticOfRank (k ^ 2 + k))
    (h' : (F'.perpQuotientForm hB).IsSymplecticOfRank (k ^ 2 + k)) :
    F.cuspidalFibre hB D h ≃ₗ[ℂ] F'.cuspidalFibre hB D h' :=
  D.toFunctor.map (perpQuotientIsometry hB g hg)

/-- The fibre transport `E_F ≃ E_{g • F}` along `g ∈ Sp(V)`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §0.5.
Catalogue: rt-con-cuspidal-vector-bundle-isotropic-flag-parabolic-class-symple. -/
abbrev cuspidalFibreTransport [Finite K] {k : ℕ} (D : FunctorialUnipotentCuspidalModule.{u} K k)
    (g : B.isometryGroup) (F : IsotropicFlag B r)
    (h : (F.perpQuotientForm hB).IsSymplecticOfRank (k ^ 2 + k))
    (h' : ((g • F).perpQuotientForm hB).IsSymplecticOfRank (k ^ 2 + k)) :
    F.cuspidalFibre hB D h ≃ₗ[ℂ] (g • F).cuspidalFibre hB D h' :=
  cuspidalFibreMap hB D g rfl h h'

end IsotropicFlag

/-- The data `(G, F)` of §0.2: a connected reductive group `G` over an algebraic closure `k` of the
field with `p` elements, with an `F_q`-structure, and its Frobenius map `F`. The finite group `G^F`
is `HopfAlgebra.fixedPointSubgroup D.frobenius`. A splitting of `G`, which exists as `k` is
algebraically closed, is part of the data, but the notions below do not depend on it.
See more: Lusztig, *Hecke algebras with unequal parameters*, §0.2.
Catalogue: rt-def-unipotent-cuspidal-representation. -/
structure FiniteReductiveData (k H : Type u) (ι X Y : Type*) [Field k] [IsAlgClosed k] [CommRing H]
    [HopfAlgebra k H] [Finite ι] [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ X]
    [Module.Finite ℤ Y] extends HopfAlgebra.ReductiveGroupWithFrobenius k H ι X Y where
  /-- `k` is algebraic over its prime field. -/
  isIntegral : Algebra.IsIntegral ℤ k

section FiniteReductive

open HopfAlgebra HopfAlgebra.IsOppositeBorelPair

variable {k H : Type u} {ι X Y : Type*} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Finite ι] [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ X] [Module.Finite ℤ Y]

/-- `P` is an `F`-stable parabolic subgroup of `G`: it contains a Borel subgroup. (Parabolic
subgroups are connected, and `G` is one of them.) A closed subgroup is given by its ideal, so that a
larger subgroup has a smaller ideal, and it is `F`-stable if `F^*` takes the ideal into itself.
See more: Lusztig, *Hecke algebras with unequal parameters*, §0.2.
Catalogue: rt-def-unipotent-cuspidal-representation. -/
def ComplementaryLemmas.IsStableParabolic (D : FiniteReductiveData k H ι X Y) (P : Ideal H) : Prop :=
  IsSmoothConnected k P ∧ (∃ B, IsBorel k B ∧ P ≤ B) ∧ P ≤ P.comap D.frobenius

namespace FiniteReductiveData

variable (D : FiniteReductiveData k H ι X Y)

/-- The `F`-stable maximal tori `T` of `G`, by their ideals.
See more: Lusztig, *Hecke algebras with unequal parameters*, §0.2.
Catalogue: rt-def-unipotent-cuspidal-representation. -/
def maximalTori : Set (Ideal H) :=
  {T | Minimal (IsTorus k) T ∧ T ≤ T.comap D.frobenius}

/-- `t ∈ G^F` is a regular element of `T^F`: `T` is the one maximal torus of `G` that contains `t`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §0.2.
Catalogue: rt-def-unipotent-cuspidal-representation. -/
def IsRegular (T : Ideal H) (t : fixedPointSubgroup D.frobenius) : Prop :=
  (∀ a ∈ T, t.1.val.ofConv a = 0) ∧
    ∀ T' : Ideal H, Minimal (IsTorus k) T' → (∀ a ∈ T', t.1.val.ofConv a = 0) → T' = T

/-- The proper `F`-stable parabolic subgroups `P` of `G`, by their ideals.
See more: Lusztig, *Hecke algebras with unequal parameters*, §0.2.
Catalogue: rt-def-unipotent-cuspidal-representation. -/
def properParabolics : Set (Ideal H) :=
  {P | ComplementaryLemmas.IsStableParabolic D P ∧ P ≠ ⊥}

/-- `E` is unipotent cuspidal: irreducible, `tr(t, E) = c_T ∈ ℤ` on the regular `t ∈ T^F`, and
`c_T = 0` when `T` lies in a proper `F`-stable parabolic. `E` is finite-dimensional, as in the
source (`G^F` finite): otherwise `tr` is `0` and the trace clauses would be vacuous.

The source gives this definition only for `q` sufficiently large, with no bound, and refers to
Deligne and Lusztig for the notion in general. Here `q` is any power of `p`, and for small `q` the
condition is weaker than theirs: every irreducible representation of `GL₂(F₂)` satisfies it.
See more: Lusztig, *Hecke algebras with unequal parameters*, §0.2.
Catalogue: rt-def-unipotent-cuspidal-representation. -/
def IsUnipotentCuspidal {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (ρ : Representation ℂ (fixedPointSubgroup D.frobenius) E) : Prop :=
  ρ.IsIrreducible ∧
  (∀ T ∈ D.maximalTori, ∃ c : ℤ, ∀ t, D.IsRegular T t →
    LinearMap.trace ℂ E (ρ t) = c) ∧
  ∀ T ∈ D.maximalTori, (∃ P ∈ D.properParabolics, P ≤ T) →
    ∀ t, D.IsRegular T t → LinearMap.trace ℂ E (ρ t) = 0

/-- `U(J)`: the isomorphism classes of unipotent cuspidal representations of `G_J(F_q) = G^F`, for
`q` sufficiently large.
See more: Lusztig, *Hecke algebras with unequal parameters*, §26.1, unnumbered.
Catalogue: rt-def-u-set-unipotent-cuspidal-representations-attached-j. -/
def unipotentCuspidalClasses :
    Set (Quotient (CategoryTheory.isIsomorphicSetoid
      (FDRep ℂ (fixedPointSubgroup D.frobenius)))) :=
  {X | ∃ E : FDRep ℂ (fixedPointSubgroup D.frobenius), Quotient.mk _ E = X ∧
    D.IsUnipotentCuspidal E.ρ}

end FiniteReductiveData

/-- The map `L → L_ad = L/Z_L ⊆ M = N_L/Z_L`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §27.1, unnumbered.
Catalogue: rt-con-m-f-module-structure-e-p0-extending-cuspidal-module. -/
def Subgroup.toNormalizerModCenter {G : Type*} [Group G] (L : Subgroup G) :
    L →* L.NormalizerModCenter :=
  (QuotientGroup.mk' L.centerInNormalizer).comp (Subgroup.inclusion L.le_normalizer)

namespace ComplementaryLemmas

/-- `M^F` for `M = N_L/Z_L` and a subgroup `L` with `F(L) = L`: the classes `m` of the `n ∈ N_L`
for which `F(n)` is again in `m`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §27.1, unnumbered.
Catalogue: rt-con-m-f-module-structure-e-p0-extending-cuspidal-module. -/
def fixedNormalizerModCenter {G : Type*} [Group G] (F : G →* G) (L : Subgroup G) :
    Subgroup L.NormalizerModCenter where
  carrier := {m | ∃ n n' : Subgroup.normalizer (L : Set G), (n' : G) = F n ∧
    (n : L.NormalizerModCenter) = m ∧ (n' : L.NormalizerModCenter) = m}
  one_mem' := ⟨1, 1, by rw [Subgroup.coe_one, map_one], rfl, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨n, n', h, rfl, h'⟩ ⟨m, m', g, rfl, g'⟩
    exact ⟨n * m, n' * m', by rw [Subgroup.coe_mul, h, g, ← map_mul, Subgroup.coe_mul], rfl,
      by rw [QuotientGroup.mk_mul, h', g']⟩
  inv_mem' := by
    rintro _ ⟨n, n', h, rfl, h'⟩
    exact ⟨n⁻¹, n'⁻¹, by rw [Subgroup.coe_inv, h, ← map_inv, Subgroup.coe_inv], rfl,
      by rw [QuotientGroup.mk_inv, h']⟩

/-- An `F`-stable parabolic subgroup `P₀` of `G`, its unipotent radical `U`, and an `F`-stable Levi
subgroup `L` of `P₀`, that is, a complement of `U`: `P₀ = L U` and `L ∩ U = 1`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §27.1, unnumbered.
Catalogue: rt-con-m-f-module-structure-e-p0-extending-cuspidal-module. -/
structure StableLevi (D : FiniteReductiveData k H ι X Y) where
  /-- The parabolic subgroup `P₀`. -/
  parabolic : Ideal H
  /-- The unipotent radical `U` of `P₀`. -/
  radical : Ideal H
  /-- The Levi subgroup `L`. -/
  levi : Ideal H
  isStableParabolic : IsStableParabolic D parabolic
  isUnipotentRadicalOf : IsUnipotentRadicalOf k parabolic radical
  isSmoothConnected : IsSmoothConnected k levi
  le_comap : levi ≤ levi.comap D.frobenius
  sup_eq : pointsOn k levi ⊔ pointsOn k radical = pointsOn k parabolic
  inf_eq : pointsOn k levi ⊓ pointsOn k radical = ⊥

namespace StableLevi

variable {D : FiniteReductiveData k H ι X Y} (Q : StableLevi D)

/-- The finite group `P₀^F`. -/
abbrev fixedParabolic : Subgroup (Points k H k) :=
  pointsOn k Q.parabolic ⊓ fixedPointSubgroup D.frobenius

/-- The finite group `M^F`, `M = N_L/Z_L`. -/
abbrev fixedNormalizer : Subgroup (pointsOn k Q.levi).NormalizerModCenter :=
  fixedNormalizerModCenter (pointsEnd D.frobenius k) (pointsOn k Q.levi)

/-- The subgroup `L_ad^F` of `M^F`, `L_ad = L/Z_L`. -/
abbrev fixedAdjoint : Subgroup (pointsOn k Q.levi).NormalizerModCenter :=
  Q.fixedNormalizer ⊓ (pointsOn k Q.levi).toNormalizerModCenter.range

end StableLevi

end ComplementaryLemmas

/-- An `M^F`-module structure `ι : M^F → GL(E)` on `E = E_{P₀}` that extends the `L_ad^F`-module
structure `τ`, which extends the given `P₀^F`-module structure `σ` along `P₀^F → L_ad^F`.

The source says that `σ` has one extension `τ`; where `L_ad^F` is larger than the image of `P₀^F`,
this is so among unipotent modules only, and `τ` is therefore given here. Nor are `σ` and `τ` asked
to be unipotent cuspidal, from which the source has that `ι` exists.
See more: Lusztig, *Hecke algebras with unequal parameters*, §27.1, unnumbered.
Catalogue: rt-con-m-f-module-structure-e-p0-extending-cuspidal-module. -/
structure CuspidalModuleExtension {D : FiniteReductiveData k H ι X Y}
    (Q : ComplementaryLemmas.StableLevi D) {E : Type*} [AddCommGroup E] [Module ℂ E]
    (σ : Representation ℂ Q.fixedParabolic E) (τ : Representation ℂ Q.fixedAdjoint E) where
  /-- The `M^F`-module structure `ι`. -/
  toRep : Representation ℂ Q.fixedNormalizer E
  /-- `ι` extends `τ`. -/
  comp_eq : ∀ m : Q.fixedAdjoint, toRep ⟨m, m.2.1⟩ = τ m
  /-- `τ` extends `σ`: an element `l u` of `P₀^F`, `l ∈ L`, `u ∈ U`, acts as the class of `l`. -/
  adjoint_eq : ∀ (p : Q.fixedParabolic) (l : pointsOn k Q.levi) (u : pointsOn k Q.radical)
    (m : Q.fixedAdjoint), (p : Points k H k) = l * u →
      (m : (pointsOn k Q.levi).NormalizerModCenter) = (pointsOn k Q.levi).toNormalizerModCenter l →
        σ p = τ m

end FiniteReductive

variable {Γ : Type*} [Group Γ] (Ps : Set (Subgroup Γ)) (U : Subgroup Γ → Subgroup Γ)

/-- `Y₀`: the triples `(P, P', gU_P)`, `P, P' ∈ Ps^F`, `g P g⁻¹ = P'` (`U P = U_P^F`).
See more: Lusztig, *Hecke algebras with unequal parameters*, 27.7.
Catalogue: rt-con-variety-y-transporter-triples-convolution-algebra-b-function. -/
def transporterTriples : Set (Subgroup Γ × Subgroup Γ × Set Γ) :=
  {t | t.1 ∈ Ps ∧ t.2.1 ∈ Ps ∧
    ∃ g : Γ, t.2.2 = g • (U t.1 : Set Γ) ∧ MulAut.conj g • t.1 = t.2.1}

/-- The product on `B = {Y₀ → ℂ}`:
`(f ∗ f')(P, P', C) = (D/♯P̄^F) Σ f(P, P̃, g'U_P) f'(P̃, P', g''U_P̃)` over `P̃`, `g'U_P`,
`g''U_P̃` with `g''g' ∈ C`, here summed over elements (`♯P̄^F ♯U_P^F = ♯P^F`).
See more: Lusztig, *Hecke algebras with unequal parameters*, 27.7.
Catalogue: rt-con-variety-y-transporter-triples-convolution-algebra-b-function. -/
def transporterConvolution (D : ℕ) (f f' : transporterTriples Ps U → ℂ)
    (t : transporterTriples Ps U) : ℂ :=
  ∑ᶠ P ∈ Ps, ∑ᶠ (g' : Γ) (g'' : Γ) (_ : g'' * g' ∈ t.1.2.2),
    D / (Nat.card t.1.1 * Nat.card (U P)) *
      Function.extend Subtype.val f 0 (t.1.1, P, g' • (U t.1.1 : Set Γ)) *
      Function.extend Subtype.val f' 0 (P, t.1.2.1, g'' • (U P : Set Γ))
