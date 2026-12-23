import Canon.AlgebraicGeometry.RanSpace.Sheaf
import Mathlib.Analysis.Complex.Basic
import Mathlib.CategoryTheory.Functor.Currying
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

universe w v₁ u

noncomputable section

open CategoryTheory Limits Filter Topology

namespace Matrix

/-- `n₁ + ⋯ + n_m`, the sum of the first `m` parts of a composition `c = (n₁, …, n_k)`.
See more: frenkel-langlands-loop-groups, §5.6.5, unnumbered, prose (example for g = sl_n), p. 175.
See more: khovanov-functor-valued-tangles, §6.5, unnumbered, p. 68.
Catalogue: rt-con-partial-flag-variety-2. -/
def partialSum {k : ℕ} (c : Fin k → ℕ) (m : ℕ) : ℕ := ∑ l : Fin k, if (l : ℕ) < m then c l else 0

/-- The block (from `0`) of an index `i` for `c`: the number of `m` with `n₁ + ⋯ + n_{m+1} ≤ i`.
See more: frenkel-langlands-loop-groups, §5.6.5, unnumbered, prose (example for g = sl_n), p. 175.
See more: khovanov-functor-valued-tangles, §6.5, unnumbered, p. 68.
Catalogue: rt-con-partial-flag-variety-2. -/
def blockIndex {k : ℕ} (c : Fin k → ℕ) (i : ℕ) : ℕ :=
  (Finset.univ.filter fun m : Fin k => partialSum c (m + 1) ≤ i).card

/-- The invertible matrices that are block upper triangular for `b` (`b j < b i → g i j = 0`).
See more: frenkel-langlands-loop-groups, §5.6.5, unnumbered, prose (example for g = sl_n), p. 175.
See more: simpson-moduli-ii, §11, p. 71, prose.
Catalogue: rt-con-partial-flag-variety-2,
rt-con-parabolic-subgroups-p-k-stratification-reducible-representat. -/
def GeneralLinearGroup.blockTriangular {n α : Type*} [Fintype n] [DecidableEq n] [LinearOrder α]
    (K : Type*) [CommRing K] (b : n → α) : Subgroup (GeneralLinearGroup n K) where
  carrier := {g | (g : Matrix n n K).BlockTriangular b}
  mul_mem' {g h} hg hh := by
    show BlockTriangular ((g * h : GeneralLinearGroup n K) : Matrix n n K) b
    rw [Units.val_mul]; exact hg.mul hh
  one_mem' := by
    show BlockTriangular ((1 : GeneralLinearGroup n K) : Matrix n n K) b
    rw [Units.val_one]; exact blockTriangular_one
  inv_mem' {g} hg := by
    show BlockTriangular ((g⁻¹ : GeneralLinearGroup n K) : Matrix n n K) b
    rw [coe_units_inv]; exact blockTriangular_inv_of_blockTriangular hg

/-- The standard lower parabolic of `SL_n`, `n = n₁ + ⋯ + n_k`: block lower triangular matrices
with diagonal blocks of sizes `n₁, …, n_k` (`k = 1`: all of `SL_n`; all `nᵢ = 1`: the Borel).
See more: frenkel-langlands-loop-groups, §5.6.5, unnumbered, prose (example for g = sl_n), p. 175.
See more: khovanov-functor-valued-tangles, §6.5, unnumbered, p. 68.
Catalogue: rt-con-partial-flag-variety-2. -/
def SpecialLinearGroup.lowerParabolic (K : Type*) [CommRing K] {k : ℕ} (c : Fin k → ℕ) :
    Subgroup (SpecialLinearGroup (Fin (∑ i, c i)) K) :=
  (GeneralLinearGroup.blockTriangular K fun i : Fin (∑ i, c i) =>
    OrderDual.toDual (blockIndex c i)).comap SpecialLinearGroup.toGL

/-- Simpson's `P_k ⊆ GL_n`: block upper triangular, diagonal blocks of sizes `k` and `n - k`.
See more: simpson-moduli-ii, §11, p. 71, prose.
Catalogue: rt-con-parabolic-subgroups-p-k-stratification-reducible-representat. -/
def GeneralLinearGroup.twoBlockParabolic (K : Type*) [CommRing K] (n k : ℕ) :
    Subgroup (GeneralLinearGroup (Fin n) K) :=
  blockTriangular K fun i : Fin n => decide (k ≤ (i : ℕ))

/-- The Grassmannian `G_k = GL_n / P_k` of `k`-planes, as the coset space.
See more: simpson-moduli-ii, §11, p. 71, prose.
Catalogue: rt-con-parabolic-subgroups-p-k-stratification-reducible-representat. -/
abbrev GeneralLinearGroup.Grassmannian (K : Type*) [CommRing K] (n k : ℕ) :=
  GeneralLinearGroup (Fin n) K ⧸ twoBlockParabolic K n k

/-- `σ̃(y, ρ) = σ(y) ρ σ(y)⁻¹ : Γ → GL_n` for `ρ : Γ → P_k` (`Γ = π₁(X, x)`), `σ(y)` a lift of `y`.
See more: simpson-moduli-ii, §11, p. 71, prose.
Catalogue: rt-con-parabolic-subgroups-p-k-stratification-reducible-representat. -/
def GeneralLinearGroup.conjugateRep {K : Type*} [CommRing K] {n k : ℕ} {Γ : Type*} [Group Γ]
    (y : Grassmannian K n k) (ρ : Γ →* twoBlockParabolic K n k) :
    Γ →* GeneralLinearGroup (Fin n) K :=
  (MulAut.conj (Quotient.out y)).toMonoidHom.comp ((twoBlockParabolic K n k).subtype.comp ρ)

/-- `R_B^red`: the `ρ : Γ → GL_n` with an invariant subspace `0 ≠ W ≠ Kⁿ`.
See more: simpson-moduli-ii, §11, p. 71, prose.
Catalogue: rt-con-parabolic-subgroups-p-k-stratification-reducible-representat. -/
def GeneralLinearGroup.reducibleLocus (K : Type*) [Field K] (n : ℕ) (Γ : Type*) [Group Γ] :
    Set (Γ →* GeneralLinearGroup (Fin n) K) :=
  {ρ | ∃ W : Submodule K (Fin n → K), W ≠ ⊥ ∧ W ≠ ⊤ ∧
    ∀ γ, ∀ v ∈ W, mulVec (ρ γ : Matrix (Fin n) (Fin n) K) v ∈ W}

end Matrix

/-- The partial flags `0 = V₀ ⊆ V₁ ⊆ ⋯ ⊆ V_k = Kⁿ`, `dim V_m = n₁ + ⋯ + n_m`, `n = Σ nᵢ`.
See more: frenkel-langlands-loop-groups, §5.6.5, unnumbered, prose (example for g = sl_n), p. 175.
See more: khovanov-functor-valued-tangles, §6.5, unnumbered, p. 68.
Catalogue: rt-con-partial-flag-variety-2. -/
def Module.PartialFlag (K : Type*) [Field K] {k : ℕ} (c : Fin k → ℕ) : Type _ :=
  {V : Fin (k + 1) → Submodule K (Fin (∑ i, c i) → K) //
    Monotone V ∧ ∀ m, Module.finrank K (V m) = Matrix.partialSum c m}

/-- Strata `S` compatible with `A`: a stratum meeting some `a ∈ A` lies in `a`.
See more: nadler-zaslow-constructible-fukaya, §3.2.2, unnumbered, p. 12.
Catalogue: rt-def-compatible-stratification. -/
def Set.StrataCompatible {M : Type*} (S A : Set (Set M)) : Prop :=
  ∀ s ∈ S, ∀ a ∈ A, (s ∩ a).Nonempty → s ⊆ a

/-- A `ℂˣ`-equivariant principal `G`-bundle `π : P → ℂ` (`ℂˣ` scaling `ℂ`), `G` a topological group
and `P` Hausdorff: actions commuting, `G` preserving, `ℂˣ` scaling `π`, `G` free and transitive on
fibres, `π` onto, all maps continuous, and a `G`-equivariant trivialisation `P ≃ₜ G × ℂ` over `ℂ`
(a principal bundle on `ℂ` is trivial; the `ℂˣ`-action need not be the product one).
See more: ginzburg-perverse-loop-group, §7.3, unnumbered (p. 79-80, prose), p. 79.
Catalogue: rt-con-parabolic-q-unipotent-radical-limit-homomorphism-attached-c-. -/
structure Bundle.LineEquivariantTorsor (G P : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MulAction G P] [MulAction ℂˣ P] [SMulCommClass G ℂˣ P]
    [TopologicalSpace P] [T2Space P] where
  /-- The projection `π`. -/ proj : P → ℂ
  continuous_proj : Continuous proj
  surjective_proj : Function.Surjective proj
  proj_smul (g : G) (p : P) : proj (g • p) = proj p
  proj_units (t : ℂˣ) (p : P) : proj (t • p) = t * proj p
  torsor (p q : P) : proj p = proj q → ∃! g : G, g • p = q
  continuous_smul (g : G) : Continuous fun p : P => g • p
  continuous_units : Continuous fun x : ℂˣ × P => x.1 • x.2
  /-- The `G`-equivariant trivialisation `P ≃ₜ G × ℂ` over `ℂ`. -/ triv : P ≃ₜ G × ℂ
  triv_snd (p : P) : (triv p).2 = proj p
  triv_smul (g : G) (p : P) : triv (g • p) = (g * (triv p).1, (triv p).2)

namespace Bundle.LineEquivariantTorsor

variable {G P : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MulAction G P]
  [MulAction ℂˣ P] [SMulCommClass G ℂˣ P] [TopologicalSpace P] [T2Space P]
  (E : LineEquivariantTorsor G P)

/-- The action of `g ∈ G` on the fibre `P_t`.
See more: ginzburg-perverse-loop-group, §7.3, unnumbered (p. 79-80, prose), p. 79.
Catalogue: rt-con-parabolic-q-unipotent-radical-limit-homomorphism-attached-c-. -/
def smulFibre {t : ℂ} (g : G) (p : E.proj ⁻¹' {t}) : E.proj ⁻¹' {t} :=
  ⟨g • p.1, by rw [Set.mem_preimage, E.proj_smul]; exact p.2⟩

/-- `Aut(P_t)`: the `G`-equivariant permutations of the fibre `P_t`.
See more: ginzburg-perverse-loop-group, §7.3, unnumbered (p. 79-80, prose), p. 79.
Catalogue: rt-con-parabolic-q-unipotent-radical-limit-homomorphism-attached-c-. -/
def Aut (t : ℂ) : Subgroup (Equiv.Perm (E.proj ⁻¹' {t})) where
  carrier := {f | ∀ g p, f (E.smulFibre g p) = E.smulFibre g (f p)}
  one_mem' _ _ := rfl
  mul_mem' {f f'} hf hf' g p := by
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hf' g p, hf g (f' p)]
  inv_mem' {f} hf g p := by
    rw [Equiv.Perm.inv_eq_iff_eq, hf g (f⁻¹ p), ← Equiv.Perm.mul_apply, mul_inv_cancel,
      Equiv.Perm.one_apply]

/-- `τ : ℂˣ → Aut(P₀)`, the action of `ℂˣ` on the stable fibre `P₀`.
See more: ginzburg-perverse-loop-group, §7.3, unnumbered (p. 79-80, prose), p. 79.
Catalogue: rt-con-parabolic-q-unipotent-radical-limit-homomorphism-attached-c-. -/
def tau : ℂˣ →* E.Aut 0 where
  toFun t := ⟨⟨fun p => ⟨t • p.1, by rw [Set.mem_preimage, E.proj_units, p.2, mul_zero]; rfl⟩,
    fun p => ⟨t⁻¹ • p.1, by rw [Set.mem_preimage, E.proj_units, p.2, mul_zero]; rfl⟩,
    fun p => Subtype.ext (inv_smul_smul t p.1), fun p => Subtype.ext (smul_inv_smul t p.1)⟩,
    fun g p => Subtype.ext (smul_comm g t p.1).symm⟩
  map_one' := Subtype.ext (Equiv.ext fun p => Subtype.ext (one_smul _ p.1))
  map_mul' s t := Subtype.ext (Equiv.ext fun p => Subtype.ext (mul_smul s t p.1))

/-- `g_t(q) = t • g(t⁻¹ • q)` for `g ∈ Aut(P₁)` and `q ∈ P_t`, `t = π(q) ≠ 0`.
See more: ginzburg-perverse-loop-group, §7.3, unnumbered (p. 79-80, prose), p. 79.
Catalogue: rt-con-parabolic-q-unipotent-radical-limit-homomorphism-attached-c-. -/
def transport (g : E.Aut 1) (q : {q : P // E.proj q ≠ 0}) : P :=
  Units.mk0 _ q.2 • ((g : Equiv.Perm (E.proj ⁻¹' {1})) ⟨(Units.mk0 _ q.2)⁻¹ • q.1, by
    rw [Set.mem_preimage, E.proj_units, Units.val_inv_eq_inv_val, Units.val_mk0,
      inv_mul_cancel₀ q.2]; rfl⟩ : P)

/-- `g₀ ∈ Aut(P₀)` is a limit of `g_t` as `t → 0`: `g_t(q) → g₀(p)` as `q → p ∈ P₀` off `P₀`.
See more: ginzburg-perverse-loop-group, §7.3, unnumbered (p. 79-80, prose), p. 79.
Catalogue: rt-con-parabolic-q-unipotent-radical-limit-homomorphism-attached-c-. -/
def IsTransportLimit (g : E.Aut 1) (g₀ : E.Aut 0) : Prop :=
  ∀ p : E.proj ⁻¹' {0}, Tendsto (E.transport g) (comap Subtype.val (𝓝 p.1))
    (𝓝 ((g₀ : Equiv.Perm (E.proj ⁻¹' {0})) p : P))

/-- `Q ⊆ Aut(P₁)`: the subgroup of `g` with a limit `g₀ ∈ Aut(P₀)`, `g_t(q) → g₀(p)` as
`q → p ∈ P₀`.
See more: ginzburg-perverse-loop-group, §7.3, unnumbered (p. 79-80, prose), p. 79.
Catalogue: rt-con-parabolic-q-unipotent-radical-limit-homomorphism-attached-c-. -/
def parabolic : Subgroup (E.Aut 1) where
  carrier := {g | ∃ g₀ : E.Aut 0, E.IsTransportLimit g g₀}
  one_mem' := ⟨1, fun _ => by
    rw [show E.transport 1 = Subtype.val from funext fun q => smul_inv_smul (Units.mk0 _ q.2) q.1]
    exact tendsto_comap⟩
  mul_mem' := by
    rintro g h ⟨g₀, hg⟩ ⟨h₀, hh⟩
    have hpt : ∀ (g : E.Aut 1) (q : {q : P // E.proj q ≠ 0}),
        E.proj (E.transport g q) = E.proj q := fun g q => by
      have h1 : ∀ x : E.proj ⁻¹' {1}, E.proj x = 1 := fun x => x.2
      rw [transport, E.proj_units, Units.val_mk0, h1, mul_one]
    have hte : ∀ (g : E.Aut 1) (q : {q : P // E.proj q ≠ 0}) (u : ℂˣ) (hu : (u : ℂ) = E.proj q)
        (hq : u⁻¹ • q.1 ∈ E.proj ⁻¹' {1}),
        E.transport g q = u • ((g : Equiv.Perm (E.proj ⁻¹' {1})) ⟨u⁻¹ • q.1, hq⟩ : P) :=
      fun g q u hu _ => by obtain rfl : u = Units.mk0 _ q.2 := Units.ext hu; rfl
    have htm : ∀ (q : {q : P // E.proj q ≠ 0}) (hq : E.proj (E.transport h q) ≠ 0),
        E.transport (g * h) q = E.transport g ⟨E.transport h q, hq⟩ := fun q hq => by
      rw [hte g _ (Units.mk0 _ q.2) (by rw [Units.val_mk0, hpt])
        (by rw [Set.mem_preimage, E.proj_units, hpt, Units.val_inv_eq_inv_val,
          Units.val_mk0, inv_mul_cancel₀ q.2]; rfl)]
      change Units.mk0 _ q.2 • ((g : Equiv.Perm (E.proj ⁻¹' {1})) ((h : Equiv.Perm _) _) : P) = _
      congr 3
      exact Subtype.ext (inv_smul_smul _ _).symm
    refine ⟨g₀ * h₀, fun p => ?_⟩
    have hq : ∀ q, E.proj (E.transport h q) ≠ 0 := fun q => by rw [hpt]; exact q.2
    rw [show E.transport (g * h) = fun q => E.transport g ⟨E.transport h q, hq q⟩ from
      funext fun q => htm q (hq q)]
    exact (hg ((h₀ : Equiv.Perm (E.proj ⁻¹' {0})) p)).comp (tendsto_comap_iff.2 (hh p))
  inv_mem' := by
    rintro g ⟨g₀, hg⟩
    have hpt : ∀ (g : E.Aut 1) (q : {q : P // E.proj q ≠ 0}),
        E.proj (E.transport g q) = E.proj q := fun g q => by
      have h1 : ∀ x : E.proj ⁻¹' {1}, E.proj x = 1 := fun x => x.2
      rw [transport, E.proj_units, Units.val_mk0, h1, mul_one]
    have hte : ∀ (g : E.Aut 1) (q : {q : P // E.proj q ≠ 0}) (u : ℂˣ) (hu : (u : ℂ) = E.proj q)
        (hq : u⁻¹ • q.1 ∈ E.proj ⁻¹' {1}),
        E.transport g q = u • ((g : Equiv.Perm (E.proj ⁻¹' {1})) ⟨u⁻¹ • q.1, hq⟩ : P) :=
      fun g q u hu _ => by obtain rfl : u = Units.mk0 _ q.2 := Units.ext hu; rfl
    have htm : ∀ (g h : E.Aut 1) (q : {q : P // E.proj q ≠ 0})
        (hq : E.proj (E.transport h q) ≠ 0),
        E.transport (g * h) q = E.transport g ⟨E.transport h q, hq⟩ := fun g h q hq => by
      rw [hte g _ (Units.mk0 _ q.2) (by rw [Units.val_mk0, hpt])
        (by rw [Set.mem_preimage, E.proj_units, hpt, Units.val_inv_eq_inv_val,
          Units.val_mk0, inv_mul_cancel₀ q.2]; rfl)]
      change Units.mk0 _ q.2 • ((g : Equiv.Perm (E.proj ⁻¹' {1})) ((h : Equiv.Perm _) _) : P) = _
      congr 3
      exact Subtype.ext (inv_smul_smul _ _).symm
    have ht1 : ∀ q : {q : P // E.proj q ≠ 0}, E.transport 1 q = q.1 :=
      fun q => smul_inv_smul (Units.mk0 _ q.2) q.1
    have hts : ∀ (a : G) (q : P) (hq : E.proj q ≠ 0) (haq : E.proj (a • q) ≠ 0),
        E.transport g ⟨a • q, haq⟩ = a • E.transport g ⟨q, hq⟩ := fun a q hq haq => by
      have hq1 : (Units.mk0 _ hq)⁻¹ • q ∈ E.proj ⁻¹' {1} := by
        rw [Set.mem_preimage, E.proj_units, Units.val_inv_eq_inv_val, Units.val_mk0,
          inv_mul_cancel₀ hq]; rfl
      rw [hte g _ (Units.mk0 _ hq) (by rw [Units.val_mk0, E.proj_smul])
        (by rw [← smul_comm a]; exact (E.smulFibre a ⟨_, hq1⟩).2)]
      have e : (⟨(Units.mk0 _ hq)⁻¹ • a • q, by rw [← smul_comm a]; exact
          (E.smulFibre a ⟨_, hq1⟩).2⟩ : E.proj ⁻¹' {1}) = E.smulFibre a ⟨_, hq1⟩ :=
        Subtype.ext (smul_comm a _ q).symm
      rw [e, g.2 a]
      exact (smul_comm a (Units.mk0 _ hq) _).symm
    refine ⟨g₀⁻¹, fun p => ?_⟩
    obtain ⟨σ, hσ⟩ : ∃ σ : ℂ → P, σ = fun z => E.triv.symm (1, z) := ⟨_, rfl⟩
    have hσc : Continuous σ := hσ ▸ E.triv.symm.continuous.comp (continuous_const.prodMk
      continuous_id)
    have hpσ : ∀ z, E.proj (σ z) = z := fun z => by
      rw [← E.triv_snd, hσ, Homeomorph.apply_symm_apply]
    have hnf : ∀ x : P, (E.triv x).1 • σ (E.proj x) = x := fun x => E.triv.injective (by
      rw [E.triv_smul, hσ, Homeomorph.apply_symm_apply, mul_one, ← E.triv_snd])
    have hsc : Continuous fun ax : G × P => ax.1 • ax.2 := by
      have e : (fun ax : G × P => ax.1 • ax.2) =
          fun ax => E.triv.symm (ax.1 * (E.triv ax.2).1, (E.triv ax.2).2) :=
        funext fun ax => E.triv.injective (by rw [E.triv_smul, Homeomorph.apply_symm_apply])
      rw [e]
      have h2 : Continuous fun ax : G × P => E.triv ax.2 := E.triv.continuous.comp continuous_snd
      exact E.triv.symm.continuous.comp ((continuous_fst.mul h2.fst).prodMk h2.snd)
    have hU : ∀ q : {q : P // E.proj q ≠ 0}, E.proj (σ (E.proj q)) ≠ 0 := fun q => by
      rw [hpσ]; exact q.2
    have hp0 : σ 0 ∈ E.proj ⁻¹' {0} := hpσ 0
    obtain ⟨α, hαd⟩ : ∃ α : {q : P // E.proj q ≠ 0} → G,
        α = fun q : {q : P // E.proj q ≠ 0} => (E.triv (E.transport g ⟨σ (E.proj q), hU q⟩)).1 :=
        ⟨_, rfl⟩
    obtain ⟨α₀, hα₀d⟩ : ∃ α₀ : G,
        α₀ = (E.triv ((g₀ : Equiv.Perm (E.proj ⁻¹' {0})) ⟨σ 0, hp0⟩ : P)).1 := ⟨_, rfl⟩
    have hα : ∀ q : {q : P // E.proj q ≠ 0},
        E.transport g ⟨σ (E.proj q), hU q⟩ = α q • σ (E.proj q) := fun q => by
      conv_lhs => rw [← hnf (E.transport g _)]
      rw [hpt, hpσ, hαd]
    have hα₀ : ((g₀ : Equiv.Perm (E.proj ⁻¹' {0})) ⟨σ 0, hp0⟩ : P) = α₀ • σ 0 := by
      conv_lhs => rw [← hnf ((g₀ : Equiv.Perm (E.proj ⁻¹' {0})) ⟨σ 0, hp0⟩ : P)]
      rw [show E.proj ((g₀ : Equiv.Perm (E.proj ⁻¹' {0})) ⟨σ 0, hp0⟩ : P) = 0 from
        ((g₀ : Equiv.Perm (E.proj ⁻¹' {0})) ⟨σ 0, hp0⟩).2, hα₀d]
    have key : ∀ q : {q : P // E.proj q ≠ 0},
        E.transport g⁻¹ q = (E.triv q.1).1 • (α q)⁻¹ • σ (E.proj q) := by
      intro q
      have hb : E.proj ((α q)⁻¹ • σ (E.proj q)) ≠ 0 := by rw [E.proj_smul]; exact hU q
      have hy : E.proj ((E.triv q.1).1 • (α q)⁻¹ • σ (E.proj q)) ≠ 0 := by
        rw [E.proj_smul]; exact hb
      have hT : E.transport g ⟨_, hy⟩ = q.1 := by
        rw [hts _ _ hb, hts _ _ (hU q), hα, smul_smul (α q)⁻¹, inv_mul_cancel, one_smul, hnf]
      have hTy : E.proj (E.transport g ⟨_, hy⟩) ≠ 0 := by rw [hpt]; exact hy
      calc E.transport g⁻¹ q = E.transport g⁻¹ ⟨E.transport g ⟨_, hy⟩, hTy⟩ := by
            congr 1; exact Subtype.ext hT.symm
        _ = E.transport (g⁻¹ * g) ⟨_, hy⟩ := (htm _ _ _ _).symm
        _ = _ := by rw [inv_mul_cancel, ht1]
    have hz : (E.triv p.1).1 • α₀⁻¹ • σ 0 ∈ E.proj ⁻¹' {0} := by
      rw [Set.mem_preimage, E.proj_smul, E.proj_smul, hpσ]; rfl
    have key0 : ((g₀⁻¹ : E.Aut 0) : Equiv.Perm (E.proj ⁻¹' {0})) p = ⟨_, hz⟩ := by
      rw [Subgroup.coe_inv, Equiv.Perm.inv_eq_iff_eq]
      refine Subtype.ext ?_
      rw [show (⟨_, hz⟩ : E.proj ⁻¹' {0}) = E.smulFibre ((E.triv p.1).1 * α₀⁻¹) ⟨σ 0, hp0⟩ from
        Subtype.ext (mul_smul _ _ _).symm, g₀.2]
      change p.1 = ((E.triv p.1).1 * α₀⁻¹) • ((g₀ : Equiv.Perm (E.proj ⁻¹' {0})) ⟨σ 0, hp0⟩ : P)
      rw [hα₀, smul_smul, inv_mul_cancel_right,
        show σ 0 = σ (E.proj p.1) from congrArg σ p.2.symm, hnf]
    rw [key0, show E.transport g⁻¹ = fun q => (E.triv q.1).1 • (α q)⁻¹ • σ (E.proj q) from
      funext key]
    have hσq : Tendsto (fun q : {q : P // E.proj q ≠ 0} => σ (E.proj q))
        (comap Subtype.val (𝓝 p.1)) (𝓝 (σ 0)) := by
      rw [show σ 0 = σ (E.proj p.1) from congrArg σ p.2.symm]
      exact ((hσc.comp E.continuous_proj).tendsto _).comp tendsto_comap
    have h1 : Tendsto (fun q : {q : P // E.proj q ≠ 0} => (E.triv q.1).1)
        (comap Subtype.val (𝓝 p.1)) (𝓝 (E.triv p.1).1) :=
      (E.triv.continuous.fst.tendsto _).comp tendsto_comap
    have h2 : Tendsto α (comap Subtype.val (𝓝 p.1)) (𝓝 α₀) := by
      rw [hαd, hα₀d]
      exact (E.triv.continuous.fst.tendsto _).comp
        ((hg ⟨σ 0, hp0⟩).comp ((tendsto_comap_iff (f := fun q : {q : P // E.proj q ≠ 0} =>
          (⟨σ (E.proj q), hU q⟩ : {q : P // E.proj q ≠ 0}))).2 hσq))
    exact (hsc.tendsto _).comp (h1.prodMk_nhds ((hsc.tendsto _).comp (h2.inv.prodMk_nhds hσq)))

/-- `lim : Q → Aut(P₀)`, `g ↦ g₀`, a homomorphism (the limit is unique as `P` is Hausdorff).
See more: ginzburg-perverse-loop-group, §7.3, unnumbered (p. 79-80, prose), p. 79.
Catalogue: rt-con-parabolic-q-unipotent-radical-limit-homomorphism-attached-c-. -/
def lim : E.parabolic →* E.Aut 0 where
  toFun g := Classical.epsilon (E.IsTransportLimit g)
  map_one' := by
    have huniq : ∀ {g : E.Aut 1} {a b : E.Aut 0}, E.IsTransportLimit g a →
        E.IsTransportLimit g b → a = b := fun {g a b} ha hb => by
      refine Subtype.ext (Equiv.ext fun p => Subtype.ext ?_)
      have hp : E.triv.symm ((E.triv p.1).1, 0) = p.1 :=
        E.triv.symm_apply_eq.2 (Prod.ext rfl ((E.triv_snd p.1).trans p.2).symm)
      have hcl : p.1 ∈ closure {q : P | E.proj q ≠ 0} := by
        rw [← hp]
        refine map_mem_closure (f := fun z : ℂ => E.triv.symm ((E.triv p.1).1, z))
          (E.triv.symm.continuous.comp (continuous_const.prodMk continuous_id))
          (by rw [closure_compl_singleton]; trivial : (0 : ℂ) ∈ closure {0}ᶜ) fun z hz => ?_
        rw [Set.mem_ofPred_eq, ← E.triv_snd, Homeomorph.apply_symm_apply]
        exact hz
      have hne : (comap (Subtype.val : {q : P // E.proj q ≠ 0} → P) (𝓝 p.1)).NeBot :=
        mem_closure_iff_comap_neBot.1 hcl
      exact tendsto_nhds_unique (ha p) (hb p)
    have h1 : E.IsTransportLimit 1 1 := fun _ => by
      rw [show E.transport 1 = Subtype.val from funext fun q => smul_inv_smul (Units.mk0 _ q.2) q.1]
      exact tendsto_comap
    exact huniq (Classical.epsilon_spec ⟨1, h1⟩) h1
  map_mul' g h := by
    have huniq : ∀ {g : E.Aut 1} {a b : E.Aut 0}, E.IsTransportLimit g a →
        E.IsTransportLimit g b → a = b := fun {g a b} ha hb => by
      refine Subtype.ext (Equiv.ext fun p => Subtype.ext ?_)
      have hp : E.triv.symm ((E.triv p.1).1, 0) = p.1 :=
        E.triv.symm_apply_eq.2 (Prod.ext rfl ((E.triv_snd p.1).trans p.2).symm)
      have hcl : p.1 ∈ closure {q : P | E.proj q ≠ 0} := by
        rw [← hp]
        refine map_mem_closure (f := fun z : ℂ => E.triv.symm ((E.triv p.1).1, z))
          (E.triv.symm.continuous.comp (continuous_const.prodMk continuous_id))
          (by rw [closure_compl_singleton]; trivial : (0 : ℂ) ∈ closure {0}ᶜ) fun z hz => ?_
        rw [Set.mem_ofPred_eq, ← E.triv_snd, Homeomorph.apply_symm_apply]
        exact hz
      have hne : (comap (Subtype.val : {q : P // E.proj q ≠ 0} → P) (𝓝 p.1)).NeBot :=
        mem_closure_iff_comap_neBot.1 hcl
      exact tendsto_nhds_unique (ha p) (hb p)
    have hmul : ∀ {g h : E.Aut 1} {g₀ h₀ : E.Aut 0}, E.IsTransportLimit g g₀ →
        E.IsTransportLimit h h₀ → E.IsTransportLimit (g * h) (g₀ * h₀) := by
      intro g h g₀ h₀ hg hh p
      have hpt : ∀ (g : E.Aut 1) (q : {q : P // E.proj q ≠ 0}),
          E.proj (E.transport g q) = E.proj q := fun g q => by
        have h1 : ∀ x : E.proj ⁻¹' {1}, E.proj x = 1 := fun x => x.2
        rw [transport, E.proj_units, Units.val_mk0, h1, mul_one]
      have hte : ∀ (g : E.Aut 1) (q : {q : P // E.proj q ≠ 0}) (u : ℂˣ) (hu : (u : ℂ) = E.proj q)
          (hq : u⁻¹ • q.1 ∈ E.proj ⁻¹' {1}),
          E.transport g q = u • ((g : Equiv.Perm (E.proj ⁻¹' {1})) ⟨u⁻¹ • q.1, hq⟩ : P) :=
        fun g q u hu _ => by obtain rfl : u = Units.mk0 _ q.2 := Units.ext hu; rfl
      have hq : ∀ q, E.proj (E.transport h q) ≠ 0 := fun q => by rw [hpt]; exact q.2
      have htm : ∀ q : {q : P // E.proj q ≠ 0},
          E.transport (g * h) q = E.transport g ⟨E.transport h q, hq q⟩ := fun q => by
        rw [hte g _ (Units.mk0 _ q.2) (by rw [Units.val_mk0, hpt])
          (by rw [Set.mem_preimage, E.proj_units, hpt, Units.val_inv_eq_inv_val,
            Units.val_mk0, inv_mul_cancel₀ q.2]; rfl)]
        change Units.mk0 _ q.2 • ((g : Equiv.Perm (E.proj ⁻¹' {1})) ((h : Equiv.Perm _) _) : P) = _
        congr 3
        exact Subtype.ext (inv_smul_smul _ _).symm
      rw [show E.transport (g * h) = fun q => E.transport g ⟨E.transport h q, hq q⟩ from
        funext htm]
      exact (hg ((h₀ : Equiv.Perm (E.proj ⁻¹' {0})) p)).comp (tendsto_comap_iff.2 (hh p))
    have hg := Classical.epsilon_spec ⟨_, g.2.choose_spec⟩
    have hh := Classical.epsilon_spec ⟨_, h.2.choose_spec⟩
    exact huniq (Classical.epsilon_spec ⟨_, hmul hg hh⟩) (hmul hg hh)

/-- The unipotent radical of `Q`: the `g` with `g_t → 1`, i.e. `g_t(q) → p` as `q → p ∈ P₀`.
See more: ginzburg-perverse-loop-group, §7.3, unnumbered (p. 79-80, prose), p. 79.
Catalogue: rt-con-parabolic-q-unipotent-radical-limit-homomorphism-attached-c-. -/
def unipotentRadical : Set (E.Aut 1) :=
  {g | ∀ p : E.proj ⁻¹' {0}, Tendsto (E.transport g) (comap Subtype.val (𝓝 p.1)) (𝓝 p.1)}

end Bundle.LineEquivariantTorsor

/-- `Shv_N(Y)`: the `F` whose cohomologies `τ^{≥n}τ^{≤n}F` (in `Ind(Perv(Y))`) lie in
`Ind(Perv_N(Y))`, i.e. have singular support in `N`.
See more: agkrrv-restricted-variation, §E.5.4, unnumbered, p. 305.
Catalogue: rt-def-shv-n. -/
def AlgebraicGeometry.MicrolocalSheafTheory.withCohomSingSupp {k : Type u} [Field k]
    (P : MicrolocalSheafTheory.{w, v₁, u} k) {Y : Over (AlgebraicGeometry.Spec (.of k))}
    (N : Set (ComplementaryLemmas.CotangentVector Y)) : ObjectProperty (P.Shv Y) :=
  fun F => ∀ n : ℤ,
    P.singSupp (((P.tStructure Y).truncGE n).obj (((P.tStructure Y).truncLE n).obj F)) ⊆ N

namespace CategoryTheory

variable {R : Type*} {D : Type*} [Category D]

/-- `H^{V ⊕ W} := H^V ⊕ H^W`, objectwise coproduct (e.g. `V = Sym^m`, `W = Λ^i`).
See more: gaitsgory-seminar-notes-2009, §1.3, unnumbered, p. 2.
Catalogue: rt-def-direct-sum-composite-combinations-hecke-functors. -/
def heckeDirectSum [HasBinaryCoproducts D] (H : R → D ⥤ D) (V W : R) : D ⥤ D :=
  (H V).prod' (H W) ⋙ Functor.uncurry.obj coprod.functor

/-- `H^{V ⊗ W} := H^V ∘ H^W` (first `H^W`, then `H^V`).
See more: gaitsgory-seminar-notes-2009, §1.3, unnumbered, p. 2.
Catalogue: rt-def-direct-sum-composite-combinations-hecke-functors. -/
def heckeComposite (H : R → D ⥤ D) (V W : R) : D ⥤ D := H W ⋙ H V

end CategoryTheory
