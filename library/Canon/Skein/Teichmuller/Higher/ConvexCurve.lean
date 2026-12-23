import Canon.Skein.Teichmuller.Universal
import Canon.Skein.Teichmuller.FockGoncharov.Positive
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction

noncomputable section
open Matrix Filter Topology MulAction
open scoped LinearAlgebra.Projectivization MatrixGroups UpperHalfPlane

namespace Matrix.SpecialLinearGroup.FlagVariety
variable {n : ℕ} {K : Type*} [Field K]

/-- The `k`-dimensional subspace of the flag `gB⁺`: the span of the first `k` columns of `g`.
See more: fock-goncharov-moduli-local-systems, §9.12, unnumbered, p. 149.
Catalogue: qt-not-the-two-natural-projections-of-the-flag-variety-b-n-1-r-onto. -/
def subspace (F : FlagVariety n K) (k : ℕ) : Submodule K (Fin (n + 1) → K) :=
  Quotient.liftOn' F (fun g => Submodule.span K
      ((g : Matrix (Fin (n + 1)) (Fin (n + 1)) K)ᵀ '' {j | (j : ℕ) < k})) fun a b h => by
    rw [QuotientGroup.leftRel_apply] at h
    have key : ∀ g M : SL(n + 1, K), M ∈ upperBorel (n := Fin (n + 1)) (R := K) →
        Submodule.span K (((g * M : SL(n + 1, K)) : Matrix (Fin (n + 1)) (Fin (n + 1)) K)ᵀ ''
          {j | (j : ℕ) < k}) ≤
        Submodule.span K ((g : Matrix (Fin (n + 1)) (Fin (n + 1)) K)ᵀ '' {j | (j : ℕ) < k}) := by
      intro g M hM
      have hM' : (M : Matrix (Fin (n + 1)) (Fin (n + 1)) K).BlockTriangular id := hM
      refine Submodule.span_le.2 ?_
      rintro _ ⟨j, hj, rfl⟩
      have e : ((g * M : SL(n + 1, K)) : Matrix (Fin (n + 1)) (Fin (n + 1)) K)ᵀ j =
          ∑ l, (M : Matrix (Fin (n + 1)) (Fin (n + 1)) K) l j •
            (g : Matrix (Fin (n + 1)) (Fin (n + 1)) K)ᵀ l := by
        funext i
        simp only [SpecialLinearGroup.coe_mul, Matrix.transpose_apply, Matrix.mul_apply,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun l _ => mul_comm _ _
      rw [e]
      refine Submodule.sum_mem _ fun l _ => ?_
      by_cases hl : (l : ℕ) < k
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, hl, rfl⟩)
      · have hj' : (j : ℕ) < k := hj
        rw [hM' (show j < l from Fin.lt_def.2 (by omega)), zero_smul]
        exact Submodule.zero_mem _
    have hinv := inv_mem h
    rw [_root_.mul_inv_rev, _root_.inv_inv] at hinv
    refine le_antisymm ?_ ?_
    · simpa only [_root_.mul_inv_cancel_left] using key b (b⁻¹ * a) hinv
    · simpa only [_root_.mul_inv_cancel_left] using key a (a⁻¹ * b) h

/-- `π : B_{n+1}(K) → KPⁿ`, a flag `gB⁺` to its point `[g e₀]`, the line `F.subspace 1`.
See more: fock-goncharov-moduli-local-systems, §9.12, unnumbered, p. 149.
Catalogue: qt-not-the-two-natural-projections-of-the-flag-variety-b-n-1-r-onto. -/
def point (F : FlagVariety n K) : ℙ K (Fin (n + 1) → K) :=
  Quotient.liftOn' F (fun g => Projectivization.mk K ((g : Matrix (Fin (n + 1)) (Fin (n + 1)) K)ᵀ 0)
      fun h0 => one_ne_zero ((det_coe g).symm.trans
        (det_eq_zero_of_column_eq_zero 0 fun i => congrFun h0 i))) fun a b h => by
    rw [QuotientGroup.leftRel_apply] at h
    have hM :
        ((a⁻¹ * b : SL(n + 1, K)) : Matrix (Fin (n + 1)) (Fin (n + 1)) K).BlockTriangular id := h
    have hb : (b : Matrix (Fin (n + 1)) (Fin (n + 1)) K) =
        a * ((a⁻¹ * b : SL(n + 1, K)) : Matrix (Fin (n + 1)) (Fin (n + 1)) K) := by
      rw [← SpecialLinearGroup.coe_mul, _root_.mul_inv_cancel_left]
    refine ((Projectivization.mk_eq_mk_iff' K _ _ _ _).2
      ⟨((a⁻¹ * b : SL(n + 1, K)) : Matrix (Fin (n + 1)) (Fin (n + 1)) K) 0 0, ?_⟩).symm
    funext i
    rw [Pi.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.transpose_apply, hb,
      Matrix.mul_apply, Finset.sum_eq_single 0
        (fun l _ hl => by rw [hM ((Fin.pos_iff_ne_zero' l).2 hl), mul_zero])
        (fun h0 => absurd (Finset.mem_univ _) h0), mul_comm]

/-- The hyperplane `F.subspace n` of a flag, as a subspace (`π̂ F` is its equation, `dualPoint`).
See more: fock-goncharov-moduli-local-systems, §9.12, unnumbered, p. 149.
Catalogue: qt-not-the-two-natural-projections-of-the-flag-variety-b-n-1-r-onto. -/
def hyperplane (F : FlagVariety n K) : Submodule K (Fin (n + 1) → K) := F.subspace n

/-- `π̂ : B_{n+1}(K) → KPⁿ^ = ℙ((Kⁿ⁺¹)*)`, `gB⁺ ↦` [last row of `g⁻¹`], the functional vanishing on
the first `n` columns of `g` (so with kernel `F.subspace n`); `gM`, `M ∈ B⁺`, rescales it by
`(M⁻¹)ₙₙ`.
See more: fock-goncharov-moduli-local-systems, §9.12, unnumbered, p. 149.
Catalogue: qt-not-the-two-natural-projections-of-the-flag-variety-b-n-1-r-onto. -/
def dualPoint (F : FlagVariety n K) : ℙ K (Module.Dual K (Fin (n + 1) → K)) :=
  Quotient.liftOn' F (fun g => Projectivization.mk K ((LinearMap.proj (Fin.last n)).comp
      (Matrix.toLin' ((g⁻¹ : SL(n + 1, K)) : Matrix (Fin (n + 1)) (Fin (n + 1)) K))) fun h0 => by
        have h := LinearMap.congr_fun h0 ((g : Matrix (Fin (n + 1)) (Fin (n + 1)) K)ᵀ (Fin.last n))
        have e : ((g⁻¹ : SL(n + 1, K)) : Matrix (Fin (n + 1)) (Fin (n + 1)) K) *
            (g : Matrix (Fin (n + 1)) (Fin (n + 1)) K) = 1 := by
          rw [← SpecialLinearGroup.coe_mul, _root_.inv_mul_cancel, SpecialLinearGroup.coe_one]
        rw [LinearMap.comp_apply, Matrix.toLin'_apply, LinearMap.proj_apply,
          LinearMap.zero_apply] at h
        have h1 := congrFun (congrFun e (Fin.last n)) (Fin.last n)
        rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
        exact one_ne_zero (h1.symm.trans h)) fun a b h => by
    rw [QuotientGroup.leftRel_apply] at h
    have hN :
        ((b⁻¹ * a : SL(n + 1, K)) : Matrix (Fin (n + 1)) (Fin (n + 1)) K).BlockTriangular id := by
      have := inv_mem h
      rwa [_root_.mul_inv_rev, _root_.inv_inv] at this
    have hb : ((b⁻¹ : SL(n + 1, K)) : Matrix (Fin (n + 1)) (Fin (n + 1)) K) =
        ((b⁻¹ * a : SL(n + 1, K)) : Matrix (Fin (n + 1)) (Fin (n + 1)) K) *
          ((a⁻¹ : SL(n + 1, K)) : Matrix (Fin (n + 1)) (Fin (n + 1)) K) := by
      rw [← SpecialLinearGroup.coe_mul, _root_.mul_assoc, _root_.mul_inv_cancel, _root_.mul_one]
    have key : ∀ w : Fin (n + 1) → K,
        (((b⁻¹ * a : SL(n + 1, K)) : Matrix (Fin (n + 1)) (Fin (n + 1)) K) *ᵥ w) (Fin.last n) =
          ((b⁻¹ * a : SL(n + 1, K)) : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (Fin.last n)
            (Fin.last n) * w (Fin.last n) := fun w =>
      Finset.sum_eq_single _
        (fun l _ hl => mul_eq_zero_of_left (hN (Fin.lt_last_iff_ne_last.2 hl)) _)
        (fun h0 => absurd (Finset.mem_univ _) h0)
    refine ((Projectivization.mk_eq_mk_iff' K _ _ _ _).2
      ⟨((b⁻¹ * a : SL(n + 1, K)) : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (Fin.last n) (Fin.last n),
        LinearMap.ext fun v => ?_⟩).symm
    rw [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply, Matrix.toLin'_apply,
      Matrix.toLin'_apply, LinearMap.proj_apply, LinearMap.proj_apply, hb,
      ← Matrix.mulVec_mulVec, key, smul_eq_mul]

open Classical in
/-- The flag with subspaces `W 0, …, W n`, if there is one (it is then unique); else `B⁺`.
See more: fock-goncharov-moduli-local-systems, §9.12, unnumbered, p. 150, formula (9.19).
Catalogue: qt-con-flag-f-x-associated-to-an-ordered-n-tuple-of-points-on-an-or. -/
def ofSubspaces (W : ℕ → Submodule K (Fin (n + 1) → K)) : FlagVariety n K :=
  if h : ∃ F : FlagVariety n K, ∀ k ≤ n, F.subspace k = W k then h.choose else flagPlus n K

/-- `F_X = (x₁, [x₁x₂], …, [x₁…xₙ])` for `X = (x₁, …, xₙ)` in `KPⁿ` (a flag when the `xᵢ` are in
general position, as on a convex curve).
See more: fock-goncharov-moduli-local-systems, §9.12, unnumbered, p. 150, formula (9.19).
Catalogue: qt-con-flag-f-x-associated-to-an-ordered-n-tuple-of-points-on-an-or. -/
def ofPoints (x : Fin n → ℙ K (Fin (n + 1) → K)) : FlagVariety n K :=
  ofSubspaces fun k => Submodule.span K ((fun i => (x i).rep) '' {i | (i : ℕ) < k})

open Classical in
/-- Projection from the base point `[e₀] ∈ KPⁿ⁺¹` to `P(Kⁿ⁺²/Ke₀) = KPⁿ` (drop `e₀`): the `p`-th
subspace of `F̄` is the image of that of `F`, or of the `(p+1)`-st if `[e₀] = π(F)`.
See more: fock-goncharov-moduli-local-systems, §9.12, unnumbered, p. 149, Figure 9.16.
Catalogue: qt-con-projection-of-a-configuration-of-flags-in-rp-n-from-one-of-i. -/
def projectFlag (F : FlagVariety (n + 1) K) : FlagVariety n K :=
  ofSubspaces fun j => (F.subspace (j + if (Pi.single 0 1 : Fin (n + 1 + 1) → K) ∈ F.subspace 1
    then 1 else 0)).map (LinearMap.funLeft K K Fin.succ)

/-- `(x_k | F₁, …, F_m)`, computed in a frame `g` with `g[e₀] = x_k = π(F_k)` (e.g. `g ∈ F_k`):
the `GL_{n+1}(K)`-class of the projections of the `g⁻¹Fᵢ` from `[e₀]`.
See more: fock-goncharov-moduli-local-systems, §9.12, unnumbered, p. 149, Figure 9.16.
Catalogue: qt-con-projection-of-a-configuration-of-flags-in-rp-n-from-one-of-i. -/
def projectFrom {m : ℕ} (g : SL(n + 1 + 1, K)) (F : Fin m → FlagVariety (n + 1) K) :
    configurationSpace (GL (Fin (n + 1)) K) (FlagVariety n K) (Fin m) :=
  configurationSpace.mk fun i => (g⁻¹ • F i).projectFlag

variable {C : Type*} [LinearOrder C] [TopologicalSpace C] [OrderTopology C]

/-- `F` is the right osculating flag `F_r(x)` of `γ : C → RPⁿ` at `x`: `F_X → F` as
`X = (x < x₂ < ⋯ < xₙ)` tends to `(x, …, x)`; `β_r : x ↦ F_r(x)` is the right osculating curve.
See more: fock-goncharov-moduli-local-systems, §9.12, unnumbered, p. 150, ⸢The osculating curves⸣.
Catalogue: qt-def-osculating-flag,
qt-con-right-and-left-osculating-curves-to-a-continuous-convex-curv. -/
def IsRightOsculatingFlag (γ : C → ℙ ℝ (Fin (n + 1) → ℝ)) (x : C) (F : FlagVariety n ℝ) : Prop :=
  Tendsto (fun X : Fin n → C => ofPoints (γ ∘ X))
    (𝓝[{X | (∀ i : Fin n, (i : ℕ) = 0 → X i = x) ∧ StrictMono X}] fun _ => x) (𝓝 F)

/-- `F` is the left osculating flag `F_l(x)`: the limit of `F_X`, `X = (x > x₂ > ⋯ > xₙ) → x`;
`K̃_l : x ↦ F_l(x)` and `K̃_r : x ↦ F_r(x)` are the left and right osculating curves.
See more: fock-goncharov-moduli-local-systems, §9, unnumbered (tail of a proof continuing from an
earlier page), p. 151.
Catalogue: qt-con-right-and-left-osculating-curves-to-a-continuous-convex-curv. -/
def IsLeftOsculatingFlag (γ : C → ℙ ℝ (Fin (n + 1) → ℝ)) (x : C) (F : FlagVariety n ℝ) : Prop :=
  Tendsto (fun X : Fin n → C => ofPoints (γ ∘ X))
    (𝓝[{X | (∀ i : Fin n, (i : ℕ) = 0 → X i = x) ∧ StrictAnti X}] fun _ => x) (𝓝 F)

/-- The osculating flag at `t` of the `C^{n-1}` curve `[v] : ℝ → RPⁿ` (`v` a lift): its `k`-th
subspace is spanned by `v(t), v'(t), …, v^{(k-1)}(t)`; `t ↦ osculatingFlag v t` is `K̃`.
See more: fock-goncharov-moduli-local-systems, §7.10, unnumbered, p. 111.
Catalogue: qt-con-osculating-curve-in-the-flag-variety-associated-to-a-curve-i. -/
def osculatingFlag (v : ℝ → Fin (n + 1) → ℝ) (t : ℝ) : FlagVariety n ℝ :=
  ofSubspaces fun k => Submodule.span ℝ ((fun j => iteratedDeriv j v t) '' {j | j < k})

/-- `ρ : π → PGL_{n+1}(ℝ)` is (Borel-)Anosov, `π = π₁(S)` (`S` closed) acting on `∂∞π = RP¹`
through `ρ₀`, cocompact Fuchsian (injective into `PGL₂(ℝ)`, discrete image, a compact set of `ℍ`
meeting every orbit): `σₖ/σₖ₊₁(ρ(γ)) → ∞` as `γ → ∞`, and a continuous `ρ`-equivariant
transverse boundary map `ξ : ∂∞π → B(ℝ)` sends attracting fixed points of `γ` to those of `ρ(γ)`.
See more: fock-goncharov-moduli-local-systems, §1, unnumbered, p. 24.
See more: Guéritaud–Guichard–Kassel–Wienhard, Anosov representations and proper actions, Geom.
Topol. 21 (2017), Theorem 1.3 (singular-value gaps and boundary maps characterise Anosov).
Catalogue: qt-def-anosov-representation. -/
def IsAnosovRepresentation {π : Type*} [Group π] (ρ₀ : π →* GL (Fin 2) ℝ)
    (_hρ₀ : Function.Injective (ProjGenLinGroup.mk.comp ρ₀) ∧
      DiscreteTopology (ProjGenLinGroup.mk.comp ρ₀).range ∧
      ∃ L : Set ℍ, IsCompact L ∧ ∀ z : ℍ, ∃ γ, ρ₀ γ • z ∈ L)
    (ρ : π →* ProjGenLinGroup (Fin (n + 1)) ℝ) : Prop :=
  (∀ k < n, ∀ M : ℝ, ∀ᶠ γ in cofinite, ∀ A : GL (Fin (n + 1)) ℝ, ProjGenLinGroup.mk A = ρ γ →
    M ≤ (toEuclideanLin (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)).singularValues k /
      (toEuclideanLin (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)).singularValues (k + 1)) ∧
  ∃ ξ : OnePoint ℝ → FlagVariety n ℝ, Continuous ξ ∧ (∀ γ b, ξ (ρ₀ γ • b) = ρ γ • ξ b) ∧
    (∀ a b, a ≠ b → IsOpposite (ξ a) (ξ b)) ∧ ∀ γ b, (ρ₀ γ • b = b ∧
      ∃ U ∈ 𝓝 b, ∀ c ∈ U, Tendsto (fun k : ℕ => ρ₀ γ ^ k • c) atTop (𝓝 b)) →
        ρ γ • ξ b = ξ b ∧
          ∃ U ∈ 𝓝 (ξ b), ∀ F ∈ U, Tendsto (fun k : ℕ => ρ γ ^ k • F) atTop (𝓝 (ξ b))

end Matrix.SpecialLinearGroup.FlagVariety

/-- A set `S ⊆ KPⁿ` (over any field `K`) is convex (Schoenberg's hyperplane condition) if every
hyperplane `ker f`, `f ≠ 0`, contains at most `n` of its points.
`S` is an arbitrary set of points: no parametrisation, continuity or orientation is required,
so `∅` and every set of at most `n` points satisfy the predicate. A statement about an oriented
continuous convex curve in `RPⁿ` must add such a parametrisation over `ℝ` separately.
See more: fock-goncharov-moduli-local-systems, §9.12, unnumbered, p. 148.
See more: fock-goncharov-moduli-local-systems, p. 14, unnumbered.
Catalogue: qt-def-convex-curve-schoenberg, qt-def-convex-curve. -/
def Projectivization.IsConvexCurve {n : ℕ} {K : Type*} [Field K]
    (S : Set (ℙ K (Fin (n + 1) → K))) : Prop :=
  ∀ f : Module.Dual K (Fin (n + 1) → K), f ≠ 0 → {p ∈ S | f p.rep = 0}.encard ≤ n
