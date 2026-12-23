import Canon.Skein.Teichmuller.FockGoncharov.Configuration
import Mathlib.GroupTheory.DoubleCoset

noncomputable section
open MulAction Matrix DoubleCoset

namespace Matrix.SpecialLinearGroup
variable (n : ℕ) (K : Type*) [Field K]

/-- Auxiliary: the `SL_{n+1}(K)`-orbits on `B^C`, kept as a device for the modules above; they
refine (strictly for three flags of `SL_2(ℝ)`; not for one or two flags) the configurations of
the source (proved for ℝ, n = 1, three flags: `toPGL_not_injective`), `PGLFlagConfiguration`,
onto which `FlagConfiguration.toPGL` maps them.
`genericConfigurations` and `positiveConfigurations` are sets of these `SL`-classes.
See more: fock-goncharov-moduli-local-systems, §5, prose (auxiliary; the printed notion is
`PGLFlagConfiguration`).
Catalogue: qt-not-notation-conf-b-conf-b-conf-conf-b-for-configurations-of-fla. -/
abbrev FlagConfiguration (C : Type*) : Type _ :=
  configurationSpace (SpecialLinearGroup (Fin (n + 1)) K) (FlagVariety n K) C

/-- `d(s) = diag(s, 1, …, 1) ∈ GL_{n+1}(K)`, of determinant `s`.
See more: fock-goncharov-moduli-local-systems, §5, prose (auxiliary; the printed notion is
`PGLFlagConfiguration`).
Catalogue: qt-not-notation-conf-b-conf-b-conf-conf-b-for-configurations-of-fla. -/
def detCorrection : Kˣ →* GL (Fin (n + 1)) K where
  toFun s := ⟨diagonal (Function.update 1 0 (s : K)),
    diagonal (Function.update 1 0 ((s⁻¹ : Kˣ) : K)),
    by
      rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i
      rcases eq_or_ne i 0 with rfl | h
      · simp only [Function.update_self, Units.val_inv_eq_inv_val, ne_eq, Units.ne_zero,
          not_false_eq_true, mul_inv_cancel₀]
      · simp only [ne_eq, not_false_eq_true, Function.update_of_ne, Pi.one_apply, mul_one, h],
    by
      rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i
      rcases eq_or_ne i 0 with rfl | h
      · simp only [Units.val_inv_eq_inv_val, Function.update_self, ne_eq, Units.ne_zero,
          not_false_eq_true, inv_mul_cancel₀]
      · simp only [ne_eq, not_false_eq_true, Function.update_of_ne, Pi.one_apply, mul_one, h]⟩
  map_one' := Units.ext (by simp only [Units.val_one, Function.update_one, diagonal_one'])
  map_mul' s t := Units.ext (by
    simp only [Units.val_mul, diagonal_mul_diagonal]; congr 1; funext i
    rcases eq_or_ne i 0 with rfl | h
    · simp only [Function.update_self]
    · simp only [ne_eq, not_false_eq_true, Function.update_of_ne, Pi.one_apply, mul_one, h])

/-- The representative `g h d(det g)⁻¹ ∈ SL_{n+1}(K)` of the flag `ghB⁺`, for `g ∈ GL_{n+1}(K)`.
See more: fock-goncharov-moduli-local-systems, §5, prose (auxiliary; the printed notion is
`PGLFlagConfiguration`).
Catalogue: qt-not-notation-conf-b-conf-b-conf-conf-b-for-configurations-of-fla. -/
def glSLPart (g : GL (Fin (n + 1)) K) (h : SpecialLinearGroup (Fin (n + 1)) K) :
    SpecialLinearGroup (Fin (n + 1)) K :=
  ⟨((g * toGL h * (detCorrection n K (GeneralLinearGroup.det g))⁻¹ : GL (Fin (n + 1)) K) :
      Matrix (Fin (n + 1)) (Fin (n + 1)) K), by
    have hd : GeneralLinearGroup.det (detCorrection n K (GeneralLinearGroup.det g)) =
        GeneralLinearGroup.det g := by
      ext
      rw [GeneralLinearGroup.val_det_apply]
      change (diagonal (Function.update 1 0 _)).det = _
      rw [det_diagonal, Fin.prod_univ_succ]
      simp only [Function.update_self, ne_eq, Fin.succ_ne_zero, not_false_eq_true,
        Function.update_of_ne, Pi.one_apply, Finset.prod_const_one, mul_one]
    have h1 : GeneralLinearGroup.det (toGL h) = 1 := by
      ext; rw [GeneralLinearGroup.val_det_apply, coe_GL_coe_matrix]; exact h.2
    rw [← GeneralLinearGroup.val_det_apply, map_mul, map_mul, map_inv, hd, h1, mul_one,
      mul_inv_cancel, Units.val_one]⟩

/-- `GL_{n+1}(K)` acts on `B = SL_{n+1}(K)/B⁺` by `g · hB⁺ = (g h d(det g)⁻¹)B⁺`: its action on the
flags of `K^{n+1}`, through `GL_{n+1}(K)/B⁺_{GL} = SL_{n+1}(K)/B⁺`.
See more: fock-goncharov-moduli-local-systems, §5, prose (auxiliary; the printed notion is
`PGLFlagConfiguration`).
Catalogue: qt-not-notation-conf-b-conf-b-conf-conf-b-for-configurations-of-fla. -/
instance flagVarietyGLAction : MulAction (GL (Fin (n + 1)) K) (FlagVariety n K) where
  smul g := Quotient.map' (glSLPart n K g) fun a b hab => by
    rw [QuotientGroup.leftRel_apply] at hab ⊢
    have e : toGL ((glSLPart n K g a)⁻¹ * glSLPart n K g b) =
        detCorrection n K (GeneralLinearGroup.det g) * toGL (a⁻¹ * b) *
          (detCorrection n K (GeneralLinearGroup.det g))⁻¹ := by
      have hp : ∀ h, toGL (glSLPart n K g h) =
          g * toGL h * (detCorrection n K (GeneralLinearGroup.det g))⁻¹ := fun _ => Units.ext rfl
      rw [map_mul, map_inv, hp, hp, map_mul, map_inv]; group
    have hab' : ((a⁻¹ * b : SpecialLinearGroup (Fin (n + 1)) K) :
      Matrix (Fin (n + 1)) (Fin (n + 1)) K).BlockTriangular id := hab
    show (((glSLPart n K g a)⁻¹ * glSLPart n K g b : SpecialLinearGroup (Fin (n + 1)) K) :
      Matrix (Fin (n + 1)) (Fin (n + 1)) K).BlockTriangular id
    rw [← coe_GL_coe_matrix, e, ← map_inv, Units.val_mul, Units.val_mul]
    exact ((blockTriangular_diagonal _).mul hab').mul (blockTriangular_diagonal _)
  one_smul x := by
    induction x using QuotientGroup.induction_on with | H h => ?_
    show QuotientGroup.mk (glSLPart n K 1 h) = QuotientGroup.mk h
    congr 1
    apply toGL_injective
    rw [show toGL (glSLPart n K 1 h) = 1 * toGL h * (detCorrection n K (GeneralLinearGroup.det 1))⁻¹
      from Units.ext rfl]
    rw [map_one, map_one, inv_one, mul_one, one_mul]
  mul_smul g₁ g₂ x := by
    induction x using QuotientGroup.induction_on with | H h => ?_
    show QuotientGroup.mk (glSLPart n K (g₁ * g₂) h) =
      QuotientGroup.mk (glSLPart n K g₁ (glSLPart n K g₂ h))
    congr 1
    apply toGL_injective
    have hp : ∀ g h, toGL (glSLPart n K g h) =
        g * toGL h * (detCorrection n K (GeneralLinearGroup.det g))⁻¹ := fun _ _ => Units.ext rfl
    rw [hp, hp, hp]
    show g₁ * g₂ * toGL h * (detCorrection n K (GeneralLinearGroup.det (g₁ * g₂)))⁻¹ =
      g₁ * (g₂ * toGL h * (detCorrection n K (GeneralLinearGroup.det g₂))⁻¹) *
        (detCorrection n K (GeneralLinearGroup.det g₁))⁻¹
    rw [map_mul, map_mul]
    group

/-- `Conf_C(B)`: configurations of flags indexed by `C`, the `G`-orbits on `B^C` for `G` of trivial
centre, here `G = PGL_{n+1}(K)`, taken as the orbits of `GL_{n+1}(K)` acting on flags
(`Conf_k(B)` for `C = Fin k`). Type `A` only, and the set of orbits of `K`-points only: not the
quotient stack.
See more: fock-goncharov-moduli-local-systems, §5, prose.
Catalogue: qt-not-notation-conf-b-conf-b-conf-conf-b-for-configurations-of-fla. -/
abbrev PGLFlagConfiguration (C : Type*) : Type _ :=
  configurationSpace (GL (Fin (n + 1)) K) (FlagVariety n K) C

/-- The comparison `[x]_{SL} ↦ [x]_{GL}` from the `SL_{n+1}(K)`-orbits onto `PGLFlagConfiguration`
(each `SL`-element acts on flags as its image in `GL`).
See more: fock-goncharov-moduli-local-systems, §5, prose (auxiliary; the printed notion is
`PGLFlagConfiguration`).
Catalogue: qt-not-notation-conf-b-conf-b-conf-conf-b-for-configurations-of-fla. -/
def FlagConfiguration.toPGL {C : Type*} :
    FlagConfiguration n K C → PGLFlagConfiguration n K C :=
  Quotient.map' id fun x y ⟨g, hg⟩ => ⟨toGL g, funext fun c => by
    refine Eq.trans ?_ (congrFun hg c)
    change toGL g • y c = g • y c
    induction y c using QuotientGroup.induction_on with | H h => ?_
    show QuotientGroup.mk (glSLPart n K (toGL g) h) = QuotientGroup.mk (g * h)
    congr 1
    apply toGL_injective
    have h1 : GeneralLinearGroup.det (toGL g) = 1 := by
      ext; rw [GeneralLinearGroup.val_det_apply, coe_GL_coe_matrix]; exact g.2
    rw [show toGL (glSLPart n K (toGL g) h) =
      toGL g * toGL h * (detCorrection n K (GeneralLinearGroup.det (toGL g)))⁻¹ from Units.ext rfl]
    rw [h1, map_one, inv_one, mul_one, map_mul]⟩

variable {n K} in
/-- A parabolic subgroup of `G`: a subgroup containing the Borel subgroup `B⁺` (`G` itself is one).
By Tits' theorem on `BN`-pairs these are exactly the `K`-points of the standard parabolics (that theorem is not proved here). Standard parabolics only, as printed: `lowerBorel`,
parabolic in the usual conjugation-closed sense, is not `IsParabolic` for n ≥ 1.
The `SL_{n+1}(K)` instance only (type `A`, `K`-points), not a split reductive `G` with its `B⁺`.
See more: fock-goncharov-moduli-local-systems, p. 110, unnumbered.
Catalogue: qt-def-parabolic-subgroup. -/
def IsParabolic (P : Subgroup (SpecialLinearGroup (Fin (n + 1)) K)) : Prop :=
  upperBorel ≤ P

/-- The proper maximal parabolic `P_α` of the simple root `α = α_i = ε_i - ε_{i+1}` (`i : Fin n`):
the parabolic generated by `B⁺` and the `s_β`, `β ≠ α`, i.e. the stabiliser of `⟨e_0, …, e_i⟩`,
block upper triangular with diagonal blocks `{0, …, i}` and `{i + 1, …, n}`. `SL_{n+1}(K)` only.
See more: fock-goncharov-moduli-local-systems, p. 110, unnumbered.
Catalogue: qt-def-parabolic-subgroup. -/
def maximalParabolic (i : Fin n) : Subgroup (SpecialLinearGroup (Fin (n + 1)) K) :=
  blockTriangularSubgroup fun j : Fin (n + 1) => decide (i.castSucc < j)

/-- The open Schubert cell `B₋ = {u₋B⁺u₋⁻¹ | u₋ ∈ U⁻} ⊆ B`, the image of `α₋ : U⁻ → B`, `u ↦ uB⁺`.
It contains `B⁺` and consists of the flags in generic position with `B⁻`.
See more: fock-goncharov-moduli-local-systems, §5.3, unnumbered, formula (5.9).
Catalogue: qt-def-schubert-cell. -/
def FlagVariety.openCellMinus : Set (FlagVariety n K) :=
  (fun u : SpecialLinearGroup (Fin (n + 1)) K => u • flagPlus n K) ''
    ((unitriangularSubgroup OrderDual.toDual OrderDual.toDual.injective :
      Subgroup (SpecialLinearGroup (Fin (n + 1)) K)) : Set _)

/-- The open Schubert cell `B₊ = {u₊B⁻u₊⁻¹ | u₊ ∈ U⁺} ⊆ B`, the image of `α₊ : U⁺ → B`, `u ↦ uB⁻`.
It contains `B⁻` and consists of the flags in generic position with `B⁺`.
See more: fock-goncharov-moduli-local-systems, §5.3, unnumbered, formula (5.9).
Catalogue: qt-def-schubert-cell. -/
def FlagVariety.openCellPlus : Set (FlagVariety n K) :=
  (fun u : SpecialLinearGroup (Fin (n + 1)) K => u • flagMinus n K) ''
    ((unitriangularSubgroup id Function.injective_id :
      Subgroup (SpecialLinearGroup (Fin (n + 1)) K)) : Set _)

/-- `B_* = B₋ ∩ B₊`, the flags in generic position with both `B⁺` and `B⁻`.
See more: fock-goncharov-moduli-local-systems, §5.3, unnumbered, following (5.9).
Catalogue: qt-def-the-subvarieties-b-u-u. -/
def FlagVariety.openCellStar : Set (FlagVariety n K) :=
  FlagVariety.openCellMinus n K ∩ FlagVariety.openCellPlus n K

/-- `U_*^+ = U⁺ ∩ B⁻w₀B⁻` (any lift of `w₀` gives the same double coset; `w̄₀` is used).
See more: fock-goncharov-moduli-local-systems, §5.3, unnumbered, following (5.9).
Catalogue: qt-def-the-subvarieties-b-u-u. -/
def upperUnipotentStar : Set (SpecialLinearGroup (Fin (n + 1)) K) :=
  ((unitriangularSubgroup id Function.injective_id :
      Subgroup (SpecialLinearGroup (Fin (n + 1)) K)) : Set _) ∩
    doubleCoset ((longestWord n).map simpleReflectionLift).prod
      ((lowerBorel : Subgroup (SpecialLinearGroup (Fin (n + 1)) K)) : Set _)
      ((lowerBorel : Subgroup (SpecialLinearGroup (Fin (n + 1)) K)) : Set _)

/-- `U_*^- = U⁻ ∩ B⁺w₀B⁺` (any lift of `w₀` gives the same double coset; `w̄₀` is used).
See more: fock-goncharov-moduli-local-systems, §5.3, unnumbered, following (5.9).
Catalogue: qt-def-the-subvarieties-b-u-u. -/
def lowerUnipotentStar : Set (SpecialLinearGroup (Fin (n + 1)) K) :=
  ((unitriangularSubgroup OrderDual.toDual OrderDual.toDual.injective :
      Subgroup (SpecialLinearGroup (Fin (n + 1)) K)) : Set _) ∩
    doubleCoset ((longestWord n).map simpleReflectionLift).prod
      ((upperBorel : Subgroup (SpecialLinearGroup (Fin (n + 1)) K)) : Set _)
      ((upperBorel : Subgroup (SpecialLinearGroup (Fin (n + 1)) K)) : Set _)

/-- The divisor `D_{B⁺} ⊆ B` of flags `x` not in generic position with `B⁺` (`(B⁺, x)` is not
conjugate to `(B⁺, B⁻)`), as a set of `K`-points; empty for `SL_1`, where `B` is a point.
`SL_{n+1}(K)` and its `K`-points only.
See more: fock-goncharov-moduli-local-systems, p. 110, unnumbered.
Catalogue: qt-def-the-divisor-d-b-of-flags-not-in-generic-position-with-b. -/
def FlagVariety.nonGenericDivisor : Set (FlagVariety n K) :=
  {x | ¬ FlagVariety.IsOpposite (flagPlus n K) x}

/-- The chart `(u_1, …, u_k) ↦ [(B⁻, B⁺, u_1B⁺u_1⁻¹, …, u_kB⁺u_k⁻¹)]` into `Conf_{k+2}(B)`; it is
constant on `H`-orbits (`H` conjugating each `u_j`). Narrowed: `G = SL_{n+1}(K)` with
`SL_{n+1}(K)`-orbits of `K`-points (its class of `PGLFlagConfiguration` is `FlagConfiguration.toPGL`
of it), not a split reductive group with trivial centre.
See more: fock-goncharov-moduli-local-systems, §5.5, unnumbered, pp. 63-64, prose (auxiliary; the
printed notion is `genericConfigurationChartPGL`).
Catalogue: qt-def-generic-configurations-of-flags-and-the-moduli-space-conf-n. -/
def genericConfigurationChart {k : ℕ} (u : Fin k → SpecialLinearGroup (Fin (n + 1)) K) :
    configurationSpace (SpecialLinearGroup (Fin (n + 1)) K) (FlagVariety n K) (Fin (k + 2)) :=
  configurationSpace.mk
    (vecCons (flagMinus n K) (vecCons (flagPlus n K) fun j => u j • flagPlus n K))

/-- The Zariski-open part of `(U_*^-)^k` parametrising `Conf*_{k+2}(B)` modulo `H`: the `u` with all
`u_j ∈ U_*^-` whose chart configuration is generic (every two flags in generic position). The
pre-quotient set (the quotient by `H` is not formed); `SL_{n+1}(K)`, `K`-points, no variety
structure.
See more: fock-goncharov-moduli-local-systems, §5.5, unnumbered, pp. 63-64, prose.
Catalogue: qt-def-generic-configurations-of-flags-and-the-moduli-space-conf-n. -/
def genericChartDomain (k : ℕ) : Set (Fin k → SpecialLinearGroup (Fin (n + 1)) K) :=
  {u | (∀ j, u j ∈ lowerUnipotentStar n K) ∧
    genericConfigurationChart n K u ∈ genericConfigurations n K (Fin (k + 2))}

/-- The chart `(u_1, …, u_k) ↦ [(B⁻, B⁺, u_1B⁺u_1⁻¹, …, u_kB⁺u_k⁻¹)]` into the configurations of
the source, `Conf_{k+2}(B)` modulo `PGL_{n+1}(K)`.
See more: fock-goncharov-moduli-local-systems, §5.5, unnumbered, pp. 63-64, prose.
Catalogue: qt-def-generic-configurations-of-flags-and-the-moduli-space-conf-n. -/
def genericConfigurationChartPGL {k : ℕ} (u : Fin k → SpecialLinearGroup (Fin (n + 1)) K) :
    PGLFlagConfiguration n K (Fin (k + 2)) :=
  configurationSpace.mk
    (vecCons (flagMinus n K) (vecCons (flagPlus n K) fun j => u j • flagPlus n K))

variable {n} in
/-- `i` is a reduced word of the longest element `w₀` of `S_{n+1}`: it has length `ℓ(w₀) = n(n+1)/2`
and `s_{i_1} ⋯ s_{i_N} = w₀` (the reversal `j ↦ n - j`), `s_j` the transposition `(j, j+1)`.
See more: fock-goncharov-moduli-local-systems, §6.2, unnumbered, p. 79, prose.
Catalogue: qt-def-sufficiently-generic-triple-of-flags. -/
def IsLongestWord (i : List (Fin n)) : Prop :=
  i.length = n * (n + 1) / 2 ∧
    (i.map fun j => Equiv.swap j.castSucc j.succ).prod = Fin.revPerm

/-- `U_*^-(i) = ψ_i(G_mᴺ)`: the products `y_{i_1}(t_1) ⋯ y_{i_N}(t_N)`, all `t_k ≠ 0`, where
`y_j(t) = 1 + t E_{j+1,j}`. Type `A`, with `SL_{n+1}` in place of a `G` of trivial centre.
See more: fock-goncharov-moduli-local-systems, §6.2, unnumbered, p. 79, prose.
Catalogue: qt-def-sufficiently-generic-triple-of-flags. -/
def lowerWordCell (i : List (Fin n)) : Set (SpecialLinearGroup (Fin (n + 1)) K) :=
  {g | ∃ t : Fin i.length → Kˣ, g = (List.ofFn fun k : Fin i.length =>
    transvection (Fin.castSucc_lt_succ (i := i.get k)).ne' (t k : K)).prod}

/-- `U_*^+(i) = ψ_i(G_mᴺ)`: the products `x_{i_1}(t_1) ⋯ x_{i_N}(t_N)`, all `t_k ≠ 0`, where
`x_j(t) = 1 + t E_{j,j+1}`.
See more: fock-goncharov-moduli-local-systems, §6.2, unnumbered, p. 79, prose.
Catalogue: qt-def-sufficiently-generic-triple-of-flags. -/
def upperWordCell (i : List (Fin n)) : Set (SpecialLinearGroup (Fin (n + 1)) K) :=
  {g | ∃ t : Fin i.length → Kˣ, g = (List.ofFn fun k : Fin i.length =>
    transvection (Fin.castSucc_lt_succ (i := i.get k)).ne (t k : K)).prod}

/-- A triple `(B₁, B₂, B₃)` is sufficiently generic for reduced words `i₋ = iMinus`, `i₊ = iPlus` of
`w₀` if
`(B₁, B₂, B₃) = g₋ · (B⁻, B⁺, u₋B⁺u₋⁻¹)` with `u₋ ∈ U_*^-(i₋)` and
`(B₁, B₂, B₃) = g₊ · (B⁻, v₊⁻¹B⁻v₊, B⁺)` with `v₊ ∈ U_*^+(i₊)`; false unless both words are
reduced words of `w₀`.
See more: fock-goncharov-moduli-local-systems, §6.2, unnumbered, p. 79, prose.
Catalogue: qt-def-sufficiently-generic-triple-of-flags. -/
def IsSufficientlyGeneric (iMinus iPlus : List (Fin n)) (x : Fin 3 → FlagVariety n K) : Prop :=
  IsLongestWord iMinus ∧ IsLongestWord iPlus ∧
    (∃ g u : SpecialLinearGroup (Fin (n + 1)) K, u ∈ lowerWordCell n K iMinus ∧
      x = g • ![flagMinus n K, flagPlus n K, u • flagPlus n K]) ∧
    ∃ g v : SpecialLinearGroup (Fin (n + 1)) K, v ∈ upperWordCell n K iPlus ∧
      x = g • ![flagMinus n K, v⁻¹ • flagMinus n K, flagPlus n K]

end Matrix.SpecialLinearGroup
