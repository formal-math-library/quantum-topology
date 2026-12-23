import Canon.Skein.Teichmuller.FockGoncharov.Dihedral
import Canon.Skein.Teichmuller.FockGoncharov.FlagGeneric
import Canon.Skein.Cluster.FockGoncharov.Pinning
import Mathlib.CategoryTheory.Action
import Canon.Skein.Teichmuller.FockGoncharov.TotalPositivity
import Canon.Skein.Teichmuller.FockGoncharov.PositiveAtlas
import Canon.Skein.Cluster.FockGoncharov.Polygon
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.Permutation

noncomputable section
open MulAction Matrix

namespace Matrix.SpecialLinearGroup
variable (n : ℕ) (K : Type*) [Field K]

/-- Conjugation `g ↦ DgD⁻¹` by the diagonal matrix `D = diag(d)` of `GL_{n+1}(K)`. With
`SL_{n+1}(K)` these give the action of FG's trivial-centre group `PGL_{n+1}(K)` on configurations
of flags: `D` fixes `B⁺` and `B⁻`, so `D · (B⁻, B⁺, uB⁺) = (B⁻, B⁺, (DuD⁻¹)B⁺)`.
See more: fock-goncharov-moduli-local-systems, Definition 5.2.
Catalogue: qt-def-k-0-positive-configuration-of-3-or-4-flags-over-a-field-with. -/
def diagonalConj (d : Fin (n + 1) → Kˣ) :
    SpecialLinearGroup (Fin (n + 1)) K →* SpecialLinearGroup (Fin (n + 1)) K where
  toFun g := ⟨diagonal (fun i => (d i : K)) * g * diagonal (fun i => (((d i)⁻¹ : Kˣ) : K)), by
    rw [det_mul, det_mul, g.2, mul_one, det_diagonal, det_diagonal, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => (d i).mul_inv⟩
  map_one' := Subtype.ext <| by
    change diagonal _ * 1 * diagonal _ = 1
    rw [Matrix.mul_one, diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun i => (d i).mul_inv)
  map_mul' g h := Subtype.ext <| by
    have e : diagonal (fun i => (((d i)⁻¹ : Kˣ) : K)) * diagonal (fun i => (d i : K)) = 1 := by
      rw [diagonal_mul_diagonal, ← diagonal_one]
      exact congrArg diagonal (funext fun i => (d i).inv_mul)
    change _ * ((g * h : SpecialLinearGroup (Fin (n + 1)) K) : Matrix _ _ K) * _ =
      (_ * (g : Matrix _ _ K) * _) * (_ * (h : Matrix (Fin (n + 1)) (Fin (n + 1)) K) * _)
    rw [coe_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (diagonal fun i => (((d i)⁻¹ : Kˣ) : K)), e, Matrix.one_mul]

/-- `ψ_i⁻(t) = y_{i_1}(t_1) ⋯ y_{i_N}(t_N)`, `y_j(t) = 1 + t E_{j+1,j}`: the coordinate map
`K^N → U⁻` of the word `i`.
See more: fock-goncharov-moduli-local-systems, Definition 5.2.
Catalogue: qt-def-k-0-positive-configuration-of-3-or-4-flags-over-a-field-with. -/
def lowerWordProduct (i : List (Fin n)) (t : Fin i.length → K) :
    SpecialLinearGroup (Fin (n + 1)) K :=
  (List.ofFn fun k => transvection (Fin.castSucc_lt_succ (i := i.get k)).ne' (t k)).prod

/-- `ψ_i⁺(t) = x_{i_1}(t_1) ⋯ x_{i_N}(t_N)`, `x_j(t) = 1 + t E_{j,j+1}`: the coordinate map
`K^N → U⁺` of the word `i`.
See more: fock-goncharov-moduli-local-systems, Definition 5.2.
Catalogue: qt-def-k-0-positive-configuration-of-3-or-4-flags-over-a-field-with. -/
def upperWordProduct (i : List (Fin n)) (t : Fin i.length → K) :
    SpecialLinearGroup (Fin (n + 1)) K :=
  (List.ofFn fun k => transvection (Fin.castSucc_lt_succ (i := i.get k)).ne (t k)).prod

/-- `U⁻(K_{>0})` for the semifield with multiplicative group `P ≤ Kˣ`: the products `ψ_i⁻(t)`
with `i` a reduced word of `w₀` and every `t_k ∈ P`.
See more: fock-goncharov-moduli-local-systems, Definition 5.2.
Catalogue: qt-def-k-0-positive-configuration-of-3-or-4-flags-over-a-field-with. -/
def semifieldLowerUnipotent (P : Subgroup Kˣ) : Set (SpecialLinearGroup (Fin (n + 1)) K) :=
  {g | ∃ i : List (Fin n), IsLongestWord i ∧ ∃ t : Fin i.length → Kˣ, (∀ k, t k ∈ P) ∧
    g = lowerWordProduct n K i fun k => t k}

/-- `U⁺(K_{>0})` for the semifield with multiplicative group `P ≤ Kˣ`: the products `ψ_i⁺(t)`
with `i` a reduced word of `w₀` and every `t_k ∈ P`.
See more: fock-goncharov-moduli-local-systems, Definition 5.2.
Catalogue: qt-def-k-0-positive-configuration-of-3-or-4-flags-over-a-field-with. -/
def semifieldUpperUnipotent (P : Subgroup Kˣ) : Set (SpecialLinearGroup (Fin (n + 1)) K) :=
  {g | ∃ i : List (Fin n), IsLongestWord i ∧ ∃ t : Fin i.length → Kˣ, (∀ k, t k ∈ P) ∧
    g = upperWordProduct n K i fun k => t k}

/-- `(B₁, B₂, B₃)` is `K_{>0}`-positive if it is `PGL_{n+1}(K)`-equivalent to `(B⁻, B⁺, u · B⁺)`
for some `u ∈ U⁻(K_{>0})`: its `SL_{n+1}(K)`-class is that of `(B⁻, B⁺, (DuD⁻¹) · B⁺)` for a
diagonal `D ∈ GL_{n+1}(K)`.
See more: fock-goncharov-moduli-local-systems, Definition 5.2.
Catalogue: qt-def-k-0-positive-configuration-of-3-or-4-flags-over-a-field-with. -/
def IsSemifieldPositiveTriple (P : Subgroup Kˣ) (c : FlagConfiguration n K (Fin 3)) : Prop :=
  ∃ u ∈ semifieldLowerUnipotent n K P, ∃ d : Fin (n + 1) → Kˣ,
    configurationSpace.mk ![flagMinus n K, flagPlus n K, diagonalConj n K d u • flagPlus n K] = c

/-- `(B₁, B₂, B₃, B₄)` is `K_{>0}`-positive if it is `PGL_{n+1}(K)`-equivalent to
`(B⁻, v⁻¹ · B⁻, B⁺, u · B⁺)` for some `v ∈ U⁺(K_{>0})` and `u ∈ U⁻(K_{>0})`: its
`SL_{n+1}(K)`-class is that of `(B⁻, (DvD⁻¹)⁻¹ · B⁻, B⁺, (DuD⁻¹) · B⁺)` for a diagonal `D`.
See more: fock-goncharov-moduli-local-systems, Definition 5.2.
Catalogue: qt-def-k-0-positive-configuration-of-3-or-4-flags-over-a-field-with. -/
def IsSemifieldPositiveQuadruple (P : Subgroup Kˣ) (c : FlagConfiguration n K (Fin 4)) : Prop :=
  ∃ v ∈ semifieldUpperUnipotent n K P, ∃ u ∈ semifieldLowerUnipotent n K P,
    ∃ d : Fin (n + 1) → Kˣ, configurationSpace.mk ![flagMinus n K,
      (diagonalConj n K d v)⁻¹ • flagMinus n K, flagPlus n K,
      diagonalConj n K d u • flagPlus n K] = c

/-- A set `S ⊆ B(ℝ)` is positive when it is the image of a positive map `β : C → B(ℝ)`
(FG Definition 6.4) from a cyclically ordered set `C`: every quadruple of `C` cyclically ordered
for the dihedral structure of `C` goes to an `ℝ_{>0}`-positive quadruple of flags
(Definition 5.2, taken up to the trivial-centre group `PGL_{n+1}(ℝ)`). So `∅` and every set of at
most three flags are positive.
See more: fock-goncharov-moduli-local-systems, p. 90, Remark 1.
Catalogue: qt-def-positive-subset-of-the-flag-variety. -/
def FlagVariety.IsPositiveSubset (S : Set (FlagVariety n ℝ)) : Prop :=
  ∃ (C : Type) (o : CircularOrder C) (β : C → FlagVariety n ℝ),
    o.toDihedralStructure.IsPositiveMap (fun a b c d => IsSemifieldPositiveQuadruple n ℝ
      (Units.posSubgroup ℝ) (configurationSpace.mk ![a, b, c, d])) β ∧ Set.range β = S

/-- A triangulated convex 4-gon with flags `c` at its vertices `Fin 4` and diagonal oriented
`a → a + 2`, modulo rotating the labels: `(c, a)` is identified with `(c ∘ (· + k), a - k)`.
See more: fock-goncharov-moduli-local-systems, §5.6, unnumbered, p. 66, with Figure 5.1.
Catalogue: qt-def-triangulation-data-for-a-configuration-of-four-flags. -/
def TriangulatedQuadrilateral : Type _ :=
  Quot fun x y : FlagConfiguration n K (Fin 4) × Fin 4 =>
    ∃ k : Fin 4, y = (configurationSpace.comap (· + k) x.1, x.2 - k)

/-- The ordered configuration `(B₁, B₂, B₃, B₄)` of `T`, read from the tail of `B₁ → B₃`.
See more: fock-goncharov-moduli-local-systems, §5.6, unnumbered, p. 66, with Figure 5.1.
Catalogue: qt-def-triangulation-data-for-a-configuration-of-four-flags. -/
def TriangulatedQuadrilateral.toConfiguration :
    TriangulatedQuadrilateral n K → FlagConfiguration n K (Fin 4) :=
  Quot.lift (fun x => configurationSpace.comap (· + x.2) x.1) <| by
    rintro ⟨c, a⟩ _ ⟨k, rfl⟩
    induction c using Quotient.inductionOn with
    | h ψ => exact congrArg (Quotient.mk _) (funext fun i => congrArg ψ (by
        dsimp only; rw [add_assoc, sub_add_cancel]))

/-- The triangulation data of an ordered configuration `(B₁, B₂, B₃, B₄)`: the flags at the
vertices `0, 1, 2, 3` with diagonal `0 → 2`.
See more: fock-goncharov-moduli-local-systems, §5.6, unnumbered, p. 66, with Figure 5.1.
Catalogue: qt-def-triangulation-data-for-a-configuration-of-four-flags. -/
def TriangulatedQuadrilateral.ofConfiguration (c : FlagConfiguration n K (Fin 4)) :
    TriangulatedQuadrilateral n K := Quot.mk _ (c, 0)

/-- `(B₀, …, B_{m+3})` is `K_{>0}`-positive for a triangulation `T` of the `(m + 4)`-gon
(`PolygonTriangulation (m + 1)`, vertices `Fin (m + 1 + 3)`) if for each diagonal `(i, j)` of `T`,
with triangles `(i, k, j)`, `(j, l, i)` of `T` on its two sides, `(B_i, B_k, B_j, B_l)` is positive
(read from `i`, diagonal `i → j`). The polygon has at least four vertices: for triples positivity
is Definition 5.2a, `IsSemifieldPositiveTriple`.
See more: fock-goncharov-moduli-local-systems, Definition 5.3.
Catalogue: qt-def-k-0-positive-configuration-of-n-flags-via-a-triangulation. -/
def IsSemifieldPositiveAlong {m : ℕ} (T : PolygonTriangulation (m + 1))
    (P : Subgroup Kˣ) (c : FlagConfiguration n K (Fin (m + 1 + 3))) : Prop :=
  ∀ E ∈ T.diagonals, ∀ k l : Fin (m + 1 + 3), E.1.1 < k → k < E.1.2 → T.IsEdge E.1.1 k →
    T.IsEdge k E.1.2 → (l < E.1.1 ∨ E.1.2 < l) → T.IsEdge E.1.2 l → T.IsEdge l E.1.1 →
      IsSemifieldPositiveQuadruple n K P (configurationSpace.comap ![E.1.1, k, E.1.2, l] c)

/-- The signed permutation matrix `g` with `g e_k = ±e_{σ k}`, where `σ` lists the indices by
decreasing `d` and the sign on `e_0` makes `det g = 1`.
See more: fock-goncharov-moduli-local-systems, Definition 7.2, unnumbered use of a term not
re-defined on these pages.
Catalogue: qt-def-attracting-fixed-point-flag-of-a-hyperbolic-loxodromic-eleme. -/
def decreasingFrame (d : Fin (n + 1) → ℝ) : SpecialLinearGroup (Fin (n + 1)) ℝ :=
  ⟨(Tuple.sort fun i => -d i)⁻¹.permMatrix ℝ *
      diagonal (Function.update 1 0 (Equiv.Perm.sign (Tuple.sort fun i => -d i) : ℝ)), by
    rw [det_mul, det_permutation, det_diagonal, Fin.prod_univ_succ, Equiv.Perm.sign_inv]
    simp only [Function.update_self, ne_eq, Fin.succ_ne_zero, not_false_eq_true,
      Function.update_of_ne, Pi.one_apply, Finset.prod_const_one, mul_one, ← Int.cast_mul,
      ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]⟩

/-- The attracting flag of `h ∈ H⁰ ∩ H(ℝ_{>0})`, with eigenlines `⟨e_i⟩` ordered by decreasing
eigenvalue `h_ii`: `F_k = ⟨e_{σ 0}, …, e_{σ k}⟩`. For `h_00 > ⋯ > h_nn` it is `B⁺`.
See more: fock-goncharov-moduli-local-systems, Definition 7.2, unnumbered use of a term not
re-defined on these pages.
Catalogue: qt-def-attracting-fixed-point-flag-of-a-hyperbolic-loxodromic-eleme. -/
def attractingFlag (h : ((diagonalCartan (n := Fin (n + 1)) (R := ℝ)).regularPart ∩
    positiveCartan : Set (SpecialLinearGroup (Fin (n + 1)) ℝ))) : FlagVariety n ℝ :=
  QuotientGroup.mk (decreasingFrame n fun i =>
    ((h : SpecialLinearGroup (Fin (n + 1)) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i i)

end Matrix.SpecialLinearGroup
