import Canon.Skein.Teichmuller.FockGoncharov.PositiveFlag

noncomputable section
open MulAction Matrix
open scoped Classical

namespace Matrix.SpecialLinearGroup
variable (n : ℕ) (K : Type*) [Field K]

/-- `U_*^+` for `true`, `U_*^-` for `false`.
See more: fock-goncharov-moduli-local-systems, §5.6, unnumbered, pp. 66-67.
Catalogue: qt-con-positive-structure-on-u-u-h-from-a-pair-of-reduced-words. -/
def unipotentStar : Bool → Set (SpecialLinearGroup (Fin (n + 1)) K)
  | true => upperUnipotentStar n K
  | false => lowerUnipotentStar n K

/-- `(U_*^{s_0} × ⋯ × U_*^{s_{k-1}})/H`: tuples `u_j ∈ U_*^{s_j}` modulo simultaneous conjugation
by the diagonal `D ∈ GL_{n+1}(K)`, i.e. by FG's Cartan group of `PGL_{n+1}`.
See more: fock-goncharov-moduli-local-systems, §5.6, unnumbered, pp. 66-67.
Catalogue: qt-con-positive-structure-on-u-u-h-from-a-pair-of-reduced-words. -/
def starProductQuotient {k : ℕ} (s : Fin k → Bool) : Type _ :=
  Quot fun u v :
      {u : Fin k → SpecialLinearGroup (Fin (n + 1)) K // ∀ j, u j ∈ unipotentStar n K (s j)} =>
    ∃ d : Fin (n + 1) → Kˣ, ∀ j, diagonalConj n K d (u.1 j) = v.1 j

/-- The positive variety `V = U_*^+/H`, the quotient of `U_*^+` by conjugation by `H`.
See more: fock-goncharov-moduli-local-systems, §5.4, unnumbered, formulas (5.12)-(5.13).
Catalogue: qt-con-the-positive-variety-v-u-h-and-its-reduced-decomposition-coo. -/
abbrev positiveVariety : Type _ := starProductQuotient n K ![true]

/-- The action `a_k ↦ χ''_k(D) a_k = (d_{i_k} / d_{i_k + 1}) a_k` of `H` on the coordinates of the
word `i`, under which `ψ⁺_i` is equivariant for conjugation (`ψ⁻_i` for `D⁻¹`).
See more: fock-goncharov-moduli-local-systems, §5.4, unnumbered, formulas (5.12)-(5.13).
Catalogue: qt-con-the-positive-variety-v-u-h-and-its-reduced-decomposition-coo. -/
def wordCharacterAction (i : List (Fin n)) (d : Fin (n + 1) → Kˣ) (a : Fin i.length → Kˣ) :
    Fin i.length → Kˣ :=
  fun k => d (i.get k).castSucc * a k * (d (i.get k).succ)⁻¹

/-- `ψ̄_i : a ↦ [ψ⁺_i(a)] ∈ V`, on the coordinates `a` with `ψ⁺_i(a) ∈ U_*^+`; it is constant on
the orbits of `wordCharacterAction`, so it factors through `∏_α G_m^{i(α)}/G_m`.
See more: fock-goncharov-moduli-local-systems, §5.4, unnumbered, formulas (5.12)-(5.13).
Catalogue: qt-con-the-positive-variety-v-u-h-and-its-reduced-decomposition-coo. -/
def positiveVarietyChart (i : List (Fin n))
    (a : {a : Fin i.length → Kˣ //
      upperWordProduct n K i (fun k => a k) ∈ upperUnipotentStar n K}) :
    positiveVariety n K :=
  Quot.mk _ ⟨![upperWordProduct n K i fun k => a.1 k], fun j => by fin_cases j; exact a.2⟩

/-- The pairs `(k, l)`, `k < l`, of consecutive occurrences of one simple root in the word `i`.
See more: fock-goncharov-moduli-local-systems, §5.4, unnumbered, formulas (5.12)-(5.13).
Catalogue: qt-con-the-positive-variety-v-u-h-and-its-reduced-decomposition-coo. -/
def consecutiveOccurrences (i : List (Fin n)) : Set (Fin i.length × Fin i.length) :=
  {p | p.1 < p.2 ∧ i.get p.1 = i.get p.2 ∧ ∀ m, p.1 < m → m < p.2 → i.get m ≠ i.get p.1}

/-- The coordinates `t_{α,j} = a_{α,j+1} / a_{α,j}` on `∏_α G_m^{i(α)}/G_m`.
See more: fock-goncharov-moduli-local-systems, §5.4, unnumbered, formulas (5.12)-(5.13).
Catalogue: qt-con-the-positive-variety-v-u-h-and-its-reduced-decomposition-coo. -/
def wordRatioCoordinates (i : List (Fin n)) (a : Fin i.length → Kˣ) :
    consecutiveOccurrences n i → Kˣ :=
  fun p => a p.1.2 / a p.1.1

/-- The action of `H` on the coordinates `(a, b)` of `(ψ⁺_{i₁}(a), ψ⁻_{i₂}(b))`: by `χ''_k` on the
`i₁`-part and by its inverse on the `i₂`-part.
See more: fock-goncharov-moduli-local-systems, §5.6, unnumbered, pp. 66-67.
Catalogue: qt-con-positive-structure-on-u-u-h-from-a-pair-of-reduced-words. -/
def pairCharacterAction (i₁ i₂ : List (Fin n)) (d : Fin (n + 1) → Kˣ)
    (ab : (Fin i₁.length → Kˣ) × (Fin i₂.length → Kˣ)) :
    (Fin i₁.length → Kˣ) × (Fin i₂.length → Kˣ) :=
  (wordCharacterAction n K i₁ d ab.1, wordCharacterAction n K i₂ d⁻¹ ab.2)

/-- See more: fock-goncharov-moduli-local-systems, §5.6, unnumbered, pp. 66-67.
Catalogue: qt-con-positive-structure-on-u-u-h-from-a-pair-of-reduced-words. -/
def pairChart (i₁ i₂ : List (Fin n))
    (ab : {ab : (Fin i₁.length → Kˣ) × (Fin i₂.length → Kˣ) //
      upperWordProduct n K i₁ (fun k => ab.1 k) ∈ upperUnipotentStar n K ∧
        lowerWordProduct n K i₂ (fun k => ab.2 k) ∈ lowerUnipotentStar n K}) :
    starProductQuotient n K ![true, false] :=
  Quot.mk _ ⟨![upperWordProduct n K i₁ fun k => ab.1.1 k,
      lowerWordProduct n K i₂ fun k => ab.1.2 k],
    fun j => by fin_cases j; exacts [ab.2.1, ab.2.2]⟩

/-- `U̲_*^-(i) = ψ⁻_i(e × G_m^{i(α₁)-1} × ⋯)`: coordinate `1` at the first occurrence of each root.
See more: fock-goncharov-moduli-local-systems, §6.2, unnumbered, p. 79, formulas (6.5)-(6.6).
Catalogue: qt-con-normalized-representative-of-an-h-orbit-in-u-i-for-a-reduced. -/
def normalizedLowerCell (i : List (Fin n)) : Set (SpecialLinearGroup (Fin (n + 1)) K) :=
  {g | ∃ a : Fin i.length → Kˣ, (∀ k, (∀ m < k, i.get m ≠ i.get k) → a k = 1) ∧
    g = lowerWordProduct n K i fun k => a k}

/-- `U̲_*^+(i) = ψ⁺_i(⋯ × G_m^{i(α_r)-1} × e)`: coordinate `1` at the last occurrence of each root.
See more: fock-goncharov-moduli-local-systems, §6.2, unnumbered, p. 79, formulas (6.5)-(6.6).
Catalogue: qt-con-normalized-representative-of-an-h-orbit-in-u-i-for-a-reduced. -/
def normalizedUpperCell (i : List (Fin n)) : Set (SpecialLinearGroup (Fin (n + 1)) K) :=
  {g | ∃ a : Fin i.length → Kˣ, (∀ k, (∀ m, k < m → i.get m ≠ i.get k) → a k = 1) ∧
    g = upperWordProduct n K i fun k => a k}

/-- The normalized representative `v̲` (`s = true`, in `U̲_*^+(i)`) or `u̲` (`s = false`, in
`U̲_*^-(i)`) of the `H`-orbit of `u`: the point where the orbit meets the normalized cell; `u`
itself if the orbit misses the cell.
See more: fock-goncharov-moduli-local-systems, §6.2, unnumbered, p. 79, formulas (6.5)-(6.6).
Catalogue: qt-con-normalized-representative-of-an-h-orbit-in-u-i-for-a-reduced. -/
def normalizedRepresentative (s : Bool) (i : List (Fin n))
    (u : SpecialLinearGroup (Fin (n + 1)) K) :
    SpecialLinearGroup (Fin (n + 1)) K :=
  if h : ∃ v ∈ cond s (normalizedUpperCell n K i) (normalizedLowerCell n K i),
    ∃ d : Fin (n + 1) → Kˣ, diagonalConj n K d u = v then h.choose else u

/-- `c ∈ (Kˣ)ⁿ` is the edge invariant of `(B₁, B₂, B₃, B₄)` for `(i₋, i₊)`: `c_j = α_j(G₋⁻¹G₊)`
for the pinning frames `G± = g±D±` of `PGL_{n+1}(K)` (`g± ∈ SL_{n+1}(K)`, `D± = diag(d±)`), where
`(B₁, B₂, B₃) = G₊(B⁻, v̲⁻¹B⁻, B⁺)` (`p⁻_{(B₁,B₂,B₃)}(B₁, B₃) = G₊`) and
`(B₁, B₃, B₄) = G₋(B⁻, B⁺, u̲B⁺)` (`p⁺_{(B₁,B₃,B₄)}(B₁, B₃) = G₋`), normalized `v̲`, `u̲`. With
`h = g₋⁻¹g₊ ∈ H(SL)`, `c_j = α_j(h) · α_j(d₊) / α_j(d₋)`, `α_j(d) = d_j / d_{j+1}`.
See more: fock-goncharov-moduli-local-systems, §6.2, unnumbered, p. 80, formula (6.8).
Catalogue: qt-con-the-edge-invariant-of-a-quadrilateral-of-flags-defined-via-t. -/
def IsEdgeInvariant (iMinus iPlus : List (Fin n)) (x : Fin 4 → FlagVariety n K) (c : Fin n → Kˣ) :
    Prop :=
  IsLongestWord iMinus ∧ IsLongestWord iPlus ∧ ∃ h ∈ diagonalCartan (n := Fin (n + 1)) (R := K),
    ∃ dPlus dMinus : Fin (n + 1) → Kˣ,
    (∀ j, (h : Matrix _ _ K) j.castSucc j.castSucc * dPlus j.castSucc * dMinus j.succ =
      c j * (h : Matrix _ _ K) j.succ j.succ * dPlus j.succ * dMinus j.castSucc) ∧
    ∃ gPlus gMinus v u : SpecialLinearGroup (Fin (n + 1)) K, v ∈ normalizedUpperCell n K iPlus ∧
      u ∈ normalizedLowerCell n K iMinus ∧
      ![x 0, x 1, x 2] = gPlus •
        ![flagMinus n K, (diagonalConj n K dPlus v)⁻¹ • flagMinus n K, flagPlus n K] ∧
      ![x 0, x 2, x 3] = gMinus •
        ![flagMinus n K, flagPlus n K, diagonalConj n K dMinus u • flagPlus n K] ∧
      gPlus = gMinus * h

/-- The edge invariant `h_{(i₋,i₊)}(B₁, B₂, B₃, B₄)` in simple-root coordinates; `1` off its domain.
See more: fock-goncharov-moduli-local-systems, §6.2, unnumbered, p. 80, formula (6.8).
Catalogue: qt-con-the-edge-invariant-of-a-quadrilateral-of-flags-defined-via-t. -/
def edgeInvariant (iMinus iPlus : List (Fin n)) (x : Fin 4 → FlagVariety n K) : Fin n → Kˣ :=
  if h : ∃ c, IsEdgeInvariant n K iMinus iPlus x c then h.choose else 1

/-- `p_e(v₊, u₋) ∈ H` for `π : U → U/[U, U]` and `Ψ` the transpose:
`α_j(p_e) = (Ψv₊)_{j+1,j} · (u₋)_{j+1,j}`, the `H`-invariant pairing of `π(Ψv₊)`, `π(u₋)` in
`R*_{U⁻}` (`Ψ` reverses the `H`-action, so the quotient is not invariant); `1` off `R*_{U⁻}`.
See more: fock-goncharov-moduli-local-systems, p. 68, prose, formula (5.26).
Catalogue: qt-con-the-h-valued-invariant-p-e-of-an-oriented-diagonal-of-a-flag. -/
def diagonalEdgeInvariant (v u : SpecialLinearGroup (Fin (n + 1)) K) : Fin n → Kˣ :=
  if h : ∀ j : Fin n,
    (v : Matrix _ _ K) j.castSucc j.succ * (u : Matrix _ _ K) j.succ j.castSucc ≠ 0
  then fun j => Units.mk0 _ (h j) else 1

/-- `p_e` on `Conf_4(B)` through `i_T`: `p_e(v, u)` for `(B₁, …, B₄) = (B⁻, v⁻¹B⁻, B⁺, uB⁺)`,
`v ∈ U_*^+`, `u ∈ U_*^-`, diagonal `e = B₁ → B₃`; `1` off the image of `i_T`.
See more: fock-goncharov-moduli-local-systems, p. 68, prose, formula (5.26).
Catalogue: qt-con-the-h-valued-invariant-p-e-of-an-oriented-diagonal-of-a-flag. -/
def quadrupleEdgeInvariant (c : FlagConfiguration n K (Fin 4)) : Fin n → Kˣ :=
  if h : ∃ vu : SpecialLinearGroup (Fin (n + 1)) K × SpecialLinearGroup (Fin (n + 1)) K,
    vu.1 ∈ upperUnipotentStar n K ∧ vu.2 ∈ lowerUnipotentStar n K ∧ configurationSpace.mk
      ![flagMinus n K, vu.1⁻¹ • flagMinus n K, flagPlus n K, vu.2 • flagPlus n K] = c
  then diagonalEdgeInvariant n K h.choose.1 h.choose.2 else 1

/-- `(u₋, v₊, w₊) ↦ (B⁻, v₊⁻¹B⁻, v₊⁻¹w₊⁻¹B⁻, B⁺, u₋B⁺) ∈ Conf_5(B)` (5.28).
See more: fock-goncharov-moduli-local-systems, §5.9, unnumbered, p. 71, formula (5.28).
Catalogue: qt-con-alternative-parametrisation-of-conf-5-b-via-u-x-u-x-u. -/
def pentagonConfiguration (u v w : SpecialLinearGroup (Fin (n + 1)) K) :
    FlagConfiguration n K (Fin 5) :=
  configurationSpace.mk ![flagMinus n K, v⁻¹ • flagMinus n K, (v⁻¹ * w⁻¹) • flagMinus n K,
    flagPlus n K, u • flagPlus n K]

/-- The chart `(a, b, c) ↦ (5.28)(ψ⁻_{i₁}(a), ψ⁺_{i₂}(b), ψ⁺_{i₃}(c))` of the positive atlas on
`Conf_5(B)` induced by those on `U_*^±`.
See more: fock-goncharov-moduli-local-systems, §5.9, unnumbered, p. 71, formula (5.28).
Catalogue: qt-con-alternative-parametrisation-of-conf-5-b-via-u-x-u-x-u. -/
def pentagonChart (i₁ i₂ i₃ : List (Fin n)) (a : Fin i₁.length → Kˣ) (b : Fin i₂.length → Kˣ)
    (c : Fin i₃.length → Kˣ) : FlagConfiguration n K (Fin 5) :=
  pentagonConfiguration n K (lowerWordProduct n K i₁ fun k => a k)
    (upperWordProduct n K i₂ fun k => b k) (upperWordProduct n K i₃ fun k => c k)

/-- `ϕ_T : Conf_5(B) → Conf_3(B)³ × H²` for the fan `T` at `B₁` (5.27): the triangles
`(B₁, B₂, B₃)`, `(B₁, B₃, B₄)`, `(B₁, B₄, B₅)` and `p_{e₁₃}(B₁, …, B₄)`, `p_{e₁₄}(B₁, B₃, B₄, B₅)`.
See more: fock-goncharov-moduli-local-systems, §5.9, unnumbered, p. 70, formula (5.27).
Catalogue: qt-con-positive-atlas-on-conf-5-b-via-a-pentagon-triangulation. -/
def pentagonDecomposition (c : FlagConfiguration n K (Fin 5)) :
    (FlagConfiguration n K (Fin 3) × FlagConfiguration n K (Fin 3) ×
      FlagConfiguration n K (Fin 3)) ×
      (Fin n → Kˣ) × (Fin n → Kˣ) :=
  ((configurationSpace.comap ![0, 1, 2] c, configurationSpace.comap ![0, 2, 3] c,
      configurationSpace.comap ![0, 3, 4] c),
    quadrupleEdgeInvariant n K (configurationSpace.comap ![0, 1, 2, 3] c),
    quadrupleEdgeInvariant n K (configurationSpace.comap ![0, 2, 3, 4] c))

end Matrix.SpecialLinearGroup
