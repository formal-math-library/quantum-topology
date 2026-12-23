import Canon.Algebra.Lie.SLTwoTriple.Kostant

noncomputable section

namespace Matrix

variable {k S : Type*} [Field k] [CommRing S] [Algebra k S] {n ι : Type*} [Fintype n]
  [DecidableEq n] [Fintype ι]

/-- The gauge action of `g ∈ GL_n(S)` on `∂ + A`: `A ↦ g A g⁻¹ - (∂ g) g⁻¹`, the matrix form of
`HopfAlgebra.gaugeTransform`; (8.8) restricts it to upper triangular `g`.
See more: frenkel-lectures-langlands-cft, §8.3, p. 90, prose, formula (8.8).
Catalogue: rt-con-space-general-matrix-differential-operators-gauge-action-upp. -/
def gaugeTransform (D : Derivation k S S) (g : GeneralLinearGroup n S) (A : Matrix n n S) :
    Matrix n n S :=
  (g : Matrix n n S) * A * (↑g⁻¹ : Matrix n n S) - (g : Matrix n n S).map D * (↑g⁻¹ : Matrix n n S)

/-- The space (8.8): `∂ + A` with `A` zero strictly below the subdiagonal and nowhere vanishing
(unit) entries `+` on the subdiagonal, arbitrary on and above the diagonal.
See more: frenkel-lectures-langlands-cft, §8.3, p. 90, prose, formula (8.8).
Catalogue: rt-con-space-general-matrix-differential-operators-gauge-action-upp. -/
def IsGeneralOperMatrix {m : ℕ} (A : Matrix (Fin m) (Fin m) S) : Prop :=
  (∀ i j : Fin m, (j : ℕ) + 1 < i → A i j = 0) ∧ ∀ i j : Fin m, (i : ℕ) = j + 1 → IsUnit (A i j)

/-- The Drinfeld–Sokolov matrix (8.7) of the `sl_{m+1}`-operator
`∂_t^{m+1} - u_1 ∂_t^{m-1} + ⋯`: `u_1, …, u_m` in the top row after the corner, `1` on the
subdiagonal, `0` elsewhere (`m = 0`: the `1 × 1` zero matrix, the operator `∂_t`).
See more: frenkel-lectures-langlands-cft, §8.3, p. 90, prose, formula (8.7).
Catalogue: rt-con-drinfeld-sokolov-construction. -/
def drinfeldSokolov {m : ℕ} (u : Fin m → S) : Matrix (Fin (m + 1)) (Fin (m + 1)) S :=
  of fun i j => if (i : ℕ) = j + 1 then 1 else
    if h : (i : ℕ) = 0 ∧ 0 < (j : ℕ) then u ⟨j - 1, by have := j.isLt; omega⟩ else 0

/-- The relative position `∇/F_B` of `∇ = ∂ + A` and the trivialised `B`-reduction: the class of
`∇ - ∂ = A` in `M_n(S)/𝔟(S)`, a `(𝔤/𝔟)`-valued one-form (`dt` suppressed).
See more: frenkel-gaitsgory-local-geometric-langlands, §1.1, unnumbered.
See more: frenkel-langlands-loop-groups, §4.2.1, unnumbered, p. 109.
Catalogue: rt-con-relative-position-connection-borel-reduction. -/
def relativePosition (𝔟 : Submodule k (Matrix n n k)) (A : Matrix n n S) :
    Matrix n n S ⧸ Submodule.span S ((fun x : Matrix n n k => x.map (algebraMap k S)) '' 𝔟) :=
  Submodule.mkQ _ A

/-- `F_B` is transversal to `∇ = ∂ + A`: `∇/F_B` lies in `O_{F_B} ⊗ ω`, i.e. equals the class
of `Σ ψ_i f_i` for nowhere vanishing (unit) `ψ_i`. With `ι` empty (a torus) it says `A ∈ 𝔟(S)`.
See more: frenkel-langlands-loop-groups, §4.2.1, unnumbered, p. 109.
Catalogue: rt-def-transversality-borel-reduction-connection. -/
def IsTransversal (𝔟 : Submodule k (Matrix n n k)) (f : ι → Matrix n n k) (A : Matrix n n S) :
    Prop :=
  ∃ ψ : ι → Sˣ, relativePosition 𝔟 A =
    relativePosition 𝔟 (∑ i, (ψ i : S) • (f i).map (algebraMap k S))

/-- A `𝔤`-oper `(F, ∇, F_B)` on the chart in a trivialisation of `F_B`: `∇ = ∂ + A` with
`A ∈ 𝔤(S)` and `F_B` transversal to `∇`, i.e. `A = Σ ψ_i f_i + v`, `ψ_i ∈ Sˣ`, `v ∈ 𝔟(S)` (8.9).
See more: frenkel-gaitsgory-local-geometric-langlands, §1.1, unnumbered, prose (after [BD1] 3.1).
See more: frenkel-langlands-loop-groups, §4.2.1, unnumbered, p. 109.
See more: frenkel-gaitsgory-local-geometric-langlands, §1.6, unnumbered.
Catalogue: rt-def-oper-3.
Catalogue: rt-def-oper-4.
Catalogue: rt-def-oper-5. -/
def IsOperForm (𝔤 𝔟 : Submodule k (Matrix n n k)) (f : ι → Matrix n n k) (A : Matrix n n S) :
    Prop :=
  A ∈ Submodule.span S ((fun x : Matrix n n k => x.map (algebraMap k S)) '' 𝔤) ∧
    IsTransversal 𝔟 f A

/-- The gauge relation on forms (8.9): `∂ + A'` is the `B(S)`-gauge transform of `∂ + A`,
`A' = g A g⁻¹ - (∂ g) g⁻¹` for some `g ∈ B(S)` (a change of trivialisation of `F_B`).
See more: frenkel-gaitsgory-local-geometric-langlands, §1.6, unnumbered.
See more: frenkel-lectures-langlands-cft, §8.3, unnumbered, following [13].
Catalogue: rt-def-oper-3.
Catalogue: rt-def-oper-8. -/
def CoordOper.GaugeRel (𝔤 𝔟 : Submodule k (Matrix n n k)) (f : ι → Matrix n n k)
    (B : Subgroup (GeneralLinearGroup n S)) (D : Derivation k S S)
    (A A' : {A : Matrix n n S // IsOperForm 𝔤 𝔟 f A}) : Prop :=
  ∃ g ∈ B, gaugeTransform D g A.1 = A'.1

/-- `Op_𝔤(U)` on a chart: forms (8.9) modulo `B(S)`-gauge (`CoordOper.GaugeRel`),
`A ~ g A g⁻¹ - (∂ g) g⁻¹`, `g ∈ B(S)`. For `G` not of adjoint type, `Op_G(U)` (FG §1.6).
See more: frenkel-gaitsgory-local-geometric-langlands, §1.6, unnumbered.
See more: frenkel-gaitsgory-local-geometric-langlands, §1.1, unnumbered, prose (after [BD1] 3.1).
See more: frenkel-langlands-loop-groups, §4.2.1, unnumbered, p. 109.
See more: frenkel-lectures-langlands-cft, §8.3, unnumbered, following [13].
Catalogue: rt-def-oper-3.
Catalogue: rt-def-oper-4.
Catalogue: rt-def-oper-5.
Catalogue: rt-def-oper-8. -/
def CoordOper (𝔤 𝔟 : Submodule k (Matrix n n k)) (f : ι → Matrix n n k)
    (B : Subgroup (GeneralLinearGroup n S)) (D : Derivation k S S) : Type _ :=
  Quot (CoordOper.GaugeRel 𝔤 𝔟 f B D)

/-- The oper `[∂ + A] ∈ Op_𝔤(U)` of a form `∂ + A` of shape (8.9): its `B(S)`-gauge class.
See more: frenkel-lectures-langlands-cft, §8.3, unnumbered, following [13].
Catalogue: rt-def-oper-8. -/
def CoordOper.mk {𝔤 𝔟 : Submodule k (Matrix n n k)} {f : ι → Matrix n n k}
    (B : Subgroup (GeneralLinearGroup n S)) (D : Derivation k S S) (A : Matrix n n S)
    (hA : IsOperForm 𝔤 𝔟 f A) : CoordOper 𝔤 𝔟 f B D :=
  Quot.mk _ ⟨A, hA⟩

/-- The Drinfeld–Sokolov canonical form (64) `∇ = d/dt + i(f) + Σ_j u_j(t) e_j` on the trivial
bundle over `Spec S` (`S = O`: `u_j = Σ_k u_jk t^k`), for `p = i(f)` of a principal
`i : sl₂ → 𝔤` and a basis `e_1 = i(e), e_2, …` of `ker ad i(e)` (assumed, not encoded).
See more: beilinson-drinfeld-hitchin, §3.5.6, unnumbered.
Catalogue: rt-con-drinfeld-sokolov-coordinates-space-opers. -/
def drinfeldSokolovForm {r : ℕ} (p : Matrix n n k) (e : Fin r → Matrix n n k) (u : Fin r → S) :
    Matrix n n S :=
  p.map (algebraMap k S) + ∑ j, u j • (e j).map (algebraMap k S)

end Matrix

namespace LieAlgebra

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] {ι : Type*} [Fintype ι]

/-- `e` is the multiset of exponents `d_1, …, d_ℓ` of `𝔤`: `Z(𝔤)` (equivalently `S(𝔤)^𝔤`) is
freely generated by homogeneous invariants of orders `d_i + 1` (char 0). For `sl_n`:
`1, …, n - 1`.
See more: frenkel-langlands-loop-groups, §2.1.1, unnumbered (following Theorem 2.1.1).
See more: frenkel-lectures-langlands-cft, §8.3, unnumbered.
Catalogue: rt-def-exponents-simple-lie-algebra. -/
def IsExponents [CharZero K] (B : Module.Basis ι K L) (e : Multiset ℕ) : Prop :=
  IsFundamentalDegrees B (e.map (· + 1))

end LieAlgebra

namespace CartanMatrix

/-- The lacing number `r^∨`: the maximal number `a_ij a_ji` of edges joining two vertices
`i ≠ j` of the Dynkin diagram of the Cartan matrix `A`; `1` when no two vertices are joined.
See more: frenkel-lectures-langlands-cft, §8.6, unnumbered, cited from [100].
Catalogue: rt-def-lacing-number. -/
def lacingNumber {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ) : ℕ :=
  max 1 (Finset.univ.sup fun p : ι × ι => if p.1 = p.2 then 0 else (A p.1 p.2 * A p.2 p.1).toNat)

end CartanMatrix
