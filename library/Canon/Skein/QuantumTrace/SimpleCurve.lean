import Canon.Skein.Surface.ArcCurve
import Canon.Skein.QuantumTrace.Bonahon
import Canon.Skein.QuantumTorus.ChekhovFockTriangulated
import Canon.Topology.Isotopy

noncomputable section

open Set unitInterval

namespace CombinatorialTriangulation
variable (Δ : CombinatorialTriangulation)

/-- The lattice embedding `ϕ : K_Δ ↪ ∏_{T ∈ F(Δ)} K_T`, `k ↦ (k_T)_T` with `k_T(e_T) = k(e)` for
the side `e_T` of `T` carrying the edge `e`; `K_T` is the balanced lattice of a single triangle.
See more: korinman-unicity-reduced-stated, p. 19, prose.
Catalogue: qt-con-the-lattice-embedding-k-into-the-product-over-faces. -/
def faceLatticeEmbedding : Δ.balancedMaps →ₗ[ℤ] Δ.Face → (disjointTriangles Unit).balancedMaps :=
  LinearMap.pi fun T =>
    { toFun := fun k => ⟨fun p => k.1 (Δ.side T p.2), fun _ => k.2 T⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- Hiatt's trace polynomial `Tr(P₁ S(x_{e₁}) ⋯ Pₙ S(x_{eₙ}))` of a crossing word in
`ℤ[x_e^{±1/2}]` (`x^{k/2}` the basis element `k`): the `m`-th letter `(f, i, j)` is a passage
through the face `f` in by its side `i`, out by its side `j`, giving `P_m = crossingMatrix i j 0`
(`L` if `j = i + 2`, `R` if `j = i + 1`) and `S(x_e) = diag(x_e^{1/2}, x_e^{-1/2})`, `e` the edge
of the exit side `j`. The empty word gives `2`.
See more: hiatt-quantum-traces, p. 18, prose (inside the proof of Theorem 33).
See more: hiatt-quantum-traces, p. 5, prose (inside the proof of Proposition 8).
Catalogue: qt-def-quantum-trace-function-t-of-a-simple-closed-curve-relative-t. -/
def crossingWordTrace {n : ℕ} (w : Fin n → Δ.Face × Fin 3 × Fin 3) :
    AddMonoidAlgebra ℤ (Δ.Edge → ℤ) :=
  Matrix.trace (List.ofFn fun m =>
    (crossingMatrix (w m).2.1 (w m).2.2 0).map (Int.cast : ℤ → AddMonoidAlgebra ℤ (Δ.Edge → ℤ)) *
      Matrix.diagonal ![AddMonoidAlgebra.single (Pi.single (Δ.side (w m).1 (w m).2.2) 1) 1,
        AddMonoidAlgebra.single (Pi.single (Δ.side (w m).1 (w m).2.2) (-1)) 1]).prod

variable {Δ} {X : Type*} [TopologicalSpace X]

/-- `w` is a normal crossing word of the closed curve `α` relative to `T`: `w` is empty and `α`
misses every edge, or a loop `γ`, injective on `[0, 1)`, traces `α` from a crossing, meets the
edges exactly at `γ(t₀), …, γ(tₙ)` (`0 = t₀ < ⋯ < tₙ = 1`), and its `m`-th arc `γ|[t_m, t_{m+1}]`
lifts (continuously) to the face `f` of `w m = (f, i, j)`, from its side `i` to its side `j ≠ i`
through the open face; consecutive letters are glued across an edge, cyclically (letter `n - 1`
is followed by letter `0`): the exit side `(f, j)` of letter `m` and the entry side `(f', i')` of
letter `m + 1` are two different sides carrying one edge, so the curve crosses that edge.
See more: hiatt-quantum-traces, p. 18, prose (inside the proof of Theorem 33).
Catalogue: qt-def-quantum-trace-function-t-of-a-simple-closed-curve-relative-t. -/
def IdealRealization.IsCrossingWord (T : Δ.IdealRealization X) (α : Set X) {n : ℕ}
    (w : Fin n → Δ.Face × Fin 3 × Fin 3) : Prop :=
  (n = 0 ∧ ∀ e, Disjoint α (T.edge e)) ∨
  ∃ (γ : C(I, X)) (t : Fin (n + 1) → I), γ 0 = γ 1 ∧ InjOn γ (Ico 0 1) ∧ range γ = α ∧
    StrictMono t ∧ t 0 = 0 ∧ t (Fin.last n) = 1 ∧ γ ⁻¹' (⋃ e, T.edge e) = range t ∧
    ∀ m : Fin n, (w m).2.1 ≠ (w m).2.2 ∧
      Δ.side (w m).1 (w m).2.2 = Δ.side (w (finRotate n m)).1 (w (finRotate n m)).2.1 ∧
      ((w m).1, (w m).2.2) ≠ ((w (finRotate n m)).1, (w (finRotate n m)).2.1) ∧
      ∃ δ : I → {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1},
        ContinuousOn δ (Icc (t m.castSucc) (t m.succ)) ∧
        (∀ s ∈ Icc (t m.castSucc) (t m.succ), T.toFun ⟨(w m).1, δ s⟩ = γ s) ∧
        (∃ u, (δ (t m.castSucc)).1 = triangleEdge (w m).2.1 u) ∧
        (∃ u, (δ (t m.succ)).1 = triangleEdge (w m).2.2 u) ∧
        ∀ s ∈ Ioo (t m.castSucc) (t m.succ), ∀ j, 0 < (δ s).1.1 j

open Classical in
/-- The classical trace `T_α` relative to `λ = T` as a Laurent polynomial in the `x_e^{1/2}`: the
trace polynomial of a normal crossing word of a curve isotopic to `α` (`0` if there is none).
See more: hiatt-quantum-traces, p. 18, prose (inside the proof of Theorem 33).
Catalogue: qt-def-quantum-trace-function-t-of-a-simple-closed-curve-relative-t. -/
def IdealRealization.traceLaurent (T : Δ.IdealRealization X) (α : Set X) :
    AddMonoidAlgebra ℤ (Δ.Edge → ℤ) :=
  if h : ∃ (h : X ≃ₜ X) (n : ℕ) (w : Fin n → Δ.Face × Fin 3 × Fin 3),
      (Homeomorph.refl X).IsotopicB h ∧ T.IsCrossingWord (h '' α) w then
    Δ.crossingWordTrace h.choose_spec.choose_spec.choose
  else 0

variable (R : Type*) [CommRing R]

/-- The Weyl quantisation `Σ c_k x^{k/2} ↦ Σ c_k [Z^k]` into `T^ω_λ`, `ω = q^{1/4}`:
`[Z_{e₁} ⋯ Z_{e_r}] = q^{-¼ Σ_{j<l} σ_{e_j e_l}} Z_{e₁} ⋯ Z_{e_r}`, which is the monomial `Z_k`.
Hiatt's `σ_ij` is `σ = -weilPetersson`, and his `Z_i Z_j = q^{σ_ij/2} Z_j Z_i` is
`Z_a Z_b = ω^{2σ(a,b)} Z_b Z_a`.
See more: hiatt-quantum-traces, p. 18, prose (inside the proof of Theorem 33).
See more: hiatt-quantum-traces, p. 5, prose (Section 5, σ_ij); p. 6, (1.1); p. 7, Definition 13.
Catalogue: qt-def-quantum-trace-function-t-of-a-simple-closed-curve-relative-t. -/
def weylQuantization (ω : Rˣ) : AddMonoidAlgebra ℤ (Δ.Edge → ℤ) →ₗ[ℤ] Δ.SquareRootTorus R ω :=
  (AddMonoidAlgebra.basis (Δ.Edge → ℤ) ℤ).constr ℤ (LinearMap.BilinForm.QuantumTorus.monomial R ω _)

end CombinatorialTriangulation
