import Canon.Skein.Teichmuller.Decorated
import Canon.Geometry.Manifold.Symplectic.Hamiltonian
import Canon.Lemmas.Skein.Triangulation.NotCompact
import Mathlib.Algebra.Order.Positive.Field
import Mathlib.Analysis.SpecialFunctions.Log.Basic

noncomputable section

open Set CombinatorialTriangulation Filter Classical

local notation "ℝ₊" => {x : ℝ // 0 < x}

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- The wedge `φ ∧ ψ : (v, w) ↦ φ v ψ w - ψ v φ w` of two linear forms.
See more: kashaev-quantization-teichmuller, §1.2, unnumbered (eq. 1-2).
Catalogue: qt-con-the-principal-bundle-r-tau-of-edge-coordinates. -/
def Module.Dual.wedge {V : Type*} [AddCommGroup V] [Module ℝ V] (φ ψ : Module.Dual ℝ V) :
    LinearMap.BilinForm ℝ V :=
  (LinearMap.mul ℝ ℝ).compl₁₂ φ ψ - (LinearMap.mul ℝ ℝ).compl₁₂ ψ φ

/-- `P ℝ₊^X = ℝ₊^X / ℝ₊`: positive functions on `X` modulo the constant ones.
See more: kashaev-quantization-teichmuller, §1.3, unnumbered (eq. 5-7).
Catalogue: qt-con-the-principal-bundle-s-tau-of-triangle-coordinates. -/
abbrev ProjPositive (X : Type*) : Type _ :=
  (X → ℝ₊) ⧸ (MonoidHom.pi fun _ : X => MonoidHom.id ℝ₊).range

/-- The data of a principal bundle with invariant 2-form on the positive torus `ℝ₊^X`: `G` acts by
`g • c = structureHom g * c`, and the 2-form is `logForm` in the coordinates `d ln x`. This is not
an object of `P`: freeness of the action (injectivity of `structureHom`) and the smooth structure
are not recorded.
See more: kashaev-quantization-teichmuller, §1.2, unnumbered (eq. 1-2).
See more: kashaev-quantization-teichmuller, §1.3, unnumbered (eq. 5-7).
Catalogue: qt-con-the-principal-bundle-r-tau-of-edge-coordinates.
Catalogue: qt-con-the-principal-bundle-s-tau-of-triangle-coordinates. -/
structure PositiveTorusBundle (X G : Type*) [CommGroup G] where
  /-- The action, by translation. -/ structureHom : G →* (X → ℝ₊)
  /-- The invariant 2-form in the coordinates `d ln x`. -/ logForm : LinearMap.BilinForm ℝ (X → ℝ)
  logForm_self : ∀ v, logForm v v = 0

namespace PositiveTorusBundle
variable {X G : Type*} [CommGroup G] (B : PositiveTorusBundle X G)

/-- The base `ℝ₊^X / G` of the bundle, the orbit space of the structure group.
See more: kashaev-quantization-teichmuller, §1.2, unnumbered (eq. 1-2).
Catalogue: qt-con-the-principal-bundle-r-tau-of-edge-coordinates. -/
abbrev Base : Type _ := (X → ℝ₊) ⧸ B.structureHom.range

/-- The 2-form at `c` on `v, w ∈ ℝ^X = T_c ℝ₊^X`: `logForm` on `(v_x / c_x)_x`, `(w_x / c_x)_x`.
See more: kashaev-quantization-teichmuller, §1.2, unnumbered (eq. 1-2).
Catalogue: qt-con-the-principal-bundle-r-tau-of-edge-coordinates. -/
def form (c : X → ℝ₊) : LinearMap.BilinForm ℝ (X → ℝ) :=
  B.logForm.compl₁₂ (LinearMap.pi fun x => (c x : ℝ)⁻¹ • LinearMap.proj (φ := fun _ => ℝ) x)
    (LinearMap.pi fun x => (c x : ℝ)⁻¹ • LinearMap.proj (φ := fun _ => ℝ) x)

end PositiveTorusBundle

namespace PuncturedSurface.IdealTriangulation
variable {S : PuncturedSurface 𝓝 F} (τ : S.IdealTriangulation)

/-- An ideal triangulation with a face needs a puncture, as a compact surface has none. -/
theorem nonempty_punctures (T : τ.1.Face) : Nonempty S.punctures := by
  by_contra h
  have h0 : S.punctures = ∅ := Finset.not_nonempty_iff_eq_empty.1 fun ⟨p, hp⟩ => h ⟨⟨p, hp⟩⟩
  have := S.compactSpace
  have hc : IsCompact S.carrier := by simpa [PuncturedSurface.carrier, h0] using isCompact_univ
  exact τ.2.not_compactSpace T (isCompact_iff_compactSpace.1 hc)

/-- The puncture at the vertex `vᵢ` of the face `T`: the limit in `S̄` of the face map at `vᵢ` (a
fixed puncture if there is none, which does not happen for an ideal triangulation).
See more: kashaev-quantization-teichmuller, §1.2, unnumbered (eq. 1-2).
Catalogue: qt-con-the-principal-bundle-r-tau-of-edge-coordinates. -/
def cornerPuncture (T : τ.1.Face) (i : Fin 3) : S.punctures :=
  if h : ∃ p : S.punctures, Tendsto (fun x => (τ.2.toFun ⟨T, x⟩ : F))
      (comap Subtype.val (nhds ⟨Pi.single i 1, single_mem_stdSimplex ℝ i⟩)) (nhds (p : F))
  then h.choose else Classical.choice (τ.nonempty_punctures T)

/-- A side `(T, i)` carrying the edge `c`; it runs from `vᵢ` to `v_{i+1}`.
See more: kashaev-quantization-teichmuller, §1.2, unnumbered (eq. 1-2).
Catalogue: qt-con-the-principal-bundle-r-tau-of-edge-coordinates. -/
def edgeSide (c : τ.1.Edge) : τ.1.Face × Fin 3 :=
  (Nat.card_pos_iff (α := {p : τ.1.Face × Fin 3 // τ.1.side p.1 p.2 = c}) |>.1 (by
    rcases List.mem_cons.1 (τ.1.card_side c) with h | h <;> simp_all)).1.some.1

/-- The action `f*(c) = f(c₀) f(c₁) c` of `ℝ₊^V` on `ℝ₊^τ`, `c₀, c₁` the ends of `edgeSide c`.
See more: kashaev-quantization-teichmuller, §1.2, unnumbered (eq. 1-2).
Catalogue: qt-con-the-principal-bundle-r-tau-of-edge-coordinates. -/
def edgeStructureHom : (S.punctures → ℝ₊) →* (τ.1.Edge → ℝ₊) :=
  MonoidHom.pi fun c =>
    Pi.evalMonoidHom (fun _ => ℝ₊) (τ.cornerPuncture (τ.edgeSide c).1 (τ.edgeSide c).2) *
      Pi.evalMonoidHom (fun _ => ℝ₊) (τ.cornerPuncture (τ.edgeSide c).1 ((τ.edgeSide c).2 + 1))

/-- `R(τ)`: the principal `ℝ₊^V`-bundle `ℝ₊^τ` with the form `α_τ = ∑ d ln a ∧ d ln b + d ln b ∧
d ln c + d ln c ∧ d ln a`, over the faces with sides `a, b, c` clockwise.
See more: kashaev-quantization-teichmuller, §1.2, unnumbered (eq. 1-2).
Catalogue: qt-con-the-principal-bundle-r-tau-of-edge-coordinates. -/
def edgeCoordinates : PositiveTorusBundle τ.1.Edge (S.punctures → ℝ₊) where
  structureHom := τ.edgeStructureHom
  logForm := ∑ T, ∑ i : Fin 3, Module.Dual.wedge (LinearMap.proj (φ := fun _ => ℝ)
    (τ.1.side T (i + 1))) (LinearMap.proj (φ := fun _ => ℝ) (τ.1.side T i))
  logForm_self v := by
    simp only [Module.Dual.wedge, LinearMap.coe_sum, Finset.sum_apply, LinearMap.sub_apply,
      Finset.sum_sub_distrib, LinearMap.compl₁₂_apply, LinearMap.coe_proj, Function.eval,
      LinearMap.mul_apply_apply, mul_comm, sub_self]

end PuncturedSurface.IdealTriangulation

namespace PuncturedSurface.DecoratedIdealTriangulation
variable {S : PuncturedSurface 𝓝 F} (τ : S.DecoratedIdealTriangulation)

/-- The puncture `k_t` at the corner `k_t` of the decorated triangle `t`.
See more: kashaev-quantization-teichmuller, §1.3, unnumbered (eq. 5-7).
Catalogue: qt-con-the-principal-bundle-s-tau-of-triangle-coordinates. -/
def puncture (t : τ.triangulation.1.Face) (k : Fin 3) : S.punctures :=
  PuncturedSurface.IdealTriangulation.cornerPuncture τ.triangulation t (τ.cornerVertex t k)

/-- The action `f*(t) = (t₁ f(1_t)/f(2_t), t₂ f(1_t)/f(0_t))` of `P ℝ₊^V` on `ℝ₊^{τ̇ × Fin 2}`.
See more: kashaev-quantization-teichmuller, §1.3, unnumbered (eq. 5-7).
Catalogue: qt-con-the-principal-bundle-s-tau-of-triangle-coordinates. -/
def triangleStructureHom : ProjPositive S.punctures →* (τ.triangulation.1.Face × Fin 2 → ℝ₊) :=
  QuotientGroup.lift _ (MonoidHom.pi fun p => Pi.evalMonoidHom (fun _ => ℝ₊) (τ.puncture p.1 1) /
      Pi.evalMonoidHom (fun _ => ℝ₊) (τ.puncture p.1 (if p.2 = 0 then 2 else 0)))
    (by
      rintro _ ⟨a, rfl⟩
      exact MonoidHom.mem_ker.2 (funext fun p => by
        simp only [MonoidHom.pi_apply, MonoidHom.div_apply, Pi.evalMonoidHom_apply,
          MonoidHom.id_apply, div_self', Pi.one_apply]))

/-- `S(τ)`: the principal `P ℝ₊^V`-bundle `ℝ₊^τ̇ × ℝ₊^τ̇`, with `β_τ = ∑_t d ln t₁ ∧ d ln t₂`.
See more: kashaev-quantization-teichmuller, §1.3, unnumbered (eq. 5-7).
Catalogue: qt-con-the-principal-bundle-s-tau-of-triangle-coordinates. -/
def triangleCoordinates :
    PositiveTorusBundle (τ.triangulation.1.Face × Fin 2) (ProjPositive S.punctures) where
  structureHom := τ.triangleStructureHom
  logForm := ∑ t, Module.Dual.wedge (LinearMap.proj (φ := fun _ => ℝ) (t, 0))
    (LinearMap.proj (φ := fun _ => ℝ) (t, 1))
  logForm_self v := by
    simp only [Module.Dual.wedge, LinearMap.coe_sum, Finset.sum_apply, LinearMap.sub_apply,
      Finset.sum_sub_distrib, LinearMap.compl₁₂_apply, LinearMap.coe_proj, Function.eval,
      LinearMap.mul_apply_apply, mul_comm, sub_self]

/-- The coordinate function `t = (t₁, t₂)`, `t_i = t ∘ pr_i`, `pr_i c = c(·, i)`, on `S(τ)`.
See more: kashaev-quantization-teichmuller, §1.3, unnumbered.
Catalogue: qt-not-coordinate-functions-on-s-tau. -/
def triangleCoord (t : τ.triangulation.1.Face) (c : τ.triangulation.1.Face × Fin 2 → ℝ₊) :
    ℝ₊ × ℝ₊ := (c (t, 0), c (t, 1))

/-- `(x • y, x ⋆ y)`: `x • y = (x₁ y₁, x₁ y₂ + x₂)`, `x ⋆ y = (y₁ x₂ s⁻¹, y₂ s⁻¹)`, `s = x₁y₂ + x₂`.
See more: kashaev-quantization-teichmuller, §1.3, unnumbered (eq. 9-10).
Catalogue: qt-con-the-mapping-s-tau-e-tau-and-the-operations-bullet-star. -/
def flipPair (x y : ℝ₊ × ℝ₊) : (ℝ₊ × ℝ₊) × (ℝ₊ × ℝ₊) :=
  ((x.1 * y.1, x.1 * y.2 + x.2), (y.1 * x.2 * (x.1 * y.2 + x.2)⁻¹, y.2 * (x.1 * y.2 + x.2)⁻¹))

/-- `S(τ^e · τ)` for the move `h` along `e = 1^x = 2^y`: `x'` gets `x • y`, `y'` gets `x ⋆ y`, every
other triangle keeps its pair (through the bijection of the move).
See more: kashaev-quantization-teichmuller, §1.3, unnumbered (eq. 9-10).
Catalogue: qt-con-the-mapping-s-tau-e-tau-and-the-operations-bullet-star. -/
def elementaryMoveMap {τ' : S.DecoratedIdealTriangulation} {x y : τ.triangulation.1.Face}
    {x' y' : τ'.triangulation.1.Face} (h : τ.IsDecoratedFlip τ' x y x' y')
    (c : τ.triangulation.1.Face × Fin 2 → ℝ₊) : τ'.triangulation.1.Face × Fin 2 → ℝ₊ := fun p =>
  if hp : p.1 ≠ x' ∧ p.1 ≠ y' then c ((h.2.2.2.2.2.2.2.2.2.1.choose.symm ⟨p.1, hp⟩).1, p.2)
  else (fun q : ℝ₊ × ℝ₊ => ![q.1, q.2] p.2)
    ((if p.1 = x' then Prod.fst else Prod.snd)
      (flipPair (τ.triangleCoord x c) (τ.triangleCoord y c)))

/-- `S(τ_t · τ)` on the total space `S(τ) = S(τ_t)` (`τ_t` has the triangulation of `τ`): the pair
of `t` becomes `(t₂/t₁, 1/t₁)`, the others are kept.
See more: kashaev-quantization-teichmuller, §1.3, unnumbered (eq. 8).
Catalogue: qt-con-the-mapping-s-tau-t-tau. -/
def decorationChangeMap (t : τ.triangulation.1.Face) (c : τ.triangulation.1.Face × Fin 2 → ℝ₊) :
    τ.triangulation.1.Face × Fin 2 → ℝ₊ := fun p =>
  let q := τ.triangleCoord t c; if p.1 = t then ![q.2 / q.1, q.1⁻¹] p.2 else c p

/-- `f(τ) : R(E(τ)) → S(τ)`, `f(τ)*(t) = (2^t / 1^t, 0^t / 1^t)`.
See more: kashaev-quantization-teichmuller, §1.3, unnumbered (eq. 15).
Catalogue: qt-con-the-group-homomorphism-f-tau-r-e-tau-s-tau. -/
def edgeTriangleHom : (τ.triangulation.1.Edge → ℝ₊) →* (τ.triangulation.1.Face × Fin 2 → ℝ₊) :=
  MonoidHom.pi fun p => Pi.evalMonoidHom (fun _ => ℝ₊) (τ.arc p.1 (if p.2 = 0 then 2 else 0)) /
    Pi.evalMonoidHom (fun _ => ℝ₊) (τ.arc p.1 1)

/-- The weight `u(γ)` of a path in `t` from `a^t` to `b^t`: `φ(b)/φ(a)` for `φ = (1, t₂, t₂/t₁)`.
See more: kashaev-quantization-teichmuller, §1.3, unnumbered (eq. 11).
Catalogue: qt-con-the-weight-u-gamma-of-a-path-crossing-a-triangle. -/
def pathWeight (c : τ.triangulation.1.Face × Fin 2 → ℝ₊) (t : τ.triangulation.1.Face)
    (a b : Fin 3) : ℝ₊ :=
  let q := τ.triangleCoord t c; ![1, q.2, q.2 / q.1] b / ![1, q.2, q.2 / q.1] a

/-- A loop in normal position: cyclic segments `(t, a, b)` from `a^t` to `b^t`, `a ≠ b`, each
leaving `t` through a side glued to the side by which the next segment enters.
See more: kashaev-quantization-teichmuller, §1.3, unnumbered (eq. 13).
Catalogue: qt-con-momentum-map. -/
structure TriangleLoop where
  /-- The number of segments, minus one. -/ length : ℕ
  /-- The segments `(t, a, b)`. -/ seg : Fin (length + 1) → τ.triangulation.1.Face × Fin 3 × Fin 3
  ne : ∀ i, (seg i).2.1 ≠ (seg i).2.2
  glued : ∀ i, τ.arc (seg i).1 (seg i).2.2 = τ.arc (seg (i + 1)).1 (seg (i + 1)).2.1 ∧
    ((seg i).1, τ.arcSide (seg i).1 (seg i).2.2) ≠
      ((seg (i + 1)).1, τ.arcSide (seg (i + 1)).1 (seg (i + 1)).2.1)

/-- The momentum map `⟨μ_τ(f), γ⟩ = ∑ᵢ ln u(γᵢ)`, the holonomy of `f` along the loop `γ`.
See more: kashaev-quantization-teichmuller, §1.3, unnumbered (eq. 13).
Catalogue: qt-con-momentum-map. -/
def momentumMap (c : τ.triangulation.1.Face × Fin 2 → ℝ₊) (γ : τ.TriangleLoop) : ℝ :=
  ∑ i, Real.log (τ.pathWeight c (γ.seg i).1 (γ.seg i).2.1 (γ.seg i).2.2 : ℝ)

end PuncturedSurface.DecoratedIdealTriangulation

/-- `f ↦ ξ_f = ∑_v γ_v ln f(v)` on `P ℝ₊^V`, valued in `ℝ^V / ℝ (1, …, 1)`. Defined for every
punctured surface; the quotient is the span of the `γ_v` in `H₁(Σ, ℝ)` (only relation `∑ γ_v = 0`)
only when `S` is connected and closed (Kashaev's setting), e.g. not for two once-punctured tori.
See more: kashaev-quantization-teichmuller, §1.3, unnumbered (eq. 14).
Catalogue: qt-con-the-group-homomorphism-f-xi-f. -/
def PuncturedSurface.punctureLoopHom (S : PuncturedSurface 𝓝 F) : ProjPositive S.punctures →*
    Multiplicative ((S.punctures → ℝ) ⧸ Submodule.span ℝ {(1 : S.punctures → ℝ)}) :=
  QuotientGroup.lift _
    { toFun := fun f => Multiplicative.ofAdd (Submodule.Quotient.mk fun v => Real.log (f v))
      map_one' := by
        simp only [Pi.one_apply, Positive.val_one, Real.log_one, ofAdd_eq_one,
          Submodule.Quotient.mk_eq_zero]
        exact Submodule.zero_mem _
      map_mul' := fun f g => by
        simp only [Pi.mul_apply, Positive.val_mul, Real.log_mul (f _).2.ne' (g _).2.ne']; rfl }
    (by rintro _ ⟨a, rfl⟩; exact MonoidHom.mem_ker.2 (congrArg Multiplicative.ofAdd
      ((Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_span_singleton.2 ⟨Real.log a,
        funext fun _ => by
          simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, MonoidHom.pi_apply,
            MonoidHom.id_apply]⟩))))
