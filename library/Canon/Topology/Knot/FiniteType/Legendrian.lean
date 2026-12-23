import Canon.EulerStructure.Canonical
import Canon.Knot.Tube
import Canon.Topology.Knot.FiniteType.Order
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.VectorField.LieBracket

noncomputable section

open Set Function Manifold
open scoped ContDiff

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

universe u

variable (W : Type*) [TopologicalSpace W] [ChartedSpace ℝ³ W] [IsManifold (𝓡 3) ∞ W]

variable {W} in
/-- The velocity `γ'(t) ∈ T_{γ t} W` of a curve `γ : ℝ → W`.
See more: ohtsuki-problems-invariants, §12.1, prose.
Catalogue: qt-def-pseudo-legendrian-pairs-and-pseudo-legendrian-isotopy. -/
def loopVelocity (γ : ℝ → W) (t : ℝ) : TangentSpace (𝓡 3) (γ t) := mfderiv 𝓘(ℝ) (𝓡 3) γ t (1 : ℝ)

/-- `γ` is a smooth immersed loop: smooth, `1`-periodic, with nowhere-zero velocity.
See more: ohtsuki-problems-invariants, §12.1, prose.
Catalogue: qt-def-pseudo-legendrian-pairs-and-pseudo-legendrian-isotopy. -/
structure IsImmersedLoop (γ : ℝ → W) : Prop where
  smooth : ContMDiff 𝓘(ℝ) (𝓡 3) ∞ γ
  periodic : Periodic γ 1
  immersion : ∀ t, loopVelocity γ t ≠ 0

/-- A smooth `k`-parameter family of immersed loops: `(p, t) ↦ Φ p t` is jointly smooth.
See more: ohtsuki-problems-invariants, §12.1, prose.
Catalogue: qt-def-pseudo-legendrian-pairs-and-pseudo-legendrian-isotopy. -/
def IsLoopFamily {k : ℕ} (Φ : (Fin k → ℝ) → ℝ → W) : Prop :=
  ContMDiff 𝓘(ℝ, (Fin k → ℝ) × ℝ) (𝓡 3) ∞ (uncurry Φ) ∧ ∀ p, IsImmersedLoop W (Φ p)

/-- `γ` has exactly one double point on `[0, 1)`, `γ s = γ t` with `s < t`, and it is transverse.
See more: ohtsuki-problems-invariants, §12.1, prose.
Catalogue: qt-def-c-homotopy-immersion-class-and-its-set-of-finite-type-invari. -/
def HasOneTransverseDoublePoint (γ : ℝ → W) : Prop :=
  ∃ s ∈ Ico (0 : ℝ) 1, ∃ t ∈ Ico (0 : ℝ) 1, s < t ∧ γ s = γ t ∧
    LinearIndependent ℝ ![(loopVelocity γ s : ℝ³), (loopVelocity γ t : ℝ³)] ∧
    ∀ a ∈ Ico (0 : ℝ) 1, ∀ b ∈ Ico (0 : ℝ) 1, a < b → γ a = γ b → a = s ∧ b = t

/-- `v` is a smooth vector field on `W`: a smooth section of the tangent bundle.
See more: ohtsuki-problems-invariants, §12.1, prose.
Catalogue: qt-def-pseudo-legendrian-pairs-and-pseudo-legendrian-isotopy. -/
def IsSmoothVectorField (v : (x : W) → TangentSpace (𝓡 3) x) : Prop :=
  ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, v x⟩ : TangentBundle (𝓡 3) W)

/-- A transversely oriented contact structure `ξ = ker α`, co-oriented by `α > 0`: a smooth
nowhere-zero 1-form `α` with `α [X, Y] ≠ 0` wherever smooth fields `X`, `Y` in `ξ` are independent.
The type is the type of such forms `α`, not of the structures `ξ`: two forms with the same
kernel and co-orientation are different terms. The contact condition is asked through GLOBAL
smooth fields `X`, `Y` lying in `ξ` at every point; that it agrees with the pointwise condition
on `α` is not proved.
See more: ohtsuki-problems-invariants, §12.1, prose.
Catalogue: qt-def-pseudo-legendrian-pairs-and-pseudo-legendrian-isotopy. -/
structure ContactForm where
  /-- The form `α`. -/
  toFun : (x : W) → TangentSpace (𝓡 3) x →L[ℝ] ℝ
  smooth : ∀ X, IsSmoothVectorField W X → ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun x => toFun x (X x)
  ne_zero : ∀ x, toFun x ≠ 0
  contact : ∀ X Y, IsSmoothVectorField W X → IsSmoothVectorField W Y → (∀ x, toFun x (X x) = 0) →
    (∀ x, toFun x (Y x) = 0) → ∀ x, LinearIndependent ℝ ![(X x : ℝ³), (Y x : ℝ³)] →
      toFun x (VectorField.mlieBracket (𝓡 3) X Y x) ≠ 0

/-- A category of decorated knots in `W` (Legendrian, (pL), framed): decorations, the condition
for a decorated immersed loop to be a `C`-immersion, and continuity of families of decorations.
See more: ohtsuki-problems-invariants, §12.1, prose.
Catalogue: qt-def-pseudo-legendrian-pairs-and-pseudo-legendrian-isotopy. -/
structure LoopCategory where
  /-- The decorations. -/
  Deco : Type*
  /-- `(γ, d)` is a `C`-immersion. -/
  IsObject : (ℝ → W) → Deco → Prop
  /-- The decorations `δ p` along the loops `Φ p` vary continuously. -/
  IsContinuousFamily : ∀ k : ℕ, ((Fin k → ℝ) → ℝ → W) → ((Fin k → ℝ) → Deco) → Prop

namespace LoopCategory

variable {W} (C D : LoopCategory W)

/-- An admissible `k`-parameter family of `C`-immersions.
See more: ohtsuki-problems-invariants, §12.1, prose.
Catalogue: qt-def-pseudo-legendrian-pairs-and-pseudo-legendrian-isotopy. -/
def Admissible (k : ℕ) (Φ : (Fin k → ℝ) → ℝ → W) (δ : (Fin k → ℝ) → C.Deco) : Prop :=
  IsLoopFamily W Φ ∧ (∀ p, C.IsObject (Φ p) (δ p)) ∧ C.IsContinuousFamily k Φ δ

/-- `C`-immersions: decorated immersed loops satisfying `C.IsObject`.
See more: ohtsuki-problems-invariants, §12.1, prose.
Catalogue: qt-def-c-homotopy-immersion-class-and-its-set-of-finite-type-invari. -/
def Immersion : Type _ := {x : (ℝ → W) × C.Deco // IsImmersedLoop W x.1 ∧ C.IsObject x.1 x.2}

/-- `C`-knots: `C`-immersions whose loop is injective on a period.
See more: ohtsuki-problems-invariants, §12.1, prose.
Catalogue: qt-def-pseudo-legendrian-pairs-and-pseudo-legendrian-isotopy. -/
def Knot : Type _ := {x : C.Immersion // InjOn x.1.1 (Ico 0 1)}

/-- `C`-homotopy: an admissible one-parameter family of `C`-immersions from `x` (at `0`) to `y`.
See more: ohtsuki-problems-invariants, §12.1, prose.
Catalogue: qt-def-c-homotopy-immersion-class-and-its-set-of-finite-type-invari. -/
def Homotopic (x y : C.Immersion) : Prop :=
  ∃ Φ δ, C.Admissible 1 Φ δ ∧ (Φ 0, δ 0) = x.1 ∧ (Φ 1, δ 1) = y.1

/-- `C`-isotopy: an admissible one-parameter family of `C`-knots from `K` (at `0`) to `L`.
See more: ohtsuki-problems-invariants, §12.1, prose.
Catalogue: qt-def-pseudo-legendrian-pairs-and-pseudo-legendrian-isotopy. -/
def Isotopic (K L : C.Knot) : Prop :=
  ∃ Φ δ, C.Admissible 1 Φ δ ∧ (∀ p, InjOn (Φ p) (Ico 0 1)) ∧ (Φ 0, δ 0) = K.1.1 ∧
    (Φ 1, δ 1) = L.1.1

/-- The `C`-isotopy classes of `C`-knots.
See more: ohtsuki-problems-invariants, §12.1, prose.
Catalogue: qt-def-c-homotopy-immersion-class-and-its-set-of-finite-type-invari. -/
def IsotopyClass : Type _ := Quot C.Isotopic

/-- The `C`-homotopy immersion classes.
See more: ohtsuki-problems-invariants, §12.1, prose.
Catalogue: qt-def-c-homotopy-immersion-class-and-its-set-of-finite-type-invari. -/
def HomotopyImmersionClass : Type _ := Quot C.Homotopic

variable {C D} in
/-- The `C`-homotopy immersion class containing a `C`-isotopy class.
See more: ohtsuki-problems-invariants, §12.1, prose.
Catalogue: qt-def-c-homotopy-immersion-class-and-its-set-of-finite-type-invari. -/
def IsotopyClass.homotopyClass : C.IsotopyClass → C.HomotopyImmersionClass :=
  Quot.lift (fun K => Quot.mk _ K.1) fun _ _ ⟨Φ, δ, h, _, h0, h1⟩ => Quot.sound ⟨Φ, δ, h, h0, h1⟩

/-- The corner `ε_S` of the cube: `-1` on `S`, `1` off it.
See more: ohtsuki-problems-invariants, §12.1, prose.
Catalogue: qt-def-c-homotopy-immersion-class-and-its-set-of-finite-type-invari. -/
def cubeCorner {m : ℕ} (S : Finset (Fin m)) : Fin m → ℝ := fun i => if i ∈ S then -1 else 1

/-- A cube of resolutions of a singular `C`-knot with `m` distinct double points: an admissible
family over `ℝ^m` such that, for every `p`, the double points of `Φ p` on a period are exactly one
for each `i` with `pᵢ = 0`, at the parameters `dbl p i`; they are distinct points of `W` (no triple
points), and the `i`-th is crossed transversally in `pᵢ`: the two branch velocities and the
`pᵢ`-derivative of the separation of the branches are independent, so crossing `pᵢ = 0` is one
crossing change. In particular `Φ p` is embedded when no `pᵢ` vanishes.
See more: ohtsuki-problems-invariants, §12.1, prose.
Catalogue: qt-def-c-homotopy-immersion-class-and-its-set-of-finite-type-invari. -/
structure ResolutionCube (m : ℕ) where
  /-- The loops. -/
  Φ : (Fin m → ℝ) → ℝ → W
  /-- The decorations. -/
  δ : (Fin m → ℝ) → C.Deco
  admissible : C.Admissible m Φ δ
  /-- The parameters `s < t` of the `i`-th double point `Φ p s = Φ p t` of `Φ p` when `pᵢ = 0`. -/
  dbl : (Fin m → ℝ) → Fin m → ℝ × ℝ
  dbl_mem : ∀ p i, p i = 0 → 0 ≤ (dbl p i).1 ∧ (dbl p i).1 < (dbl p i).2 ∧ (dbl p i).2 < 1
  double_iff : ∀ p, ∀ a ∈ Ico (0 : ℝ) 1, ∀ b ∈ Ico (0 : ℝ) 1, a < b →
    (Φ p a = Φ p b ↔ ∃ i, p i = 0 ∧ dbl p i = (a, b))
  distinct : ∀ p i j, p i = 0 → p j = 0 → i ≠ j → Φ p (dbl p i).1 ≠ Φ p (dbl p j).1
  transverse : ∀ p i, p i = 0 → LinearIndependent ℝ ![(loopVelocity (Φ p) (dbl p i).1 : ℝ³),
    (loopVelocity (Φ p) (dbl p i).2 : ℝ³),
    (show ℝ³ from loopVelocity (fun s => Φ (update p i s) (dbl p i).1) 0) -
      (show ℝ³ from loopVelocity (fun s => Φ (update p i s) (dbl p i).2) 0)]

variable {C} in
/-- The resolution `K_S` at the corner `ε_S`.
See more: ohtsuki-problems-invariants, §12.1, prose.
Catalogue: qt-def-c-homotopy-immersion-class-and-its-set-of-finite-type-invari. -/
def ResolutionCube.vertex {m : ℕ} (Q : C.ResolutionCube m) (S : Finset (Fin m)) : C.IsotopyClass :=
  Quot.mk _ ⟨⟨(Q.Φ (cubeCorner S), Q.δ (cubeCorner S)), Q.admissible.1.2 _, Q.admissible.2.1 _⟩,
    fun a ha b hb hab => by
      have h0 : ∀ i, cubeCorner S i ≠ 0 := fun i => by
        unfold cubeCorner
        split_ifs <;> simp only [ne_eq, neg_eq_zero, one_ne_zero, not_false_eq_true]
      rcases lt_trichotomy a b with h | h | h
      · obtain ⟨i, hi, -⟩ := (Q.double_iff _ a ha b hb h).1 hab
        exact absurd hi (h0 i)
      · exact h
      · obtain ⟨i, hi, -⟩ := (Q.double_iff _ b hb a ha h).1 hab.symm
        exact absurd hi (h0 i)⟩

/-- `Fₙ(α)`: invariants `v` of the `C`-isotopy classes in `α` of order `≤ n`, i.e.
`∑_S (-1)^|S| v(K_S) = 0` for every cube of resolutions in `α` with more than `n` double points.
See more: ohtsuki-problems-invariants, §12.1, prose.
Catalogue: qt-def-c-homotopy-immersion-class-and-its-set-of-finite-type-invari. -/
def finiteTypeFiltration (α : C.HomotopyImmersionClass) (R : Type*) [CommRing R] (n : ℕ) :
    Submodule R ({K : C.IsotopyClass // K.homotopyClass = α} → R) where
  carrier := {v | ∀ m, n < m → ∀ (Q : C.ResolutionCube m) (h : ∀ S, (Q.vertex S).homotopyClass = α),
    ∑ S, (-1) ^ S.card * v ⟨Q.vertex S, h S⟩ = 0}
  add_mem' hv hw m hm Q h := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hv m hm Q h, hw m hm Q h, add_zero]
  zero_mem' _ _ _ _ := by simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  smul_mem' c v hv m hm Q h := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← Finset.mul_sum, hv m hm Q h,
      mul_zero]

/-- `F(α) = ⋃ₙ Fₙ(α)`, the finite type invariants of the `C`-isotopy classes in `α`.
See more: ohtsuki-problems-invariants, §12.1, prose.
Catalogue: qt-def-c-homotopy-immersion-class-and-its-set-of-finite-type-invari. -/
def finiteTypeInvariants (α : C.HomotopyImmersionClass) (R : Type*) [CommRing R] :
    Submodule R ({K : C.IsotopyClass // K.homotopyClass = α} → R) :=
  ⨆ n, C.finiteTypeFiltration α R n

/-- A forgetting map `C → D`: decorations sent along each loop, `C`-immersions to
`D`-immersions, admissible families to continuous families.
See more: ohtsuki-problems-invariants, §12.1, prose.
Catalogue: qt-con-forgetting-maps-between-legendrian-pseudo-legendrian-and-fra. -/
structure Hom where
  /-- The decoration of the image. -/
  map : (ℝ → W) → C.Deco → D.Deco
  isObject : ∀ γ d, IsImmersedLoop W γ → C.IsObject γ d → D.IsObject γ (map γ d)
  isContinuousFamily : ∀ k Φ δ, C.Admissible k Φ δ →
    D.IsContinuousFamily k Φ fun p => map (Φ p) (δ p)

variable {C D}

/-- The induced map on isotopy classes.
See more: ohtsuki-problems-invariants, §12.1, prose.
Catalogue: qt-con-forgetting-maps-between-legendrian-pseudo-legendrian-and-fra. -/
def Hom.mapIsotopyClass (f : C.Hom D) : C.IsotopyClass → D.IsotopyClass :=
  Quot.lift (fun K => Quot.mk _ ⟨⟨(K.1.1.1, f.map K.1.1.1 K.1.1.2), K.1.2.1,
    f.isObject _ _ K.1.2.1 K.1.2.2⟩, K.2⟩) fun K L ⟨Φ, δ, h, hi, h0, h1⟩ => by
    obtain ⟨⟨⟨γ, d⟩, _⟩, _⟩ := K; obtain ⟨⟨⟨γ', d'⟩, _⟩, _⟩ := L
    simp only [Prod.mk.injEq] at h0 h1; obtain ⟨rfl, rfl⟩ := h0; obtain ⟨rfl, rfl⟩ := h1
    exact Quot.sound ⟨Φ, fun p => f.map (Φ p) (δ p),
      ⟨h.1, fun p => f.isObject _ _ (h.1.2 p) (h.2.1 p), f.isContinuousFamily 1 Φ δ h⟩, hi, rfl,
      rfl⟩

/-- The induced map on homotopy immersion classes (`α₁ = f₁(α₀)`, `α₂ = f₂(α₁)`).
See more: ohtsuki-problems-invariants, §12.1, prose.
Catalogue: qt-def-c-homotopy-immersion-class-and-its-set-of-finite-type-invari. -/
def Hom.mapHomotopyClass (f : C.Hom D) : C.HomotopyImmersionClass → D.HomotopyImmersionClass :=
  Quot.lift (fun x => Quot.mk _ ⟨(x.1.1, f.map x.1.1 x.1.2), x.2.1, f.isObject _ _ x.2.1 x.2.2⟩)
    fun x y ⟨Φ, δ, h, h0, h1⟩ => by
    obtain ⟨⟨γ, d⟩, _⟩ := x; obtain ⟨⟨γ', d'⟩, _⟩ := y
    simp only [Prod.mk.injEq] at h0 h1; obtain ⟨rfl, rfl⟩ := h0; obtain ⟨rfl, rfl⟩ := h1
    exact Quot.sound ⟨Φ, fun p => f.map (Φ p) (δ p),
      ⟨h.1, fun p => f.isObject _ _ (h.1.2 p) (h.2.1 p), f.isContinuousFamily 1 Φ δ h⟩, rfl, rfl⟩

/-- The pullback `f* : (isotopy classes in f(α) → R) → (isotopy classes in α → R)`, `v ↦ v ∘ f`;
on `F(f α)` it is the map `F(f α) → F(α)` of the source.
See more: ohtsuki-problems-invariants, §12.1, prose.
Catalogue: qt-def-c-homotopy-immersion-class-and-its-set-of-finite-type-invari. -/
def Hom.pullback (f : C.Hom D) (α : C.HomotopyImmersionClass) (R : Type*) [CommRing R] :
    ({K : D.IsotopyClass // K.homotopyClass = f.mapHomotopyClass α} → R) →ₗ[R]
      ({K : C.IsotopyClass // K.homotopyClass = α} → R) :=
  LinearMap.funLeft R R fun K => ⟨f.mapIsotopyClass K.1, by
    obtain ⟨K, rfl⟩ := K; induction K using Quot.ind; rfl⟩

end LoopCategory

/-- Legendrian knots for a contact form `α`: loops tangent to `ker α`; families are smooth loops.
`IsObject γ` asks tangency at every real `t`, through `loopVelocity`, which is formed from
Mathlib's `mfderiv` and is `0` at a `t` where `γ` is not differentiable: there the clause holds
by that value. No differentiability is asked in `IsObject`; `Immersion` and `IsLoopFamily` add
`IsImmersedLoop`.
See more: ohtsuki-problems-invariants, §12.1, prose.
Catalogue: qt-con-forgetting-maps-between-legendrian-pseudo-legendrian-and-fra. -/
def LoopCategory.legendrian (ξ : ContactForm W) : LoopCategory W where
  Deco := Unit
  IsObject γ _ := ∀ t, ξ.toFun (γ t) (loopVelocity γ t) = 0
  IsContinuousFamily _ _ _ := True

/-- (pL)-knots: a loop with a smooth nonsingular vector field on all of `W` transverse to it;
families: the fields form a homotopy `(p, x) ↦ v_p x`.
See more: ohtsuki-problems-invariants, §12.1, prose.
Catalogue: qt-def-pseudo-legendrian-pairs-and-pseudo-legendrian-isotopy. -/
def LoopCategory.pseudoLegendrian : LoopCategory W where
  Deco := (x : W) → TangentSpace (𝓡 3) x
  IsObject γ v := (IsSmoothVectorField W v ∧ ∀ x, v x ≠ 0) ∧
    ∀ t, LinearIndependent ℝ ![(loopVelocity γ t : ℝ³), (v (γ t) : ℝ³)]
  IsContinuousFamily k _ δ :=
    Continuous fun q : (Fin k → ℝ) × W => (⟨q.2, δ q.1 q.2⟩ : TangentBundle (𝓡 3) W)

/-- Framed knots: a loop with a continuous periodic field `σ t ∈ T_{γ t} W` nowhere tangent to it.
See more: ohtsuki-problems-invariants, §12.1, prose.
Catalogue: qt-con-forgetting-maps-between-legendrian-pseudo-legendrian-and-fra. -/
def LoopCategory.framed : LoopCategory W where
  Deco := ℝ → ℝ³
  IsObject γ σ := Periodic σ 1 ∧ Continuous (fun t => (⟨γ t, σ t⟩ : TangentBundle (𝓡 3) W)) ∧
    ∀ t, LinearIndependent ℝ ![(loopVelocity γ t : ℝ³), σ t]
  IsContinuousFamily k Φ σ :=
    Continuous fun q : (Fin k → ℝ) × ℝ => (⟨Φ q.1 q.2, σ q.1 q.2⟩ : TangentBundle (𝓡 3) W)

/-- A (pL)-pair `(K, v)` in `W`, `K` a knot, `v` nonsingular on `W` and transverse to `K`.
See more: ohtsuki-problems-invariants, §12.1, prose.
Catalogue: qt-def-pseudo-legendrian-pairs-and-pseudo-legendrian-isotopy. -/
abbrev PseudoLegendrianPair : Type _ := (LoopCategory.pseudoLegendrian W).Knot

/-- (pL)-isotopy: an isotopy `Kₜ` with a homotopy `vₜ`, `(Kₜ, vₜ)` a (pL)-pair for all `t`.
See more: ohtsuki-problems-invariants, §12.1, prose.
Catalogue: qt-def-pseudo-legendrian-pairs-and-pseudo-legendrian-isotopy. -/
abbrev PseudoLegendrianPair.Isotopic {W : Type*} [TopologicalSpace W] [ChartedSpace ℝ³ W]
    [IsManifold (𝓡 3) ∞ W] : PseudoLegendrianPair W → PseudoLegendrianPair W → Prop :=
  (LoopCategory.pseudoLegendrian W).Isotopic

variable {W}

/-- `f₁`: a Legendrian knot `K` goes to `(K, v)`, `v` a field positively transverse to `ξ`.
See more: ohtsuki-problems-invariants, §12.1, prose.
Catalogue: qt-con-forgetting-maps-between-legendrian-pseudo-legendrian-and-fra. -/
def LoopCategory.Hom.legendrianToPseudoLegendrian (ξ : ContactForm W)
    (v : (x : W) → TangentSpace (𝓡 3) x) (hv : IsSmoothVectorField W v)
    (hpos : ∀ x, 0 < ξ.toFun x (v x)) :
    (LoopCategory.legendrian W ξ).Hom (LoopCategory.pseudoLegendrian W) where
  map _ _ := v
  isObject γ _ hγ hL := ⟨⟨hv, by intro x h; exact (hpos _).ne' (by rw [h, map_zero])⟩, fun t => by
    refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    have h1 := congrArg (ξ.toFun (γ t)) hab
    simp only [map_add, map_smul, smul_eq_mul, map_zero] at h1
    rw [show ξ.toFun (γ t) (loopVelocity γ t) = 0 from hL t, mul_zero, zero_add] at h1
    have hb : b = 0 := (mul_eq_zero.1 h1).resolve_right (hpos _).ne'
    subst hb
    rw [zero_smul, add_zero, smul_eq_zero] at hab
    exact ⟨hab.resolve_right (hγ.immersion t), rfl⟩⟩
  isContinuousFamily _ _ _ _ := hv.continuous.comp continuous_snd

/-- `f₂`: a (pL)-knot `(K, v)` goes to `K` framed by `v` along `K`.
See more: ohtsuki-problems-invariants, §12.1, prose.
Catalogue: qt-con-forgetting-maps-between-legendrian-pseudo-legendrian-and-fra. -/
def LoopCategory.Hom.pseudoLegendrianToFramed :
    (LoopCategory.pseudoLegendrian W).Hom (LoopCategory.framed W) where
  map γ v t := v (γ t)
  isObject _ v hγ h := ⟨fun t => congrArg (fun y => (v y : ℝ³)) (hγ.periodic t),
    h.1.1.continuous.comp hγ.smooth.continuous, h.2⟩
  isContinuousFamily _ _ _ h := h.2.2.comp (continuous_fst.prodMk h.1.1.continuous)

/-- By the map `j` the manifold `X` with boundary is the exterior of the knot `K` of the (pL)-pair
`P = (K, v)`, and `u` is the vector field `v` on it, turned outwards along the boundary.

In detail: `j` is a smooth embedding onto the exterior of a tube `U` about `K`, so thin that in the
closed tube `v` is nowhere tangent to the curves `t ↦ U (t, w)` parallel to `K`; and a continuous
field `m` on `X`, which on the boundary is the direction of these curves, is nowhere opposite to `v`
or to `u`.  So the segments from `v` to `m` and from `m` to `u` turn `v` into `u` without zeros, and
on the boundary through the direction of the oriented knot. -/
def ComplementaryLemmas.IsExteriorField {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (J : ModelWithCorners ℝ E H) {X : Type*} [TopologicalSpace X]
    [ChartedSpace H X] [IsManifold J ∞ X] (P : PseudoLegendrianPair W) (j : X → W)
    (u : (x : X) → TangentSpace J x) : Prop :=
  ∃ (K : Knot.Link (𝓡 3) W 1) (U : Knot.Tube K) (m : (x : X) → TangentSpace J x),
    (∀ t, K 0 t = P.1.1.1 (t / (2 * Real.pi))) ∧
    (∀ t w, ‖w‖ ≤ 1 → LinearIndependent ℝ
      ![(mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (U 0) (t, w) (1, 0) : ℝ³), P.1.1.2 (U 0 (t, w))]) ∧
    (Topology.IsEmbedding j ∧ ContMDiff J (𝓡 3) ∞ j ∧ (∀ x, Injective (mfderiv J (𝓡 3) j x)) ∧
      range j = U.exterior) ∧
    Continuous (fun x => (⟨x, m x⟩ : TangentBundle J X)) ∧
    (∀ x t w, ‖w‖ = 1 → j x = U 0 (t, w) →
      (mfderiv J (𝓡 3) j x (m x) : ℝ³) =
        mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (U 0) (t, w) (1, 0)) ∧
    ∀ x, ¬ SameRay ℝ (mfderiv J (𝓡 3) j x (m x)) (-P.1.1.2 (j x)) ∧ ¬ SameRay ℝ (u x) (-m x)

open Topology in
/-- The element `q` of the ring of fractions of the group ring of `H₁(X)` is the
**Reidemeister–Turaev torsion** of the (pL)-pair `P = (K, v)`, computed in the triangulation `T` of
the exterior `X` of the knot `K`, which `j` embeds in `W`.

The field `v`, turned outwards along the boundary of `X`, represents a smooth Euler structure of
`X`.  To it corresponds a combinatorial Euler structure `e` of the complex whose cells are the
simplices of `T`, and `q` is the maximal abelian torsion `τ(X, e, o)` for the homology orientation
`o` of `X`.  Another field transverse to `K` gives `q` times an element of `H₁(X)`.  So `q` lifts
the Alexander invariant of `K`, which is defined up to sign and such factors.

On the boundary of `X` the field `v` is turned outwards through the direction of `K`.  Turned
through the opposite direction it would give `q` times the class of the parallel of `K` along `v`,
or its inverse.  That `q` does not depend on `T` is Turaev's theorem and no part of the definition.

See more: ohtsuki-problems-invariants p.158
Convention: the source only names these torsions and refers for them to Benedetti and Petronio. Here they are Turaev's torsions of the exterior, for which fields point outwards on the boundary; so `v` is first turned outwards there, through the direction of `K`. -/
def PseudoLegendrianTorsion {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (J : ModelWithCorners ℝ E H) {X : Type u} [TopologicalSpace X] [T2Space X]
    [ChartedSpace H X] [IsManifold J ∞ X] (P : PseudoLegendrianPair W) (j : X → W)
    (T : TriangulationB X) [cw : CWComplex (univ : Set X)] [fin : CWComplex.Finite (univ : Set X)]
    (o : AlgebraicTopology.HomologyOrientation X)
    (q : FractionRing (MonoidAlgebra ℤ (Multiplicative
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))))) : Prop :=
  ∃ (u : (x : X) → TangentSpace J x) (hu : SmoothEulerStructure.IsRelativeVectorField J u)
    (e : CWComplex.EulerStructure X), ComplementaryLemmas.IsExteriorField J P j u ∧
      SmoothEulerStructure.IsCanonical J T e (.mk u hu) ∧ CWComplex.IsMaximalAbelianTorsion e o q
