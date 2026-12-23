import Canon.Other.Proofs.Skein.LoopClass
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Ring.Periodic

/-!
# Parallel transport of a representation of the fundamental group

A homomorphism out of the fundamental group of a path connected space gives a value to every
homotopy class of paths, multiplicative for concatenation, once a path from the base point to each
point is chosen. A map from a simply connected space then has a transport between any two
parameters. The value at the transport once round a closed curve of a function that is invariant
under conjugation and inversion, such as the trace on `SL₂`, is unchanged by a shift or reversal of
the parameter and by free homotopy.
-/

noncomputable section

open scoped MatrixGroups unitInterval
open CategoryTheory

namespace Canon.Skein

variable {M : Type*} [TopologicalSpace M] [PathConnectedSpace M] {x₀ : M}
  {G : Type*} [Group G] (ρ : FundamentalGroup M x₀ →* G) {a b c : M}

/-- The loop at the base point made of a path between chosen connecting paths. -/
def basedLoop (p : Path.Homotopic.Quotient a b) : FundamentalGroup M x₀ :=
  FundamentalGroup.fromPath
    (((Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ a)).trans p).trans
      (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ b)).symm)

/-- The value of a homomorphism on a class of paths, multiplicative for concatenation. -/
def pathValue (p : Path.Homotopic.Quotient a b) : G := (ρ (basedLoop p))⁻¹

lemma pathValue_trans (p : Path.Homotopic.Quotient a b) (q : Path.Homotopic.Quotient b c) :
    pathValue ρ (p.trans q) = pathValue ρ p * pathValue ρ q := by
  rw [pathValue, pathValue, pathValue, ← mul_inv_rev, ← map_mul]
  congr 2
  simp only [basedLoop, FundamentalGroup.mul_def, Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.symm _)
      (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ b)),
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

lemma pathValue_congr {a' b' : M} (p : Path a b) (q : Path a' b') (h : ∀ t, p t = q t) :
    pathValue ρ (.mk p) = pathValue ρ (.mk q) := by
  obtain rfl : a = a' := by simpa using h 0
  obtain rfl : b = b' := by simpa using h 1
  rw [Path.ext (funext h)]

variable {X Y : Type*} [TopologicalSpace X] [SimplyConnectedSpace X] [TopologicalSpace Y]
  [SimplyConnectedSpace Y]

/-- The value of a homomorphism on the image under `f` of any path from `p` to `q`. -/
def transport (f : C(X, M)) (p q : X) : G :=
  pathValue ρ ((Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath p q)).map f)

variable {ρ}

lemma transport_eq (f : C(X, M)) {p q : X} (γ : Path p q) :
    transport ρ f p q = pathValue ρ (.mk (γ.map f.continuous)) := by
  rw [transport, ← Path.Homotopic.Quotient.mk_map, Path.Homotopic.Quotient.eq.2
    ((SimplyConnectedSpace.paths_homotopic (PathConnectedSpace.somePath p q) γ).map f)]

@[simp]
lemma transport_mul (f : C(X, M)) (p q r : X) :
    transport ρ f p q * transport ρ f q r = transport ρ f p r := by
  rw [transport, transport, ← pathValue_trans, transport_eq f
    ((PathConnectedSpace.somePath p q).trans (PathConnectedSpace.somePath q r)),
    Path.map_trans, ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map,
    ← Path.Homotopic.Quotient.mk_trans]

@[simp]
lemma transport_self (f : C(X, M)) (p : X) : transport ρ f p p = 1 :=
  mul_eq_right.1 (transport_mul f p p p)

lemma transport_inv (f : C(X, M)) (p q : X) : (transport ρ f p q)⁻¹ = transport ρ f q p :=
  inv_eq_of_mul_eq_one_right (by simp)

lemma transport_comp (f : C(X, M)) (g : C(Y, X)) (p q : Y) :
    transport ρ (f.comp g) p q = transport ρ f (g p) (g q) := by
  rw [transport_eq f ((PathConnectedSpace.somePath p q).map g.continuous), transport_eq]
  exact pathValue_congr ρ _ _ fun _ => rfl

/-- A curve that agrees on the unit interval with a map factoring through a simply connected space
has the transport of that space. -/
lemma transport_eq_of_eqOn (f : C(X, M)) (δ : C(ℝ, M)) (θ : C(ℝ, X))
    (h : Set.EqOn δ (f ∘ θ) (Set.Icc 0 1)) :
    transport ρ δ 0 1 = transport ρ f (θ 0) (θ 1) := by
  let s : Path (0 : ℝ) 1 := ⟨⟨fun u => (u : ℝ), continuous_subtype_val⟩, rfl, rfl⟩
  rw [← transport_comp, transport_eq _ s, transport_eq _ s]
  exact pathValue_congr ρ _ _ fun t => h t.2

/-- A function on a group that is invariant under conjugation and inversion, as the value at a
closed curve, which has no base point and no direction, must be. -/
structure IsLoopInvariant {V : Type*} (τ : G → V) : Prop where
  mul_comm : ∀ a b, τ (a * b) = τ (b * a)
  inv : ∀ a, τ a⁻¹ = τ a

variable {V : Type*} {τ : G → V}

lemma IsLoopInvariant.conj (hτ : IsLoopInvariant τ) (a b : G) : τ (a⁻¹ * b * a) = τ b := by
  rw [hτ.mul_comm, mul_inv_cancel_left]

lemma IsLoopInvariant.comp (hτ : IsLoopInvariant τ) {W : Type*} (f : V → W) :
    IsLoopInvariant (f ∘ τ) :=
  ⟨fun a b => congrArg f (hτ.mul_comm a b), fun a => congrArg f (hτ.inv a)⟩

variable (ρ τ) in
/-- The value of a function at the transport once round a curve of period one. -/
def loopValue (c : C(ℝ, M)) : V := τ (transport ρ c 0 1)

lemma transport_add_one {c : C(ℝ, M)} (hc : Function.Periodic c 1) (s t : ℝ) :
    transport ρ c (s + 1) (t + 1) = transport ρ c s t := by
  have h : c.comp ⟨fun u => u + 1, by fun_prop⟩ = c := ContinuousMap.ext fun u => hc u
  conv_rhs => rw [← h, transport_comp]
  rfl

namespace IsLoopInvariant

lemma value_transport_period (hτ : IsLoopInvariant τ) {c : C(ℝ, M)} (hc : Function.Periodic c 1)
    (t : ℝ) : τ (transport ρ c t (t + 1)) = loopValue ρ τ c := by
  have h := transport_add_one (ρ := ρ) hc 0 t
  rw [zero_add] at h
  rw [← transport_mul c t 0 (t + 1), ← transport_mul c 0 1 (t + 1), h, ← mul_assoc,
    ← transport_inv c 0 t, hτ.conj, loopValue]

/-- A change of parameter of degree one or minus one keeps the value. -/
lemma loopValue_comp (hτ : IsLoopInvariant τ) {c : C(ℝ, M)} (hc : Function.Periodic c 1)
    (u : C(ℝ, ℝ)) (hu : u 1 = u 0 + 1 ∨ u 1 = u 0 - 1) :
    loopValue ρ τ (c.comp u) = loopValue ρ τ c := by
  rw [loopValue, transport_comp]
  rcases hu with h | h
  · rw [h, hτ.value_transport_period hc]
  · rw [h, ← transport_inv, hτ.inv]
    conv_rhs => rw [← hτ.value_transport_period (ρ := ρ) hc (u 0 - 1), sub_add_cancel]

/-- Closed curves that are freely homotopic have equal values. -/
lemma loopValue_eq_of_homotopy (hτ : IsLoopInvariant τ) (F : C(ℝ × ℝ, M))
    (hF : ∀ s t, F (s, t + 1) = F (s, t)) {c c' : C(ℝ, M)} (h₀ : ∀ t, c t = F (0, t))
    (h₁ : ∀ t, c' t = F (1, t)) : loopValue ρ τ c = loopValue ρ τ c' := by
  have hs : transport ρ F (0, 1) (1, 1) = transport ρ F (0, 0) (1, 0) := by
    have h : F.comp ⟨fun p => (p.1, p.2 + 1), by fun_prop⟩ = F :=
      ContinuousMap.ext fun p => hF p.1 p.2
    conv_rhs => rw [← h, transport_comp]
    simp
  have e₀ : c = F.comp ⟨fun t => (0, t), by fun_prop⟩ := ContinuousMap.ext h₀
  have e₁ : c' = F.comp ⟨fun t => (1, t), by fun_prop⟩ := ContinuousMap.ext h₁
  simp only [loopValue, e₀, e₁, transport_comp, ContinuousMap.coe_mk]
  rw [← transport_mul F (1, 0) (0, 0) (1, 1), ← transport_mul F (0, 0) (0, 1) (1, 1), hs,
    ← transport_inv F (0, 0) (1, 0), ← mul_assoc, hτ.conj]

/-- A group element represented by a closed curve has its value. -/
lemma value_eq_loopValue (hτ : IsLoopInvariant τ) {c : C(ℝ, M)} {g : FundamentalGroup M x₀}
    (h : LoopRepresents c g) : τ (ρ g) = loopValue ρ τ c := by
  obtain ⟨ℓ, p, hℓ, rfl⟩ := h
  let s : Path (0 : ℝ) 1 := ⟨⟨fun u => (u : ℝ), continuous_subtype_val⟩, rfl, rfl⟩
  rw [loopValue, transport_eq c s, pathValue_congr ρ (s.map c.continuous) ℓ fun t => (hℓ t).symm,
    pathValue, hτ.inv]
  set K : FundamentalGroup M x₀ := FundamentalGroup.fromPath
    ((Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ (c 0))).trans
      (Path.Homotopic.Quotient.mk p).symm)
  have e : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((p.trans ℓ).trans p.symm)) =
      K * basedLoop (x₀ := x₀) (Path.Homotopic.Quotient.mk ℓ) * K⁻¹ := by
    simp only [K, basedLoop, FundamentalGroup.mul_def, FundamentalGroup.inv_def,
      FundamentalGroup.fromPath, FundamentalGroup.fromArrow, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm]
    set S := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ (c 0))
    set P := Path.Homotopic.Quotient.mk p
    set L := Path.Homotopic.Quotient.mk ℓ
    let P' : FundamentalGroupoid.mk x₀ ⟶ FundamentalGroupoid.mk (c 0) := P
    let S' : FundamentalGroupoid.mk x₀ ⟶ FundamentalGroupoid.mk (c 0) := S
    let L' : FundamentalGroupoid.mk (c 0) ⟶ FundamentalGroupoid.mk (c 0) := L
    show (P' ≫ L') ≫ Groupoid.inv P' = Groupoid.inv (S' ≫ Groupoid.inv P') ≫
      ((S' ≫ L') ≫ Groupoid.inv S') ≫ (S' ≫ Groupoid.inv P')
    simp [Groupoid.inv_eq_inv, IsIso.inv_comp]
  rw [e, map_mul, map_mul, map_inv]
  conv_rhs => rw [← hτ.conj (ρ K)⁻¹ (ρ (basedLoop (Path.Homotopic.Quotient.mk ℓ))), inv_inv]

end IsLoopInvariant

section Trace

variable {R : Type*} [CommRing R]

/-- The trace of a matrix of determinant one. -/
def slTrace (A : SL(2, R)) : R := Matrix.trace (A : Matrix (Fin 2) (Fin 2) R)

lemma slTrace_mul_comm (A B : SL(2, R)) : slTrace (A * B) = slTrace (B * A) :=
  Matrix.trace_mul_comm _ _

lemma slTrace_inv (A : SL(2, R)) : slTrace A⁻¹ = slTrace A := by
  simp [slTrace, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.trace_fin_two,
    add_comm]

lemma slTrace_mul_slTrace (A B : SL(2, R)) :
    slTrace A * slTrace B = slTrace (B * A) + slTrace (B⁻¹ * A) := by
  simp [slTrace, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.trace_fin_two,
    Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  ring

lemma isLoopInvariant_slTrace : IsLoopInvariant (slTrace (R := R)) :=
  ⟨slTrace_mul_comm, slTrace_inv⟩

variable (ρ : FundamentalGroup M x₀ →* SL(2, R))

/-- The trace of the transport once round a curve of period one. -/
def loopTrace (c : C(ℝ, M)) : R := slTrace (transport ρ c 0 1)

variable {ρ}

/-- A change of parameter of degree one or minus one keeps the trace. -/
lemma loopTrace_comp {c : C(ℝ, M)} (hc : Function.Periodic c 1) (u : C(ℝ, ℝ))
    (hu : u 1 = u 0 + 1 ∨ u 1 = u 0 - 1) : loopTrace ρ (c.comp u) = loopTrace ρ c :=
  isLoopInvariant_slTrace.loopValue_comp hc u hu

/-- Closed curves that are freely homotopic have equal traces. -/
lemma loopTrace_eq_of_homotopy (F : C(ℝ × ℝ, M)) (hF : ∀ s t, F (s, t + 1) = F (s, t))
    {c c' : C(ℝ, M)} (h₀ : ∀ t, c t = F (0, t)) (h₁ : ∀ t, c' t = F (1, t)) :
    loopTrace ρ c = loopTrace ρ c' :=
  isLoopInvariant_slTrace.loopValue_eq_of_homotopy F hF h₀ h₁

/-- A closed curve represents some element of the fundamental group at any point. -/
lemma exists_loopRepresents (c : C(ℝ, M)) (hc : Function.Periodic c 1) (x : M) :
    ∃ g : FundamentalGroup M x, LoopRepresents c g :=
  ⟨_, ⟨c.comp ⟨Subtype.val, continuous_subtype_val⟩, by simp, by simpa using hc 0⟩,
    PathConnectedSpace.somePath _ _, fun _ => rfl, rfl⟩

/-- A group element represented by a closed curve has its trace. -/
lemma trace_eq_loopTrace {c : C(ℝ, M)} {g : FundamentalGroup M x₀} (h : LoopRepresents c g) :
    slTrace (ρ g) = loopTrace ρ c :=
  isLoopInvariant_slTrace.value_eq_loopValue h

end Trace

end Canon.Skein
