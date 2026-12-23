import Canon.Skein.Cluster.FockGoncharov.Pinning
import Mathlib.CategoryTheory.Action
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.LinearAlgebra.Matrix.Permutation
import Canon.Skein.Cluster.Ensemble.Lattice
import Canon.Geometry.Manifold.FlatConnection.RepresentationVariety
import Canon.Geometry.Hyperbolic.Model
import Canon.Skein.Teichmuller.Higher.Completion
import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
import Mathlib.AlgebraicGeometry.OrderOfVanishing
import Mathlib.Topology.Sheaves.EtaleSpace
import Mathlib.Topology.Sheaves.Flasque
import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Combinatorics.SimpleGraph.Dart
import Mathlib.LinearAlgebra.Ray
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

noncomputable section

open Set Topology OnePoint

universe u

namespace HigherTeichmuller

variable (C : Type u) [CircularOrder C]

/-- A simple lamination in a cyclic set `C`: pairs `{c, c'}` of distinct points (the edges of
`graph`), pairwise disjoint, no two crossing (`(c_i, c_j, c'_i, c'_j)` is never cyclically ordered).
See more: fock-goncharov-moduli-local-systems, §13.1, unnumbered.
Catalogue: qt-def-simple-lamination-in-a-cyclic-set. -/
structure SimpleLamination where
  /-- `c, c'` are adjacent iff `{c, c'}` is a pair of the lamination. -/
  graph : SimpleGraph C
  eq_of_adj : ∀ {a b c : C}, graph.Adj a b → graph.Adj a c → b = c
  not_crossing : ∀ {a b c d : C}, graph.Adj a b → graph.Adj c d → ¬(sbtw a c b ∧ sbtw b d a)

variable {C}

namespace SimpleLamination

variable (l : SimpleLamination C)

/-- The gluing of the pairs of `l` (`a ∼ b` iff `a = b` or `{a, b}` is a pair); `C/l` is its
quotient.
See more: fock-goncharov-moduli-local-systems, §13.1, unnumbered.
Catalogue: qt-def-cacti-set-obtained-from-a-cyclic-set-by-gluing-a-simple-lami. -/
def glue : Setoid C where
  r a b := a = b ∨ l.graph.Adj a b
  iseqv :=
    { refl := fun _ => .inl rfl
      symm := fun h => h.elim (fun e => .inl e.symm) fun h => .inr h.symm
      trans := by
        rintro a b c (rfl | hab) (rfl | hbc)
        exacts [.inl rfl, .inr hbc, .inr hab, .inl (l.eq_of_adj hab.symm hbc)] }

/-- The cacti set `C/l`, with projection `Quotient.mk l.glue`.
See more: fock-goncharov-moduli-local-systems, §13.1, unnumbered.
Catalogue: qt-def-cacti-set-obtained-from-a-cyclic-set-by-gluing-a-simple-lami. -/
abbrev CactiSet : Type u := Quotient l.glue

/-- `M ⊆ C/l` is a cyclic subset: no pair of `l` separates two points of `π⁻¹M`, so `π⁻¹M → M`
collapses only glued pairs adjacent in `π⁻¹M` and `M` inherits the cyclic order of `C`.
See more: fock-goncharov-moduli-local-systems, §13.1, unnumbered.
Catalogue: qt-def-cacti-set-obtained-from-a-cyclic-set-by-gluing-a-simple-lami. -/
def IsCyclicSubset (M : Set l.CactiSet) : Prop :=
  ∀ x y : C, Quotient.mk l.glue x ∈ M → Quotient.mk l.glue y ∈ M → ¬IsSeparated l.glue x y

/-- The maximal cyclic subsets (petals) of the cacti set `C/l`.
See more: fock-goncharov-moduli-local-systems, §13.1, unnumbered.
Catalogue: qt-def-cacti-set-obtained-from-a-cyclic-set-by-gluing-a-simple-lami. -/
def maximalCyclicSubsets : Set (Set l.CactiSet) := {M | Maximal l.IsCyclicSubset M}

/-- The `l`-boundary components for `π` acting on `C` (`C = G∞(S)`, `π = π₁(S)`, `l = l̃`): the
`π`-orbits of oriented leaves `(a, b)`, the boundary of the region on the left of `a → b`.
See more: fock-goncharov-moduli-local-systems, §13.2, unnumbered.
Catalogue: qt-def-l-boundary-components-of-s-l. -/
def LBoundary (π : Type*) [Group π] [MulAction π C] : Type u :=
  Quot fun d e : l.graph.Dart => ∃ g : π, g • d.fst = e.fst ∧ g • d.snd = e.snd

end SimpleLamination

/-- The standard volume form `det` on `ℝ²`.
See more: fock-goncharov-moduli-local-systems, §13.2, unnumbered.
Catalogue: qt-con-the-positive-atlas-real-positive-part-and-cell-decomposition. -/
def detVolumeForm : VolumeForm ℝ (Fin 2 → ℝ) 2 where
  form := Matrix.detRowAlternating
  finrank_eq := Module.finrank_fin_fun ℝ
  ne_zero h := by
    have e := congrArg (fun f : (Fin 2 → ℝ) [⋀^Fin 2]→ₗ[ℝ] ℝ => f (1 : Matrix (Fin 2) (Fin 2) ℝ)) h
    exact one_ne_zero ((Matrix.det_one (n := Fin 2) (R := ℝ)).symm.trans e)

/-- Cross-ratio coordinates of `ψ : D → P¹(ℝ)`: `r⁺(ψ q₀, ψ q₁, ψ q₂, ψ q₃)` (FG (9.7)) at each
quadruple `q` of distinct points; `M_{0,D}(ℝ)` embeds in `(Fin 4 ↪ D) → P¹(ℝ)` through them.
See more: fock-goncharov-moduli-local-systems, §13.2, unnumbered.
Catalogue: qt-con-the-positive-atlas-real-positive-part-and-cell-decomposition. -/
def crossRatioCoords {D : Type*} (ψ : D → OnePoint ℝ) (q : Fin 4 ↪ D) : OnePoint ℝ :=
  ((Projectivization.crossRatio detVolumeForm (equivProjectivization ℝ (ψ (q 0)))
    (equivProjectivization ℝ (ψ (q 1))) (equivProjectivization ℝ (ψ (q 2)))
    (equivProjectivization ℝ (ψ (q 3))) : ℝ) : OnePoint ℝ)

/-- `ψ : D → P¹(ℝ)` is positive along `q : D → C`: distinct values at points whose images are in the
cyclic order of `C` are in that of `P¹(ℝ)`. For `q = id`, `ψ` injective: FG Definition 1.5, `PGL₂`.
See more: fock-goncharov-moduli-local-systems, §13.2, unnumbered.
Catalogue: qt-con-the-positive-atlas-real-positive-part-and-cell-decomposition. -/
def IsPositiveAlongP1 {D : Type*} (q : D → C) (ψ : D → OnePoint ℝ) : Prop :=
  ∀ a b c, sbtw (q a) (q b) (q c) → ψ a ≠ ψ b → ψ b ≠ ψ c → ψ c ≠ ψ a → sbtw (ψ a) (ψ b) (ψ c)

variable (C) in
/-- The real positive part `M⁺_{0,C}`: positive configurations of points of `P¹(ℝ)` on `C`.
See more: fock-goncharov-moduli-local-systems, §13.2, unnumbered.
Catalogue: qt-con-the-positive-atlas-real-positive-part-and-cell-decomposition. -/
def positivePart : Set ((Fin 4 ↪ C) → OnePoint ℝ) :=
  crossRatioCoords '' {ψ | Function.Injective ψ ∧ IsPositiveAlongP1 id ψ}

variable (C) in
/-- `M̄⁺_{0,C}`, the closure of `M⁺_{0,C}` in `M_{0,C}(ℝ)`.
See more: fock-goncharov-moduli-local-systems, §13.2, unnumbered.
Catalogue: qt-con-the-positive-atlas-real-positive-part-and-cell-decomposition. -/
def positiveClosure : Set ((Fin 4 ↪ C) → OnePoint ℝ) := closure (positivePart C)

/-- The cell of `l`: `∏_μ M⁺_{0,μ}` over the petals `μ` of `C/l`, positivity along `π⁻¹μ → μ`.
See more: fock-goncharov-moduli-local-systems, §13.2, unnumbered.
Catalogue: qt-con-the-positive-atlas-real-positive-part-and-cell-decomposition. -/
def SimpleLamination.positiveCell (l : SimpleLamination C) :
    Set (∀ μ : l.maximalCyclicSubsets, (Fin 4 ↪ μ.1) → OnePoint ℝ) :=
  {x | ∀ μ, ∃ ψ : μ.1 → OnePoint ℝ, Function.Injective ψ ∧
    IsPositiveAlongP1 (Subtype.val : {c // Quotient.mk l.glue c ∈ μ.1} → C)
      (fun c => ψ ⟨_, c.2⟩) ∧ crossRatioCoords ψ = x μ}

end HigherTeichmuller

namespace Module.Ray

/-- The angle `arg (v₁ + i v₀) ∈ (-π, π]` of the ray of `v ∈ ℝ² ∖ 0`.
See more: fock-goncharov-moduli-local-systems, §8.6, unnumbered.
Catalogue: qt-con-the-cyclic-set-f-the-2-1-cover-of-f-induced-by-the-double-co. -/
def angle : Module.Ray ℝ (Fin 2 → ℝ) → ℝ :=
  Quotient.lift (fun v => Complex.arg ⟨v.1 1, v.1 0⟩) fun v w h => by
    obtain ⟨r, s, hr, hs, e⟩ := SameRay.exists_pos h v.2 w.2
    have e' (i : Fin 2) : v.1 i = s / r * w.1 i := by
      have : r * v.1 i = s * w.1 i := congrFun e i
      rw [div_mul_eq_mul_div, eq_div_iff hr.ne', mul_comm]
      exact this
    show Complex.arg _ = Complex.arg _
    rw [show (⟨v.1 1, v.1 0⟩ : ℂ) = ((s / r : ℝ) : ℂ) * ⟨w.1 1, w.1 0⟩ from
      Complex.ext (by simp only [Complex.re_ofReal_mul, e'])
        (by simp only [Complex.im_ofReal_mul, e']),
      Complex.arg_real_mul _ (div_pos hs hr)]

/-- The circle of rays of `ℝ²` cyclically ordered by `angle`: the double cover of `∂ℍ`.
See more: fock-goncharov-moduli-local-systems, §8.6, unnumbered.
Catalogue: qt-con-the-cyclic-set-f-the-2-1-cover-of-f-induced-by-the-double-co. -/
instance circularOrder : CircularOrder (Module.Ray ℝ (Fin 2 → ℝ)) :=
  @CircularOrder.lift _ _ (LinearOrder.toCircularOrder ℝ) angle fun x y h => by
    induction x using Module.Ray.ind with | h v hv =>
    induction y using Module.Ray.ind with | h w hw =>
    have hc (u : Fin 2 → ℝ) (hu : u ≠ 0) : (⟨u 1, u 0⟩ : ℂ) ≠ 0 := fun e => hu (funext fun i => by
      fin_cases i
      exacts [congrArg Complex.im e, congrArg Complex.re e])
    have e := (Complex.arg_eq_arg_iff (hc v hv) (hc w hw)).1 h
    rw [← Complex.ofReal_div] at e
    have h1 := congrArg Complex.re e
    have h0 := congrArg Complex.im e
    simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul] at h0 h1
    obtain ⟨c, hc0, hcv⟩ : ∃ c : ℝ, 0 < c ∧ w = c • v :=
      ⟨_, div_pos (norm_pos_iff.2 (hc w hw)) (norm_pos_iff.2 (hc v hv)), funext fun i => by
        fin_cases i
        exacts [h0.symm, h1.symm]⟩
    rw [ray_eq_iff, hcv]
    exact SameRay.sameRay_pos_smul_right v hc0

/-- The projection `[v] ↦ v₀ / v₁` (`∞` when `v₁ = 0`) of the double cover onto `∂ℍ = P¹(ℝ)`.
See more: fock-goncharov-moduli-local-systems, §8.6, unnumbered.
Catalogue: qt-con-the-cyclic-set-f-the-2-1-cover-of-f-induced-by-the-double-co. -/
def toOnePoint : Module.Ray ℝ (Fin 2 → ℝ) → OnePoint ℝ :=
  Quotient.lift (fun v => (equivProjectivization ℝ).symm (Projectivization.mk ℝ v.1 v.2))
    fun v w h => by
      obtain ⟨r, s, hr, hs, e⟩ := SameRay.exists_pos h v.2 w.2
      have e' : r • v.1 = s • w.1 := e
      refine congrArg _ ((Projectivization.mk_eq_mk_iff' ℝ _ _ v.2 w.2).2 ⟨s / r, ?_⟩)
      rw [div_eq_inv_mul, mul_smul, ← e', smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

end Module.Ray

namespace Subgroup

open HigherTeichmuller

variable (Γ : Subgroup (GL (Fin 2) ℝ))

/-- `F̃∞(Ŝ)`: the rays over the first endpoints of the gaps `F∞(Ŝ)`, cyclically ordered as rays.
See more: fock-goncharov-moduli-local-systems, §8.6, unnumbered.
Catalogue: qt-con-the-cyclic-set-f-the-2-1-cover-of-f-induced-by-the-double-co. -/
def doubleMarkedFareySet (M : Set (OnePoint ℝ)) : Set (Module.Ray ℝ (Fin 2 → ℝ)) :=
  {r | ∃ p ∈ Γ.markedFareySet M, r.toOnePoint = p.1}

/-- The non-trivial deck automorphism `σ : r ↦ -r` of `F̃∞(Ŝ) → F∞(Ŝ)`.
See more: fock-goncharov-moduli-local-systems, §8.6, unnumbered.
Catalogue: qt-con-the-cyclic-set-f-the-2-1-cover-of-f-induced-by-the-double-co. -/
def doubleCoverInvolution (M : Set (OnePoint ℝ)) : Equiv.Perm (Γ.doubleMarkedFareySet M) :=
  Function.Involutive.toPerm (fun r => ⟨-r.1, by
    obtain ⟨p, hp, e⟩ := r.2
    refine ⟨p, hp, Eq.trans ?_ e⟩
    induction r.1 using Module.Ray.ind with | h v hv =>
    change (equivProjectivization ℝ).symm (Projectivization.mk ℝ (-v) (neg_ne_zero.2 hv)) =
      (equivProjectivization ℝ).symm (Projectivization.mk ℝ v hv)
    exact congrArg _ ((Projectivization.mk_eq_mk_iff' ℝ _ _ _ hv).2 ⟨-1, neg_one_smul ℝ v⟩)⟩)
    fun r => Subtype.ext (neg_neg r.1)

/-- The lift `l̃` to `G∞(S)` of a simple lamination `l` on `S = ℍ/Γ`: `x ≠ y` are the two fixed
points of a conjugate `g⁻¹γg` of some `γ ∈ L` (`L`: a hyperbolic element for each curve of `l`).
When the curves are disjoint and simple `l̃` is a simple lamination and `G∞(S, l)` is its cacti set.
See more: fock-goncharov-moduli-local-systems, §13.1, unnumbered.
Catalogue: qt-con-the-cacti-set-g-s-l-attached-to-a-simple-lamination-on-s. -/
def liftedLeaves (L : Set Γ) : SimpleGraph Γ.extendedFareySet where
  Adj x y := x ≠ y ∧ ∃ γ ∈ L, ∃ g : Γ, γ • g • x = g • x ∧ γ • g • y = g • y
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp fun _ ⟨hγ, g, hx, hy⟩ => ⟨hγ, g, hy, hx⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- `X̄⁺_{PGL₂,S}`: the closure in `M_{0,C}(ℝ)`, `C = G∞(S)`, of the positive `π₁(S)`-equivariant
maps `C → P¹(ℝ)` (each `γ` acting on the image by some element of `PGL₂(ℝ)`).
See more: fock-goncharov-moduli-local-systems, Definition 13.1.
Catalogue: qt-def-the-closure-x-pgl2-s-of-the-teichm-ller-space-in-m-0-c. -/
def teichmullerClosure : Set ((Fin 4 ↪ Γ.extendedFareySet) → OnePoint ℝ) :=
  _root_.closure (crossRatioCoords '' {ψ | Function.Injective ψ ∧ IsPositiveAlongP1 id ψ ∧
    ∀ γ : Γ, ∃ g : GL (Fin 2) ℝ, ∀ c, ψ (γ • c) = g • ψ c})

end Subgroup

