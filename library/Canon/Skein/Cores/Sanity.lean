/-
Tests for the core curves of a framed link.
-/
import Canon.Skein.Cores
import Canon.Lemmas.Skein.Cores
import Canon.Lemmas.Skein.StackedCircles
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# Tests for `Skein.FramedLink.HasCores`

The tests give a real example, the trivial link of `n` stacked round circles in `ℂ × ℝ` with its
`n` circles, run in either direction; families of loops that are not core curves of that link (too
many loops, a circle off the link, a circle run twice, a constant loop); the general properties
that pin the notion down (core curves exist, are as many as the components, are disjoint simple
closed curves inside the link, may be reordered and reversed); and the fact that makes the notion
usable in the trace formulas: two families of core curves of one link, and more generally of two
isotopic links, agree up to order, free homotopy and reversal, so that products of conjugation-
and inversion-invariant functions over the represented elements of the fundamental group, such as
the product of the numbers `-tr ρ(γ)` for a representation `ρ` in `SL₂(ℂ)`, depend only on the
isotopy class of the link.
-/

namespace Skein.CoresSanity

open scoped Manifold ContDiff
open StackedCircles

section Example

/-- A real example: the link of `n` stacked circles in `ℂ × ℝ` has `n` components, and its core
curves are the round circles `z ↦ (z, 3 i)`. -/
theorem hasCores_link (n : ℕ) : (link n).HasCores fun i : Fin n => core (3 * (i : ℝ)) :=
  ⟨bands (fun _ => 1) (heights n), isBandFamily_bands (fun _ => Or.inl rfl)
    (two_lt_abs_heights_sub n), rfl, fun i s => core_exp (fun _ => 1) (heights n) i rfl s⟩

/-- The same circles run clockwise are core curves of the same link. -/
theorem hasCores_link_inv (n : ℕ) :
    (link n).HasCores fun i : Fin n => (core (3 * (i : ℝ))).comp Circle.invMap :=
  ⟨bands (fun _ => -1) (heights n), isBandFamily_bands (fun _ => Or.inr rfl)
    (two_lt_abs_heights_sub n), coe_link_eq_bandSet fun _ => Or.inr rfl,
    fun i s => core_inv_exp (fun _ => -1) (heights n) i rfl s⟩

/-- The stacked circles listed from the top down are core curves of the same link. -/
theorem hasCores_link_rev (n : ℕ) :
    (link n).HasCores fun i : Fin n => core (3 * ((Fin.rev i : Fin n) : ℝ)) :=
  (hasCores_link n).reindex Fin.revPerm

/-- The unknot has one component: no family of two loops is a family of core curves of it. -/
theorem not_hasCores_link_one_two (c : Fin 2 → C(Circle, ℂ × ℝ)) : ¬ (link 1).HasCores c :=
  fun h => absurd (h.eq_of_hasCores (hasCores_link 1)) (by norm_num)

/-- A family of core curves lists every component: no single loop is a family of core curves of
the link of two stacked circles. -/
theorem not_hasCores_link_two_one (c : Fin 1 → C(Circle, ℂ × ℝ)) : ¬ (link 2).HasCores c :=
  fun h => absurd (h.eq_of_hasCores (hasCores_link 2)) (by norm_num)

/-- A circle that does not lie on the link is not a core curve: the circle at height `5` is not
a core curve of the unknot `{|z| = 1} × [-1, 1]`. -/
theorem not_hasCores_link_one_core_five : ¬ (link 1).HasCores fun _ : Fin 1 => core 5 := by
  intro h
  have h1 := h.range_subset 0 ⟨1, rfl⟩
  rw [coe_link] at h1
  simp only [core_apply, Set.mem_iUnion, Set.mem_prod, Set.mem_Icc] at h1
  obtain ⟨i, -, -, h2⟩ := h1
  have : (i : ℕ) = 0 := by omega
  rw [this] at h2
  norm_num at h2

/-- A core curve runs once around its component: the circle `z ↦ (z ^ 2, 0)`, which runs twice
around the unknot, is not a core curve of it. -/
theorem not_hasCores_link_one_sq :
    ¬ (link 1).HasCores fun _ : Fin 1 =>
      (core 0).comp ⟨fun z : Circle => z ^ 2, continuous_pow 2⟩ := by
  intro h
  have h1 := h.injective 0 (a₁ := 1) (a₂ := -1) (by simp)
  have h2 := congrArg (fun z : Circle => (z : ℂ)) h1
  norm_num at h2

end Example

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The empty link has no components: the empty family is a family of core curves of it. -/
theorem hasCores_empty [IsManifold I ∞ M] [T2Space M] (c : Fin 0 → C(Circle, M)) :
    (∅ : FramedLink I M).HasCores c :=
  FramedLink.hasCores_empty c

/-- The empty link has no core curve. -/
theorem not_hasCores_empty [IsManifold I ∞ M] [T2Space M] {n : ℕ} (c : Fin (n + 1) → C(Circle, M)) :
    ¬ (∅ : FramedLink I M).HasCores c :=
  FramedLink.not_hasCores_empty_succ c

/-- A constant loop is not a core curve of any framed link. -/
theorem not_hasCores_const (L : FramedLink I M) (p : M) :
    ¬ L.HasCores fun _ : Fin 1 => ContinuousMap.const Circle p := by
  intro h
  have h1 := h.injective 0 (a₁ := 1) (a₂ := -1) rfl
  have h2 := congrArg (fun z : Circle => (z : ℂ)) h1
  norm_num at h2

/-- Every framed link has core curves. -/
theorem exists_hasCores (L : FramedLink I M) :
    ∃ (n : ℕ) (c : Fin n → C(Circle, M)), L.HasCores c :=
  L.exists_hasCores

/-- Core curves are simple closed curves: each is an injective map of the circle. -/
theorem injective_of_hasCores {L : FramedLink I M} {n : ℕ} {c : Fin n → C(Circle, M)}
    (h : L.HasCores c) (i : Fin n) : Function.Injective (c i) :=
  h.injective i

/-- Core curves lie in the link. -/
theorem range_subset_of_hasCores {L : FramedLink I M} {n : ℕ} {c : Fin n → C(Circle, M)}
    (h : L.HasCores c) (i : Fin n) : Set.range (c i) ⊆ (L : Set M) :=
  h.range_subset i

/-- Distinct core curves are disjoint. -/
theorem disjoint_range_of_hasCores {L : FramedLink I M} {n : ℕ} {c : Fin n → C(Circle, M)}
    (h : L.HasCores c) {i j : Fin n} (hij : i ≠ j) :
    Disjoint (Set.range (c i)) (Set.range (c j)) :=
  h.disjoint_range hij

/-- There are as many core curves as connected components of the link. -/
theorem numComponents_eq_of_hasCores [T2Space M] {L : FramedLink I M} {n : ℕ}
    {c : Fin n → C(Circle, M)} (h : L.HasCores c) : L.numComponentsB = n :=
  h.numComponents_eq

/-- In a Hausdorff smooth manifold the link is a framing, in the sense of
`Skein.FramedLink.IsFramingOf`, of the union of its core curves. -/
theorem isFramingOf_of_hasCores [IsManifold I ∞ M] [T2Space M] {L : FramedLink I M} {n : ℕ}
    {c : Fin n → C(Circle, M)} (h : L.HasCores c) : L.IsFramingOf (⋃ i, Set.range (c i)) :=
  h.isFramingOf

/-- Every order of the components occurs. -/
theorem hasCores_reindex {L : FramedLink I M} {n : ℕ} {c : Fin n → C(Circle, M)}
    (h : L.HasCores c) (σ : Equiv.Perm (Fin n)) : L.HasCores fun j => c (σ j) :=
  h.reindex σ

/-- Every choice of directions occurs: reversing the core curves with indices in any set gives
core curves again. -/
theorem hasCores_reverse {L : FramedLink I M} {n : ℕ} {c : Fin n → C(Circle, M)}
    (h : L.HasCores c) (S : Set (Fin n)) [DecidablePred (· ∈ S)] :
    L.HasCores fun i => if i ∈ S then (c i).comp Circle.invMap else c i :=
  h.reverse S

/-- The choice of a band parametrisation is harmless: two families of core curves of one framed
link in a Hausdorff manifold correspond under a bijection of the indices, corresponding curves
being homotopic as maps of the circle, possibly after reversing one of them. -/
theorem exists_equiv_homotopic_of_hasCores [T2Space M] {L : FramedLink I M} {n n' : ℕ}
    {c : Fin n → C(Circle, M)} {c' : Fin n' → C(Circle, M)} (h : L.HasCores c)
    (h' : L.HasCores c') :
    ∃ e : Fin n ≃ Fin n', ∀ i, (c i).Homotopic (c' (e i)) ∨
      (c i).Homotopic ((c' (e i)).comp Circle.invMap) :=
  h.exists_equiv_homotopic h'

/-- The use made of core curves in trace formulas is well defined: for a function `f` on the
fundamental group which is constant on conjugacy classes and invariant under inversion, the
product of the values of `f` on elements represented by the core curves of a framed link, and the
number of factors, do not depend on the core curves nor on the elements chosen. -/
theorem prod_eq_of_hasCores [T2Space M] {x : M} {R : Type*} [CommMonoid R]
    (f : FundamentalGroup M x → R) (hconj : ∀ a g, f (a * g * a⁻¹) = f g)
    (hinv : ∀ g, f g⁻¹ = f g) {L : FramedLink I M} {n n' : ℕ} {c : Fin n → C(Circle, M)}
    {c' : Fin n' → C(Circle, M)} (h : L.HasCores c) (h' : L.HasCores c')
    {γ : Fin n → FundamentalGroup M x} {γ' : Fin n' → FundamentalGroup M x}
    (hγ : ∀ i, FundamentalGroup.RepresentsLoop (γ i) (c i))
    (hγ' : ∀ i, FundamentalGroup.RepresentsLoop (γ' i) (c' i)) :
    n = n' ∧ ∏ i, f (γ i) = ∏ i, f (γ' i) :=
  h.prod_eq f hconj hinv h' hγ hγ'

/-- Core curves are invariants of isotopy: the core curves of two isotopic framed links in a
Hausdorff manifold correspond under a bijection of the indices, corresponding curves being
homotopic as maps of the circle, possibly after reversing one of them. -/
theorem exists_equiv_homotopic_of_isotopic [T2Space M] {L L' : FramedLink I M}
    (hLL' : L.IsotopicB L') {n n' : ℕ} {c : Fin n → C(Circle, M)} {c' : Fin n' → C(Circle, M)}
    (h : L.HasCores c) (h' : L'.HasCores c') :
    ∃ e : Fin n ≃ Fin n', ∀ i, (c i).Homotopic (c' (e i)) ∨
      (c i).Homotopic ((c' (e i)).comp Circle.invMap) :=
  h.exists_equiv_homotopic_of_isotopic hLL' h'

/-- The products of the trace formulas are invariants of isotopy: for isotopic framed links and a
function `f` on the fundamental group which is constant on conjugacy classes and invariant under
inversion, the products of the values of `f` on elements represented by the core curves are
equal, and so are the numbers of factors. -/
theorem prod_eq_of_isotopic [T2Space M] {x : M} {R : Type*} [CommMonoid R]
    (f : FundamentalGroup M x → R) (hconj : ∀ a g, f (a * g * a⁻¹) = f g)
    (hinv : ∀ g, f g⁻¹ = f g) {L L' : FramedLink I M} (hLL' : L.IsotopicB L') {n n' : ℕ}
    {c : Fin n → C(Circle, M)} {c' : Fin n' → C(Circle, M)} (h : L.HasCores c)
    (h' : L'.HasCores c') {γ : Fin n → FundamentalGroup M x} {γ' : Fin n' → FundamentalGroup M x}
    (hγ : ∀ i, FundamentalGroup.RepresentsLoop (γ i) (c i))
    (hγ' : ∀ i, FundamentalGroup.RepresentsLoop (γ' i) (c' i)) :
    n = n' ∧ ∏ i, f (γ i) = ∏ i, f (γ' i) :=
  h.prod_eq_of_isotopic hLL' f hconj hinv h' hγ hγ'

/-- The formula of Bullock, Przytycki and Sikora is meaningful on isotopy classes: for a
representation `ρ` of the fundamental group of a path-connected Hausdorff manifold in `SL₂(ℂ)`
there is a function on the isotopy classes of framed links whose value on the class of a link is
the product of the numbers `-tr ρ(γ i)`, for every family of core curves of the link and all
elements `γ i` of the fundamental group represented by them. -/
theorem exists_linkClass_prod_neg_matrixTrace [T2Space M] [PathConnectedSpace M] (x : M)
    (ρ : FundamentalGroup M x →* Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    ∃ T : LinkClass I M → ℂ, ∀ (L : FramedLink I M) (n : ℕ) (c : Fin n → C(Circle, M))
      (γ : Fin n → FundamentalGroup M x), L.HasCores c →
      (∀ i, FundamentalGroup.RepresentsLoop (γ i) (c i)) →
      T (Quotient.mk (FramedLink.isotopySetoid I M) L) =
        ∏ i, -(ρ (γ i) : Matrix (Fin 2) (Fin 2) ℂ).trace := by
  refine FramedLink.exists_linkClass_prod x
    (fun g => -(ρ g : Matrix (Fin 2) (Fin 2) ℂ).trace) (fun a g => ?_) (fun g => ?_)
  · have h : ρ (a * g * a⁻¹) = ρ a * ρ g * (ρ a)⁻¹ := by rw [map_mul, map_mul, map_inv]
    rw [h, Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm,
      ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel_left]
  · rw [map_inv, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two,
      Matrix.trace_fin_two, Matrix.trace_fin_two]
    simp [add_comm]

end General

section Value

/-- A value: `ℂ × ℝ` is simply connected, so for the link of `n` stacked circles, whatever core
curves and representing elements are chosen, the product of the values of a function `f` on the
fundamental group is `f 1 ^ n`.  For the trace in `SL₂` this is `2 ^ n`, the value on a trivial
link of `n` components. -/
theorem prod_link {x : ℂ × ℝ} {R : Type*} [CommMonoid R]
    (f : FundamentalGroup (ℂ × ℝ) x → R) (n k : ℕ) (c : Fin k → C(Circle, ℂ × ℝ))
    (h : (link n).HasCores c) (γ : Fin k → FundamentalGroup (ℂ × ℝ) x) :
    ∏ i, f (γ i) = f 1 ^ n := by
  have hk : k = n := h.eq_of_hasCores (hasCores_link n)
  subst hk
  have : ∀ i, γ i = 1 := fun i => Subsingleton.elim _ _
  simp [this]

end Value

end Skein.CoresSanity
