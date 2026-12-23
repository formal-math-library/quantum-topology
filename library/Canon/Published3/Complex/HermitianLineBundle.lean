/-
Hermitian holomorphic line bundles on a complex manifold.
-/
import Canon.Lemmas.Links3.Complex.RestrictScalars
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.VectorBundle.Basic

/-!
# Hermitian holomorphic line bundles

Let `M` be a complex manifold modelled on a complex normed space `E`.  A holomorphic line bundle
on `M` is given by local frames `e i` over the sets of an open cover, with holomorphic transition
functions, and a Hermitian metric on it by the squared lengths `|e i|²` of the frames.

## Main definitions

* `Published3.HermitianLineBundle E M`: the Hermitian holomorphic line bundles on `M`.
* `Published3.HermitianLineBundle.IsIsometric L L'`: the bundles `L` and `L'` are isometric.
* `Published3.HermitianLineBundle.trivial h h₀ hh`: the trivial bundle with the metric `h`.
* `Published3.HermitianLineBundle.tensor L`: the tensor product of a finite family of bundles.
* `Published3.HermitianLineBundle.dual L`: the dual bundle.
* `Published3.HermitianLineBundle.pullback f hf L`: the pullback along a holomorphic map.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Published3

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] (M : Type*) [TopologicalSpace M]
  [ChartedSpace E M]

/-- A *Hermitian holomorphic line bundle* on the complex manifold `M`: a holomorphic line bundle,
given by local trivialisations with holomorphic changes of coordinates, and a Hermitian metric on
it, given by the squared length of the local frame of every trivialisation, the section whose
coordinate is one.

See more: standard notion (Hermitian holomorphic line bundle)
Convention: holomorphic means complex analytic and the metric is smooth; the line bundle is Mathlib's `VectorBundleCore` with fibre `ℂ`; transition functions and squared lengths are read only on the domains of the trivialisations. -/
structure HermitianLineBundle where
  /-- The indices of the local trivialisations. -/
  Index : Type*
  /-- The line bundle, by its local trivialisations. -/
  core : VectorBundleCore ℂ M ℂ Index
  /-- The changes of coordinates are holomorphic. -/
  isContMDiff_core : core.IsContMDiff 𝓘(ℂ, E) ω
  /-- The squared lengths of the local frames. -/
  normSq : Index → M → ℝ
  /-- They are positive. -/
  normSq_pos : ∀ i, ∀ x ∈ core.baseSet i, 0 < normSq i x
  /-- They are smooth. -/
  contMDiffOn_normSq : ∀ i, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ (normSq i) (core.baseSet i)
  /-- They change with the frame. -/
  normSq_eq : ∀ i j, ∀ x ∈ core.baseSet i ∩ core.baseSet j,
    normSq i x = ‖core.coordChange i j x 1‖ ^ 2 * normSq j x

namespace HermitianLineBundle

variable {E M} (L : HermitianLineBundle E M)

/-- The transition function of two local frames, the function `g` with `e i = g e j`. -/
def transition (i j : L.Index) (x : M) : ℂ :=
  L.core.coordChange i j x 1

theorem coordChange_eq (i j : L.Index) (x : M) (v : ℂ) :
    L.core.coordChange i j x v = v * L.transition i j x := by
  rw [transition, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]

theorem transition_self {i : L.Index} {x : M} (hi : x ∈ L.core.baseSet i) :
    L.transition i i x = 1 :=
  L.core.coordChange_self i x hi 1

theorem transition_mul {i j k : L.Index} {x : M} (hi : x ∈ L.core.baseSet i)
    (hj : x ∈ L.core.baseSet j) (hk : x ∈ L.core.baseSet k) :
    L.transition i j x * L.transition j k x = L.transition i k x := by
  rw [← coordChange_eq]
  exact L.core.coordChange_comp i j k x ⟨⟨hi, hj⟩, hk⟩ 1

theorem transition_ne_zero {i j : L.Index} {x : M} (hi : x ∈ L.core.baseSet i)
    (hj : x ∈ L.core.baseSet j) : L.transition i j x ≠ 0 := fun h => by
  have := L.transition_mul hi hj hi
  rw [h, zero_mul, L.transition_self hi] at this
  exact zero_ne_one this

theorem contMDiffOn_transition (i j : L.Index) :
    ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ω (L.transition i j) (L.core.baseSet i ∩ L.core.baseSet j) :=
  ((ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).contMDiff (n := ω)).comp_contMDiffOn
    (L.isContMDiff_core.1 i j)

/-- The Hermitian line bundle with given transition functions, `e i = g i j e j`, and given squared
lengths `h i` of the local frames `e i` over the sets `U i` of an open cover. -/
def ofTransition {ι : Type*} (U : ι → Set M) (hU : ∀ i, IsOpen (U i)) (c : M → ι)
    (hc : ∀ x, x ∈ U (c x)) (g : ι → ι → M → ℂ)
    (hg : ∀ i j, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ω (g i j) (U i ∩ U j))
    (hg₁ : ∀ i, ∀ x ∈ U i, g i i x = 1)
    (hg₂ : ∀ i j k, ∀ x ∈ U i ∩ U j ∩ U k, g i j x * g j k x = g i k x) (h : ι → M → ℝ)
    (hh₀ : ∀ i, ∀ x ∈ U i, 0 < h i x) (hh : ∀ i, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ (h i) (U i))
    (hh₁ : ∀ i j, ∀ x ∈ U i ∩ U j, h i x = ‖g i j x‖ ^ 2 * h j x) :
    HermitianLineBundle E M where
  Index := ι
  core :=
    { baseSet := U
      isOpen_baseSet := hU
      indexAt := c
      mem_baseSet_at := hc
      coordChange i j x := ContinuousLinearMap.mul ℂ ℂ (g i j x)
      coordChange_self i x hx v := by simp [hg₁ i x hx]
      continuousOn_coordChange i j :=
        (ContinuousLinearMap.mul ℂ ℂ).continuous.comp_continuousOn (hg i j).continuousOn
      coordChange_comp i j k x hx v := by simp [← hg₂ i j k x hx, mul_left_comm, mul_assoc] }
  isContMDiff_core := ⟨fun i j =>
    (ContinuousLinearMap.mul ℂ ℂ).contMDiff.comp_contMDiffOn (hg i j)⟩
  normSq := h
  normSq_pos := hh₀
  contMDiffOn_normSq := hh
  normSq_eq i j x hx := by simpa using hh₁ i j x hx

/-- Two Hermitian holomorphic line bundles are *isometric*: there is an isomorphism of holomorphic
line bundles that respects the metrics.  It is given by holomorphic functions `u i j`, with the
local frame `e i` of the first bundle sent to `u i j` times the local frame `e' j` of the second.

See more: standard notion (isometric isomorphism of Hermitian holomorphic line bundles) -/
def IsIsometric (L L' : HermitianLineBundle E M) : Prop :=
  ∃ u : L.Index → L'.Index → M → ℂ,
    (∀ i j, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ω (u i j) (L.core.baseSet i ∩ L'.core.baseSet j)) ∧
    (∀ i i' j j',
      ∀ x ∈ L.core.baseSet i ∩ L.core.baseSet i' ∩ L'.core.baseSet j ∩ L'.core.baseSet j',
        u i j x * L'.transition j j' x = L.transition i i' x * u i' j' x) ∧
    ∀ i j, ∀ x ∈ L.core.baseSet i ∩ L'.core.baseSet j,
      L.normSq i x = ‖u i j x‖ ^ 2 * L'.normSq j x

/-- The trivial line bundle with the Hermitian metric for which the squared length of its frame `1`
is the positive smooth function `h`.

See more: standard notion (trivial line bundle with a Hermitian metric) -/
def trivial (h : M → ℝ) (h₀ : ∀ x, 0 < h x) (hh : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ h) :
    HermitianLineBundle E M :=
  ofTransition (ι := Unit) (fun _ => univ) (fun _ => isOpen_univ) (fun _ => ()) mem_univ
    (fun _ _ _ => 1) (fun _ _ => contMDiffOn_const) (fun _ _ _ => rfl)
    (fun _ _ _ _ _ => mul_one 1) (fun _ => h) (fun _ x _ => h₀ x) (fun _ => hh.contMDiffOn)
    (fun _ _ _ _ => by simp)

/-- The tensor product of a finite family of Hermitian holomorphic line bundles.  Its local frames
are the products of local frames of the factors, so transition functions and squared lengths are
multiplied.

See more: standard notion (tensor product of Hermitian line bundles) -/
def tensor {κ : Type*} [Fintype κ] (L : κ → HermitianLineBundle E M) : HermitianLineBundle E M :=
  ofTransition (ι := ∀ k, (L k).Index) (fun i => ⋂ k, (L k).core.baseSet (i k))
    (fun i => isOpen_iInter_of_finite fun k => (L k).core.isOpen_baseSet (i k))
    (fun x k => (L k).core.indexAt x) (fun x => mem_iInter.2 fun k => (L k).core.mem_baseSet_at x)
    (fun i j x => ∏ k, (L k).transition (i k) (j k) x)
    (fun i j => contMDiffOn_finsetProd fun k _ =>
      ((L k).contMDiffOn_transition (i k) (j k)).mono fun x hx =>
        ⟨mem_iInter.1 hx.1 k, mem_iInter.1 hx.2 k⟩)
    (fun i x hx => Finset.prod_eq_one fun k _ => (L k).transition_self (mem_iInter.1 hx k))
    (fun i j k x hx => by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun l _ => (L l).transition_mul (mem_iInter.1 hx.1.1 l)
        (mem_iInter.1 hx.1.2 l) (mem_iInter.1 hx.2 l))
    (fun i x => ∏ k, (L k).normSq (i k) x)
    (fun i x hx => Finset.prod_pos fun k _ => (L k).normSq_pos (i k) x (mem_iInter.1 hx k))
    (fun i => contMDiffOn_finsetProd fun k _ =>
      ((L k).contMDiffOn_normSq (i k)).mono fun x hx => mem_iInter.1 hx k)
    (fun i j x hx => by
      rw [norm_prod, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun k _ =>
        (L k).normSq_eq (i k) (j k) x ⟨mem_iInter.1 hx.1 k, mem_iInter.1 hx.2 k⟩)

/-- The dual of a Hermitian holomorphic line bundle.  Its local frames are dual to those of the
bundle, so transition functions and squared lengths are inverted.

See more: standard notion (dual of a Hermitian line bundle) -/
def dual : HermitianLineBundle E M :=
  ofTransition L.core.baseSet L.core.isOpen_baseSet L.core.indexAt L.core.mem_baseSet_at
    (fun i j x => (L.transition i j x)⁻¹)
    (fun i j => (L.contMDiffOn_transition i j).inv₀ fun x hx => L.transition_ne_zero hx.1 hx.2)
    (fun i x hx => by rw [L.transition_self hx, inv_one])
    (fun i j k x hx => by rw [← mul_inv, L.transition_mul hx.1.1 hx.1.2 hx.2])
    (fun i x => (L.normSq i x)⁻¹)
    (fun i x hx => inv_pos.2 (L.normSq_pos i x hx))
    (fun i => (L.contMDiffOn_normSq i).inv₀ fun x hx => (L.normSq_pos i x hx).ne')
    (fun i j x hx => by
      rw [L.normSq_eq i j x hx, mul_inv, norm_inv, inv_pow]
      rfl)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {N : Type*} [TopologicalSpace N]
  [ChartedSpace F N]

theorem contMDiffOn_transition_comp {f : N → M} (hf : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, E) ω f)
    (i j : L.Index) : ContMDiffOn 𝓘(ℂ, F) 𝓘(ℂ) ω (fun y => L.transition i j (f y))
      (f ⁻¹' L.core.baseSet i ∩ f ⁻¹' L.core.baseSet j) :=
  (L.contMDiffOn_transition i j).comp hf.contMDiffOn fun _ hy => hy

/-- The pullback of a Hermitian holomorphic line bundle along a holomorphic map `f`.  Its local
frames are those of the bundle at the image points.

See more: standard notion (pullback of a Hermitian line bundle along a holomorphic map) -/
def pullback (f : N → M) (hf : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, E) ω f) : HermitianLineBundle F N :=
  ofTransition (fun i => f ⁻¹' L.core.baseSet i)
    (fun i => (L.core.isOpen_baseSet i).preimage hf.continuous) (fun y => L.core.indexAt (f y))
    (fun y => L.core.mem_baseSet_at (f y)) (fun i j y => L.transition i j (f y))
    (L.contMDiffOn_transition_comp hf) (fun _ _ hy => L.transition_self hy)
    (fun _ _ _ _ hy => L.transition_mul hy.1.1 hy.1.2 hy.2) (fun i y => L.normSq i (f y))
    (fun i y => L.normSq_pos i (f y))
    (fun i => (L.contMDiffOn_normSq i).comp (contMDiff_real hf).contMDiffOn fun _ hy => hy)
    (fun i j y => L.normSq_eq i j (f y))

end HermitianLineBundle

end Published3
