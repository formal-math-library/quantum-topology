import Canon.Other.Proofs.Algebra.TensorMultidegree
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.Natural
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.NormalForm
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# The product of states is bijective

Products of non-zero states do not vanish, as values multiply on disjoint unions and merging
spheres is injective. In a normal form of both factors the products of the lines of the spheres
are therefore the lines of the unions, and naturality moves the normal forms past `Pᵗ`. So `Pᵗ`
is surjective, it carries the parts of two multidegrees onto the part of their juxtaposition, and
as these are independent it is injective.

Existence, uniqueness and associativity of composites, the left unit, existence and uniqueness of
the values, the values on unions, the pants, the normal form, the injectivity of merging, and the
states of single spheres and their shifts are hypotheses here.

## Main results

* `Canon.IsStatePairing.bijective_pantsProduct`;
* `Canon.IsStatePairing.map_pantsProduct_part`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff TensorProduct

namespace Canon

open DecoratedCobordism DecoratedSurface

variable {r : ℕ} [r.AtLeastTwo]

/-- A linear map out of a tensor product through which products of separating functionals factor
is injective. -/
lemma injective_of_forall_exists_factor {M N V : Type*} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] [AddCommGroup V] [Module ℂ V] {α β : Type*}
    {a : α → M →ₗ[ℂ] ℂ} {b : β → N →ₗ[ℂ] ℂ} (ha : ∀ x, (∀ i, a i x = 0) → x = 0)
    (hb : ∀ y, (∀ j, b j y = 0) → y = 0) (F : M ⊗[ℂ] N →ₗ[ℂ] V)
    (h : ∀ i j, ∃ ψ : V →ₗ[ℂ] ℂ, ∀ x y, ψ (F (x ⊗ₜ y)) = a i x * b j y) : Function.Injective F := by
  classical
  refine (injective_iff_map_eq_zero F).2 fun t ht ↦ ?_
  have hs : ∀ i, TensorProduct.lid ℂ N ((a i).rTensor N t) = 0 := fun i ↦ hb _ fun j ↦ by
    obtain ⟨ψ, hψ⟩ := h i j
    have e : b j ∘ₗ (TensorProduct.lid ℂ N).toLinearMap ∘ₗ (a i).rTensor N = ψ ∘ₗ F :=
      TensorProduct.ext' fun x y ↦ by simp [hψ]
    have := LinearMap.congr_fun e t
    simpa [ht] using this
  let B := Module.Basis.ofVectorSpace ℂ N
  refine (TensorProduct.equivFinsuppOfBasisRight (M := M) B).map_eq_zero_iff.1
    (Finsupp.ext fun k ↦ ha _ fun i ↦ ?_)
  have e : a i ∘ₗ Finsupp.lapply k ∘ₗ
      (TensorProduct.equivFinsuppOfBasisRight (M := M) B).toLinearMap
      = B.coord k ∘ₗ (TensorProduct.lid ℂ N).toLinearMap ∘ₗ (a i).rTensor N :=
    TensorProduct.ext' fun x y ↦ by simp [mul_comm]
  have := LinearMap.congr_fun e t
  simpa [hs i] using this

/-- A linear map that carries the members of a spanning family into the members of an independent
one, injectively on each, is injective, and if it is surjective it carries them onto these. -/
lemma iSupIndep.injective_and_map_eq {M V : Type*} [AddCommMonoid M] [Module ℂ M] [AddCommGroup V]
    [Module ℂ V] {κ : Type*} {p : κ → Submodule ℂ M} {q : κ → Submodule ℂ V} (hq : iSupIndep q)
    (hp : ⨆ k, p k = ⊤) {F : M →ₗ[ℂ] V} (hF : ∀ k, (p k).map F ≤ q k)
    (hinj : ∀ k, ∀ x ∈ p k, F x = 0 → x = 0) :
    Function.Injective F ∧ (Function.Surjective F → ∀ k, (p k).map F = q k) := by
  classical
  let := Module.addCommMonoidToAddCommGroup ℂ (M := M)
  refine ⟨(injective_iff_map_eq_zero F).2 fun x hx ↦ ?_, fun hs k ↦ (hF k).antisymm ?_⟩
  · obtain ⟨f, hf, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 (hp ▸ Submodule.mem_top :
      x ∈ ⨆ k, p k)
    refine Finset.sum_eq_zero fun k hk ↦ hinj k _ (hf k) ?_
    refine Submodule.disjoint_def.1 (iSupIndep_def.1 hq k) _
      (hF k (Submodule.mem_map_of_mem (hf k))) ?_
    rw [Finsupp.sum, map_sum, ← Finset.add_sum_erase _ _ hk, add_eq_zero_iff_eq_neg] at hx
    rw [hx]
    exact Submodule.neg_mem _ (Submodule.sum_mem _ fun l hl ↦
      Submodule.mem_iSup_of_mem l (Submodule.mem_iSup_of_mem (Finset.ne_of_mem_erase hl)
        (hF l (Submodule.mem_map_of_mem (hf l)))))
  · refine (iSupIndep.le_biSup_of_iSup_eq_top hq hF (σ := id) ?_ k).trans (iSup₂_le fun i h ↦ ?_)
    · rw [← Submodule.map_iSup, hp, Submodule.map_top, LinearMap.range_eq_top.2 hs]
    · obtain rfl : i = k := h
      exact le_rfl

variable {P : StatePairing r}
  (hC : ∀ {S T U : DecoratedSurface r} (M : DecoratedCobordism S T)
    (N : DecoratedCobordism T U), ∃ K, IsComposite M N K)
  (hU : ∀ {S T U : DecoratedSurface r} (M : DecoratedCobordism S T) (N : DecoratedCobordism T U)
    K K', IsComposite M N K → IsComposite M N K' → K.IsDiffeomorphic K')
  (hA : ∀ {R S T U : DecoratedSurface r} (M : DecoratedCobordism R S) (N : DecoratedCobordism S T)
    (L : DecoratedCobordism T U) MN NL K K', IsComposite M N MN → IsComposite MN L K →
      IsComposite N L NL → IsComposite M NL K' → K.IsDiffeomorphic K')
  (hL : ∀ {S T : DecoratedSurface r} (M : DecoratedCobordism S T),
    IsComposite S.identityCylinder M M)
  (hP : IsStatePairing P)
  (hZ : ∀ C : DecoratedCobordism (empty r) (empty r), ∃! z, C.IsZValue z)
  (hX : ∀ {A B : DecoratedSurface r} (N : DecoratedCobordism A (empty r))
    (N' : DecoratedCobordism B (empty r)), ∃ N'' : DecoratedCobordism (A.disjointUnion B) (empty r),
      ∀ W W', P (A.disjointUnion B) N'' ((W.disjointSum W').changeEmptyIn (B := empty r)) =
          P A N W * P B N' W')
  (hQ : ∀ k l n : ℤ, n = k + l → ∃ Q : DecoratedCobordism
    ((gradingSphere r k).disjointUnion (gradingSphere r l)) (gradingSphere r n), Q.IsPants k l)
  (hQu : ∀ {k l n : ℤ} {B : DecoratedSurface r} {I I' : DecoratedCobordism B B}
    {Q Q' : DecoratedCobordism ((gradingSphere r k).disjointUnion (gradingSphere r l))
      (gradingSphere r n)} {K K'},
      Q.IsPants k l → Q'.IsPants k l → I.IsIdentity → I'.IsIdentity →
        DecoratedCobordism.IsDisjointUnion I Q K → DecoratedCobordism.IsDisjointUnion I' Q' K' →
          ∀ {W X X'}, IsComposite W K X → IsComposite W K' X' →
            universalSpace.vector (P (B.disjointUnion (gradingSphere r n))) X =
              universalSpace.vector (P (B.disjointUnion (gradingSphere r n))) X')
  (hM : ∀ {k l n : ℤ} {B : DecoratedSurface r}
    {Q : DecoratedCobordism ((gradingSphere r k).disjointUnion (gradingSphere r l))
      (gradingSphere r n)}, Q.IsPants k l → ∀ f,
        IsStateSpaceMap P (B.identityCylinder.disjointSum Q) f → Function.Injective f)
  (hB : ∃ B : DecoratedCobordism (empty r) (gradingSphere r (-0)), B.IsUnitBall)
  (h0 : ∀ n : ℤ, n ≠ 0 → Subsingleton (decoratedStateSpace P (gradingSphere r n)))
  (h1 : ∀ B : DecoratedCobordism (empty r) (gradingSphere r (-0)), B.IsUnitBall →
    Submodule.span ℂ {universalSpace.vector (P (gradingSphere r (-0))) B} = ⊤)
  (hS : ∀ (B : DecoratedSurface r) (n : ℤ) (β : ℂ)
    (W : DecoratedCobordism (empty r) (B.disjointUnion (gradingSphere r n))),
      universalSpace.vector (P (B.disjointUnion (gradingSphere r n)))
          (W.degreeShift (Fin.append 0 fun _ ↦ QuotientAddGroup.mk β)) =
        qPow r (-2 * (halfOrder r : ℂ) * n * β) • universalSpace.vector (P _) W)
  (hN : ∀ S : DecoratedSurface r, ∃ (ι : Type) (_ : Fintype ι)
    (n : ι → Fin S.numComponents → ℤ) (G : ∀ j, DecoratedCobordism (sphereUnion r (n j)) S),
    (∀ j (ϕ : Fin S.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)),
      IsComposite ((sphereUnion r (n j)).degreeCylinder
          (ϕ ∘ Fin.cast (numComponents_sphereUnion r _))) (G j) ((G j).degreeShift ϕ)) ∧
      ∀ B, Submodule.span ℂ {x | ∃ j W X, IsComposite W ((G j).disjointSum B.identityCylinder) X ∧
        universalSpace.vector (P (S.disjointUnion B)) X = x} = ⊤)
  {S T : DecoratedSurface r}

namespace IsStatePairing

omit hC hU hA hL hP hZ in
/-- The map of graded spaces of a cobordism on a degree is that of its sum with the cylinder of the
sphere. -/
theorem isGradedStateSpaceMap_apply {M : DecoratedCobordism S T} {F}
    (hF : IsGradedStateSpaceMap P M F) {m : ℤ} {f}
    (hf : IsStateSpaceMap P (M.disjointSum (gradingSphere r (-m)).identityCylinder) f) (x) :
    F (DirectSum.lof ℂ ℤ _ m x) = DirectSum.lof ℂ ℤ _ m (f x) := by
  obtain ⟨I, K, f', hI, hK, hf', hFf⟩ := hF m
  rw [hFf, isStateSpaceMap_unique (hK.isDiffeomorphic (isDisjointUnion_disjointSum _ _)
    (isDiffeomorphic_refl M) (hI.isDiffeomorphic (isIdentity_identityCylinder _))) hf' hf]

include hC hU hA hL hP hZ hQ hQu in
/-- On two degrees the product is one linear map into the sum of the degrees, through which the
values on the union factor. -/
theorem exists_product_component {μ} (hμ : IsPantsProduct P S T μ) (m n : ℤ) :
    ∃ (Q : DecoratedCobordism ((gradingSphere r (-m)).disjointUnion (gradingSphere r (-n)))
      (gradingSphere r (-(m + n)))) (f : decoratedStateSpace P
        ((S.disjointUnion (gradingSphere r (-m))).disjointUnion
          (T.disjointUnion (gradingSphere r (-n)))) →ₗ[ℂ]
      decoratedStateSpace P ((S.disjointUnion T).disjointUnion (gradingSphere r (-(m + n))))),
      Q.IsPants (-m) (-n) ∧
      IsStateSpaceMap P (((S.disjointUnion T).identityCylinder.disjointSum Q).relabelIn
        (Relabelling.sumFour S T (gradingSphere r (-m)) (gradingSphere r (-n)))) f ∧
      ∀ W W', μ (DirectSum.lof ℂ ℤ _ m (universalSpace.vector _ W) ⊗ₜ[ℂ]
          DirectSum.lof ℂ ℤ _ n (universalSpace.vector _ W')) =
        DirectSum.lof ℂ ℤ _ (m + n)
          (f (universalSpace.vector (P _) ((W.disjointSum W').changeEmptyIn (B := empty r)))) := by
  obtain ⟨Q, hQ'⟩ := hQ (-m) (-n) (-(m + n)) (by ring)
  obtain ⟨f, hf⟩ := exists_isStateSpaceMap hP hZ hU hA
    (((S.disjointUnion T).identityCylinder.disjointSum Q).relabelIn
      (Relabelling.sumFour S T (gradingSphere r (-m)) (gradingSphere r (-n))))
  refine ⟨Q, f, hQ', hf, fun W W' ↦ ?_⟩
  obtain ⟨X, hX⟩ := exists_isProductState hC hQ W W'
  obtain ⟨X₀, h₀⟩ := hC ((W.disjointSum W').changeEmptyIn (B := empty r))
    (((S.disjointUnion T).identityCylinder.disjointSum Q).relabelIn
      (Relabelling.sumFour S T (gradingSphere r (-m)) (gradingSphere r (-n))))
  rw [hμ.1 m n W W' X hX, (hf _).2 X₀ h₀,
    hP.vector_eq_union_exchange hC hU hA hL hZ hQu hQ' hX h₀]

include hC hU hA hL hP hZ hX hQ hQu hM in
/-- The product of two degrees is injective. -/
theorem injective_pantsProduct_lof {μ} (hμ : IsPantsProduct P S T μ) (m n : ℤ) :
    Function.Injective (μ ∘ₗ TensorProduct.map
      (DirectSum.lof ℂ ℤ (fun j ↦ decoratedStateSpace P (S.disjointUnion (gradingSphere r (-j)))) m)
      (DirectSum.lof ℂ ℤ (fun j ↦ decoratedStateSpace P (T.disjointUnion (gradingSphere r (-j))))
        n)) := by
  obtain ⟨Q, f, hQ', hf, hfμ⟩ := exists_product_component hC hU hA hL hP hZ hQ hQu hμ m n
  obtain ⟨g, hg⟩ := exists_isStateSpaceMap hP hZ hU hA
    ((S.disjointUnion T).identityCylinder.disjointSum Q)
  obtain ⟨e, he⟩ := hP.exists_linearEquiv_relabel hU hZ
    (Relabelling.sumFour S T (gradingSphere r (-m)) (gradingSphere r (-n)))
  have hfe : f = g ∘ₗ e.toLinearMap :=
    LinearMap.ext_on_range universalSpace.span_vector fun U ↦ by
      obtain ⟨X, hX⟩ := hC U _
      show f (universalSpace.vector (P _) U) = g (e (universalSpace.vector (P _) U))
      rw [(hf U).2 X hX, he, (hg _).2 X (hX.relabel_left _)]
  obtain ⟨finv, hfinv⟩ := LinearMap.exists_leftInverse_of_injective f
    (LinearMap.ker_eq_bot.2 (hfe ▸ (hM hQ' g hg).comp e.injective))
  refine injective_of_forall_exists_factor
    (M := decoratedStateSpace P (S.disjointUnion (gradingSphere r (-m))))
    (N := decoratedStateSpace P (T.disjointUnion (gradingSphere r (-n))))
    (V := gradedStateSpace P (S.disjointUnion T))
    (a := fun N ↦ universalSpace.evaluate N) (b := fun N ↦ universalSpace.evaluate N)
    (fun x h ↦ universalSpace.ext_evaluate fun N ↦ by rw [h N, map_zero])
    (fun y h ↦ universalSpace.ext_evaluate fun N ↦ by rw [h N, map_zero]) _ fun N N' ↦ ?_
  obtain ⟨N'', hN''⟩ := hX N N'
  let V : ℤ → Type 1 := fun j ↦
    decoratedStateSpace P ((S.disjointUnion T).disjointUnion (gradingSphere r (-j)))
  refine ⟨universalSpace.evaluate N'' ∘ₗ finv ∘ₗ DirectSum.component ℂ ℤ V (m + n), fun x y ↦ ?_⟩
  have e : (universalSpace.evaluate N'' ∘ₗ finv ∘ₗ DirectSum.component ℂ ℤ V (m + n)) ∘ₗ
      (μ ∘ₗ TensorProduct.map (DirectSum.lof ℂ ℤ
        (fun j ↦ decoratedStateSpace P (S.disjointUnion (gradingSphere r (-j)))) m)
        (DirectSum.lof ℂ ℤ
          (fun j ↦ decoratedStateSpace P (T.disjointUnion (gradingSphere r (-j)))) n)) =
    LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map (universalSpace.evaluate N)
      (universalSpace.evaluate N') := by
    refine TensorProduct.ext (LinearMap.ext_on_range universalSpace.span_vector fun W ↦
      LinearMap.ext_on_range universalSpace.span_vector fun W' ↦ ?_)
    show universalSpace.evaluate N'' (finv (DirectSum.component ℂ ℤ V (m + n)
      (μ (DirectSum.lof ℂ ℤ _ m (universalSpace.vector _ W) ⊗ₜ[ℂ]
        DirectSum.lof ℂ ℤ _ n (universalSpace.vector _ W'))))) =
      universalSpace.evaluate N (universalSpace.vector _ W) *
        universalSpace.evaluate N' (universalSpace.vector _ W')
    rw [hfμ, DirectSum.component.lof_self (R := ℂ) (M := V),
      show ∀ z, finv (f z) = z from LinearMap.congr_fun hfinv, universalSpace.evaluate_vector,
      universalSpace.evaluate_vector, universalSpace.evaluate_vector, hN'']
  exact (LinearMap.congr_fun e (x ⊗ₜ[ℂ] y)).trans (by simp)

include hC hU hA hL hP hZ hQ hQu in
/-- The product of two degrees lies in the sum of the degrees. -/
theorem pantsProduct_lof_mem {μ} (hμ : IsPantsProduct P S T μ) {m n : ℤ} (x) (y) :
    μ (DirectSum.lof ℂ ℤ _ m x ⊗ₜ[ℂ] DirectSum.lof ℂ ℤ _ n y) ∈
      LinearMap.range (DirectSum.lof ℂ ℤ (fun j ↦ decoratedStateSpace P
        ((S.disjointUnion T).disjointUnion (gradingSphere r (-j)))) (m + n)) := by
  obtain ⟨Q, f, -, -, hfμ⟩ := exists_product_component hC hU hA hL hP hZ hQ hQu hμ m n
  have hy : ∀ W, μ (DirectSum.lof ℂ ℤ _ m (universalSpace.vector _ W) ⊗ₜ[ℂ]
      DirectSum.lof ℂ ℤ _ n y) ∈ LinearMap.range (DirectSum.lof ℂ ℤ (fun j ↦ decoratedStateSpace P
        ((S.disjointUnion T).disjointUnion (gradingSphere r (-j)))) (m + n)) := fun W ↦ by
    have : y ∈ Submodule.span ℂ (Set.range (universalSpace.vector (P _))) :=
      universalSpace.span_vector.ge trivial
    induction this using Submodule.span_induction with
    | mem z hz => obtain ⟨W', rfl⟩ := hz; exact ⟨_, (hfμ W W').symm⟩
    | zero => simp
    | add a b _ _ ha hb => simpa [TensorProduct.tmul_add] using add_mem ha hb
    | smul c a _ ha => simpa [TensorProduct.tmul_smul] using Submodule.smul_mem _ c ha
  have : x ∈ Submodule.span ℂ (Set.range (universalSpace.vector (P _))) :=
    universalSpace.span_vector.ge trivial
  induction this using Submodule.span_induction with
  | mem z hz => obtain ⟨W, rfl⟩ := hz; exact hy W
  | zero => simp
  | add a b _ _ ha hb => simpa [TensorProduct.add_tmul] using add_mem ha hb
  | smul c a _ ha =>
    rw [map_smul, ← TensorProduct.smul_tmul', map_smul]
    exact Submodule.smul_mem _ c ha

include hP hZ hU hA hQ hM hB h0 h1 in
/-- Two unions of spheres beside a sphere have at most one state up to factors, none unless the
degrees add up to zero, and only if each union beside the sphere of opposite degree has one. -/
theorem sphereUnion_disjointUnion_stateSpace {c d : ℕ} (a : Fin c → ℤ) (b : Fin d → ℤ) {p : ℤ}
    {z : decoratedStateSpace P (((sphereUnion r a).disjointUnion (sphereUnion r b)).disjointUnion
      (gradingSphere r (-p)))} (hz : z ≠ 0) :
    Module.Finite ℂ (decoratedStateSpace P (((sphereUnion r a).disjointUnion
        (sphereUnion r b)).disjointUnion (gradingSphere r (-p)))) ∧
      Module.finrank ℂ (decoratedStateSpace P (((sphereUnion r a).disjointUnion
        (sphereUnion r b)).disjointUnion (gradingSphere r (-p)))) = 1 ∧
      p = ∑ i, a i + ∑ i, b i ∧
      (∃ x : decoratedStateSpace P
        ((sphereUnion r a).disjointUnion (gradingSphere r (-∑ i, a i))), x ≠ 0) ∧
      ∃ y : decoratedStateSpace P
        ((sphereUnion r b).disjointUnion (gradingSphere r (-∑ i, b i))), y ≠ 0 := by
  obtain ⟨g, hg⟩ := exists_injective_merge hU hA hP hZ hQ hM b (sphereUnion r a) (l := -p)
    (l' := ∑ i, b i + -p) rfl
  obtain ⟨hfin, hrank, hsub⟩ :=
    sphereUnion_stateSpace hU hA hP hZ hQ hM hB h0 h1 a (∑ i, b i + -p)
  have hgz : g z ≠ 0 := fun h ↦ hz (hg (h.trans (map_zero g).symm))
  have hp : p = ∑ i, a i + ∑ i, b i := by
    by_contra h
    have := hsub (fun e ↦ h (by linarith))
    exact hgz (Subsingleton.elim _ _)
  have := Module.Finite.of_injective g hg
  refine ⟨this, le_antisymm ((LinearMap.finrank_le_finrank_of_injective hg).trans hrank)
    (Module.finrank_pos_iff.2 ⟨⟨z, 0, hz⟩⟩), hp, ?_, ?_⟩
  · rw [show -∑ i, a i = ∑ i, b i + -p by linarith]
    exact ⟨g z, hgz⟩
  · obtain ⟨e, -⟩ := hP.exists_linearEquiv_relabel hU hZ
      ((Relabelling.sumComm (sphereUnion r a) (sphereUnion r b)).sumRight (gradingSphere r (-p)))
    obtain ⟨g', hg'⟩ := exists_injective_merge hU hA hP hZ hQ hM a (sphereUnion r b) (l := -p)
      (l' := -∑ i, b i) (by linarith)
    exact ⟨g' (e z), fun h ↦ hz (e.injective ((hg' (h.trans (map_zero g').symm)).trans
      (map_zero e).symm))⟩

include hP hZ hC hU hA hS in
/-- Composites with the sum of two cobordisms through which degree cylinders pass, from unions of
spheres, beside a sphere, lie in the part of the juxtaposed multidegrees. -/
theorem range_le_multidegreePart_disjointSum {a : Fin S.numComponents → ℤ}
    {b : Fin T.numComponents → ℤ} {G : DecoratedCobordism (sphereUnion r a) S}
    {G' : DecoratedCobordism (sphereUnion r b) T}
    (hG : ∀ ϕ : Fin S.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ),
      IsComposite ((sphereUnion r a).degreeCylinder
        (ϕ ∘ Fin.cast (numComponents_sphereUnion r a))) G (G.degreeShift ϕ))
    (hG' : ∀ ϕ : Fin T.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ),
      IsComposite ((sphereUnion r b).degreeCylinder
        (ϕ ∘ Fin.cast (numComponents_sphereUnion r b))) G' (G'.degreeShift ϕ))
    {l : ℤ} {g}
    (hg : IsStateSpaceMap P ((G.disjointSum G').disjointSum (gradingSphere r l).identityCylinder)
      g) :
    LinearMap.range g ≤ multidegreePart P ((S.disjointUnion T).disjointUnion (gradingSphere r l))
      (Fin.append (Fin.append a b) fun _ ↦ l) := by
  refine range_le_multidegreePart hC hU hA hS (fun ϕ ↦ ?_) hg
  let ϕ₁ : Fin S.numComponents → ℂ := fun i ↦ ϕ (Fin.castAdd T.numComponents i)
  let ϕ₂ : Fin T.numComponents → ℂ := fun i ↦ ϕ (Fin.natAdd S.numComponents i)
  have hϕ : (fun i ↦ QuotientAddGroup.mk (ϕ i) : Fin (S.numComponents + T.numComponents) →
      ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) =
        Fin.append (fun i ↦ QuotientAddGroup.mk (ϕ₁ i)) fun i ↦ QuotientAddGroup.mk (ϕ₂ i) := by
    funext i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · rw [Fin.append_left]
    · rw [Fin.append_right]
  refine ⟨Fin.append
    ((fun i ↦ QuotientAddGroup.mk (ϕ₁ i)) ∘ Fin.cast (numComponents_sphereUnion r a))
    ((fun i ↦ QuotientAddGroup.mk (ϕ₂ i)) ∘ Fin.cast (numComponents_sphereUnion r b)), ?_,
    fun W ↦ ?_⟩
  · refine (congrArg (fun d ↦ IsComposite _ _ ((G.disjointSum G').degreeShift d)) hϕ).mpr ?_
    exact (hG fun i ↦ QuotientAddGroup.mk (ϕ₁ i)).disjointUnion
      (hG' fun i ↦ QuotientAddGroup.mk (ϕ₂ i))
      ((sphereUnion r a).isDisjointUnion_degreeCylinder (sphereUnion r b) _ _)
      (isDisjointUnion_disjointSum _ _) ((isDisjointUnion_disjointSum _ _).degreeShift _ _)
  · refine (vector_degreeShift_disjointUnion hU hP hZ
      (vector_degreeShift_sphereUnion_cast hU hP hZ hS a ϕ₁)
      (vector_degreeShift_sphereUnion_cast hU hP hZ hS b ϕ₂) _ W).trans (congrArg (· • _) ?_)
    refine (qPow_add r _ _).symm.trans (congrArg (qPow r) ?_)
    refine (mul_add _ _ _).symm.trans (congrArg (-2 * (halfOrder r : ℂ) * ·) ?_)
    refine Eq.trans ?_ (Fin.sum_univ_add (a := S.numComponents) (b := T.numComponents)
      fun i ↦ ((Fin.append a b) i : ℂ) * ϕ i).symm
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
      (Finset.sum_congr rfl fun i _ ↦ ?_)
    · rw [Fin.append_left]
    · rw [Fin.append_right]

include hP hZ hC hU hA hL hX hQ hQu hM hB h0 h1 hN in
/-- The product is onto. -/
theorem surjective_pantsProduct {μ} (hμ : IsPantsProduct P S T μ) : Function.Surjective μ := by
  classical
  obtain ⟨ι, -, a, G, -, hspanG⟩ := hN S
  obtain ⟨ι', -, b, G', -, hspanG'⟩ := hN T
  have hspan : IsSpanningStateFamily P fun q : ι × ι' ↦ (G q.1).disjointSum (G' q.2) :=
    IsSpanningStateFamily.disjointSum hP hZ hC hU hA hL hspanG hspanG'
  refine LinearMap.range_eq_top.1 (eq_top_of_forall_range_lof_le
    (V := fun p ↦ decoratedStateSpace P ((S.disjointUnion T).disjointUnion (gradingSphere r (-p))))
    fun p ↦ ?_)
  rw [LinearMap.range_eq_map, ← hspan (gradingSphere r (-p)), Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨⟨j, i⟩, W, X, hWX, rfl⟩, rfl⟩
  obtain ⟨h, hh⟩ := exists_isStateSpaceMap hP hZ hU hA
    (((G j).disjointSum (G' i)).disjointSum (gradingSphere r (-p)).identityCylinder)
  rw [← (hh W).2 X hWX]
  by_cases hz : universalSpace.vector
      (P (((sphereUnion r (a j)).disjointUnion (sphereUnion r (b i))).disjointUnion
        (gradingSphere r (-p)))) W = 0
  · simp [hz]
  obtain ⟨hfin, hrank, hp, ⟨x, hx⟩, y, hy⟩ :=
    sphereUnion_disjointUnion_stateSpace hU hA hP hZ hQ hM hB h0 h1 (a j) (b i) hz
  subst hp
  obtain ⟨F, hF⟩ := exists_isGradedStateSpaceMap hP hZ hU hA (G j)
  obtain ⟨F', hF'⟩ := exists_isGradedStateSpaceMap hP hZ hU hA (G' i)
  obtain ⟨H, hH⟩ := exists_isGradedStateSpaceMap hP hZ hU hA ((G j).disjointSum (G' i))
  obtain ⟨ν, hν⟩ := hP.exists_isPantsProduct hC hU hA hZ hQ hQu (sphereUnion r (a j))
    (sphereUnion r (b i))
  obtain ⟨v, hv⟩ := pantsProduct_lof_mem hC hU hA hL hP hZ hQ hQu hν x y
  have hxy : x ⊗ₜ[ℂ] y ≠ 0 := fun e ↦ by
    obtain ⟨N, hN'⟩ : ∃ N, universalSpace.evaluate N x ≠ 0 := by
      by_contra! h'
      exact hx (universalSpace.ext_evaluate fun N ↦ (h' N).trans (map_zero _).symm)
    obtain ⟨N', hN''⟩ : ∃ N, universalSpace.evaluate N y ≠ 0 := by
      by_contra! h'
      exact hy (universalSpace.ext_evaluate fun N ↦ (h' N).trans (map_zero _).symm)
    have := congrArg (LinearMap.mul' ℂ ℂ ∘ₗ
      TensorProduct.map (universalSpace.evaluate N) (universalSpace.evaluate N')) e
    simp [hN', hN''] at this
  have hv0 : v ≠ 0 := fun e ↦ hxy (injective_pantsProduct_lof hC hU hA hL hP hZ hX hQ hQu hM hν _ _
    (Eq.trans (by simpa [e] using hv.symm) (map_zero _).symm))
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one hrank hv0 (universalSpace.vector _ W)
  refine ⟨c • TensorProduct.map F F'
    (DirectSum.lof ℂ ℤ _ (∑ k, a j k) x ⊗ₜ[ℂ] DirectSum.lof ℂ ℤ _ (∑ k, b i k) y), ?_⟩
  have key := LinearMap.congr_fun (hP.pantsProduct_natural hC hU hA hL hZ hQ hQu
    (isDisjointUnion_disjointSum (G j) (G' i)) hF hF' hH hν hμ)
      (DirectSum.lof ℂ ℤ _ (∑ k, a j k) x ⊗ₜ[ℂ] DirectSum.lof ℂ ℤ _ (∑ k, b i k) y)
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at key
  rw [map_smul, ← key, ← hv, isGradedStateSpaceMap_apply hH hh, ← hc, map_smul, map_smul]

include hP hZ hC hU hA hS in
/-- The part of a multidegree is spanned by the images of the unions of spheres of that
multidegree in a spanning family through which degree cylinders pass. -/
theorem multidegreePart_le_iSup_range {ι : Type} {a : ι → Fin S.numComponents → ℤ}
    {G : ∀ j, DecoratedCobordism (sphereUnion r (a j)) S}
    (hG : ∀ j (ϕ : Fin S.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)),
      IsComposite ((sphereUnion r (a j)).degreeCylinder
        (ϕ ∘ Fin.cast (numComponents_sphereUnion r _))) (G j) ((G j).degreeShift ϕ))
    (hspan : IsSpanningStateFamily P G) (l : ℤ)
    {g : ∀ j, decoratedStateSpace P ((sphereUnion r (a j)).disjointUnion (gradingSphere r l)) →ₗ[ℂ]
      decoratedStateSpace P (S.disjointUnion (gradingSphere r l))}
    (hg : ∀ j, IsStateSpaceMap P ((G j).disjointSum (gradingSphere r l).identityCylinder) (g j))
    (k : Fin S.numComponents → ℤ) :
    multidegreePart P (S.disjointUnion (gradingSphere r l)) (Fin.append k fun _ ↦ l) ≤
      ⨆ (j) (_ : a j = k), LinearMap.range (g j) := by
  refine (iSupIndep.le_biSup_of_iSup_eq_top
    (M := decoratedStateSpace P (S.disjointUnion (gradingSphere r l)))
    (p := multidegreePart P (S.disjointUnion (gradingSphere r l)))
    (iSupIndep_multidegreePart hU hA hP hZ (S.disjointUnion (gradingSphere r l)))
    (f := fun j ↦ LinearMap.range (g j)) (σ := fun j ↦ Fin.append (a j) fun _ : Fin 1 ↦ l)
    (fun j ↦ range_le_multidegreePart
      hC hU hA hS (fun ϕ ↦ ⟨_, hG j fun i ↦ QuotientAddGroup.mk (ϕ i),
        vector_degreeShift_sphereUnion_cast hU hP hZ hS (a j) ϕ _⟩) (hg j))
    (eq_top_iff.2 ?_) _).trans (iSup₂_le fun j h ↦ le_iSup₂_of_le j ?_ le_rfl)
  · rw [← hspan, Submodule.span_le]
    rintro _ ⟨j, W, X, hX, rfl⟩
    exact Submodule.mem_iSup_of_mem j ⟨_, (hg j W).2 X hX⟩
  · funext i
    exact (Fin.append_left (a j) (fun _ : Fin 1 ↦ l) i).symm.trans
      ((congrFun h _).trans (Fin.append_left k (fun _ : Fin 1 ↦ l) i))

include hP hZ hC hU hA hL hQ hQu hS hN in
/-- The product of two parts lies in the part of the juxtaposed multidegree. -/
theorem pantsProduct_mem_part {μ} (hμ : IsPantsProduct P S T μ) {k : Fin S.numComponents → ℤ}
    {k' : Fin T.numComponents → ℤ} {x y} (hx : x ∈ gradedMultidegreePart P S k)
    (hy : y ∈ gradedMultidegreePart P T k') :
    μ (x ⊗ₜ[ℂ] y) ∈ gradedMultidegreePart P (S.disjointUnion T) (Fin.append k k') := by
  classical
  obtain ⟨ι, -, a, G, hG, hspan⟩ := hN S
  obtain ⟨ι', -, b, G', hG', hspan'⟩ := hN T
  choose g hg using fun j ↦ exists_isStateSpaceMap hP hZ hU hA
    ((G j).disjointSum (gradingSphere r (-∑ i, k i)).identityCylinder)
  choose g' hg' using fun j ↦ exists_isStateSpaceMap hP hZ hU hA
    ((G' j).disjointSum (gradingSphere r (-∑ i, k' i)).identityCylinder)
  obtain ⟨x, hx', rfl⟩ := hx
  obtain ⟨y, hy', rfl⟩ := hy
  let φ := ((TensorProduct.mk ℂ _ _).compr₂ μ).compl₁₂
    (DirectSum.lof ℂ ℤ (fun p ↦ decoratedStateSpace P (S.disjointUnion (gradingSphere r (-p))))
      (∑ i, k i))
    (DirectSum.lof ℂ ℤ (fun p ↦ decoratedStateSpace P (T.disjointUnion (gradingSphere r (-p))))
      (∑ i, k' i))
  refine (show (⨆ (j) (_ : a j = k), LinearMap.range (g j)) ≤
      (gradedMultidegreePart P (S.disjointUnion T) (Fin.append k k')).comap (φ.flip y) from ?_)
    (multidegreePart_le_iSup_range hC hU hA hP hZ hS hG hspan _ hg k hx')
  refine iSup₂_le fun j hj ↦ ?_
  rintro _ ⟨u, rfl⟩
  refine (show (⨆ (i) (_ : b i = k'), LinearMap.range (g' i)) ≤
      (gradedMultidegreePart P (S.disjointUnion T) (Fin.append k k')).comap (φ (g j u)) from ?_)
    (multidegreePart_le_iSup_range hC hU hA hP hZ hS hG' hspan' _ hg' k' hy')
  refine iSup₂_le fun i hi ↦ ?_
  rintro _ ⟨v, rfl⟩
  subst hj hi
  obtain ⟨F, hF⟩ := exists_isGradedStateSpaceMap hP hZ hU hA (G j)
  obtain ⟨F', hF'⟩ := exists_isGradedStateSpaceMap hP hZ hU hA (G' i)
  obtain ⟨H, hH⟩ := exists_isGradedStateSpaceMap hP hZ hU hA ((G j).disjointSum (G' i))
  obtain ⟨ν, hν⟩ := hP.exists_isPantsProduct hC hU hA hZ hQ hQu (sphereUnion r (a j))
    (sphereUnion r (b i))
  obtain ⟨w, hw⟩ := pantsProduct_lof_mem hC hU hA hL hP hZ hQ hQu hν u v
  obtain ⟨h, hh⟩ := exists_isStateSpaceMap hP hZ hU hA
    (((G j).disjointSum (G' i)).disjointSum
      (gradingSphere r (-(∑ l, a j l + ∑ l, b i l))).identityCylinder)
  have key := LinearMap.congr_fun (hP.pantsProduct_natural hC hU hA hL hZ hQ hQu
    (isDisjointUnion_disjointSum (G j) (G' i)) hF hF' hH hν hμ)
      (DirectSum.lof ℂ ℤ _ (∑ l, a j l) u ⊗ₜ[ℂ] DirectSum.lof ℂ ℤ _ (∑ l, b i l) v)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, TensorProduct.map_tmul, ← hw,
    isGradedStateSpaceMap_apply hH hh, isGradedStateSpaceMap_apply hF (hg j),
    isGradedStateSpaceMap_apply hF' (hg' i)] at key
  show μ (_ ⊗ₜ[ℂ] _) ∈ gradedMultidegreePart P (S.disjointUnion T) (Fin.append (a j) (b i))
  rw [← key]
  have hmem : ∀ q : ℤ, ∑ l, (Fin.append (a j) (b i) :
      Fin (S.disjointUnion T).numComponents → ℤ) l = q → ∀ z ∈ multidegreePart P
        ((S.disjointUnion T).disjointUnion (gradingSphere r (-q)))
          (Fin.append (Fin.append (a j) (b i)) fun _ ↦ -q),
      DirectSum.lof ℂ ℤ
          (fun q ↦ decoratedStateSpace P ((S.disjointUnion T).disjointUnion (gradingSphere r (-q))))
          q z ∈ gradedMultidegreePart P (S.disjointUnion T) (Fin.append (a j) (b i)) := by
    rintro q rfl z hz
    exact Submodule.mem_map_of_mem hz
  exact hmem _ ((Fin.sum_univ_add (a := S.numComponents) (b := T.numComponents) _).trans
    (by simp)) _
    (range_le_multidegreePart_disjointSum hC hU hA hP hZ hS (hG j) (hG' i) hh ⟨w, rfl⟩)

include hP hZ hC hU hA hL hX hQ hQu hM hB h0 h1 hS hN in
/-- The product is bijective and carries the tensor parts of two multidegrees onto the part of
their juxtaposition. -/
theorem bijective_and_map_pantsProduct {μ} (hμ : IsPantsProduct P S T μ) :
    Function.Bijective μ ∧ ∀ j : Fin (S.numComponents + T.numComponents) → ℤ,
      (tensorMultidegreePart (gradedMultidegreePart P S) (gradedMultidegreePart P T) j).map μ =
        gradedMultidegreePart P (S.disjointUnion T) j := by
  classical
  have hs := surjective_pantsProduct hC hU hA hL hP hZ hX hQ hQu hM hB h0 h1 hN hμ
  have htop : ∀ S, ⨆ k, gradedMultidegreePart P S k = ⊤ := fun S ↦
    DirectSum.IsInternal.submodule_iSup_eq_top
      (isInternal_gradedMultidegreePart hC hU hA hP hZ hQ hM hB h0 h1 hS hN S)
  have hq : iSupIndep fun j : Fin (S.numComponents + T.numComponents) → ℤ ↦
      gradedMultidegreePart P (S.disjointUnion T) j :=
    iSupIndep_gradedMultidegreePart hU hA hP hZ (S.disjointUnion T)
  have h := iSupIndep.injective_and_map_eq
    (M := gradedStateSpace P S ⊗[ℂ] gradedStateSpace P T)
    (V := gradedStateSpace P (S.disjointUnion T))
    (p := fun j : Fin (S.numComponents + T.numComponents) → ℤ ↦
      tensorMultidegreePart (gradedMultidegreePart P S) (gradedMultidegreePart P T) j)
    (F := μ) hq ?_ ?_ ?_
  · exact ⟨⟨h.1, hs⟩, h.2 hs⟩
  · refine eq_top_iff.2 ((TensorProduct.span_tmul_eq_top ℂ _ _).ge.trans (Submodule.span_le.2 ?_))
    rintro _ ⟨x, y, rfl⟩
    refine (show (⨆ k, gradedMultidegreePart P S k) ≤
        (⨆ j : Fin (S.numComponents + T.numComponents) → ℤ, tensorMultidegreePart
          (gradedMultidegreePart P S) (gradedMultidegreePart P T) j).comap
            ((TensorProduct.mk ℂ _ _).flip y) from iSup_le fun k u hu ↦ ?_)
      ((htop S).ge Submodule.mem_top)
    refine (show (⨆ k, gradedMultidegreePart P T k) ≤
        (⨆ j : Fin (S.numComponents + T.numComponents) → ℤ, tensorMultidegreePart
          (gradedMultidegreePart P S) (gradedMultidegreePart P T) j).comap
            (TensorProduct.mk ℂ _ _ u) from iSup_le fun k' v hv ↦ ?_)
      ((htop T).ge Submodule.mem_top)
    exact Submodule.mem_iSup_of_mem (Fin.append k k')
      ⟨⟨u, by simpa [Fin.append_left] using hu⟩ ⊗ₜ[ℂ]
        ⟨v, by simpa [Fin.append_right] using hv⟩, rfl⟩
  · intro j
    rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    induction t with
    | zero => rw [map_zero, map_zero]; exact zero_mem _
    | tmul u v =>
      have hj : Fin.append (fun i ↦ j (Fin.castAdd T.numComponents i))
          (fun i ↦ j (Fin.natAdd S.numComponents i)) = j := Fin.append_castAdd_natAdd
      exact (congrArg (fun d ↦ μ (TensorProduct.mapIncl _ _ (u ⊗ₜ[ℂ] v)) ∈
          gradedMultidegreePart P (S.disjointUnion T) d) hj).mp
        (pantsProduct_mem_part hC hU hA hL hP hZ hQ hQu hS hN hμ u.2 v.2)
    | add s t hs ht => simpa only [map_add] using add_mem hs ht
  · rintro j _ ⟨t, rfl⟩ ht
    have hle : LinearMap.range (TensorProduct.mapIncl
        (gradedMultidegreePart P S fun i ↦ j (Fin.castAdd T.numComponents i))
        (gradedMultidegreePart P T fun i ↦ j (Fin.natAdd S.numComponents i))) ≤
      LinearMap.range (TensorProduct.map
        (DirectSum.lof ℂ ℤ (fun p ↦ decoratedStateSpace P (S.disjointUnion (gradingSphere r (-p))))
          (∑ i, j (Fin.castAdd T.numComponents i)))
        (DirectSum.lof ℂ ℤ (fun p ↦ decoratedStateSpace P (T.disjointUnion (gradingSphere r (-p))))
          (∑ i, j (Fin.natAdd S.numComponents i)))) := by
      rintro _ ⟨t, rfl⟩
      induction t with
      | zero => rw [map_zero]; exact zero_mem _
      | tmul u v =>
        obtain ⟨u', -, hu⟩ := u.2
        obtain ⟨v', -, hv⟩ := v.2
        exact ⟨u' ⊗ₜ[ℂ] v', congrArg₂ (· ⊗ₜ[ℂ] ·) hu hv⟩
      | add s t hs ht => simpa only [map_add] using add_mem hs ht
    obtain ⟨s, hs⟩ := hle ⟨t, rfl⟩
    rw [← hs] at ht ⊢
    rw [injective_pantsProduct_lof hC hU hA hL hP hZ hX hQ hQu hM hμ _ _
      (ht.trans (map_zero _).symm), map_zero]

include hP hZ hC hU hA hL hX hQ hQu hM hB h0 h1 hS hN in
/-- The product is bijective. -/
theorem bijective_pantsProduct {μ} (hμ : IsPantsProduct P S T μ) : Function.Bijective μ :=
  (bijective_and_map_pantsProduct hC hU hA hL hP hZ hX hQ hQu hM hB h0 h1 hS hN hμ).1

include hP hZ hC hU hA hL hX hQ hQu hM hB h0 h1 hS hN in
/-- The product carries the tensor parts of two multidegrees onto the part of their
juxtaposition. -/
theorem map_pantsProduct_part {μ} (hμ : IsPantsProduct P S T μ)
    (j : Fin (S.numComponents + T.numComponents) → ℤ) :
    (tensorMultidegreePart (gradedMultidegreePart P S) (gradedMultidegreePart P T) j).map μ =
      gradedMultidegreePart P (S.disjointUnion T) j :=
  (bijective_and_map_pantsProduct hC hU hA hL hP hZ hX hQ hQu hM hB h0 h1 hS hN hμ).2 j

end IsStatePairing

end Canon

end
