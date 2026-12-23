/-
Tests for monoidal functors from decorated cobordisms to multigraded vector spaces.
-/
import Canon.CGP.CobordismFunctor.Sanity
import Canon.CGP.Pants.Sanity
import Canon.Published2.NonSemisimple.MultigradedFunctor

/-!
# Tests for multigraded functors

A topological quantum field theory of oriented surfaces is one, with all vectors of multidegree
zero; with all vectors of multidegree `(1, …, 1)` it is none, as the ball does not keep the total
degree.  The coherence isomorphisms carry products of parts onto parts, and the space of the empty
surface has degree zero.
-/

namespace Published2.NonSemisimple.MultigradedFunctorTest

open CategoryTheory MonoidalCategory CGP
open scoped TensorProduct

universe u

variable {r : ℕ} [NeZero r] {K : Type u} [Field K]

/-- A space is the direct sum of a family with one part equal to the space and the others zero. -/
theorem isInternal_single {ι V : Type*} [DecidableEq ι] [AddCommGroup V] [Module K V] (i₀ : ι) :
    DirectSum.IsInternal fun i => if i = i₀ then (⊤ : Submodule K V) else ⊥ := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun i => ?_)
    (top_le_iff.1 (le_iSup_of_le i₀ (if_pos rfl).ge))
  rcases eq_or_ne i i₀ with rfl | h
  · refine disjoint_bot_right.mono_right (iSup₂_le fun j hj => (if_neg hj).le)
  · exact disjoint_bot_left.mono_left (if_neg h).le

/-- **Real examples.**  A topological quantum field theory of oriented surfaces with values of
finite dimension gives a multigraded functor, which forgets the decorations and has all vectors in
the multidegree zero. -/
theorem isMultigradedFunctor_of_monoidal
    (Z : BordismB.ClosedOrientedManifold 2 ⥤ FGModuleCat.{u} K) [Z.Monoidal] :
    IsMultigradedFunctor (r := r) (fun S => Z.obj S.surface) (fun _ k => if k = 0 then ⊤ else ⊥)
      (fun M => Z.map (BordismB.Hom.mk M.toBordismB))
      (fun S T => Functor.Monoidal.μIso Z S.surface T.surface) (Functor.Monoidal.εIso Z) := by
  refine ⟨CobordismFunctorSanity.isMonoidalCobordismFunctor_of_monoidal Z,
    fun _ => isInternal_single 0, fun {S T} M k x hx => ?_, fun S T k k' x hx y hy => ?_⟩
  · by_cases hk : k = 0
    · subst hk
      exact Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem (by simp) (by simp))
    · rw [if_neg hk, Submodule.mem_bot] at hx
      rw [hx, map_zero]
      exact zero_mem _
  · by_cases hk : k = 0
    · by_cases hk' : k' = 0
      · subst hk hk'
        have h0 : Fin.append (0 : Fin S.numComponentsB → ℤ) (0 : Fin T.numComponentsB → ℤ) = 0 :=
          funext fun i => by cases i using Fin.addCases <;> simp
        exact (if_pos h0).symm ▸ Submodule.mem_top
      · rw [if_neg hk', Submodule.mem_bot] at hy
        rw [hy, TensorProduct.tmul_zero, map_zero]
        exact zero_mem _
    · rw [if_neg hk, Submodule.mem_bot] at hx
      rw [hx, TensorProduct.zero_tmul, map_zero]
      exact zero_mem _

/-- **A functor that fails.**  The constant theory with all vectors of the multidegree `(1, …, 1)`
is none: the ball is a decorated cobordism from the empty surface, where the total degree is zero,
to a sphere, where it is one. -/
theorem not_isMultigradedFunctor_one :
    ¬ IsMultigradedFunctor (r := r) (fun _ => 𝟙_ (FGModuleCat.{u} K))
      (fun _ k => if k = 1 then ⊤ else ⊥) (fun _ => 𝟙 _) (fun _ _ => λ_ _) (Iso.refl _) := by
  intro h
  obtain ⟨M, -⟩ := PantsSanity.exists_isUnitBall (r := r)
  have h₁ : (1 : K) ∈ ⨆ (l : Fin 1 → ℤ) (_ : ∑ i, l i = ∑ i : Fin 0, 1),
      if l = 1 then (⊤ : Submodule K K) else ⊥ :=
    h.map_mem M 1 (1 : K) (by simp)
  have h₂ : (⨆ (l : Fin 1 → ℤ) (_ : ∑ i, l i = ∑ i : Fin 0, 1),
      if l = 1 then (⊤ : Submodule K K) else ⊥) = ⊥ :=
    le_bot_iff.1 (iSup₂_le fun l hl => (if_neg (by rintro rfl; simp at hl)).le)
  rw [h₂] at h₁
  exact one_ne_zero h₁

section

variable {obj : DecoratedSurface r → FGModuleCat.{u} K}
  {part : ∀ S : DecoratedSurface r, (Fin S.numComponentsB → ℤ) → Submodule K (obj S)}
  {map : ∀ {S T : DecoratedSurface r}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface r, obj S ⊗ obj T ≅ obj (S.sum T)}
  {ε : 𝟙_ (FGModuleCat.{u} K) ≅ obj (DecoratedSurface.empty r)}

/-- The space of the empty surface has one multidegree, the empty one. -/
theorem part_empty (h : IsMultigradedFunctor obj part map μ ε)
    (k : Fin (DecoratedSurface.empty r).numComponentsB → ℤ) :
    part (DecoratedSurface.empty r) k = ⊤ := by
  have : Subsingleton (Fin (DecoratedSurface.empty r).numComponentsB → ℤ) :=
    inferInstanceAs (Subsingleton (Fin 0 → ℤ))
  refine top_le_iff.1 ((h.isInternal (DecoratedSurface.empty r)).submodule_iSup_eq_top.ge.trans ?_)
  exact iSup_le fun l => (congrArg _ (Subsingleton.elim l k)).le

/-- **The coherence isomorphism of two surfaces is an isomorphism of multigraded spaces**: it
carries the product of the parts of the multidegrees `k` and `k'` onto the part of `(k, k')`. -/
theorem map_part (h : IsMultigradedFunctor obj part map μ ε) (S T : DecoratedSurface r)
    (k : Fin S.numComponentsB → ℤ) (k' : Fin T.numComponentsB → ℤ) :
    (Submodule.map₂ (TensorProduct.mk K (obj S) (obj T)) (part S k) (part T k')).map
      (FGModuleCat.isoToLinearEquiv (μ S T)).toLinearMap = part (S.sum T) (Fin.append k k') := by
  let f (p : (Fin S.numComponentsB → ℤ) × (Fin T.numComponentsB → ℤ)) :=
    (Submodule.map₂ (TensorProduct.mk K (obj S) (obj T)) (part S p.1) (part T p.2)).map
      (FGModuleCat.isoToLinearEquiv (μ S T)).toLinearMap
  let g (p : (Fin S.numComponentsB → ℤ) × (Fin T.numComponentsB → ℤ)) :=
    part (S.sum T) (Fin.append p.1 p.2)
  have hg : iSupIndep g := (h.isInternal (S.sum T)).submodule_iSupIndep.comp
    (Fin.appendEquiv S.numComponentsB T.numComponentsB).injective
  have hf : iSup f = ⊤ := by
    have h₁ := (h.isInternal S).submodule_iSup_eq_top
    have h₂ := (h.isInternal T).submodule_iSup_eq_top
    simp only [f]
    rw [← Submodule.map_iSup, iSup_prod]
    simp only [← Submodule.map₂_iSup_right, ← Submodule.map₂_iSup_left, h₁, h₂]
    rw [TensorProduct.map₂_mk_top_top_eq_top, Submodule.map_top, LinearMap.range_eq_top]
    exact (FGModuleCat.isoToLinearEquiv (μ S T)).surjective
  refine congrFun ((hg.le_iff_eq_of_iSup_eq_top hf).1 fun p => ?_) (k, k')
  exact Submodule.map_le_iff_le_comap.2
    (Submodule.map₂_le.2 fun x hx y hy => h.μ_mem S T p.1 p.2 x hx y hy)

end

end Published2.NonSemisimple.MultigradedFunctorTest
