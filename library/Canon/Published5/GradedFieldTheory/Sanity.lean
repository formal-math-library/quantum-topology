/-
Tests for the graded field theories.
-/
import Canon.Bordism.TQFT.Sanity
import Canon.CGP.CobordismFunctor.Sanity
import Canon.CGP.GradedMonoidality
import Canon.Lemmas.Published5.DegreeZeroFunctor
import Canon.Lemmas.Published5.UnitTheory
import Canon.Published5.GradedFieldTheory
import Canon.Published5.SignedBraiding.Sanity

/-!
# Tests for the graded field theories

* Real examples: every topological quantum field theory on oriented bordisms between surfaces, with
  everything in degree `0` (`isGradedFieldTheory_inZero`).
* The constant functor at the unit, when everything over a surface `S` has the multidegree `c S`, is
  a graded field theory if and only if the multidegrees `c` add up for disjoint unions
  (`isGradedFieldTheory_unit_iff`).  So it is one when everything has the multidegree `0`
  (`isGradedFieldTheory_unit`), and not for another choice of multidegrees with the sum `0`
  (`not_isGradedFieldTheory_shift`).
* The constant functor is not a graded field theory when every vector has every multidegree
  (`not_isGradedFieldTheory_top`).
* The products of a graded field theory are isomorphisms of multigraded vector spaces
  (`span_product_eq_part`).
* The exchange of two surfaces exchanges the factors of a product of homogeneous vectors with the
  sign of the level (`map_exchange_product`).  The examples above live in degree `0`, where there is
  no sign; this test fixes the sign for all degrees.  For odd levels the exchange is the one of
  Mathlib's braided category of graded vector spaces (`μ_comp_map_exchange_of_odd`).
* When the graded state spaces with the pants products form a graded field theory, they are monoidal
  through these products (`isMonoidalThroughPants`).
-/

namespace Published5.GradedFieldTheory

noncomputable section

open BordismB CGP CategoryTheory GradedObject.Monoidal MonoidalCategory

open scoped TensorProduct

universe u

variable {r : ℕ} [NeZero r] {K : Type u} [Field K]

section Examples

open UnitTheory

/-- A braided monoidal functor with values concentrated in degree `0` is a graded field theory, when
everything over a surface `S` has the multidegree `c S`, for multidegrees `c` with the sum `0` that
add up for disjoint unions. -/
theorem isGradedFieldTheory_of_subsingleton
    {obj : DecoratedSurface r → GradedObject ℤ (ModuleCat.{u} K)}
    {map : ∀ {S T : DecoratedSurface r}, DecoratedCobordism S T → (obj S ⟶ obj T)}
    {μ : ∀ S T : DecoratedSurface r, obj S ⊗ obj T ≅ obj (S.sum T)}
    {ε : 𝟙_ (GradedObject ℤ (ModuleCat.{u} K)) ≅ obj (DecoratedSurface.empty r)}
    (h : IsMonoidalCobordismFunctor obj map μ ε) (h₀ : ∀ S, ∀ i ≠ 0, Subsingleton (obj S i))
    (hf : ∀ S, Module.Finite K (obj S 0))
    (hb : ∀ (S T : DecoratedSurface r) (B : DecoratedCobordism (S.sum T) (T.sum S)),
      B.IsMappingCylinder (ClosedOrientedManifold.sumComm S.surface T.surface) →
        (μ S T).hom ≫ map B = (β_ (obj S) (obj T)).hom ≫ (μ T S).hom)
    (c : ∀ S : DecoratedSurface r, Fin S.numComponentsB → ℤ) (hc : ∀ S, ∑ i, c S i = 0)
    (hadd : ∀ S T, c (S.sum T) = Fin.append (c S) (c T)) :
    IsGradedFieldTheory obj (fun S k _ _ => if k = c S then ⊤ else ⊥) map μ ε := by
  refine ⟨h, fun S m => isInternal_of_subsingleton (h₀ S) (c S) (hc S) m, ?_, fun S T B hB => ?_,
    fun S => isFiniteDimensional_of_subsingleton (h₀ S) (hf S)⟩
  · intro S T k l m n j hk hl hmn hj x hx y hy
    by_cases hkl : k = c S ∧ l = c T
    · rw [if_pos (by rw [hadd, hkl.1, hkl.2])]
      trivial
    · rcases not_and_or.1 hkl with hk' | hl'
      · rw [if_neg hk', Submodule.mem_bot] at hx
        rw [hx, TensorProduct.zero_tmul, map_zero, map_zero]
        exact zero_mem _
      · rw [if_neg hl', Submodule.mem_bot] at hy
        rw [hy, TensorProduct.tmul_zero, map_zero, map_zero]
        exact zero_mem _
  · rw [signedBraiding_of_subsingleton r (h₀ S), hb S T B hB]

/-- The multidegree `0` adds up for disjoint unions. -/
theorem append_zero_zero (m n : ℕ) : Fin.append (0 : Fin m → ℤ) (0 : Fin n → ℤ) = 0 := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · exact Fin.append_left (0 : Fin m → ℤ) 0 i
  · exact Fin.append_right 0 (0 : Fin n → ℤ) i

/-- Real examples: every topological quantum field theory on oriented bordisms between surfaces is a
graded field theory, with everything in degree `0`. -/
theorem isGradedFieldTheory_inZero (Z : TQFT 2 (ModuleCat.{u} K)) :
    IsGradedFieldTheory (r := r) (fun S => (inZero K).obj (Z.obj S.surface))
      (fun _ k _ _ => if k = 0 then ⊤ else ⊥)
      (fun M => (inZero K).map (Z.map (Hom.mk M.toBordismB)))
      (fun S T => Functor.Monoidal.μIso (Z.toFunctor ⋙ inZero K) S.surface T.surface)
      (Functor.Monoidal.εIso (Z.toFunctor ⋙ inZero K)) := by
  refine isGradedFieldTheory_of_subsingleton
    (CobordismFunctorSanity.isMonoidalCobordismFunctor_of_monoidal (Z.toFunctor ⋙ inZero K))
    (fun S => subsingleton_inZero _) (fun S => ?_) (fun S T B hB => ?_) (fun _ => 0)
    (fun _ => Finset.sum_const_zero) fun S T => (append_zero_zero _ _).symm
  · have := TQFTSanity.finite_obj Z S.surface
    exact Module.Finite.equiv
      (GradedObject.singleObjApplyIso (0 : ℤ) (Z.obj S.surface)).toLinearEquiv.symm
  · have h := Functor.LaxBraided.braided (F := Z.toFunctor ⋙ inZero K) S.surface T.surface
    have h₁ : Hom.mk B.toBordismB = (β_ S.surface T.surface).hom :=
      hB.mk_toBordism_eq (ClosedOrientedManifold.preserves_sumComm S.surface T.surface)
    exact (congrArg (fun f => Functor.LaxMonoidal.μ (Z.toFunctor ⋙ inZero K) S.surface T.surface ≫
      (Z.toFunctor ⋙ inZero K).map f) h₁).trans h

/-- The constant functor at the unit, when everything over a surface `S` has the multidegree `c S`,
is a graded field theory if and only if the multidegrees `c` add up for disjoint unions. -/
theorem isGradedFieldTheory_unit_iff (c : ∀ S : DecoratedSurface r, Fin S.numComponentsB → ℤ)
    (hc : ∀ S, ∑ i, c S i = 0) :
    IsGradedFieldTheory (fun _ => unit K) (fun S k _ _ => if k = c S then ⊤ else ⊥)
        (fun _ => 𝟙 (unit K)) (fun _ _ => λ_ (unit K)) (Iso.refl (unit K)) ↔
      ∀ S T, c (S.sum T) = Fin.append (c S) (c T) := by
  constructor
  · intro h S T
    have h₁ := h.μ_mem_part S T (c S) (c T) 0 0 0 (hc S) (hc T) (add_zero 0)
      (by rw [Fin.sum_univ_add]; simp [hc]) (one K) (by rw [if_pos rfl]; trivial) (one K)
      (by rw [if_pos rfl]; trivial)
    by_contra hne
    rw [if_neg (Ne.symm hne)] at h₁
    exact one_ne_zero K ((leftUnitor_one K).symm.trans h₁)
  · exact isGradedFieldTheory_of_subsingleton
      (isMonoidalCobordismFunctor r (GradedObject ℤ (ModuleCat.{u} K)))
      (fun _ => subsingleton_tensorUnit) (fun _ => finite_zero K)
      (fun _ _ _ _ => by rw [Category.comp_id, braiding_leftUnitor, unitors_equal]) c hc

variable (r K) in
/-- The constant functor at the unit, when everything has the multidegree `0`, is a graded field
theory. -/
theorem isGradedFieldTheory_unit :
    IsGradedFieldTheory (r := r) (fun _ => unit K) (fun _ k _ _ => if k = 0 then ⊤ else ⊥)
      (fun _ => 𝟙 (unit K)) (fun _ _ => λ_ (unit K)) (Iso.refl (unit K)) :=
  (isGradedFieldTheory_unit_iff (fun _ => 0) fun _ => Finset.sum_const_zero).2 fun _ _ =>
    (append_zero_zero _ _).symm

variable (r K) in
/-- The constant functor at the unit is not a graded field theory when everything over a surface
with `n` connected components has the multidegree `(n - 1, -1, …, -1)`: this is `0` for a sphere,
and not for two spheres. -/
theorem not_isGradedFieldTheory_shift :
    ¬ IsGradedFieldTheory (r := r) (fun _ => unit K)
      (fun S k _ _ => if k = spread S.numComponentsB then ⊤ else ⊥)
      (fun _ => 𝟙 (unit K)) (fun _ _ => λ_ (unit K)) (Iso.refl (unit K)) := by
  rw [isGradedFieldTheory_unit_iff (fun S => spread S.numComponentsB) fun S => sum_spread _]
  intro h
  have h₁ : (1 : ℤ) = 0 := congrFun (h (sphere r 0) (sphere r 0)) (Fin.castAdd 1 (0 : Fin 1))
  exact absurd h₁ _root_.one_ne_zero

variable (r K) in
/-- The constant functor at the unit is not a graded field theory when every vector has every
multidegree. -/
theorem not_isGradedFieldTheory_top :
    ¬ IsGradedFieldTheory (r := r) (fun _ => unit K) (fun _ _ _ _ => ⊤)
      (fun _ => 𝟙 (unit K)) (fun _ _ => λ_ (unit K)) (Iso.refl (unit K)) := by
  intro h
  have h₁ := (h.isInternal ((sphere r 0).sum (sphere r 0)) 0).submodule_iSupIndep.pairwiseDisjoint
    (i := ⟨fun _ => 0, Finset.sum_const_zero⟩) (j := ⟨spread 2, sum_spread 2⟩) fun h =>
      _root_.one_ne_zero (congrFun (congrArg Subtype.val h) (0 : Fin 2)).symm
  exact one_ne_zero K (Submodule.disjoint_def.1 h₁ _ trivial trivial)

end Examples

/-- A family of subspaces of the members of an independent family consists of these members when it
spans everything. -/
theorem eq_of_le_of_iSup_eq_top {ι M : Type*} [AddCommGroup M] [Module K M]
    {A B : ι → Submodule K M} (hA : iSupIndep A) (hle : ∀ i, B i ≤ A i) (hB : ⨆ i, B i = ⊤)
    (i : ι) : B i = A i := by
  refine le_antisymm (hle i) ?_
  have h₁ : A i ≤ B i ⊔ ⨆ (j) (_ : j ≠ i), A j := by
    refine le_top.trans (hB.ge.trans (iSup_le fun j => ?_))
    by_cases hj : j = i
    · exact hj ▸ le_sup_left
    · exact le_sup_of_le_right ((hle j).trans (le_iSup₂_of_le j hj le_rfl))
  rw [← inf_eq_right.2 h₁, sup_inf_assoc_of_le _ (hle i), inf_comm, (hA i).eq_bot, sup_bot_eq]

section Properties

variable {obj : DecoratedSurface r → GradedObject ℤ (ModuleCat.{u} K)}
  {part : ∀ (S : DecoratedSurface r) (k : Fin S.numComponentsB → ℤ) (m : ℤ), ∑ i, k i = m →
    Submodule K (obj S m)}
  {map : ∀ {S T : DecoratedSurface r}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface r, obj S ⊗ obj T ≅ obj (S.sum T)}
  {ε : 𝟙_ (GradedObject ℤ (ModuleCat.{u} K)) ≅ obj (DecoratedSurface.empty r)}
  (h : IsGradedFieldTheory obj part map μ ε) (S T : DecoratedSurface r)

include h

/-- The exchange of two surfaces exchanges the factors of the product of two homogeneous vectors,
with the sign `(-1) ^ ((r - 1) * m * n)` for vectors of the degrees `m` and `n`. -/
theorem map_exchange_product (B : DecoratedCobordism (S.sum T) (T.sum S))
    (hB : B.IsMappingCylinder (ClosedOrientedManifold.sumComm S.surface T.surface)) (m n j : ℤ)
    (hmn : m + n = j) (x : obj S m) (y : obj T n) :
    (map B j).hom (((μ S T).hom j).hom ((ιTensorObj (obj S) (obj T) m n j hmn).hom (x ⊗ₜ[K] y))) =
      ((r - 1 : ℤ) * m * n).negOnePow • ((μ T S).hom j).hom
        ((ιTensorObj (obj T) (obj S) n m j (by rw [add_comm, hmn])).hom (y ⊗ₜ[K] x)) := by
  have h₁ := congrArg (fun f => (f j).hom ((ιTensorObj (obj S) (obj T) m n j hmn).hom (x ⊗ₜ[K] y)))
    (h.μ_comp_map_exchange S T B hB)
  refine h₁.trans ((congrArg ((μ T S).hom j).hom
    (SignedBraiding.signedBraiding_tmul r (obj S) (obj T) m n j hmn x y)).trans ?_)
  obtain hs | hs := Int.units_eq_one_or ((r - 1 : ℤ) * m * n).negOnePow
  · rw [hs, one_smul, one_smul]
  · rw [hs, Units.neg_smul, Units.neg_smul, one_smul, one_smul, map_neg]

/-- For odd levels a graded field theory is a braided functor, for Mathlib's braiding of graded
vector spaces. -/
theorem μ_comp_map_exchange_of_odd (hr : Odd r) (B : DecoratedCobordism (S.sum T) (T.sum S))
    (hB : B.IsMappingCylinder (ClosedOrientedManifold.sumComm S.surface T.surface)) :
    (μ S T).hom ≫ map B = (β_ (obj S) (obj T)).hom ≫ (μ T S).hom := by
  rw [h.μ_comp_map_exchange S T B hB, SignedBraiding.signedBraiding_eq_braiding r _ _ hr]

/-- The products of the vectors of the multidegrees `k` and `l` span the vectors of the multidegree
`(k, l)`, so the products are isomorphisms of multigraded vector spaces. -/
theorem span_product_eq_part (k : Fin S.numComponentsB → ℤ) (l : Fin T.numComponentsB → ℤ)
    (m n j : ℤ) (hk : ∑ i, k i = m) (hl : ∑ i, l i = n) (hmn : m + n = j)
    (hj : ∑ i, Fin.append k l i = j) :
    Submodule.span K {z | ∃ x ∈ part S k m hk, ∃ y ∈ part T l n hl, ((μ S T).hom j).hom
      ((ιTensorObj (obj S) (obj T) m n j hmn).hom (x ⊗ₜ[K] y)) = z} =
        part (S.sum T) (Fin.append k l) j hj := by
  let ι := {q : Fin (S.sum T).numComponentsB → ℤ // ∑ i, q i = j}
  let q₁ : ι → Fin S.numComponentsB → ℤ := fun q i => q.1 (Fin.castAdd T.numComponentsB i)
  let q₂ : ι → Fin T.numComponentsB → ℤ := fun q i => q.1 (Fin.natAdd S.numComponentsB i)
  have hq : ∀ q : ι, Fin.append (q₁ q) (q₂ q) = q.1 := fun q => Fin.append_castAdd_natAdd
  let B : ι → Submodule K (obj (S.sum T) j) := fun q =>
    Submodule.span K {z | ∃ (m n : ℤ) (hm : ∑ i, q₁ q i = m) (hn : ∑ i, q₂ q i = n)
      (hmn : m + n = j), ∃ x ∈ part S (q₁ q) m hm, ∃ y ∈ part T (q₂ q) n hn,
        ((μ S T).hom j).hom ((ιTensorObj (obj S) (obj T) m n j hmn).hom (x ⊗ₜ[K] y)) = z}
  have hB : ∀ q, B q ≤ part (S.sum T) q.1 j q.2 := fun q => Submodule.span_le.2 (by
    rintro z ⟨m, n, hm, hn, hmn, x, hx, y, hy, rfl⟩
    have h₁ := h.μ_mem_part S T (q₁ q) (q₂ q) m n j hm hn hmn
      ((congrArg (fun k => ∑ i, k i) (hq q)).trans q.2) x hx y hy
    simp only [hq] at h₁
    exact h₁)
  have htop : ⨆ q, B q = ⊤ := by
    have h₁ : (μ S T).hom j ≫ ModuleCat.ofHom (⨆ q, B q).mkQ = 0 := by
      refine tensorObj_ext (X₁ := obj S) (X₂ := obj T) _ _ fun m n hmn => ?_
      refine ModuleCat.hom_ext (TensorProduct.ext' fun x y => ?_)
      have hx : x ∈ ⨆ k : {k : Fin S.numComponentsB → ℤ // ∑ i, k i = m}, part S k.1 m k.2 :=
        (h.isInternal S m).submodule_iSup_eq_top.ge trivial
      have hy : y ∈ ⨆ k : {k : Fin T.numComponentsB → ℤ // ∑ i, k i = n}, part T k.1 n k.2 :=
        (h.isInternal T n).submodule_iSup_eq_top.ge trivial
      let f : obj S m →ₗ[K] obj T n →ₗ[K] obj (S.sum T) j :=
        TensorProduct.curry ((ιTensorObj (obj S) (obj T) m n j hmn ≫ (μ S T).hom j).hom)
      have hf : f x y ∈ ⨆ q, B q := by
        refine Submodule.iSup_induction _ (motive := fun x => f x y ∈ ⨆ q, B q) hx
          (fun k x hx => ?_) (by rw [map_zero]; exact zero_mem _) fun x x' hx hx' => by
            rw [map_add]; exact add_mem hx hx'
        refine Submodule.iSup_induction _ (motive := fun y => f x y ∈ ⨆ q, B q) hy
          (fun l y hy => ?_) (by rw [map_zero]; exact zero_mem _) fun y y' hy hy' => by
            rw [map_add]; exact add_mem hy hy'
        have hj : ∑ i, Fin.append k.1 l.1 i = j := by
          rw [Fin.sum_univ_add]
          simpa [k.2, l.2] using hmn
        have hk : q₁ ⟨Fin.append k.1 l.1, hj⟩ = k.1 := funext fun i => Fin.append_left k.1 l.1 i
        have hl : q₂ ⟨Fin.append k.1 l.1, hj⟩ = l.1 := funext fun i => Fin.append_right k.1 l.1 i
        refine le_iSup B ⟨Fin.append k.1 l.1, hj⟩ (Submodule.subset_span ⟨m, n, ?_, ?_, hmn, x, ?_,
          y, ?_, rfl⟩)
        · rw [hk]; exact k.2
        · rw [hl]; exact l.2
        · simp only [hk]; exact hx
        · simp only [hl]; exact hy
      exact (Submodule.Quotient.mk_eq_zero _).2 hf
    refine eq_top_iff.2 fun z _ => ?_
    have h₂ := congrArg (fun f => f.hom (((μ S T).inv j).hom z)) h₁
    have h₃ : ((μ S T).hom j).hom (((μ S T).inv j).hom z) = z :=
      congrArg (fun f : obj (S.sum T) ⟶ obj (S.sum T) => (f j).hom z) (μ S T).inv_hom_id
    exact (Submodule.Quotient.mk_eq_zero _).1 ((congrArg (⨆ q, B q).mkQ h₃).symm.trans h₂)
  have h₁ := eq_of_le_of_iSup_eq_top (h.isInternal (S.sum T) j).submodule_iSupIndep hB htop
    ⟨Fin.append k l, hj⟩
  have hk' : q₁ ⟨Fin.append k l, hj⟩ = k := funext fun i => Fin.append_left k l i
  have hl' : q₂ ⟨Fin.append k l, hj⟩ = l := funext fun i => Fin.append_right k l i
  refine Eq.trans (congrArg (Submodule.span K) (Set.ext fun z => ⟨?_, ?_⟩)) h₁
  · rintro ⟨x, hx, y, hy, rfl⟩
    refine ⟨m, n, by rw [hk', hk], by rw [hl', hl], hmn, x, ?_, y, ?_, rfl⟩
    · simp only [hk']; exact hx
    · simp only [hl']; exact hy
  · rintro ⟨m', n', hm, hn, hmn', x, hx, y, hy, rfl⟩
    simp only [hk'] at hm hx
    simp only [hl'] at hn hy
    obtain rfl : m = m' := hk.symm.trans hm
    obtain rfl : n = n' := hl.symm.trans hn
    exact ⟨x, hx, y, hy, rfl⟩

end Properties

/-- When the graded state spaces of the decorated surfaces, with their maps and the pants products,
form a graded field theory, they are monoidal through the pants products. -/
theorem isMonoidalThroughPants
    {part : ∀ (S : DecoratedSurface r) (k : Fin S.numComponentsB → ℤ) (m : ℤ), ∑ i, k i = m →
      Submodule (ULift.{1} ℂ) (GradedStateSpace S m)}
    {map : ∀ {S T : DecoratedSurface r}, DecoratedCobordism S T →
      (GradedStateSpace S ⟶ GradedStateSpace T)}
    {P : ∀ S T : DecoratedSurface r,
      GradedStateSpace S ⊗ GradedStateSpace T ≅ GradedStateSpace (S.sum T)}
    {u₀ : 𝟙_ (GradedObject ℤ (ModuleCat.{1} (ULift.{1} ℂ))) ≅
      GradedStateSpace (DecoratedSurface.empty r)}
    (h : IsGradedFieldTheory GradedStateSpace part map P u₀)
    (hpart : ∀ (S : DecoratedSurface r) (k : Fin S.numComponentsB → ℤ) (m : ℤ) (hk : ∑ i, k i = m)
      (x : StateSpace r (S.sum (sphere r (-m)))),
      x ∈ part S k m hk ↔ x ∈ gradedMultidegreePart S k m hk)
    (hmap : ∀ {S T : DecoratedSurface r} (M : DecoratedCobordism S T), IsGradedStateMap M (map M))
    (hP : ∀ S T : DecoratedSurface r, IsTensorMap S T (P S T).hom) :
    IsMonoidalThroughPants map fun S T => (P S T).hom := by
  refine ⟨hmap, hP, fun S T j => ?_, fun S T k l m n j hmn hk hl x hx y hy => ?_, h.μ_natural⟩
  · exact ((GradedObject.eval j).mapIso (P S T)).toLinearEquiv.bijective
  · obtain ⟨_, hx⟩ := hx
    obtain ⟨_, hy⟩ := hy
    have hj : ∑ i, Fin.append k l i = j := by
      rw [Fin.sum_univ_add]
      simpa [hk, hl] using hmn
    exact ⟨hj, (hpart _ _ _ _ _).1 (h.μ_mem_part S T k l m n j hk hl hmn hj x
      ((hpart _ _ _ _ _).2 hx) y ((hpart _ _ _ _ _).2 hy))⟩

end

end Published5.GradedFieldTheory
