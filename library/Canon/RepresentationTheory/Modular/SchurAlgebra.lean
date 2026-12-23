import Canon.GroupTheory.GroupAction.MultiplyTransitive
import Canon.CategoryTheory.Monoidal.Basic
import Canon.Algebra.Homology.DerivedCategory.Complex
import Canon.RepresentationTheory.HarishChandraBimodule.Cell
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Abelian.Transfer
import Mathlib.Data.Int.Interval
import Mathlib.CategoryTheory.GradedObject
import Mathlib.CategoryTheory.IsomorphismClasses
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Localization.Construction
import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.RingTheory.HahnSeries.Addition
import Mathlib.RingTheory.HahnSeries.Basic
import Mathlib.RingTheory.SimpleModule.Basic

universe u v w

open CategoryTheory Limits ZeroObject

namespace SchurAlgebra

/-- `ρ = (N-1, …, 1, 0) ∈ ℤᴺ`.
See more: Williamson, Schubert calculus and torsion explosion, §8, p. 17, prose.
Catalogue: rt-def-steinberg-weight-st-symmetric-group-action. -/
def rho (N : ℕ) : Fin N → ℤ := fun i => (N : ℤ) - 1 - ((i : ℕ) : ℤ)

/-- The Steinberg weight `st = (p-1)ρ`.
See more: Williamson, Schubert calculus and torsion explosion, §8, p. 17, prose.
Catalogue: rt-def-steinberg-weight-st-symmetric-group-action. -/
def steinbergWeight (p N : ℕ) : Fin N → ℤ := ((p : ℤ) - 1) • rho N

/-- `Sₙ` permutes coordinates of `ℤᴺ`: `(x w)ᵢ = w_{x⁻¹ i}` (Mathlib's `arrowAction`).
See more: Williamson, Schubert calculus and torsion explosion, §8, p. 17, prose.
Catalogue: rt-def-steinberg-weight-st-symmetric-group-action. -/
def permuteWeight {N : ℕ} (x : Equiv.Perm (Fin N)) (w : Fin N → ℤ) : Fin N → ℤ :=
  fun i => w (x⁻¹ i)

/-- Dominance `v ⊴ w`: equal sums, and for each `j` the sum of the first `j` entries of `v` is at
most that of `w`.
See more: Williamson, Schubert calculus and torsion explosion, Remark 8.1, p. 17.
Catalogue: rt-con-quotient-functor-between-schur-algebra-module-categories. -/
def Dominates {N : ℕ} (w v : Fin N → ℤ) : Prop :=
  (∀ j : ℕ, ∑ a : Fin N, (if (a : ℕ) < j then v a else 0) ≤
    ∑ a : Fin N, (if (a : ℕ) < j then w a else 0)) ∧ ∑ a, v a = ∑ a, w a

/-- `Λ⁺(N, r)`: non-increasing non-negative `w ∈ ℤᴺ` with `Σ wᵢ = r`.
See more: Williamson, Schubert calculus and torsion explosion, Remark 8.1, p. 17.
Catalogue: rt-con-quotient-functor-between-schur-algebra-module-categories. -/
def dominantWeights (N r : ℕ) : Set (Fin N → ℤ) :=
  {w | Antitone w ∧ (∀ i, 0 ≤ w i) ∧ ∑ i, w i = r}

/-- `Λ⁺(N,r) ↪ Λ⁺(N',r)`, `N ≤ N'`: append `N' - N` zeroes.
See more: Williamson, Schubert calculus and torsion explosion, Remark 8.1, p. 17.
Catalogue: rt-con-quotient-functor-between-schur-algebra-module-categories. -/
def padWeight {N N' : ℕ} (w : Fin N → ℤ) : Fin N' → ℤ :=
  fun j => if h : (j : ℕ) < N then w ⟨j, h⟩ else 0

variable (k : Type u) [CommRing k] (N r : ℕ)

/-- Place permutation `σ` on `k^{I(N,r)} ≅ (kᴺ)^{⊗r}`: `(σ f)(i) = f(i ∘ σ)`.
See more: Williamson, Schubert calculus and torsion explosion, Remark 8.1, p. 17.
Catalogue: rt-con-quotient-functor-between-schur-algebra-module-categories. -/
def permOp (σ : Equiv.Perm (Fin r)) : Module.End k ((Fin r → Fin N) → k) :=
  LinearMap.funLeft k k (fun i => i ∘ σ)

end SchurAlgebra

/-- The Schur algebra `S_k(N,r) = End_{k Sᵣ}((kᴺ)^{⊗r})`: the centraliser of the place
permutations.
See more: Williamson, Schubert calculus and torsion explosion, Remark 8.1, p. 17.
Catalogue: rt-con-quotient-functor-between-schur-algebra-module-categories. -/
abbrev SchurAlgebra (k : Type u) [CommRing k] (N r : ℕ) : Type u :=
  Subalgebra.centralizer k (Set.range (SchurAlgebra.permOp k N r))

namespace SchurAlgebra

variable (k : Type u) [CommRing k] {N r : ℕ}

/-- The content (weight) of `i ∈ I(N,r)`: `a ↦ #{t | i t = a}`.
See more: Williamson, Schubert calculus and torsion explosion, §8, p. 17, prose.
Catalogue: rt-con-serre-subquotient-o-n-rep-s-k. -/
def content (i : Fin r → Fin N) : Fin N → ℤ := fun a => ∑ t, if i t = a then 1 else 0

variable (N r) in
/-- The weight idempotent `ξ_w ∈ S(N,r)`: projection onto the `e_i` with content `w`.
See more: Williamson, Schubert calculus and torsion explosion, §8, p. 17, prose.
Catalogue: rt-con-serre-subquotient-o-n-rep-s-k. -/
def weightIdempotent (w : Fin N → ℤ) : SchurAlgebra k N r :=
  ⟨{ toFun := fun f i => if content i = w then f i else 0
     map_add' := fun f g => by
       funext i; simp only [Pi.add_apply]; split_ifs <;> simp only [add_zero]
     map_smul' := fun c f => by
       funext i; simp only [Pi.smul_apply, RingHom.id_apply]
       split_ifs <;> simp only [smul_eq_mul, mul_zero] }, by
    rw [Subalgebra.mem_centralizer_iff]
    rintro _ ⟨σ, rfl⟩
    have hc : ∀ i : Fin r → Fin N, content (i ∘ σ) = content i := fun i =>
      funext fun a => by unfold content; exact Fintype.sum_equiv σ _ _ fun _ => rfl
    refine LinearMap.ext fun f => funext fun i => ?_
    simp only [permOp, Module.End.mul_apply, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.funLeft_apply, hc]⟩

variable (r) {N' : ℕ} (h : N ≤ N')

/-- Restriction `k^{I(N',r)} → k^{I(N,r)}` along `I(N,r) ⊆ I(N',r)`.
See more: Williamson, Schubert calculus and torsion explosion, Remark 8.1, p. 17.
Catalogue: rt-con-quotient-functor-between-schur-algebra-module-categories. -/
def restrictIdx : ((Fin r → Fin N') → k) →ₗ[k] ((Fin r → Fin N) → k) :=
  LinearMap.funLeft k k (fun i => Fin.castLE h ∘ i)

/-- Extension by zero `k^{I(N,r)} → k^{I(N',r)}`.
See more: Williamson, Schubert calculus and torsion explosion, Remark 8.1, p. 17.
Catalogue: rt-con-quotient-functor-between-schur-algebra-module-categories. -/
def extendZero : ((Fin r → Fin N) → k) →ₗ[k] ((Fin r → Fin N') → k) where
  toFun g j := if hj : ∀ t, (j t : ℕ) < N then g (fun t => ⟨j t, hj t⟩) else 0
  map_add' f g := by
    funext j; simp only [Pi.add_apply]; split_ifs <;> simp only [add_zero]
  map_smul' c f := by
    funext j; simp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp only [smul_eq_mul, mul_zero]

/-- `S(N,r) ≅ ξS(N',r)ξ ⊆ S(N',r)`, `s ↦ ext ∘ s ∘ res` (non-unital; `1 ↦ ξ`).
See more: Williamson, Schubert calculus and torsion explosion, Remark 8.1, p. 17.
Catalogue: rt-con-quotient-functor-between-schur-algebra-module-categories. -/
def cornerEmbedding : SchurAlgebra k N r →ₙₐ[k] SchurAlgebra k N' r where
  toFun s := ⟨extendZero k r (N' := N') ∘ₗ (s : Module.End k _) ∘ₗ restrictIdx k r h, by
    rw [Subalgebra.mem_centralizer_iff]
    rintro _ ⟨σ, rfl⟩
    have hs := LinearMap.congr_fun ((Subalgebra.mem_centralizer_iff k).1 s.2 _ ⟨σ, rfl⟩)
    refine LinearMap.ext fun f => funext fun j => ?_
    show extendZero k r (N' := N') ((s : Module.End k _) (restrictIdx k r h f)) (j ∘ σ) =
      extendZero k r (N' := N') ((s : Module.End k _) (permOp k N r σ (restrictIdx k r h f))) j
    rw [show (s : Module.End k _) (permOp k N r σ (restrictIdx k r h f)) =
      permOp k N r σ ((s : Module.End k _) (restrictIdx k r h f)) from (hs _).symm]
    generalize (s : Module.End k _) (restrictIdx k r h f) = g
    have hq : (∀ t, (j (σ t) : ℕ) < N) ↔ ∀ t, (j t : ℕ) < N :=
      σ.forall_congr_right (q := fun t => (j t : ℕ) < N)
    simp only [extendZero, LinearMap.coe_mk, AddHom.coe_mk, permOp, LinearMap.funLeft_apply,
      Function.comp_apply]
    by_cases hj : ∀ t, (j t : ℕ) < N
    · rw [dif_pos hj, dif_pos (hq.2 hj)]; rfl
    · rw [dif_neg hj, dif_neg (mt hq.1 hj)]⟩
  map_smul' c s := Subtype.ext <| LinearMap.ext fun f => by
    simp only [SetLike.val_smul, LinearMap.coe_comp, LinearMap.coe_smul, Function.comp_apply,
      Pi.smul_apply, map_smul, MonoidHom.id_apply, SetLike.mk_smul_mk, LinearMap.smul_apply]
  map_zero' := Subtype.ext <| LinearMap.ext fun f => by
    simp only [ZeroMemClass.coe_zero, LinearMap.zero_comp, LinearMap.comp_zero,
      LinearMap.zero_apply]
  map_add' s t := Subtype.ext <| LinearMap.ext fun f => by
    simp only [AddMemClass.coe_add, LinearMap.coe_comp, Function.comp_apply, LinearMap.add_apply,
      map_add, AddMemClass.mk_add_mk]
  map_mul' s t := by
    have hre : ∀ g, restrictIdx k r h (extendZero k r (N' := N') g) = g :=
      fun g => funext fun i => by
        simp only [restrictIdx, extendZero, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.funLeft_apply, Function.comp_apply, Fin.val_castLE, Fin.is_lt, implies_true,
          ↓reduceDIte, Fin.eta]
    exact Subtype.ext <| LinearMap.ext fun f => by
      simp only [MulMemClass.coe_mul, LinearMap.coe_comp, Function.comp_apply,
        Module.End.mul_apply, MulMemClass.mk_mul_mk, hre]

/-- `ξM = {m | ξ m = m}` for an `S(N',r)`-module `M`, `ξ = cornerEmbedding 1`.
See more: Williamson, Schubert calculus and torsion explosion, Remark 8.1, p. 17.
Catalogue: rt-con-quotient-functor-between-schur-algebra-module-categories. -/
def truncation (M : Type v) [AddCommGroup M] [Module (SchurAlgebra k N' r) M] : AddSubgroup M where
  carrier := {m | cornerEmbedding k r h 1 • m = m}
  add_mem' {a b} ha hb := by
    have ha' : cornerEmbedding k r h 1 • a = a := ha
    have hb' : cornerEmbedding k r h 1 • b = b := hb
    show cornerEmbedding k r h 1 • (a + b) = a + b
    rw [smul_add, ha', hb']
  zero_mem' := smul_zero _
  neg_mem' {a} ha := by
    have ha' : cornerEmbedding k r h 1 • a = a := ha
    show cornerEmbedding k r h 1 • (-a) = -a
    rw [smul_neg, ha']

/-- `S(N,r)` acts on `ξM` through `cornerEmbedding`.
See more: Williamson, Schubert calculus and torsion explosion, Remark 8.1, p. 17.
Catalogue: rt-con-quotient-functor-between-schur-algebra-module-categories. -/
instance truncationModule (M : Type v) [AddCommGroup M] [Module (SchurAlgebra k N' r) M] :
    Module (SchurAlgebra k N r) (truncation k r h M) where
  smul s m := ⟨cornerEmbedding k r h s • (m : M), by
    show cornerEmbedding k r h 1 • cornerEmbedding k r h s • (m : M) = _
    rw [← mul_smul, ← map_mul, one_mul]⟩
  one_smul m := Subtype.ext (show cornerEmbedding k r h 1 • (m : M) = m from m.2)
  mul_smul s t m := Subtype.ext (by
    show cornerEmbedding k r h (s * t) • (m : M) = _
    rw [map_mul, mul_smul]; rfl)
  smul_zero s := Subtype.ext (smul_zero _)
  smul_add s a b := Subtype.ext (smul_add _ _ _)
  add_smul s t m := Subtype.ext (by
    show cornerEmbedding k r h (s + t) • (m : M) = _
    rw [map_add, add_smul]; rfl)
  zero_smul m := Subtype.ext (by
    show cornerEmbedding k r h 0 • (m : M) = _
    rw [map_zero, zero_smul]; rfl)

/-- Green's quotient functor `f : Rep S(N',r) → Rep S(N,r)`, `M ↦ ξM` (`N ≤ N'`).
See more: Williamson, Schubert calculus and torsion explosion, Remark 8.1, p. 17.
Catalogue: rt-con-quotient-functor-between-schur-algebra-module-categories. -/
def quotientFunctor :
    ModuleCat.{v} (SchurAlgebra k N' r) ⥤ ModuleCat.{v} (SchurAlgebra k N r) where
  obj M := ModuleCat.of _ (truncation k r h M)
  map {M M'} g := ModuleCat.ofHom
    { toFun := fun m => ⟨g.hom m, by
        have hm : cornerEmbedding k r h 1 • (m : M) = m := m.2
        show cornerEmbedding k r h 1 • g.hom m = g.hom m
        rw [← map_smul g.hom, hm]⟩
      map_add' a b := Subtype.ext (map_add g.hom _ _)
      map_smul' s m := Subtype.ext (map_smul g.hom _ _) }
  map_id _ := rfl
  map_comp _ _ := rfl

end SchurAlgebra

/-- Simples `M` and `M'` lie in the same block: every central idempotent acts as the identity on
both or on neither (meant for simple modules).
See more: Williamson, Schubert calculus and torsion explosion, §8, p. 17, prose.
Catalogue: rt-con-serre-subquotient-o-n-rep-s-k. -/
def Module.SameBlock (R : Type*) [Ring R] (M M' : Type*) [AddCommGroup M] [Module R M]
    [AddCommGroup M'] [Module R M'] : Prop :=
  ∀ z : R, (∀ y : R, y * z = z * y) → IsIdempotentElem z →
    ((∀ m : M, z • m = m) ↔ ∀ m : M', z • m = m)

namespace CategoryTheory.ObjectProperty

variable {C : Type*} [Category C] [Abelian C]

/-- Morphisms with kernel and cokernel in `P` (Mathlib's `isoModSerre`, without the instance).
See more: Williamson, Schubert calculus and torsion explosion, §8, p. 17, prose.
Catalogue: rt-con-serre-subquotient-o-n-rep-s-k. -/
def isoModulo (P : ObjectProperty C) : MorphismProperty C :=
  fun _ _ f => P (kernel f) ∧ P (cokernel f)

/-- The Serre subquotient `A/𝒩` (`𝒩 ⊆ A` Serre): the full subcategory of `C[(isoModulo 𝒩)⁻¹]`
on the images of objects of `A` (Gabriel: `A/𝒩 → C/𝒩` is fully faithful).
See more: Williamson, Schubert calculus and torsion explosion, §8, p. 17, prose.
Catalogue: rt-con-serre-subquotient-o-n-rep-s-k. -/
abbrev serreSubquotient (A 𝒩 : ObjectProperty C) :=
  ObjectProperty.FullSubcategory fun Y : (isoModulo 𝒩).Localization =>
    ∃ X, A X ∧ Nonempty ((isoModulo 𝒩).Q.obj X ≅ Y)

/-- The quotient functor `A → A/𝒩`: an object `X` of `A` goes to its image in `C[(isoModulo 𝒩)⁻¹]`,
and a morphism with kernel and cokernel in `𝒩` becomes invertible.
See more: Williamson, Schubert calculus and torsion explosion, §8, p. 17, prose.
Catalogue: rt-con-serre-subquotient-o-n-rep-s-k. -/
noncomputable def serreSubquotientFunctor (A 𝒩 : ObjectProperty C) :
    A.FullSubcategory ⥤ serreSubquotient A 𝒩 :=
  ObjectProperty.lift _ (A.ι ⋙ (isoModulo 𝒩).Q) fun X => ⟨X.obj, X.property, ⟨Iso.refl _⟩⟩

end CategoryTheory.ObjectProperty

namespace SchurAlgebra

variable (k : Type u) [CommRing k] {N r : ℕ}

/-- `M` is simple with highest weight `w`: `ξ_w M ≠ 0`, and `ξ_v M ≠ 0` only for `v ⊴ w`.
See more: Williamson, Schubert calculus and torsion explosion, §8, p. 17, prose.
Catalogue: rt-con-serre-subquotient-o-n-rep-s-k. -/
def IsSimpleOfHighestWeight (M : Type*) [AddCommGroup M] [Module (SchurAlgebra k N r) M]
    (w : Fin N → ℤ) : Prop :=
  IsSimpleModule (SchurAlgebra k N r) M ∧ (∃ m : M, weightIdempotent k N r w • m ≠ 0) ∧
    ∀ (v : Fin N → ℤ) (m : M), weightIdempotent k N r v • m ≠ 0 → Dominates w v

variable (p N : ℕ)

/-- `A ⊆ Rep S_k(N, p·C(N,2))`: generated by the `L(λ)`, `λ ⊴ st+ρ`, in the block of
`st+ρ`.
See more: Williamson, Schubert calculus and torsion explosion, §8, p. 17-18, prose.
Catalogue: rt-con-serre-subquotient-o-n-rep-s-k. -/
def steinbergSerreA : ObjectProperty (ModuleCat.{u} (SchurAlgebra k N (p * N.choose 2))) :=
  ObjectProperty.serreClosure fun M =>
    ∃ w, IsSimpleOfHighestWeight k (r := p * N.choose 2) M w ∧
      Dominates (steinbergWeight p N + rho N) w ∧
      ∃ L : ModuleCat.{u} (SchurAlgebra k N (p * N.choose 2)),
        IsSimpleOfHighestWeight k (r := p * N.choose 2) L (steinbergWeight p N + rho N) ∧
          Module.SameBlock (SchurAlgebra k N (p * N.choose 2)) M L

/-- `𝒩 ⊆ A`: generated by the `L(λ) ∈ A` with `λ ≠ st + xρ` for all `x ∈ Sₙ`.
See more: Williamson, Schubert calculus and torsion explosion, §8, p. 17-18, prose.
Catalogue: rt-con-serre-subquotient-o-n-rep-s-k. -/
def steinbergSerreN : ObjectProperty (ModuleCat.{u} (SchurAlgebra k N (p * N.choose 2))) :=
  ObjectProperty.serreClosure fun M =>
    steinbergSerreA k p N M ∧ ∃ w, IsSimpleOfHighestWeight k (r := p * N.choose 2) M w ∧
      ∀ x : Equiv.Perm (Fin N), w ≠ steinbergWeight p N + permuteWeight x (rho N)

/-- Williamson's `O := A/𝒩`.
See more: Williamson, Schubert calculus and torsion explosion, §8, p. 17-18, prose.
Catalogue: rt-con-serre-subquotient-o-n-rep-s-k. -/
abbrev SteinbergSubquotient :=
  ObjectProperty.serreSubquotient (steinbergSerreA k p N) (steinbergSerreN k p N)

/-- Williamson's `L(x) ∈ O`, `x ∈ Sₙ`: the objects of `O` isomorphic to the image under the
quotient functor `A → O` of a simple module of highest weight `st + xρ` lying in `A`.
See more: Williamson, Schubert calculus and torsion explosion, §8, p. 17-18, prose.
Catalogue: rt-con-serre-subquotient-o-n-rep-s-k. -/
def IsSteinbergSimple (x : Equiv.Perm (Fin N)) : ObjectProperty (SteinbergSubquotient k p N) :=
  fun Y => ∃ M : (steinbergSerreA k p N).FullSubcategory,
    IsSimpleOfHighestWeight k (r := p * N.choose 2) M.obj
        (steinbergWeight p N + permuteWeight x (rho N)) ∧
      Nonempty ((ObjectProperty.serreSubquotientFunctor _ _).obj M ≅ Y)

end SchurAlgebra

namespace CategoryTheory

/-- `Shv` (lax monoidal, e.g. from stacks under `×`) satisfies the tensor product theorem on the
class `P`: the external product `Shv X ⊗ Shv Y → Shv (X ⊗ Y)` is invertible for `X, Y ∈ P`.
See more: Ben-Zvi, Sakellaridis, Venkatesh, Relative Langlands duality, §B.8.1, unnumbered, p. 396.
Catalogue: rt-def-tensor-product-theorem. -/
def Functor.SatisfiesTensorProductTheorem {S K : Type*} [Category S] [MonoidalCategory S]
    [Category K] [MonoidalCategory K] (Shv : S ⥤ K) [Shv.LaxMonoidal] (P : ObjectProperty S) :
    Prop :=
  ∀ X Y : S, P X → P Y → IsIso (Functor.LaxMonoidal.μ Shv X Y)

namespace GradedObject

/-- Graded objects of a preadditive category are preadditive, degreewise.
See more: Bezrukavnikov, Mirković, Representations of semisimple Lie algebras in prime
characteristic and noncommutative Springer resolution, §5.3.8, unnumbered, p. 62.
Catalogue: rt-def-category-rep-class-map-k-group. -/
instance preadditiveDegreewise (β : Type*) (𝒜 : Type*) [Category 𝒜] [Preadditive 𝒜] :
    Preadditive (GradedObject β 𝒜) where
  homGroup X Y := inferInstanceAs (AddCommGroup (∀ b, X b ⟶ Y b))
  add_comp _ _ _ _ _ _ := funext fun _ => Preadditive.add_comp _ _ _ _ _ _
  comp_add _ _ _ _ _ _ := funext fun _ => Preadditive.comp_add _ _ _ _ _ _

/-- Graded objects of an abelian category form an abelian category (through the equivalence
`GradedObject β 𝒜 ≌ (Discrete β ⥤ 𝒜)`).
See more: Bezrukavnikov, Mirković, Representations of semisimple Lie algebras in prime
characteristic and noncommutative Springer resolution, §5.3.8, unnumbered, p. 62.
Catalogue: rt-def-category-rep-class-map-k-group. -/
noncomputable instance abelian (β : Type*) (𝒜 : Type*) [Category 𝒜] [Abelian 𝒜] :
    Abelian (GradedObject β 𝒜) :=
  have : HasFiniteProducts (GradedObject β 𝒜) := ⟨fun _ =>
    Adjunction.hasLimitsOfShape_of_equivalence (piEquivalenceFunctorDiscrete β 𝒜).functor⟩
  abelianOfEquivalence (piEquivalenceFunctorDiscrete β 𝒜).functor

variable (𝒜 : Type*) [Category 𝒜] [Abelian 𝒜]

/-- `U_d = 0` for `d ≪ 0`.
See more: Bezrukavnikov, Mirković, Representations of semisimple Lie algebras in prime
characteristic and noncommutative Springer resolution, §5.3.8, unnumbered, p. 62.
Catalogue: rt-def-category-rep-class-map-k-group. -/
def IsBoundedBelow : ObjectProperty (GradedObject ℤ 𝒜) :=
  fun U => ∃ d₀ : ℤ, ∀ d < d₀, IsZero (U d)

/-- `Rep⁺(Ĉ)` for `𝒜 = Rep_fd(C)`, `Ĉ = C × Gm`: bounded-below ℤ-graded objects of `𝒜`.
See more: Bezrukavnikov, Mirković, Representations of semisimple Lie algebras in prime
characteristic and noncommutative Springer resolution, §5.3.8, unnumbered, p. 62.
Catalogue: rt-def-category-rep-class-map-k-group. -/
abbrev RepPlus := (IsBoundedBelow 𝒜).FullSubcategory

/-- A subobject of a bounded-below graded object is bounded below (degreewise).
See more: Bezrukavnikov, Mirković, Representations of semisimple Lie algebras in prime
characteristic and noncommutative Springer resolution, §5.3.8, unnumbered, p. 62.
Catalogue: rt-def-category-rep-class-map-k-group. -/
instance IsBoundedBelow.isClosedUnderSubobjects : (IsBoundedBelow 𝒜).IsClosedUnderSubobjects where
  prop_of_mono {X Y} f _ := fun ⟨d₀, h⟩ => ⟨d₀, fun d hd => by
    have : Mono ((piEquivalenceFunctorDiscrete ℤ 𝒜).functor.map f) := inferInstance
    have : Mono (f d) := (NatTrans.mono_iff_mono_app _).1 this ⟨d⟩
    exact (h d hd).of_mono (f d)⟩

/-- A quotient of a bounded-below graded object is bounded below (degreewise).
See more: Bezrukavnikov, Mirković, Representations of semisimple Lie algebras in prime
characteristic and noncommutative Springer resolution, §5.3.8, unnumbered, p. 62.
Catalogue: rt-def-category-rep-class-map-k-group. -/
instance IsBoundedBelow.isClosedUnderQuotients : (IsBoundedBelow 𝒜).IsClosedUnderQuotients where
  prop_of_epi {X Y} f _ := fun ⟨d₀, h⟩ => ⟨d₀, fun d hd => by
    have : Epi ((piEquivalenceFunctorDiscrete ℤ 𝒜).functor.map f) := inferInstance
    have : Epi (f d) := (NatTrans.epi_iff_epi_app _).1 this ⟨d⟩
    exact (h d hd).of_epi (f d)⟩

/-- The zero graded object is bounded below.
See more: Bezrukavnikov, Mirković, Representations of semisimple Lie algebras in prime
characteristic and noncommutative Springer resolution, §5.3.8, unnumbered, p. 62.
Catalogue: rt-def-category-rep-class-map-k-group. -/
instance IsBoundedBelow.containsZero : (IsBoundedBelow 𝒜).ContainsZero where
  exists_zero := ⟨0, isZero_zero _, 0, fun d _ => by
    rw [IsZero.iff_id_eq_zero]
    exact congrArg (fun f : (0 : GradedObject ℤ 𝒜) ⟶ 0 => f d)
      ((isZero_zero _).eq_of_src (𝟙 _) 0)⟩

/-- A finite product of bounded-below graded objects is bounded below (by the least bound).
With the three instances above, `RepPlus 𝒜` is abelian
(`Mathlib.CategoryTheory.Abelian.Subcategory`).
See more: Bezrukavnikov, Mirković, Representations of semisimple Lie algebras in prime
characteristic and noncommutative Springer resolution, §5.3.8, unnumbered, p. 62.
Catalogue: rt-def-category-rep-class-map-k-group. -/
instance IsBoundedBelow.isClosedUnderFiniteProducts :
    (IsBoundedBelow 𝒜).IsClosedUnderFiniteProducts where
  isClosedUnderLimitsOfShape J _ := ⟨by
    rintro X ⟨p⟩
    choose b hb using p.prop_diag_obj
    obtain ⟨m, hm⟩ := (Set.finite_range fun j : J => b ⟨j⟩).bddBelow
    let g : X ⟶ X := fun e => if (m : ℤ) ≤ e then 𝟙 (X e) else 0
    have hg : g = 𝟙 X := p.isLimit.hom_ext fun j => hom_ext _ _ fun e => by
      by_cases he : (m : ℤ) ≤ e
      · simp [g, he]
      · have hmj : m ≤ b j := hm ⟨j.as, rfl⟩
        exact (hb j e (by omega)).eq_of_tgt _ _
    refine ⟨m, fun d hd => ?_⟩
    rw [IsZero.iff_id_eq_zero]
    have := congrArg (fun f : X ⟶ X => f d) hg
    simp only [g, if_neg (not_le.2 hd)] at this
    exact this.symm⟩

end GradedObject

end CategoryTheory
