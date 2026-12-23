import Canon.Published2.CechDeRham
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.CategoryTheory.Limits.Lattice
import Mathlib.CategoryTheory.Sites.SheafCohomology.Cech
import Mathlib.Data.Fin.Parity
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.Category.TopCat.Opens

/-!
# Tests for Čech cochains of differential forms

The square of the Čech differential is zero, and it commutes with the exterior derivative. Cocycles
of degree zero are families that agree on the overlaps, and those of degree one satisfy the rule for
three indices. A partition of unity gives a homotopy from the identity to zero, so that each cocycle
of positive degree is a differential; the homotopy operator keeps smooth cochains smooth. The
cocycles are those of Mathlib's Čech complex, for the presheaf of all families of vectors.
-/

namespace Published2.CechDeRhamTests

open CechDeRham Finset

section

variable {M ι : Type*} {F : M → Type*} [∀ x, AddCommGroup (F x)] {p : ℕ}

/-- The square of the Čech differential is zero. -/
theorem differential_differential (ω : (Fin (p + 1) → ι) → (x : M) → F x) (i : Fin (p + 3) → ι)
    (x : M) : differential (differential ω) i x = 0 := by
  simp only [differential, smul_sum, ← mul_smul, ← pow_add]
  rw [← sum_product']
  refine sum_involution (fun a _ => (a.1.succAbove a.2, a.2.predAbove a.1)) (fun a _ => ?_)
    (fun a _ _ h => Fin.succAbove_ne _ _ (congrArg Prod.fst h)) (fun a _ => mem_univ _)
    fun a _ => Prod.ext (Fin.succAbove_succAbove_predAbove _ _)
      (Fin.predAbove_predAbove_succAbove _ _)
  simp only [Fin.succAbove_succAbove_succAbove_predAbove]
  rw [Fin.neg_one_pow_succAbove_add_predAbove, neg_smul, add_neg_cancel]

/-- The differential of a cochain is a cocycle. -/
theorem isCocycle_differential (U : ι → Set M) (ω : (Fin (p + 1) → ι) → (x : M) → F x) :
    IsCocycle U (differential ω) := fun i x _ => differential_differential ω i x

/-- A cochain of degree zero is a cocycle if and only if its forms agree on the overlaps. -/
theorem isCocycle_iff_forall_eq (U : ι → Set M) (ω : ι → (x : M) → F x) :
    IsCocycle U (fun i : Fin 1 → ι => ω (i 0)) ↔ ∀ i j, ∀ x ∈ U i ∩ U j, ω i x = ω j x := by
  refine ⟨fun h i j x hx => ?_, fun h i x hx => ?_⟩
  · have := h ![i, j] x (Fin.forall_fin_two.2 hx)
    simpa [differential, Fin.sum_univ_two, ← sub_eq_add_neg, sub_eq_zero, eq_comm] using this
  · simpa [differential, Fin.sum_univ_two, ← sub_eq_add_neg, sub_eq_zero] using
      (h (i 0) (i 1) x ⟨hx 0, hx 1⟩).symm

/-- The cocycles of degree one: on the intersection of three members of the cover the forms for the
three pairs of indices satisfy `ω i k = ω i j + ω j k`. -/
theorem isCocycle_iff_forall_add_eq (U : ι → Set M) (ω : ι → ι → (x : M) → F x) :
    IsCocycle U (fun i : Fin 2 → ι => ω (i 0) (i 1)) ↔
      ∀ i j k, ∀ x ∈ U i ∩ U j ∩ U k, ω i k x = ω i j x + ω j k x := by
  have e (i : Fin 3 → ι) (x : M) : differential (fun i : Fin 2 → ι => ω (i 0) (i 1)) i x =
      ω (i 0) (i 1) x + ω (i 1) (i 2) x - ω (i 0) (i 2) x := by
    rw [differential, Fin.sum_univ_three]
    change (-1 : ℤ) ^ 0 • ω (i 1) (i 2) x + (-1 : ℤ) ^ 1 • ω (i 0) (i 2) x +
      (-1 : ℤ) ^ 2 • ω (i 0) (i 1) x = _
    rw [pow_zero, pow_one, neg_one_sq, one_smul, one_smul, neg_one_smul]
    abel
  refine ⟨fun h i j k x hx => ?_, fun h i x hx => ?_⟩
  · have := h ![i, j, k] x (Fin.forall_fin_succ.2 ⟨hx.1.1, Fin.forall_fin_two.2 ⟨hx.1.2, hx.2⟩⟩)
    rw [e, sub_eq_zero] at this
    exact this.symm
  · rw [e, sub_eq_zero]
    exact (h _ _ _ x ⟨⟨hx 0, hx 1⟩, hx 2⟩).symm

/-- For members of the cover that are pairwise disjoint there is no condition on a cochain of degree
zero. -/
theorem isCocycle_of_disjoint (U : ι → Set M) (hU : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    (ω : ι → (x : M) → F x) : IsCocycle U fun i : Fin 1 → ι => ω (i 0) :=
  (isCocycle_iff_forall_eq U ω).2 fun i j x hx => by
    rw [show i = j from by_contra fun h => Set.disjoint_left.1 (hU i j h) hx.1 hx.2]

/-- The function one on all intersections of two members of a cover is not a cocycle. -/
theorem not_isCocycle_one {U : ι → Set M} {a : ι} {x : M} (hx : x ∈ U a) :
    ¬ IsCocycle U fun (_ : Fin 2 → ι) (_ : M) => (1 : ℝ) := fun h => by
  have := h (fun _ => a) x fun _ => hx
  simp [differential, Fin.sum_univ_succ] at this

variable [∀ x, Module ℝ (F x)]

/-- The homotopy operator for a cover with two members. -/
theorem homotopy_bool (ρ : Bool → M → ℝ) (ω : Bool → Bool → (x : M) → F x) (i : Bool) (x : M) :
    homotopy ρ (fun i : Fin 2 → Bool => ω (i 0) (i 1)) ![i] x =
      ρ false x • ω false i x + ρ true x • ω true i x := by
  simp [homotopy, finsum_eq_sum_of_fintype, add_comm]

/-- **The homotopy formula**: at a point where the sum of the functions `ρ` is one, the homotopy
operator is a homotopy from the identity to zero. -/
theorem differential_homotopy_add {ρ : ι → M → ℝ} {x : M}
    (hρ : (Function.support fun a => ρ a x).Finite) (h1 : ∑ᶠ a, ρ a x = 1)
    (ω : (Fin (p + 2) → ι) → (x : M) → F x) (i : Fin (p + 2) → ι) :
    differential (homotopy ρ ω) i x + homotopy ρ (differential ω) i x = ω i x := by
  have hs (g : ι → F x) : ∑ᶠ a, ρ a x • g a = ∑ a ∈ hρ.toFinset, ρ a x • g a :=
    finsum_eq_sum_of_support_subset _ fun a ha => by
      simpa using fun h => ha (by simp [h])
  have h2 : ∑ a ∈ hρ.toFinset, ρ a x = 1 := by
    rw [← h1, finsum_eq_sum_of_support_subset _ (s := hρ.toFinset) (by simp)]
  have e (a : ι) : differential ω (Fin.cons a i) x = ω i x - ∑ k : Fin (p + 2),
      (-1 : ℤ) ^ (k : ℕ) • ω (Fin.cons a fun j => i (k.succAbove j)) x := by
    rw [differential, Fin.sum_univ_succ, sub_eq_add_neg, ← sum_neg_distrib]
    congr 1
    · simp
    · refine sum_congr rfl fun k _ => ?_
      rw [← neg_smul, Fin.val_succ, pow_succ, mul_neg_one]
      congr 2
      ext j
      refine Fin.cases ?_ (fun j => ?_) j <;> simp
  simp only [differential, homotopy, hs] at e ⊢
  simp only [e, smul_sub, sum_sub_distrib, smul_sum, ← sum_smul, h2, one_smul]
  rw [sum_comm]
  simp only [smul_comm (_ : ℝ) (_ : ℤ)]
  abel

/-- For a partition of unity subordinate to the cover, a cocycle of positive degree is the
differential of its image under the homotopy operator. -/
theorem eq_differential_homotopy [TopologicalSpace M] {U : ι → Set M} (ρ : PartitionOfUnity ι M)
    (hρ : ρ.IsSubordinate U) {ω : (Fin (p + 2) → ι) → (x : M) → F x} (hω : IsCocycle U ω)
    {i : Fin (p + 2) → ι} {x : M} (hx : ∀ j, x ∈ U (i j)) :
    ω i x = differential (homotopy (fun a => ρ a) ω) i x := by
  rw [← differential_homotopy_add (ρ.locallyFinite.point_finite x)
    (ρ.sum_eq_one (Set.mem_univ x)) ω i]
  refine add_eq_left.2 (finsum_eq_zero_of_forall_eq_zero fun a => ?_)
  by_cases ha : ρ a x = 0
  · exact (congrArg (· • _) ha).trans (zero_smul ℝ _)
  · rw [hω (Fin.cons a i) x (Fin.cases (hρ a (subset_tsupport _ ha)) hx), smul_zero]

end

section Forms

open scoped Manifold ContDiff

variable {E V ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℝ V] {p q : ℕ}

/-- The exterior derivative commutes with the Čech differential. -/
theorem extDeriv_differential (η : (Fin (p + 1) → ι) → E → E [⋀^Fin q]→L[ℝ] V)
    (i : Fin (p + 2) → ι) {x : E}
    (hη : ∀ k : Fin (p + 2), DifferentiableAt ℝ (η fun j => i (k.succAbove j)) x) :
    extDeriv (differential η i) x = differential (fun i => extDeriv (η i)) i x := by
  have h : HasFDerivAt (differential η i) _ x :=
    HasFDerivAt.fun_sum fun k _ => (hη k).hasFDerivAt.fun_const_smul ((-1 : ℤ) ^ (k : ℕ))
  let d := ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E V (n := q)
  refine (congrArg d h.fderiv).trans ?_
  simp only [map_sum, map_zsmul]
  rfl

/-- The homotopy operator of a smooth partition of unity subordinate to an open cover sends cochains
of smooth forms to cochains of smooth forms. -/
theorem contDiffAt_homotopy [FiniteDimensional ℝ E] {U : ι → Set E}
    (ρ : SmoothPartitionOfUnity ι 𝓘(ℝ, E) E) (hρ : ρ.IsSubordinate U)
    (η : (Fin (p + 2) → ι) → E → E [⋀^Fin q]→L[ℝ] V)
    (hη : ∀ i x, (∀ j, x ∈ U (i j)) → ContDiffAt ℝ ∞ (η i) x) (i : Fin (p + 1) → ι) (x : E)
    (hx : ∀ j, x ∈ U (i j)) : ContDiffAt ℝ ∞ (homotopy (fun a => ρ a) η i) x :=
  ρ.contDiffAt_finsum fun a ha => hη _ x (Fin.cases (hρ a ha) hx)

end Forms

section Mathlib

open CategoryTheory Limits Opposite TopologicalSpace

universe u

variable {M ι : Type u} [TopologicalSpace M] (F : M → Type u) [∀ x, AddCommGroup (F x)] {p : ℕ}

/-- The presheaf of all families of vectors of the spaces `F x`. -/
def families : (Opens M)ᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj W := AddCommGrpCat.of ((x : W.unop) → F x)
  map f := AddCommGrpCat.ofHom
    { toFun s x := s ⟨x, leOfHom f.unop x.2⟩
      map_zero' := rfl
      map_add' _ _ := rfl }

variable (U : ι → Opens M)

/-- The component of a cochain of Mathlib's Čech complex for given indices. -/
noncomputable def component (i : Fin (p + 1) → ι) :
    ((cechComplexFunctor U).obj (families F)).X p ⟶ (families F).obj (op (∏ᶜ (U ∘ i))) :=
  Pi.π (fun i : Fin (p + 1) → ι => (families F).obj (op (∏ᶜ (U ∘ i)))) i

/-- The differential of Mathlib's Čech complex in terms of the components. -/
theorem d_comp_component (i : Fin (p + 2) → ι) :
    ((cechComplexFunctor U).obj (families F)).d p (p + 1) ≫ component F U i =
      ∑ k : Fin (p + 2), (-1 : ℤ) ^ (k : ℕ) • (component F U (fun j => i (k.succAbove j)) ≫
        (families F).map (Pi.lift fun j => Pi.π (U ∘ i) (k.succAbove j)).op) := by
  let X := (FormalCoproduct.cosimplicialObjectFunctor (FormalCoproduct.mk _ U).cech).obj
    (families F)
  have h : ((AlgebraicTopology.alternatingCofaceMapComplex _).obj X).d p (p + 1) =
      AlgebraicTopology.AlternatingCofaceMapComplex.objD X p :=
    CochainComplex.of_d (fun n => X.obj (SimplexCategory.mk n))
      (AlgebraicTopology.AlternatingCofaceMapComplex.objD X) p
  refine (congrArg (· ≫ component F U i) h).trans ?_
  refine (Preadditive.sum_comp _ _ _).trans (sum_congr rfl fun k _ => ?_)
  exact (Preadditive.zsmul_comp _ _ _).trans (congrArg _ (Pi.lift_π _ _))

/-- The product of finitely many open sets is their intersection. -/
theorem mem_pi {κ : Type} [Finite κ] (W : κ → Opens M) (x : M) : x ∈ ∏ᶜ W ↔ ∀ j, x ∈ W j := by
  refine ⟨fun h j => leOfHom (Pi.π W j) h, fun h => ?_⟩
  let V : Opens M := ⟨⋂ j, W j, isOpen_iInter_of_finite fun j => (W j).2⟩
  exact leOfHom (Pi.lift fun j => homOfLE (Set.iInter_subset _ j) : V ⟶ _) (Set.mem_iInter.2 h)

/-- The cochain of Mathlib's Čech complex given by a cochain of forms. -/
noncomputable def toCech (ω : (Fin (p + 1) → ι) → (x : M) → F x) :
    ((cechComplexFunctor U).obj (families F)).X p :=
  Pi.lift (P := AddCommGrpCat.of ((i : Fin (p + 1) → ι) → (families F).obj (op (∏ᶜ (U ∘ i)))))
    (fun i => AddCommGrpCat.ofHom (Pi.evalAddMonoidHom _ i)) fun i x => ω i x

/-- The components of this cochain are the restrictions of the forms. -/
theorem component_toCech (ω : (Fin (p + 1) → ι) → (x : M) → F x) (i : Fin (p + 1) → ι) :
    component F U i (toCech F U ω) = fun x : ↥(∏ᶜ (U ∘ i)) => ω i x :=
  ConcreteCategory.congr_hom (Pi.lift_π (P := AddCommGrpCat.of ((i : Fin (p + 1) → ι) →
    (families F).obj (op (∏ᶜ (U ∘ i))))) _ i) _

/-- The differential is that of Mathlib's Čech complex. -/
theorem component_d_toCech (ω : (Fin (p + 1) → ι) → (x : M) → F x) (i : Fin (p + 2) → ι) :
    component F U i (((cechComplexFunctor U).obj (families F)).d p (p + 1) (toCech F U ω)) =
      fun x : ↥(∏ᶜ (U ∘ i)) => differential ω i x := by
  let φ := (AddMonoidHom.eval (toCech F U ω)).comp (AddCommGrpCat.homAddEquiv
    (M := ((cechComplexFunctor U).obj (families F)).X p)
    (N := (families F).obj (op (∏ᶜ (U ∘ i))))).toAddMonoidHom
  refine (congrArg φ (d_comp_component F U i)).trans ?_
  simp only [map_sum, map_zsmul]
  funext x
  refine (Finset.sum_apply _ _ _).trans (sum_congr rfl fun k _ => congrArg _ ?_)
  exact congrFun (component_toCech F U ω fun j => i (k.succAbove j)) _

/-- The cocycles are those of Mathlib's Čech complex. -/
theorem isCocycle_iff_d_eq_zero (ω : (Fin (p + 1) → ι) → (x : M) → F x) :
    IsCocycle (fun i => (U i : Set M)) ω ↔
      ((cechComplexFunctor U).obj (families F)).d p (p + 1) (toCech F U ω) = 0 := by
  refine ⟨fun hω => Concrete.limit_ext _ _ _ fun i => ?_, fun h0 i x hx => ?_⟩
  · refine (component_d_toCech F U ω i.as).trans ((funext fun x => ?_).trans (map_zero _).symm)
    exact hω i.as x ((mem_pi _ _).1 x.2)
  · exact congrFun ((component_d_toCech F U ω i).symm.trans ((congrArg _ h0).trans (map_zero _)))
      ⟨x, (mem_pi _ _).2 hx⟩

end Mathlib

end Published2.CechDeRhamTests
