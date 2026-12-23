import Canon.Lemmas.KLR.Duality
import Canon.RepresentationTheory.Categorification.KLR.BoxProd.Product

/-!
# The duality of graded projective modules over `R(ν)`

The dual of a finitely generated graded projective `R(ν)`-module `P` is the graded module
`P̄ = HOM(P, R(ν))^ψ` of the linear maps `P → R(ν)`, on which `R(ν)` acts through the
antiinvolution `ψ` that flips diagrams. It is again finitely generated and projective, and
`P ↦ P̄` is a contravariant functor from `R(ν)-pmod` to itself that reverses grading shifts.

The dual is the library's `GradedModuleCatB.dual`. To apply it, a graded module over `R(ν)` is
regarded as a graded module over the graded ring `G.KlrHull k ν.degree`, of which `R(ν)` is a
factor.
-/

noncomputable section

open CategoryTheory QuiverHecke SimpleGraph

universe uI uk

namespace ComplementaryLemmas.KlrDual

variable {I : Type uI} {G : SimpleGraph I} {k : Type uk} [CommRing k] {ν : I →₀ ℕ}

section Psi

variable {m : ℕ} {ψ : G.KlrHull k m →+* (G.KlrHull k m)ᵐᵒᵖ}

/-- The antiinvolution `ψ` sends a generator to a generator of the same degree. -/
theorem exists_gen_eq (hψ : G.IsKlrPsi k ψ) (g : Gen I m) :
    ∃ g' : Gen I m, (ψ (Hull.gen _ _ ∅ g)).unop = Hull.gen _ _ ∅ g' ∧
      G.klrDegree g' = G.klrDegree g := by
  cases g with
  | idem i => exact ⟨.idem i, by rw [hψ.2.1, MulOpposite.unop_op], rfl⟩
  | dot a i => exact ⟨.dot a i, by rw [hψ.2.2.2, MulOpposite.unop_op], rfl⟩
  | cross c i =>
    refine ⟨.cross c (i ∘ sw c), by rw [hψ.2.2.1, MulOpposite.unop_op], ?_⟩
    have e₁ : (i ∘ sw c) (lft c) = i (rgt c) := congrArg i (Equiv.swap_apply_left _ _)
    have e₂ : (i ∘ sw c) (rgt c) = i (lft c) := congrArg i (Equiv.swap_apply_right _ _)
    rw [klrDegree_cross, klrDegree_cross, e₁, e₂, klrPair_comm]

/-- The antiinvolution `ψ` preserves degrees. -/
theorem unop_mem (hψ : G.IsKlrPsi k ψ) (d : ℤ) (a : G.KlrHull k m)
    (ha : a ∈ G.klrGradedPart k m d) : (ψ a).unop ∈ G.klrGradedPart k m d := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, rfl, rfl⟩ := hx
    induction l with
    | nil =>
      simp only [List.map_nil, List.prod_nil, List.sum_nil, map_one, MulOpposite.unop_one]
      exact SetLike.GradedOne.one_mem
    | cons g l ih =>
      obtain ⟨g', hg', hdeg⟩ := exists_gen_eq hψ g
      simp only [List.map_cons, List.prod_cons, List.sum_cons, map_mul, MulOpposite.unop_mul]
      rw [hg', add_comm, ← hdeg]
      exact SetLike.GradedMul.mul_mem ih (gen_mem_klrGradedPart g')
  | zero => rw [map_zero, MulOpposite.unop_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add, MulOpposite.unop_add]; exact add_mem hx hy
  | smul c x _ hx => rw [hψ.1, MulOpposite.unop_smul]; exact Submodule.smul_mem _ c hx

/-- Applying the antiinvolution `ψ` twice changes nothing. -/
theorem unop_unop (hψ : G.IsKlrPsi k ψ) (a : G.KlrHull k m) : (ψ (ψ a).unop).unop = a := by
  refine Hull.induction_gen (P := fun a => (ψ (ψ a).unop).unop = a) a (fun c => ?_)
    (fun g => ?_) (fun a b ha hb => ?_) fun a b ha hb => ?_
  · rw [Algebra.algebraMap_eq_smul_one, hψ.1, map_one, MulOpposite.unop_smul,
      MulOpposite.unop_one, hψ.1, map_one, MulOpposite.unop_smul, MulOpposite.unop_one]
  · cases g with
    | idem i => rw [hψ.2.1, MulOpposite.unop_op, hψ.2.1, MulOpposite.unop_op]
    | dot a i => rw [hψ.2.2.2, MulOpposite.unop_op, hψ.2.2.2, MulOpposite.unop_op]
    | cross c i =>
      have e : (i ∘ sw c) ∘ sw c = i := funext fun x => congrArg i (Equiv.swap_apply_self _ _ x)
      rw [hψ.2.2.1, MulOpposite.unop_op, hψ.2.2.1, MulOpposite.unop_op, e]
  · rw [map_add, MulOpposite.unop_add, map_add, MulOpposite.unop_add, ha, hb]
  · rw [map_mul, MulOpposite.unop_mul, map_mul, MulOpposite.unop_mul, ha, hb]

end Psi

/-- The antiinvolution `ψ` fixes the unit `1_ν` of `R(ν)`. -/
theorem unop_klrUnit {ψ : G.KlrHull k ν.degree →+* (G.KlrHull k ν.degree)ᵐᵒᵖ}
    (hψ : G.IsKlrPsi k ψ) : (ψ (G.klrUnit k ν)).unop = G.klrUnit k ν := by
  rw [klrUnit_eq_sum, map_sum, ← MulOpposite.opAddEquiv_symm_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [hψ.2.1, MulOpposite.opAddEquiv_symm_apply, MulOpposite.unop_op]

/-- A graded module over `R(ν)` as a graded module over the graded ring
`G.KlrHull k ν.degree`. -/
def toGraded :
    G.GradedKlrModule.{max uI uk} k ν ⥤ GradedModuleCatB (G.klrGradedPart k ν.degree) where
  obj P :=
    { carrier := P.carrier
      deg := fun n => (P.grading n).toAddSubgroup
      isInternal := GradedModule.isInternal_of_coe_eq (fun _ => rfl) P.isInternal
      smul_mem := fun {i j _ _} ha hx => add_comm j i ▸
        GradedKlrModule.smul_mem_of_mem_klrGradedPart P ha hx }
  map f := ⟨f.hom, f.map_mem⟩

/-- A graded module over `G.KlrHull k ν.degree` on which `1_ν` acts as the identity, as a graded
module over `R(ν)`. -/
def ofGraded (M : GradedModuleCatB (G.klrGradedPart k ν.degree))
    (hM : ∀ x : M, G.klrUnit k ν • x = x) : G.GradedKlrModule.{max uI uk} k ν :=
  letI : Module k M := Module.compHom M (algebraMap k (G.KlrHull k ν.degree))
  have hk (c : k) (x : M) : c • x = algebraMap k (G.KlrHull k ν.degree) c • x := rfl
  { carrier := M
    instTower := ⟨fun c a x => by rw [hk, Algebra.smul_def, mul_smul]⟩
    grading := fun n =>
      { M.deg n with
        smul_mem' := fun c x hx => by
          have h := M.smul_mem (SetLike.algebraMap_mem_graded (G.klrGradedPart k ν.degree) c) hx
          rwa [zero_add] at h }
    isInternal := GradedModule.isInternal_of_coe_eq (fun _ => rfl) M.isInternal
    gen_smul_mem := fun g d x hx => add_comm (G.klrDegree g) d ▸
      M.smul_mem (gen_mem_klrGradedPart g) hx
    klrUnit_smul := hM }

/-- The graded dual `P̄ = HOM(P, R(ν))^ψ` of a graded module over `R(ν)`: the sums of homogeneous
linear maps `P → R(ν)`, with `(a • f)(p) = f(p) * ψ(a)`. -/
def gradedDual {ψ : G.KlrHull k ν.degree →+* (G.KlrHull k ν.degree)ᵐᵒᵖ} (hψ : G.IsKlrPsi k ψ)
    (P : G.GradedKlrModule.{max uI uk} k ν) : G.GradedKlrModule.{max uI uk} k ν :=
  ofGraded (GradedModuleCatB.dual ψ (unop_mem hψ) (toGraded.obj P)) fun f =>
    GradedModuleCatB.dualVal_injective ψ (unop_mem hψ) (LinearMap.ext fun p => by
      rw [GradedModuleCatB.dualVal_smul_apply, unop_klrUnit hψ, ← (klrUnit_commute G k ν _).eq,
        ← smul_eq_mul, ← map_smul]
      exact congrArg _ (P.klrUnit_smul p))

/-- The left ideal `R(ν) = KlrHull 1_ν` is a projective module. -/
theorem projective_klrRegular : Module.Projective (G.KlrHull k ν.degree) (G.klrRegular k ν) :=
  Module.Projective.of_split (G.klrRegular k ν).subtype
    ((LinearMap.toSpanSingleton _ _ (G.klrUnit k ν)).codRestrict (G.klrRegular k ν)
      mul_klrUnit_mem_klrRegular)
    (LinearMap.ext fun x => Subtype.ext (mul_klrUnit_of_mem_klrRegular x.2))

/-- A finitely generated graded module over `R(ν)` that is a projective object of `R(ν)-mod` is
projective as a module. -/
theorem isFGProjective_toGraded (P : G.KlrPMod.{max uI uk} k ν) :
    GradedModuleCatB.isFGProjective (G.klrGradedPart k ν.degree) (toGraded.obj P.obj.obj) := by
  refine ⟨P.obj.property, ?_⟩
  obtain ⟨n, a, π, hπ⟩ := exists_freeCover P.obj
  have := KlrMod.epi_of_surjective π hπ
  have := P.property
  have : ∀ l : Fin n, Module.Projective (G.KlrHull k ν.degree)
      ((klrRegularModule G k ν).shift (a l)).carrier := fun _ => projective_klrRegular
  have : Module.Projective (G.KlrHull k ν.degree) (klrFreeModule G k ν a).carrier :=
    Module.Projective.directSum
  refine Module.Projective.of_split (Projective.factorThru (𝟙 P.obj) π).hom.hom π.hom.hom ?_
  exact congrArg (fun f => f.hom.hom) (Projective.factorThru_comp (𝟙 P.obj) π)

/-- A finitely generated projective graded module over `R(ν)` is a projective object of
`R(ν)-mod`. -/
theorem projective_of_isFGProjective (P : G.KlrMod.{max uI uk} k ν)
    (hP : GradedModuleCatB.isFGProjective (G.klrGradedPart k ν.degree) (toGraded.obj P.obj)) :
    Projective P := by
  refine ⟨fun {E X} f e _ => ?_⟩
  obtain ⟨h, hh⟩ := GradedModuleCatB.exists_lift_of_isFGProjective hP (toGraded.map e.hom)
    (toGraded.map f.hom) (KlrMod.surjective_of_epi e)
  exact ⟨ObjectProperty.homMk ⟨h.1, h.2⟩, ObjectProperty.hom_ext _
    (GradedKlrModule.Hom.ext (congrArg Subtype.val hh))⟩

/-- The graded dual of a finitely generated graded projective module is finitely generated and
projective. -/
theorem isFGProjective_gradedDual {ψ : G.KlrHull k ν.degree →+* (G.KlrHull k ν.degree)ᵐᵒᵖ}
    (hψ : G.IsKlrPsi k ψ) (P : G.KlrPMod.{max uI uk} k ν) :
    GradedModuleCatB.isFGProjective (G.klrGradedPart k ν.degree)
      (toGraded.obj (gradedDual hψ P.obj.obj)) :=
  GradedModuleCatB.isFGProjective_dual ψ (unop_mem hψ)
    (AddMonoidHom.mk' (fun a => (ψ a).unop) fun a b => by rw [map_add, MulOpposite.unop_add])
    (fun a b => by rw [AddMonoidHom.mk'_apply, map_mul, MulOpposite.unop_mul])
    (unop_mem hψ) (fun _ => rfl) (unop_unop hψ) (isFGProjective_toGraded P)

end ComplementaryLemmas.KlrDual

open ComplementaryLemmas.KlrDual in
/-- The duality `P ↦ P̄ = HOM(P, R(ν))^ψ` of Khovanov and Lauda, a contravariant functor from the
category `R(ν)-pmod` of finitely generated graded projective `R(ν)`-modules to itself. The dual
consists of the linear maps `f` from `P` to `R(ν)`. Its part of degree `d` consists of those that
raise degrees by `d`, so that the dual of `P{a}` is `P̄{-a}`. An element `a` acts by
`(a • f)(p) = f(p) * ψ(a)`, where `ψ` is the antiinvolution that flips diagrams. The maps are
written with values in `G.KlrHull k ν.degree`, which has `R(ν)` as a factor; all of them take
values in `R(ν)`. The ring `k` is any commutative ring. -/
def SimpleGraph.GradedKlrModule.projDualFunctorPinned
    {I : Type uI} {G : SimpleGraph I} {k : Type uk} [CommRing k] {ν : I →₀ ℕ}
    (ψ : G.KlrHull k ν.degree →+* (G.KlrHull k ν.degree)ᵐᵒᵖ) (hψ : G.IsKlrPsi k ψ) :
    (G.KlrPMod.{max uI uk} k ν)ᵒᵖ ⥤ G.KlrPMod.{max uI uk} k ν where
  obj P := ⟨⟨gradedDual hψ P.unop.obj.obj, (isFGProjective_gradedDual hψ P.unop).1⟩,
    projective_of_isFGProjective _ (isFGProjective_gradedDual hψ P.unop)⟩
  map f := ObjectProperty.homMk (ObjectProperty.homMk
    ⟨(GradedModuleCatB.dualMap ψ (unop_mem hψ) (toGraded.map f.unop.hom.hom)).1,
      (GradedModuleCatB.dualMap ψ (unop_mem hψ) (toGraded.map f.unop.hom.hom)).2⟩)
