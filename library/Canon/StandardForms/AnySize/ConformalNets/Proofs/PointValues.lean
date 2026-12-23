import Canon.HigherCat.DualizableCore
import Canon.HigherCat.NFold.Witnesses.CompleteObjects
import Canon.Lemmas.HigherCat.KanEdge
import Canon.Lemmas.InfinityCat.FullSubcomplex

/-!
# Theories classified by fully dualizable objects

Let a simplicial set `W`, such as the space of framed field theories, be equivalent to the space of
fully dualizable objects of a symmetric monoidal complete n-fold Segal space. Then every fully
dualizable object is equivalent to the value of a vertex of `W`, which is unique up to a path.

## Main results

* `StandardForms.AnySize.exists_isEquivalentObj_value`
* `StandardForms.AnySize.π₀_mk_eq_of_isEquivalentObj_value`
-/

universe w

open CategoryTheory Simplicial Opposite HigherCat

namespace StandardForms.AnySize

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} n} (hA : IsSymmetricMonoidalComplete A)
  {W : SSet.{w}} {e : W ⟶ (A.obj (1 : ℕ)).core} {f : W ⟶ (fullyDualizableCore A hA : SSet.{w})}
  (hf : f ≫ (fullyDualizableCore A hA).ι = e) (hw : IsWeakEquivalence f)

include hf hw

/-- A fully dualizable object is equivalent to the value of a vertex. -/
theorem exists_isEquivalentObj_value {x : (A.obj (1 : ℕ)).Obj} (hx : IsFullyDualizable A x) :
    ∃ Z : W _⦋0⦌, IsEquivalentObj (A.obj (1 : ℕ)) (e.app (op ⦋0⦌) Z) x := by
  let y : (fullyDualizableCore A hA : SSet.{w}) _⦋0⦌ :=
    ⟨x, (InfinityCat.vertex_mem_fullSubcomplex_iff (P := {x | IsFullyDualizable A x}) x).2 hx⟩
  obtain ⟨z, hz⟩ := hw.bijective_mapπ₀.2 (SSet.π₀.mk y)
  obtain ⟨Z, rfl⟩ := SSet.π₀.mk_surjective z
  refine ⟨Z, (isEquivalentObj_iff_of_isCompleteNFoldSegal (hA.2 (1 : ℕ)) _ _).2 ?_⟩
  subst hf
  exact congrArg (SSet.mapπ₀ (fullyDualizableCore A hA).ι) hz

/-- Vertices with equivalent values lie in one path component. -/
theorem π₀_mk_eq_of_isEquivalentObj_value {Z Z' : W _⦋0⦌}
    (h : IsEquivalentObj (A.obj (1 : ℕ)) (e.app (op ⦋0⦌) Z) (e.app (op ⦋0⦌) Z')) :
    SSet.π₀.mk Z = SSet.π₀.mk Z' := by
  subst hf
  have : SSet.KanComplex (A.obj (1 : ℕ)).core := (hA.2 (1 : ℕ)).2.1 (zeroIndex n)
  obtain ⟨g⟩ := nonempty_edge_of_π₀_mk_eq (A.obj (1 : ℕ)).core
    ((isEquivalentObj_iff_of_isCompleteNFoldSegal (hA.2 (1 : ℕ)) _ _).1 h)
  have mem (V : W _⦋0⦌) : IsFullyDualizable A (f.app (op ⦋0⦌) V).1 :=
    (InfinityCat.vertex_mem_fullSubcomplex_iff (P := {x | IsFullyDualizable A x}) _).1
      (f.app (op ⦋0⦌) V).2
  refine hw.bijective_mapπ₀.1 (SSet.π₀.sound (SSet.Edge.mk
    (X := (fullyDualizableCore A hA : SSet.{w})) ⟨g.edge, fun v => ?_⟩
    (Subtype.ext g.src_eq) (Subtype.ext g.tgt_eq)))
  obtain ⟨i, rfl⟩ := SimplexCategory.exists_eq_const_of_zero v
  match i with
  | 0 =>
    rw [← SimplexCategory.δ_one_eq_const]
    exact (congrArg (IsFullyDualizable A) g.src_eq).mpr (mem Z)
  | 1 =>
    rw [← SimplexCategory.δ_zero_eq_const]
    exact (congrArg (IsFullyDualizable A) g.tgt_eq).mpr (mem Z')

end StandardForms.AnySize
