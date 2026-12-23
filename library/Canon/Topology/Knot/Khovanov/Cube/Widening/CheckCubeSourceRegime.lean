import Canon.Topology.Knot.Khovanov.Cube
import Mathlib.CategoryTheory.Abelian.Basic


noncomputable section

namespace CubeSourceRegime

open CategoryTheory Limits MonoidalCategory


theorem restrictOne_obj_and_vertices {I : Type} [Fintype I] [DecidableEq I] {B : Type}
    [Category.{0} B] (V : CommCube I B) (a : I) :
    (∀ L : Finset {x // x ≠ a}, (V.restrictOne a).obj L = V.obj ((CommCube.faceOne a).obj L)) ∧
      ∀ L' : Finset I, (∃ L, (CommCube.faceOne a).obj L = L') ↔ a ∈ L' := by
  refine ⟨fun _ => rfl, fun L' => ⟨?_, fun h => ⟨L'.subtype (· ≠ a), ?_⟩⟩⟩
  · rintro ⟨L, rfl⟩
    exact Finset.mem_insert_self a _
  · show insert a ((L'.subtype (· ≠ a)).map (Function.Embedding.subtype _)) = L'
    rw [Finset.subtype_map, Finset.filter_ne', Finset.insert_erase h]

theorem restrictOne_nat_card :
    (CommCube.restrictOne (I := ℕ) (B := ℕ)
      (Monotone.functor (f := Finset.card) fun _ _ h => Finset.card_le_card h) 0).obj
        {⟨1, one_ne_zero⟩} = 2 :=
  rfl

theorem restrictMap_app_edge {I : Type} [Fintype I] [DecidableEq I] {B : Type} [Category.{0} B]
    (V : CommCube I B) (a : I) (L : Finset {x // x ≠ a}) :
    ((CommCube.faceZero a).obj L, a) ∈ Cube.edges I ∧
      (CommCube.faceOne a).obj L = insert a ((CommCube.faceZero a).obj L) ∧
      (V.restrictMap a).app L = V.structureMap ((CommCube.faceZero a).obj L) a := by
  refine ⟨fun h => ?_, rfl, rfl⟩
  obtain ⟨x, _, hx⟩ := Finset.mem_map.1 h
  exact x.2 hx



section Abelian

variable {I : Type} [DecidableEq I] [Fintype I] {B : Type} [Category.{0} B] [Abelian B]

attribute [local instance] Abelian.hasFiniteBiproducts

omit [Fintype I] in
theorem edge_abelian (V : SkewCube I B) (a : I) (L L' : Finset I) :
    (∀ ha : a ∉ L, V.edge a L (insert a L) = V.map L a ha) ∧
      (¬(a ∉ L ∧ insert a L = L') → V.edge a L L' = 0) := by
  refine ⟨fun ha => ?_, fun h => ?_⟩
  · rw [SkewCube.edge, dif_pos (show a ∉ L ∧ insert a L = insert a L from ⟨ha, rfl⟩),
      eqToHom_refl, Category.comp_id]
  · rw [SkewCube.edge, dif_neg h]

theorem complexX_abelian (V : SkewCube I B) (n : ℤ) :
    V.complex.X n = ⨁ fun L : {L : Finset I // (L.card : ℤ) = n} => V.obj L.1 :=
  rfl

theorem ι_complexD_abelian (V : SkewCube I B) (n : ℤ) (L : Finset I) (hL : (L.card : ℤ) = n) :
    biproduct.ι (fun L : {L : Finset I // (L.card : ℤ) = n} => V.obj L.1) ⟨L, hL⟩ ≫
        V.complexD n =
      ∑ a : {a : I // a ∉ L}, V.map L a a.2 ≫
        biproduct.ι (fun L : {L : Finset I // (L.card : ℤ) = n + 1} => V.obj L.1)
          ⟨insert a.1 L, by rw [Finset.card_insert_of_notMem a.2, Nat.cast_succ, hL]⟩ := by
  have e0 : ∀ a L L', ¬(a ∉ L ∧ insert a L = L') → V.edge a L L' = 0 :=
    fun a L L' h => (edge_abelian V a L L').2 h
  refine biproduct.hom_ext _ _ fun ⟨L'', hL''⟩ => ?_
  rw [SkewCube.complexD, Category.assoc, biproduct.matrix_π, biproduct.ι_desc,
    Preadditive.sum_comp, ← Fintype.sum_subtype_add_sum_subtype (fun a : I => a ∉ L)]
  rw [Finset.sum_eq_zero (s := Finset.univ) (f := fun a : {a : I // ¬a ∉ L} =>
      V.edge a.1 L L'') (fun a _ => e0 a.1 L L'' (fun h => a.2 h.1)), add_zero]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Category.assoc, biproduct.ι_π]
  by_cases he : insert a.1 L = L''
  · subst he
    rw [dif_pos rfl, (edge_abelian V a.1 L L).1 a.2, eqToHom_refl, Category.comp_id]
  · rw [dif_neg (fun h => he (congrArg Subtype.val h)), comp_zero, e0 a.1 L L'' (fun h => he h.2)]

theorem ι_complex_d_abelian (V : SkewCube I B) (n : ℤ) (L : Finset I) (hL : (L.card : ℤ) = n) :
    biproduct.ι (fun L : {L : Finset I // (L.card : ℤ) = n} => V.obj L.1) ⟨L, hL⟩ ≫
        V.complex.d n (n + 1) =
      ∑ a : {a : I // a ∉ L}, V.map L a a.2 ≫
        biproduct.ι (fun L : {L : Finset I // (L.card : ℤ) = n + 1} => V.obj L.1)
          ⟨insert a.1 L, by rw [Finset.card_insert_of_notMem a.2, Nat.cast_succ, hL]⟩ := by
  rw [← ι_complexD_abelian V n L hL]
  simp only [SkewCube.complex, CochainComplex.of_d]

end Abelian

end CubeSourceRegime
