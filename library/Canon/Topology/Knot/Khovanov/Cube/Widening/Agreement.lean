import Canon.Topology.Knot.Khovanov.Cube


noncomputable section

open CategoryTheory Limits

namespace CategoryTheory

namespace CommCube

variable {I : Type*} {B : Type*} [Category B] [DecidableEq I]

theorem structureMap_eq_map (V : CommCube I B) (L : Finset I) (a : I) (_ha : a ∉ L)
    (f : L ⟶ insert a L) : V.structureMap L a = V.map f := by
  rw [structureMap, Subsingleton.elim f (homOfLE (Finset.subset_insert a L))]

theorem structureMap_of_mem (V : CommCube I B) {L : Finset I} {a : I} (h : a ∈ L) :
    V.structureMap L a =
      eqToHom (congrArg V.obj (Finset.insert_eq_of_mem h).symm) := by
  have key : ∀ (L' : Finset I) (e : L = L') (f : L ⟶ L'),
      V.map f = eqToHom (congrArg V.obj e) := by
    rintro _ rfl f
    rw [Subsingleton.elim f (𝟙 L), CategoryTheory.Functor.map_id, eqToHom_refl]
  exact key _ (Finset.insert_eq_of_mem h).symm _

theorem structureMap_comp_eqToHom_of_mem (V : CommCube I B) {L : Finset I} {a : I}
    (h : a ∈ L) :
    V.structureMap L a ≫ eqToHom (congrArg V.obj (Finset.insert_eq_of_mem h)) = 𝟙 _ := by
  rw [structureMap_of_mem V h, eqToHom_trans, eqToHom_refl]

theorem structureMap_square (V : CommCube I B) (L : Finset I) (a b : I) :
    V.structureMap L a ≫ V.structureMap (insert a L) b =
      V.structureMap L b ≫ V.structureMap (insert b L) a ≫
        eqToHom (congrArg V.obj (Finset.insert_comm a b L)) := by
  have key : ∀ (L₁ L₂ : Finset I) (e : L₁ = L₂) (f : L ⟶ L₁) (g : L ⟶ L₂),
      V.map f ≫ eqToHom (congrArg V.obj e) = V.map g := by
    rintro _ _ rfl f g
    rw [Subsingleton.elim f g, eqToHom_refl, Category.comp_id]
  simp only [structureMap, ← CategoryTheory.Functor.map_comp, ← Category.assoc]
  exact (key _ _ (Finset.insert_comm a b L) _ _).symm

theorem structureMap_square_of_notMem (V : CommCube I B) (L : Finset I) (a b : I)
    (_hab : a ≠ b) (_ha : a ∉ L) (_hb : b ∉ L) :
    V.structureMap L a ≫ V.structureMap (insert a L) b =
      V.structureMap L b ≫ V.structureMap (insert b L) a ≫
        eqToHom (congrArg V.obj (Finset.insert_comm a b L)) :=
  structureMap_square V L a b

end CommCube

namespace SkewCube

variable {I : Type} [DecidableEq I] {B : Type*} [Category B] [Preadditive B]
  (V : SkewCube I B)

theorem edge_insert (a : I) (L : Finset I) (ha : a ∉ L) :
    V.edge a L (insert a L) = V.map L a ha := by
  rw [edge, dif_pos (show a ∉ L ∧ insert a L = insert a L from ⟨ha, rfl⟩), eqToHom_refl,
    Category.comp_id]

theorem edge_eq_zero (a : I) (L L' : Finset I) (h : ¬(a ∉ L ∧ insert a L = L')) :
    V.edge a L L' = 0 := by
  rw [edge, dif_neg h]

variable [Fintype I] [HasFiniteBiproducts B]

theorem ι_complexD (n : ℤ) (L : Finset I) (hL : (L.card : ℤ) = n) :
    biproduct.ι (fun L : {L : Finset I // (L.card : ℤ) = n} => V.obj L.1) ⟨L, hL⟩ ≫
        V.complexD n =
      ∑ a : {a : I // a ∉ L}, V.map L a a.2 ≫
        biproduct.ι (fun L : {L : Finset I // (L.card : ℤ) = n + 1} => V.obj L.1)
          ⟨insert a.1 L, by rw [Finset.card_insert_of_notMem a.2, Nat.cast_succ, hL]⟩ := by
  refine biproduct.hom_ext _ _ fun ⟨L'', hL''⟩ => ?_
  rw [complexD, Category.assoc, biproduct.matrix_π, biproduct.ι_desc, Preadditive.sum_comp,
    ← Fintype.sum_subtype_add_sum_subtype (fun a : I => a ∉ L)]
  rw [Finset.sum_eq_zero (s := Finset.univ) (f := fun a : {a : I // ¬a ∉ L} =>
      V.edge a.1 L L'') (fun a _ => V.edge_eq_zero a.1 L L'' (fun h => a.2 h.1)), add_zero]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Category.assoc, biproduct.ι_π]
  by_cases he : insert a.1 L = L''
  · subst he
    rw [dif_pos rfl, V.edge_insert a.1 L a.2, eqToHom_refl, Category.comp_id]
  · rw [dif_neg (fun h => he (congrArg Subtype.val h)), comp_zero,
      V.edge_eq_zero a.1 L L'' (fun h => he h.2)]

end SkewCube

end CategoryTheory
