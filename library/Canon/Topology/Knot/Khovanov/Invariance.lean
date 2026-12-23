import Canon.Topology.Knot.Khovanov.Cobordism.Movie
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex


noncomputable section

open CategoryTheory Limits ZeroObject

universe u v

namespace CategoryTheory

namespace CommCube

variable {I : Type u} [DecidableEq I]

structure Splitting (V : CommCube I Khovanov.GradedModule.{v}) where
  fst : ∀ L, Submodule Khovanov.GroundRing (V.obj L).carrier
  snd : ∀ L, Submodule Khovanov.GroundRing (V.obj L).carrier
  isCompl : ∀ L, IsCompl (fst L) (snd L)
  fst_graded : ∀ L,
    (fst L).restrictScalars ℤ = ⨆ j, (fst L).restrictScalars ℤ ⊓ (V.obj L).grading j
  snd_graded : ∀ L,
    (snd L).restrictScalars ℤ = ⨆ j, (snd L).restrictScalars ℤ ⊓ (V.obj L).grading j
  map_fst : ∀ L a, fst L ≤ (fst (insert a L)).comap (V.structureMap L a).toLinearMap
  map_snd : ∀ L a, snd L ≤ (snd (insert a L)).comap (V.structureMap L a).toLinearMap

structure LeftCurlSplitting (V : CommCube I Khovanov.GradedModule.{v}) (a : I)
    extends V.Splitting where
  fst_eq_ker : ∀ L, a ∉ L → fst L = LinearMap.ker (V.structureMap L a).toLinearMap
  fst_eq_bot : ∀ L, a ∈ L → fst L = ⊥

structure RightCurlSplitting (V : CommCube I Khovanov.GradedModule.{v}) (a : I)
    extends V.Splitting where
  fst_eq_bot : ∀ L, a ∉ L → fst L = ⊥
  snd_eq_range : ∀ L, a ∉ L →
    snd (insert a L) = LinearMap.range (V.structureMap L a).toLinearMap

def squareFace (a b : I) (u v : Bool) : Finset {x // x ≠ a ∧ x ≠ b} ⥤ Finset I :=
  Monotone.functor (f := fun L => L.map (Function.Embedding.subtype _) ∪
      ((if u then {a} else ∅) ∪ if v then {b} else ∅))
    fun _ _ h => Finset.union_subset_union (Finset.map_subset_map.2 h) subset_rfl

end CommCube

namespace SkewCube

section Restrict

variable {I : Type} [DecidableEq I] {B : Type*} [Category B] [Preadditive B] (W : SkewCube I B)



@[reassoc]
theorem eqToHom_comp_map {X Y : Finset I} (e : X = Y) (x : I) (h : x ∉ Y) (h' : x ∉ X) :
    eqToHom (congrArg W.obj e) ≫ W.map Y x h =
      W.map X x h' ≫ eqToHom (congrArg W.obj (congrArg (insert x) e)) := by
  subst e
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

theorem mem_squareFace_obj {a b : I} {u v : Bool} (L : Finset {x // x ≠ a ∧ x ≠ b})
    (x : {x // x ≠ a ∧ x ≠ b}) : x.1 ∈ (CommCube.squareFace a b u v).obj L ↔ x ∈ L := by
  have hm : x.1 ∈ L.map (Function.Embedding.subtype _) ↔ x ∈ L := Finset.mem_map' _
  cases u <;> cases v <;>
    simp only [CommCube.squareFace, Monotone.functor_obj, Finset.mem_union, hm,
      Bool.false_eq_true, ↓reduceIte, Finset.mem_singleton, Finset.notMem_empty, or_false,
      x.2.1, x.2.2]

theorem insert_squareFace_obj {a b : I} {u v : Bool} (L : Finset {x // x ≠ a ∧ x ≠ b})
    (x : {x // x ≠ a ∧ x ≠ b}) : insert x.1 ((CommCube.squareFace a b u v).obj L) =
      (CommCube.squareFace a b u v).obj (insert x L) := by
  show insert x.1 (L.map (Function.Embedding.subtype _) ∪ _) =
    (insert x L).map (Function.Embedding.subtype _) ∪ _
  rw [Finset.map_insert, Finset.insert_union]
  rfl

theorem left_notMem_squareFace_obj {a b : I} (hab : a ≠ b) (v : Bool)
    (L : Finset {x // x ≠ a ∧ x ≠ b}) : a ∉ (CommCube.squareFace a b false v).obj L := by
  show a ∉ L.map (Function.Embedding.subtype _) ∪ ((if false = true then {a} else ∅) ∪
    if v then {b} else ∅)
  have hm : a ∉ L.map (Function.Embedding.subtype _) := fun h => by
    obtain ⟨x, _, hx⟩ := Finset.mem_map.1 h
    exact x.2.1 hx
  cases v <;> simp only [Finset.mem_union, hm, Bool.false_eq_true, ↓reduceIte,
    Finset.notMem_empty, Finset.mem_singleton, hab, or_self, not_false_eq_true]

theorem right_notMem_squareFace_obj {a b : I} (hab : a ≠ b) (u : Bool)
    (L : Finset {x // x ≠ a ∧ x ≠ b}) : b ∉ (CommCube.squareFace a b u false).obj L := by
  show b ∉ L.map (Function.Embedding.subtype _) ∪ ((if u then {a} else ∅) ∪
    if false = true then {b} else ∅)
  have hm : b ∉ L.map (Function.Embedding.subtype _) := fun h => by
    obtain ⟨x, _, hx⟩ := Finset.mem_map.1 h
    exact x.2.2 hx
  cases u <;> simp only [Finset.mem_union, hm, Bool.false_eq_true, ↓reduceIte,
    Finset.notMem_empty, Finset.mem_singleton, hab.symm, or_self, not_false_eq_true]

theorem insert_left_squareFace_obj {a b : I} (v : Bool) (L : Finset {x // x ≠ a ∧ x ≠ b}) :
    insert a ((CommCube.squareFace a b false v).obj L) =
      (CommCube.squareFace a b true v).obj L := by
  show insert a (L.map (Function.Embedding.subtype _) ∪ ((if false = true then {a} else ∅) ∪
    if v then {b} else ∅)) = L.map (Function.Embedding.subtype _) ∪
      ((if true = true then {a} else ∅) ∪ if v then {b} else ∅)
  ext x
  simp only [Finset.mem_insert, Finset.mem_union, Bool.false_eq_true, ↓reduceIte,
    Finset.notMem_empty, Finset.mem_singleton, false_or]
  tauto

theorem insert_right_squareFace_obj {a b : I} (u : Bool) (L : Finset {x // x ≠ a ∧ x ≠ b}) :
    insert b ((CommCube.squareFace a b u false).obj L) =
      (CommCube.squareFace a b u true).obj L := by
  show insert b (L.map (Function.Embedding.subtype _) ∪ ((if u then {a} else ∅) ∪
    if false = true then {b} else ∅)) = L.map (Function.Embedding.subtype _) ∪
      ((if u then {a} else ∅) ∪ if true = true then {b} else ∅)
  ext x
  simp only [Finset.mem_insert, Finset.mem_union, Bool.false_eq_true, ↓reduceIte,
    Finset.notMem_empty, Finset.mem_singleton, or_false]
  tauto

theorem card_squareFace_obj {a b : I} (hab : a ≠ b) (u v : Bool)
    (L : Finset {x // x ≠ a ∧ x ≠ b}) :
    (((CommCube.squareFace a b u v).obj L).card : ℤ) = L.card + u.toNat + v.toNat := by
  have hm : ∀ c, c = a ∨ c = b → c ∉ L.map (Function.Embedding.subtype _) := fun c hc h => by
    obtain ⟨x, _, hx⟩ := Finset.mem_map.1 h
    rcases hc with rfl | rfl
    · exact x.2.1 hx
    · exact x.2.2 hx
  show ((L.map (Function.Embedding.subtype _) ∪
    ((if u then {a} else ∅) ∪ if v then {b} else ∅)).card : ℤ) = _
  rw [Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun c h hc => hm c (by
    cases u <;> cases v <;>
      simp only [Bool.false_eq_true, ↓reduceIte, Finset.union_empty, Finset.empty_union,
        Finset.notMem_empty, Finset.mem_singleton, Finset.mem_union] at hc <;> tauto) h),
    Finset.card_map]
  cases u <;> cases v <;>
    simp only [ne_eq, Bool.false_eq_true, ↓reduceIte, Finset.union_idempotent, Finset.union_empty,
      Finset.empty_union, Finset.singleton_union, Finset.card_empty, Finset.card_singleton,
      Finset.mem_singleton, hab, not_false_eq_true, Finset.card_insert_of_notMem, Nat.reduceAdd,
      Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, Bool.toNat_false, Bool.toNat_true,
      CharP.cast_eq_zero, add_zero]
  ring



def face (a b : I) (u v : Bool) :
    SkewCube {x // x ≠ a ∧ x ≠ b} B where
  obj L := W.obj ((CommCube.squareFace a b u v).obj L)
  map L c hc := ((-1 : ℤ) ^ (u.toNat + v.toNat)) •
    (W.map _ c.1 ((mem_squareFace_obj L c).not.2 hc) ≫
      eqToHom (congrArg W.obj (insert_squareFace_obj L c)))
  anticomm L c d hc hd hcd hdc := by
    have hs : ((-1 : ℤ) ^ (u.toNat + v.toNat)) * (-1) ^ (u.toNat + v.toNat) = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    have m : ∀ (L : Finset {x // x ≠ a ∧ x ≠ b}) x, x ∉ L →
        x.1 ∉ (CommCube.squareFace a b u v).obj L := fun L x h => (mem_squareFace_obj L x).not.2 h
    have hd' : d.1 ∉ insert c.1 ((CommCube.squareFace a b u v).obj L) := by
      rw [insert_squareFace_obj]; exact m _ _ hcd
    have hc' : c.1 ∉ insert d.1 ((CommCube.squareFace a b u v).obj L) := by
      rw [insert_squareFace_obj]; exact m _ _ hdc
    simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul, hs, one_smul,
      Category.assoc]
    rw [W.eqToHom_comp_map_assoc (insert_squareFace_obj L c) _ _ hd',
      W.eqToHom_comp_map_assoc (insert_squareFace_obj L d) _ _ hc']
    simp only [eqToHom_trans]
    have := congrArg (· ≫ eqToHom (congrArg W.obj ((congrArg (insert d.1)
        (insert_squareFace_obj L c)).trans (insert_squareFace_obj (insert c L) d))))
      (W.anticomm _ c.1 d.1 (m L c hc) (m L d hd) hd' hc')
    simpa only [Preadditive.add_comp, Category.assoc, eqToHom_trans, zero_comp] using this

end Restrict

variable {I : Type} [DecidableEq I] [Fintype I] {B : Type*} [Category B] [Preadditive B]
  [HasFiniteBiproducts B] (V : SkewCube I B)

def homOfComm {J : Type} [DecidableEq J] [Fintype J] (X Y : SkewCube J B)
    (g : ∀ L, X.obj L ⟶ Y.obj L)
    (hg : ∀ L c hc, X.map L c hc ≫ g (insert c L) = g L ≫ Y.map L c hc) :
    X.complex ⟶ Y.complex where
  f n := biproduct.map fun L : {L : Finset J // (L.card : ℤ) = n} => g L.1
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    have he : ∀ c L L', X.edge c L L' ≫ g L' = g L ≫ Y.edge c L L' := by
      intro c L L'
      by_cases h : c ∉ L ∧ insert c L = L'
      · obtain ⟨hc, rfl⟩ := h
        rw [edge, edge, dif_pos ⟨hc, rfl⟩, dif_pos ⟨hc, rfl⟩]
        simp only [eqToHom_refl, Category.comp_id, hg]
      · rw [edge, edge, dif_neg h, dif_neg h, zero_comp, comp_zero]
    dsimp only [complex]
    rw [CochainComplex.of_d, CochainComplex.of_d]
    refine biproduct.hom_ext' _ _ fun L => biproduct.hom_ext _ _ fun L' => ?_
    simp only [complexD, Category.assoc, biproduct.ι_map_assoc, biproduct.map_π,
      biproduct.matrix_π, biproduct.matrix_π_assoc, biproduct.ι_desc, biproduct.ι_desc_assoc,
      Preadditive.sum_comp, Preadditive.comp_sum, he]

section Face

variable {B : Type*} [Category B] [Preadditive B] [HasFiniteBiproducts B] (W : SkewCube I B)
  {a b : I}

def faceHomA (hab : a ≠ b) (v : Bool) :
    (W.face a b false v).complex ⟶ (W.face a b true v).complex :=
  homOfComm _ _ (fun L => W.map _ a (left_notMem_squareFace_obj hab v L) ≫
      eqToHom (congrArg W.obj (insert_left_squareFace_obj v L))) fun L c hc => by
    have hs : ((-1 : ℤ) ^ (true.toNat + v.toNat)) = -(-1) ^ (false.toNat + v.toNat) := by
      rw [Bool.toNat_true, Bool.toNat_false, add_comm 1, pow_succ, zero_add, mul_neg_one]
    have hc₀ := (mem_squareFace_obj (u := false) (v := v) L c).not.2 hc
    have hc₁ : c.1 ∉ insert a ((CommCube.squareFace a b false v).obj L) := by
      rw [Finset.mem_insert, not_or]; exact ⟨c.2.1, hc₀⟩
    have ha₁ : a ∉ insert c.1 ((CommCube.squareFace a b false v).obj L) := by
      rw [Finset.mem_insert, not_or]
      exact ⟨fun h => c.2.1 h.symm, left_notMem_squareFace_obj hab v L⟩
    simp only [face, Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.assoc]
    rw [W.eqToHom_comp_map_assoc (insert_squareFace_obj L c) _ _ ha₁,
      W.eqToHom_comp_map_assoc (insert_left_squareFace_obj v L) _ _ hc₁, hs, neg_smul]
    simp only [eqToHom_trans]
    have := congrArg (· ≫ eqToHom (congrArg W.obj ((congrArg (insert a)
        (insert_squareFace_obj L c)).trans (insert_left_squareFace_obj v (insert c L)))))
      (W.anticomm _ c.1 a hc₀ (left_notMem_squareFace_obj hab v L) ha₁ hc₁)
    simp only [Preadditive.add_comp, Category.assoc, eqToHom_trans, zero_comp] at this
    rw [eq_neg_of_add_eq_zero_left this, smul_neg]

def faceHomB (hab : a ≠ b) (u : Bool) :
    (W.face a b u false).complex ⟶ (W.face a b u true).complex :=
  homOfComm _ _ (fun L => W.map _ b (right_notMem_squareFace_obj hab u L) ≫
      eqToHom (congrArg W.obj (insert_right_squareFace_obj u L))) fun L c hc => by
    have hs : ((-1 : ℤ) ^ (u.toNat + true.toNat)) = -(-1) ^ (u.toNat + false.toNat) := by
      rw [Bool.toNat_true, Bool.toNat_false, add_zero, pow_succ, mul_neg_one]
    have hc₀ := (mem_squareFace_obj (u := u) (v := false) L c).not.2 hc
    have hc₁ : c.1 ∉ insert b ((CommCube.squareFace a b u false).obj L) := by
      rw [Finset.mem_insert, not_or]; exact ⟨c.2.2, hc₀⟩
    have hb₁ : b ∉ insert c.1 ((CommCube.squareFace a b u false).obj L) := by
      rw [Finset.mem_insert, not_or]
      exact ⟨fun h => c.2.2 h.symm, right_notMem_squareFace_obj hab u L⟩
    simp only [face, Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.assoc]
    rw [W.eqToHom_comp_map_assoc (insert_squareFace_obj L c) _ _ hb₁,
      W.eqToHom_comp_map_assoc (insert_right_squareFace_obj u L) _ _ hc₁, hs, neg_smul]
    simp only [eqToHom_trans]
    have := congrArg (· ≫ eqToHom (congrArg W.obj ((congrArg (insert b)
        (insert_squareFace_obj L c)).trans (insert_right_squareFace_obj u (insert c L)))))
      (W.anticomm _ c.1 b hc₀ (right_notMem_squareFace_obj hab u L) hb₁ hc₁)
    simp only [Preadditive.add_comp, Category.assoc, eqToHom_trans, zero_comp] at this
    rw [eq_neg_of_add_eq_zero_left this, smul_neg]

def faceInclusion (hab : a ≠ b) (u v : Bool) (m : ℤ) :
    (W.face a b u v).complexX m ⟶ W.complexX (m + u.toNat + v.toNat) :=
  biproduct.desc fun K => biproduct.ι
    (fun L : {L : Finset I // (L.card : ℤ) = m + u.toNat + v.toNat} => W.obj L.1)
    ⟨(CommCube.squareFace a b u v).obj K.1, by rw [card_squareFace_obj hab, K.2]⟩

end Face

section Span

variable {R : Type u} [CommRing R] (W : SkewCube I (ModuleCat.{v} R))

def vertexSpan (P : ∀ L, Submodule R (W.obj L)) (n : ℤ) : Submodule R (W.complexX n) :=
  ⨆ L : {L : Finset I // (L.card : ℤ) = n},
    (P L.1).map (biproduct.ι (fun L : {L : Finset I // (L.card : ℤ) = n} => W.obj L.1) L).hom

def faceSummand (a b : I) (u v : Bool) (n : ℤ) : Submodule R (W.complexX n) :=
  ⨆ (L : {L : Finset I // (L.card : ℤ) = n}) (_ : decide (a ∈ L.1) = u ∧ decide (b ∈ L.1) = v),
    LinearMap.range (biproduct.ι (fun L : {L : Finset I // (L.card : ℤ) = n} => W.obj L.1) L).hom

variable {W} {a b : I} {gr : ∀ n : ℤ, ℤ → Submodule ℤ (W.complexX n)}

variable (W a b) in
def tangencyX₂ (n : ℤ) : Submodule R (W.complexX n) :=
  W.faceSummand a b false false n ⊔
    (W.faceSummand a b false false (n - 1)).map (W.complex.d (n - 1) n).hom

end Span

end SkewCube

namespace CommCube.Splitting

variable {I : Type} [DecidableEq I] [Fintype I] {V : CommCube I Khovanov.GradedModule.{0}}
  (S : V.Splitting) (s : Finset I → I → ℤ)
  (hs : ∀ L a b, a ∉ L → b ∉ L → a ≠ b → s L a * s (insert a L) b + s L b * s (insert b L) a = 0)

def fstComplex (n : ℤ) :
    Submodule Khovanov.GroundRing
      ((Khovanov.signTwistCube (V ⋙ Khovanov.GradedModule.toModuleCat) s hs).complexX n) :=
  (Khovanov.signTwistCube (V ⋙ Khovanov.GradedModule.toModuleCat) s hs).vertexSpan S.fst n

def sndComplex (n : ℤ) :
    Submodule Khovanov.GroundRing
      ((Khovanov.signTwistCube (V ⋙ Khovanov.GradedModule.toModuleCat) s hs).complexX n) :=
  (Khovanov.signTwistCube (V ⋙ Khovanov.GradedModule.toModuleCat) s hs).vertexSpan S.snd n

end CommCube.Splitting

end CategoryTheory
