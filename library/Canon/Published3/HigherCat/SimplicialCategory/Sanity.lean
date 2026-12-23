/-
Tests for the Segal condition of simplicial categories.
-/
import Canon.Export.Higher.StringDiagram
import Canon.Published3.HigherCat.SimplicialCategory
import Mathlib.AlgebraicTopology.SimplicialSet.StrictSegal
import Mathlib.CategoryTheory.ComposableArrows.Basic

/-!
# Tests for the Segal condition of simplicial categories

A simplicial set satisfies the condition exactly when it is the nerve of a category.  The strings of
morphisms of a category, with the natural transformations between them, are a simplicial category
that is not a simplicial set, and they satisfy it too.  The relations on the vertices of a simplex
do not.
-/

section

universe v u

open CategoryTheory Simplicial Opposite Limits

namespace Published3.SimplicialCategory.Test

section Discrete

variable (S : SSet.{u})

/-- A simplicial set has only identities. -/
local instance (n : SimplexCategoryᵒᵖ) (x y : (S ⋙ typeToCat).obj n) : Subsingleton (x ⟶ y) :=
  Discrete.instSubsingletonDiscreteHom (α := S.obj n) x y

/-- A morphism of a discrete category is an equality of objects. -/
theorem isEquivalence_discrete_iff (m n : ℕ) :
    (segalFunctor (S ⋙ typeToCat) m n).IsEquivalence ↔
      (∀ z z' : S.obj (op ⦋m + n⦌),
        S.map (SimplexCategory.subinterval 0 m (by lia)).op z =
          S.map (SimplexCategory.subinterval 0 m (by lia)).op z' →
        S.map (SimplexCategory.subinterval m n le_rfl).op z =
          S.map (SimplexCategory.subinterval m n le_rfl).op z' → z = z') ∧
      ∀ (x : S.obj (op ⦋m⦌)) (y : S.obj (op ⦋n⦌)),
        S.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op x =
          S.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op y →
        ∃ z, S.map (SimplexCategory.subinterval 0 m (by lia)).op z = x ∧
          S.map (SimplexCategory.subinterval m n le_rfl).op z = y := by
  constructor
  · intro h
    refine ⟨fun z z' h1 h2 => ?_, fun x y h1 => ?_⟩
    · let f : (segalFunctor (S ⋙ typeToCat) m n).obj ⟨z⟩ ⟶
          (segalFunctor (S ⋙ typeToCat) m n).obj ⟨z'⟩ :=
        { fst := Discrete.eqToHom h1
          snd := Discrete.eqToHom h2
          w := Subsingleton.elim _ _ }
      exact Discrete.eq_of_hom ((segalFunctor (S ⋙ typeToCat) m n).preimage f)
    · let p : CategoricalPullback (vertex (S ⋙ typeToCat) (Fin.last m))
          (vertex (S ⋙ typeToCat) (0 : Fin (n + 1))) :=
        { fst := ⟨x⟩
          snd := ⟨y⟩
          iso := Discrete.eqToIso h1 }
      let e := (segalFunctor (S ⋙ typeToCat) m n).objObjPreimageIso p
      exact ⟨((segalFunctor (S ⋙ typeToCat) m n).objPreimage p).as,
        Discrete.eq_of_hom e.hom.fst, Discrete.eq_of_hom e.hom.snd⟩
  · intro h
    refine
      { faithful := ⟨fun {z z'} _ _ _ =>
          Subsingleton.elim (α := @Quiver.Hom ((S ⋙ typeToCat).obj _) _ z z') _ _⟩
        full := ⟨fun {z z'} f => ?_⟩
        essSurj := ⟨fun p => ?_⟩ }
    · refine ⟨Discrete.eqToHom (h.1 _ _ (Discrete.eq_of_hom f.fst) (Discrete.eq_of_hom f.snd)), ?_⟩
      ext <;> exact Subsingleton.elim _ _
    · obtain ⟨z, h1, h2⟩ := h.2 p.fst.as p.snd.as (Discrete.eq_of_hom p.iso.hom)
      exact ⟨⟨z⟩, ⟨CategoricalPullback.mkIso (Discrete.eqToIso h1) (Discrete.eqToIso h2)
        (Subsingleton.elim _ _)⟩⟩

variable {S} {m n : ℕ}

/-- A path is known by its first part and its last part. -/
theorem path_ext {p q : S.Path (m + n)} (h1 : p.interval 0 m = q.interval 0 m)
    (h2 : p.interval m n = q.interval m n) : p = q := by
  refine SSet.Path.ext (funext fun i => ?_) (funext fun i => ?_)
  · by_cases hi : i.1 ≤ m
    · have h3 := SSet.Path.congr_vertex h1 ⟨i.1, by lia⟩
      change p.vertex ⟨0 + i.1, by lia⟩ = q.vertex ⟨0 + i.1, by lia⟩ at h3
      simpa only [zero_add] using h3
    · have h3 := SSet.Path.congr_vertex h2 ⟨i.1 - m, by lia⟩
      change p.vertex ⟨m + (i.1 - m), by lia⟩ = q.vertex ⟨m + (i.1 - m), by lia⟩ at h3
      simpa only [add_tsub_cancel_of_le (le_of_not_ge hi)] using h3
  · by_cases hi : i.1 < m
    · have h3 := SSet.Path.congr_arrow h1 ⟨i.1, hi⟩
      change p.arrow ⟨0 + i.1, by lia⟩ = q.arrow ⟨0 + i.1, by lia⟩ at h3
      simpa only [zero_add] using h3
    · have h3 := SSet.Path.congr_arrow h2 ⟨i.1 - m, by lia⟩
      change p.arrow ⟨m + (i.1 - m), by lia⟩ = q.arrow ⟨m + (i.1 - m), by lia⟩ at h3
      simpa only [add_tsub_cancel_of_le (le_of_not_gt hi)] using h3

/-- Two paths that meet can be joined. -/
theorem exists_path (p : S.Path m) (q : S.Path n) (h : p.vertex (Fin.last m) = q.vertex 0) :
    ∃ r : S.Path (m + n), r.interval 0 m = p ∧ r.interval m n = q := by
  let v (i : ℕ) (hi : i ≤ m + n) : S.obj (op ⦋0⦌) :=
    if h : i ≤ m then p.vertex ⟨i, by lia⟩ else q.vertex ⟨i - m, by lia⟩
  let a (i : ℕ) (hi : i < m + n) : S.obj (op ⦋1⦌) :=
    if h : i < m then p.arrow ⟨i, h⟩ else q.arrow ⟨i - m, by lia⟩
  have hv (i : ℕ) (hi : i ≤ n) : v (m + i) (by lia) = q.vertex ⟨i, by lia⟩ := by
    obtain rfl | hi := i.eq_zero_or_pos
    · exact (dif_pos le_rfl).trans h
    · exact (dif_neg (by lia)).trans (congrArg q.vertex (Fin.ext (by simp)))
  have ha (i : ℕ) (hi : i < n) : a (m + i) (by lia) = q.arrow ⟨i, hi⟩ :=
    (dif_neg (by lia)).trans (congrArg q.arrow (Fin.ext (by simp)))
  have key (i : ℕ) (hi : i < m + n) :
      S.δ 1 (a i hi) = v i hi.le ∧ S.δ 0 (a i hi) = v (i + 1) hi := by
    by_cases h1 : i < m
    · have h2 : a i hi = p.arrow ⟨i, h1⟩ := dif_pos h1
      have h3 : v i hi.le = p.vertex ⟨i, by lia⟩ := dif_pos h1.le
      have h4 : v (i + 1) hi = p.vertex ⟨i + 1, by lia⟩ := dif_pos h1
      rw [h2, h3, h4]
      exact ⟨p.arrow_src ⟨i, h1⟩, p.arrow_tgt ⟨i, h1⟩⟩
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h1)
      have h2 : v (m + j + 1) hi = q.vertex ⟨j + 1, by lia⟩ := hv (j + 1) (by lia)
      rw [ha j (by lia), hv j (by lia), h2]
      exact ⟨q.arrow_src ⟨j, by lia⟩, q.arrow_tgt ⟨j, by lia⟩⟩
  let r : S.Path (m + n) :=
    { vertex i := v i.1 (by lia)
      arrow i := a i.1 i.2
      arrow_src i := (key i.1 i.2).1
      arrow_tgt i := (key i.1 i.2).2 }
  refine ⟨r, SSet.Path.ext (funext fun i => ?_) (funext fun i => ?_),
    SSet.Path.ext (funext fun i => ?_) (funext fun i => ?_)⟩
  · exact (dif_pos (by lia)).trans (congrArg p.vertex (Fin.ext (zero_add _)))
  · exact (dif_pos (by lia)).trans (congrArg p.arrow (Fin.ext (zero_add _)))
  · exact hv i.1 (by lia)
  · exact ha i.1 i.2

variable (S)

/-- **Simplicial sets.**  A simplicial set satisfies the condition, as a simplicial category with
only identities, exactly when every path of edges is the spine of one simplex: when it is the nerve
of a category. -/
theorem isSegal_discrete_iff : IsSegal (S ⋙ typeToCat) ↔ S.IsStrictSegal := by
  constructor
  · intro h
    have h1 := fun n => (isEquivalence_discrete_iff S n 1).1 (h n 1)
    refine ⟨fun n => ?_⟩
    induction n with
    | zero =>
      have h2 : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := by ext; simp
      refine ⟨fun z z' h3 => ?_, fun p => ⟨p.vertex 0, SSet.Path.ext₀ ?_⟩⟩
      · have h4 := SSet.Path.congr_vertex h3 0
        rw [SSet.spine_vertex, SSet.spine_vertex, h2, op_id, S.map_id] at h4
        exact h4
      · rw [SSet.spine_vertex, h2, op_id, S.map_id]
        rfl
    | succ n ih =>
      have h2 : SimplexCategory.subinterval n 1 le_rfl = SimplexCategory.mkOfSucc (Fin.last n) := by
        ext i : 3
        fin_cases i
        · exact Fin.ext (zero_add n)
        · exact Fin.ext (add_comm 1 n)
      refine ⟨fun z z' h3 => (h1 n).1 z z' (ih.1 ?_) ?_, fun p => ?_⟩
      · rw [SSet.spine_map_subinterval, SSet.spine_map_subinterval, h3]
      · rw [h2]
        exact SSet.Path.congr_arrow h3 (Fin.last n)
      · obtain ⟨x, hx⟩ := ih.2 (p.interval 0 n)
        obtain ⟨z, hz, hz'⟩ := (h1 n).2 x (p.arrow (Fin.last n)) (by
          have h3 := SSet.Path.congr_vertex hx (Fin.last n)
          have h4 := p.arrow_src (Fin.last n)
          rw [SimplicialObject.δ_def, SimplexCategory.δ_one_eq_const] at h4
          exact h3.trans ((congrArg p.vertex (Fin.ext (zero_add n))).trans h4.symm))
        refine ⟨z, path_ext ?_ (SSet.Path.ext' fun i => ?_)⟩
        · rw [← SSet.spine_map_subinterval, hz, hx]
        · obtain rfl : i = 0 := Fin.fin_one_eq_zero i
          rw [h2] at hz'
          exact hz'
  · intro h m n
    let sx := SSet.StrictSegal.ofIsStrictSegal S
    refine (isEquivalence_discrete_iff S m n).2
      ⟨fun z z' h1 h2 => sx.spineInjective (path_ext ?_ ?_), fun x y h1 => ?_⟩
    · have h3 := congrArg (S.spine m) h1
      rwa [SSet.spine_map_subinterval, SSet.spine_map_subinterval] at h3
    · have h3 := congrArg (S.spine n) h2
      rwa [SSet.spine_map_subinterval, SSet.spine_map_subinterval] at h3
    · obtain ⟨r, h2, h3⟩ := exists_path (S.spine m x) (S.spine n y) h1
      refine ⟨sx.spineToSimplex r, sx.spineInjective ?_, sx.spineInjective ?_⟩
      · exact (SSet.spine_map_subinterval ..).trans
          ((congrArg (SSet.Path.interval · 0 m) (sx.spine_spineToSimplex_apply r)).trans h2)
      · exact (SSet.spine_map_subinterval ..).trans
          ((congrArg (SSet.Path.interval · m n) (sx.spine_spineToSimplex_apply r)).trans h3)

/-- The simplicial set whose simplices are the relations on their vertices. -/
def relations : SSet.{0} where
  obj n := Fin (n.unop.len + 1) → Fin (n.unop.len + 1) → Bool
  map f := ↾fun x i j => x (f.unop.toOrderHom i) (f.unop.toOrderHom j)

/-- **No joining.**  A relation on three vertices is not known by its restrictions to two
consecutive edges. -/
theorem not_isSegal_relations : ¬ IsSegal (relations ⋙ typeToCat) := fun h => by
  have h1 := ((isEquivalence_discrete_iff relations 1 1).1 (h 1 1)).1 (fun _ _ => false)
    (fun i j => i.1 == 0 && j.1 == 2)
    (funext fun i => funext fun j => by fin_cases i <;> fin_cases j <;> rfl)
    (funext fun i => funext fun j => by fin_cases i <;> fin_cases j <;> rfl)
  exact Bool.false_ne_true (congrFun (congrFun h1 (0 : Fin 3)) (2 : Fin 3))

end Discrete

section Squares

variable (C : Type u) [Category.{v} C]

/-- The simplicial category of strings of composable morphisms of a category, the maps of strings
being the natural transformations: the double category of commutative squares. -/
def squares : SimplexCategoryᵒᵖ ⥤ Cat.{v, max u v} where
  obj n := Cat.of (ComposableArrows C n.unop.len)
  map f := ((Functor.whiskeringLeft _ _ C).obj
    (SimplexCategory.toCat.map f.unop).toFunctor).toCatHom
  map_id _ := rfl
  map_comp _ _ := rfl

variable {C} {m n : ℕ}

/-- Maps of the two parts of a string that agree at the vertex combine. -/
theorem exists_hom {H H' : ComposableArrows C (m + n)}
    (a : ∀ (i : ℕ) (hi : i ≤ m), H.obj ⟨i, by lia⟩ ⟶ H'.obj ⟨i, by lia⟩)
    (b : ∀ (j : ℕ) (hj : j ≤ n), H.obj ⟨j + m, by lia⟩ ⟶ H'.obj ⟨j + m, by lia⟩)
    (h : a m le_rfl ≍ b 0 n.zero_le)
    (ha : ∀ (i i' : ℕ) (h : i ≤ i') (hi : i' ≤ m),
      H.map' i i' ≫ a i' hi = a i (h.trans hi) ≫ H'.map' i i')
    (hb : ∀ (j j' : ℕ) (h : j ≤ j') (hj : j' ≤ n),
      H.map' (j + m) (j' + m) ≫ b j' hj = b j (h.trans hj) ≫ H'.map' (j + m) (j' + m)) :
    ∃ f : H ⟶ H', (∀ i hi, f.app ⟨i, by lia⟩ = a i hi) ∧
      ∀ j hj, f.app ⟨j + m, by lia⟩ = b j hj := by
  have h1 : ∀ (i : ℕ) (hi : i ≤ m + n), ∃ c : H.obj ⟨i, by lia⟩ ⟶ H'.obj ⟨i, by lia⟩,
      (∀ h : i ≤ m, c = a i h) ∧ ∀ j (hj : j ≤ n) (e : j + m = i), c ≍ b j hj := fun i hi => by
    by_cases h2 : i ≤ m
    · refine ⟨a i h2, fun _ => rfl, fun j hj e => ?_⟩
      obtain rfl : j = 0 := by lia
      obtain rfl : m = i := by lia
      exact h
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (le_of_not_ge h2)
      refine ⟨b j (by lia), fun h3 => absurd h3 h2, fun j' hj e => ?_⟩
      obtain rfl : j' = j := by lia
      rfl
  choose c hc hc' using h1
  have h3 : ∀ (i i' : ℕ) (h : i ≤ i') (hi : i' ≤ m + n), m ≤ i →
      H.map' i i' ≫ c i' hi = c i (h.trans hi) ≫ H'.map' i i' := fun i i' h hi hmi => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hmi
    obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le' (hmi.trans h)
    rw [eq_of_heq (hc' (j + m) _ j (by lia) rfl), eq_of_heq (hc' (j' + m) _ j' (by lia) rfl)]
    exact hb j j' (by lia) (by lia)
  refine ⟨ComposableArrows.homMk (fun i => c i.1 (by lia)) fun i hi => ?_, fun i hi => hc i _ hi,
    fun j hj => eq_of_heq (hc' _ _ j hj rfl)⟩
  by_cases h2 : i < m
  · rw [hc i _ h2.le, hc (i + 1) _ h2]
    exact ha i (i + 1) i.le_succ h2
  · exact h3 i (i + 1) i.le_succ hi (le_of_not_gt h2)

/-- The two parts of a string of morphisms share their vertex. -/
theorem iso_hom_app (H : ComposableArrows C (m + n)) :
    NatTrans.app ((segalFunctor (squares C) m n).obj H).iso.hom (0 : Fin 1) =
      eqToHom (congrArg H.obj (Fin.ext (zero_add m).symm)) := by
  have h1 := eqToHom_app ((part_comp_vertex (squares C) 0 m (by lia) (Fin.last m)).trans
    ((congrArg (vertex (squares C)) (Fin.ext (by simp))).trans
      (part_comp_vertex (squares C) m n le_rfl 0).symm)) H
  exact (congrArg (fun t => NatTrans.app t (0 : Fin 1)) h1).trans (eqToHom_app _ _)

/-- **Double categories.**  The double category of commutative squares of a category satisfies the
condition. -/
theorem isSegal_squares : IsSegal (squares C) := fun m n => by
  refine
    { faithful := ⟨fun {H H'} f g h => NatTrans.ext (funext fun i => ?_)⟩
      full := ⟨fun {H H'} φ => ?_⟩
      essSurj := ⟨fun p => ?_⟩ }
  · obtain ⟨i, hi⟩ := i
    by_cases h1 : i ≤ m
    · exact congrArg (fun t => NatTrans.app t ⟨i, Nat.lt_succ_of_le h1⟩) (congrArg (·.fst) h)
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (le_of_not_ge h1)
      exact congrArg (fun t => NatTrans.app t ⟨j, by lia⟩) (congrArg (·.snd) h)
  · have h1 : (NatTrans.app φ.fst (Fin.last m)) ≍ (NatTrans.app φ.snd (0 : Fin (n + 1))) := by
      have h2 := congrArg (fun t => NatTrans.app t (0 : Fin 1)) φ.w
      have h3 := (congrArg (_ ≫ ·) (iso_hom_app H').symm).trans
        (h2.trans (congrArg (· ≫ _) (iso_hom_app H)))
      exact (comp_eqToHom_heq _ _).symm.trans ((heq_of_eq h3).trans (eqToHom_comp_heq _ _))
    obtain ⟨f, hf, hf'⟩ := exists_hom (H := H) (H' := H')
      (fun i hi => NatTrans.app φ.fst ⟨i, by lia⟩) (fun j hj => NatTrans.app φ.snd ⟨j, by lia⟩) h1
      (fun i i' h hi => NatTrans.naturality φ.fst (X := (⟨i, by lia⟩ : Fin (m + 1)))
        (Y := (⟨i', by lia⟩ : Fin (m + 1))) (homOfLE h))
      (fun j j' h hj => NatTrans.naturality φ.snd (X := (⟨j, by lia⟩ : Fin (n + 1)))
        (Y := (⟨j', by lia⟩ : Fin (n + 1))) (homOfLE h))
    refine ⟨f, CategoricalPullback.hom_ext (NatTrans.ext (funext fun i => hf i.1 (by lia)))
      (NatTrans.ext (funext fun i => hf' i.1 (by lia)))⟩
  · obtain ⟨(F : ComposableArrows C m), (G : ComposableArrows C n), e⟩ := p
    let e₀ : F.obj (Fin.last m) ≅ G.obj 0 :=
      ((CategoryTheory.evaluation (Fin 1) C).obj 0).mapIso e
    let obj : Fin (n + 1) → C := Fin.cases (F.obj (Fin.last m)) fun i => G.obj i.succ
    let t : ∀ i, G.obj i ≅ obj i := Fin.cases e₀.symm fun _ => Iso.refl _
    obtain ⟨H, h1, h2⟩ := ((isEquivalence_discrete_iff (nerve C) m n).1
      ((isSegal_discrete_iff (nerve C)).2 inferInstance m n)).2 F (G.copyObj obj t)
        (ComposableArrows.ext₀ rfl)
    refine ⟨H, ⟨CategoricalPullback.mkIso (eqToIso h1)
      (eqToIso h2 ≪≫ (G.isoCopyObj obj t).symm) (NatTrans.ext (funext fun i => ?_))⟩⟩
    obtain rfl : i = (0 : Fin 1) := Fin.fin_one_eq_zero i
    have h3 := eqToHom_app (C := Fin (m + 1)) h1 (Fin.last m)
    have h4 := eqToHom_app (C := Fin (n + 1)) h2 0
    refine (congrArg (· ≫ e₀.hom) h3).trans (Eq.trans ?_ (congrArg₂ (· ≫ ·) (iso_hom_app H)
      (congrArg (· ≫ e₀.hom) h4)).symm)
    exact (eqToHom_trans_assoc _ _ _).symm

end Squares

/-- **String-diagram data.**  In a column of string-diagram data an edge can be joined to a string.
-/
theorem isEquivalence_stringDiagram (P : Export.StringDiagram.{u}) (a : SimplexCategoryᵒᵖ) (n : ℕ) :
    (segalFunctor (Prod.sectR a _ ⋙ P.diagram) n 1).IsEquivalence :=
  P.isEquivalence_segalFunctor a n 1

end Published3.SimplicialCategory.Test

end
